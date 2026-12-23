import Canon.AlgebraicTopology.KTheory.StableCategory.Spectral
import Canon.Lemmas.ComplementaryLemmas.StableHull.Exact
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.Stable.ExactLift
import Canon.Lemmas.InfinityCat.Stable.ExtensionTransfer

/-!
# Stable hulls

Zero objects and pushout squares of functors to a stable ∞-category are detected at the objects.
So the lifting of exact functors out of a filled marked simplicial set applies to families of
functors: every marked simplicial set has a map to a stable ∞-category that is universal among the
maps to stable ∞-categories which take the marked figures to zero objects and pushout squares.

## Main results

* `ComplementaryLemmas.StableHull.isExactFigure_ihom_iff`: exactness of functors is detected at the
  objects.
* `ComplementaryLemmas.StableHull.exists_hull`: restriction to a marked simplicial set is a trivial
  fibration on the exact functors out of its hull.
* `ComplementaryLemmas.StableHull.exists_universal`: the universal property for single functors.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  InfinityCat

noncomputable section

namespace ComplementaryLemmas.StableHull

variable {B D F K K' : SSet.{u}}

/-- The values of a pushout square of functors to a stable ∞-category are pushout squares. -/
theorem isInitialExtension_evalAt (hD : IsStableCategory D)
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj D} (hs : IsInitialExtension squareSpan.ι s)
    (k : K _⦋0⦌) : IsInitialExtension squareSpan.ι (s ≫ evalAt D k) := by
  have := hD.quasicategory
  rw [← isPushoutSquare_iff_isInitialExtension, isPushoutSquare_iff_squareSpan] at hs ⊢
  simpa only [Category.assoc, comp_app, ConcreteCategory.comp_apply] using
    hs.evalAt (fun l => by
      obtain ⟨z, hz, hpo⟩ := exists_pushoutSquare_of_stable hD (squareSpan.ι ≫ s ≫ evalAt D l)
      refine ⟨_, _, ?_, (isPushoutSquare_iff_squareSpan z).1 hpo⟩
      rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_squareCollapse, Category.id_comp, hz]
      simp only [Category.assoc, ι₀_comp_assoc, reassoc_of% ι₀_squareCollapse]) k

/-- Zero objects and pushout squares of functors to a stable ∞-category are detected at the
objects. -/
theorem isExactFigure_ihom_iff (hD : IsStableCategory D)
    (x : (figures shape).obj ((ihom K).obj D)) :
    IsExactFigure x ↔ ∀ k, IsExactFigure ((figures shape).map (evalAt D k) x) := by
  have := hD.quasicategory
  obtain ⟨_ | _, s⟩ := x
  · exact ⟨isInitialExtension_evalAt hD, IsInitialExtension.of_evalAt⟩
  · have hs (k : K _⦋0⦌) : IsExactFigure ((figures shape).map (evalAt D k) ⟨true, s⟩) ↔
        IsZeroVertex D ((evalAt D k).app _ (SSet.yonedaEquiv s)) :=
      iff_of_eq (congrArg (IsZeroVertex D) (SSet.yonedaEquiv_comp s (evalAt D k)))
    exact ⟨fun h k => (hs k).2 (isZeroVertex_evalAt_app hD h k),
      fun h => isZeroVertex_of_evalAt fun k => (hs k).1 (h k)⟩

theorem figures_map_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : (figures shape).obj X) :
    (figures shape).map (f ≫ g) x = (figures shape).map g ((figures shape).map f x) :=
  ConcreteCategory.congr_hom ((figures shape).map_comp f g) x

/-- A family of functors keeps a figure when each member does. -/
theorem isExactFigure_flipHom_iff (hD : IsStableCategory D) (H : K ⟶ (ihom B).obj D)
    (x : (figures shape).obj B) : IsExactFigure ((figures shape).map (flipHom H) x) ↔
      ∀ k, IsExactFigure ((figures shape).map (homOfVertex (H.app _ k)) x) := by
  rw [isExactFigure_ihom_iff hD]
  refine forall_congr' fun k => ?_
  rw [← figures_map_comp, flipHom_comp_evalAt]

/-- Restriction of functors to a stable ∞-category is exact. -/
theorem isExactFunctor_pre (hD : IsStableCategory D) (e : K' ⟶ K) :
    IsExactFunctor ((MonoidalClosed.pre e).app D) := by
  have := hD.quasicategory
  refine (isExactFunctor_iff _).2 fun x hx => (isExactFigure_ihom_iff hD _).2 fun k => ?_
  rw [← figures_map_comp, pre_app_comp_evalAt]
  exact (isExactFigure_ihom_iff hD x).1 hx (e.app _ k)

/-- The functors to `D` that take the marked figures to zero objects and pushout squares. -/
def markedFunctors (X : Marked shape.{u}) (D : SSet.{u}) : ((ihom X.right).obj D).Subcomplex :=
  InfinityCat.fullSubcomplex _
    {G | ∀ t, IsExactFigure ((figures shape).map (homOfVertex G) (X.hom t))}

/-- The objects of the ∞-category of exact functors. -/
theorem mem_exactFunctors_iff {G : ((ihom F).obj D) _⦋0⦌} :
    G ∈ (exactFunctors F D).obj (op ⦋0⦌) ↔ IsExactFunctor (homOfVertex G) :=
  vertex_mem_fullSubcomplex_iff_pred _ _

/-- A functor is exact when it is a member of a family that is exact at all members. -/
theorem range_flipHom_le_exactFunctors [Quasicategory F] (hD : IsStableCategory D)
    {l : F ⟶ (ihom K).obj D} (hl : IsExactFunctor l) :
    Subcomplex.range (flipHom l) ≤ exactFunctors F D :=
  range_le_fullSubcomplex (P := {G | IsExactFunctor (homOfVertex G)}) _ fun k => by
    have := hD.quasicategory
    refine (isExactFunctor_iff _).2 fun x hx => (isExactFigure_flipHom_iff hD (flipHom l) x).1 ?_ k
    rw [flipHom_flipHom]
    exact (isExactFunctor_iff l).1 hl x hx

/-- **Every marked simplicial set has a stable hull**: a map to a stable ∞-category in which the
marked figures are zero objects and pushout squares, such that restriction along it is a trivial
fibration from the exact functors to the functors that respect the marks. -/
theorem exists_hull (X : Marked shape.{u}) : ∃ (F : SSet.{u}) (i : X.right ⟶ F),
    IsStableCategory F ∧ (∀ t, IsExactFigure ((figures shape).map i (X.hom t))) ∧
      ∀ {D : SSet.{u}}, IsStableCategory D →
        ∃ r : (exactFunctors F D : SSet.{u}) ⟶ markedFunctors X D,
          r ≫ (markedFunctors X D).ι = (exactFunctors F D).ι ≫ (MonoidalClosed.pre i).app D ∧
            ∀ {K' K : SSet.{u}} (e : K' ⟶ K) [Mono e], HasLiftingProperty e r := by
  obtain ⟨F, i, hF, hi, hlift⟩ := exists_relative_hull X
  have := hF.quasicategory
  refine ⟨F, i, hF, hi, fun {D} hD => ?_⟩
  have := hD.quasicategory
  let E := exactFunctors F D
  let M := markedFunctors X D
  have hE : Subcomplex.range (E.ι ≫ (MonoidalClosed.pre i).app D) ≤ M := by
    refine range_le_fullSubcomplex _ fun G t => ?_
    have hG := (isExactFunctor_iff _).1 (mem_exactFunctors_iff.1 G.2) _ (hi t)
    rw [← figures_map_comp] at hG
    exact (congrArg (fun g => IsExactFigure ((figures shape).map g (X.hom t)))
      (homOfVertex_pre_app_vertex i G.1)).mpr hG
  refine ⟨Subcomplex.lift _ hE, Subcomplex.lift_ι _ _, fun {K' K} e _ => ⟨fun {V H} sq => ?_⟩⟩
  obtain ⟨l, hl, hil, hle⟩ := hlift ((MonoidalClosed.pre e).app D) (isStableCategory_ihom K hD)
    (isStableCategory_ihom K' hD) (isExactFunctor_pre hD e) (isIsofibration_pre e)
    (flipHom (H ≫ M.ι)) (flipHom (V ≫ E.ι)) (fun t => (isExactFigure_flipHom_iff hD _ _).2 fun k =>
      (vertex_mem_fullSubcomplex_iff _).1 (H.app _ k).2 t)
    ((isExactFunctor_iff _).2 fun x hx => (isExactFigure_flipHom_iff hD _ _).2 fun k =>
      (isExactFunctor_iff _).1 (mem_exactFunctors_iff.1 (V.app _ k).2) x hx)
    (by
      rw [← comp_flipHom, ← flipHom_comp_pre, Category.assoc, ← Subcomplex.lift_ι _ hE,
        ← Category.assoc e, ← Category.assoc V, sq.w])
  refine ⟨⟨{ l := Subcomplex.lift (flipHom l) (range_flipHom_le_exactFunctors hD hl)
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · rw [← cancel_mono E.ι, Category.assoc, Subcomplex.lift_ι]
    exact flipHom_injective (by rw [comp_flipHom, flipHom_flipHom, hle])
  · rw [← cancel_mono M.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι]
    exact flipHom_injective (by rw [flipHom_comp_pre, flipHom_flipHom, hil])

/-- An equivalence of ∞-categories reflects equivalent objects. -/
theorem nonempty_hoIso_of_isEquivalence {X Y : SSet.{u}} {r : X ⟶ Y}
    (hr : InfinityCat.IsEquivalence r) {x y : X _⦋0⦌}
    (h : Nonempty (hoObj (r.app _ x) ≅ hoObj (r.app _ y))) : Nonempty (hoObj x ≅ hoObj y) := by
  obtain ⟨_, _, G, hG, -⟩ := hr
  obtain ⟨a⟩ := vertexIso_app_of_areNaturallyEquivalent hG x
  obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent hG y
  obtain ⟨c⟩ := nonempty_hoIso_map G h
  exact ⟨a ≪≫ c ≪≫ b.symm⟩

/-- **The universal property of the stable hull.** A functor that respects the marks extends to an
exact functor on the hull, and this is unique up to equivalence. -/
theorem exists_universal (X : Marked shape.{u}) : ∃ (F : SSet.{u}) (i : X.right ⟶ F),
    IsStableCategory F ∧ (∀ t, IsExactFigure ((figures shape).map i (X.hom t))) ∧
      ∀ {D : SSet.{u}}, IsStableCategory D →
        (∀ f : X.right ⟶ D, (∀ t, IsExactFigure ((figures shape).map f (X.hom t))) →
          ∃ G : F ⟶ D, IsExactFunctor G ∧ i ≫ G = f) ∧
        ∀ G G' : F ⟶ D, IsExactFunctor G → IsExactFunctor G' →
          Nonempty (hoObj (diagramVertex (i ≫ G)) ≅ hoObj (diagramVertex (i ≫ G'))) →
            Nonempty (hoObj (diagramVertex G) ≅ hoObj (diagramVertex G')) := by
  obtain ⟨F, i, hF, hi, h⟩ := exists_hull X
  refine ⟨F, i, hF, hi, fun {D} hD => ?_⟩
  have := hD.quasicategory
  obtain ⟨r, hr, hlift⟩ := h hD
  have hrv (v : (exactFunctors F D : SSet.{u}) _⦋0⦌) :
      (r.app _ v).1 = ((MonoidalClosed.pre i).app D).app _ v.1 :=
    congrArg (fun φ => φ.app _ v) hr
  refine ⟨fun f hf => ?_, fun G G' hG hG' hGG' => ?_⟩
  · have hf' : diagramVertex f ∈ (markedFunctors X D).obj (op ⦋0⦌) :=
      (vertex_mem_fullSubcomplex_iff _).2 fun t => by
        rw [homOfVertex_diagramVertex_eq]
        exact hf t
    have := hlift (⊥ : Subcomplex (Δ[0] : SSet.{u})).ι
    have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : Subcomplex (Δ[0] : SSet.{u})).ι r
      (SSet.yonedaEquiv.symm ⟨diagramVertex f, hf'⟩) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
    obtain ⟨⟨l, -, hl⟩⟩ := (this.sq_hasLift sq).exists_lift
    have hv : r.app _ (SSet.yonedaEquiv l) = ⟨diagramVertex f, hf'⟩ :=
      (SSet.yonedaEquiv_comp l r).symm.trans
        ((congrArg SSet.yonedaEquiv hl).trans (Equiv.apply_symm_apply _ _))
    refine ⟨homOfVertex (SSet.yonedaEquiv l).1, mem_exactFunctors_iff.1 (SSet.yonedaEquiv l).2, ?_⟩
    rw [← homOfVertex_pre_app_vertex, ← hrv, hv, homOfVertex_diagramVertex_eq]
  · have : Quasicategory (exactFunctors F D : SSet.{u}) :=
      quasicategory_fullSubcomplex {G | IsExactFunctor (homOfVertex G)}
    have : Quasicategory (markedFunctors X D : SSet.{u}) := quasicategory_fullSubcomplex _
    have hm {G : F ⟶ D} (hG : IsExactFunctor G) :
        diagramVertex G ∈ (exactFunctors F D).obj (op ⦋0⦌) :=
      mem_exactFunctors_iff.2 ((homOfVertex_diagramVertex_eq G).symm ▸ hG)
    have hrG {G : F ⟶ D} (hG : IsExactFunctor G) :
        (r.app _ ⟨diagramVertex G, hm hG⟩).1 = diagramVertex (i ≫ G) :=
      (hrv _).trans (pre_app_diagramVertex i G)
    refine nonempty_hoIso_map (exactFunctors F D).ι (nonempty_hoIso_of_isEquivalence
      (isEquivalence_of_trivialFibration r fun n => hlift _) (x := ⟨_, hm hG⟩) (y := ⟨_, hm hG'⟩)
      (vertexIso_fullSubcomplex ?_))
    rw [hrG hG, hrG hG']
    exact hGG'

end ComplementaryLemmas.StableHull
