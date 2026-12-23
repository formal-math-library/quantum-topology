import Canon.Bridge.Proofs.FactorizationHomology.Agree.Triangle
import Canon.Bridge.Proofs.InfinityCat.EquivalenceExtension.Cylinder
import Canon.Bridge.Proofs.InfinityCat.EquivalenceExtension.FinalPoint
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtended
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinalUlift
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.OfNerveSection

/-!
# Sections extend along equivalences

For an injective map of quasicategories over a nerve which is an equivalence on spaces of maps and
essentially surjective, every section on the source is equivalent to the restriction of one on
the target: a left Kan extension along the inclusion into the cylinder of the map exists, each
slice having a final point.

## Main results

* `Canon.NerveSection.exists_isEquivalentTo_pullback`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst)
open SSet (imageCylinder)

universe u

noncomputable section

namespace Canon.NerveSection

open RelativeExtension SSet.imageCylinder

variable {I : Type} [SmallCategory I] {L B : SSet.{0}} [SSet.Quasicategory L]
  [SSet.Quasicategory B] {f : L ⟶ B} (r : B ⟶ nerve I) {F : I ⥤ SSet.{u}}

/-- The slice of the source over a vertex at time `1`, in the universe of the diagram. -/
def sliceIndex (f : L ⟶ B) (b : B _⦋0⦌) :
    SSet.uliftFunctor.{u, 0}.obj
        (SSet.baseChange.complex f (SSet.overVertex.forget b) : SSet.{0}) ⟶
      (slice (X := SSet.uliftFunctor.{u, 0}.obj (imageCylinder f : SSet.{0}))
        (fun v ↦ IsSource f v.down) ⟨(inclBase f).app _ b⟩ : SSet.{u}) :=
  SSet.uliftFunctor.{u, 0}.map (toSlice f b) ≫ sliceUp (IsSource f) _

omit [SSet.Quasicategory L] [SSet.Quasicategory B] in
theorem isIso_sliceIndex [Mono f] (b : B _⦋0⦌) : IsIso (sliceIndex.{u} f b) := by
  unfold sliceIndex
  infer_instance

/-- A final point of the slice over a vertex equivalent to an image, in a larger universe. -/
theorem exists_finalPoint (hf : SSet.IsHomEquivalence f) (a : L _⦋0⦌) {b : B _⦋0⦌}
    (e : SSet.Edge (f.app _ a) b) (he : SSet.IsEquivalenceEdge_o e) :
    ∃ (T Z : SSet.{u}) (_ : IsTerminal T) (k₀ : T _⦋0⦌) (p : T ⟶ Z)
      (t : SSet.uliftFunctor.{u, 0}.obj
        (SSet.baseChange.complex f (SSet.overVertex.forget b) : SSet.{0}) ⟶ Z)
      (q : Z ⟶ SSet.uliftFunctor.{u, 0}.obj
        (SSet.baseChange.complex f (SSet.overVertex.forget b) : SSet.{0})),
      SSet.Quasicategory Z ∧ SSet.rightAnodyne p ∧ SSet.rightAnodyne t ∧ t ≫ q = 𝟙 _ ∧
        (q.app _ (p.app _ k₀)).down.1 = (SSet.overVertex.ofEdge e, a) := by
  obtain ⟨Z, t, q, p, hZ, ht, hp, htq, hqp⟩ := SSet.exists_finalPoint_pullback hf a e he
  refine ⟨_, _, Limits.IsTerminal.ofIso SSet.stdSimplex.isTerminalObj₀
    (SSet.stdSimplexUliftIso.{u} 0).symm, ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _)⟩,
    SSet.uliftFunctor.map p, SSet.uliftFunctor.map t, SSet.uliftFunctor.map q,
    SSet.quasicategory_uliftFunctor Z, SSet.rightAnodyne_uliftFunctor_map hp,
    SSet.rightAnodyne_uliftFunctor_map ht, ?_, hqp⟩
  rw [← Functor.map_comp, htq, CategoryTheory.Functor.map_id]

/-- An equivalence backwards. -/
theorem exists_inverse_edge {X : SSet.{u}} {x y : X _⦋0⦌} {e : SSet.Edge x y}
    (he : SSet.IsEquivalenceEdge_o e) : ∃ e' : SSet.Edge y x, SSet.IsEquivalenceEdge_o e' :=
  he.elim fun J ↦ ⟨J.inv, ⟨⟨e, J.invHomId, J.homInvId⟩⟩⟩

/-- A section on the source of an equivalence of quasicategories is equivalent to the restriction
of a section on the target. -/
theorem exists_isEquivalentTo_pullback [Mono f] [∀ c, SSet.Quasicategory (F.obj c)]
    (hf : SSet.IsHomEquivalence f) (hs : SSet.IsEssentiallySurjective f)
    (s : NerveSection (f ≫ r) F) :
    ∃ G : NerveSection r F, s.IsEquivalentTo (G.pullback f).app := by
  have : SSet.Quasicategory (imageCylinder f : SSet.{0}) := SSet.imageCylinder.quasicategory f
  let p₀ : (imageCylinder f : SSet.{0}) ⟶ nerve I := proj f ≫ r
  let P : (SSet.uliftFunctor.{u, 0}.obj (imageCylinder f : SSet.{0})) _⦋0⦌ → Prop :=
    fun v ↦ IsSource f v.down
  let Φ₀ : PartialSection (upMap.{u} p₀) F fun {m} σ ↦
      σ ∈ ((SSet.uliftFunctor.{u, 0}.obj (imageCylinder f : SSet.{0})).fullSubcomplex_o P).obj m :=
    PartialSection.ofNerveSection (j := inclSource f) s (inclSource_injective f)
      fun σ hσ ↦ exists_eq_inclSource f σ.down hσ
  have hcol : ∀ x, ¬ P x → ∃ (k : (slice P x : SSet.{u}) ⊗ Δ[1] ⟶
      F.obj (vertexObj (upMap.{u} p₀) x)) (z : (F.obj (vertexObj (upMap.{u} p₀) x)) _⦋0⦌),
      SSet.ι₀ ≫ k = sliceDiagram (upMap.{u} p₀) Φ₀ x (𝟙 _) ∧
        ∀ (c : I) (h : vertexObj (upMap.{u} p₀) x ⟶ c),
          SSet.IsColimitCylinder (k ≫ F.map h) ((F.map h).app _ z) := by
    rintro ⟨⟨⟨b, t⟩, hb⟩⟩ hx
    obtain rfl : t = timeConst 1 _ := SSet.stdSimplex.ext _ _ fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left hx
    obtain ⟨a, e, he⟩ := hs b
    obtain ⟨e', he'⟩ := exists_inverse_edge he
    obtain ⟨T, Z, hT, k₀, p, t, q, hZ, hp, ht, htq, -⟩ := exists_finalPoint.{u} hf a e' he'
    have := isIso_sliceIndex.{u} (f := f) b
    obtain ⟨k, z, hk₀, hk⟩ := SSet.exists_colimitCylinder_of_point hT k₀ p hp t ht q htq
      (sliceIndex f b ≫ sliceDiagram (upMap.{u} p₀) Φ₀ ⟨(inclBase f).app _ b⟩ (𝟙 _))
    let θ := sliceIndex.{u} f b
    have hθ : IsIso θ := this
    refine ⟨(@inv _ _ _ _ θ hθ) ▷ Δ[1] ≫ k, z, ?_, fun c h ↦ ?_⟩
    · exact (SSet.ι₀_comp_assoc _ _).trans
        ((congrArg (_ ≫ ·) hk₀).trans (@IsIso.inv_hom_id_assoc _ _ _ _ θ hθ _ _))
    · refine (congrArg (SSet.IsColimitCylinder · _) (Category.assoc _ _ _)).mpr ?_
      exact isColimitCylinder_precomp_of_isIso (@inv _ _ _ _ θ hθ) (hk (F.map h))
  obtain ⟨Φ, hΦ, hΦc⟩ := RelativeExtension.exists_extension Φ₀ hcol
  refine ⟨Φ.toNerveSection.pullback (inclBase f), Φ.toNerveSection.pullback (ofSource f),
    fun {m} x ↦ ?_, fun {m} x ↦ ?_, fun a ↦ ?_⟩
  · -- at time zero
    let y : (SSet.uliftFunctor.{u, 0}.obj (imageCylinder f : SSet.{0})).obj m :=
      ⟨(inclSource f).app m x⟩
    let w := RelativeExtension.mk (upMap.{u} p₀) y (𝟙 _)
    have hy : under w ∈
        ((SSet.uliftFunctor.{u, 0}.obj (imageCylinder f : SSet.{0})).fullSubcomplex_o P).obj m :=
      fun i ↦ inclSource_mem f x i
    show Φ.val _ w trivial = s.app x
    refine (hΦ _ w hy).trans ?_
    refine (PartialSection.ofNerveSection_val (p₀ := p₀) (j := inclSource f)
      s _ _ w hy x rfl).trans ?_
    show (F.map (eqToHom _ ≫ RelativeExtension.lastHom w)).app m (s.app x) = s.app x
    rw [RelativeExtension.lastHom_mk]
    exact (congrArg (fun v ↦ (F.map v).app m (s.app x)) (Category.id_comp (𝟙 _))).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) m) _)
  · -- at time one
    rfl
  · -- along the interval
    let b : B _⦋0⦌ := f.app _ a
    let x : (SSet.uliftFunctor.{u, 0}.obj (imageCylinder f : SSet.{0})) _⦋0⦌ :=
      ⟨(inclBase f).app _ b⟩
    let h := 𝟙 (vertexObj (upMap.{u} p₀) x)
    obtain ⟨T, Z, hT, k₀, p, t, q, hZ, hp, ht, htq, hqp⟩ :=
      exists_finalPoint.{u} hf a (SSet.Edge.id b)
        (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) rfl (SSet.isEquivalenceEdge_σ b))
    have := isIso_sliceIndex.{u} (f := f) b
    have hx : ¬ P x := fun hx ↦ absurd hx (show (1 : Fin 2) ≠ 0 by decide)
    have hk := isColimitCylinder_precomp_of_isIso (sliceIndex f b) (hΦc x hx _ h)
    have hl := SSet.isEquivalenceEdge_leg_of_point hT k₀ p hp t ht q htq hk
    let z := q.app _ (p.app _ k₀)
    let κ := (sliceIndex f b).app _ ((SSet.uliftFunctor.{u, 0}.obj
      (SSet.baseChange.complex f (SSet.overVertex.forget b) : SSet.{0})).σ 0 z)
    let w := (over (upMap.{u} p₀) (vertexObj (upMap.{u} p₀) x) : SSet.{u}).map
      (SSet.overVertex.collapseMap ⦋1⦌
        (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objMk₁.{u} (1 : Fin 3)))).op
      (extendOver (upMap.{u} p₀) h κ)
    have hw : (under w).down = (ofSource f).app (op ⦋1⦌)
        (L.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a,
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      have hz : z.down.1 = (SSet.overVertex.ofEdge (SSet.Edge.id b), a) := hqp
      refine Subtype.ext (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun i ↦ ?_))
      · show B.map _ (B.map _ z.down.1.1.1) = f.app _ (L.map _ a)
        rw [hz]
        show B.map _ (B.map _ (B.map (SimplexCategory.σ 0).op b)) = f.app _ (L.map _ a)
        rw [NatTrans.naturality_apply]
        simp only [← Functor.map_comp_apply]
        exact congrArg (fun g ↦ B.map g b)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
      · fin_cases i <;> rfl
    have : IsIso (RelativeExtension.lastHom w) := by
      let g := (SSet.overVertex.collapseMap ⦋1⦌
        (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objMk₁.{u} (1 : Fin 3)))).op
      obtain ⟨_, hq⟩ := exists_restrictHom_eq_eqToHom (upMap.{u} p₀) g κ.1.1 rfl
      have : IsIso (restrictHom (upMap.{u} p₀) g κ.1.1) := by
        rw [hq]
        infer_instance
      have : IsIso h := IsIso.id _
      have : IsIso (eqToHom (last_obj (upMap.{u} p₀) κ) ≫ h) := IsIso.comp_isIso
      rw [RelativeExtension.lastHom_map]
      show IsIso (restrictHom (upMap.{u} p₀) g κ.1.1 ≫
        RelativeExtension.lastHom (RelativeExtension.mk (upMap.{u} p₀) κ.1.1
          (eqToHom (last_obj (upMap.{u} p₀) κ) ≫ h)))
      rw [RelativeExtension.lastHom_mk]
      exact IsIso.comp_isIso
    have hl' : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val _ w trivial)) :=
      SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) rfl hl
    rw [PartialSection.val_eq_toNerveSection] at hl'
    exact isEquivalenceEdge_app_congr (s := Φ.toNerveSection) hw
      ((isEquivalenceEdge_map_iff (RelativeExtension.lastHom w) _).1 hl')

end Canon.NerveSection
