import Canon.Bridge.Proofs.InfinityCat.Sifted.Restriction
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.PresentableTensor.FullEmbedding
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Maps preserving sifted colimits are determined by their restriction to generators

Let `f : C ⟶ D` be fully faithful with small source, dense, and with sifted slices.  Two maps out
of `D` into a quasicategory with small sifted colimits which preserve these colimits are naturally
equivalent as soon as their restrictions along `f` are: both are pointwise left extended, and
restriction is an equivalence on the pointwise left extended maps.

See more: Lurie, *Higher topos theory*, Lemma 5.5.8.14 and Proposition 4.3.2.15.

## Main results

* `InfinityCat.KanExtensions.isExtendedAt_proj_comp_inclBase`
* `InfinityCat.areNaturallyEquivalent_of_preservesSiftedColimits`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage homOfVertex diagramVertex)
open SSet.mapCollage (IsSource inclSource inclBase proj toBase)

universe w u

noncomputable section

namespace InfinityCat

variable {C D E : SSet.{u}} [SSet.Quasicategory C] [SSet.Quasicategory D] [SSet.Quasicategory E]
  {f : C ⟶ D}

open KanExtensions

/-- For a fully faithful map, a pointwise left extension to the collage gives one restricted to
the base. -/
theorem KanExtensions.isExtendedAt_proj_comp_inclBase (hf : IsFullyFaithful f)
    {K : mapCollage f ⟶ E} (hK : ∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) (d : D _⦋0⦌) :
    IsExtendedAt (IsSource f) (proj f ≫ inclBase f ≫ K) ((inclBase f).app _ d) := by
  have := SSet.mapCollage.quasicategory f
  have hu := isInvertibleTransformation_toBase hf K hK
  have hT : AreNaturallyEquivalent K (proj f ≫ inclBase f ≫ K) := by
    refine ⟨toBase f ≫ K, by rw [← Category.assoc, SSet.mapCollage.ι₀_toBase, Category.id_comp],
      by rw [← Category.assoc, SSet.mapCollage.ι₁_toBase, Category.assoc], fun x => ?_⟩
    by_cases hx : IsSource f x
    · obtain ⟨c, rfl⟩ : ∃ c, (inclSource f).app _ c = x :=
        ⟨_, SSet.mapCollage.inclSource_source f x fun i ↦ by
          obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact hx⟩
      have e : lift (SSet.const (X := (Δ[1] : SSet.{u})) ((inclSource f).app _ c)) (𝟙 _) =
          lift (SSet.const c) (𝟙 _) ≫ inclSource f ▷ Δ[1] := by
        ext d p <;> first | rfl | exact (NatTrans.naturality_apply (inclSource f) _ c).symm
      have h := hu c
      rw [reassoc_of% e]
      exact h
    · obtain ⟨d, rfl⟩ : ∃ d, (inclBase f).app _ d = x := ⟨_, exists_eq_inclBase f x hx⟩
      refine isInvertibleEdge_of_edge_eq
        (f := SSet.Edge.id (K.app _ ((inclBase f).app _ d))) ?_ (isInvertibleEdge_id _)
      have e : lift (SSet.const (X := (Δ[1] : SSet.{u})) ((inclBase f).app _ d)) (𝟙 _) =
          lift (SSet.const d) (𝟙 _) ≫ inclBase f ▷ Δ[1] := by
        ext n p <;> rfl
      rw [reassoc_of% e, reassoc_of% (SSet.mapCollage.inclBase_toBase (f := f)),
        CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
      exact (SSet.Edge.id_edge _).trans (congrArg (fun g => E.map g _)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))
  have hx : SSet.ι₁ ≫ sliceCylinder (IsSource f) ((inclBase f).app _ d) =
      SSet.const ((inclBase f).app _ d) := ι₁_sliceCylinder _ _
  have h := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hT hx).1
    (isColimitCocone_iff_isColimitCylinder.2 (hK d))
  exact isColimitCocone_iff_isColimitCylinder.1 h

/-- Maps preserving small sifted colimits which agree on dense generators with sifted slices are
naturally equivalent. -/
theorem areNaturallyEquivalent_of_preservesSiftedColimits [∀ n, Small.{w} (C.obj n)]
    (hD : HasSmallSimplices.{w} D) (hf : IsFullyFaithful f) (hsift : ∀ d, IsSifted (comma f d))
    (hdense : ∀ d, IsExtendedAt (IsSource f) (proj f) ((inclBase f).app _ d))
    (hE : HasSiftedColimits.{w} E) {F F' : D ⟶ E} (hF : PreservesSiftedColimits.{w} F)
    (hF' : PreservesSiftedColimits.{w} F') (h : AreNaturallyEquivalent (f ≫ F) (f ≫ F')) :
    AreNaturallyEquivalent F F' := by
  let Q : Set (((ihom D).obj E) _⦋0⦌) :=
    {v | ∀ d, IsExtendedAt (IsSource f) (proj f ≫ homOfVertex v) ((inclBase f).app _ d)}
  have hr : IsEquivalence ((fullSubcomplex _ Q).ι ≫ (pre f).app E) :=
    isEquivalence_restriction_of_extended f Q (hasColimitsAlong_of_isSifted f hD hsift hE)
      (isInvertibleTransformation_toBase hf)
      (fun K hK => fun d => by
        rw [SSet.homOfVertex_diagramVertex_eq]
        exact isExtendedAt_proj_comp_inclBase hf hK d)
      (fun _ hv => hv)
  have hmem : ∀ G : D ⟶ E, PreservesSiftedColimits.{w} G → diagramVertex G ∈ Q := fun G hG d => by
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact hG.isExtendedAt f hD (hsift d) (hdense d)
  let v : ∀ G : D ⟶ E, PreservesSiftedColimits.{w} G → (fullSubcomplex _ Q : SSet.{u}) _⦋0⦌ :=
    fun G hG => ⟨diagramVertex G, (vertex_mem_fullSubcomplex_iff _).2 (hmem G hG)⟩
  have hv : ∀ G hG, ((fullSubcomplex _ Q).ι ≫ (pre f).app E).app _ (v G hG) =
      diagramVertex (f ≫ G) := fun G hG => SSet.pre_app_diagramVertex f G
  have hiso := hr.isFullEmbedding.1.vertexIso_of_app (a := v F hF) (b := v F' hF') (by
    rw [hv F hF, hv F' hF']
    exact areNaturallyEquivalent_iff_vertexIso.1 h)
  exact areNaturallyEquivalent_iff_vertexIso.2
    (SSet.nonempty_hoIso_map (fullSubcomplex _ Q).ι hiso)

end InfinityCat

end
