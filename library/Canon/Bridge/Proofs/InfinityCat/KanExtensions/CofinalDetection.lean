import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalCriterion
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.InvarianceDetection
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.InvarianceTransfer
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.TestSpaces

/-!
# Colimit invariance gives cofinality

Let a functor between quasicategories be cofinal for colimits.  Then so is the right fibration `q`
of a factorisation, and in a small quasicategory of spaces with the copowers by the slices and by
the fibre of `q` over `d` the equivalence of that fibre with a space of maps is homotopic to a
constant map.  So the fibre, and with it the comma simplicial set under `d`, is weakly
contractible.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1.

## Main results

* `InfinityCat.KanExtensions.isContractible_underSlices_of_isCofinalForColimits`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace InfinityCat.KanExtensions

variable {C D : SSet.{u}}

/-- A base change of a slice over a vertex to a Kan complex is a Kan complex. -/
theorem kanComplex_complex_overVertex [Quasicategory D] (f : C ⟶ D)
    (hC : IsRightFibration_o (toPt_o C)) (d : D _⦋0⦌) :
    KanComplex (baseChange.complex f (overVertex.forget d) : SSet.{u}) := by
  refine kanComplex_of_isRightFibration ?_
  rw [stdSimplex.isTerminalObj₀.hom_ext (toPt_o _)
    (((baseChange.complex f (overVertex.forget d)).ι ≫ snd _ _) ≫ toPt_o C)]
  exact ((isRightFibration_overVertex_forget d).of_isPullback
    (baseChange.isPullback f _).flip).comp hC

/-- A weak equivalence of Kan complexes that is homotopic to a constant has a contractible
source. -/
theorem isWeakEquivalence_toPt_of_homotopy_const {F M : SSet.{u}} [KanComplex F] [KanComplex M]
    {c : F ⟶ M} (hc : Canon.IsWeakEquivalence c) {v : M _⦋0⦌}
    (h : SSet.Homotopy c (const v)) : Canon.IsWeakEquivalence (toPt_o F) := by
  obtain ⟨g, hg, -⟩ := hc.exists_homotopy_inverse
  have e : toPt_o F ≫ (const v ≫ g) = const v ≫ g := by rw [← Category.assoc, comp_const]
  refine .of_isHomotopic (g := const v ≫ g) ?_ ?_
  · rw [e]
    exact ((Canon.IsHomotopic.of_homotopy h.h h.h₀ h.h₁).postcomp g).symm.trans hg
  · rw [stdSimplex.isTerminalObj₀.hom_ext (((const v : Δ[0] ⟶ M) ≫ g) ≫ toPt_o F) (𝟙 _)]
    rfl

/-- A simplicial set whose map to the point is a weak equivalence is contractible. -/
theorem isContractible_of_isWeakEquivalence_toPt {X : SSet.{u}}
    (h : Canon.IsWeakEquivalence (toPt_o X)) : X.IsContractible := by
  intro L hL
  have hb := (HigherCat.Bridge.isWeakEquivalence_iff _).1 h L
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from X) (toPt_o X)]
  refine ⟨fun g ↦ ?_, fun k k' e ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hb.2 (HigherCat.HomotopyClass.mk g)
    obtain ⟨k, rfl⟩ := HigherCat.HomotopyClass.mk_surjective c
    rw [HigherCat.HomotopyClass.precomp_mk] at hc
    exact ⟨k, HigherCat.HomotopyClass.mk_eq_mk_iff.1 hc⟩
  · refine HigherCat.HomotopyClass.mk_eq_mk_iff.1 (hb.1 ?_)
    rw [HigherCat.HomotopyClass.precomp_mk, HigherCat.HomotopyClass.precomp_mk]
    exact HigherCat.HomotopyClass.mk_eq_mk_iff.2 e

/-- The fibres of a right fibration along which colimit cocones restrict are weakly
contractible. -/
theorem isWeakEquivalence_toPt_vertexFibre_of_invariance {Z : SSet.{u}} [Quasicategory D]
    {q : Z ⟶ D} (hq : IsRightFibration_o q)
    (hinv : ∀ (E : SSet.{u}) [E.Quasicategory] (k : D ⊗ Δ[1] ⟶ E) (e : E _⦋0⦌),
      IsColimitCylinder k e → IsColimitCylinder (q ▷ Δ[1] ≫ k) e) (d : D _⦋0⦌) :
    Canon.IsWeakEquivalence (toPt_o (vertexFibre q (yonedaEquiv.symm d) : SSet.{u})) := by
  have : Quasicategory Z := have := hq.innerFibration; quasicategory_of_innerFibration q
  let F : SSet.{u} := vertexFibre q (yonedaEquiv.symm d)
  let i : F ⟶ Z := (vertexFibre q (yonedaEquiv.symm d)).ι
  have hpb : IsPullback (toPt_o F) i (const d : (Δ[0] : SSet.{u}) ⟶ D) q :=
    (yonedaEquiv_symm_zero d) ▸ (isPullback_vertexFibre q (yonedaEquiv.symm d)).flip
  have hF : IsRightFibration_o (toPt_o F) := hq.of_isPullback hpb.flip
  have : KanComplex F := kanComplex_of_isRightFibration hF
  have hΔ : IsRightFibration_o (toPt_o (Δ[0] : SSet.{u})) := fun _ _ _ ↦ by
    rw [stdSimplex.isTerminalObj₀.hom_ext (toPt_o (Δ[0] : SSet.{u})) (𝟙 _)]
    infer_instance
  -- the shapes, and the quasicategory of spaces with these copowers
  let G : D _⦋0⦌ ⊕ Z _⦋0⦌ ⊕ PUnit.{u + 1} → SSet.{u} :=
    Sum.elim
      (fun d' ↦ (baseChange.complex (const d : (Δ[0] : SSet.{u}) ⟶ D) (overVertex.forget d') :
        SSet.{u}))
      (Sum.elim (fun x ↦ (baseChange.complex i (overVertex.forget x) : SSet.{u})) fun _ ↦ F)
  have : ∀ j, KanComplex (G j) := by
    rintro (d' | x | _)
    · exact kanComplex_complex_overVertex _ hΔ d'
    · exact kanComplex_complex_overVertex i hF x
    · exact ‹KanComplex F›
  obtain ⟨z, w, c, hc⟩ := TestSpaces.exists_weakEquivalence_mapSpace G (.inr (.inr ⟨⟩))
  have hcol : ∀ z, HasColimitsAlong i (const z : F ⟶ SimplicialNerve (TestSpaces.Products G)) :=
    fun z x ↦ by
      obtain ⟨k, e, hk₀, hk⟩ := TestSpaces.exists_isColimitCylinder_const G (.inr (.inl x)) z
      exact ⟨k, e, hk₀.trans (by rw [comp_const, comp_const]; rfl), hk⟩
  have hE : ∀ H : (Δ[0] : SSet.{u}) ⟶ SimplicialNerve (TestSpaces.Products G),
      HasColimitsAlong (const d) H := fun H d' ↦ by
    rw [show H = const (yonedaEquiv H) from
      (yonedaEquiv.symm_apply_apply H).symm.trans (yonedaEquiv_symm_zero _)]
    obtain ⟨k, e, hk₀, hk⟩ :=
      TestSpaces.exists_isColimitCylinder_const G (.inl d') (yonedaEquiv H)
    exact ⟨k, e, hk₀.trans (by rw [comp_const, comp_const]; rfl), hk⟩
  have : KanComplex (SSet.mapSpace (SimplicialNerve (TestSpaces.Products G)) z w) :=
    kanComplex_homSpace_of_quasicategory z w
  obtain ⟨v, ⟨h⟩⟩ := exists_homotopy_const_of_invariance hq hpb hE (hcol z) (hcol w)
    (fun k e ↦ hinv _ k e) c
  exact isWeakEquivalence_toPt_of_homotopy_const hc h

/-- Under a functor that is cofinal for colimits every comma simplicial set under an object is
weakly contractible. -/
theorem isContractible_underSlices_of_isCofinalForColimits [Quasicategory D] {f : C ⟶ D}
    (hf : InfinityFoundations.IsCofinalForColimits f) (d : D _⦋0⦌) :
    (pullback f (InfinityFoundations.sliceUnderVertexForget d)).IsContractible := by
  obtain ⟨Z, i, q, -, hi, hq, hiq⟩ := exists_rightAnodyne_comp_isRightFibration f
  obtain ⟨b₀, c, hb, hc₀, hc₁, hc⟩ := exists_contraction_sliceUnderVertex d
  refine isContractible_of_isWeakEquivalence_toPt
    ((baseChange.isWeakEquivalence_toPt_iff_of_map
      (baseChange.isPullback (InfinityFoundations.sliceUnderVertexForget d) f).flip.isoPullback.hom
      (Canon.IsWeakEquivalence.of_isIso _)).1 ?_)
  exact (baseChange.isWeakEquivalence_toPt_complex_iff _
    (exists_lift_sliceUnderVertex d) hb hc₀ hc₁ hc hi hq hiq).2
      (isWeakEquivalence_toPt_vertexFibre_of_invariance hq
        (fun E _ k e hk ↦ isColimitCylinder_precomp_of_rightAnodyne_comp hf i hi q hiq hk) d)

end InfinityCat.KanExtensions
