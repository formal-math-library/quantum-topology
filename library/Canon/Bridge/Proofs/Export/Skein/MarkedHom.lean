import Canon.Bridge.Proofs.Skein.Marked.Bridge
import Canon.Bridge.Proofs.Skein.Marked.ClassEquiv
import Canon.Bridge.Proofs.Skein.Marked.CrossingDown
import Canon.Bridge.Proofs.Skein.Marked.TrivialLoop

/-!
# The skein algebra of marked links mapped to that of tangles

When the marked points are dual to the end points, the correspondence of classes of links gives a
homomorphism of the skein algebra of marked links to the skein algebra of the punctured surface.

## Main results

* `Export.exists_markedSkeinHom`: the homomorphism, with its values on links.
-/

noncomputable section

open Set Canon Canon.Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Export

/-- For dual marks the skein algebra of marked links maps to the skein algebra of tangles, the
class of a link going to the class of its tangles. -/
theorem exists_markedSkeinHom {S : Canon.MarkedSurface} {B : Set S.carrier} (hB : IsDual S B)
    (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (ho : S.orientation = o.toOther)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ φ : Skein.MarkedSkeinModule o B R A →ₐ[R] S.MarkedSkeinAlgebra R A,
      ∀ L : Skein.MarkedLink (𝓡∂ 2) B,
        φ (Skein.MarkedSkeinModule.mk o R A L) =
          tangleSkein R A (classEquiv hB) (Skein.MarkedLinkClass.mk L) := by
  set e := classEquiv hB
  have he : IsAxisCorrespondence hB e := fun _ _ _ _ h hT hL => classEquiv_mk hB h hL hT
  have htriple := tangleSkein_of_isSkeinTriple R A e (o := o)
    fun Lp L0 Li h => exists_kauffmanTriple_of_isSkeinTriple o ho hB he h
  let lin : Skein.MarkedSkeinModule o B R A →ₗ[R] S.MarkedSkeinAlgebra R A :=
    Submodule.liftQ _ (Finsupp.linearCombination R (tangleSkein R A e)) (Submodule.span_le.2 (by
      rintro _ (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
      · simp [htriple Lp L0 Li h]
      · have hu := tangleSkein_eq_of_isTrivialUnion hB o ho R A e he L L' h
        simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul,
          Finsupp.linearCombination_single, smul_smul, one_smul, hu]
        module))
  have hlin : ∀ L, lin (Skein.MarkedSkeinModule.mk o R A L) =
      tangleSkein R A e (Skein.MarkedLinkClass.mk L) :=
    fun L => (Finsupp.linearCombination_single R (v := tangleSkein R A e) 1 _).trans (one_smul R _)
  have hone : lin 1 = 1 := by
    rw [Skein.MarkedSkeinModule.one_eq_mk, hlin]
    exact map_one (tangleSkein R A e)
  refine ⟨AlgHom.ofLinearMap lin hone fun x y => ?_, hlin⟩
  induction (Skein.MarkedSkeinModule.span_range_mk (B := B) o R A ▸ Submodule.mem_top :
      x ∈ Submodule.span R (range (Skein.MarkedSkeinModule.mk o R A))) using
      Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, rfl⟩ := hx
    induction (Skein.MarkedSkeinModule.span_range_mk (B := B) o R A ▸ Submodule.mem_top :
        y ∈ Submodule.span R (range (Skein.MarkedSkeinModule.mk o R A))) using
        Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L', rfl⟩ := hy
      rw [Skein.MarkedSkeinModule.mk_mul_mk, hlin, hlin, hlin, ← map_mul]
      rfl
    | zero => simp
    | add y y' _ _ ih ih' => rw [mul_add, map_add, ih, ih', map_add, mul_add]
    | smul r y _ ih => rw [mul_smul_comm, map_smul, ih, map_smul, mul_smul_comm]
  | zero => simp
  | add x x' _ _ ih ih' => rw [add_mul, map_add, ih, ih', map_add, add_mul]
  | smul r x _ ih => rw [smul_mul_assoc, map_smul, ih, map_smul, smul_mul_assoc]

end Export

end
