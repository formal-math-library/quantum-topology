import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Weights of comodules over a diagonalizable coalgebra

Let `C` be a coalgebra with a basis `b` of group-like elements, for example the coordinate ring of a
split torus. A right comodule `M` over `C` is the direct sum of its weight parts, on which the
coaction is `m ↦ m ⊗ b i`.

* `ComplementaryLemmas.SatakeTower.weightPart b P i`: the projection of `M` to the part of weight `i`.
* `ComplementaryLemmas.SatakeTower.exists_finset_weightPart`: a finitely generated comodule is the sum of
  finitely many weight parts.
-/

open TensorProduct Coalgebra

noncomputable section

namespace ComplementaryLemmas.SatakeTower

variable {R C M N ι : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (b : Module.Basis ι R C)

/-- The projection of a comodule to its part of weight `i`: the coaction, followed by the coordinate
at `b i`. -/
def weightPart (P : RightComodule R C M) (i : ι) : M →ₗ[R] M :=
  TensorProduct.rid R M ∘ₗ (b.coord i).lTensor M ∘ₗ P.coact

variable {b}

/-- The projection to the part of weight `i` at an element. -/
theorem weightPart_apply (P : RightComodule R C M) (i : ι) (m : M) :
    weightPart b P i m = TensorProduct.rid R M ((b.coord i).lTensor M (P.coact m)) :=
  rfl

/-- Maps of comodules commute with the projections to the weight parts. -/
theorem weightPart_comp {P : RightComodule R C M} {Q : RightComodule R C N} {f : M →ₗ[R] N}
    (hf : Q.coact ∘ₗ f = f.rTensor C ∘ₗ P.coact) (i : ι) (m : M) :
    weightPart b Q i (f m) = f (weightPart b P i m) := by
  have h : Q.coact (f m) = f.rTensor C (P.coact m) := LinearMap.congr_fun hf m
  rw [weightPart_apply, weightPart_apply, h]
  induction P.coact m using TensorProduct.induction_on with
  | zero => simp
  | tmul m c => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The projection to the part of weight `i` fixes the elements of weight `i`. -/
theorem weightPart_of_coact_eq {P : RightComodule R C M} {i : ι} {m : M}
    (h : P.coact m = m ⊗ₜ b i) : weightPart b P i m = m := by
  rw [weightPart_apply, h]
  simp

omit [Coalgebra R C] in
/-- The coordinate at `b i`, read as a multiple of `b i`. -/
private theorem lTensor_toSpanSingleton_coord (i : ι) (x : M ⊗[R] C) :
    ((LinearMap.toSpanSingleton R C (b i)) ∘ₗ b.coord i).lTensor M x =
      TensorProduct.rid R M ((b.coord i).lTensor M x) ⊗ₜ b i := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
  | tmul m c => simp [smul_tmul]

variable (hb : ∀ i, IsGroupLikeElem R (b i)) (P : RightComodule R C M)
include hb

/-- The part of weight `i` consists of elements of weight `i`. -/
theorem coact_weightPart (i : ι) (m : M) :
    P.coact (weightPart b P i m) = weightPart b P i m ⊗ₜ b i := by
  have h₁ (x : M ⊗[R] C) : P.coact (TensorProduct.rid R M ((b.coord i).lTensor M x)) =
      (TensorProduct.rid R C ∘ₗ (b.coord i).lTensor C).lTensor M
        (TensorProduct.assoc R M C C (P.coact.rTensor C x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m c =>
      simp only [LinearMap.lTensor_tmul, rid_tmul, map_smul, LinearMap.rTensor_tmul]
      induction P.coact m using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_tmul, smul_add, hx, hy]
      | tmul m c => simp
  have h₂ : (TensorProduct.rid R C ∘ₗ (b.coord i).lTensor C) ∘ₗ comul =
      (LinearMap.toSpanSingleton R C (b i)) ∘ₗ b.coord i := by
    classical
    refine b.ext fun j => ?_
    simp only [LinearMap.comp_apply, (hb j).comul_eq_tmul_self, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, rid_tmul, LinearMap.toSpanSingleton_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · simp
  have h₃ : TensorProduct.assoc R M C C (P.coact.rTensor C (P.coact m)) =
      comul.lTensor M (P.coact m) := LinearMap.congr_fun P.coassoc m
  rw [weightPart_apply, h₁, h₃, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h₂,
    lTensor_toSpanSingleton_coord]

/-- The projection to the part of weight `i`, applied after the coaction. -/
theorem rTensor_weightPart (i : ι) (m : M) :
    (weightPart b P i).rTensor C (P.coact m) = weightPart b P i m ⊗ₜ b i := by
  have h₁ (x : M ⊗[R] C) : (weightPart b P i).rTensor C x =
      (TensorProduct.lid R C ∘ₗ (b.coord i).rTensor C).lTensor M
        (TensorProduct.assoc R M C C (P.coact.rTensor C x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m c =>
      simp only [LinearMap.rTensor_tmul, weightPart_apply]
      induction P.coact m using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
      | tmul m c => simp [smul_tmul]
  have h₂ : (TensorProduct.lid R C ∘ₗ (b.coord i).rTensor C) ∘ₗ comul =
      (LinearMap.toSpanSingleton R C (b i)) ∘ₗ b.coord i := by
    classical
    refine b.ext fun j => ?_
    simp only [LinearMap.comp_apply, (hb j).comul_eq_tmul_self, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, lid_tmul, LinearMap.toSpanSingleton_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · simp
  have h₃ : TensorProduct.assoc R M C C (P.coact.rTensor C (P.coact m)) =
      comul.lTensor M (P.coact m) := LinearMap.congr_fun P.coassoc m
  rw [h₁, h₃, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h₂,
    lTensor_toSpanSingleton_coord, weightPart_apply]

/-- A finitely generated comodule is the sum of finitely many weight parts. -/
theorem exists_finset_weightPart [Module.Finite R M] : ∃ S : Finset ι,
    (∀ i ∉ S, ∀ m, weightPart b P i m = 0) ∧ ∀ m, ∑ i ∈ S, weightPart b P i m = m := by
  classical
  let w (m : M) : ι →₀ M := TensorProduct.equivFinsuppOfBasisRight b (P.coact m)
  have hw (m : M) (i : ι) : w m i = weightPart b P i m :=
    TensorProduct.equivFinsuppOfBasisRight_apply b _ i
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let S : Finset ι := s.biUnion fun m => (w m).support
  have hS (i : ι) (hi : i ∉ S) : weightPart b P i = 0 := by
    refine LinearMap.ext_on hs fun m hm => ?_
    rw [← hw, LinearMap.zero_apply]
    by_contra h
    exact hi (Finset.mem_biUnion.2 ⟨m, hm, Finsupp.mem_support_iff.2 h⟩)
  refine ⟨S, fun i hi m => LinearMap.congr_fun (hS i hi) m, fun m => ?_⟩
  have h₁ : P.coact m = (w m).sum fun i x => x ⊗ₜ b i := by
    rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    exact ((TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply _).symm
  have h₂ : (w m).sum (fun _ x => x) = m := by
    refine Eq.trans ?_ (LinearMap.congr_fun P.coact_counit m)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁, Finsupp.sum, Finsupp.sum, map_sum]
    refine Eq.trans ?_ (map_sum (TensorProduct.rid R M) _ _).symm
    exact Finset.sum_congr rfl fun i _ => by simp [(hb i).counit_eq_one]
  refine Eq.trans ?_ h₂
  rw [Finsupp.sum_of_support_subset (s := S) (w m) (fun i hi => ?_) _ fun _ _ => rfl]
  · exact Finset.sum_congr rfl fun i _ => (hw m i).symm
  · by_contra h
    exact (Finsupp.mem_support_iff.1 hi) ((hw m i).trans (by rw [hS i h, LinearMap.zero_apply]))

end ComplementaryLemmas.SatakeTower
