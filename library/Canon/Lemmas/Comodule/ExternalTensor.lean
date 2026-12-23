/-
External tensor products of comodules and the representations of a product of groups.
-/
import Canon.Lemmas.ClassicalLanglands.Representation.PeterWeyl
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.ComoduleAction
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Canon.Lemmas.Comodule.Tannaka.MonoidalEndomorphism
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# External tensor products of comodules

For bialgebras `A` and `B` a comodule over `A` and one over `B` give one over `A ⊗ B`, the
external tensor product: the matrix coefficients are the tensors of the matrix coefficients.
Over an algebraically closed field the functionals act on a simple comodule through every
endomorphism, so an external product of simple comodules is simple. If the comodules of two
affine algebraic groups are semisimple, so are those of the product group, and its simple ones are
the external products of simple ones.

## Main results

* `FDComod.externalTensor`: the external tensor product.
* `FDComod.simple_externalTensor`: it is simple for simple factors.
* `FDComod.exists_iso_externalTensor`: every simple comodule over `A ⊗ B` is one.
* `FDComod.isActSemisimple_externalTensor`: semisimplicity of the product.
-/

open scoped TensorProduct

open CategoryTheory Coalgebra

universe u v w

noncomputable section

namespace FDComod

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Bialgebra k A] {B : Type w}
  [CommRing B] [Bialgebra k B]

variable (k A B) in
/-- The inclusion `a ↦ a ⊗ 1` as a map of bialgebras. -/
def includeLeftBialgHom : A →ₐc[k] A ⊗[k] B :=
  BialgHom.ofAlgHom Algebra.TensorProduct.includeLeft
    (AlgHom.ext fun a => by simp)
    (AlgHom.ext fun a => by
      change TensorProduct.map Algebra.TensorProduct.includeLeft.toLinearMap
          Algebra.TensorProduct.includeLeft.toLinearMap (comul (R := k) a) =
        comul (R := k) (a ⊗ₜ[k] (1 : B))
      rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      induction comul (R := k) a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      | tmul x y => simp)

variable (k A B) in
/-- The inclusion `b ↦ 1 ⊗ b` as a map of bialgebras. -/
def includeRightBialgHom : B →ₐc[k] A ⊗[k] B :=
  BialgHom.ofAlgHom Algebra.TensorProduct.includeRight
    (AlgHom.ext fun b => by simp)
    (AlgHom.ext fun b => by
      change TensorProduct.map Algebra.TensorProduct.includeRight.toLinearMap
          Algebra.TensorProduct.includeRight.toLinearMap (comul (R := k) b) =
        comul (R := k) ((1 : A) ⊗ₜ[k] b)
      rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      induction comul (R := k) b using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
      | tmul x y => simp)

/-- The left inclusion on elements. -/
theorem includeLeftBialgHom_apply (a : A) :
    (includeLeftBialgHom k A B).toCoalgHom a = a ⊗ₜ[k] (1 : B) :=
  rfl

/-- The right inclusion on elements. -/
theorem includeRightBialgHom_apply (b : B) :
    (includeRightBialgHom k A B).toCoalgHom b = (1 : A) ⊗ₜ[k] b :=
  rfl

/-- The external tensor product of two comodules, over the tensor product of the bialgebras. -/
abbrev externalTensor (M : FDComod k A) (N : FDComod k B) : FDComod k (A ⊗[k] B) :=
  tensorObj (corestrictObj (includeLeftBialgHom k A B).toCoalgHom M)
    (corestrictObj (includeRightBialgHom k A B).toCoalgHom N)

/-- The coefficients of an external product are the tensors of the coefficients. -/
theorem coeffMap_externalTensor (M : FDComod k A) (N : FDComod k B) (ξ : M →ₗ[k] k)
    (η : N →ₗ[k] k) (v : M) (w : N) :
    coeffMap (externalTensor M N) (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ η) (v ⊗ₜ[k] w) =
      coeffMap M ξ v ⊗ₜ[k] coeffMap N η w := by
  have hA : coeffMap (corestrictObj (includeLeftBialgHom k A B).toCoalgHom M) ξ v =
      coeffMap M ξ v ⊗ₜ[k] (1 : B) := by
    rw [coeffMap_apply, coeffMap_apply]
    change TensorProduct.lid k _ (ξ.rTensor _
      ((includeLeftBialgHom k A B).toCoalgHom.toLinearMap.lTensor M (M.coact v))) = _
    induction M.coact v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul m a => simp [includeLeftBialgHom_apply, TensorProduct.smul_tmul']
  have hB : coeffMap (corestrictObj (includeRightBialgHom k A B).toCoalgHom N) η w =
      (1 : A) ⊗ₜ[k] coeffMap N η w := by
    rw [coeffMap_apply, coeffMap_apply]
    change TensorProduct.lid k _ (η.rTensor _
      ((includeRightBialgHom k A B).toCoalgHom.toLinearMap.lTensor N (N.coact w))) = _
    induction N.coact w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul n b => simp [includeRightBialgHom_apply, TensorProduct.tmul_smul]
  rw [coeffMap_tensor, hA, hB, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The action of a tensor of functionals on an external product. -/
theorem act_externalTensor (M : FDComod k A) (N : FDComod k B) (φ : A →ₗ[k] k) (ψ : B →ₗ[k] k) :
    act (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ) (externalTensor M N) =
      TensorProduct.map (act φ M) (act ψ N) := by
  refine TensorProduct.ext' fun v w => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff k _).1 fun θ => ?_)
  obtain ⟨t, rfl⟩ := (TensorProduct.dualDistribEquiv k M N).surjective θ
  rw [map_sub, sub_eq_zero]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul ξ η =>
    have hθ : TensorProduct.dualDistribEquiv k M N (ξ ⊗ₜ[k] η) =
        LinearMap.mul' k k ∘ₗ TensorProduct.map ξ η := TensorProduct.ext' fun a b => by
      simp
    rw [hθ]
    refine (apply_act (externalTensor M N) _ _ _).trans ?_
    rw [coeffMap_externalTensor]
    simp [apply_act]

variable [IsAlgClosed k]

attribute [local instance] actModule regModule in
/-- The functionals act on a simple comodule through every endomorphism. -/
theorem exists_act_eq_of_simple (M : FDComod k A) [Simple M] (f : M →ₗ[k] M) :
    ∃ φ : A →ₗ[k] k, act φ M = f := by
  classical
  set b := Module.finBasis k M
  have hinj : Function.Injective (coeffTensor M) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    let W : PUnit.{1} → FDComod k A := fun _ => M
    have hW : ∀ i j, Nonempty (W i ≅ W j) → i = j := fun _ _ _ => rfl
    have : ∀ j, Simple (W j) := fun _ => ‹Simple M›
    obtain ⟨c, rfl⟩ : ∃ c : Fin (Module.finrank k M) → M,
        ∑ i, b.coord i ⊗ₜ[k] c i = t := by
      clear ht
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul ξ v => exact ⟨fun i => ξ (b i) • v, by
          simp_rw [← TensorProduct.smul_tmul]
          rw [← TensorProduct.sum_tmul, b.sum_dual_apply_smul_coord]⟩
      | add x y hx hy =>
        obtain ⟨c, rfl⟩ := hx
        obtain ⟨d, rfl⟩ := hy
        exact ⟨c + d, by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
    let x : Π₀ t : Σ j, Fin (Module.finrank k (W j)), W t.1 :=
      ∑ i, DFinsupp.single (⟨PUnit.unit, i⟩ : Σ j, Fin (Module.finrank k (W j))) (c i)
    have hx : basisCoeff W x = 0 := by
      rw [map_sum] at ht
      refine (map_sum (basisCoeff W) _ _).trans
        ((Finset.sum_congr rfl fun i _ => ?_).trans ht)
      simp only [basisCoeff]
      erw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_single]
      rfl
    have hx0 : x = 0 := injective_basisCoeff W hW (hx.trans (map_zero _).symm)
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : c i = 0 := by
      have := DFinsupp.ext_iff.1 hx0 (⟨PUnit.unit, i⟩ : Σ j, Fin (Module.finrank k (W j)))
      simpa [x, DFinsupp.single_apply] using this
    rw [hi, TensorProduct.tmul_zero]
  obtain ⟨φ, hφ⟩ := LinearMap.dualMap_surjective_of_injective (K := k)
    (V₁ := Module.Dual k M ⊗[k] M) (V₂ := A) hinj
    (TensorProduct.lift ((LinearMap.lcomp k k f : Module.Dual k M →ₗ[k] Module.Dual k M)))
  refine ⟨φ, LinearMap.ext fun v => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ξ => ?_)⟩
  rw [map_sub, sub_eq_zero, apply_act]
  simpa using LinearMap.congr_fun hφ (ξ ⊗ₜ[k] v)

/-- An external product of simple comodules is simple. -/
theorem simple_externalTensor (M : FDComod k A) (N : FDComod k B) [Simple M] [Simple N] :
    Simple (externalTensor M N) := by
  have : Nontrivial M :=
    Module.nontrivial_of_finrank_pos (R := k) (Nat.pos_of_ne_zero (finrank_ne_zero_of_simple M))
  have : Nontrivial N :=
    Module.nontrivial_of_finrank_pos (R := k) (Nat.pos_of_ne_zero (finrank_ne_zero_of_simple N))
  have hall : ∀ F : M ⊗[k] N →ₗ[k] M ⊗[k] N, ∀ W : Submodule k (externalTensor M N),
      (∀ φ, ∀ x ∈ W, act φ (externalTensor M N) x ∈ W) → ∀ x ∈ W, F x ∈ W := by
    intro F W hW x hx
    obtain ⟨t, rfl⟩ := (homTensorHomEquiv k M N M N).surjective F
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq =>
      rw [map_add, LinearMap.add_apply]
      exact W.add_mem hp hq
    | tmul f g =>
      obtain ⟨φ, rfl⟩ := exists_act_eq_of_simple M f
      obtain ⟨ψ, rfl⟩ := exists_act_eq_of_simple N g
      rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply, ← act_externalTensor]
      exact hW _ x hx
  have : Nontrivial (externalTensor M N) :=
    Module.nontrivial_of_finrank_pos (R := k) (by
      rw [Module.finrank_tensorProduct]
      exact Nat.mul_pos Module.finrank_pos Module.finrank_pos)
  refine simple_of_forall_act_stable _ fun W hW => ?_
  rcases eq_or_ne W ⊥ with h | h
  · exact .inl h
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨θ, hθ⟩ := Module.Projective.exists_dual_ne_zero k hx0
  refine .inr (eq_top_iff.2 fun y _ => ?_)
  have := hall ((θ x)⁻¹ • θ.smulRight y) W hW x hx
  simpa [hθ] using this

end FDComod

namespace FDComod

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [HopfAlgebra k A]
  {B : Type w} [CommRing B] [HopfAlgebra k B] (hA : ∀ M : FDComod k A, IsActSemisimple M)
  (hB : ∀ N : FDComod k B, IsActSemisimple N)

/-- The simple external products. -/
private abbrev simplePairs (k : Type u) [Field k] (A : Type v) [CommRing A] [HopfAlgebra k A]
    (B : Type w) [CommRing B] [HopfAlgebra k B] :=
  {P : FDComod k A × FDComod k B // Simple P.1 ∧ Simple P.2}

include hA hB

omit [IsAlgClosed k] in
/-- The coefficients of the simple external products span. -/
theorem iSup_coeffSpan_externalTensor :
    ⨆ P : simplePairs k A B, coeffSpan (externalTensor P.1.1 P.1.2) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add p q hp hq =>
    exact Submodule.add_mem _ (hp Submodule.mem_top) (hq Submodule.mem_top)
  | tmul a b =>
    obtain ⟨M, hM⟩ := exists_mem_coeffSpan (k := k) a
    obtain ⟨N, hN⟩ := exists_mem_coeffSpan (k := k) b
    have ha := coeffSpan_le_iSup (W := fun Z : {Z : FDComod k A // Simple Z} => Z.1)
      (fun Z hZ => ⟨⟨Z, hZ⟩, ⟨Iso.refl _⟩⟩) M (hA M) hM
    have hb := coeffSpan_le_iSup (W := fun Z : {Z : FDComod k B // Simple Z} => Z.1)
      (fun Z hZ => ⟨⟨Z, hZ⟩, ⟨Iso.refl _⟩⟩) N (hB N) hN
    have key := Submodule.apply_mem_map₂ (TensorProduct.mk k A B) ha hb
    rw [Submodule.map₂_iSup_left] at key
    refine SetLike.le_def.1 (iSup_le fun Z => ?_) key
    rw [Submodule.map₂_iSup_right]
    refine iSup_le fun Z' => ?_
    rw [coeffSpan, coeffSpan, Submodule.map₂_iSup_left]
    refine iSup_le fun ξ => ?_
    rw [Submodule.map₂_iSup_right]
    refine iSup_le fun η => Submodule.map₂_le.2 ?_
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    refine Submodule.mem_iSup_of_mem ⟨(Z.1, Z'.1), Z.2, Z'.2⟩ ?_
    rw [TensorProduct.mk_apply, ← coeffMap_externalTensor]
    exact coeffMap_mem_coeffSpan _ _ _

/-- The comodules of a product of two groups with semisimple comodules are semisimple. -/
theorem isActSemisimple_externalTensor (Z : FDComod k (A ⊗[k] B)) : IsActSemisimple Z := by
  refine IsActSemisimple.of_coeffSpan_le (fun P : simplePairs k A B => externalTensor P.1.1 P.1.2)
    (fun P W hW => ?_) Z (iSup_coeffSpan_externalTensor hA hB ▸ le_top)
  have := P.2.1
  have := P.2.2
  have := simple_externalTensor P.1.1 P.1.2
  rcases eq_bot_or_eq_top_of_simple _ W hW with h | h
  · exact ⟨⊤, h ▸ isCompl_bot_top, fun _ _ _ => Submodule.mem_top⟩
  · exact ⟨⊥, h ▸ isCompl_top_bot, fun φ x hx => by simp [(Submodule.mem_bot k).1 hx]⟩

/-- **Every simple comodule over a tensor product is an external product of simple ones.** -/
theorem exists_iso_externalTensor (Z : FDComod k (A ⊗[k] B)) [Simple Z] :
    ∃ (M : FDComod k A) (N : FDComod k B), Simple M ∧ Simple N ∧
      Nonempty (Z ≅ externalTensor M N) := by
  obtain ⟨⟨⟨M, N⟩, hM, hN⟩, i, r, hir⟩ := exists_retract_of_iSup_coeffSpan_eq_top
    (fun P : simplePairs k A B => externalTensor P.1.1 P.1.2)
    (fun P => isActSemisimple_externalTensor hA hB _) (iSup_coeffSpan_externalTensor hA hB) Z
  have := simple_externalTensor M N
  have hi : i ≠ 0 := fun h => id_nonzero Z (by rw [← hir, h, Limits.zero_comp])
  have : Mono i := mono_of_mono_fac hir
  have := isIso_of_mono_of_nonzero hi
  exact ⟨M, N, hM, hN, ⟨asIso i⟩⟩

end FDComod
