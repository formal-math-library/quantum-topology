import Canon.DAHA.RankOne.InducedModule
import Canon.Lemmas.DAHA.RankOne.TrivialCharacter

/-!
# The nonsymmetric module as a tensor product

The nonsymmetric module of a module `M` over the symmetric part `A_q^{ℤ/2}` of the quantum torus is
given by relations in `(A_q ⋊ ℤ/2) ⊗ M`.  Its universal property is that of the tensor product over
`A_q^{ℤ/2} ⋊ ℤ/2`, with `s` acting trivially on `M`, and also that of `A_q ⊗ M` over `A_q^{ℤ/2}`.
Its left fractions have the universal property of the extension of scalars to `D_q`.

## Main results

* `Checks.existsUnique_inducedModule_of_balanced`: the tensor product over `A_q^{ℤ/2} ⋊ ℤ/2`.
* `Checks.existsUnique_inducedModule_of_torus_balanced`: the tensor product over `A_q^{ℤ/2}`.
* `Checks.existsUnique_oreLocalization`: left fractions of modules are an extension of scalars.
* `Checks.existsUnique_localizedInducedModule`: the case of the nonsymmetric module.
-/

open Skein DAHA.RankOne
open scoped TensorProduct

noncomputable section

namespace Checks

section Tensor

variable {R : Type*} [CommRing R] {q : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
  (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M)
  {P : Type*} [AddCommGroup P]

/-- An element `b` times the image of `m` in the nonsymmetric module is the class of `b ⊗ m`. -/
theorem smul_toInducedModule_eq_mkQ (b : CrossedProduct R q) (m : M) :
    b • toInducedModule ρ m = (inducedRelations ρ).mkQ (b ⊗ₜ[R] m) := by
  change b • (inducedRelations ρ).mkQ ((1 : CrossedProduct R q) ⊗ₜ[R] m) = _
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **The nonsymmetric module is the tensor product over `A_q^{ℤ/2} ⋊ ℤ/2`**, with `s` acting
trivially on `M`: each balanced map of two variables comes from one map on the module. -/
theorem existsUnique_inducedModule_of_balanced (β : CrossedProduct R q →+ M →+ P)
    (hw : ∀ (b : CrossedProduct R q) (w : QuantumTorus.symmetricSubalgebra q detForm) (m : M),
      β (b * ofTorus q w) m = β b (ρ w m))
    (hs : ∀ (b : CrossedProduct R q) (m : M), β (b * s q) m = β b m) :
    ∃! f : InducedModule ρ →+ P, ∀ b m, f (b • toInducedModule ρ m) = β b m := by
  have hr : ∀ (r : R) (b : CrossedProduct R q) (m : M), β (r • b) m = β b (r • m) := by
    intro r b m
    have h := hw b (algebraMap R _ r) m
    rwa [AlgHom.commutes, Module.algebraMap_end_apply, Subalgebra.coe_algebraMap, AlgHom.commutes,
      ← Algebra.commutes, ← Algebra.smul_def] at h
  let g₀ : CrossedProduct R q ⊗[R] M →+ P := TensorProduct.liftAddHom β hr
  have hg₀ : ∀ b m, g₀ (b ⊗ₜ m) = β b m := fun _ _ => rfl
  have hker : ∀ x ∈ inducedRelations ρ, ∀ c : CrossedProduct R q, g₀ (c • x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro c
      rcases hy with ⟨b, w, m, rfl⟩ | ⟨b, m, rfl⟩
      · rw [smul_sub, map_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', hg₀, hg₀,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, hw, sub_self]
      · rw [smul_sub, map_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', hg₀, hg₀,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, hs, sub_self]
    | zero => intro c; rw [smul_zero, map_zero]
    | add y z _ _ hy hz => intro c; rw [smul_add, map_add, hy c, hz c, add_zero]
    | smul a y _ hy => intro c; rw [← mul_smul]; exact hy _
  have hmk := smul_toInducedModule_eq_mkQ ρ (q := q)
  let g : InducedModule ρ →+ P := QuotientAddGroup.lift (inducedRelations ρ).toAddSubgroup g₀
    fun x hx => by simpa using hker x hx 1
  have hg : ∀ y, g ((inducedRelations ρ).mkQ y) = g₀ y := fun _ => rfl
  refine ⟨g, fun b m => by rw [hmk, hg, hg₀], fun f hf => AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (inducedRelations ρ).mkQ_surjective x
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul b m => rw [← hmk, hf, hmk, hg, hg₀]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- **The nonsymmetric module is `A_q ⊗ M` over `A_q^{ℤ/2}`**: each balanced map on `A_q` and `M`
comes from one map on the module. -/
theorem existsUnique_inducedModule_of_torus_balanced (β : QuantumTorus R q detForm →+ M →+ P)
    (hw : ∀ (a : QuantumTorus R q detForm) (w : QuantumTorus.symmetricSubalgebra q detForm) (m : M),
      β (a * w) m = β a (ρ w m)) :
    ∃! f : InducedModule ρ →+ P, ∀ a m, f (ofTorus q a • toInducedModule ρ m) = β a m := by
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let total : CrossedProduct R q →+ QuantumTorus R q detForm :=
    { toFun := fun b => b.coeff 1 + b.coeff σ
      map_zero' := by simp
      map_add' := fun a b => by simp [add_add_add_comm] }
  have htot : ∀ b, total b = b.coeff 1 + b.coeff σ := fun _ => rfl
  have h1 : ∀ a, total (ofTorus q a) = a := fun a => by
    rw [htot, ofTorus_apply]
    simp [σ, SkewMonoidAlgebra.coeff_single]
  have h2 : ∀ b, total (b * s q) = total b := fun b => by
    rw [htot, coeff_mul_s, coeff_mul_s, one_mul, show σ * Multiplicative.ofAdd 1 = 1 by decide,
      add_comm, ← htot]
  have h3 : ∀ (b : CrossedProduct R q) (w : QuantumTorus.symmetricSubalgebra q detForm),
      total (b * ofTorus q w) = total b * w := fun b w => by
    rw [htot, coeff_mul_ofTorus q b _ w.2, coeff_mul_ofTorus q b _ w.2, ← add_mul, ← htot]
  obtain ⟨f, hf, hu⟩ := existsUnique_inducedModule_of_balanced ρ (β.comp total)
    (fun b w m => by rw [AddMonoidHom.comp_apply, h3, hw]; rfl)
    fun b m => by rw [AddMonoidHom.comp_apply, h2]; rfl
  refine ⟨f, fun a m => by rw [hf, AddMonoidHom.comp_apply, h1], fun f' hf' => hu f' fun b m => ?_⟩
  have hfix : s q • toInducedModule ρ m = toInducedModule ρ m := by
    rw [smul_toInducedModule_eq_mkQ, ← one_smul (CrossedProduct R q) (toInducedModule ρ m),
      smul_toInducedModule_eq_mkQ, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact Submodule.subset_span (Or.inr ⟨1, m, by rw [one_mul]⟩)
  have hb : b = ofTorus q (b.coeff 1) + ofTorus q (b.coeff σ) * s q := by
    ext g
    rw [SkewMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_s, ofTorus_apply, ofTorus_apply]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd with hg | hg
    · obtain rfl : g = 1 := hg
      simp [σ, SkewMonoidAlgebra.coeff_single]
    · obtain rfl : g = σ := hg
      simp [σ, SkewMonoidAlgebra.coeff_single, show Multiplicative.ofAdd (1 : ZMod 2) *
        Multiplicative.ofAdd 1 = 1 by decide]
  conv_lhs => rw [hb]
  rw [add_smul, mul_smul, hfix, map_add, hf', hf', AddMonoidHom.comp_apply, htot, map_add]
  rfl

end Tensor

section Fractions

open OreLocalization

/-- **Left fractions are an extension of scalars**: a linear map from a module to a module over
the fractions of the ring has one linear extension to the fractions of the module. -/
theorem existsUnique_oreLocalization {A : Type*} [Ring A] {S : Submonoid A} [OreSet S]
    {N : Type*} [AddCommGroup N] [Module A N] {P : Type*} [AddCommGroup P]
    [Module (OreLocalization S A) P] (g : N →+ P)
    (hg : ∀ (a : A) (x : N), g (a • x) = (a /ₒ (1 : S)) • g x) :
    ∃! h : OreLocalization S N →ₗ[OreLocalization S A] P, ∀ x, h (x /ₒ 1) = g x := by
  have hs : ∀ (a : A) (s : S) (x : N), ((1 : A) /ₒ s) • g (a • x) = (a /ₒ s) • g x :=
    fun a s x => by
      rw [hg, ← mul_smul, OreLocalization.one_div_mul, one_mul]
  let h₀ : OreLocalization S N → P := liftExpand (fun x s => ((1 : A) /ₒ s) • g x)
    fun x t s ht => by
      rw [hs, OreLocalization.expand (1 : A) s t ht, smul_eq_mul, mul_one]
  have hh : ∀ (x : N) (s : S), h₀ (x /ₒ s) = ((1 : A) /ₒ s) • g x := fun _ _ => rfl
  have hadd : ∀ x y, h₀ (x + y) = h₀ x + h₀ y := by
    intro x y
    induction x using OreLocalization.ind with
    | _ x s =>
      induction y using OreLocalization.ind with
      | _ y t =>
        obtain ⟨r', s', h1, h2⟩ := oreDivAddChar' x y s t
        have e1 : (s' : A) /ₒ (s' * s) = (1 : A) /ₒ s := by
          rw [OreLocalization.expand' (1 : A) s s', Submonoid.smul_def, smul_eq_mul, mul_one]
        have e2 : r' /ₒ (s' * s) = (1 : A) /ₒ t := by
          have ht : r' * t ∈ S := h1 ▸ (s' * s).2
          rw [OreLocalization.expand (1 : A) t r' ht, smul_eq_mul, mul_one]
          exact congrArg _ (Subtype.ext h1)
        rw [h2, hh, hh, hh, map_add, smul_add, Submonoid.smul_def, hs, hs, e1, e2]
  have hsmul : ∀ (a : OreLocalization S A) (x), h₀ (a • x) = a • h₀ x := by
    intro a x
    induction a using OreLocalization.ind with
    | _ r s =>
      induction x using OreLocalization.ind with
      | _ x t =>
        obtain ⟨r', s', h1, h2⟩ := oreDivSMulChar' r x s t
        rw [h2, hh, hh, hs, ← mul_smul, oreDiv_mul_char r 1 s t r' s' h1, mul_one]
  let H : OreLocalization S N →ₗ[OreLocalization S A] P :=
    { toFun := h₀, map_add' := hadd, map_smul' := hsmul }
  have hH : ∀ (x : N) (s : S), H (x /ₒ s) = ((1 : A) /ₒ s) • g x := fun _ _ => rfl
  refine ⟨H, fun x => ?_, fun h hx => LinearMap.ext fun z => ?_⟩
  · rw [hH, ← OreLocalization.one_def, one_smul]
  · induction z using OreLocalization.ind with
    | _ x s => rw [hH, ← hx, ← map_smul, smul_div_one, one_smul]

/-- The localised nonsymmetric module is the extension of scalars of the nonsymmetric module
to `D_q`. -/
theorem existsUnique_localizedInducedModule {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}
    {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M)
    {P : Type*} [AddCommGroup P] [Module (DifferenceAlgebra R q) P] (g : InducedModule ρ →+ P)
    (hg : ∀ (a : CrossedProduct R q) (x : InducedModule ρ),
      g (a • x) = toDifferenceAlgebra q a • g x) :
    ∃! h : LocalizedInducedModule ρ →ₗ[DifferenceAlgebra R q] P,
      ∀ x, h (localizationMap q (InducedModule ρ) x) = g x :=
  existsUnique_oreLocalization g hg

end Fractions

end Checks

end
