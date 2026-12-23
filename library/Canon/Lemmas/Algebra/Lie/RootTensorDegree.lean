import Canon.Lemmas.Algebra.Lie.RootTensor
import Canon.Lemmas.Algebra.Lie.BracketKernel

/-!
# The root tensor and the degree

For the root map `Ψ = Ψ_e` there is a linear map `Θ` on the free Lie algebra with
`Θ(⁅J, K⁆) = q • Ψ(J, K) - p • Ψ(K, J)` for `J`, `K` of degrees `p`, `q`. It is read off the Lie
algebra map to the endomorphisms of `R × (L × M)` that sends `a_x` to
`(c, K, n) ↦ (0, ⁅a_x, K⁆ + c • a_x, e x K)`. As a consequence, on the kernel of the bracket in
`H ⊗ L_n(H)` the map `a ⊗ w ↦ Ψ(w, a)` is multiplication by `n`.
-/

noncomputable section

open TensorProduct

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {X : Type*} {M : Type*} [AddCommGroup M] [Module R M]

attribute [local instance] LieRing.ofAssociativeRing

/-- The endomorphism `(c, K, n) ↦ (0, ⁅a_x, K⁆ + c • a_x, e x K)` of `R × (L × M)`. -/
def degreeGen (e : X → FreeLieAlgebra R X →ₗ[R] M) (x : X) :
    Module.End R (R × (FreeLieAlgebra R X × M)) :=
  LinearMap.prod 0
    ((rootGen e x).comp (LinearMap.snd R R (FreeLieAlgebra R X × M)) +
      (LinearMap.fst R R (FreeLieAlgebra R X × M)).smulRight (of R x, 0))

/-- The Lie algebra map from the free Lie algebra to the endomorphisms of `R × (L × M)` that
extends `degreeGen`. -/
def degreeRep (e : X → FreeLieAlgebra R X →ₗ[R] M) :
    FreeLieAlgebra R X →ₗ⁅R⁆ Module.End R (R × (FreeLieAlgebra R X × M)) :=
  lift R (degreeGen e)

/-- The linear map `Θ` with `Θ(⁅J, K⁆) = q • Ψ(J, K) - p • Ψ(K, J)`. -/
def degreeMap (e : X → FreeLieAlgebra R X →ₗ[R] M) : FreeLieAlgebra R X →ₗ[R] M where
  toFun J := (degreeRep e J (1, 0)).2.2
  map_add' J K := by simp
  map_smul' c J := by simp

/-- The definition of `Θ`. -/
theorem degreeMap_apply (e : X → FreeLieAlgebra R X →ₗ[R] M) (J : FreeLieAlgebra R X) :
    degreeMap e J = (degreeRep e J (1, 0)).2.2 :=
  rfl

/-- On a monomial of degree `p` the representation is `ρ`, with the degree and `Θ` in the
column of the unit. -/
theorem degreeRep_monomial (e : X → FreeLieAlgebra R X →ₗ[R] M) (m : FreeMagma X) :
    ∀ (c : R) (P : FreeLieAlgebra R X × M), degreeRep e (monomial R X m) (c, P) =
      (0, rootRep e (monomial R X m) P +
        c • ((m.length : R) • monomial R X m, degreeMap e (monomial R X m))) := by
  induction m with
  | ih1 x =>
    intro c P
    have h : degreeRep e (monomial R X (FreeMagma.of x)) = degreeGen e x := lift_of_apply _ x
    rw [degreeMap_apply, h, monomial_of, rootRep_of]
    simp [degreeGen, rootGen]
  | ih2 a b iha ihb =>
    have key : ∀ (c : R) (P : FreeLieAlgebra R X × M),
        degreeRep e ⁅monomial R X a, monomial R X b⁆ (c, P) =
          (0, rootRep e ⁅monomial R X a, monomial R X b⁆ P +
            c • (((a.length + b.length : ℕ) : R) • ⁅monomial R X a, monomial R X b⁆,
              (b.length : R) • rootMap e (monomial R X a) (monomial R X b) -
                (a.length : R) • rootMap e (monomial R X b) (monomial R X a))) := by
      intro c P
      have hb : ∀ (J : FreeLieAlgebra R X) (r : R) (K : FreeLieAlgebra R X) (n : M),
          rootRep e J (c • (r • K, n)) = c • (r • ⁅J, K⁆, r • rootMap e J K) := by
        intro J r K n
        rw [map_smul, rootRep_apply, lie_smul, map_smul]
      rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, ihb, iha, iha, ihb, rootRep_lie, map_add, map_add, hb, hb,
        ← lie_skew (monomial R X a) (monomial R X b)]
      simp only [Prod.mk_sub_mk, sub_self, zero_smul, add_zero, Prod.mk.injEq, true_and]
      ext1
      · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Nat.cast_add, add_smul, smul_neg,
          smul_add]
        abel
      · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_sub]
        abel
    intro c P
    rw [monomial_mul, degreeMap_apply, key, key]
    simp [FreeMagma.length]

/-- The value of `Θ` at a generator bracketed with a word of degree `n`. -/
theorem degreeMap_lie_of (e : X → FreeLieAlgebra R X →ₗ[R] M) (x : X) {n : ℕ}
    {w : FreeLieAlgebra R X} (hw : w ∈ gradedPart R X n) :
    degreeMap e ⁅of R x, w⁆ = (n : R) • e x w - rootMap e w (of R x) := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, hm, rfl⟩ := hy
    have h := degreeRep_monomial e (FreeMagma.of x * m) 1 0
    rw [monomial_mul, monomial_of] at h
    have ha : degreeRep e (of R x) = degreeGen e x := lift_of_apply _ x
    rw [degreeMap_apply, LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, degreeRep_monomial e m, ha]
    simp [degreeGen, rootGen, degreeRep_monomial e m, rootRep_apply,
      hm.symm]
  | zero => simp
  | add a b _ _ ha hb =>
    rw [lie_add, map_add, ha, hb, map_add, map_add, LinearMap.add_apply, smul_add]
    abel
  | smul c a _ ha =>
    rw [lie_smul, map_smul, ha, map_smul, map_smul, LinearMap.smul_apply, smul_sub, smul_comm]

variable (R X)

/-- The map `a ⊗ w ↦ Ψ(w, a)` on `H ⊗ L(H)`. -/
def reroot : (X →₀ R) ⊗[R] FreeLieAlgebra R X →ₗ[R] (X →₀ R) ⊗[R] FreeLieAlgebra R X :=
  TensorProduct.lift ((rootTensor R X).flip.comp (generators R X))

variable {R X}

/-- The value of `reroot` on a basis vector and a word. -/
theorem reroot_single_tmul (x : X) (w : FreeLieAlgebra R X) :
    reroot R X (Finsupp.single x (1 : R) ⊗ₜ[R] w) = rootTensor R X w (of R x) := by
  simp [reroot, generators]

variable (R X) in
/-- The map `Θ` of the root tensor. -/
def degreeTensor : FreeLieAlgebra R X →ₗ[R] (X →₀ R) ⊗[R] FreeLieAlgebra R X :=
  degreeMap (M := (X →₀ R) ⊗[R] FreeLieAlgebra R X) fun x =>
    TensorProduct.mk R (X →₀ R) (FreeLieAlgebra R X) (Finsupp.single x 1)

/-- Rerooting `a_x ⊗ w` for a word `w` of degree `n`. -/
theorem reroot_add_degreeTensor (x : X) {n : ℕ} {w : FreeLieAlgebra R X}
    (hw : w ∈ gradedPart R X n) :
    reroot R X (Finsupp.single x (1 : R) ⊗ₜ[R] w) + degreeTensor R X ⁅of R x, w⁆ =
      (n : R) • (Finsupp.single x (1 : R) ⊗ₜ[R] w) := by
  rw [reroot_single_tmul, degreeTensor, rootTensor, degreeMap_lie_of _ x hw]
  exact add_sub_cancel _ _

/-- On the kernel of the bracket in `H ⊗ L_n(H)`, `a ⊗ w ↦ Ψ(w, a)` is multiplication by `n`. -/
theorem reroot_eq_smul_of_mem {n : ℕ} {t : (X →₀ R) ⊗[R] FreeLieAlgebra R X}
    (ht : t ∈ bracketKernelB R X n) : reroot R X t = (n : R) • t := by
  obtain ⟨⟨s, rfl⟩, h0⟩ := mem_bracketKernel_iff_tensorBracket.mp ht
  have key : ∀ u ∈ LinearMap.range (LinearMap.lTensor (X →₀ R) (gradedPart R X n).subtype),
      reroot R X u + degreeTensor R X (tensorBracket R X u) = (n : R) • u := by
    rintro _ ⟨s, rfl⟩
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a w =>
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply]
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, smul_add, ← ha, ← hb,
          add_add_add_comm]
      | single x c =>
        have hc : Finsupp.single x c = c • Finsupp.single x (1 : R) := by simp
        rw [hc, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul,
          tensorBracket_single_tmul, ← smul_add, reroot_add_degreeTensor x w.2, smul_comm]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, smul_add, ← ha, ← hb, add_add_add_comm]
  have h := key _ ⟨s, rfl⟩
  rwa [h0, map_zero, add_zero] at h

end FreeLieAlgebra

end
