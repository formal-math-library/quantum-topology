import Canon.CategoryTheory.Monoidal.Braided.Reverse
import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Canon.Lemmas.AdditionalLemmas.SuperCoendHopf
import Canon.Lemmas.AdditionalLemmas.OddEndomorphism
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Length
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open CategoryTheory MonoidalCategory DirectSum TensorProduct Matrix

universe w v u

variable {k : Type w} [Field k]

section Parity

variable {V : Type*} [AddCommGroup V] [Module k V] (𝒱 : ZMod 2 → Submodule k V) [Decomposition 𝒱]

/-- The parity automorphism of `Forg` is the identity on even vectors. -/
theorem superParity_of_mem_zero {x : V} (hx : x ∈ 𝒱 0) : superParity 𝒱 x = x := by
  simp [decompose_of_mem_same 𝒱 hx, decompose_of_mem_ne 𝒱 hx (by decide : (0 : ZMod 2) ≠ 1)]

/-- The parity automorphism of `Forg` is `-1` on odd vectors. -/
theorem superParity_of_mem_one {x : V} (hx : x ∈ 𝒱 1) : superParity 𝒱 x = -x := by
  simp [decompose_of_mem_same 𝒱 hx, decompose_of_mem_ne 𝒱 hx (by decide : (1 : ZMod 2) ≠ 0)]

/-- On a purely even space (`V₁ = 0`) the parity automorphism is the identity. -/
theorem superParity_eq_id_of_eq_bot (h1 : 𝒱 1 = ⊥) : superParity 𝒱 = LinearMap.id := by
  refine LinearMap.ext fun x => DirectSum.Decomposition.inductionOn 𝒱 (by simp)
    (fun {i} y => ?_) (fun a b ha hb => by simp only [map_add, ha, hb, LinearMap.id_apply]) x
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
  · exact superParity_of_mem_zero 𝒱 y.2
  · have hy : (y : V) ∈ (⊥ : Submodule k V) := h1 ▸ y.2
    rw [(Submodule.mem_bot k).1 hy, map_zero, map_zero]

end Parity

section Supergroups

variable {A : Type*} [Ring A] [Algebra k A] [Coalgebra k A] {𝒜 : ZMod 2 → Submodule k A}
  [GradedAlgebra 𝒜] {R : Type*} [Ring R] [Algebra k R] (ℛ : ZMod 2 → Submodule k R)
  [GradedAlgebra ℛ]

/-- On a purely even algebra `R` (`R₁ = 0`), every point of `Spec(A)` kills the odd part `A₁`. -/
theorem HopfSuperalgebra.spec_apply_odd (h : HopfSuperalgebra 𝒜)
    (hsc : GradedAlgebra.IsSupercommutative ℛ) (hR : ℛ 1 = ⊥) {f : A →ₐ[k] R}
    (hf : f ∈ HopfSuperalgebra.spec 𝒜 h ℛ hsc) {a : A} (ha : a ∈ 𝒜 1) : f a = 0 := by
  have := hf 1 a ha
  rwa [hR, Submodule.mem_bot] at this

/-- The counit `ε : A → k → R` is a point of `Spec(A)` (the unit of `G(R)`). -/
theorem HopfSuperalgebra.counit_mem_spec (h : HopfSuperalgebra 𝒜)
    (hsc : GradedAlgebra.IsSupercommutative ℛ) :
    (Algebra.ofId k R).comp (AlgHom.ofLinearMap CoalgebraStruct.counit h.counit_one
      h.counit_mul) ∈ HopfSuperalgebra.spec _ h ℛ hsc := by
  intro i a ha
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
  · exact SetLike.algebraMap_mem_graded ℛ _
  · simp [h.counit_odd a ha]

/-- `HopfSuperalgebra` is inhabited: `k` itself, purely even (`𝒜 0 = ⊤`, `𝒜 1 = ⊥`), with
Mathlib's coalgebra structure on `k` (`Δ r = 1 ⊗ r`, `ε = id`) and antipode `id`. -/
theorem HopfSuperalgebra.exists_purelyEven_self :
    ∃ (𝒜 : ZMod 2 → Submodule k k) (_ : GradedAlgebra 𝒜), 𝒜 0 = ⊤ ∧ 𝒜 1 = ⊥ ∧
      HopfSuperalgebra 𝒜 := by
  let 𝒜 : ZMod 2 → Submodule k k := fun i => if i = 0 then ⊤ else ⊥
  have h0 : 𝒜 0 = ⊤ := if_pos rfl
  have h1 : 𝒜 1 = ⊥ := if_neg (by decide)
  have hi : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have odd : ∀ {i : ZMod 2} {a : k}, a ∈ 𝒜 i → i ≠ 0 → a = 0 := fun {i a} ha hi0 => by
    rcases hi i with rfl | rfl
    · exact (hi0 rfl).elim
    · rwa [h1, Submodule.mem_bot] at ha
  let _ : SetLike.GradedMonoid 𝒜 :=
    { one_mem := by rw [h0]; trivial
      mul_mem := fun i j a b ha hb => by
        by_cases hi0 : i = 0
        · by_cases hj0 : j = 0
          · subst hi0 hj0; rw [add_zero, h0]; trivial
          · rw [odd hb hj0, mul_zero]; exact zero_mem _
        · rw [odd ha hi0, zero_mul]; exact zero_mem _ }
  let _ : GradedAlgebra 𝒜 := GradedAlgebra.ofAlgHom 𝒜 (Algebra.ofId k (⨁ i, 𝒜 i))
    (Subsingleton.elim _ _) fun i x => by
      by_cases hi0 : i = 0
      · subst hi0
        rw [Algebra.ofId_apply, DirectSum.algebraMap_apply]
        congr 1
      · obtain rfl : x = 0 := Subtype.ext (odd x.2 hi0)
        simp
  have key : ∀ a : k, GradedTensorProduct.of k 𝒜 𝒜 (CoalgebraStruct.comul a) = a • 1 := by
    intro a
    rw [CommSemiring.comul_apply]
    conv_lhs => rw [← mul_one a, ← smul_eq_mul, TensorProduct.tmul_smul, LinearEquiv.map_smul,
      ← Algebra.TensorProduct.one_def, GradedTensorProduct.of_one]
  refine ⟨𝒜, inferInstance, h0, h1, ?_⟩
  refine
    { comul_mem := fun i a ha => ?_
      comul_one := rfl
      comul_mul := fun a b => by rw [key, key, key, smul_mul_smul_comm, one_mul]
      counit_odd := fun a ha => odd ha (by decide)
      counit_one := rfl
      counit_mul := fun _ _ => rfl
      exists_antipode := ⟨LinearMap.id, by ext; simp, by ext; simp⟩
      supercomm := fun i j a b ha hb => ?_ }
  · by_cases hi0 : i = 0
    · subst hi0
      refine Submodule.mem_iSup_of_mem 0 ⟨⟨1, by rw [h0]; trivial⟩ ⊗ₜ ⟨a, by simpa using ha⟩, rfl⟩
    · rw [odd ha hi0, map_zero]; exact zero_mem _
  · by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · subst hi0 hj0; simp [mul_comm]
      · simp [odd hb hj0]
    · simp [odd ha hi0]

variable {m n : ℕ}

/-- The even part of `GL_{m|n}`: over a purely even `R`, the off-diagonal blocks vanish. -/
theorem Matrix.toBlocks_offDiag_of_mem_generalLinearSupergroup (hR : ℛ 1 = ⊥)
    {U : (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R)ˣ}
    (hU : U ∈ Matrix.generalLinearSupergroup ℛ m n) :
    U.1.toBlocks₁₂ = 0 ∧ U.1.toBlocks₂₁ = 0 := by
  constructor
  · ext i j
    have := hU.1 (Sum.inl i) (Sum.inr j)
    simp only [Sum.elim_inl, Sum.elim_inr, zero_add, hR, Submodule.mem_bot] at this
    exact this
  · ext i j
    have := hU.1 (Sum.inr i) (Sum.inl j)
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, hR, Submodule.mem_bot] at this
    exact this

/-- The even part of `GL_{m|n}` is `GL_m × GL_n`: over a purely even `R`, an invertible matrix
that is block diagonal together with its inverse lies in `GL_{m|n}(R)`. -/
theorem Matrix.mem_generalLinearSupergroup_of_blockDiagonal (h0 : ℛ 0 = ⊤)
    (U : (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R)ˣ) (h12 : U.1.toBlocks₁₂ = 0)
    (h21 : U.1.toBlocks₂₁ = 0) (h12' : (U⁻¹).1.toBlocks₁₂ = 0) (h21' : (U⁻¹).1.toBlocks₂₁ = 0) :
    U ∈ Matrix.generalLinearSupergroup ℛ m n := by
  have key : ∀ M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R, M.toBlocks₁₂ = 0 →
      M.toBlocks₂₁ = 0 → Matrix.IsSuperEven ℛ M := by
    intro M h1 h2 i j
    rcases i with i | i <;> rcases j with j | j
    · show M _ _ ∈ ℛ ((0 : ZMod 2) + 0)
      rw [add_zero, h0]; exact Submodule.mem_top
    · show M _ _ ∈ ℛ ((0 : ZMod 2) + 1)
      rw [show M (Sum.inl i) (Sum.inr j) = 0 from congrFun (congrFun h1 i) j]; exact zero_mem _
    · show M _ _ ∈ ℛ ((1 : ZMod 2) + 0)
      rw [show M (Sum.inr i) (Sum.inl j) = 0 from congrFun (congrFun h2 i) j]; exact zero_mem _
    · show M _ _ ∈ ℛ ((1 : ZMod 2) + 1)
      rw [show (1 : ZMod 2) + 1 = 0 from rfl, h0]; exact Submodule.mem_top
  exact ⟨key _ h12 h21, key _ h12' h21'⟩

variable {ℛ}

/-- On a block-diagonal matrix `diag(a, d)` with even entries,
`Ber = det(a) · det(d)⁻¹`. -/
theorem Matrix.berezinian_fromBlocks_diagonal (h : GradedAlgebra.IsSupercommutative ℛ)
    (a : Matrix (Fin m) (Fin m) (ℛ 0)) (d : Matrix (Fin n) (Fin n) (ℛ 0)) :
    letI := h.evenCommRing
    Matrix.berezinian h (Matrix.fromBlocks (a.map (↑)) 0 0 (d.map (↑))) =
      a.det * Ring.inverse d.det := by
  let _ : CommRing (ℛ 0) := h.evenCommRing
  have hd : (fun i j => decompose ℛ ((d.map (↑) : Matrix (Fin n) (Fin n) R) i j) 0 :
      Matrix (Fin n) (Fin n) (ℛ 0)) = d := by
    ext i j; simp [decompose_coe]
  have ha : (fun i j => decompose ℛ ((a.map (↑) : Matrix (Fin m) (Fin m) R) i j) 0 :
      Matrix (Fin m) (Fin m) (ℛ 0)) = a := by
    ext i j; simp [decompose_coe]
  simp only [Matrix.berezinian, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, decompose_zero,
    DirectSum.zero_apply, ZeroMemClass.coe_zero, zero_mul, mul_zero, Finset.sum_const_zero, hd, ha]
  congr 2
  ext i j
  show (a i j : R) - 0 = a i j
  exact sub_zero _

/-- The Schur correction: `Ber [[1, b], [c, 1]] = 1 - b c` for odd `b, c` (`det(A)/det(D)` would
give `1`). -/
theorem Matrix.berezinian_fromBlocks_one_odd (h : GradedAlgebra.IsSupercommutative ℛ) {b c : R}
    (hb : b ∈ ℛ 1) (hc : c ∈ ℛ 1) :
    (Matrix.berezinian h (Matrix.fromBlocks 1 (fun _ _ => b) (fun _ _ => c) 1 :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) : R) = 1 - b * c := by
  let _ : CommRing (ℛ 0) := h.evenCommRing
  have h1 : decompose ℛ (1 : R) 0 = 1 :=
    Subtype.ext (decompose_of_mem_same ℛ (SetLike.one_mem_graded ℛ))
  dsimp only [Matrix.berezinian, fromBlocks, of_apply, Sum.elim_inl, Sum.elim_inr]
  have hD : (fun i j => decompose ℛ ((1 : Matrix (Fin 1) (Fin 1) R) i j) 0 :
      Fin 1 → Fin 1 → ℛ 0) = (1 : Matrix (Fin 1) (Fin 1) (ℛ 0)) := by
    refine Matrix.ext fun i j => ?_
    fin_cases i; fin_cases j
    exact h1
  simp +zetaDelta [hD, decompose_of_mem_same ℛ hb, decompose_of_mem_same ℛ hc]
  rfl

omit [GradedAlgebra ℛ] in
/-- The supertranspose reverses products of even matrices: checked on `[[1, b], [0, 1]]` and
`[[1, 0], [c, 1]]` with `b, c` odd (the plain transpose fails by `2bc`). -/
theorem Matrix.superTranspose_mul_unipotent (h : GradedAlgebra.IsSupercommutative ℛ) {b c : R}
    (hb : b ∈ ℛ 1) (hc : c ∈ ℛ 1) :
    Matrix.superTranspose ((Matrix.fromBlocks 1 (fun _ _ => b) 0 1 :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) * Matrix.fromBlocks 1 0 (fun _ _ => c) 1) =
    Matrix.superTranspose (Matrix.fromBlocks 1 0 (fun _ _ => c) 1) *
      Matrix.superTranspose (Matrix.fromBlocks 1 (fun _ _ => b) 0 1) := by
  have hcb : c * b = -(b * c) := by
    have := h 1 1 c b hc hb
    rw [show (1 : ZMod 2).val = 1 from rfl] at this
    simpa using this
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.superTranspose, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.fromBlocks, Matrix.one_apply,
      Fintype.sum_sum_type, mul_neg, hcb]

/-- The even part of `OSp(m|n)`: over a purely even `R`, the even block is `J₀`-orthogonal. -/
theorem Matrix.orthogonal_of_mem_orthosymplecticSupergroup (h : GradedAlgebra.IsSupercommutative ℛ)
    (hR : ℛ 1 = ⊥) {J₀ : Matrix (Fin m) (Fin m) k} {J₁ : Matrix (Fin n) (Fin n) k}
    (hJ : J₀.IsSymm ∧ J₁ᵀ = -J₁ ∧ (∀ i, J₁ i i = 0) ∧ IsUnit (Matrix.fromBlocks J₀ 0 0 J₁).det)
    {U : (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R)ˣ}
    (hU : U ∈ Matrix.orthosymplecticSupergroup ℛ h J₀ J₁ hJ) :
    U.1.toBlocks₁₁ᵀ * J₀.map (algebraMap k R) * U.1.toBlocks₁₁ = J₀.map (algebraMap k R) := by
  obtain ⟨hGL, hJU⟩ := hU
  replace hGL : U ∈ Matrix.generalLinearSupergroup ℛ m n := hGL
  obtain ⟨h12, h21⟩ := Matrix.toBlocks_offDiag_of_mem_generalLinearSupergroup ℛ hR hGL
  have hU' : U.1 = Matrix.fromBlocks U.1.toBlocks₁₁ 0 0 U.1.toBlocks₂₂ := by
    rw [← h12, ← h21, Matrix.fromBlocks_toBlocks]
  rw [hU'] at hJU
  simp only [Matrix.superTranspose, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.fromBlocks_map,
    Matrix.fromBlocks_multiply, Matrix.transpose_zero, neg_zero, Matrix.map_zero _ (map_zero _),
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hJU
  exact (Matrix.fromBlocks_inj.1 hJU).1

end Supergroups

section RepGz

variable {V : Type*} [AddCommGroup V] [Module k V] {𝒱 : ZMod 2 → Submodule k V} [Decomposition 𝒱]
  {A : Type*} [Ring A] [Algebra k A] [Coalgebra k A] {𝒜 : ZMod 2 → Submodule k A}
  [GradedAlgebra 𝒜] {h : HopfSuperalgebra 𝒜} {z : h.ParityElement} {ρ : SuperComodule 𝒱 𝒜}

/-- In `Rep(G, z)`, `z` acts by `-1` on odd vectors. -/
theorem SuperComodule.IsRepGz.act_odd (hρ : SuperComodule.IsRepGz 𝒱 𝒜 z ρ) {v : V}
    (hv : v ∈ 𝒱 1) : TensorProduct.rid k V (z.z.toLinearMap.lTensor V (ρ.coact v)) = -v := by
  have := LinearMap.congr_fun hρ v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
  rw [this, superParity_of_mem_one 𝒱 hv]

/-- In `Rep(G, z)`, `z` acts trivially on even vectors. -/
theorem SuperComodule.IsRepGz.act_even (hρ : SuperComodule.IsRepGz 𝒱 𝒜 z ρ) {v : V}
    (hv : v ∈ 𝒱 0) : TensorProduct.rid k V (z.z.toLinearMap.lTensor V (ρ.coact v)) = v := by
  have := LinearMap.congr_fun hρ v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
  rw [this, superParity_of_mem_zero 𝒱 hv]

/-- For a purely even Hopf superalgebra (`A₁ = 0`), the counit `ε` is a parity element. -/
theorem HopfSuperalgebra.exists_parityElement_counit (h : HopfSuperalgebra 𝒜) (h1 : 𝒜 1 = ⊥) :
    ∃ z : h.ParityElement, z.z.toLinearMap = CoalgebraStruct.counit := by
  have hl : ((TensorProduct.lid k A).toLinearMap ∘ₗ TensorProduct.map CoalgebraStruct.counit
      LinearMap.id) ∘ₗ CoalgebraStruct.comul (R := k) (A := A) = LinearMap.id := by
    rw [LinearMap.comp_assoc]
    change _ ∘ₗ (CoalgebraStruct.counit (R := k) (A := A)).rTensor A ∘ₗ _ = _
    rw [Coalgebra.rTensor_counit_comp_comul]
    ext; simp
  have hr : (TensorProduct.rid k A).toLinearMap ∘ₗ
      (CoalgebraStruct.counit (R := k) (A := A)).lTensor A ∘ₗ CoalgebraStruct.comul (R := k) =
      LinearMap.id := by
    rw [Coalgebra.lTensor_counit_comp_comul]
    ext; simp
  refine ⟨⟨AlgHom.ofLinearMap CoalgebraStruct.counit h.counit_one h.counit_mul, h.counit_odd,
    ?_, ?_⟩, rfl⟩
  · refine LinearMap.ext fun a => ?_
    rw [AlgHom.toLinearMap_ofLinearMap, ← LinearMap.lTensor_comp_rTensor]
    simp only [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul,
      LinearMap.mul'_apply, one_mul]
  · rw [AlgHom.toLinearMap_ofLinearMap, superParity_eq_id_of_eq_bot 𝒜 h1,
      ← LinearMap.comp_assoc _ _ (TensorProduct.map _ _), LinearMap.map_comp_rTensor, hl]
    exact hr

/-- The trivial coaction `v ↦ v ⊗ 1` is a super comodule, and (`char k ≠ 2`) it lies in
`Rep(G, z)` iff `V` is purely even. -/
theorem SuperComodule.exists_trivial_isRepGz_iff (h : HopfSuperalgebra 𝒜) (z : h.ParityElement)
    (h2 : (2 : k) ≠ 0) : ∃ ρ : SuperComodule 𝒱 𝒜, (∀ v, ρ.coact v = v ⊗ₜ[k] 1) ∧
      (SuperComodule.IsRepGz 𝒱 𝒜 z ρ ↔ 𝒱 1 = ⊥) := by
  let ρ : SuperComodule 𝒱 𝒜 :=
    { coact := (TensorProduct.mk k V A).flip 1
      coassoc := by ext v; simp [h.comul_one]
      coact_counit := by ext v; simp [h.counit_one]
      coact_mem := fun i v hv => Submodule.mem_iSup_of_mem i
        ⟨⟨v, hv⟩ ⊗ₜ ⟨1, by rw [sub_self]; exact SetLike.one_mem_graded 𝒜⟩, rfl⟩ }
  have hid : (TensorProduct.rid k V).toLinearMap ∘ₗ z.z.toLinearMap.lTensor V ∘ₗ ρ.coact =
      LinearMap.id := by
    ext v; simp [ρ]
  refine ⟨ρ, fun v => rfl, ?_⟩
  rw [SuperComodule.IsRepGz, hid]
  constructor
  · intro hp
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have h3 := LinearMap.congr_fun hp v
    rw [LinearMap.id_apply, superParity_of_mem_one 𝒱 hv, eq_neg_iff_add_eq_zero, ← two_smul k] at h3
    exact (smul_eq_zero.1 h3).resolve_left h2
  · intro h1
    exact (superParity_eq_id_of_eq_bot 𝒱 h1).symm

end RepGz

namespace CategoryTheory.SuperFiberFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] (F : SuperFiberFunctor k C)

/-- `z² = 1`: the parity automorphism of `F₁` is an involution. -/
theorem parity_comp_parity : F.parity ≫ F.parity = 𝟙 F.toFunctor := by
  ext X x
  simp only [SuperFiberFunctor.parity, NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp,
    ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.id_apply]
  refine DirectSum.Decomposition.inductionOn (F.grading X) (by simp) (fun {i} y => ?_)
    (fun a b ha hb => by simp only [map_add, ha, hb]) x
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
  · rw [superParity_of_mem_zero _ y.2, superParity_of_mem_zero _ y.2]
  · rw [superParity_of_mem_one _ y.2, map_neg, superParity_of_mem_one _ y.2, neg_neg]

/-- `z` acts by `-1` on the odd part of `F₁(X)`. -/
theorem parity_app_of_mem_one (X : C) {x : F.toFunctor.obj X} (hx : x ∈ F.grading X 1) :
    (F.parity.app X).hom x = -x :=
  superParity_of_mem_one _ hx

/-- The sVec sign: if `c_{X,X} = id` then `μ(x ⊗ x) = 0` for every odd `x ∈ F₁(X)`. -/
theorem μ_tmul_self_eq_zero [CharZero k] (X : C) (hX : (β_ X X).hom = 𝟙 _)
    {x : F.toFunctor.obj X} (hx : x ∈ F.grading X 1) :
    (Functor.LaxMonoidal.μ F.toFunctor X X).hom (x ⊗ₜ x) = 0 := by
  have h := F.map_braiding X X 1 1 x x hx hx
  rw [hX, Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply,
    show (1 : ZMod 2).val * (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul] at h
  have h2 : (2 : k) • (Functor.LaxMonoidal.μ F.toFunctor X X).hom (x ⊗ₜ x) = 0 := by
    rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

open Classical in
/-- The coend relation holds in `H`: `[f*φ ⊗ x] = [φ ⊗ f x]`. -/
theorem coend_mk_dinatural {X Y : C} (f : X ⟶ Y) (φ : Module.Dual k (F.toFunctor.obj Y))
    (x : F.toFunctor.obj X) :
    (Submodule.Quotient.mk (lof k C F.CoendSummand X ((φ ∘ₗ (F.toFunctor.map f).hom) ⊗ₜ[k] x)) :
      F.Coend) =
      Submodule.Quotient.mk (lof k C F.CoendSummand Y (φ ⊗ₜ[k] (F.toFunctor.map f).hom x)) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨X, Y, f, φ, x, rfl⟩)

open Classical in
/-- The relations are not too many: evaluation `[φ ⊗ x] ↦ φ(x)` (the counit of `H`) descends. -/
theorem exists_coend_counit : ∃ e : F.Coend →ₗ[k] k,
    ∀ (X : C) (φ : Module.Dual k (F.toFunctor.obj X)) (x : F.toFunctor.obj X),
      e (Submodule.Quotient.mk (lof k C F.CoendSummand X (φ ⊗ₜ[k] x))) = φ x :=
  ⟨F.coendRel.liftQ (toModule k C k fun X =>
    (contractLeft k (F.toFunctor.obj X) : F.CoendSummand X →ₗ[k] k)) <|
    Submodule.span_le.2 (by
      rintro _ ⟨X, Y, f, φ, x, rfl⟩
      simp),
    fun X φ x => by
      first
      | simp
      | (erw [Submodule.liftQ_apply, toModule_lof]; simp)⟩

open Classical in
/-- `χ_z [φ ⊗ x] = -φ(x)` for odd `x`. -/
theorem chiZ_mk_of_mem_one (X : C) (φ : Module.Dual k (F.toFunctor.obj X)) {x : F.toFunctor.obj X}
    (hx : x ∈ F.grading X 1) :
    F.chiZ (Submodule.Quotient.mk (lof k C F.CoendSummand X (φ ⊗ₜ[k] x))) = -φ x := by
  rw [SuperFiberFunctor.chiZ]
  erw [Submodule.liftQ_apply, toModule_lof]
  simp [decompose_of_mem_same _ hx, decompose_of_mem_ne _ hx (by decide : (1 : ZMod 2) ≠ 0)]

open Classical in
/-- `χ_z [φ ⊗ x] = φ(x)` for even `x`. -/
theorem chiZ_mk_of_mem_zero (X : C) (φ : Module.Dual k (F.toFunctor.obj X)) {x : F.toFunctor.obj X}
    (hx : x ∈ F.grading X 0) :
    F.chiZ (Submodule.Quotient.mk (lof k C F.CoendSummand X (φ ⊗ₜ[k] x))) = φ x := by
  rw [SuperFiberFunctor.chiZ]
  erw [Submodule.liftQ_apply, toModule_lof]
  simp [decompose_of_mem_same _ hx, decompose_of_mem_ne _ hx (by decide : (0 : ZMod 2) ≠ 1)]

open Classical in
/-- `[φ ⊗ x]` with `x` odd and `φ` even (`φ ∘ z = φ`) lies in `H₁`. -/
theorem mk_mem_coendGrading_one (X : C) (φ : Module.Dual k (F.toFunctor.obj X))
    (hφ : φ ∘ₗ superParity (F.grading X) = φ) {x : F.toFunctor.obj X} (hx : x ∈ F.grading X 1) :
    (Submodule.Quotient.mk (lof k C F.CoendSummand X (φ ⊗ₜ[k] x)) : F.Coend) ∈
      F.coendGrading 1 := by
  rw [SuperFiberFunctor.coendGrading, Module.End.mem_eigenspace_iff]
  rw [SuperFiberFunctor.adParity]
  erw [Submodule.mapQ_apply, toModule_lof]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.dualMap_apply', hφ]
  rw [superParity_of_mem_one _ hx, tmul_neg, map_neg, Submodule.Quotient.mk_neg,
    show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul]

open Classical in
/-- The counit of `H` on a generator: `ε [φ ⊗ x] = φ(x)`. -/
theorem coendCounit_mk (X : C) (φ : Module.Dual k (F.toFunctor.obj X)) (x : F.toFunctor.obj X) :
    F.coendCounit (Submodule.Quotient.mk (lof k C F.CoendSummand X (φ ⊗ₜ[k] x))) = φ x := by
  rw [coendCounit]
  erw [Submodule.liftQ_apply, toModule_lof]
  simp

open Classical in
/-- The product of `H` on homogeneous generators: `[φ ⊗ x] · [ψ ⊗ y]` is
`(-1) ^ (|ψ| (|φ| + |x|)) [(φ ⊗ ψ) ∘ δ ⊗ μ(x ⊗ y)]`, a functional of degree `i` being one that
vanishes on the vectors of degree `i + 1`. -/
theorem coendMul_mk {X Y : C} {i i' j : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : ∀ x ∈ F.grading X (i + 1), φ x = 0) {x : F.toFunctor.obj X} (hx : x ∈ F.grading X i')
    {ψ : Module.Dual k (F.toFunctor.obj Y)} (hψ : ∀ y ∈ F.grading Y (j + 1), ψ y = 0)
    (y : F.toFunctor.obj Y) :
    F.coendMul (Submodule.Quotient.mk (lof k C F.CoendSummand X (φ ⊗ₜ[k] x)))
      (Submodule.Quotient.mk (lof k C F.CoendSummand Y (ψ ⊗ₜ[k] y))) =
    (-1 : k) ^ (j.val * (i + i').val) • (Submodule.Quotient.mk (lof k C F.CoendSummand (X ⊗ Y)
      ((Functor.OplaxMonoidal.δ F.toFunctor X Y).hom.dualMap (dualDistrib k _ _ (φ ⊗ₜ[k] ψ)) ⊗ₜ[k]
        (Functor.LaxMonoidal.μ F.toFunctor X Y).hom (x ⊗ₜ[k] y))) : F.Coend) :=
  AdditionalLemmas.SuperFiberFunctor.coendMul_mk F ((Submodule.mem_dualAnnihilator φ).2 hφ) hx
    ((Submodule.mem_dualAnnihilator ψ).2 hψ) y

/-- The counit of `H` is multiplicative. -/
theorem coendCounit_coendMul (a b : F.Coend) :
    F.coendCounit (F.coendMul a b) = F.coendCounit a * F.coendCounit b :=
  AdditionalLemmas.SuperFiberFunctor.coendCounit_coendMul F a b

/-- The counit of `H` sends the unit to `1`. -/
theorem coendCounit_coendOne : F.coendCounit F.coendOne = 1 := by
  classical
  rw [coendOne, coendCounit_mk]
  have := congrArg (fun f => f.hom (1 : k)) (Functor.Monoidal.ε_η F.toFunctor)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using this

end CategoryTheory.SuperFiberFunctor

namespace AdditionalLemmas

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] (F : SuperFiberFunctor k C)

/-- `H` is supercommutative for the grading by `z`: even elements commute with everything, odd ones
anticommute with each other. -/
theorem coendMul_comm (h2 : (2 : k) ≠ 0) {i j : ZMod 2} {a b : F.Coend} (ha : a ∈ F.coendGrading i)
    (hb : b ∈ F.coendGrading j) :
    F.coendMul a b = (-1 : k) ^ (i.val * j.val) • F.coendMul b a :=
  SuperFiberFunctor.coendMul_comm F h2 ha hb

/-- The product of `H` is associative and has the unit `coendOne`. -/
theorem coendMul_assoc_and_one (a b c : F.Coend) :
    F.coendMul (F.coendMul a b) c = F.coendMul a (F.coendMul b c) ∧
      F.coendMul F.coendOne a = a ∧ F.coendMul a F.coendOne = a :=
  ⟨SuperFiberFunctor.coendMul_assoc F a b c, SuperFiberFunctor.coendOne_mul F a,
    SuperFiberFunctor.mul_coendOne F a⟩

attribute [local instance] SuperFiberFunctor.coendRing SuperFiberFunctor.coendAlgebra
  SuperFiberFunctor.coendCoalgebra

/-- For a rigid category, `H` is a Hopf superalgebra with the parity element `z`. -/
theorem exists_hopfSuperalgebra_coend [RightRigidCategory C] (h2 : (2 : k) ≠ 0) :
    ∃ (_ : GradedAlgebra F.coendGrading) (h : HopfSuperalgebra F.coendGrading)
      (z : h.ParityElement), z.z.toLinearMap = F.chiZ :=
  ⟨SuperFiberFunctor.coendGradedAlgebra F h2, SuperFiberFunctor.hopfSuperalgebra F h2,
    SuperFiberFunctor.exists_parityElement F h2⟩

end

/-- A supercommutative Hopf superalgebra without odd elements is commutative. -/
theorem mul_comm_of_odd_eq_bot {A : Type*} [Ring A] [Algebra k A] [Coalgebra k A]
    {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜] (h : HopfSuperalgebra 𝒜) (h1 : 𝒜 1 = ⊥)
    (a b : A) : a * b = b * a := by
  have h0 (x : A) : x ∈ 𝒜 0 := by
    have h : (decompose 𝒜 x 0 : A) - decompose 𝒜 x 1 = x :=
      LinearMap.congr_fun (superParity_eq_id_of_eq_bot 𝒜 h1) x
    have h' : (decompose 𝒜 x 1 : A) ∈ (⊥ : Submodule k A) := h1 ▸ SetLike.coe_mem _
    rw [(Submodule.mem_bot k).1 h', sub_zero] at h
    exact h ▸ SetLike.coe_mem (decompose 𝒜 x 0)
  simpa using h.supercomm 0 0 a b (h0 a) (h0 b)

/-- The functor from the super vector spaces with an odd endomorphism to super vector spaces. -/
noncomputable def oddEndoFiber : SuperFiberFunctor ℚ OddEndo where
  toFunctor := OddEndo.forget
  finite X := X.finite
  grading X := OddEndo.part X
  decomposition X := OddEndo.decomposition X
  map_decompose f x i := OddEndo.map_decompose f x i
  μ_mem _ _ _ _ _ _ hx hy := OddEndo.tmul_mem_part hx hy
  ε_mem := (one_smul ℚ (1 : ℚ)).symm
  map_braiding _ _ _ _ _ _ hx hy := OddEndo.braiding_tmul hx hy

/-- The functional `[φ ⊗ x] ↦ φ (d x)` on the coend. -/
theorem exists_dual_mk : ∃ T : oddEndoFiber.Coend →ₗ[ℚ] ℚ, ∀ (X : OddEndo) (φ : Module.Dual ℚ X)
    (x : X), T (SuperFiberFunctor.mk oddEndoFiber X φ x) = φ (X.d x) := by
  classical
  let t : (⨁ X : OddEndo, oddEndoFiber.CoendSummand X) →ₗ[ℚ] ℚ :=
    toModule ℚ OddEndo ℚ fun X => contractLeft ℚ X ∘ₗ X.d.lTensor (Module.Dual ℚ X)
  have ht (X : OddEndo) (φ : Module.Dual ℚ X) (x : X) :
      t (lof ℚ OddEndo oddEndoFiber.CoendSummand X (φ ⊗ₜ[ℚ] x)) = φ (X.d x) :=
    toModule_lof ..
  refine ⟨oddEndoFiber.coendRel.liftQ t (Submodule.span_le.2 ?_), ht⟩
  rintro _ ⟨X, Y, f, φ, x, rfl⟩
  refine LinearMap.mem_ker.2 ((map_sub t _ _).trans (sub_eq_zero.2 ((ht _ _ _).trans ?_)))
  exact (congrArg φ (f.map_d x)).trans (ht Y φ (f.hom x)).symm

/-- The functional `[φ ⊗ x] ↦ φ (d x)` on a product of generators. -/
theorem dual_mk_mul {T : oddEndoFiber.Coend →ₗ[ℚ] ℚ} (hT : ∀ (X : OddEndo) (φ : Module.Dual ℚ X)
    (x : X), T (SuperFiberFunctor.mk oddEndoFiber X φ x) = φ (X.d x)) (X : OddEndo)
    (φ ψ : Module.Dual ℚ X) (x y : X) : T (SuperFiberFunctor.mk oddEndoFiber (X ⊗ X)
      (SuperFiberFunctor.mulDual oddEndoFiber X X φ ψ)
        (SuperFiberFunctor.mulVec oddEndoFiber X X x y)) =
      φ (X.d x) * ψ y + φ (X.z x) * ψ (X.d y) := by
  refine (hT _ _ _).trans ?_
  change dualDistrib ℚ X X (φ ⊗ₜ ψ) (X.d x ⊗ₜ[ℚ] y + X.z x ⊗ₜ[ℚ] X.d y) = _
  rw [map_add, dualDistrib_apply, dualDistrib_apply]

/-- The coend of super vector spaces with an odd endomorphism has an even and an odd element with a
non-zero product. -/
theorem exists_coendMul_ne_zero : ∃ a ∈ oddEndoFiber.coendGrading 0,
    ∃ b ∈ oddEndoFiber.coendGrading 1, oddEndoFiber.coendMul a b ≠ 0 := by
  let P := OddEndo.plane
  let ψ : Module.Dual ℚ (oddEndoFiber.toFunctor.obj P) := LinearMap.snd ℚ ℚ ℚ
  let e₀ : oddEndoFiber.toFunctor.obj P := ((1, 0) : ℚ × ℚ)
  let e₁ : oddEndoFiber.toFunctor.obj P := ((0, 1) : ℚ × ℚ)
  have h₀ : e₀ ∈ oddEndoFiber.grading P 0 :=
    Prod.ext (by norm_num : (1 : ℚ) = (-1) ^ 0 * 1) (by norm_num : (-0 : ℚ) = (-1) ^ 0 * 0)
  have h₁ : e₁ ∈ oddEndoFiber.grading P 1 :=
    Prod.ext (by norm_num : (0 : ℚ) = (-1) ^ 1 * 0) (by norm_num : (-1 : ℚ) = (-1) ^ 1 * 1)
  have hψ : ψ ∈ SuperFiberFunctor.dualGrading oddEndoFiber P 1 := by
    refine (Submodule.mem_dualAnnihilator _).2 fun x hx => ?_
    have h : -(x : ℚ × ℚ).2 = (-1) ^ 0 * (x : ℚ × ℚ).2 := congrArg Prod.snd hx
    change (x : ℚ × ℚ).2 = 0
    linarith
  have a₀ := SuperFiberFunctor.mk_mem oddEndoFiber hψ h₀
  have a₁ := SuperFiberFunctor.mk_mem oddEndoFiber hψ h₁
  refine ⟨_, a₁, _, a₀, fun h => ?_⟩
  obtain ⟨T, hT⟩ := exists_dual_mk
  have c := (SuperFiberFunctor.coendMul_mk oddEndoFiber hψ h₁ hψ e₀).symm.trans h
  have e := dual_mk_mul hT P ψ ψ e₁ e₀
  have h' : (0 : ℚ) * 0 + -1 * 1 = 0 := e.symm.trans (by
    have := congrArg T c
    rw [map_smul, map_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num)))
  norm_num at h'

end AdditionalLemmas

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]

/-- Test (`Vec`): `length(X^{⊗n}) = (dim X)^n` for a finite-dimensional space `X`. -/
theorem krullDim_subobject_tensorPow (X : ModuleCat.{w} k) [Module.Finite k X] (n : ℕ) :
    Order.krullDim (Subobject (MonoidalCategory.tensorPowRight (C := ModuleCat.{w} k) X n)) =
      ((Module.finrank k X ^ n : ℕ) : WithBot ℕ∞) := by
  have key : ∀ n, Module.Finite k (MonoidalCategory.tensorPowRight (C := ModuleCat.{w} k) X n) ∧
      Module.finrank k (MonoidalCategory.tensorPowRight (C := ModuleCat.{w} k) X n) =
        Module.finrank k X ^ n := by
    intro n
    induction n with
    | zero => exact ⟨inferInstanceAs (Module.Finite k k), by
        change Module.finrank k k = _; simp⟩
    | succ n ih =>
      have := ih.1
      refine ⟨inferInstanceAs
        (Module.Finite k (X ⊗[k] MonoidalCategory.tensorPowRight (C := ModuleCat.{w} k) X n)), ?_⟩
      change Module.finrank k (X ⊗[k] MonoidalCategory.tensorPowRight (C := ModuleCat.{w} k) X n) = _
      rw [Module.finrank_tensorProduct, ih.2, pow_succ']
  have := (key n).1
  rw [Order.krullDim_eq_of_orderIso (ModuleCat.subobjectModule _), ← Module.coe_length,
    Module.length_eq_finrank, (key n).2]
  rfl

/-- A finite-dimensional space has subexponential growth, with constant `max (dim X) 1`. -/
theorem isSubexponential_of_finite (X : ModuleCat.{w} k) [Module.Finite k X] :
    MonoidalCategory.IsSubexponential X := by
  refine ⟨max (Module.finrank k X) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun n => ?_⟩
  rw [krullDim_subobject_tensorPow]
  have h := Nat.pow_le_pow_left (le_max_left (Module.finrank k X) 1) n
  exact_mod_cast h

end CategoryTheory

noncomputable section

open GradedObject.Monoidal Limits

namespace CategoryTheory.SuperVect

/-- `sVec` is preadditive: morphisms of graded objects are added degreewise. -/
instance preadditive : Preadditive (SuperVect k) where
  homGroup X Y := @Pi.addCommGroup (ZMod 2)
    (fun i => (X : ZMod 2 → ModuleCat.{w} k) i ⟶ (Y : ZMod 2 → ModuleCat.{w} k) i)
    (fun _ => Preadditive.homGroup _ _)
  add_comp _ _ _ f g h := funext fun i => Preadditive.add_comp _ _ _ (f i) (g i) (h i)
  comp_add _ _ _ f g h := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (h i)

variable (k) in
/-- `k` in degree `1` and `0` in degree `0`, as submodules of `k`. -/
def oddSub (i : ZMod 2) : Submodule k k := if i = 1 then ⊤ else ⊥

/-- The degree-`1` part of `δ` is `k`. -/
private lemma oddSub_one : oddSub k 1 = ⊤ := by unfold oddSub; exact if_pos rfl

/-- The degree-`0` part of `δ` is `0`. -/
private lemma oddSub_zero : oddSub k 0 = ⊥ := by unfold oddSub; exact if_neg (by decide)

variable (k) in
/-- The odd line `δ = Π k`, as a graded object. -/
def oddLineG : GradedObject (ZMod 2) (ModuleCat.{w} k) := fun i => ModuleCat.of k (oddSub k i)

variable (k) in
/-- The odd line `δ = Π k` (`k` in degree `1`), an object of `sVec`. -/
def oddLine : SuperVect k := oddLineG k

/-- The underlying graded object of a super vector space. -/
private def toGr (X : SuperVect k) : GradedObject (ZMod 2) (ModuleCat.{w} k) := X

/-- `ZMod 2 = {0, 1}`. -/
private lemma zmod_two_cases (i : ZMod 2) : i = 0 ∨ i = 1 :=
  (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i

/-- The degree-`0` part of `δ` is zero. -/
private lemma oddSub_zero_eq (x : oddSub k 0) : x = 0 :=
  Subtype.ext ((Submodule.mem_bot k).1 (oddSub_zero (k := k) ▸ x.2))

/-- `δ₀ = 0`. -/
private lemma oddLineG_isZero : IsZero (oddLineG k 0) :=
  have : Subsingleton (oddSub k 0) := ⟨fun a b => by rw [oddSub_zero_eq a, oddSub_zero_eq b]⟩
  @ModuleCat.isZero_of_subsingleton _ _ (ModuleCat.of k (oddSub k 0)) this

/-- `1 ∈ δ₁`. -/
private lemma one_mem_oddSub : (1 : k) ∈ oddSub k 1 := oddSub_one (k := k) ▸ Submodule.mem_top

/-- The basis vector `1` of `δ₁ = k`. -/
private def oddBasis : oddLineG k 1 := ⟨1, one_mem_oddSub⟩

/-- `x ⊗ y = (x y) • (1 ⊗ 1)` in `δ₁ ⊗ δ₁`. -/
private lemma tmul_eq (x y : oddLineG k 1) :
    x ⊗ₜ[k] y = (x.1 * y.1) • (oddBasis ⊗ₜ[k] oddBasis) := by
  have hx : x = x.1 • oddBasis := Subtype.ext (mul_one x.1).symm
  have hy : y = y.1 • oddBasis := Subtype.ext (mul_one y.1).symm
  conv_lhs => rw [hx, hy]
  rw [smul_tmul_smul]

/-- The unit of `sVec` vanishes in degree `1`. -/
private lemma unit_isZero : IsZero (toGr (𝟙_ (SuperVect k)) 1) := by
  change IsZero ((GradedObject.single (0 : ZMod 2)).obj (𝟙_ (ModuleCat.{w} k)) 1)
  exact (GradedObject.isInitialSingleObjApply 0 (𝟙_ (ModuleCat.{w} k)) 1 (by decide)).isZero

/-- An isomorphism of super vector spaces from isomorphisms in each degree. -/
private def isoMk {X Y : SuperVect k} (e : ∀ i, toGr X i ≅ toGr Y i) : X ≅ Y :=
  GradedObject.isoMk (toGr X) (toGr Y) e

/-- A super vector space with `X₀ ≅ k` and `X₁ = 0` is isomorphic to `𝟙`. -/
private lemma nonempty_iso_unit {X : SuperVect k} (e : toGr X 0 ≅ ModuleCat.of k k)
    (h : IsZero (toGr X 1)) : Nonempty (X ≅ 𝟙_ (SuperVect k)) :=
  ⟨isoMk fun i => by
    by_cases hi : i = 0
    · subst hi; exact e ≪≫ (tensorUnit₀ (C := ModuleCat.{w} k) (I := ZMod 2)).symm
    · obtain rfl : i = 1 := (zmod_two_cases i).resolve_left hi
      exact h.iso unit_isZero⟩

/-- `δ₁ ≅ k`. -/
private def oddLineOne : oddLineG k 1 ≅ ModuleCat.of k k :=
  ((LinearEquiv.ofEq (oddSub k 1) ⊤ oddSub_one).trans Submodule.topEquiv).toModuleIso

/-- A super vector space with `X₁ ≅ k` and `X₀ = 0` is isomorphic to `δ`. -/
private lemma nonempty_iso_oddLine {X : SuperVect k} (e : toGr X 1 ≅ ModuleCat.of k k)
    (h : IsZero (toGr X 0)) : Nonempty (X ≅ oddLine k) :=
  ⟨isoMk fun i => by
    by_cases hi : i = 0
    · subst hi; exact h.iso oddLineG_isZero
    · obtain rfl : i = 1 := (zmod_two_cases i).resolve_left hi
      exact e ≪≫ oddLineOne.symm⟩

/-- Maps out of `δ_i ⊗ δ_j` agree when `i = 0` or `j = 0`. -/
private lemma tensor_ext_of_zero {i j : ZMod 2} (hij : i = 0 ∨ j = 0) {Z : ModuleCat.{w} k}
    (f g : oddLineG k i ⊗ oddLineG k j ⟶ Z) : f = g := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  rcases hij with rfl | rfl
  · rw [show x = 0 from oddSub_zero_eq (k := k) x, zero_tmul, map_zero, map_zero]
  · rw [show y = 0 from oddSub_zero_eq (k := k) y, tmul_zero, map_zero, map_zero]

/-- Multiplication `δ_i ⊗ δ_j → k`. -/
private def mulHom (i j : ZMod 2) : oddLineG k i ⊗ oddLineG k j ⟶ ModuleCat.of k k :=
  ModuleCat.ofHom (TensorProduct.lift (LinearMap.mk₂ k
    (fun (x : oddLineG k i) (y : oddLineG k j) => x.1 * y.1)
    (fun x₁ x₂ y => add_mul x₁.1 x₂.1 y.1) (fun c x y => mul_assoc c x.1 y.1)
    (fun x y₁ y₂ => mul_add x.1 y₁.1 y₂.1) (fun c x y => mul_left_comm x.1 c y.1)))

/-- `k → δ₁ ⊗ δ₁`, `1 ↦ 1 ⊗ 1`. -/
private def oneOne : ModuleCat.of k k ⟶ oddLineG k 1 ⊗ oddLineG k 1 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (oddBasis ⊗ₜ[k] oddBasis))

/-- `1 ⊗ 1 ↦ 1`. -/
private lemma mulHom_oddBasis : (mulHom (k := k) 1 1).hom (oddBasis ⊗ₜ[k] oddBasis) = 1 := by
  rw [mulHom, ModuleCat.hom_ofHom, TensorProduct.lift.tmul]
  exact mul_one (1 : k)

/-- `1 ↦ 1 ⊗ 1`. -/
private lemma oneOne_one : (oneOne (k := k)).hom 1 = oddBasis ⊗ₜ[k] oddBasis := by
  rw [oneOne, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]

/-- `δ₁ ⊗ δ₁ → k → δ₁ ⊗ δ₁` is the identity. -/
private lemma mulHom_oneOne : mulHom (k := k) 1 1 ≫ oneOne = 𝟙 _ := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  rw [tmul_eq x y, ModuleCat.hom_comp, LinearMap.comp_apply, map_smul, mulHom_oddBasis,
    ← smul_eq_mul,
    map_smul, oneOne_one, ModuleCat.hom_id, LinearMap.id_apply]

/-- `k → δ₁ ⊗ δ₁ → k` is the identity. -/
private lemma oneOne_mulHom : oneOne ≫ mulHom (k := k) 1 1 = 𝟙 (ModuleCat.of k k) := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, oneOne_one, mulHom_oddBasis, ModuleCat.hom_id,
    LinearMap.id_apply]

/-- `(δ ⊗ δ)₀ ≅ δ₁ ⊗ δ₁ ≅ k`. -/
private def tensorZero :
    tensorObj (C := ModuleCat.{w} k) (oddLineG k) (oddLineG k) 0 ≅ ModuleCat.of k k where
  hom := tensorObjDesc fun i j _ => mulHom i j
  inv := oneOne ≫ ιTensorObj (oddLineG k) (oddLineG k) 1 1 0 (by decide)
  hom_inv_id := by
    refine tensorObj_ext _ _ fun i j h => ?_
    rcases zmod_two_cases i with rfl | rfl
    · exact tensor_ext_of_zero (.inl rfl) _ _
    rcases zmod_two_cases j with rfl | rfl
    · exact tensor_ext_of_zero (.inr rfl) _ _
    rw [ι_tensorObjDesc_assoc, Category.comp_id, ← Category.assoc, mulHom_oneOne, Category.id_comp]
  inv_hom_id := by
    rw [Category.assoc, ι_tensorObjDesc, oneOne_mulHom]

/-- `(δ ⊗ δ)₁ = δ₀ ⊗ δ₁ ⊕ δ₁ ⊗ δ₀ = 0`. -/
private lemma tensorOne_isZero : IsZero (tensorObj (oddLineG k) (oddLineG k) 1) := by
  refine (IsZero.iff_id_eq_zero _).2 (tensorObj_ext _ _ fun i j h => ?_)
  rcases zmod_two_cases i with rfl | rfl
  · exact tensor_ext_of_zero (.inl rfl) _ _
  rcases zmod_two_cases j with rfl | rfl
  · exact tensor_ext_of_zero (.inr rfl) _ _
  exact absurd h (by decide)

/-- The Koszul braiding of `δ` with itself is `-1` in each degree. -/
private lemma koszulBraiding_oddLineG (n : ZMod 2) :
    (koszulBraiding k (oddLineG k) (oddLineG k)).hom n = -𝟙 _ := by
  refine tensorObj_ext _ _ fun i j h => ?_
  rcases zmod_two_cases i with rfl | rfl
  · exact tensor_ext_of_zero (.inl rfl) _ _
  rcases zmod_two_cases j with rfl | rfl
  · exact tensor_ext_of_zero (.inr rfl) _ _
  subst h
  simp only [koszulBraiding, ι_tensorObjDesc, Preadditive.comp_neg, Category.comp_id,
    show (1 : ZMod 2).val * (1 : ZMod 2).val = 1 from rfl, pow_one, neg_smul, one_smul, neg_inj]
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [ModuleCat.MonoidalCategory.braiding_hom_apply]
  rw [tmul_eq x y, tmul_eq y x, mul_comm]

/-- `δ` is a fermion: `c_{δ,δ} = -1`. -/
private lemma braiding_oddLine : (β_ (oddLine k) (oddLine k)).hom = -𝟙 _ :=
  funext fun n => koszulBraiding_oddLineG n

/-- `δ ⊗ δ ≅ 𝟙`. -/
private lemma nonempty_tensor_iso : Nonempty (oddLine k ⊗ oddLine k ≅ 𝟙_ (SuperVect k)) :=
  nonempty_iso_unit tensorZero tensorOne_isZero

/-- A monomorphism of super vector spaces is injective in each degree. -/
private lemma injective_of_mono {X Y : SuperVect k} (f : X ⟶ Y) [Mono f] (i : ZMod 2) :
    Function.Injective (f i).hom := by
  let K : SuperVect k := fun j => ModuleCat.of k (LinearMap.ker (f j).hom)
  let g : K ⟶ X := fun j => ModuleCat.ofHom (LinearMap.ker (f j).hom).subtype
  have hg : g = 0 := (cancel_mono f).1 <| funext fun j =>
    ModuleCat.hom_ext (LinearMap.ext fun x => by
      show (f j).hom x.1 = (f j).hom 0
      rw [map_zero]
      exact x.2)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  exact congrArg (fun φ : K ⟶ X => (φ i).hom ⟨x, hx⟩) hg

/-- A morphism of super vector spaces bijective in each degree is an isomorphism. -/
private lemma isIso_of_bijective {X Y : SuperVect k} (f : X ⟶ Y)
    (h : ∀ i, Function.Bijective (f i).hom) : IsIso f := by
  have : ∀ i, IsIso (f i) := fun i =>
    (LinearEquiv.ofBijective (f i).hom (h i)).toModuleIso.isIso_hom
  exact GradedObject.isIso_of_isIso_apply (X := toGr X) (Y := toGr Y) f (hf := this)

/-- An isomorphism of super vector spaces is surjective in each degree. -/
private lemma surjective_of_isIso {X Y : SuperVect k} (f : X ⟶ Y) [IsIso f] (i : ZMod 2) :
    Function.Surjective (f i).hom := fun y =>
  ⟨((inv f) i).hom y, congrArg (fun φ : Y ⟶ Y => (φ i).hom y) (IsIso.inv_hom_id f)⟩

/-- `δ₁ ≠ 0`. -/
private lemma id_oddLine_ne_zero : 𝟙 (oddLineG k 1) ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun φ : oddLineG k 1 ⟶ oddLineG k 1 => (φ.hom oddBasis).1) h)

/-- `δ` is simple: a nonzero subobject of `δ` is all of `δ`. -/
instance : Simple (oddLine k) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      subst h0
      have h := IsIso.inv_hom_id (0 : Y ⟶ oddLine k)
      rw [Limits.comp_zero] at h
      exact id_oddLine_ne_zero (congrFun h.symm 1)
    · intro hf
      have h1 : f 1 ≠ 0 := fun h => hf (funext fun i => by
        by_cases hi : i = 0
        · subst hi; exact oddLineG_isZero.eq_of_tgt _ _
        · obtain rfl : i = 1 := (zmod_two_cases i).resolve_left hi
          exact h)
      obtain ⟨y, hy⟩ : ∃ y, (f 1).hom y ≠ 0 := by
        by_contra! H
        exact h1 (ModuleCat.hom_ext (LinearMap.ext H))
      have hy' : ((f 1).hom y).1 ≠ 0 := fun h => hy (Subtype.ext h)
      refine isIso_of_bijective f fun i => ⟨injective_of_mono f i, ?_⟩
      by_cases hi : i = 0
      · subst hi
        exact fun x => ⟨0, by rw [map_zero, oddSub_zero_eq (k := k) x]; rfl⟩
      · obtain rfl : i = 1 := (zmod_two_cases i).resolve_left hi
        intro x
        refine ⟨(x.1 / ((f 1).hom y).1) • y, Subtype.ext ?_⟩
        rw [map_smul]
        exact div_mul_cancel₀ x.1 hy'

/-- `δ ≇ 𝟙`: `δ₁ = k` while `𝟙₁ = 0`. -/
private lemma isEmpty_iso_unit : IsEmpty (oddLine k ≅ 𝟙_ (SuperVect k)) :=
  ⟨fun e => id_oddLine_ne_zero (k := k) <| by
    have h1 := congrFun e.hom_inv_id 1
    have h2 : e.hom 1 = 0 := unit_isZero.eq_of_tgt _ _
    refine h1.symm.trans ?_
    show e.hom 1 ≫ e.inv 1 = 0
    rw [h2, Limits.zero_comp]⟩

/-- Every simple super vector space is isomorphic to `𝟙` or to `δ`. -/
private lemma simple_iso (X : SuperVect k) [Simple X] :
    Nonempty (X ≅ 𝟙_ (SuperVect k)) ∨ Nonempty (X ≅ oddLine k) := by
  obtain ⟨i, v, hv⟩ : ∃ i, ∃ v : toGr X i, v ≠ 0 := by
    by_contra! H
    exact id_nonzero X (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => H i x))
  let Y : SuperVect k := fun j =>
    ModuleCat.of k (k ∙ (Pi.single (M := fun j => toGr X j) i v j))
  let f : Y ⟶ X := fun j => ModuleCat.ofHom (Submodule.subtype _)
  have : Mono f := ⟨fun g h e => funext fun j => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (congrArg (fun φ => (φ j).hom x) e))⟩
  have hf0 : f ≠ 0 := fun h => hv <| by
    have := congrArg (fun φ : Y ⟶ X => (φ i).hom
      ⟨Pi.single (M := fun j => toGr X j) i v i, Submodule.mem_span_singleton_self _⟩) h
    change Pi.single (M := fun j => toGr X j) i v i = 0 at this
    rwa [Pi.single_eq_same] at this
  have := (Simple.mono_isIso_iff_nonzero f).2 hf0
  have hs : ∀ j (x : toGr X j), x ∈ k ∙ (Pi.single (M := fun j => toGr X j) i v j) :=
    fun j x => by
      obtain ⟨y, rfl⟩ := surjective_of_isIso f j x
      exact y.2
  have hz : IsZero (toGr X (i + 1)) := by
    have : Subsingleton (toGr X (i + 1)) := ⟨fun a b => by
      have ha := hs _ a
      have hb := hs _ b
      rw [Pi.single_eq_of_ne (by rcases zmod_two_cases i with rfl | rfl <;> decide : i + 1 ≠ i),
        Submodule.span_singleton_eq_bot.2 rfl,
        Submodule.mem_bot] at ha hb
      rw [ha, hb]⟩
    exact ModuleCat.isZero_of_subsingleton _
  have htop : k ∙ v = ⊤ := eq_top_iff.2 fun x _ => by simpa using hs i x
  let e : toGr X i ≅ ModuleCat.of k k :=
    (((LinearEquiv.toSpanNonzeroSingleton k _ v hv).trans
      ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv)).toModuleIso).symm
  rcases zmod_two_cases i with rfl | rfl
  · exact .inl (nonempty_iso_unit e hz)
  · exact .inr (nonempty_iso_oddLine e hz)

end CategoryTheory.SuperVect

end

namespace CategoryTheory.SuperFiberFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] (F : SuperFiberFunctor k C)

/-- The tensor structure of `F₁` is even (`F` lands in `sVec`, not merely `Vec`): for `x` of degree
`i` and `y` of degree `j`, the degree-`(i + j)` component of `μ(x ⊗ y)` is `μ(x ⊗ y)` itself.
Catches a super fibre functor whose `μ` is not required to respect the grading.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem decompose_μ_tmul (X Y : C) {i j : ZMod 2} {x : F.toFunctor.obj X}
    {y : F.toFunctor.obj Y} (hx : x ∈ F.grading X i) (hy : y ∈ F.grading Y j) :
    decompose (F.grading (X ⊗ Y)) ((Functor.LaxMonoidal.μ F.toFunctor X Y).hom (x ⊗ₜ y)) (i + j) =
      ⟨(Functor.LaxMonoidal.μ F.toFunctor X Y).hom (x ⊗ₜ y), F.μ_mem X Y i j x y hx hy⟩ :=
  Subtype.ext (decompose_of_mem_same _ (F.μ_mem X Y i j x y hx hy))

end CategoryTheory.SuperFiberFunctor

section SpecPoint

variable {A : Type*} [Ring A] [Algebra k A] [Coalgebra k A] {𝒜 : ZMod 2 → Submodule k A}
  [GradedAlgebra 𝒜]

/-- The tautological point: `id : A → A` is an `A`-point of `G = Spec(A)`, `A` being itself a
supercommutative test algebra. Catches a Hopf superalgebra not required to be supercommutative.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem HopfSuperalgebra.id_mem_spec (h : HopfSuperalgebra 𝒜) :
    AlgHom.id k A ∈ HopfSuperalgebra.spec 𝒜 h 𝒜 h.supercomm := fun _ _ ha => ha

end SpecPoint

noncomputable section

namespace SuperPrepWitness

open TrivSqZeroExt DualNumber

section Even

variable (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]

/-- The purely even `ZMod 2`-grading on a `k`-module: `V₀ = V`, `V₁ = 0`. -/
def evenGrading : ZMod 2 → Submodule k V := fun i => if i = 0 then ⊤ else ⊥

theorem evenGrading_zero : evenGrading k V 0 = ⊤ := if_pos rfl

theorem evenGrading_one : evenGrading k V 1 = ⊥ := if_neg (by decide)

variable {k V}

theorem mem_evenGrading_zero (x : V) : x ∈ evenGrading k V 0 := by
  rw [evenGrading_zero]; trivial

theorem mem_evenGrading_of_eq_zero {i : ZMod 2} (hi : i = 0) (x : V) : x ∈ evenGrading k V i := by
  subst hi; exact mem_evenGrading_zero x

theorem eq_zero_of_mem_evenGrading_one {x : V} (h : x ∈ evenGrading k V 1) : x = 0 := by
  rwa [evenGrading_one, Submodule.mem_bot] at h

theorem zmod_two_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

theorem of_even_add (x y : V) :
    DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x + y, mem_evenGrading_zero _⟩ =
      DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x, mem_evenGrading_zero x⟩ +
        DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨y, mem_evenGrading_zero y⟩ :=
  map_add _ (⟨x, mem_evenGrading_zero x⟩ : evenGrading k V 0) ⟨y, mem_evenGrading_zero y⟩

/-- The purely even grading is a decomposition: `x ↦ x` in degree `0`. -/
instance evenGrading.decomposition : Decomposition (evenGrading k V) where
  decompose' x := DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x, mem_evenGrading_zero x⟩
  left_inv x := by simp [DirectSum.coeAddMonoidHom_of]
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero =>
      rw [map_zero]
      exact (congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.ext rfl)).trans
        (map_zero _)
    | of i a =>
      rw [DirectSum.coeAddMonoidHom_of]
      rcases zmod_two_cases i with rfl | rfl
      · exact congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.coe_eta a _)
      · obtain rfl : a = 0 := Subtype.ext (eq_zero_of_mem_evenGrading_one a.2)
        exact (congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.ext rfl)).trans
          ((map_zero _).trans (map_zero _).symm)
    | add a b ha hb =>
      rw [map_add]
      dsimp only at ha hb ⊢
      rw [of_even_add, ha, hb]

theorem decompose_evenGrading_zero (x : V) : (decompose (evenGrading k V) x 0 : V) = x :=
  decompose_of_mem_same _ (mem_evenGrading_zero x)

theorem decompose_evenGrading_one (x : V) : (decompose (evenGrading k V) x 1 : V) = 0 :=
  decompose_of_mem_ne _ (mem_evenGrading_zero x) (by decide)

end Even

section EvenAlgebra

variable (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]

/-- The purely even grading of an algebra is multiplicative. -/
instance evenGrading.gradedMonoid : SetLike.GradedMonoid (evenGrading k A) where
  one_mem := mem_evenGrading_zero 1
  mul_mem i j a b ha hb := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [add_zero]; exact mem_evenGrading_zero _
      · rw [eq_zero_of_mem_evenGrading_one hb, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_evenGrading_one ha, zero_mul]; exact zero_mem _

/-- The purely even grading of an algebra is an algebra grading. -/
instance evenGrading.gradedAlgebra : GradedAlgebra (evenGrading k A) where
  toGradedMonoid := inferInstance
  toDecomposition := inferInstance

variable {k A}

/-- On a purely even algebra the graded tensor product is the ordinary one: `of` is
multiplicative. -/
theorem of_mul_even (x y : A ⊗[k] A) :
    GradedTensorProduct.of k (evenGrading k A) (evenGrading k A) (x * y) =
      GradedTensorProduct.of k (evenGrading k A) (evenGrading k A) x *
        GradedTensorProduct.of k (evenGrading k A) (evenGrading k A) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ b₁ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a₂ b₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (evenGrading k A) (evenGrading k A)
        a₁ ⟨b₁, mem_evenGrading_zero b₁⟩ ⟨a₂, mem_evenGrading_zero a₂⟩ b₂).symm
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]

end EvenAlgebra

section EvenHopf

variable {k : Type*} [Field k] (A : Type*)

/-- A Hopf algebra, purely even, is a Hopf superalgebra. -/
theorem evenGrading.isHopfSuperalgebra [Ring A] [HopfAlgebra k A] :
    GradedAlgebra.IsHopfSuperalgebra (evenGrading k A) where
  comul_mem i a ha := by
    rcases zmod_two_cases i with rfl | rfl
    · have hs : Function.Surjective (evenGrading k A 0).subtype := fun x =>
        ⟨⟨x, mem_evenGrading_zero x⟩, rfl⟩
      have hs' : Function.Surjective (evenGrading k A (0 - 0)).subtype := fun x =>
        ⟨⟨x, mem_evenGrading_of_eq_zero (sub_zero _) x⟩, rfl⟩
      obtain ⟨y, hy⟩ := TensorProduct.map_surjective hs hs' (CoalgebraStruct.comul (R := k) a)
      exact Submodule.mem_iSup_of_mem 0 ⟨y, hy⟩
    · rw [eq_zero_of_mem_evenGrading_one ha, map_zero]; exact zero_mem _
  comul_one := by rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  comul_mul a b := by rw [Bialgebra.comul_mul, of_mul_even]
  counit_odd a ha := by rw [eq_zero_of_mem_evenGrading_one ha, map_zero]
  counit_one := Bialgebra.counit_one (R := k) (A := A)
  counit_mul a b := Bialgebra.counit_mul a b
  exists_antipode := ⟨HopfAlgebra.antipode k, HopfAlgebra.mul_antipode_rTensor_comul,
    HopfAlgebra.mul_antipode_lTensor_comul⟩

/-- A commutative Hopf algebra, purely even, is a supercommutative Hopf superalgebra. -/
theorem evenGrading.hopfSuperalgebra [CommRing A] [HopfAlgebra k A] :
    HopfSuperalgebra (evenGrading k A) where
  toIsHopfSuperalgebra := evenGrading.isHopfSuperalgebra A
  supercomm i j a b ha hb := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · simp [mul_comm]
      · simp [eq_zero_of_mem_evenGrading_one hb]
    · simp [eq_zero_of_mem_evenGrading_one ha]

end EvenHopf

section ZTwo

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev ZTwo : Type := Multiplicative (ZMod 2)

/-- The group algebra `ℚ[ℤ/2]`, Mathlib's Hopf algebra structure (`Δg = g ⊗ g`). -/
abbrev QZTwo : Type := MonoidAlgebra ℚ ZTwo

/-- The non-trivial group element `σ ∈ ℚ[ℤ/2]`. -/
def sigmaElt : QZTwo := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- The sign character `ℤ/2 → ℚ`, `σ ↦ -1`. -/
def signZTwo : ZTwo →* ℚ where
  toFun g := (-1 : ℚ) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem signZTwo_apply (g : ZTwo) : signZTwo g = (-1 : ℚ) ^ (Multiplicative.toAdd g).val := rfl

theorem signZTwo_mul_self (g : ZTwo) : signZTwo g * signZTwo g = 1 := by
  rw [signZTwo_apply, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem signZTwo_ofAdd_one : signZTwo (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
  rw [signZTwo_apply, toAdd_ofAdd, ZMod.val_one, pow_one]

/-- The purely even Hopf superalgebra `ℚ[ℤ/2]` (`G = ℤ/2`, an even finite group). -/
theorem groupAlgebraZTwoHopf : HopfSuperalgebra (evenGrading ℚ QZTwo) :=
  evenGrading.hopfSuperalgebra QZTwo

/-- The sign character as an algebra map `ℚ[ℤ/2] → ℚ`: the point `z ∈ G(ℚ)`. -/
def zChar : QZTwo →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ ZTwo signZTwo

theorem zChar_single (g : ZTwo) (r : ℚ) : zChar (MonoidAlgebra.single g r) = r * signZTwo g := by
  rw [zChar, MonoidAlgebra.lift_single, smul_eq_mul]

theorem zChar_sigmaElt : zChar sigmaElt = -1 := by
  rw [sigmaElt, zChar_single, signZTwo_ofAdd_one, one_mul]

/-- `z = σ ∈ ℤ/2 = G(ℚ)`, the sign character of `ℚ[ℤ/2]` (not the counit: `z(σ) = -1`): `z² = 1`,
and its adjoint action is the parity of the purely even `ℚ[ℤ/2]` — the pair `(ℤ/2, z)` of EGNO
Example 9.9.3, with `Rep(ℤ/2, z) = sVec`.
Catalogue: qt-def-rep-g-z. -/
def zTwoParity_prepWitness : groupAlgebraZTwoHopf.ParityElement where
  z := zChar
  map_odd a ha := by rw [eq_zero_of_mem_evenGrading_one ha, map_zero]
  sq := by
    ext g
    simp [zChar_single, signZTwo_mul_self]
  ad := by
    rw [superParity_eq_id_of_eq_bot _ (evenGrading_one ℚ QZTwo)]
    ext g
    simp [zChar_single, signZTwo_mul_self]

end ZTwo

section DualNumber

/-- `x ↦ x.fst`, the even coordinate, as a linear map. -/
def fstL : ℚ[ε] →ₗ[ℚ] ℚ where
  toFun := TrivSqZeroExt.fst
  map_add' := TrivSqZeroExt.fst_add
  map_smul' r x := TrivSqZeroExt.fst_smul r x

/-- `x ↦ x.snd`, the odd coordinate, as a linear map. -/
def sndL : ℚ[ε] →ₗ[ℚ] ℚ where
  toFun := TrivSqZeroExt.snd
  map_add' := TrivSqZeroExt.snd_add
  map_smul' r x := TrivSqZeroExt.snd_smul r x

@[simp] theorem fstL_apply (x : ℚ[ε]) : fstL x = x.fst := rfl

@[simp] theorem sndL_apply (x : ℚ[ε]) : sndL x = x.snd := rfl

/-- The super grading of `ℚ[ε]`: `1` even, `ε` odd. -/
def superGrading : ZMod 2 → Submodule ℚ ℚ[ε] :=
  fun i => if i = 0 then LinearMap.ker sndL else LinearMap.ker fstL

theorem mem_superGrading_zero (x : ℚ[ε]) : x ∈ superGrading 0 ↔ x.snd = 0 := by
  rw [superGrading, if_pos rfl, LinearMap.mem_ker, sndL_apply]

theorem mem_superGrading_one (x : ℚ[ε]) : x ∈ superGrading 1 ↔ x.fst = 0 := by
  rw [superGrading, if_neg (by decide), LinearMap.mem_ker, fstL_apply]

theorem one_mem_superGrading_zero : (1 : ℚ[ε]) ∈ superGrading 0 :=
  (mem_superGrading_zero 1).2 snd_one

theorem eps_mem_superGrading_one : (ε : ℚ[ε]) ∈ superGrading 1 :=
  (mem_superGrading_one ε).2 fst_eps

theorem eq_smul_one_add_smul_eps (x : ℚ[ε]) : x = x.fst • (1 : ℚ[ε]) + x.snd • ε := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq x]
  rw [inr_eq_smul_eps, ← inl_one, ← inl_smul, smul_eq_mul, mul_one]

theorem smul_one_mem_superGrading_zero (r : ℚ) : r • (1 : ℚ[ε]) ∈ superGrading 0 :=
  (mem_superGrading_zero _).2 (by rw [snd_smul, snd_one, smul_zero])

theorem smul_eps_mem_superGrading_one (r : ℚ) : r • (ε : ℚ[ε]) ∈ superGrading 1 :=
  (mem_superGrading_one _).2 (by rw [fst_smul, fst_eps, smul_zero])

/-- Every linear map out of `ℚ[ε]` is determined by its values at `1` and `ε`. -/
theorem dualNumber_linearMap_ext {N : Type*} [AddCommGroup N] [Module ℚ N] {f g : ℚ[ε] →ₗ[ℚ] N}
    (h1 : f 1 = g 1) (he : f ε = g ε) : f = g := by
  refine LinearMap.ext fun x => ?_
  rw [eq_smul_one_add_smul_eps x, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1,
    he]

/-- The decomposition `x = x.fst • 1 + x.snd • ε` as a linear map. -/
def superDecompose : ℚ[ε] →ₗ[ℚ] ⨁ i, ↥(superGrading i) :=
  DirectSum.lof ℚ (ZMod 2) (fun i => ↥(superGrading i)) 0 ∘ₗ
      LinearMap.codRestrict (superGrading 0) (fstL.smulRight 1)
        (fun c => smul_one_mem_superGrading_zero c.fst) +
    DirectSum.lof ℚ (ZMod 2) (fun i => ↥(superGrading i)) 1 ∘ₗ
      LinearMap.codRestrict (superGrading 1) (sndL.smulRight ε)
        (fun c => smul_eps_mem_superGrading_one c.snd)

theorem superDecompose_apply (x : ℚ[ε]) :
    superDecompose x =
      DirectSum.of (fun i => ↥(superGrading i)) 0 ⟨x.fst • 1, smul_one_mem_superGrading_zero _⟩ +
        DirectSum.of (fun i => ↥(superGrading i)) 1 ⟨x.snd • ε, smul_eps_mem_superGrading_one _⟩ :=
  rfl

/-- The super grading of `ℚ[ε]` is a decomposition. -/
instance superGrading.decomposition : Decomposition superGrading where
  decompose' := superDecompose
  left_inv x := by
    rw [superDecompose_apply, map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    exact (eq_smul_one_add_smul_eps x).symm
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of i a =>
      rw [DirectSum.coeAddMonoidHom_of, superDecompose_apply]
      rcases zmod_two_cases i with rfl | rfl
      · have ha := (mem_superGrading_zero _).1 a.2
        have h0 : (⟨(a : ℚ[ε]).fst • 1, smul_one_mem_superGrading_zero _⟩ : superGrading 0) = a :=
          Subtype.ext (by
            conv_rhs => rw [eq_smul_one_add_smul_eps (a : ℚ[ε])]
            rw [ha, zero_smul, add_zero])
        have h1 : (⟨(a : ℚ[ε]).snd • ε, smul_eps_mem_superGrading_one _⟩ : superGrading 1) = 0 :=
          Subtype.ext (by simp [ha])
        rw [h0, h1, map_zero, add_zero]
      · have ha := (mem_superGrading_one _).1 a.2
        have h0 : (⟨(a : ℚ[ε]).fst • 1, smul_one_mem_superGrading_zero _⟩ : superGrading 0) = 0 :=
          Subtype.ext (by simp [ha])
        have h1 : (⟨(a : ℚ[ε]).snd • ε, smul_eps_mem_superGrading_one _⟩ : superGrading 1) = a :=
          Subtype.ext (by
            conv_rhs => rw [eq_smul_one_add_smul_eps (a : ℚ[ε])]
            rw [ha, zero_smul, zero_add])
        rw [h0, h1, map_zero, zero_add]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The super grading of `ℚ[ε]` is multiplicative. -/
instance superGrading.gradedMonoid : SetLike.GradedMonoid superGrading where
  one_mem := one_mem_superGrading_zero
  mul_mem i j a b ha hb := by
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    · rw [add_zero, mem_superGrading_zero]
      rw [mem_superGrading_zero] at ha hb
      simp [ha, hb]
    · rw [zero_add, mem_superGrading_one]
      rw [mem_superGrading_one] at hb
      simp [fst_mul, hb]
    · rw [add_zero, mem_superGrading_one]
      rw [mem_superGrading_one] at ha
      simp [fst_mul, ha]
    · rw [show (1 : ZMod 2) + 1 = 0 from rfl, mem_superGrading_zero]
      rw [mem_superGrading_one] at ha hb
      simp [ha, hb]

/-- The super grading of `ℚ[ε]` is an algebra grading. -/
instance superGrading.gradedAlgebra : GradedAlgebra superGrading where
  toGradedMonoid := inferInstance
  toDecomposition := inferInstance

/-- `Δ : ℚ[ε] → ℚ[ε] ⊗ ℚ[ε]`, `1 ↦ 1 ⊗ 1`, `ε ↦ ε ⊗ 1 + 1 ⊗ ε` (`ε` primitive). -/
def comulDN : ℚ[ε] →ₗ[ℚ] ℚ[ε] ⊗[ℚ] ℚ[ε] :=
  fstL.smulRight ((1 : ℚ[ε]) ⊗ₜ[ℚ] 1) + sndL.smulRight (ε ⊗ₜ[ℚ] 1 + (1 : ℚ[ε]) ⊗ₜ[ℚ] ε)

theorem comulDN_apply (x : ℚ[ε]) :
    comulDN x = x.fst • ((1 : ℚ[ε]) ⊗ₜ[ℚ] 1) + x.snd • (ε ⊗ₜ[ℚ] 1 + (1 : ℚ[ε]) ⊗ₜ[ℚ] ε) := rfl

@[simp] theorem comulDN_one : comulDN 1 = (1 : ℚ[ε]) ⊗ₜ[ℚ] 1 := by
  rw [comulDN_apply, fst_one, snd_one, one_smul, zero_smul, add_zero]

@[simp] theorem comulDN_eps : comulDN ε = ε ⊗ₜ[ℚ] 1 + (1 : ℚ[ε]) ⊗ₜ[ℚ] ε := by
  rw [comulDN_apply, fst_eps, snd_eps, one_smul, zero_smul, zero_add]

/-- The coalgebra `ℚ[ε]` with `ε` primitive and `ε(ε) = 0` (a local instance only). -/
@[reducible] def dualNumberCoalgebra : Coalgebra ℚ ℚ[ε] where
  comul := comulDN
  counit := fstL
  coassoc := dualNumber_linearMap_ext (by simp) (by simp [tmul_add, add_tmul, add_assoc])
  rTensor_counit_comp_comul := dualNumber_linearMap_ext (by simp) (by simp)
  lTensor_counit_comp_comul := dualNumber_linearMap_ext (by simp) (by simp)

attribute [local instance] dualNumberCoalgebra

theorem comul_eq_comulDN : CoalgebraStruct.comul (R := ℚ) (A := ℚ[ε]) = comulDN := rfl

theorem counit_eq_fstL : CoalgebraStruct.counit (R := ℚ) (A := ℚ[ε]) = fstL := rfl

/-- The antipode `S(a + bε) = a - bε`. -/
def antipodeDN : ℚ[ε] →ₗ[ℚ] ℚ[ε] := fstL.smulRight 1 - sndL.smulRight ε

@[simp] theorem antipodeDN_one : antipodeDN 1 = 1 := by
  simp [antipodeDN]

@[simp] theorem antipodeDN_eps : antipodeDN ε = -ε := by
  simp [antipodeDN]

/-- `of ∘ Δ : ℚ[ε] → ℚ[ε] ⊗̂ ℚ[ε]`, the comultiplication into the graded tensor square. -/
def ofComul : ℚ[ε] →ₗ[ℚ] superGrading ᵍ⊗[ℚ] superGrading :=
  (GradedTensorProduct.of ℚ superGrading superGrading).toLinearMap ∘ₗ comulDN

theorem ofComul_apply (x : ℚ[ε]) :
    ofComul x = GradedTensorProduct.of ℚ superGrading superGrading (comulDN x) := rfl

theorem ofComul_one : ofComul 1 = 1 := by
  rw [ofComul_apply, comulDN_one, ← Algebra.TensorProduct.one_def, GradedTensorProduct.of_one]

theorem ofComul_eps :
    ofComul ε = (ε : ℚ[ε]) ᵍ⊗ₜ[ℚ] (1 : ℚ[ε]) + (1 : ℚ[ε]) ᵍ⊗ₜ[ℚ] (ε : ℚ[ε]) := by
  rw [ofComul_apply, comulDN_eps, map_add]

/-- The Koszul sign at work: `(ε ⊗ 1 + 1 ⊗ ε)² = ε ⊗ ε - ε ⊗ ε = 0` in `ℚ[ε] ⊗̂ ℚ[ε]`. -/
theorem sq_eps_tmul :
    ((ε : ℚ[ε]) ᵍ⊗ₜ[ℚ] (1 : ℚ[ε]) + (1 : ℚ[ε]) ᵍ⊗ₜ[ℚ] (ε : ℚ[ε]) :
        superGrading ᵍ⊗[ℚ] superGrading) *
      ((ε : ℚ[ε]) ᵍ⊗ₜ[ℚ] (1 : ℚ[ε]) + (1 : ℚ[ε]) ᵍ⊗ₜ[ℚ] (ε : ℚ[ε])) = 0 := by
  have hε : (ε : ℚ[ε]) ∈ superGrading 1 := eps_mem_superGrading_one
  have p1 := GradedTensorProduct.tmul_one_mul_coe_tmul superGrading superGrading (ε : ℚ[ε])
    (⟨ε, hε⟩ : superGrading 1) (1 : ℚ[ε])
  have p2 := GradedTensorProduct.tmul_one_mul_one_tmul superGrading superGrading (ε : ℚ[ε])
    (ε : ℚ[ε])
  have p3 := GradedTensorProduct.tmul_coe_mul_coe_tmul superGrading superGrading (1 : ℚ[ε])
    (⟨ε, hε⟩ : superGrading 1) (⟨ε, hε⟩ : superGrading 1) (1 : ℚ[ε])
  have p4 := GradedTensorProduct.tmul_coe_mul_one_tmul superGrading superGrading (1 : ℚ[ε])
    (⟨ε, hε⟩ : superGrading 1) (ε : ℚ[ε])
  dsimp only at p1 p2 p3 p4
  rw [add_mul, mul_add, mul_add]
  simp only [p1, p2, p3, p4, eps_mul_eps, mul_one, one_mul, uzpow_one, Units.smul_def,
    Units.val_neg, Units.val_one, neg_one_zsmul]
  simp [GradedTensorProduct.tmul]

/-- `Δ` is multiplicative for the Koszul-signed product on `ℚ[ε] ⊗̂ ℚ[ε]`. -/
theorem ofComul_mul (a b : ℚ[ε]) : ofComul (a * b) = ofComul a * ofComul b := by
  have key : (LinearMap.mul ℚ ℚ[ε]).compr₂ ofComul =
      (LinearMap.mul ℚ (superGrading ᵍ⊗[ℚ] superGrading)).compl₁₂ ofComul ofComul := by
    refine dualNumber_linearMap_ext (dualNumber_linearMap_ext ?_ ?_)
      (dualNumber_linearMap_ext ?_ ?_) <;>
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    · rw [one_mul, ofComul_one, one_mul]
    · rw [one_mul, ofComul_one, one_mul]
    · rw [mul_one, ofComul_one, mul_one]
    · rw [eps_mul_eps, map_zero, ofComul_eps, sq_eps_tmul]
  exact LinearMap.congr_fun₂ key a b

/-- `Λ(ξ) = ℚ[ε]`, `ε` odd and primitive, is a supercommutative Hopf superalgebra: `O(G_a^{0|1})`,
of dimension `2` with a one-dimensional odd part, whose `Δ` is multiplicative only for the
Koszul-signed product.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem dualNumberHopf_prepWitness : HopfSuperalgebra superGrading where
  supercomm i j a b ha hb := by
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    · simp [mul_comm]
    · simp [mul_comm]
    · simp [mul_comm]
    · rw [mem_superGrading_one] at ha hb
      have hab : a * b = 0 :=
        TrivSqZeroExt.ext (by simp [fst_mul, ha]) (by simp [ha, hb])
      have hba : b * a = 0 :=
        TrivSqZeroExt.ext (by simp [fst_mul, hb]) (by simp [ha, hb])
      rw [hab, hba, mul_zero]
  comul_mem i a ha := by
    rcases zmod_two_cases i with rfl | rfl
    · rw [mem_superGrading_zero] at ha
      rw [comul_eq_comulDN, comulDN_apply, ha, zero_smul, add_zero]
      refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0
        ⟨⟨1, one_mem_superGrading_zero⟩ ⊗ₜ ⟨1, ?_⟩, by simp⟩)
      rw [sub_zero]; exact one_mem_superGrading_zero
    · rw [mem_superGrading_one] at ha
      rw [comul_eq_comulDN, comulDN_apply, ha, zero_smul, zero_add]
      refine Submodule.smul_mem _ _ (add_mem (Submodule.mem_iSup_of_mem 1
        ⟨⟨ε, eps_mem_superGrading_one⟩ ⊗ₜ ⟨1, ?_⟩, by simp⟩) (Submodule.mem_iSup_of_mem 0
        ⟨⟨1, one_mem_superGrading_zero⟩ ⊗ₜ ⟨ε, ?_⟩, by simp⟩))
      · rw [sub_self]; exact one_mem_superGrading_zero
      · rw [sub_zero]; exact eps_mem_superGrading_one
  comul_one := by rw [comul_eq_comulDN, comulDN_one]
  comul_mul a b := by rw [comul_eq_comulDN]; exact ofComul_mul a b
  counit_odd a ha := by rw [counit_eq_fstL, fstL_apply]; exact (mem_superGrading_one a).1 ha
  counit_one := by rw [counit_eq_fstL, fstL_apply, fst_one]
  counit_mul a b := by rw [counit_eq_fstL, fstL_apply, fstL_apply, fstL_apply, fst_mul]
  exists_antipode :=
    ⟨antipodeDN, dualNumber_linearMap_ext (by simp [comul_eq_comulDN, counit_eq_fstL])
        (by simp [comul_eq_comulDN, counit_eq_fstL]),
      dualNumber_linearMap_ext (by simp [comul_eq_comulDN, counit_eq_fstL])
        (by simp [comul_eq_comulDN, counit_eq_fstL])⟩

end DualNumber

section SuperLine

/-- The coaction `1 ↦ 1 ⊗ 1`, `ε ↦ ε ⊗ σ` of `ℚ[ℤ/2]` on `ℚ^{1|1} = ℚ[ε]`: the grading. -/
def coactLine : ℚ[ε] →ₗ[ℚ] ℚ[ε] ⊗[ℚ] QZTwo :=
  (TensorProduct.mk ℚ ℚ[ε] QZTwo).flip 1 ∘ₗ fstL.smulRight 1 +
    (TensorProduct.mk ℚ ℚ[ε] QZTwo).flip sigmaElt ∘ₗ sndL.smulRight ε

theorem coactLine_apply (x : ℚ[ε]) :
    coactLine x = (x.fst • (1 : ℚ[ε])) ⊗ₜ[ℚ] (1 : QZTwo) + (x.snd • (ε : ℚ[ε])) ⊗ₜ[ℚ] sigmaElt :=
  rfl

@[simp] theorem coactLine_one : coactLine 1 = (1 : ℚ[ε]) ⊗ₜ[ℚ] (1 : QZTwo) := by
  rw [coactLine_apply, fst_one, snd_one, one_smul, zero_smul, zero_tmul, add_zero]

@[simp] theorem coactLine_eps : coactLine ε = (ε : ℚ[ε]) ⊗ₜ[ℚ] sigmaElt := by
  rw [coactLine_apply, fst_eps, snd_eps, one_smul, zero_smul, zero_tmul, zero_add]

theorem comul_sigmaElt : CoalgebraStruct.comul (R := ℚ) sigmaElt = sigmaElt ⊗ₜ[ℚ] sigmaElt := by
  simp [sigmaElt]

theorem counit_sigmaElt : CoalgebraStruct.counit (R := ℚ) sigmaElt = 1 := by
  rw [sigmaElt, MonoidAlgebra.counit_single, CommSemiring.counit_apply]

/-- The super line `ℚ^{1|1}` (`1` even, `ε` odd, both parts non-zero) as a super-comodule over
`ℚ[ℤ/2]`, coacting by the grading (EGNO Example 9.9.3: `Rep(ℤ/2, z) = sVec`).
Catalogue: qt-def-rep-g-z. -/
def superLine_prepWitness : SuperComodule superGrading (evenGrading ℚ QZTwo) where
  coact := coactLine
  coassoc := dualNumber_linearMap_ext (by simp [Algebra.TensorProduct.one_def])
    (by simp [comul_sigmaElt])
  coact_counit := dualNumber_linearMap_ext (by simp) (by simp [counit_sigmaElt])
  coact_mem i v hv := by
    rcases zmod_two_cases i with rfl | rfl
    · rw [mem_superGrading_zero] at hv
      rw [coactLine_apply, hv, zero_smul, zero_tmul, add_zero]
      exact Submodule.mem_iSup_of_mem 0 ⟨⟨_, smul_one_mem_superGrading_zero v.fst⟩ ⊗ₜ
        ⟨1, mem_evenGrading_of_eq_zero (sub_zero _) 1⟩, by simp⟩
    · rw [mem_superGrading_one] at hv
      rw [coactLine_apply, hv, zero_smul, zero_tmul, zero_add]
      exact Submodule.mem_iSup_of_mem 1 ⟨⟨_, smul_eps_mem_superGrading_one v.snd⟩ ⊗ₜ
        ⟨sigmaElt, mem_evenGrading_of_eq_zero (sub_self _) sigmaElt⟩, by simp⟩

/-- `z = σ` acts on `ℚ^{1|1}` by the parity automorphism: the super line lies in `Rep(ℤ/2, z)`.
Catalogue: qt-def-rep-g-z. -/
theorem superLine_isRepGz_prepWitness :
    SuperComodule.IsRepGz superGrading (evenGrading ℚ QZTwo) zTwoParity_prepWitness
      superLine_prepWitness := by
  refine dualNumber_linearMap_ext ?_ ?_
  · rw [superParity_of_mem_zero _ one_mem_superGrading_zero]
    simp [superLine_prepWitness, zTwoParity_prepWitness]
  · rw [superParity_of_mem_one _ eps_mem_superGrading_one]
    simp [superLine_prepWitness, zTwoParity_prepWitness, zChar_sigmaElt]

end SuperLine

section Fiber

/-- The fibre functor `Vec_ℚ → Vec_ℚ`, the inclusion of the finite-dimensional spaces. -/
abbrev vecFiber : FGModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ := (ModuleCat.isFG.{0} ℚ).ι

/-- The fibre functor of `Vec_ℚ = FGModuleCat ℚ` with every value purely even, viewed as a super
fibre functor in the sense of EGNO p. 303 (faithful, exact, on a non-trivial category, so
`H = O(G)` is commutative).
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
def vecSuperFiber_prepWitness : SuperFiberFunctor ℚ (FGModuleCat.{0} ℚ) where
  toFunctor := vecFiber
  monoidal := inferInstance
  additive := inferInstanceAs (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).Additive
  linear := (inferInstance : Functor.Linear ℚ (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)))
  faithful := inferInstance
  preservesFiniteLimits :=
    inferInstanceAs (Limits.PreservesFiniteLimits (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)))
  preservesFiniteColimits := inferInstanceAs
    (Limits.PreservesFiniteColimits (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)))
  finite X := inferInstanceAs (Module.Finite ℚ (X : Type))
  grading X := evenGrading ℚ (vecFiber.obj X)
  decomposition X := inferInstance
  map_decompose f x i := by
    rcases zmod_two_cases i with rfl | rfl
    · rw [decompose_evenGrading_zero, decompose_evenGrading_zero]
    · rw [decompose_evenGrading_one, decompose_evenGrading_one, map_zero]
  μ_mem X Y i j x y hx hy := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [add_zero]; exact mem_evenGrading_zero _
      · rw [eq_zero_of_mem_evenGrading_one hy, tmul_zero, map_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_evenGrading_one hx, zero_tmul, map_zero]; exact zero_mem _
  ε_mem := mem_evenGrading_zero _
  map_braiding X Y i j x y hx hy := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · have h := congrArg (fun g => (ModuleCat.Hom.hom g) (x ⊗ₜ[ℚ] y))
          (Functor.LaxBraided.braided (F := vecFiber) X Y)
        have hb : ((β_ (vecFiber.obj X) (vecFiber.obj Y)).hom).hom (x ⊗ₜ[ℚ] y) = y ⊗ₜ[ℚ] x :=
          rfl
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hb] at h
        rw [h, ZMod.val_zero, mul_zero, pow_zero, one_smul]
      · rw [eq_zero_of_mem_evenGrading_one hy, tmul_zero, map_zero, map_zero, zero_tmul,
          map_zero, smul_zero]
    · rw [eq_zero_of_mem_evenGrading_one hx, zero_tmul, map_zero, map_zero, tmul_zero, map_zero,
        smul_zero]

end Fiber

end SuperPrepWitness

end

section HopfSuperalgebra

/-- A Hopf superalgebra is not zero: its counit takes the unit to one. -/
theorem GradedAlgebra.IsHopfSuperalgebra.nontrivial {A : Type*} [Ring A] [Algebra k A]
    [Coalgebra k A] {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜]
    (h : GradedAlgebra.IsHopfSuperalgebra 𝒜) : Nontrivial A :=
  ⟨1, 0, fun e => one_ne_zero (h.counit_one.symm.trans (by rw [e, map_zero]))⟩

/-- A Hopf superalgebra has exactly one antipode, and the antipode is even. -/
theorem GradedAlgebra.IsHopfSuperalgebra.existsUnique_antipode {A : Type*} [Ring A] [Algebra k A]
    [Coalgebra k A] {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜]
    (h : GradedAlgebra.IsHopfSuperalgebra 𝒜) :
    ∃ S : A →ₗ[k] A, (∀ T : A →ₗ[k] A, LinearMap.mul' k A ∘ₗ T.lTensor A ∘ₗ CoalgebraStruct.comul =
      Algebra.linearMap k A ∘ₗ CoalgebraStruct.counit ↔ T = S) ∧
      ∀ (i : ZMod 2) (a : A), a ∈ 𝒜 i → S a ∈ 𝒜 i := by
  obtain ⟨S, hl, hr⟩ := h.exists_antipode
  have uniq (T : A →ₗ[k] A) (hT : LinearMap.mul' k A ∘ₗ T.lTensor A ∘ₗ CoalgebraStruct.comul =
      Algebra.linearMap k A ∘ₗ CoalgebraStruct.counit) : T = S := by
    have e₁ : WithConv.toConv S * WithConv.toConv LinearMap.id = 1 := congrArg WithConv.toConv hl
    have e₂ : WithConv.toConv LinearMap.id * WithConv.toConv T = 1 := congrArg WithConv.toConv hT
    exact (WithConv.toConv_injective (left_inv_eq_right_inv e₁ e₂)).symm
  refine ⟨S, fun T => ⟨uniq T, fun e => e ▸ hr⟩, fun i a ha => ?_⟩
  -- the even part of `S`
  let P : A →ₗ[k] A := ∑ i : ZMod 2, GradedAlgebra.proj 𝒜 i ∘ₗ S ∘ₗ GradedAlgebra.proj 𝒜 i
  have hP {i : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) : P a = GradedAlgebra.proj 𝒜 i (S a) := by
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp [GradedAlgebra.proj_apply, decompose_of_mem_same 𝒜 ha]
    · intro j _ hj
      simp [GradedAlgebra.proj_apply, decompose_of_mem_ne 𝒜 ha hj.symm]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hm {i : ZMod 2} {t : A ⊗[k] A} (ht : t ∈ ⨆ j : ZMod 2, LinearMap.range
      (TensorProduct.map (𝒜 j).subtype (𝒜 (i - j)).subtype)) :
      LinearMap.mul' k A (P.lTensor A t) =
        GradedAlgebra.proj 𝒜 i (LinearMap.mul' k A (S.lTensor A t)) := by
    induction ht using Submodule.iSup_induction' with
    | mem j t ht =>
      obtain ⟨u, rfl⟩ := ht
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul b c =>
        have : GradedAlgebra.proj 𝒜 i ((b : A) * S c) = b * GradedAlgebra.proj 𝒜 (i - j) (S c) := by
          have e := coe_decompose_mul_add_of_left_mem 𝒜 (j := i - j) (b := S c) b.2
          rwa [add_sub_cancel] at e
        simp [hP c.2, this]
      | add u v hu hv => simp only [map_add, hu, hv]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
  have : P = S := uniq P <| LinearMap.ext fun a => by
    refine DirectSum.Decomposition.inductionOn 𝒜 (by simp) (fun {i} a => ?_)
      (fun a b ha hb => by simp only [map_add, ha, hb]) a
    refine (hm (h.comul_mem i a a.2)).trans ((congrArg _ (LinearMap.congr_fun hr (a : A))).trans ?_)
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 _)
    · simp [h.counit_odd a a.2]
  rw [← this, hP ha]
  exact SetLike.coe_mem _

/-- `Λ(ξ) = ℚ[ε]` with `ε` odd and primitive (`Δε = ε ⊗ 1 + 1 ⊗ ε`) is a Hopf superalgebra.
Catches a `HopfSuperalgebra` whose `Δ` is asked to be multiplicative for the unsigned tensor
product `A ⊗ A`: there `Δ(ε)² = 2 ε ⊗ ε ≠ 0 = Δ(ε²)`.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem HopfSuperalgebra.exists_odd_primitive_dualNumber :
    ∃ (𝒜 : ZMod 2 → Submodule ℚ (DualNumber ℚ)) (_ : GradedAlgebra 𝒜)
      (_ : Coalgebra ℚ (DualNumber ℚ)), (DualNumber.eps : DualNumber ℚ) ∈ 𝒜 1 ∧
      CoalgebraStruct.comul (R := ℚ) (DualNumber.eps : DualNumber ℚ) =
        TensorProduct.tmul ℚ (DualNumber.eps : DualNumber ℚ) (1 : DualNumber ℚ) +
          TensorProduct.tmul ℚ (1 : DualNumber ℚ) (DualNumber.eps : DualNumber ℚ) ∧
      HopfSuperalgebra 𝒜 :=
  ⟨SuperPrepWitness.superGrading, inferInstance, SuperPrepWitness.dualNumberCoalgebra,
    SuperPrepWitness.eps_mem_superGrading_one, SuperPrepWitness.comulDN_eps,
    SuperPrepWitness.dualNumberHopf_prepWitness⟩

/-- `Rep(ℤ/2, z) = sVec` contains a representation on which `z` acts by `-1` on a non-zero odd
vector: the super line `ℚ^{1|1} = ℚ[ε]` over `ℚ[ℤ/2]`, `z` the sign character, at `ε`.
Catches a `Rep(G, z)` with the opposite sign convention (`z` acting by `-parity`, so by `+1` on odd
vectors) and one in which `z` is asked to act trivially (`Rep(G/⟨z⟩)`).
Catalogue: qt-def-rep-g-z. -/
theorem SuperComodule.exists_isRepGz_neg :
    ∃ (𝒱 : ZMod 2 → Submodule ℚ (DualNumber ℚ)) (_ : DirectSum.Decomposition 𝒱)
      (𝒜 : ZMod 2 → Submodule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
      (_ : GradedAlgebra 𝒜) (h : HopfSuperalgebra 𝒜) (z : h.ParityElement)
      (ρ : SuperComodule 𝒱 𝒜) (v : DualNumber ℚ), SuperComodule.IsRepGz 𝒱 𝒜 z ρ ∧ v ∈ 𝒱 1 ∧
        v ≠ 0 ∧
        TensorProduct.rid ℚ (DualNumber ℚ) (z.z.toLinearMap.lTensor (DualNumber ℚ) (ρ.coact v)) =
          -v :=
  ⟨SuperPrepWitness.superGrading, inferInstance,
    SuperPrepWitness.evenGrading ℚ SuperPrepWitness.QZTwo, inferInstance,
    SuperPrepWitness.groupAlgebraZTwoHopf, SuperPrepWitness.zTwoParity_prepWitness,
    SuperPrepWitness.superLine_prepWitness, DualNumber.eps,
    SuperPrepWitness.superLine_isRepGz_prepWitness, SuperPrepWitness.eps_mem_superGrading_one,
    fun h0 => by simpa using congrArg TrivSqZeroExt.snd h0,
    SuperComodule.IsRepGz.act_odd SuperPrepWitness.superLine_isRepGz_prepWitness
      SuperPrepWitness.eps_mem_superGrading_one⟩

/-- The group algebra of the permutations of three letters, purely even, is a Hopf algebra in super
vector spaces, but it is not supercommutative. Catches a definition of Hopf superalgebras that asks
for supercommutativity, and a definition of affine supergroups that does not. -/
theorem GradedAlgebra.IsHopfSuperalgebra.exists_not_hopfSuperalgebra :
    ∃ (𝒜 : ZMod 2 → Submodule ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) (_ : GradedAlgebra 𝒜),
      GradedAlgebra.IsHopfSuperalgebra 𝒜 ∧ ¬ HopfSuperalgebra 𝒜 := by
  refine ⟨SuperPrepWitness.evenGrading ℚ _, inferInstance,
    SuperPrepWitness.evenGrading.isHopfSuperalgebra _, fun h => ?_⟩
  have h' := h.supercomm 0 0 (MonoidAlgebra.of ℚ _ (Equiv.swap 0 1))
    (MonoidAlgebra.of ℚ _ (Equiv.swap 1 2)) (SuperPrepWitness.mem_evenGrading_zero _)
    (SuperPrepWitness.mem_evenGrading_zero _)
  simp only [ZMod.val_zero, mul_zero, pow_zero, one_mul, ← map_mul] at h'
  exact absurd (MonoidAlgebra.of_injective h') (by decide)

end HopfSuperalgebra
