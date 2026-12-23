import Canon.CategoryTheory.Monoidal.Symmetric.LieObject.Sanity

noncomputable section
universe v u
open CategoryTheory MonoidalCategory Limits
namespace LieObjectSanity

section SuperImage

open scoped TensorProduct

variable {k : Type*} [Field k] {L : Type*} [AddCommGroup L] [Module k L]
  (𝓛 : ZMod 2 → Submodule k L) [DirectSum.Decomposition 𝓛]

/-- The homogeneous component `x ↦ xᵢ` of a super vector space, as a linear map of the
underlying vector space.

See more: EGNO, Tensor categories, Exercise 9.9.7(iii).
Catalogue: qt-def-lie-superalgebra. -/
def superGradedProj (i : ZMod 2) : L →ₗ[k] L :=
  (𝓛 i).subtype ∘ₗ DirectSum.component k (ZMod 2) (fun i => 𝓛 i) i ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝓛).toLinearMap

/-- The image under `F : sVec → Vec` of the symmetry `σ_{L,L}` of sVec: the linear map of
`L ⊗ L` with `x ⊗ y ↦ (-1)^{mn} y ⊗ x` for `x` of parity `m`, `y` of parity `n`.

See more: EGNO, Tensor categories, Exercise 9.9.7(iii) (the braiding of `Rep(G, z)`).
Catalogue: qt-def-lie-superalgebra. -/
def superSignedSwap : L ⊗[k] L →ₗ[k] L ⊗[k] L :=
  ∑ i : ZMod 2, ∑ j : ZMod 2, (-1 : k) ^ (i.val * j.val) •
    (TensorProduct.comm k L L ∘ₗ TensorProduct.map (superGradedProj 𝓛 i) (superGradedProj 𝓛 j))

/-- The image under `F : sVec → Vec` of the cyclic permutation `(x ⊗ y) ⊗ z ↦ (y ⊗ z) ⊗ x`
(the module's `tensorCycle`: associator, then the symmetry `σ_{L, L ⊗ L}` of sVec), with the sign
`(-1)^{m (n + p)}` for `x, y, z` of parities `m, n, p`.

See more: EGNO, Tensor categories, Exercise 9.9.7(iii) (the braiding of `Rep(G, z)`).
Catalogue: qt-def-lie-superalgebra. -/
def superSignedCycle : (L ⊗[k] L) ⊗[k] L →ₗ[k] (L ⊗[k] L) ⊗[k] L :=
  ∑ i : ZMod 2, ∑ j : ZMod 2, ∑ l : ZMod 2, (-1 : k) ^ (i.val * (j + l).val) •
    ((TensorProduct.comm k L (L ⊗[k] L)).toLinearMap ∘ₗ
      (TensorProduct.assoc k L L L).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map (superGradedProj 𝓛 i) (superGradedProj 𝓛 j))
          (superGradedProj 𝓛 l))

variable {𝓛}

/-- On an element of parity `i`, the component of parity `j` is the element itself if `j = i`
and `0` otherwise.

See more: EGNO, Tensor categories, Exercise 9.9.7(iii).
Catalogue: qt-def-lie-superalgebra. -/
lemma superGradedProj_of_mem {i : ZMod 2} {x : L} (hx : x ∈ 𝓛 i) (j : ZMod 2) :
    superGradedProj 𝓛 j x = if i = j then x else 0 := by
  change (DirectSum.decompose 𝓛 x j : L) = _
  split_ifs with h
  · subst h; exact DirectSum.decompose_of_mem_same 𝓛 hx
  · exact DirectSum.decompose_of_mem_ne 𝓛 hx h

/-- The signed swap on homogeneous elements: `x ⊗ y ↦ (-1)^{ij} y ⊗ x` for `x ∈ L_i`, `y ∈ L_j`,
the source's formula for `σ_{XY}`.

See more: EGNO, Tensor categories, Exercise 9.9.7(iii) (the braiding of `Rep(G, z)`).
Catalogue: qt-def-lie-superalgebra. -/
lemma superSignedSwap_tmul {i j : ZMod 2} {x y : L} (hx : x ∈ 𝓛 i) (hy : y ∈ 𝓛 j) :
    superSignedSwap 𝓛 (x ⊗ₜ[k] y) = (-1 : k) ^ (i.val * j.val) • (y ⊗ₜ[k] x) := by
  rw [superSignedSwap, LinearMap.sum_apply, Finset.sum_eq_single i, LinearMap.sum_apply,
    Finset.sum_eq_single j]
  · simp [superGradedProj_of_mem hx, superGradedProj_of_mem hy]
  · intro j' _ hj'
    simp [superGradedProj_of_mem hy, Ne.symm hj']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro i' _ hi'
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j' _ => ?_
    simp [superGradedProj_of_mem hx, Ne.symm hi']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The signed cycle on homogeneous elements: `(x ⊗ y) ⊗ z ↦ (-1)^{i (j + l)} (y ⊗ z) ⊗ x` for
`x ∈ L_i`, `y ∈ L_j`, `z ∈ L_l`.

See more: EGNO, Tensor categories, Exercise 9.9.7(iii) (the braiding of `Rep(G, z)`).
Catalogue: qt-def-lie-superalgebra. -/
lemma superSignedCycle_tmul {i j l : ZMod 2} {x y z : L} (hx : x ∈ 𝓛 i) (hy : y ∈ 𝓛 j)
    (hz : z ∈ 𝓛 l) :
    superSignedCycle 𝓛 ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      (-1 : k) ^ (i.val * (j + l).val) • ((y ⊗ₜ[k] z) ⊗ₜ[k] x) := by
  rw [superSignedCycle, LinearMap.sum_apply, Finset.sum_eq_single i, LinearMap.sum_apply,
    Finset.sum_eq_single j, LinearMap.sum_apply, Finset.sum_eq_single l]
  · simp [superGradedProj_of_mem hx, superGradedProj_of_mem hy, superGradedProj_of_mem hz]
  · intro l' _ hl'
    simp [superGradedProj_of_mem hz, Ne.symm hl']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j' _ hj'
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun l' _ => ?_
    simp [superGradedProj_of_mem hy, Ne.symm hj']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro i' _ hi'
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun l' _ => ?_
    simp [superGradedProj_of_mem hx, Ne.symm hi']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A linear map out of `L ⊗ L` that vanishes on tensors of homogeneous elements is zero.

See more: EGNO, Tensor categories, Exercise 9.9.7(iii).
Catalogue: qt-def-lie-superalgebra. -/
lemma tensor_ext_homogeneous₂ {M : Type*} [AddCommGroup M] [Module k M]
    {g : L ⊗[k] L →ₗ[k] M}
    (h : ∀ (i j : ZMod 2) (x y : L), x ∈ 𝓛 i → y ∈ 𝓛 j → g (x ⊗ₜ[k] y) = 0) : g = 0 := by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.zero_apply]
  refine DirectSum.Decomposition.inductionOn 𝓛 (motive := fun x => g (x ⊗ₜ[k] y) = 0)
    (by rw [TensorProduct.zero_tmul, map_zero]) (fun {i} mx => ?_)
    (fun a c ha hc => by rw [TensorProduct.add_tmul, map_add, ha, hc, add_zero]) x
  refine DirectSum.Decomposition.inductionOn 𝓛 (motive := fun y => g ((mx : L) ⊗ₜ[k] y) = 0)
    (by rw [TensorProduct.tmul_zero, map_zero]) (fun {j} my => h i j _ _ mx.2 my.2)
    (fun a c ha hc => by rw [TensorProduct.tmul_add, map_add, ha, hc, add_zero]) y

/-- A linear map out of `(L ⊗ L) ⊗ L` that vanishes on tensors of homogeneous elements is zero.

See more: EGNO, Tensor categories, Exercise 9.9.7(iii).
Catalogue: qt-def-lie-superalgebra. -/
lemma tensor_ext_homogeneous₃ {M : Type*} [AddCommGroup M] [Module k M]
    {g : (L ⊗[k] L) ⊗[k] L →ₗ[k] M}
    (h : ∀ (i j l : ZMod 2) (x y z : L), x ∈ 𝓛 i → y ∈ 𝓛 j → z ∈ 𝓛 l →
      g ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = 0) : g = 0 := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  rw [LinearMap.zero_apply]
  refine DirectSum.Decomposition.inductionOn 𝓛
    (motive := fun x => g ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = 0)
    (by rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero]) (fun {i} mx => ?_)
    (fun a c ha hc => by rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, ha, hc,
      add_zero]) x
  refine DirectSum.Decomposition.inductionOn 𝓛
    (motive := fun y => g (((mx : L) ⊗ₜ[k] y) ⊗ₜ[k] z) = 0)
    (by rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]) (fun {j} my => ?_)
    (fun a c ha hc => by rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, ha, hc,
      add_zero]) y
  refine DirectSum.Decomposition.inductionOn 𝓛
    (motive := fun z => g (((mx : L) ⊗ₜ[k] (my : L)) ⊗ₜ[k] z) = 0)
    (by rw [TensorProduct.tmul_zero, map_zero]) (fun {l} mz => h i j l _ _ _ mx.2 my.2 mz.2)
    (fun a c ha hc => by rw [TensorProduct.tmul_add, map_add, ha, hc, add_zero]) z

/-- Multiplying the Jacobi identity read off `β ∘ (β ⊗ id) ∘ (id + c + c²)` by `(-1)^{il}` gives
the module's signed Jacobi identity, for parities `i, j, l`.

See more: EGNO, Tensor categories, Exercise 9.9.7(iii).
Catalogue: qt-def-lie-superalgebra. -/
lemma superJacobi_signs (i j l : ZMod 2) (A B C : L) :
    (-1 : k) ^ (i.val * l.val) • (A + (-1 : k) ^ (i.val * (j + l).val) • B +
      (-1 : k) ^ (i.val * (j + l).val) • (-1 : k) ^ (j.val * (l + i).val) • C) =
    (-1 : k) ^ (i.val * l.val) • A + (-1 : k) ^ (j.val * i.val) • B +
      (-1 : k) ^ (l.val * j.val) • C := by
  have sgn : ∀ a c : ℕ, a % 2 = c % 2 → (-1 : k) ^ a = (-1 : k) ^ c := fun a c h => by
    rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]
  have n1 : ∀ i j l : ZMod 2,
      (i.val * l.val + i.val * (j + l).val) % 2 = (j.val * i.val) % 2 := by decide
  have n2 : ∀ i j l : ZMod 2,
      (i.val * l.val + i.val * (j + l).val + j.val * (l + i).val) % 2 = (l.val * j.val) % 2 := by
    decide
  have h1 : (-1 : k) ^ (i.val * l.val) * (-1 : k) ^ (i.val * (j + l).val) =
      (-1 : k) ^ (j.val * i.val) := by
    rw [← pow_add]
    exact sgn _ _ (n1 i j l)
  have h2 : (-1 : k) ^ (i.val * l.val) * (-1 : k) ^ (i.val * (j + l).val) *
      (-1 : k) ^ (j.val * (l + i).val) = (-1 : k) ^ (l.val * j.val) := by
    rw [← pow_add, ← pow_add]
    exact sgn _ _ (n2 i j l)
  rw [smul_add, smul_add, smul_smul, h1, smul_smul, smul_smul, h2]

/-- Under the source's hypotheses (a super vector space `L = L₀ ⊕ L₁` over a field `k`, i.e. an
object of sVec, and a bilinear bracket `b`, i.e. `F(β)` for `β = b` on `L ⊗ L`),
`LieSuperalgebra` is the source's Lie superalgebra: `b` is the bracket of a `LieSuperalgebra`
structure on `(L, 𝓛)` iff `b` is even (so `β` is a morphism of sVec) and `β` satisfies, read
through the forgetful functor `F : sVec → Vec`, the skew-symmetry `β ∘ (id + σ) = 0` and the
Jacobi identity `β ∘ (β ⊗ id) ∘ (id + c + c²) = 0` of a Lie algebra in sVec, where `σ` is the
symmetry of sVec (`superSignedSwap`) and `c` the cyclic permutation `(123)` through it
(`superSignedCycle`, with `c² = (132)`). No hypothesis beyond the source's is bound: `k` is any
field (the source's ground field is a special case) and `L` of any dimension (ind-objects).
See more: EGNO, Tensor categories, Exercise 9.9.7(iii).
Catalogue: qt-def-lie-superalgebra. -/
theorem exists_lieSuperalgebra_iff_signed_lieObj_axioms (b : L →ₗ[k] L →ₗ[k] L) :
    (∃ S : LieSuperalgebra 𝓛, S.bracket = b) ↔
      (∀ (i j : ZMod 2) (x y : L), x ∈ 𝓛 i → y ∈ 𝓛 j → b x y ∈ 𝓛 (i + j)) ∧
      TensorProduct.lift b ∘ₗ (LinearMap.id + superSignedSwap 𝓛) = 0 ∧
      TensorProduct.lift b ∘ₗ TensorProduct.map (TensorProduct.lift b) LinearMap.id ∘ₗ
        (LinearMap.id + superSignedCycle 𝓛 + superSignedCycle 𝓛 ∘ₗ superSignedCycle 𝓛) = 0 := by
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨S.bracket_mem, tensor_ext_homogeneous₂ (𝓛 := 𝓛) fun i j x y hx hy => ?_,
      tensor_ext_homogeneous₃ (𝓛 := 𝓛) fun i j l x y z hx hy hz => ?_⟩
    · simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add,
        map_smul, superSignedSwap_tmul hx hy, TensorProduct.lift.tmul]
      rw [S.skew i j x y hx hy, neg_add_cancel]
    · have J := S.jacobi i j l x y z hx hy hz
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add,
        map_smul, superSignedCycle_tmul hx hy hz, superSignedCycle_tmul hy hz hx,
        TensorProduct.map_tmul, TensorProduct.lift.tmul]
      rw [← superJacobi_signs] at J
      exact (smul_eq_zero.1 J).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  · rintro ⟨heven, hskew, hjac⟩
    refine ⟨⟨b, heven, fun i j x y hx hy => ?_, fun i j l x y z hx hy hz => ?_⟩, rfl⟩
    · have E := LinearMap.congr_fun hskew (x ⊗ₜ[k] y)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add,
        map_smul, superSignedSwap_tmul hx hy, TensorProduct.lift.tmul,
        LinearMap.zero_apply] at E
      exact eq_neg_of_add_eq_zero_left E
    · have E := LinearMap.congr_fun hjac ((x ⊗ₜ[k] y) ⊗ₜ[k] z)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add,
        map_smul, superSignedCycle_tmul hx hy hz, superSignedCycle_tmul hy hz hx,
        TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.zero_apply] at E
      rw [← superJacobi_signs, E, smul_zero]

end SuperImage

end LieObjectSanity
end
