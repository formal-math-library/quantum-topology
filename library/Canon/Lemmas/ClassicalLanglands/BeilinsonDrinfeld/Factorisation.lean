import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Lattice
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Factorisation of lattices along disjoint divisors

Let `f` and `g` be elements of `S` that generate the unit ideal, let `K₁ = S[1/f]`, `K₂ = S[1/g]`
and `K = S[1/(fg)]`. A lattice of `Kⁿ` is the same as a lattice of `K₁ⁿ` and a lattice of `K₂ⁿ`,
and it is admissible exactly when these two are. So modifications along disjoint divisors are
pairs of modifications, which is the factorisation of the Beilinson–Drinfeld Grassmannian off the
diagonals.

## Main definitions

* `HopfAlgebra.IsPartAway`: submodules of `K₁ⁿ` and of `Kⁿ` that agree up to powers of `g`.

## Main results

* `HopfAlgebra.existsUnique_isPartAway`: every lattice of `Kⁿ` has exactly one part in `K₁ⁿ`.
* `HopfAlgebra.existsUnique_of_parts`: two lattices are the parts of exactly one lattice.
* `HopfAlgebra.isAdmissible_iff_parts`: it is admissible exactly when both parts are.
-/

noncomputable section

open Matrix TensorProduct

namespace HopfAlgebra

variable {S : Type*} [CommRing S] {K K₁ K₂ : Type*} [CommRing K] [CommRing K₁] [CommRing K₂]
  [Algebra S K] [Algebra S K₁] [Algebra S K₂] {n : ℕ} {f g : S}
  {ψ : K₁ →ₐ[S] K} {ψ₂ : K₂ →ₐ[S] K}

/-- `Λ₁` **agrees with** `Λ` up to powers of `g`. -/
structure IsPartAway (ψ : K₁ →ₐ[S] K) (g : S) (Λ : Submodule S (Fin n → K))
    (Λ₁ : Submodule S (Fin n → K₁)) : Prop where
  /-- Up to a power of `g`, the part maps into the lattice. -/
  exists_mem : ∀ w ∈ Λ₁, ∃ N : ℕ, g ^ N • (ψ ∘ w) ∈ Λ
  /-- Up to a power of `g`, the lattice comes from the part. -/
  exists_eq : ∀ x ∈ Λ, ∃ N : ℕ, ∃ w ∈ Λ₁, ψ ∘ w = g ^ N • x

/-- Powers that bring an element into a submodule may be enlarged. -/
theorem pow_smul_mem_of_le {M : Type*} [AddCommGroup M] [Module S M] {P : Submodule S M}
    {x : M} {N L : ℕ} (h : N ≤ L) (hx : g ^ N • x ∈ P) : g ^ L • x ∈ P := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul]
  exact P.smul_mem _ hx

/-- What powers of two coprime elements bring into a submodule lies in it. -/
theorem mem_of_pow_smul_mem {M : Type*} [AddCommGroup M] [Module S M] {P : Submodule S M}
    (hfg : IsCoprime f g) {x : M} {N L : ℕ} (hf : f ^ N • x ∈ P) (hg : g ^ L • x ∈ P) : x ∈ P := by
  obtain ⟨a, b, hab⟩ := hfg.pow (m := N) (n := L)
  have h : a • f ^ N • x + b • g ^ L • x ∈ P := add_mem (P.smul_mem a hf) (P.smul_mem b hg)
  rwa [smul_smul, smul_smul, ← add_smul, hab, one_smul] at h

/-- A map of algebras commutes with scaling vectors. -/
theorem algHom_comp_smul (ψ : K₁ →ₐ[S] K) (s : S) (w : Fin n → K₁) :
    ψ ∘ (s • w) = s • (ψ ∘ w) :=
  funext fun i ↦ map_smul ψ s (w i)

/-- A map of algebras commutes with dot products. -/
theorem algHom_dotProduct (ψ : K₁ →ₐ[S] K) (u w : Fin n → K₁) :
    ψ (u ⬝ᵥ w) = (ψ ∘ u) ⬝ᵥ (ψ ∘ w) := by
  simp [dotProduct, map_sum]

/-- The scaled image of a resolution of the identity resolves a scalar. -/
theorem sum_vecMulVec_smul_comp (ψ : K₁ →ₐ[S] K) {m : ℕ} {v φ : Fin m → Fin n → K₁}
    (h : ∑ a, Matrix.vecMulVec (v a) (φ a) = 1) (s t : S) :
    ∑ a, Matrix.vecMulVec (s • (ψ ∘ v a)) (t • (ψ ∘ φ a)) =
      algebraMap S K (s * t) • (1 : Matrix (Fin n) (Fin n) K) := by
  ext i j
  have hij : ψ ((∑ a, Matrix.vecMulVec (v a) (φ a)) i j) =
      ψ ((1 : Matrix (Fin n) (Fin n) K₁) i j) := congrArg (fun A ↦ ψ (A i j)) h
  simp only [Matrix.sum_apply, map_sum, Matrix.vecMulVec_apply, map_mul, Matrix.one_apply,
    apply_ite ψ, map_one, map_zero] at hij
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.smul_apply, Function.comp_apply,
    smul_mul_smul_comm, ← Finset.smul_sum, hij, Matrix.smul_apply, Matrix.one_apply]
  rw [algebraMap_smul]

/-- Two families resolving coprime scalars make a lattice. -/
theorem isFrameLattice_of_resolutions {Λ : Submodule S (Fin n → K)} {s t : S}
    (hst : IsCoprime s t) {m₁ m₂ : ℕ} {v₁ φ₁ : Fin m₁ → Fin n → K}
    {v₂ φ₂ : Fin m₂ → Fin n → K} (hv₁ : ∀ a, v₁ a ∈ Λ) (hφ₁ : ∀ a, φ₁ a ∈ dualFrame S Λ)
    (h₁ : ∑ a, Matrix.vecMulVec (v₁ a) (φ₁ a) = algebraMap S K s • 1) (hv₂ : ∀ a, v₂ a ∈ Λ)
    (hφ₂ : ∀ a, φ₂ a ∈ dualFrame S Λ)
    (h₂ : ∑ a, Matrix.vecMulVec (v₂ a) (φ₂ a) = algebraMap S K t • 1) :
    IsFrameLattice Λ := by
  obtain ⟨a, b, hab⟩ := hst
  refine ⟨m₁ + m₂, Fin.append (fun i ↦ algebraMap S K a • v₁ i) fun i ↦ algebraMap S K b • v₂ i,
    Fin.append φ₁ φ₂, fun c ↦ ?_, fun c ↦ ?_, ?_⟩
  · induction c using Fin.addCases with
    | left i => rw [Fin.append_left, algebraMap_smul]; exact Λ.smul_mem a (hv₁ i)
    | right i => rw [Fin.append_right, algebraMap_smul]; exact Λ.smul_mem b (hv₂ i)
  · induction c using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hφ₁ i
    | right i => rw [Fin.append_right]; exact hφ₂ i
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Matrix.smul_vecMulVec,
      ← Finset.smul_sum, h₁, h₂, smul_smul, ← map_mul, ← add_smul, ← map_add, hab, map_one,
      one_smul]

variable [IsLocalization.Away f K₁]

include f in
/-- Up to a power of `f`, a vector of `K₁ⁿ` is one of scalars. -/
theorem exists_pow_smul_mem_range (w : Fin n → K₁) : ∃ N : ℕ, ∀ i,
    f ^ N • w i ∈ LinearMap.range (Algebra.linearMap S K₁) := by
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_range f w
  exact ⟨N, fun i ↦ by rw [Algebra.smul_def]; exact hN i⟩

include f in
/-- Up to a power of `f`, every vector is in a lattice. -/
theorem exists_pow_smul_mem {Λ₁ : Submodule S (Fin n → K₁)} (hΛ₁ : IsFrameLattice Λ₁)
    (w : Fin n → K₁) : ∃ N : ℕ, f ^ N • w ∈ Λ₁ := by
  obtain ⟨N, hN⟩ := hΛ₁.exists_inBand f
  obtain ⟨L, hL⟩ := exists_pow_smul_mem_range (f := f) w
  choose s hs using hL
  refine ⟨N + L, ?_⟩
  convert hN.lower s using 1
  funext i
  rw [Pi.smul_apply, pow_add, mul_smul, ← hs i, Algebra.smul_def, map_mul,
    Algebra.linearMap_apply]

/-- The part is contained in every other one that is a lattice. -/
theorem IsPartAway.le (hψ : Function.Injective ψ) (hfg : IsCoprime f g)
    {Λ : Submodule S (Fin n → K)} {Λ₁ Λ₁' : Submodule S (Fin n → K₁)}
    (h : IsPartAway ψ g Λ Λ₁) (h' : IsPartAway ψ g Λ Λ₁') (hΛ₁' : IsFrameLattice Λ₁') :
    Λ₁ ≤ Λ₁' := by
  intro w hw
  obtain ⟨N, hN⟩ := h.exists_mem w hw
  obtain ⟨L, w', hw', he⟩ := h'.exists_eq _ hN
  obtain ⟨M, hM⟩ := exists_pow_smul_mem (f := f) hΛ₁' w
  refine mem_of_pow_smul_mem hfg hM (L := L + N) ?_
  rw [smul_smul, ← pow_add, ← algHom_comp_smul] at he
  rwa [← hψ.comp_left he]

/-- An element of `K₁` that a power of `g` makes a scalar in `K` is a scalar. -/
theorem mem_range_of_pow_smul (hψ : Function.Injective ψ) (hfg : IsCoprime f g) {y : K₁} {M : ℕ}
    (hy : g ^ M • ψ y ∈ LinearMap.range (Algebra.linearMap S K)) :
    y ∈ LinearMap.range (Algebra.linearMap S K₁) := by
  obtain ⟨L, hL⟩ := exists_pow_mul_mem_range f (fun _ : Fin 1 ↦ y)
  obtain ⟨s, hs⟩ := hy
  refine mem_of_pow_smul_mem hfg (N := L) (by rw [Algebra.smul_def]; exact hL 0)
    (L := M) ⟨s, hψ ?_⟩
  rw [Algebra.linearMap_apply, ψ.commutes, map_smul]
  exact hs

variable [IsLocalization.Away (f * g) K]

include f in
/-- Up to a power of `g`, every vector of `Kⁿ` comes from `K₁ⁿ`. -/
theorem exists_comp_eq_pow_smul (ψ : K₁ →ₐ[S] K) (x : Fin n → K) :
    ∃ N : ℕ, ∃ w : Fin n → K₁, ψ ∘ w = g ^ N • x := by
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_range (f * g) x
  choose s hs using hN
  refine ⟨N, fun i ↦ IsLocalization.mk' K₁ (s i) (⟨f ^ N, N, rfl⟩ : Submonoid.powers f),
    funext fun i ↦ ?_⟩
  have hu : IsUnit (algebraMap S K (f ^ N)) := by
    refine isUnit_of_mul_isUnit_left (y := algebraMap S K (g ^ N)) ?_
    rw [← map_mul, ← mul_pow, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (f * g)).pow N
  refine hu.mul_left_cancel ?_
  have hspec : algebraMap S K₁ (f ^ N) *
      IsLocalization.mk' K₁ (s i) (⟨f ^ N, N, rfl⟩ : Submonoid.powers f) = algebraMap S K₁ (s i) :=
    IsLocalization.mk'_spec' K₁ (s i) (⟨f ^ N, N, rfl⟩ : Submonoid.powers f)
  conv_lhs => rw [← ψ.commutes, Function.comp_apply, ← map_mul, hspec, ψ.commutes]
  rw [hs i, Pi.smul_apply, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_pow]

/-- The **part away from `g`** exists and is the only lattice agreeing with a lattice. -/
theorem existsUnique_isPartAway (hψ : Function.Injective ψ) (hfg : IsCoprime f g)
    {Λ : Submodule S (Fin n → K)} (hΛ : IsFrameLattice Λ) :
    ∃! Λ₁ : Submodule S (Fin n → K₁), IsFrameLattice Λ₁ ∧ IsPartAway ψ g Λ Λ₁ := by
  let Λ₁ : Submodule S (Fin n → K₁) :=
    { carrier := {w | ∃ N : ℕ, g ^ N • (ψ ∘ w) ∈ Λ}
      zero_mem' := ⟨0, by
        rw [show ψ ∘ (0 : Fin n → K₁) = 0 from funext fun _ ↦ map_zero ψ, smul_zero]
        exact zero_mem _⟩
      add_mem' := fun {a b} ⟨N, hN⟩ ⟨L, hL⟩ ↦ ⟨max N L, by
        rw [show ψ ∘ (a + b) = ψ ∘ a + ψ ∘ b from funext fun _ ↦ map_add ψ _ _, smul_add]
        exact add_mem (pow_smul_mem_of_le (le_max_left _ _) hN)
          (pow_smul_mem_of_le (le_max_right _ _) hL)⟩
      smul_mem' := fun s w ⟨N, hN⟩ ↦ ⟨N, by
        rw [algHom_comp_smul, smul_comm]; exact Λ.smul_mem s hN⟩ }
  have hpart : IsPartAway ψ g Λ Λ₁ := ⟨fun w hw ↦ hw, fun x hx ↦
    let ⟨N, w, hw⟩ := exists_comp_eq_pow_smul (f := f) ψ x
    ⟨N, w, ⟨0, by rw [pow_zero, one_smul, hw]; exact Λ.smul_mem _ hx⟩, hw⟩⟩
  suffices hlat : IsFrameLattice Λ₁ from ⟨Λ₁, ⟨hlat, hpart⟩, fun Λ' h' ↦
    le_antisymm (h'.2.le hψ hfg hpart hlat) (hpart.le hψ hfg h'.2 h'.1)⟩
  have hback := fun y M ↦ mem_range_of_pow_smul (f := f) hψ hfg (y := y) (M := M)
  obtain ⟨m, v, φ, hv, hφ, hres⟩ := id hΛ
  choose N₁ v' hv' using fun a ↦ exists_comp_eq_pow_smul (f := f) (g := g) ψ (v a)
  choose N₂ φ' hφ' using fun a ↦ exists_comp_eq_pow_smul (f := f) (g := g) ψ (φ a)
  set N := max (Finset.univ.sup N₁) (Finset.univ.sup N₂)
  have hv₁ : ∀ a, ψ ∘ (g ^ (N - N₁ a) • v' a) = g ^ N • v a := fun a ↦ by
    rw [algHom_comp_smul, hv', smul_smul, ← pow_add, Nat.sub_add_cancel
      ((Finset.le_sup (f := N₁) (Finset.mem_univ a)).trans (le_max_left _ _))]
  have hφ₁ : ∀ a, ψ ∘ (g ^ (N - N₂ a) • φ' a) = g ^ N • φ a := fun a ↦ by
    rw [algHom_comp_smul, hφ', smul_smul, ← pow_add, Nat.sub_add_cancel
      ((Finset.le_sup (f := N₂) (Finset.mem_univ a)).trans (le_max_right _ _))]
  obtain ⟨M, hM⟩ := hΛ.exists_inBand (f * g)
  refine isFrameLattice_of_resolutions (s := g ^ (N + N)) (t := f ^ (M + M))
    ((hfg.pow (m := M + M) (n := N + N)).symm) (v₁ := fun a ↦ g ^ (N - N₁ a) • v' a)
    (φ₁ := fun a ↦ g ^ (N - N₂ a) • φ' a) (v₂ := fun i : Fin n ↦ f ^ M • Pi.single i 1)
    (φ₂ := fun i : Fin n ↦ f ^ M • Pi.single i 1)
    (fun a ↦ ⟨0, by rw [pow_zero, one_smul, hv₁]; exact Λ.smul_mem _ (hv a)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro a w ⟨L, hw⟩
    refine hback _ L ?_
    rw [algHom_dotProduct, hφ₁, smul_dotProduct, smul_comm, ← dotProduct_smul]
    exact Submodule.smul_mem _ _ (hφ a _ hw)
  · have h : ∑ a, Matrix.vecMulVec (ψ ∘ (g ^ (N - N₁ a) • v' a))
        (ψ ∘ (g ^ (N - N₂ a) • φ' a)) = algebraMap S K (g ^ (N + N)) • 1 := by
      simp only [hv₁, hφ₁, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul,
        ← Finset.smul_sum, hres, algebraMap_smul, ← pow_add]
    ext i j
    refine hψ ?_
    have h' := congrFun (congrFun h i) j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Function.comp_apply] at h'
    rw [Matrix.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul, ψ.commutes,
      Matrix.one_apply, apply_ite ψ, map_one, map_zero, ← Matrix.one_apply, ← h']
    exact Finset.sum_congr rfl fun a _ ↦ map_mul ψ _ _
  · intro i
    refine ⟨M, ?_⟩
    convert hM.lower (Pi.single i 1) using 1
    funext j
    simp [Pi.single_apply, apply_ite ψ, apply_ite (algebraMap S K), Algebra.smul_def, mul_pow,
      mul_comm, eq_comm]
  · rintro i w ⟨L, hw⟩
    refine hback _ (M + L) ?_
    rw [dotProduct_comm, dotProduct_smul, dotProduct_single, mul_one, map_smul, smul_smul,
      pow_add, mul_right_comm, ← mul_pow, mul_comm g f, mul_smul, Algebra.smul_def]
    exact hM.upper hw i
  · ext i j
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.one_apply,
      Algebra.smul_def, pow_add]

variable [IsLocalization.Away g K₂]

omit [IsLocalization.Away f K₁] [IsLocalization.Away (f * g) K] [IsLocalization.Away g K₂] in
/-- A lattice is recovered from its two parts. -/
theorem mem_iff_parts (hfg : IsCoprime f g) {Λ : Submodule S (Fin n → K)}
    {Λ₁ : Submodule S (Fin n → K₁)} {Λ₂ : Submodule S (Fin n → K₂)}
    (h₁ : IsPartAway ψ g Λ Λ₁) (h₂ : IsPartAway ψ₂ f Λ Λ₂) (x : Fin n → K) :
    x ∈ Λ ↔ (∃ N : ℕ, ∃ w ∈ Λ₁, ψ ∘ w = g ^ N • x) ∧
      ∃ N : ℕ, ∃ w ∈ Λ₂, ψ₂ ∘ w = f ^ N • x := by
  refine ⟨fun hx ↦ ⟨h₁.exists_eq x hx, h₂.exists_eq x hx⟩, ?_⟩
  rintro ⟨⟨N, w, hw, he⟩, L, u, hu, he'⟩
  obtain ⟨M, hM⟩ := h₁.exists_mem w hw
  obtain ⟨J, hJ⟩ := h₂.exists_mem u hu
  rw [he, smul_smul, ← pow_add] at hM
  rw [he', smul_smul, ← pow_add] at hJ
  exact mem_of_pow_smul_mem hfg hJ hM

include f in
omit [IsLocalization.Away (f * g) K] in
/-- Some power of `g` brings any vector of `K₁ⁿ` into the multiples, up to powers of `f`, of a
lattice of `K₂ⁿ`. -/
theorem exists_pow_smul_eq_comp (ψ₂ : K₂ →ₐ[S] K) {Λ₂ : Submodule S (Fin n → K₂)}
    (hΛ₂ : IsFrameLattice Λ₂) (w : Fin n → K₁) :
    ∃ M L : ℕ, ∃ u ∈ Λ₂, ψ₂ ∘ u = f ^ L • g ^ M • (ψ ∘ w) := by
  obtain ⟨L, hL⟩ := exists_pow_smul_mem_range (f := f) w
  choose s hs using hL
  obtain ⟨M, hM⟩ := hΛ₂.exists_inBand g
  refine ⟨M, L, _, hM.lower s, funext fun i ↦ ?_⟩
  have e := congrArg ψ (hs i)
  simp only [Algebra.linearMap_apply, ψ.commutes, map_smul] at e
  simp only [Function.comp_apply, Pi.smul_apply, ψ₂.commutes, map_mul, e]
  simp only [Algebra.smul_def]
  ring

include f in
omit [IsLocalization.Away (f * g) K] in
/-- A covector of the first part, times a power of `g`, is integral on what both parts cut out. -/
theorem exists_pow_forall_dotProduct (hfg : IsCoprime f g) (ψ₂ : K₂ →ₐ[S] K)
    {Λ₁ : Submodule S (Fin n → K₁)} {Λ₂ : Submodule S (Fin n → K₂)}
    (hΛ₂ : IsFrameLattice Λ₂) {ξ : Fin n → K₁} (hξ : ξ ∈ dualFrame S Λ₁) :
    ∃ M : ℕ, ∀ x : Fin n → K, (∃ N : ℕ, ∃ w ∈ Λ₁, ψ ∘ w = g ^ N • x) →
      (∃ N : ℕ, ∃ u ∈ Λ₂, ψ₂ ∘ u = f ^ N • x) →
      g ^ M • ((ψ ∘ ξ) ⬝ᵥ x) ∈ LinearMap.range (Algebra.linearMap S K) := by
  obtain ⟨L, hL⟩ := exists_pow_smul_mem_range (f := f) ξ
  obtain ⟨M, hM⟩ := hΛ₂.exists_inBand g
  refine ⟨M, fun x ⟨N, w, hw, he⟩ ⟨J, u, hu, he'⟩ ↦
    mem_of_pow_smul_mem hfg (N := L + J) ?_ (L := N) ?_⟩
  · choose s hs using hL
    choose r hr using hM.upper hu
    refine ⟨∑ i, s i * r i, ?_⟩
    simp only [dotProduct, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e₁ := congrArg ψ (hs i)
    have e₂ := congrArg ψ₂ (hr i)
    have e₃ := congrFun he' i
    simp only [Algebra.linearMap_apply, ψ.commutes, map_smul, map_mul, ψ₂.commutes,
      Function.comp_apply, Pi.smul_apply] at e₁ e₂ e₃
    rw [Algebra.linearMap_apply, map_mul, e₁, e₂, e₃]
    simp only [Function.comp_apply, Algebra.smul_def, map_pow, map_mul, pow_add]
    ring
  · obtain ⟨r, hr⟩ := hξ w hw
    refine ⟨g ^ M * r, ?_⟩
    rw [Algebra.linearMap_apply, map_mul, smul_comm, ← dotProduct_smul, ← he,
      ← algHom_dotProduct, ← hr, ψ.commutes, Algebra.smul_def]

/-- **Factorisation**: two lattices are the parts of exactly one lattice. -/
theorem existsUnique_of_parts (hfg : IsCoprime f g) {Λ₁ : Submodule S (Fin n → K₁)}
    {Λ₂ : Submodule S (Fin n → K₂)} (hΛ₁ : IsFrameLattice Λ₁) (hΛ₂ : IsFrameLattice Λ₂) :
    ∃! Λ : Submodule S (Fin n → K),
      IsFrameLattice Λ ∧ IsPartAway ψ g Λ Λ₁ ∧ IsPartAway ψ₂ f Λ Λ₂ := by
  have : IsLocalization.Away (g * f) K := by rw [mul_comm]; infer_instance
  let A : Submodule S (Fin n → K) :=
    { carrier := {x | ∃ N : ℕ, ∃ w ∈ Λ₁, ψ ∘ w = g ^ N • x}
      zero_mem' := ⟨0, 0, zero_mem _, funext fun _ ↦ by simp⟩
      add_mem' := fun {a b} ⟨N, u, hu, hu'⟩ ⟨L, w, hw, hw'⟩ ↦
        ⟨N + L, g ^ L • u + g ^ N • w, add_mem (Λ₁.smul_mem _ hu) (Λ₁.smul_mem _ hw), by
          rw [show ψ ∘ (g ^ L • u + g ^ N • w) = ψ ∘ (g ^ L • u) + ψ ∘ (g ^ N • w) from
            funext fun _ ↦ map_add ψ _ _, algHom_comp_smul, algHom_comp_smul, hu', hw',
            smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm L N, smul_add]⟩
      smul_mem' := fun s x ⟨N, w, hw, hw'⟩ ↦
        ⟨N, s • w, Λ₁.smul_mem _ hw, by rw [algHom_comp_smul, hw', smul_comm]⟩ }
  let B : Submodule S (Fin n → K) :=
    { carrier := {x | ∃ N : ℕ, ∃ w ∈ Λ₂, ψ₂ ∘ w = f ^ N • x}
      zero_mem' := ⟨0, 0, zero_mem _, funext fun _ ↦ by simp⟩
      add_mem' := fun {a b} ⟨N, u, hu, hu'⟩ ⟨L, w, hw, hw'⟩ ↦
        ⟨N + L, f ^ L • u + f ^ N • w, add_mem (Λ₂.smul_mem _ hu) (Λ₂.smul_mem _ hw), by
          rw [show ψ₂ ∘ (f ^ L • u + f ^ N • w) = ψ₂ ∘ (f ^ L • u) + ψ₂ ∘ (f ^ N • w) from
            funext fun _ ↦ map_add ψ₂ _ _, algHom_comp_smul, algHom_comp_smul, hu', hw',
            smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm L N, smul_add]⟩
      smul_mem' := fun s x ⟨N, w, hw, hw'⟩ ↦
        ⟨N, s • w, Λ₂.smul_mem _ hw, by rw [algHom_comp_smul, hw', smul_comm]⟩ }
  have hmem₁ : ∀ w ∈ Λ₁, ∃ M, g ^ M • (ψ ∘ w) ∈ A ⊓ B := fun w hw ↦ by
    obtain ⟨M, L, u, hu, he⟩ := exists_pow_smul_eq_comp (f := f) (g := g) (ψ := ψ) ψ₂ hΛ₂ w
    exact ⟨M, ⟨0, g ^ M • w, Λ₁.smul_mem _ hw, by rw [pow_zero, one_smul, algHom_comp_smul]⟩,
      L, u, hu, he⟩
  have hmem₂ : ∀ w ∈ Λ₂, ∃ M, f ^ M • (ψ₂ ∘ w) ∈ A ⊓ B := fun w hw ↦ by
    obtain ⟨M, L, u, hu, he⟩ := exists_pow_smul_eq_comp (f := g) (g := f) (ψ := ψ₂) ψ hΛ₁ w
    exact ⟨M, ⟨L, u, hu, he⟩,
      0, f ^ M • w, Λ₂.smul_mem _ hw, by rw [pow_zero, one_smul, algHom_comp_smul]⟩
  have hp₁ : IsPartAway ψ g (A ⊓ B) Λ₁ := ⟨hmem₁, fun x hx ↦ hx.1⟩
  have hp₂ : IsPartAway ψ₂ f (A ⊓ B) Λ₂ := ⟨hmem₂, fun x hx ↦ hx.2⟩
  refine ⟨A ⊓ B, ⟨?_, hp₁, hp₂⟩, fun Λ h ↦ ?_⟩
  · obtain ⟨m₁, v₁, φ₁, hv₁, hφ₁, hres₁⟩ := id hΛ₁
    obtain ⟨m₂, v₂, φ₂, hv₂, hφ₂, hres₂⟩ := id hΛ₂
    choose a₁ ha₁ using fun i ↦ hmem₁ _ (hv₁ i)
    choose a₂ ha₂ using fun i ↦ hmem₂ _ (hv₂ i)
    choose b₁ hb₁ using fun i ↦ exists_pow_forall_dotProduct (ψ := ψ) (f := f) (g := g) hfg ψ₂ hΛ₂ (hφ₁ i)
    choose b₂ hb₂ using fun i ↦ exists_pow_forall_dotProduct (ψ := ψ₂) (f := g) (g := f) hfg.symm ψ hΛ₁ (hφ₂ i)
    refine isFrameLattice_of_resolutions
      (s := g ^ Finset.univ.sup a₁ * g ^ Finset.univ.sup b₁)
      (t := f ^ Finset.univ.sup a₂ * f ^ Finset.univ.sup b₂) ?_
      (fun i ↦ pow_smul_mem_of_le (Finset.le_sup (f := a₁) (Finset.mem_univ i)) (ha₁ i))
      (fun i x hx ↦ ?_) (sum_vecMulVec_smul_comp ψ hres₁ _ _)
      (fun i ↦ pow_smul_mem_of_le (Finset.le_sup (f := a₂) (Finset.mem_univ i)) (ha₂ i))
      (fun i x hx ↦ ?_) (sum_vecMulVec_smul_comp ψ₂ hres₂ _ _)
    · rw [← pow_add, ← pow_add]
      exact hfg.symm.pow
    · rw [smul_dotProduct]
      exact pow_smul_mem_of_le (P := LinearMap.range (Algebra.linearMap S K))
        (Finset.le_sup (f := b₁) (Finset.mem_univ i)) (hb₁ i x hx.1 hx.2)
    · rw [smul_dotProduct]
      exact pow_smul_mem_of_le (P := LinearMap.range (Algebra.linearMap S K))
        (Finset.le_sup (f := b₂) (Finset.mem_univ i)) (hb₂ i x hx.2 hx.1)
  · ext x
    exact mem_iff_parts hfg h.2.1 h.2.2 x

section Admissible

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra k S] [Algebra k K]
  [Algebra k K₁] [Algebra k K₂] [IsScalarTower k S K] [IsScalarTower k S K₁]
  [IsScalarTower k S K₂] {c : Fin n → Fin n → H}

omit [IsLocalization.Away (f * g) K] [IsLocalization.Away g K₂] [IsLocalization.Away f K₁]

/-- Coordinates of a scaled vector. -/
theorem colCoord_smul (s : S) (w : Fin n → K) (i : Fin n) :
    colCoord k c (s • w) i = s • colCoord k c w i := by
  simp [colCoord, Matrix.mulVec, dotProduct, ← TensorProduct.smul_tmul', Finset.smul_sum]

/-- Coordinates of a scaled covector. -/
theorem rowCoord_smul (s : S) (w : Fin n → K) (j : Fin n) :
    rowCoord k c (s • w) j = s • rowCoord k c w j := by
  simp [rowCoord, Matrix.vecMul, dotProduct, ← TensorProduct.smul_tmul', Finset.smul_sum]

/-- Coordinates of the image of a vector. -/
theorem map_colCoord (ψ : K₁ →ₐ[S] K) (w : Fin n → K₁) (i : Fin n) :
    Algebra.TensorProduct.map ψ (AlgHom.id k H) (colCoord k c w i) = colCoord k c (ψ ∘ w) i := by
  simp [colCoord, groupMatrixInv, Matrix.mulVec, dotProduct]

/-- Coordinates of the image of a covector. -/
theorem map_rowCoord (ψ : K₁ →ₐ[S] K) (w : Fin n → K₁) (j : Fin n) :
    Algebra.TensorProduct.map ψ (AlgHom.id k H) (rowCoord k c w j) = rowCoord k c (ψ ∘ w) j := by
  simp [rowCoord, groupMatrix, Matrix.vecMul, dotProduct]

variable [IsLocalization.Away f K₁] [IsLocalization.Away (f * g) K] {Λ : Submodule S (Fin n → K)}
  {Λ₁ : Submodule S (Fin n → K₁)}

omit [IsLocalization.Away (f * g) K] [IsLocalization.Away f K₁] in
/-- Covectors of the part are, up to a power of `g`, covectors of the lattice. -/
theorem IsPartAway.exists_mem_dual (h : IsPartAway ψ g Λ Λ₁) (hΛ : IsFrameLattice Λ)
    {ξ : Fin n → K₁} (hξ : ξ ∈ dualFrame S Λ₁) :
    ∃ N : ℕ, g ^ N • (ψ ∘ ξ) ∈ dualFrame S Λ := by
  obtain ⟨m, v, φ, hv, hφ, hres⟩ := hΛ
  choose L w hw hwv using fun a ↦ h.exists_eq _ (hv a)
  refine ⟨Finset.univ.sup L, fun x hx ↦ ?_⟩
  change g ^ _ • (ψ ∘ ξ) ⬝ᵥ x ∈ LinearMap.range (Algebra.linearMap S K)
  rw [eq_span_of_resolution hv hφ hres] at hx
  induction hx using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨a, rfl⟩ := hmem
    obtain ⟨s, hs⟩ := hξ _ (hw a)
    rw [smul_dotProduct]
    refine pow_smul_mem_of_le (Finset.le_sup (f := L) (Finset.mem_univ a)) ⟨s, ?_⟩
    rw [Algebra.linearMap_apply, ← ψ.commutes, hs, algHom_dotProduct, hwv, dotProduct_smul]
  | zero => rw [dotProduct_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [dotProduct_add]; exact add_mem ha hb
  | smul s a _ ha => rw [dotProduct_smul]; exact Submodule.smul_mem _ s ha

omit [IsLocalization.Away (f * g) K] [IsLocalization.Away f K₁] in
/-- Covectors of the lattice come, up to a power of `g`, from those of the part. -/
theorem IsPartAway.exists_eq_dual (h : IsPartAway ψ g Λ Λ₁) (hΛ₁ : IsFrameLattice Λ₁)
    {φ : Fin n → K} (hφ : φ ∈ dualFrame S Λ) :
    ∃ N : ℕ, ∃ ξ ∈ dualFrame S Λ₁, ψ ∘ ξ = g ^ N • φ := by
  obtain ⟨m, v, ξ, hv, hξ, hres⟩ := hΛ₁
  choose L hL using fun a ↦ h.exists_mem _ (hv a)
  set N := Finset.univ.sup L
  choose s hs using fun a ↦ hφ _ (pow_smul_mem_of_le (Finset.le_sup (f := L) (Finset.mem_univ a))
    (hL a))
  refine ⟨N, ∑ a, s a • ξ a, sum_mem fun a _ ↦ Submodule.smul_mem _ _ (hξ a), ?_⟩
  have hres' := sum_vecMulVec_smul_comp ψ hres (g ^ N) 1
  have := congrArg (φ ᵥ* ·) hres'
  simp only [Matrix.vecMul_sum, Matrix.vecMul_vecMulVec, Matrix.vecMul_smul, Matrix.vecMul_one,
    one_smul, mul_one, algebraMap_smul] at this
  rw [← this]
  funext i
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← hs a, algebraMap_smul]

omit [IsLocalization.Away (f * g) K] [IsLocalization.Away f K₁] in
/-- The algebra of the part maps, up to a power of `g`, into that of the lattice. -/
theorem IsPartAway.exists_map_mem (h : IsPartAway ψ g Λ Λ₁) (hΛ : IsFrameLattice Λ)
    {y : K₁ ⊗[k] H} (hy : y ∈ coordAlgebra k c Λ₁) :
    ∃ N : ℕ, g ^ N • Algebra.TensorProduct.map ψ (AlgHom.id k H) y ∈ coordAlgebra k c Λ := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨w, hw, i, rfl⟩ | ⟨ξ, hξ, j, rfl⟩
    · obtain ⟨N, hN⟩ := h.exists_mem w hw
      refine ⟨N, ?_⟩
      rw [map_colCoord, ← colCoord_smul]
      exact colCoord_mem_coordAlgebra k c hN i
    · obtain ⟨N, hN⟩ := h.exists_mem_dual hΛ hξ
      refine ⟨N, ?_⟩
      rw [map_rowCoord, ← rowCoord_smul]
      exact rowCoord_mem_coordAlgebra k c hN j
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_smul, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r⟩
  | add a b _ _ ha hb =>
    obtain ⟨N, hN⟩ := ha
    obtain ⟨L, hL⟩ := hb
    refine ⟨max N L, ?_⟩
    rw [map_add, smul_add]
    exact add_mem
      (pow_smul_mem_of_le (P := Subalgebra.toSubmodule (coordAlgebra k c Λ)) (le_max_left _ _) hN)
      (pow_smul_mem_of_le (P := Subalgebra.toSubmodule (coordAlgebra k c Λ)) (le_max_right _ _) hL)
  | mul a b _ _ ha hb =>
    obtain ⟨N, hN⟩ := ha
    obtain ⟨L, hL⟩ := hb
    refine ⟨N + L, ?_⟩
    rw [map_mul, pow_add, ← smul_mul_smul_comm]
    exact mul_mem hN hL

omit [IsLocalization.Away (f * g) K] [IsLocalization.Away f K₁] in
/-- The algebra of the lattice comes, up to a power of `g`, from that of the part. -/
theorem IsPartAway.exists_map_eq (h : IsPartAway ψ g Λ Λ₁) (hΛ₁ : IsFrameLattice Λ₁)
    {x : K ⊗[k] H} (hx : x ∈ coordAlgebra k c Λ) :
    ∃ N : ℕ, ∃ y ∈ coordAlgebra k c Λ₁,
      Algebra.TensorProduct.map ψ (AlgHom.id k H) y = g ^ N • x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨v, hv, i, rfl⟩ | ⟨φ, hφ, j, rfl⟩
    · obtain ⟨N, w, hw, he⟩ := h.exists_eq v hv
      exact ⟨N, _, colCoord_mem_coordAlgebra k c hw i, by rw [map_colCoord, he, colCoord_smul]⟩
    · obtain ⟨N, ξ, hξ, he⟩ := h.exists_eq_dual hΛ₁ hφ
      exact ⟨N, _, rowCoord_mem_coordAlgebra k c hξ j, by rw [map_rowCoord, he, rowCoord_smul]⟩
  | algebraMap r =>
    exact ⟨0, _, Subalgebra.algebraMap_mem _ r, by rw [pow_zero, one_smul, AlgHom.commutes]⟩
  | add a b _ _ ha hb =>
    obtain ⟨N, u, hu, hu'⟩ := ha
    obtain ⟨L, w, hw, hw'⟩ := hb
    refine ⟨N + L, g ^ L • u + g ^ N • w,
      add_mem (Subalgebra.smul_mem _ hu _) (Subalgebra.smul_mem _ hw _), ?_⟩
    rw [map_add, map_smul, map_smul, hu', hw', smul_smul, smul_smul, ← pow_add, ← pow_add,
      add_comm L N, smul_add]
  | mul a b _ _ ha hb =>
    obtain ⟨N, u, hu, hu'⟩ := ha
    obtain ⟨L, w, hw, hw'⟩ := hb
    exact ⟨N + L, u * w, mul_mem hu hw, by rw [map_mul, hu', hw', pow_add, smul_mul_smul_comm]⟩

omit [IsLocalization.Away (f * g) K] in
/-- The part of an admissible lattice is admissible. -/
theorem IsPartAway.isAdmissible (hψ : Function.Injective ψ) (hfg : IsCoprime f g)
    (h : IsPartAway ψ g Λ Λ₁) (hΛ : IsFrameLattice Λ) (ha : IsAdmissible k c Λ) :
    IsAdmissible k c Λ₁ := by
  intro y hy
  obtain ⟨N, hN⟩ := h.exists_map_mem hΛ hy
  rw [Algebra.TensorProduct.map_tmul, map_one, TensorProduct.smul_tmul'] at hN
  exact mem_range_of_pow_smul (f := f) hψ hfg (ha _ hN)

include f in
/-- A function on the base in the algebra of a lattice is, up to a power of `g`, a scalar if the
part is admissible. -/
theorem IsPartAway.exists_pow_smul_mem_range (hψ : Function.Injective ψ)
    (h : IsPartAway ψ g Λ Λ₁) (hΛ₁ : IsFrameLattice Λ₁) (ha : IsAdmissible k c Λ₁)
    {x : K} (hx : x ⊗ₜ 1 ∈ coordAlgebra k c Λ) :
    ∃ N : ℕ, g ^ N • x ∈ LinearMap.range (Algebra.linearMap S K) := by
  obtain ⟨N, y, hy, he⟩ := h.exists_map_eq hΛ₁ hx
  obtain ⟨L, z, hz⟩ := exists_comp_eq_pow_smul (f := f) (g := g) ψ (fun _ : Fin 1 ↦ x)
  have hinj : Function.Injective (Algebra.TensorProduct.map ψ (AlgHom.id k H)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (ψ.restrictScalars k).toLinearMap hψ
  have hy' : g ^ L • y = (g ^ N • z 0) ⊗ₜ[k] (1 : H) := hinj (by
    rw [map_smul, he, Algebra.TensorProduct.map_tmul, map_smul,
      show ψ (z 0) = g ^ L • x from congrFun hz 0, map_one, smul_smul, smul_smul,
      TensorProduct.smul_tmul', ← pow_add, ← pow_add, add_comm])
  obtain ⟨s, hs⟩ := ha _ (hy' ▸ Subalgebra.smul_mem _ hy (g ^ L))
  refine ⟨N + L, s, ?_⟩
  rw [Algebra.linearMap_apply, ← ψ.commutes, hs, map_smul,
    show ψ (z 0) = g ^ L • x from congrFun hz 0, smul_smul, ← pow_add]

/-- **A lattice is admissible exactly when its two parts are.** -/
theorem isAdmissible_iff_parts [IsLocalization.Away g K₂] (hψ : Function.Injective ψ)
    (hψ₂ : Function.Injective ψ₂) (hfg : IsCoprime f g) {Λ₂ : Submodule S (Fin n → K₂)}
    (hΛ : IsFrameLattice Λ) (hΛ₁ : IsFrameLattice Λ₁) (hΛ₂ : IsFrameLattice Λ₂)
    (h₁ : IsPartAway ψ g Λ Λ₁) (h₂ : IsPartAway ψ₂ f Λ Λ₂) :
    IsAdmissible k c Λ ↔ IsAdmissible k c Λ₁ ∧ IsAdmissible k c Λ₂ := by
  have : IsLocalization.Away (g * f) K := by rw [mul_comm]; infer_instance
  refine ⟨fun ha ↦ ⟨h₁.isAdmissible (f := f) hψ hfg hΛ ha,
    h₂.isAdmissible (f := g) (g := f) hψ₂ hfg.symm hΛ ha⟩, fun ⟨ha₁, ha₂⟩ x hx ↦ ?_⟩
  obtain ⟨N, hN⟩ := h₁.exists_pow_smul_mem_range (f := f) hψ hΛ₁ ha₁ hx
  obtain ⟨L, hL⟩ := h₂.exists_pow_smul_mem_range (f := g) (g := f) hψ₂ hΛ₂ ha₂ hx
  exact mem_of_pow_smul_mem (P := LinearMap.range (Algebra.linearMap S K)) hfg hL hN

end Admissible

end HopfAlgebra
