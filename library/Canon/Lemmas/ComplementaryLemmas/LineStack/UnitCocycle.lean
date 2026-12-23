import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.PicardGroup

/-!
# Descent of invertible modules along a unit cocycle

For a finite covering family of flat algebras `A i` over `R` and units `u i j` of `A i ⊗ A j` with
the cocycle law, the families `s` with `u i j (s i ⊗ 1) = 1 ⊗ s j` form an invertible `R`-module,
whose elements generate every `A k`.
-/

noncomputable section

universe u

open TensorProduct

namespace ComplementaryLemmas.UnitCocycle

variable {R ι : Type u} [CommRing R] {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

/-- The left inclusion of `A i` into `A i ⊗ A j`, followed by multiplication with `u i j`. -/
def twist (u : ∀ i j, A i ⊗[R] A j) (i j : ι) : A i →ₗ[R] A i ⊗[R] A j :=
  LinearMap.mulLeft R (u i j) ∘ₗ Algebra.TensorProduct.includeLeft.toLinearMap

/-- The right inclusion of `A j` into `A i ⊗ A j`. -/
def right (i j : ι) : A j →ₗ[R] A i ⊗[R] A j := Algebra.TensorProduct.includeRight.toLinearMap

/-- The difference of the two sides of the gluing condition. -/
def gluing (u : ∀ i j, A i ⊗[R] A j) : (∀ i, A i) →ₗ[R] ∀ p : ι × ι, A p.1 ⊗[R] A p.2 :=
  LinearMap.pi fun p => twist u p.1 p.2 ∘ₗ LinearMap.proj p.1 - right p.1 p.2 ∘ₗ LinearMap.proj p.2

/-- The families of sections that agree up to the cocycle. -/
def sections (u : ∀ i j, A i ⊗[R] A j) : Submodule R (∀ i, A i) := (gluing u).ker

theorem mem_sections {u : ∀ i j, A i ⊗[R] A j} {s : ∀ i, A i} :
    s ∈ sections u ↔ ∀ i j, u i j * (s i ⊗ₜ 1) = 1 ⊗ₜ s j := by
  rw [sections, LinearMap.mem_ker, funext_iff, Prod.forall]
  exact forall₂_congr fun i j => sub_eq_zero

/-- The cocycle law: `u k i` and `u i j` give `u k j`. -/
def IsCocycle (u : ∀ i j, A i ⊗[R] A j) : Prop :=
  ∀ k i j, (twist u i j).lTensor (A k) (u k i) = (right i j).lTensor (A k) (u k j)

variable [Finite ι] [∀ i, Module.Flat R (A i)]

theorem one_mem_span {u : ∀ i j, A i ⊗[R] A j} (hu : IsCocycle u) (k : ι)
    (hk : Algebra.TensorProduct.lmul' R (u k k) = 1) :
    (1 : A k) ∈ Submodule.span (A k) ((fun s => s k) '' (sections u : Set (∀ i, A i))) := by
  classical
  have := Fintype.ofFinite ι
  let U : A k ⊗[R] ∀ i, A i := (TensorProduct.piRight R R (A k) A).symm (u k)
  have hU (i : ι) : (LinearMap.proj i).lTensor (A k) U = u k i := by
    have h (V : A k ⊗[R] ∀ i, A i) :
        (LinearMap.proj i).lTensor (A k) V = TensorProduct.piRight R R (A k) A V i := by
      induction V using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl
      | tmul a s => simp
    rw [h, LinearEquiv.apply_symm_apply]
  have h0 : (gluing u).lTensor (A k) U = 0 := by
    refine (TensorProduct.piRight R R (A k) fun p : ι × ι => A p.1 ⊗[R] A p.2).injective
      (funext fun p => ?_)
    have h (V : A k ⊗[R] ∀ i, A i) : TensorProduct.piRight R R (A k)
        (fun p : ι × ι => A p.1 ⊗[R] A p.2) ((gluing u).lTensor (A k) V) p =
        (twist u p.1 p.2).lTensor (A k) ((LinearMap.proj p.1).lTensor (A k) V) -
          (right p.1 p.2).lTensor (A k) ((LinearMap.proj p.2).lTensor (A k) V) := by
      induction V using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => 
        simp only [map_add, Pi.add_apply, hx, hy]
        abel
      | tmul a s => simp [gluing, TensorProduct.tmul_sub]
    rw [h, hU, hU, hu, sub_self, map_zero]
    rfl
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact (A k)
    (LinearMap.exact_subtype_ker_map (gluing u)) U).1 h0
  let μ : A k ⊗[R] (∀ i, A i) →ₗ[R] A k :=
    (Algebra.TensorProduct.lmul' R).toLinearMap ∘ₗ (LinearMap.proj k).lTensor (A k)
  have hμ : μ U = 1 := (congrArg _ (hU k)).trans hk
  rw [← hμ, ← hz]
  clear hz hμ
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | tmul a s =>
    have : μ ((gluing u).ker.subtype.lTensor (A k) (a ⊗ₜ s)) = a • s.1 k := by simp [μ]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s.1, s.2, rfl⟩)

omit [Finite ι] [∀ i, Module.Flat R (A i)] in
theorem mul_mem_sections {u v : ∀ i j, A i ⊗[R] A j} {s t : ∀ i, A i} (hs : s ∈ sections u)
    (ht : t ∈ sections v) : s * t ∈ sections (u * v) := mem_sections.2 fun i j => by
  have h := congrArg₂ (· * ·) (mem_sections.1 hs i j) (mem_sections.1 ht i j)
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ← h, mul_mul_mul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The families of sections that agree up to a cocycle of units form an invertible module. -/
theorem invertible {u v : ∀ i j, A i ⊗[R] A j} (hu : IsCocycle u) (hv : IsCocycle v)
    (huv : u * v = 1) (hu' : ∀ k, Algebra.TensorProduct.lmul' R (u k k) = 1)
    (hv' : ∀ k, Algebra.TensorProduct.lmul' R (v k k) = 1) [FaithfulSMul R (∀ i, A i)]
    (hA : ∀ s : ∀ i, A i, s ∈ sections (R := R) 1 → ∃ r, algebraMap R (∀ i, A i) r = s)
    (hI : ∀ I : Ideal R, (∀ k, I.map (algebraMap R (A k)) = ⊤) → I = ⊤) :
    Module.Invertible R (sections u) := by
  have hle : sections u * sections v ≤ 1 := Submodule.mul_le.2 fun s hs t ht =>
    Submodule.mem_one.2 (hA _ (huv ▸ mul_mem_sections hs ht))
  have h1 : sections u * sections v = 1 := by
    refine le_antisymm hle (Submodule.one_le.2 ?_)
    let I : Ideal R := (sections u * sections v).comap (Algebra.linearMap R _)
    have hst {s t : ∀ i, A i} (hs : s ∈ sections u) (ht : t ∈ sections v) (k : ι) :
        s k * t k ∈ I.map (algebraMap R (A k)) := by
      have h := Submodule.mul_mem_mul hs ht
      obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hle h)
      have hr' : r ∈ I := by
        change algebraMap R _ r ∈ sections u * sections v
        rwa [hr]
      have hk : algebraMap R (A k) r = s k * t k := congrFun hr k
      rw [← hk]
      exact Ideal.mem_map_of_mem _ hr'
    have h : I = ⊤ := hI I fun k => by
      refine (Ideal.eq_top_iff_one _).2 ?_
      have h := one_mem_span hv k (hv' k)
      refine one_mul (1 : A k) ▸ ?_
      refine Submodule.span_induction (p := fun x _ => ∀ y ∈ Submodule.span (A k)
        ((fun s => s k) '' (sections v : Set (∀ i, A i))), x * y ∈ I.map (algebraMap R (A k)))
        ?_ ?_ ?_ ?_ (one_mem_span hu k (hu' k)) 1 h
      · rintro _ ⟨s, hs, rfl⟩ y hy
        refine Submodule.span_induction (p := fun y _ => s k * y ∈ I.map (algebraMap R (A k)))
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨t, ht, rfl⟩
          exact hst hs ht k
        · rw [mul_zero]
          exact zero_mem _
        · intro x y _ _ hx hy
          rw [mul_add]
          exact add_mem hx hy
        · intro a x _ hx
          rw [smul_eq_mul, mul_left_comm]
          exact Ideal.mul_mem_left _ _ hx
      · intro y _
        rw [zero_mul]
        exact zero_mem _
      · intro x x' _ _ hx hx' y hy
        rw [add_mul]
        exact add_mem (hx y hy) (hx' y hy)
      · intro a x _ hx y hy
        rw [smul_eq_mul, mul_assoc]
        exact Ideal.mul_mem_left _ _ (hx y hy)
    have : (1 : R) ∈ I := h ▸ Submodule.mem_top
    exact (map_one (algebraMap R (∀ i, A i))) ▸ this
  exact .left (Submodule.tensorInvEquiv
    (Units.mk (sections u) (sections v) h1 ((mul_comm _ _).trans h1)))

end ComplementaryLemmas.UnitCocycle
