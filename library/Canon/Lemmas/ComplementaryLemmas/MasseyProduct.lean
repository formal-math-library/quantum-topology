import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.Sphere

/-!
# Lifts and null-homotopies over a minimal free resolution

Every cocycle of a minimal free resolution lifts to a chain map, two lifts are chain homotopic,
Yoneda products do not depend on the lift, and the lowest components of a null-homotopy of a
composite of two lifts extend to a null-homotopy.
-/

open Finsupp MinimalFreeResolution

namespace ComplementaryLemmas.MasseyProduct

variable {k : Type*} [CommRing k] {R : Type*} [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
  {𝒜 : ℕ → Submodule k R} (P : MinimalFreeResolution k R ε 𝒜)

/-- The module `C_s` of a minimal free resolution. -/
abbrev Chain (s : ℕ) : Type _ := {g : ℕ // (g : ℕ∞) < P.rank s} →₀ R

/-- The cochains on `C_s` with values in the trivial module. In a minimal resolution all of them are
cocycles and none but `0` is a coboundary, so that they are the classes of `Ext^s`. -/
abbrev Cochain (s : ℕ) : Type _ := Chain P s →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε

/-- A map out of a free module whose values lie in the range of `g` factors through `g`. -/
theorem exists_comp_eq {M N ι : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) (f : (ι →₀ R) →ₗ[R] N) (h : ∀ c, f c ∈ LinearMap.range g) :
    ∃ K : (ι →₀ R) →ₗ[R] M, g ∘ₗ K = f := by
  choose e he using fun i : ι => h (single i 1)
  refine ⟨Finsupp.linearCombination R e, Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_⟩
  simp [he]

/-- `∂ ∘ ∂ = 0`. -/
theorem d_d (s : ℕ) (c : Chain P (s + 1 + 1)) : P.d s (P.d (s + 1) c) = 0 := by
  have h : P.d (s + 1) c ∈ LinearMap.ker (P.d s) := by
    rw [P.exact s]
    exact ⟨c, rfl⟩
  exact h

/-- `ε ∘ ∂ = 0`. -/
theorem aug_d (c : Chain P (0 + 1)) : P.aug (P.d 0 c) = 0 := by
  have h : P.d 0 c ∈ LinearMap.ker P.aug := by
    rw [P.ker_aug]
    exact ⟨c, rfl⟩
  exact h

/-- `φ ∘ ∂ = 0` for every cochain `φ` of a minimal resolution. -/
theorem comp_d (s : ℕ) (φ : Cochain P s) (c : Chain P (s + 1)) : φ (P.d s c) = 0 :=
  LinearMap.congr_fun (P.minimal s φ) c

/-- `φ ∘ ∂ = 0` for the boundary that leaves `C_s`, also for `s = 0`. -/
theorem comp_boundaryFrom (s : ℕ) (φ : Cochain P (s - 1)) :
    φ ∘ₗ boundaryFrom P s = 0 := by
  cases s with
  | zero => exact LinearMap.comp_zero _
  | succ s => exact P.minimal s φ

/-- `∂ ∘ ∂ = 0` for the boundary that leaves `C_s`, also for `s = 0`. -/
theorem boundaryFrom_d (s : ℕ) (c : Chain P (s + 1)) : boundaryFrom P s (P.d s c) = 0 := by
  cases s with
  | zero => rfl
  | succ s => exact d_d P s c

section Lifts

variable {P} {s : ℕ} {y : Cochain P s}

/-- A lift `ỹ` of a cocycle is a chain map, elementwise. -/
theorem lift_d (l : P.CocycleLift s y) (n : ℕ) (c : Chain P (s + (n + 1))) :
    P.d n (l.f (n + 1) c) = l.f n (P.d (s + n) c) :=
  LinearMap.congr_fun (l.comm n) c

/-- A cocycle `y` has a lift with any prescribed components `ỹ_0` and `ỹ_1` that satisfy the first
two conditions on a lift. -/
theorem exists_cocycleLift_extending (f₀ : Chain P (s + 0) →ₗ[R] Chain P 0)
    (h₀ : P.aug ∘ₗ f₀ = y) (f₁ : Chain P (s + (0 + 1)) →ₗ[R] Chain P (0 + 1))
    (h₁ : P.d 0 ∘ₗ f₁ = f₀ ∘ₗ P.d (s + 0)) :
    ∃ l : P.CocycleLift s y, l.f 0 = f₀ ∧ l.f (0 + 1) = f₁ := by
  let Good (n : ℕ) := {f : Chain P (s + (n + 1)) →ₗ[R] Chain P (n + 1) //
    ∀ c : Chain P (s + (n + 1) + 1), P.d n (f (P.d (s + (n + 1)) c)) = 0}
  have step (n : ℕ) (f : Good n) : ∃ g : Chain P (s + (n + 1 + 1)) →ₗ[R] Chain P (n + 1 + 1),
      P.d (n + 1) ∘ₗ g = f.1 ∘ₗ P.d (s + (n + 1)) :=
    exists_comp_eq _ _ fun c => by
      rw [← P.exact n]
      exact f.2 c
  let F (n : ℕ) : Good n := Nat.rec
    ⟨f₁, fun c => by
      refine (LinearMap.congr_fun h₁ (P.d (s + (0 + 1)) c)).trans ?_
      rw [LinearMap.comp_apply]
      erw [d_d P (s + 0) c]
      exact map_zero f₀⟩
    (fun n f => ⟨(step n f).choose, fun c => by
      refine (LinearMap.congr_fun (step n f).choose_spec (P.d (s + (n + 1 + 1)) c)).trans ?_
      rw [LinearMap.comp_apply]
      erw [d_d P (s + (n + 1)) c]
      exact map_zero f.1⟩) n
  exact ⟨{ f := fun | 0 => f₀ | n + 1 => (F n).1
           aug_comp := h₀
           comm := fun | 0 => h₁ | n + 1 => (step n (F n)).choose_spec }, rfl, rfl⟩

/-- Every cocycle of a minimal free resolution lifts to a chain map covering the identity. -/
theorem nonempty_cocycleLift (P : MinimalFreeResolution k R ε 𝒜) (s : ℕ) (y : Cochain P s) :
    Nonempty (P.CocycleLift s y) := by
  obtain ⟨f₀, h₀⟩ := exists_comp_eq P.aug y fun c => P.aug_surjective (y c)
  obtain ⟨f₁, h₁⟩ := exists_comp_eq (P.d 0) (f₀ ∘ₗ P.d (s + 0)) fun c => by
    rw [← P.ker_aug]
    exact (LinearMap.congr_fun h₀ (P.d (s + 0) c)).trans (comp_d P s y c)
  obtain ⟨l, -⟩ := exists_cocycleLift_extending f₀ h₀ f₁ h₁
  exact ⟨l⟩

/-- The Yoneda product `φ · y` does not depend on the lift of `y`. -/
theorem yonedaProduct_congr (l l' : P.CocycleLift s y) {n : ℕ} (φ : Cochain P n) :
    P.yonedaProduct φ l = P.yonedaProduct φ l' := by
  have key (n : ℕ) : ∃ K : Chain P (s + n) →ₗ[R] Chain P (n + 1),
      (∀ c : Chain P (s + n + 1), P.d n (K (P.d (s + n) c)) =
        l.f n (P.d (s + n) c) - l'.f n (P.d (s + n) c)) ∧
      ∀ φ : Cochain P n, φ ∘ₗ l.f n = φ ∘ₗ l'.f n := by
    induction n with
    | zero =>
      obtain ⟨K, hK⟩ := exists_comp_eq (P.d 0) (l.f 0 - l'.f 0) fun c => by
        rw [← P.ker_aug, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
        exact (LinearMap.congr_fun l.aug_comp c).trans (LinearMap.congr_fun l'.aug_comp c).symm
      refine ⟨K, fun c => LinearMap.congr_fun hK _, fun φ => LinearMap.ext fun c => ?_⟩
      have h := comp_d P 0 φ (K c)
      rw [← LinearMap.comp_apply (P.d 0) K, hK, LinearMap.sub_apply, map_sub, sub_eq_zero] at h
      exact h
    | succ n ih =>
      obtain ⟨K, hK, -⟩ := ih
      obtain ⟨K', hK'⟩ := exists_comp_eq (P.d (n + 1)) (l.f (n + 1) - l'.f (n + 1) -
          K ∘ₗ P.d (s + n)) fun c => by
        rw [← P.exact n, LinearMap.mem_ker]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
        rw [lift_d, lift_d, hK, sub_self]
      refine ⟨K', fun c => (LinearMap.congr_fun hK' _).trans ?_, fun φ => LinearMap.ext fun c => ?_⟩
      · simp only [LinearMap.sub_apply, LinearMap.comp_apply]
        erw [d_d P (s + n) c]
        rw [map_zero, sub_zero]
      · have h := comp_d P (n + 1) φ (K' c)
        rw [← LinearMap.comp_apply (P.d (n + 1)) K', hK'] at h
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at h
        have h' : φ (K (P.d (s + n) c)) = 0 := comp_d P (s + n) (φ ∘ₗ K) c
        rw [h', sub_zero, sub_eq_zero] at h
        exact h
  exact (key n).choose_spec.2 φ

/-- The Yoneda product with the zero class is zero. -/
theorem comp_lift_zero (l : P.CocycleLift s 0) {n : ℕ} (φ : Cochain P n) :
    φ ∘ₗ l.f n = 0 := by
  have h := yonedaProduct_congr l
    { f := fun _ => 0
      aug_comp := LinearMap.comp_zero _
      comm := fun _ => by rw [LinearMap.comp_zero, LinearMap.zero_comp] } φ
  exact h.trans (LinearMap.comp_zero φ)

end Lifts

section Triple

variable {P} {s₁ s₂ : ℕ}
  {y : Cochain P s₁} {z : Cochain P s₂}
  {yl : P.CocycleLift s₁ y} {zl : P.CocycleLift s₂ z}

/-- Components `V_{-1}` and `V_0` that satisfy the first condition on a null-homotopy of `ỹ ∘ z̃`
extend to a null-homotopy. -/
theorem exists_liftNullHomotopy_extending (yl : P.CocycleLift s₁ y) (zl : P.CocycleLift s₂ z)
    (V₀ : Chain P (s₂ + (s₁ + 0)) →ₗ[R] Chain P (0 + 1))
    (b : Chain P (s₂ + (s₁ + 0) - 1) →ₗ[R] Chain P 0)
    (h : P.d 0 ∘ₗ V₀ + b ∘ₗ boundaryFrom P (s₂ + (s₁ + 0)) = yl.f 0 ∘ₗ zl.f s₁) :
    ∃ H : P.LiftNullHomotopy yl zl, H.V 0 = V₀ ∧ H.base = b := by
  let Good (n : ℕ) := {f : Chain P (s₂ + (s₁ + n)) →ₗ[R] Chain P (n + 1) //
    ∀ c : Chain P (s₂ + (s₁ + n) + 1), P.d n (f (P.d (s₂ + (s₁ + n)) c)) =
      yl.f n (zl.f (s₁ + n) (P.d (s₂ + (s₁ + n)) c))}
  have step (n : ℕ) (f : Good n) :
      ∃ g : Chain P (s₂ + (s₁ + (n + 1))) →ₗ[R] Chain P (n + 1 + 1),
        P.d (n + 1) ∘ₗ g = yl.f (n + 1) ∘ₗ zl.f (s₁ + (n + 1)) - f.1 ∘ₗ P.d (s₂ + (s₁ + n)) :=
    exists_comp_eq _ _ fun c => by
      rw [← P.exact n, LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      rw [f.2 c, lift_d yl n, sub_eq_zero]
      exact congrArg (yl.f n) (lift_d zl (s₁ + n) c)
  let F (n : ℕ) : Good n := Nat.rec
    ⟨V₀, fun c => by
      have e := LinearMap.congr_fun h (P.d (s₂ + (s₁ + 0)) c)
      simp only [LinearMap.add_apply, LinearMap.comp_apply] at e
      rw [boundaryFrom_d, map_zero, add_zero] at e
      exact e⟩
    (fun n f => ⟨(step n f).choose, fun c => by
      refine (LinearMap.congr_fun (step n f).choose_spec _).trans ?_
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]
      erw [d_d P (s₂ + (s₁ + n)) c]
      rw [map_zero, sub_zero]⟩) n
  exact ⟨{ V := fun n => (F n).1
           base := b
           zero := h
           succ := fun n => LinearMap.ext fun c =>
            (congrArg (· + (F n).1 (P.d (s₂ + (s₁ + n)) c))
              (LinearMap.congr_fun (step n (F n)).choose_spec c)).trans (sub_add_cancel _ _) },
    rfl, rfl⟩

end Triple

section Homotopy

variable {P : MinimalFreeResolution k R ε 𝒜} {s : ℕ} {y : Cochain P s}

/-- Two lifts of a cocycle are chain homotopic: in degree `0`, `ỹ_0' - ỹ_0 = ∂K`. -/
theorem exists_homotopy_zero (l l' : P.CocycleLift s y) :
    ∃ K : Chain P (s + 0) →ₗ[R] Chain P (0 + 1), P.d 0 ∘ₗ K = l'.f 0 - l.f 0 :=
  exists_comp_eq (P.d 0) (l'.f 0 - l.f 0) fun c => by
    rw [← P.ker_aug, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact (LinearMap.congr_fun l'.aug_comp c).trans (LinearMap.congr_fun l.aug_comp c).symm

/-- Two lifts of a cocycle are chain homotopic: in degree `n + 1`,
`ỹ_{n+1}' - ỹ_{n+1} = ∂K' + K∂`. -/
theorem exists_homotopy_succ (l l' : P.CocycleLift s y) (n : ℕ) :
    ∃ (K : Chain P (s + n) →ₗ[R] Chain P (n + 1))
      (K' : Chain P (s + (n + 1)) →ₗ[R] Chain P (n + 1 + 1)),
      P.d (n + 1) ∘ₗ K' + K ∘ₗ P.d (s + n) = l'.f (n + 1) - l.f (n + 1) := by
  have step (n : ℕ) (K : Chain P (s + n) →ₗ[R] Chain P (n + 1))
      (hK : ∀ c : Chain P (s + n + 1), P.d n (K (P.d (s + n) c)) =
        l'.f n (P.d (s + n) c) - l.f n (P.d (s + n) c)) :
      ∃ K' : Chain P (s + (n + 1)) →ₗ[R] Chain P (n + 1 + 1),
        P.d (n + 1) ∘ₗ K' + K ∘ₗ P.d (s + n) = l'.f (n + 1) - l.f (n + 1) := by
    obtain ⟨K', hK'⟩ := exists_comp_eq (P.d (n + 1)) (l'.f (n + 1) - l.f (n + 1) -
        K ∘ₗ P.d (s + n)) fun c => by
      rw [← P.exact n, LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      rw [lift_d, lift_d, hK, sub_self]
    exact ⟨K', LinearMap.ext fun c => (congrArg (· + K (P.d (s + n) c))
      (LinearMap.congr_fun hK' c)).trans (sub_add_cancel _ _)⟩
  induction n with
  | zero =>
    obtain ⟨K, hK⟩ := exists_homotopy_zero l l'
    have h (c : Chain P (s + 0 + 1)) : P.d 0 (K (P.d (s + 0) c)) =
        l'.f 0 (P.d (s + 0) c) - l.f 0 (P.d (s + 0) c) := LinearMap.congr_fun hK _
    exact ⟨K, step 0 K h⟩
  | succ n ih =>
    obtain ⟨K, K', h⟩ := ih
    refine ⟨K', step (n + 1) K' fun c => ?_⟩
    have e := LinearMap.congr_fun h (P.d (s + (n + 1)) c)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at e
    erw [d_d P (s + n) c] at e
    rw [map_zero, add_zero] at e
    exact e

end Homotopy
end ComplementaryLemmas.MasseyProduct
