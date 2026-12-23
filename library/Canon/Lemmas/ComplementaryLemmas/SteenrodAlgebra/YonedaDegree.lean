import Canon.Lemmas.ComplementaryLemmas.MasseyProduct
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Internal degrees and the Yoneda product

Let `R` be a graded algebra whose augmentation vanishes in positive degrees. On a minimal free
resolution over `R` the Yoneda product of cocycles of internal degrees `t` and `t'` has internal
degree `t + t'`. The product is also additive in the second factor.
-/

universe u v

open Finsupp DirectSum

noncomputable section

namespace ComplementaryLemmas.YonedaProduct

open MasseyProduct

variable {k : Type u} [CommRing k] {R : Type v} [Ring R] [Algebra k R] (𝒜 : ℕ → Submodule k R)
  [GradedRing 𝒜]

/-- The component of degree `e`, for an integer `e`. -/
def component (e : ℤ) : R →+ R :=
  if 0 ≤ e then GradedRing.proj 𝒜 e.toNat else 0

theorem component_of_mem {i : ℕ} {r : R} (hr : r ∈ 𝒜 i) (e : ℤ) :
    component 𝒜 e r = if e = i then r else 0 := by
  rw [component]
  split_ifs with h h' h'
  · subst h'
    exact decompose_of_mem_same 𝒜 hr
  · exact decompose_of_mem_ne 𝒜 hr (by omega)
  · omega
  · rfl

variable {ι κ : Type*} (deg : ι → ℕ)

/-- The part of internal degree `e` of an element of a free module, the basis having the degrees
`deg`. -/
def part (e : ℤ) : (ι →₀ R) →+ (ι →₀ R) :=
  Finsupp.liftAddHom fun g => (Finsupp.singleAddHom g).comp (component 𝒜 (e - deg g))

theorem part_single {i : ℕ} {r : R} (hr : r ∈ 𝒜 i) (e : ℤ) (g : ι) :
    part 𝒜 deg e (single g r) = if e = i + deg g then single g r else 0 := by
  rw [part, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply, component_of_mem 𝒜 hr]
  by_cases h : e = i + deg g
  · rw [if_pos h, if_pos (by omega)]
    rfl
  · rw [if_neg h, if_neg (by omega), map_zero]

/-- To prove an additive statement on a free module, it suffices to treat homogeneous multiples of
basis elements. -/
theorem induction_homogeneous {p : (ι →₀ R) → Prop} (h₀ : p 0)
    (h : ∀ g i, ∀ r ∈ 𝒜 i, p (single g r)) (hadd : ∀ x y, p x → p y → p (x + y)) (x : ι →₀ R) :
    p x := by
  induction x using Finsupp.induction_linear with
  | zero => exact h₀
  | add x y hx hy => exact hadd x y hx hy
  | single g r =>
    induction r using Decomposition.inductionOn 𝒜 with
    | zero => rwa [single_zero]
    | homogeneous r => exact h g _ r r.2
    | add r r' hr hr' => rw [single_add]; exact hadd _ _ hr hr'

theorem part_smul {i : ℕ} {a : R} (ha : a ∈ 𝒜 i) (e : ℤ) (x : ι →₀ R) :
    part 𝒜 deg e (a • x) = a • part 𝒜 deg (e - i) x := by
  induction x using induction_homogeneous 𝒜 with
  | h₀ => rw [smul_zero, map_zero, map_zero, smul_zero]
  | hadd x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | h g j r hr =>
    rw [smul_single, smul_eq_mul, part_single 𝒜 deg (SetLike.mul_mem_graded ha hr),
      part_single 𝒜 deg hr]
    by_cases h : e - i = j + deg g
    · rw [if_pos h, if_pos (by push_cast; omega), smul_single, smul_eq_mul]
    · rw [if_neg h, if_neg (by push_cast; omega), smul_zero]

/-- An element of a free module is homogeneous of degree `e` if each coefficient `z h` is zero or
homogeneous of degree `e - deg h`. -/
def IsHomogeneous (e : ℤ) (z : ι →₀ R) : Prop :=
  ∀ h, z h = 0 ∨ ∃ i : ℕ, i + deg h = e ∧ z h ∈ 𝒜 i

variable {𝒜 deg}

theorem IsHomogeneous.part_eq {e : ℤ} {z : ι →₀ R} (hz : IsHomogeneous 𝒜 deg e z) (e' : ℤ) :
    part 𝒜 deg e' z = if e' = e then z else 0 := by
  have h : part 𝒜 deg e' z = z.sum fun g r => if e' = e then single g r else 0 := by
    conv_lhs => rw [← z.sum_single]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun g hg => ?_
    obtain h | ⟨i, hi, h⟩ := hz g
    · exact absurd h (Finsupp.mem_support_iff.1 hg)
    · rw [part_single 𝒜 deg h, hi]
  rw [h]
  split_ifs
  · exact z.sum_single
  · exact Finset.sum_const_zero

/-- The part of degree `t` of a linear map `f`, on homogeneous elements. -/
theorem IsHomogeneous.linearCombination_part {deg' : κ → ℕ} {e : ℤ} {z : ι →₀ R}
    (hz : IsHomogeneous 𝒜 deg e z) (f : (ι →₀ R) →ₗ[R] (κ →₀ R)) (t : ℤ) :
    Finsupp.linearCombination R (fun g => part 𝒜 deg' (deg g - t) (f (single g 1))) z =
      part 𝒜 deg' (e - t) (f z) := by
  conv_rhs => rw [← z.sum_single]
  rw [map_finsuppSum, map_finsuppSum, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun g hg => ?_
  obtain h | ⟨i, hi, h⟩ := hz g
  · exact absurd h (Finsupp.mem_support_iff.1 hg)
  · rw [← smul_single_one g (z g), map_smul, part_smul 𝒜 deg' h]
    congr 3
    omega

variable {ε : R →ₐ[k] k}

/-- An element of the augmentation ideal acts by zero on `R ⧸ R·ker ε`. -/
theorem smul_hopfQuotient {a : R} (ha : ε a = 0) (q : (⊤ : Subalgebra k R).HopfQuotient ε) :
    a • q = 0 := by
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span ⟨Algebra.mem_top, (map_mul ε a b).trans (by rw [ha, zero_mul])⟩)

/-- A cochain of internal degree `t` sees only the part of degree `t`. -/
theorem map_part (hε : ∀ n a, 0 < n → a ∈ 𝒜 n → ε a = 0) {t : ℤ}
    (φ : (ι →₀ R) →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε)
    (hφ : ∀ g, φ (single g 1) = 0 ∨ deg g = t) (e : ℤ) (x : ι →₀ R) :
    φ (part 𝒜 deg e x) = if e = t then φ x else 0 := by
  induction x using induction_homogeneous 𝒜 with
  | h₀ => rw [map_zero, map_zero, ite_self]
  | hadd x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    split_ifs
    · rfl
    · exact add_zero 0
  | h g i r hr =>
    have h : φ (single g r) = 0 ∨ i = 0 ∧ deg g = t := by
      rw [← smul_single_one, map_smul]
      obtain h | h := hφ g
      · exact Or.inl (by rw [h, smul_zero])
      · obtain rfl | hi := i.eq_zero_or_pos
        · exact Or.inr ⟨rfl, h⟩
        · exact Or.inl (smul_hopfQuotient (hε i r hi hr) _)
    rw [part_single 𝒜 deg hr]
    obtain h | ⟨rfl, h⟩ := h
    · split_ifs <;> simp [h]
    · simp only [Nat.cast_zero, zero_add, h]
      split_ifs
      · rfl
      · exact map_zero φ

variable (P : MinimalFreeResolution k R ε 𝒜)

omit [GradedRing 𝒜] in
theorem isHomogeneous_d (s : ℕ) (g : {g : ℕ // (g : ℕ∞) < P.rank (s + 1)}) :
    IsHomogeneous 𝒜 (P.deg s) (P.deg (s + 1) g) (P.d s (single g 1)) := fun h => by
  obtain h | ⟨h, h'⟩ := P.homogeneous s g h
  · exact Or.inl h
  · exact Or.inr ⟨_, by omega, h'⟩

/-- The boundary preserves the internal degree. -/
theorem d_part (s : ℕ) (e : ℤ) (x : Chain P (s + 1)) :
    P.d s (part 𝒜 (P.deg (s + 1)) e x) = part 𝒜 (P.deg s) e (P.d s x) := by
  induction x using induction_homogeneous 𝒜 with
  | h₀ => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | h g i r hr =>
    rw [part_single 𝒜 _ hr, ← smul_single_one, map_smul, part_smul 𝒜 _ hr,
      (isHomogeneous_d P s g).part_eq]
    by_cases h : e = i + P.deg (s + 1) g
    · rw [if_pos h, if_pos (by omega), map_smul]
    · rw [if_neg h, if_neg (by omega), map_zero, smul_zero]

variable {P}

/-- The part of degree `t` of a lift, for a cocycle of internal degree `t`. -/
def homogeneousLift (hε : ∀ n a, 0 < n → a ∈ 𝒜 n → ε a = 0) {s t : ℕ} {y : Cochain P s}
    (hy : ∀ g, y (single g 1) = 0 ∨ P.deg s g = t) (l : P.CocycleLift s y) :
    P.CocycleLift s y where
  f n := Finsupp.linearCombination R fun g =>
    part 𝒜 (P.deg n) (P.deg (s + n) g - t) (l.f n (single g 1))
  aug_comp := Finsupp.lhom_ext' fun g => LinearMap.ext_ring <| by
    have h := map_part hε (t := 0) P.aug
      (fun g => (P.aug_homogeneous g).imp_right Nat.cast_eq_zero.2) (P.deg s g - t)
      (l.f 0 (single g 1))
    rw [← LinearMap.comp_apply P.aug, l.aug_comp] at h
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
      one_smul]
    refine h.trans ?_
    obtain h | h := hy g
    · rw [h, ite_self]
    · rw [if_pos (by omega)]
  comm n := Finsupp.lhom_ext' fun g => LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
      one_smul]
    rw [d_part]
    refine Eq.trans ?_ ((isHomogeneous_d P (s + n) g).linearCombination_part (l.f n) t).symm
    exact congrArg _ (LinearMap.congr_fun (l.comm n) _)

/-- On a minimal resolution, the product of a cocycle of internal degree `t` and a cocycle of
internal degree `t'` has internal degree `t + t'`. -/
theorem yonedaProduct_single (hε : ∀ n a, 0 < n → a ∈ 𝒜 n → ε a = 0) {s s' t t' : ℕ}
    {x : Cochain P s} (hx : ∀ g, x (single g 1) = 0 ∨ P.deg s g = t) {y : Cochain P s'}
    (hy : ∀ g, y (single g 1) = 0 ∨ P.deg s' g = t') (l : P.CocycleLift s' y)
    (g : {g : ℕ // (g : ℕ∞) < P.rank (s' + s)}) :
    P.yonedaProduct x l (single g 1) = 0 ∨ P.deg (s' + s) g = t + t' := by
  rw [yonedaProduct_congr l (homogeneousLift hε hy l) x]
  have h : P.yonedaProduct x (homogeneousLift hε hy l) (single g 1) =
      x (part 𝒜 (P.deg s) (P.deg (s' + s) g - t') (l.f s (single g 1))) := by
    refine congrArg x ?_
    exact (Finsupp.linearCombination_single R 1 g).trans (one_smul R _)
  rw [h, map_part hε (t := t) x (fun g => (hx g).imp_right (congrArg _))]
  by_cases hg : (P.deg (s' + s) g : ℤ) - t' = t
  · exact Or.inr (by omega)
  · exact Or.inl (if_neg hg)

omit [GradedRing 𝒜] in
/-- A cochain equals its part of internal degree `t` if and only if it vanishes on the generators of
all other degrees. -/
theorem degreePart_eq_self_iff {s t : ℕ} {φ : Cochain P s} :
    P.degreePart s t φ = φ ↔ ∀ g, φ (single g 1) = 0 ∨ P.deg s g = t := by
  have h g : P.degreePart s t φ (single g 1) = if P.deg s g = t then φ (single g 1) else 0 :=
    (Finsupp.linearCombination_single R 1 g).trans (one_smul R _)
  refine ⟨fun e g => ?_, fun e => Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_⟩
  · by_cases hg : P.deg s g = t
    · exact Or.inr hg
    · exact Or.inl (by rw [← e, h, if_neg hg])
  · refine (h g).trans ?_
    obtain h | h := e g
    · exact (ite_eq_right_iff.2 fun _ => h).trans h.symm
    · exact if_pos h

/-- On a minimal resolution, the product of a cocycle of internal degree `t` and a cocycle of
internal degree `t'` has internal degree `t + t'`. -/
theorem degreePart_yonedaProduct (hε : ∀ n a, 0 < n → a ∈ 𝒜 n → ε a = 0) {s s' t t' : ℕ}
    {x : Cochain P s} (hx : P.degreePart s t x = x) {y : Cochain P s'}
    (hy : P.degreePart s' t' y = y) (l : P.CocycleLift s' y) :
    P.degreePart (s' + s) (t + t') (P.yonedaProduct x l) = P.yonedaProduct x l :=
  degreePart_eq_self_iff.2
    (yonedaProduct_single hε (degreePart_eq_self_iff.1 hx) (degreePart_eq_self_iff.1 hy) l)

omit [GradedRing 𝒜] in
/-- The Yoneda product is additive in the second factor. -/
theorem yonedaProduct_add {s s' : ℕ} (x : Cochain P s) {y y' : Cochain P s'}
    (l : P.CocycleLift s' y) (l' : P.CocycleLift s' y') (l'' : P.CocycleLift s' (y + y')) :
    P.yonedaProduct x l'' = P.yonedaProduct x l + P.yonedaProduct x l' := by
  rw [yonedaProduct_congr l'' ⟨fun n => l.f n + l'.f n,
    by rw [LinearMap.comp_add, l.aug_comp, l'.aug_comp],
    fun n => by rw [LinearMap.comp_add, l.comm, l'.comm, LinearMap.add_comp]⟩ x]
  exact LinearMap.comp_add _ _ _

end ComplementaryLemmas.YonedaProduct
