/-
The part of degree zero of a filtered homotopy equivalence.
-/
import Canon.FloerAnalysis.FilteredEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.Counts
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Tactic.Abel

/-!
# Homotopy equivalences made homogeneous

Let two relatively graded filtered complexes over the field with two elements be given, and a
relation `R₀` between their generators along which relative degrees agree; for a map that counts
holomorphic triangles it is the relation of being joined by a triangle of index zero.  This
relation is closed up to the relations `R_k x x'` (the degree of `x'` exceeds by `k` the one
carried over from `x`), which translate along the gradings.  If a chain map supported in `R₀` has
a filtered homotopy inverse, then the parts of degree zero of the inverse and of degree one of the
homotopies form an equivalence that keeps the relative gradings.

## Main results

* `FloerAnalysis.GradedHomotopy.shift_left`, `FloerAnalysis.GradedHomotopy.shift_right`: how the
  closure moves along the two gradings.
* `FloerAnalysis.GradedHomotopy.areFilteredHomotopyEquivalent_of_supported`: the equivalence.
* `FloerAnalysis.GradedHomotopy.areFilteredHomotopyEquivalent_of_finer`: the equivalence for a
  coarser grading and integral levels.
* `FloerAnalysis.GradedHomotopy.exists_shifted_level`: the levels on the second side.
-/

namespace FloerAnalysis.GradedHomotopy

section Part

variable {G H K : Type*}

open Classical in
/-- The entries of a linear map at the pairs of generators in a relation `P`. -/
noncomputable def part (P : G → H → Prop) (f : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)) :
    (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x => (f (Finsupp.single x 1)).filter (P x)

open Classical in
/-- An entry of a part is the entry of the map at a pair in the relation, and zero elsewhere. -/
theorem part_single_apply (P : G → H → Prop) (f : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2))
    (x : G) (y : H) :
    part P f (Finsupp.single x 1) y = if P x y then f (Finsupp.single x 1) y else 0 := by
  rw [part, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply]

/-- A non-zero entry of a part lies in the relation and is an entry of the map. -/
theorem of_mem_support_part {P : G → H → Prop} {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)}
    {x : G} {y : H} (h : y ∈ (part P f (Finsupp.single x 1)).support) :
    P x y ∧ y ∈ (f (Finsupp.single x 1)).support := by
  classical
  rw [Finsupp.mem_support_iff, part_single_apply] at h
  split_ifs at h with hP
  · exact ⟨hP, Finsupp.mem_support_iff.2 h⟩
  · exact absurd rfl h

/-- A map supported in a relation is its own part. -/
theorem part_eq_self {P : G → H → Prop} {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)}
    (h : ∀ x, ∀ y ∈ (f (Finsupp.single x 1)).support, P x y) : part P f = f := by
  classical
  refine Counts.ext_entries fun x y => ?_
  rw [part_single_apply]
  split_ifs with hP
  · rfl
  · exact (Finsupp.notMem_support_iff.1 fun hy => hP (h x y hy)).symm

/-- Taking a part respects sums. -/
theorem part_add (P : G → H → Prop) (f g : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)) :
    part P (f + g) = part P f + part P g := by
  classical
  refine Counts.ext_entries fun x y => ?_
  simp only [LinearMap.add_apply, Finsupp.add_apply, part_single_apply]
  split_ifs <;> simp

/-- Taking a part respects differences. -/
theorem part_sub (P : G → H → Prop) (f g : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)) :
    part P (f - g) = part P f - part P g := by
  classical
  refine Counts.ext_entries fun x y => ?_
  simp only [LinearMap.sub_apply, Finsupp.sub_apply, part_single_apply]
  split_ifs <;> simp

/-- A composite of parts is the part of the composite when, along the non-zero entries of the
factors, the relations of the factors hold together exactly when that of the composite does. -/
theorem part_comp {P : G → K → Prop} {Q : G → H → Prop} {Q' : H → K → Prop}
    {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)} {g : (H →₀ ZMod 2) →ₗ[ZMod 2] (K →₀ ZMod 2)}
    (h : ∀ x y z, y ∈ (f (Finsupp.single x 1)).support → z ∈ (g (Finsupp.single y 1)).support →
      (P x z ↔ Q x y ∧ Q' y z)) :
    part P (g ∘ₗ f) = part Q' g ∘ₗ part Q f := by
  classical
  refine Counts.ext_entries fun x z => ?_
  rw [part_single_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Counts.apply_eq_sum_support g, Counts.apply_eq_sum_support (part Q' g),
    Finset.sum_subset (s₁ := (part Q f (Finsupp.single x 1)).support)
      (fun y hy => (of_mem_support_part hy).2)
      (fun y _ hy => by rw [Finsupp.notMem_support_iff.1 hy, zero_mul])]
  simp only [part_single_apply]
  split_ifs with hP
  · refine Finset.sum_congr rfl fun y hy => ?_
    by_cases hz : z ∈ (g (Finsupp.single y 1)).support
    · simp [((h x y z hy hz).1 hP).1, ((h x y z hy hz).1 hP).2]
    · simp [Finsupp.notMem_support_iff.1 hz]
  · refine (Finset.sum_eq_zero fun y hy => ?_).symm
    by_cases hz : z ∈ (g (Finsupp.single y 1)).support
    · by_cases hQ : Q x y
      · rw [if_pos hQ, if_neg fun hQ' => hP ((h x y z hy hz).2 ⟨hQ, hQ'⟩), mul_zero]
      · simp [hQ]
    · simp [Finsupp.notMem_support_iff.1 hz]

end Part

variable {G G' Γ : Type*} [Preorder Γ] {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg : G → G → ℤ → Prop}
  {deg' : G' → G' → ℤ → Prop} {A : G → Γ} {A' : G' → Γ} {R₀ : G → G' → Prop}

variable (deg deg' R₀) in
/-- The pairs of generators at which the degree of the second exceeds by `k` the degree that the
relation carries over from the first. -/
def Shifted (k : ℤ) (x : G) (x' : G') : Prop :=
  ∃ y y' m, R₀ y y' ∧ deg x y m ∧ deg' x' y' (m + k)

/-- The closure moves along the first grading: one step down raises the shift. -/
theorem shift_left (hC : IsRelativelyGradedComplex d deg A) {x z : G} {x' : G'} {a k : ℤ}
    (h : deg x z a) :
    Shifted deg deg' R₀ k x x' ↔ Shifted deg deg' R₀ (k + a) z x' := by
  constructor
  · rintro ⟨y, y', m, hR, hy, hy'⟩
    refine ⟨y, y', -a + m, hR, hC.deg_add _ _ _ _ _ (hC.deg_symm _ _ _ h) hy, ?_⟩
    rwa [show -a + m + (k + a) = m + k by ring]
  · rintro ⟨y, y', m, hR, hy, hy'⟩
    refine ⟨y, y', a + m, hR, hC.deg_add _ _ _ _ _ h hy, ?_⟩
    rwa [show a + m + k = m + (k + a) by ring]

/-- The closure moves along the second grading: one step down lowers the shift. -/
theorem shift_right (hC' : IsRelativelyGradedComplex d' deg' A') {x : G} {x' z' : G'} {a k : ℤ}
    (h : deg' x' z' a) :
    Shifted deg deg' R₀ k x x' ↔ Shifted deg deg' R₀ (k - a) x z' := by
  constructor
  · rintro ⟨y, y', m, hR, hy, hy'⟩
    refine ⟨y, y', m, hR, hy, ?_⟩
    rw [show m + (k - a) = -a + (m + k) by ring]
    exact hC'.deg_add _ _ _ _ _ (hC'.deg_symm _ _ _ h) hy'
  · rintro ⟨y, y', m, hR, hy, hy'⟩
    refine ⟨y, y', m, hR, hy, ?_⟩
    rw [show m + k = a + (m + (k - a)) by ring]
    exact hC'.deg_add _ _ _ _ _ h hy'

/-- The relation lies in its closure of shift zero. -/
theorem shifted_zero_of_rel (hC : IsRelativelyGradedComplex d deg A)
    (hC' : IsRelativelyGradedComplex d' deg' A') {x : G} {x' : G'} (h : R₀ x x') :
    Shifted deg deg' R₀ 0 x x' :=
  ⟨x, x', 0, h, hC.deg_self x, by simpa using hC'.deg_self x'⟩

/-- Relative degrees agree along the closure of shift zero. -/
theorem deg_iff_of_shifted (hC : IsRelativelyGradedComplex d deg A)
    (hC' : IsRelativelyGradedComplex d' deg' A')
    (htransfer : ∀ x x' y y' m, R₀ x x' → R₀ y y' → (deg x y m ↔ deg' x' y' m))
    {x y : G} {x' y' : G'} {m : ℤ} (hx : Shifted deg deg' R₀ 0 x x')
    (hy : Shifted deg deg' R₀ 0 y y') : deg x y m ↔ deg' x' y' m := by
  obtain ⟨u, u', a, hu, hxu, hxu'⟩ := hx
  obtain ⟨v, v', b, hv, hyv, hyv'⟩ := hy
  rw [add_zero] at hxu' hyv'
  have huv := htransfer u u' v v' (-a + m + b) hu hv
  constructor
  · intro h
    have h' := huv.1 (hC.deg_add _ _ _ _ _ (hC.deg_add _ _ _ _ _ (hC.deg_symm _ _ _ hxu) h) hyv)
    have := hC'.deg_add _ _ _ _ _ (hC'.deg_add _ _ _ _ _ hxu' h') (hC'.deg_symm _ _ _ hyv')
    rwa [show a + (-a + m + b) + -b = m by ring] at this
  · intro h
    have h' := huv.2 (hC'.deg_add _ _ _ _ _ (hC'.deg_add _ _ _ _ _ (hC'.deg_symm _ _ _ hxu') h)
      hyv')
    have := hC.deg_add _ _ _ _ _ (hC.deg_add _ _ _ _ _ hxu h') (hC.deg_symm _ _ _ hyv)
    rwa [show a + (-a + m + b) + -b = m by ring] at this

/-- The parts of degree zero of a homotopy inverse and of degree one of the homotopies, for a
chain map supported in a relation along which relative degrees agree. -/
theorem exists_homogeneous (hC : IsRelativelyGradedComplex d deg A)
    (hC' : IsRelativelyGradedComplex d' deg' A')
    (htransfer : ∀ x x' y y' m, R₀ x x' → R₀ y y' → (deg x y m ↔ deg' x' y' m))
    {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {g : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {h : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {h' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    (hf : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, R₀ x x')
    (hgd : g ∘ₗ d' = d ∘ₗ g)
    (hgf : d ∘ₗ h + h ∘ₗ d = g ∘ₗ f - LinearMap.id)
    (hfg : d' ∘ₗ h' + h' ∘ₗ d' = f ∘ₗ g - LinearMap.id) :
    ∃ (g₀ : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
      (k : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
      (k' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)),
      (∀ x', ∀ x ∈ (g₀ (Finsupp.single x' 1)).support,
        Shifted deg deg' R₀ 0 x x' ∧ x ∈ (g (Finsupp.single x' 1)).support) ∧
      (∀ x, ∀ y ∈ (k (Finsupp.single x 1)).support,
        deg y x 1 ∧ y ∈ (h (Finsupp.single x 1)).support) ∧
      (∀ x', ∀ y' ∈ (k' (Finsupp.single x' 1)).support,
        deg' y' x' 1 ∧ y' ∈ (h' (Finsupp.single x' 1)).support) ∧
      g₀ ∘ₗ d' = d ∘ₗ g₀ ∧ d ∘ₗ k + k ∘ₗ d = g₀ ∘ₗ f - LinearMap.id ∧
      d' ∘ₗ k' + k' ∘ₗ d' = f ∘ₗ g₀ - LinearMap.id := by
  let R : G → G' → Prop := Shifted deg deg' R₀ 0
  let P : G → G' → Prop := Shifted deg deg' R₀ 1
  let E : G → G → Prop := fun x y => deg y x 0
  let E' : G' → G' → Prop := fun x y => deg' y x 0
  let U : G → G → Prop := fun x y => deg y x 1
  let U' : G' → G' → Prop := fun x y => deg' y x 1
  let D : G → G → Prop := fun x y => deg x y 1
  let D' : G' → G' → Prop := fun x y => deg' x y 1
  have hRf : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, R x x' :=
    fun x x' hx => shifted_zero_of_rel hC hC' (hf x x' hx)
  have htr : ∀ {x y x' y' m}, R x x' → R y y' → (deg x y m ↔ deg' x' y' m) :=
    fun hx hy => deg_iff_of_shifted hC hC' htransfer hx hy
  have hd : part D d = d := part_eq_self hC.deg_of_mem_support
  have hd' : part D' d' = d' := part_eq_self hC'.deg_of_mem_support
  have hf' : part R f = f := part_eq_self hRf
  -- the chain map
  have c₁ : part (fun x' x => P x x') (g ∘ₗ d') = part (fun x' x => R x x') g ∘ₗ part D' d' := by
    refine part_comp fun x' y' x hy hx => ?_
    have h1 := hC'.deg_of_mem_support x' y' hy
    rw [show (P x x' ↔ R x y') from (shift_right hC' h1).trans (by norm_num; rfl)]
    exact ⟨fun hR => ⟨h1, hR⟩, And.right⟩
  have c₂ : part (fun x' x => P x x') (d ∘ₗ g) = part D d ∘ₗ part (fun x' x => R x x') g := by
    refine part_comp fun x' y x hy hx => ?_
    have h1 := hC.deg_of_mem_support y x hx
    rw [show (P x x' ↔ R y x') from ((shift_left hC h1).trans (by norm_num; rfl)).symm]
    exact ⟨fun hR => ⟨hR, h1⟩, And.left⟩
  -- the first homotopy
  have e₁ : part E (d ∘ₗ h) = part D d ∘ₗ part U h := by
    refine part_comp fun x y z hy hz => ?_
    have h1 := hC.deg_of_mem_support y z hz
    exact ⟨fun h0 => ⟨by simpa using hC.deg_add _ _ _ _ _ h1 h0, h1⟩,
      fun hh => by simpa using hC.deg_add _ _ _ _ _ (hC.deg_symm _ _ _ h1) hh.1⟩
  have e₂ : part E (h ∘ₗ d) = part U h ∘ₗ part D d := by
    refine part_comp fun x y z hy hz => ?_
    have h1 := hC.deg_of_mem_support x y hy
    exact ⟨fun h0 => ⟨h1, by simpa using hC.deg_add _ _ _ _ _ h0 h1⟩,
      fun hh => by simpa using hC.deg_add _ _ _ _ _ hh.2 (hC.deg_symm _ _ _ h1)⟩
  have e₃ : part E (g ∘ₗ f) = part (fun x' x => R x x') g ∘ₗ part R f := by
    refine part_comp fun x x' z hx hz => ?_
    have hR := hRf x x' hx
    refine ⟨fun h0 => ⟨hR, ?_⟩, fun hh => (htr hh.2 hh.1).2 (hC'.deg_self x')⟩
    simpa [R] using (shift_left hC (hC.deg_symm _ _ _ h0) (x' := x') (R₀ := R₀)
      (deg' := deg') (k := 0)).1 hR
  have e₄ : part E (LinearMap.id : (G →₀ ZMod 2) →ₗ[ZMod 2] _) = LinearMap.id := by
    refine part_eq_self fun x y hy => ?_
    rw [LinearMap.id_apply, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hy
    exact hy ▸ hC.deg_self x
  -- the second homotopy
  have f₁ : part E' (d' ∘ₗ h') = part D' d' ∘ₗ part U' h' := by
    refine part_comp fun x y z hy hz => ?_
    have h1 := hC'.deg_of_mem_support y z hz
    exact ⟨fun h0 => ⟨by simpa using hC'.deg_add _ _ _ _ _ h1 h0, h1⟩,
      fun hh => by simpa using hC'.deg_add _ _ _ _ _ (hC'.deg_symm _ _ _ h1) hh.1⟩
  have f₂ : part E' (h' ∘ₗ d') = part U' h' ∘ₗ part D' d' := by
    refine part_comp fun x y z hy hz => ?_
    have h1 := hC'.deg_of_mem_support x y hy
    exact ⟨fun h0 => ⟨h1, by simpa using hC'.deg_add _ _ _ _ _ h0 h1⟩,
      fun hh => by simpa using hC'.deg_add _ _ _ _ _ hh.2 (hC'.deg_symm _ _ _ h1)⟩
  have f₃ : part E' (f ∘ₗ g) = part R f ∘ₗ part (fun x' x => R x x') g := by
    refine part_comp fun x' x y' hx hy => ?_
    have hR := hRf x y' hy
    refine ⟨fun h0 => ⟨?_, hR⟩, fun hh => (htr hh.2 hh.1).1 (hC.deg_self x)⟩
    simpa [R] using (shift_right hC' h0 (x := x) (R₀ := R₀) (deg := deg) (k := 0)).1 hR
  have f₄ : part E' (LinearMap.id : (G' →₀ ZMod 2) →ₗ[ZMod 2] _) = LinearMap.id := by
    refine part_eq_self fun x y hy => ?_
    rw [LinearMap.id_apply, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hy
    exact hy ▸ hC'.deg_self x
  refine ⟨part (fun x' x => R x x') g, part U h, part U' h',
    fun x' x hx => of_mem_support_part hx, fun x y hy => of_mem_support_part hy,
    fun x y hy => of_mem_support_part hy, ?_, ?_, ?_⟩
  · rw [← congrArg (part (fun x' x => P x x')) hgd] at c₂
    rw [← hd', ← hd, ← c₁, c₂]
  · have := congrArg (part E) hgf
    rwa [part_add, part_sub, e₁, e₂, e₃, e₄, hd, hf'] at this
  · have := congrArg (part E') hfg
    rwa [part_add, part_sub, f₁, f₂, f₃, f₄, hd', hf'] at this

/-- A filtered chain map supported in a relation along which relative degrees agree, with a
filtered homotopy inverse of no prescribed degree, gives an equivalence that keeps the relative
gradings. -/
theorem areFilteredHomotopyEquivalent_of_supported (hC : IsRelativelyGradedComplex d deg A)
    (hC' : IsRelativelyGradedComplex d' deg' A')
    (htransfer : ∀ x x' y y' m, R₀ x x' → R₀ y y' → (deg x y m ↔ deg' x' y' m))
    {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {g : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {h : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {h' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    (hf : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, R₀ x x' ∧ A' x' ≤ A x)
    (hg : ∀ x', ∀ x ∈ (g (Finsupp.single x' 1)).support, A x ≤ A' x')
    (hh : ∀ x, ∀ y ∈ (h (Finsupp.single x 1)).support, A y ≤ A x)
    (hh' : ∀ x', ∀ y' ∈ (h' (Finsupp.single x' 1)).support, A' y' ≤ A' x')
    (hfd : f ∘ₗ d = d' ∘ₗ f) (hgd : g ∘ₗ d' = d ∘ₗ g)
    (hgf : d ∘ₗ h + h ∘ₗ d = g ∘ₗ f - LinearMap.id)
    (hfg : d' ∘ₗ h' + h' ∘ₗ d' = f ∘ₗ g - LinearMap.id) :
    AreFilteredHomotopyEquivalent d deg A d' deg' A' := by
  obtain ⟨g₀, k, k', hg₀, hk, hk', e₁, e₂, e₃⟩ :=
    exists_homogeneous hC hC' htransfer (fun x x' hx => (hf x x' hx).1) hgd hgf hfg
  exact ⟨hC, hC', f, g₀, k, k', Shifted deg deg' R₀ 0,
    fun x x' hx => ⟨shifted_zero_of_rel hC hC' (hf x x' hx).1, (hf x x' hx).2⟩,
    fun x' x hx => ⟨(hg₀ x' x hx).1, hg x' x (hg₀ x' x hx).2⟩,
    fun x x' y y' m hx hy => deg_iff_of_shifted hC hC' htransfer hx hy,
    fun x y hy => ⟨(hk x y hy).1, hh x y (hk x y hy).2⟩,
    fun x y hy => ⟨(hk' x y hy).1, hh' x y (hk' x y hy).2⟩, hfd, e₁, e₂, e₃⟩

/-- The same for a coarser grading, with integral levels for it: the maps respect levels `L`,
`L'` for the finer grading whose differences are those of `A`, `A'` wherever the finer degree is
defined and along the relation.  The levels `L` of triangle maps are of this kind, fixed by the
classes that avoid the basepoints, while the coarser degree is that of all classes. -/
theorem areFilteredHomotopyEquivalent_of_finer {Λ : Type*} [AddCommGroupWithOne Λ]
    [LinearOrder Λ] [IsOrderedAddMonoid Λ] [ZeroLEOneClass Λ] [NeZero (1 : Λ)] {L : G → Λ}
    {L' : G' → Λ} {degc : G → G → ℤ → Prop} {degc' : G' → G' → ℤ → Prop} {B : G → ℤ} {B' : G' → ℤ}
    (hC : IsRelativelyGradedComplex d deg L) (hC' : IsRelativelyGradedComplex d' deg' L')
    (hCc : IsRelativelyGradedComplex d degc B) (hCc' : IsRelativelyGradedComplex d' degc' B')
    (hle : ∀ x y m, deg x y m → degc x y m) (hle' : ∀ x y m, deg' x y m → degc' x y m)
    (htransfer : ∀ x x' y y' m, R₀ x x' → R₀ y y' → (deg x y m ↔ deg' x' y' m))
    (htransferc : ∀ x x' y y' m, R₀ x x' → R₀ y y' → (degc x y m ↔ degc' x' y' m))
    (hlev : ∀ x y m, deg x y m → L x - L y = ((B x - B y : ℤ) : Λ))
    (hlev' : ∀ x y m, deg' x y m → L' x - L' y = ((B' x - B' y : ℤ) : Λ))
    (hlev₀ : ∀ x x', R₀ x x' → L x - L' x' = ((B x - B' x' : ℤ) : Λ))
    {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {g : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {h : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {h' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    (hf : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, R₀ x x' ∧ L' x' ≤ L x)
    (hg : ∀ x', ∀ x ∈ (g (Finsupp.single x' 1)).support, L x ≤ L' x')
    (hh : ∀ x, ∀ y ∈ (h (Finsupp.single x 1)).support, L y ≤ L x)
    (hh' : ∀ x', ∀ y' ∈ (h' (Finsupp.single x' 1)).support, L' y' ≤ L' x')
    (hfd : f ∘ₗ d = d' ∘ₗ f) (hgd : g ∘ₗ d' = d ∘ₗ g)
    (hgf : d ∘ₗ h + h ∘ₗ d = g ∘ₗ f - LinearMap.id)
    (hfg : d' ∘ₗ h' + h' ∘ₗ d' = f ∘ₗ g - LinearMap.id) :
    AreFilteredHomotopyEquivalent d degc B d' degc' B' := by
  obtain ⟨g₀, k, k', hg₀, hk, hk', e₁, e₂, e₃⟩ :=
    exists_homogeneous hC hC' htransfer (fun x x' hx => (hf x x' hx).1) hgd hgf hfg
  have conv : ∀ {a b : Λ} {i j : ℤ}, a - b = ((i - j : ℤ) : Λ) → (b ≤ a ↔ j ≤ i) := by
    intro a b i j e
    rw [← sub_nonneg, e, Int.cast_nonneg_iff, sub_nonneg]
  have hS : ∀ {x x'}, Shifted deg deg' R₀ 0 x x' →
      Shifted degc degc' R₀ 0 x x' ∧ L x - L' x' = ((B x - B' x' : ℤ) : Λ) := by
    rintro x x' ⟨y, y', m, hR, hy, hy'⟩
    refine ⟨⟨y, y', m, hR, hle _ _ _ hy, hle' _ _ _ hy'⟩, ?_⟩
    calc L x - L' x' = L x - L y + (L y - L' y') - (L' x' - L' y') := by abel
      _ = _ := by
        rw [hlev _ _ _ hy, hlev' _ _ _ hy', hlev₀ _ _ hR, ← Int.cast_add, ← Int.cast_sub]
        congr 1
        ring
  refine ⟨hCc, hCc', f, g₀, k, k', Shifted degc degc' R₀ 0,
    fun x x' hx => ⟨shifted_zero_of_rel hCc hCc' (hf x x' hx).1,
      (conv (hlev₀ x x' (hf x x' hx).1)).1 (hf x x' hx).2⟩,
    fun x' x hx => ⟨(hS (hg₀ x' x hx).1).1, ?_⟩,
    fun x x' y y' m hx hy => deg_iff_of_shifted hCc hCc' htransferc hx hy,
    fun x y hy => ⟨hle _ _ _ (hk x y hy).1, ?_⟩,
    fun x y hy => ⟨hle' _ _ _ (hk' x y hy).1, ?_⟩, hfd, e₁, e₂, e₃⟩
  · have e := (hS (hg₀ x' x hx).1).2
    rw [← neg_sub, neg_eq_iff_eq_neg, ← Int.cast_neg, neg_sub] at e
    exact (conv e).1 (hg x' x (hg₀ x' x hx).2)
  · have e := hlev _ _ _ (hk x y hy).1
    rw [← neg_sub, neg_eq_iff_eq_neg, ← Int.cast_neg, neg_sub] at e
    exact (conv e).1 (hh x y (hk x y hy).2)
  · have e := hlev' _ _ _ (hk' x y hy).1
    rw [← neg_sub, neg_eq_iff_eq_neg, ← Int.cast_neg, neg_sub] at e
    exact (conv e).1 (hh' x y (hk' x y hy).2)

/-- Levels on the second side can be shifted on each part so as to take prescribed values along a
relation, when the prescribed values differ on a part as the levels do. -/
theorem exists_shifted_level {α : Type*} [AddCommGroup α] {rel : G' → G' → Prop}
    (hrel : Equivalence rel) (B : G' → α) (a : G → G' → α)
    (h : ∀ x x' y y', R₀ x x' → R₀ y y' → rel x' y' → a x x' - a y y' = B x' - B y') :
    ∃ B' : G' → α, (∀ x' y', rel x' y' → B' x' - B' y' = B x' - B y') ∧
      ∀ x x', R₀ x x' → B' x' = a x x' := by
  classical
  let P : Quot rel → G × G' → Prop := fun c p => R₀ p.1 p.2 ∧ Quot.mk rel p.2 = c
  let s : Quot rel → α := fun c =>
    if hc : ∃ p, P c p then a hc.choose.1 hc.choose.2 - B hc.choose.2 else 0
  refine ⟨fun x' => B x' + s (Quot.mk rel x'), fun x' y' hxy => ?_, fun x x' hx => ?_⟩
  · simp only [Quot.sound hxy]
    abel
  · have hex : ∃ p, P (Quot.mk rel x') p := ⟨(x, x'), hx, rfl⟩
    obtain ⟨hR, hc⟩ := hex.choose_spec
    have := h _ _ _ _ hx hR ((hrel.quot_mk_eq_iff _ _).1 hc.symm)
    simp only [s, dif_pos hex]
    rw [← sub_eq_zero] at this ⊢
    rw [← neg_eq_zero, ← this]
    abel

end FloerAnalysis.GradedHomotopy
