import Canon.AlgebraicTopology.LoopSpace.RelativeLittleCubes

/-!
# Lemmas on the relative little cubes construction

Images of little cubes as open boxes, a criterion for two boxes to be disjoint, the labelled
cubes of a class of `CₙX`, the classes of `Eₙ(X, A)` in terms of any representative, and the
topology of `CₙX`.
-/

open scoped CompactCoherentification

namespace RelLittleCubes

variable {n : ℕ}

/-- A point lies in the open unit cube when all its coordinates lie strictly between `0` and
`1`. -/
theorem mem_unitCube {x : Fin n → ℝ} : x ∈ unitCube n ↔ ∀ i, 0 < x i ∧ x i < 1 := by
  simp only [unitCube, Set.mem_univ_pi, Set.mem_Ioo]

/-- The image of the open unit cube under `x ↦ a x + b` with all `aᵢ > 0` is the open box with
the corners `b` and `a + b`. -/
theorem affineMap_image_unitCube {c : (Fin n → ℝ) × (Fin n → ℝ)} (hc : ∀ i, 0 < c.1 i) :
    affineMap c '' unitCube n = Set.univ.pi fun i => Set.Ioo (c.2 i) (c.1 i + c.2 i) := by
  ext y
  simp only [Set.mem_image, Set.mem_univ_pi, Set.mem_Ioo, mem_unitCube]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have h1 := hc i
    have h2 := hx i
    simp only [affineMap]
    constructor <;> nlinarith
  · intro hy
    refine ⟨fun i => (y i - c.2 i) / c.1 i, fun i => ?_, ?_⟩
    · have h1 := hc i
      have h2 := hy i
      constructor
      · apply div_pos <;> linarith
      · rw [div_lt_one h1]
        linarith
    · funext i
      have h1 := (hc i).ne'
      simp only [affineMap]
      field_simp
      ring

/-- Two open boxes with non-empty sides are disjoint exactly when, in some coordinate, the side
of one lies on the left of the side of the other. -/
theorem disjoint_pi_Ioo_iff {l u l' u' : Fin n → ℝ} (h : ∀ i, l i < u i)
    (h' : ∀ i, l' i < u' i) :
    Disjoint (Set.univ.pi fun i => Set.Ioo (l i) (u i))
        (Set.univ.pi fun i => Set.Ioo (l' i) (u' i)) ↔
      ∃ i, u i ≤ l' i ∨ u' i ≤ l i := by
  constructor
  · intro hd
    by_contra hne
    push Not at hne
    have key : ∀ i, max (l i) (l' i) < min (u i) (u' i) := fun i => by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨h i, (hne i).1⟩, (hne i).2, h' i⟩
    have h1 : (fun i => (max (l i) (l' i) + min (u i) (u' i)) / 2) ∈
        Set.univ.pi fun i => Set.Ioo (l i) (u i) :=
      Set.mem_univ_pi.2 fun i => by
        have h4 := key i
        have h5 := le_max_left (l i) (l' i)
        have h6 := min_le_left (u i) (u' i)
        constructor <;> linarith
    have h2 : (fun i => (max (l i) (l' i) + min (u i) (u' i)) / 2) ∈
        Set.univ.pi fun i => Set.Ioo (l' i) (u' i) :=
      Set.mem_univ_pi.2 fun i => by
        have h4 := key i
        have h5 := le_max_right (l i) (l' i)
        have h6 := min_le_right (u i) (u' i)
        constructor <;> linarith
    exact Set.disjoint_left.1 hd h1 h2
  · rintro ⟨i, hi⟩
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    have h1 := Set.mem_univ_pi.1 hy i
    have h2 := Set.mem_univ_pi.1 hy' i
    simp only [Set.mem_Ioo] at h1 h2
    rcases hi with hi | hi <;> linarith

namespace Cube

/-- The map of a little cube sends the corner `(0, …, 0)` of the unit cube to the coefficients
`b`. -/
theorem toFun_zero_apply (c : Cube n) (i : Fin n) : c.toFun 0 i = c.1.2 i := by
  simp only [toFun, affineMap, Pi.zero_apply, mul_zero, zero_add]

/-- The map of a little cube sends the corner `(1, …, 1)` of the unit cube to `a + b`, for the
coefficients `(a, b)`. -/
theorem toFun_one_apply (c : Cube n) (i : Fin n) : c.toFun 1 i = c.1.1 i + c.1.2 i := by
  simp only [toFun, affineMap, Pi.one_apply, mul_one]

/-- The image of a little cube with the coefficients `(a, b)` is the open box with the corners
`b` and `a + b`. -/
theorem image_eq (c : Cube n) :
    c.image = Set.univ.pi fun i => Set.Ioo (c.1.2 i) (c.1.1 i + c.1.2 i) :=
  affineMap_image_unitCube c.2.1

/-- The image of a little cube is not empty. -/
theorem image_nonempty (c : Cube n) : c.image.Nonempty :=
  (Set.nonempty_def.2 ⟨fun _ => 1 / 2, mem_unitCube.2 fun _ => by norm_num⟩).image _

/-- The image of a little cube lies in the open unit cube. -/
theorem image_subset_unitCube (c : Cube n) : c.image ⊆ unitCube n :=
  c.2.2.image_subset

/-- The closure of the open unit cube is the closed unit cube. -/
theorem _root_.RelLittleCubes.closure_unitCube :
    closure (unitCube n) = Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1 := by
  unfold unitCube
  rw [closure_pi_set]
  simp only [closure_Ioo (zero_ne_one' ℝ)]

/-- The coefficients `b` of a little cube are not negative. -/
theorem zero_le_shift (c : Cube n) (i : Fin n) : 0 ≤ c.1.2 i := by
  have h1 : closure c.image ⊆ closure (unitCube n) := closure_mono c.image_subset_unitCube
  rw [image_eq, closure_unitCube, closure_pi_set] at h1
  have h2 : c.1.2 ∈ Set.univ.pi fun i => closure (Set.Ioo (c.1.2 i) (c.1.1 i + c.1.2 i)) :=
    Set.mem_univ_pi.2 fun k => by
      rw [closure_Ioo (by have := c.2.1 k; linarith)]
      exact ⟨le_rfl, by have := c.2.1 k; linarith⟩
  exact (Set.mem_univ_pi.1 (h1 h2) i).1

/-- The coefficients of a little cube satisfy `a + b ≤ 1`. -/
theorem scale_add_shift_le_one (c : Cube n) (i : Fin n) : c.1.1 i + c.1.2 i ≤ 1 := by
  have h1 : closure c.image ⊆ closure (unitCube n) := closure_mono c.image_subset_unitCube
  rw [image_eq, closure_unitCube, closure_pi_set] at h1
  have h2 : (fun k => c.1.1 k + c.1.2 k) ∈
      Set.univ.pi fun i => closure (Set.Ioo (c.1.2 i) (c.1.1 i + c.1.2 i)) :=
    Set.mem_univ_pi.2 fun k => by
      rw [closure_Ioo (by have := c.2.1 k; linarith)]
      exact ⟨by have := c.2.1 k; linarith, le_rfl⟩
  exact (Set.mem_univ_pi.1 (h1 h2) i).2

/-- The little cube whose image is the open box with the corners `lo` and `hi`. -/
def ofCorners (lo hi : Fin n → ℝ) (h : ∀ i, 0 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ 1) : Cube n :=
  ⟨(fun i => hi i - lo i, lo), fun i => by have := h i; linarith, fun x hx => by
    rw [mem_unitCube] at hx ⊢
    intro i
    have h1 := h i
    have h2 := hx i
    simp only [affineMap]
    constructor <;> nlinarith⟩

/-- The image of the little cube with the corners `lo` and `hi` is the open box between them. -/
theorem image_ofCorners (lo hi : Fin n → ℝ) (h : ∀ i, 0 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ 1) :
    (ofCorners lo hi h).image = Set.univ.pi fun i => Set.Ioo (lo i) (hi i) := by
  rw [image_eq]
  simp only [ofCorners, sub_add_cancel]

/-- The region to the right of a little cube with the coefficients `(a, b)` is the open box
whose sides are `(b₁, 1)` in the first coordinate and `(bᵢ, aᵢ + bᵢ)` in the others. -/
theorem shadow_eq [NeZero n] (c : Cube n) :
    c.shadow = Set.univ.pi fun i =>
      Set.Ioo (c.1.2 i) (if i = 0 then 1 else c.1.1 i + c.1.2 i) := by
  ext y
  simp only [shadow, Set.mem_ofPred_eq, toFun_zero_apply, image_eq,
    Set.mem_univ_pi, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, z, hz, hyz⟩ i
    by_cases hi : i = 0
    · subst hi
      simp only [if_true]
      exact ⟨h1, h2⟩
    · rw [if_neg hi, hyz i hi]
      exact hz i
  · intro h
    refine ⟨by simpa using h 0, Function.update y 0 (c.1.2 0 + c.1.1 0 / 2), fun i => ?_,
      fun i hi => by rw [Function.update_of_ne hi]⟩
    by_cases hi : i = 0
    · subst hi
      have := c.2.1 0
      simp only [Function.update_self]
      constructor <;> linarith
    · simpa [Function.update_of_ne hi, hi] using h i

/-- Two little cubes have disjoint images exactly when, in some coordinate, the side of one lies
on the left of the side of the other. -/
theorem disjoint_image_iff (c d : Cube n) :
    Disjoint c.image d.image ↔
      ∃ i, c.1.1 i + c.1.2 i ≤ d.1.2 i ∨ d.1.1 i + d.1.2 i ≤ c.1.2 i := by
  rw [image_eq, image_eq]
  exact disjoint_pi_Ioo_iff (fun i => by have := c.2.1 i; linarith)
    (fun i => by have := d.2.1 i; linarith)

/-- The region to the right of the little cube `c` is disjoint from the image of the little
cube `d` exactly when `d` lies on the left of the left face of `c` in the first coordinate, or
the sides of `c` and `d` are disjoint in another coordinate. -/
theorem disjoint_shadow_image_iff [NeZero n] (c d : Cube n) :
    Disjoint c.shadow d.image ↔ d.1.1 0 + d.1.2 0 ≤ c.1.2 0 ∨
      ∃ i, i ≠ 0 ∧ (c.1.1 i + c.1.2 i ≤ d.1.2 i ∨ d.1.1 i + d.1.2 i ≤ c.1.2 i) := by
  rw [shadow_eq, image_eq, disjoint_pi_Ioo_iff (fun i => by
    have h1 := c.2.1 i
    have h2 := c.scale_add_shift_le_one i
    split_ifs <;> linarith) (fun i => by have := d.2.1 i; linarith)]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h0 : i = 0
    · subst h0
      simp only [if_true] at hi
      rcases hi with hi | hi
      · have h1 := d.2.1 0
        have h2 := d.scale_add_shift_le_one 0
        linarith
      · exact Or.inl hi
    · rw [if_neg h0] at hi
      exact Or.inr ⟨i, h0, hi⟩
  · rintro (h | ⟨i, h0, hi⟩)
    · exact ⟨0, Or.inr h⟩
    · exact ⟨i, by rwa [if_neg h0]⟩

end Cube

namespace Config

variable {j : ℕ}

/-- The little cubes of a tuple are distinct. -/
theorem injective (c : Config n j) : Function.Injective c.1 := by
  intro r s h
  by_contra hrs
  have h1 : Disjoint (c.1 r).image (c.1 s).image := c.2 hrs
  rw [h, disjoint_self] at h1
  exact (c.1 s).image_nonempty.ne_empty h1

/-- The tuple of the little cubes whose images are the open boxes with the corners `lo r` and
`hi r`, which are pairwise separated in some coordinate. -/
def ofCorners (lo hi : Fin j → Fin n → ℝ) (h : ∀ r i, 0 ≤ lo r i ∧ lo r i < hi r i ∧ hi r i ≤ 1)
    (hd : Pairwise fun r s => ∃ i, hi r i ≤ lo s i ∨ hi s i ≤ lo r i) : Config n j :=
  ⟨fun r => Cube.ofCorners (lo r) (hi r) (h r), fun r s hrs =>
    (Cube.disjoint_image_iff _ _).2 (by simpa only [Cube.ofCorners, sub_add_cancel] using hd hrs)⟩

end Config

namespace FreeSpace

variable {X : Type*} {x₀ : X} {j : ℕ}

/-- Deleting a cube labelled by the base point does not change the class. -/
theorem mk_comp_succAbove (c : Config n (j + 1)) (y : Fin (j + 1) → X) (i : Fin (j + 1))
    (hi : y i = x₀) :
    mk x₀ (c.comp i.succAbove Fin.succAbove_right_injective) (y ∘ i.succAbove) = mk x₀ c y :=
  Eq.symm (Quot.sound (show Rel n x₀ ⟨j + 1, c, y⟩
    ⟨j, c.comp i.succAbove Fin.succAbove_right_injective, y ∘ i.succAbove⟩ from
    Or.inl ⟨j, c, y, i, hi, rfl, rfl⟩))

/-- Permuting the cubes and the labels in the same way does not change the class. -/
theorem mk_comp_perm (c : Config n j) (y : Fin j → X) (σ : Equiv.Perm (Fin j)) :
    mk x₀ (c.comp σ σ.injective) (y ∘ σ) = mk x₀ c y :=
  Quot.sound (show Rel n x₀ ⟨j, c.comp σ σ.injective, y ∘ σ⟩ ⟨j, c, y⟩ from
    Or.inr ⟨j, c, y, σ, rfl, rfl⟩)

/-- Every point of `CₙX` is the class of a tuple of cubes and a tuple of labels. -/
theorem exists_mk (z : FreeSpace n x₀) :
    ∃ (j : ℕ) (c : Config n j) (y : Fin j → X), mk x₀ c y = z := by
  induction z using Quot.ind with
  | mk p => exact ⟨p.1, p.2.1, p.2.2, rfl⟩

/-- The labelled cubes of a point of `CₙX`: the pairs of a cube of a representative and its
label, for the labels other than the base point.  It does not depend on the representative. -/
def support : FreeSpace n x₀ → Set (Cube n × X) :=
  Quot.lift (fun p => {a | ∃ i, p.2.1.1 i = a.1 ∧ p.2.2 i = a.2 ∧ a.2 ≠ x₀}) (by
    rintro _ _ (⟨j, c, y, i, hi, rfl, rfl⟩ | ⟨j, c, y, σ, rfl, rfl⟩)
    · ext a
      constructor
      · rintro ⟨k, h1, h2, h3⟩
        have hk : k ≠ i := by
          rintro rfl
          exact h3 (h2 ▸ hi)
        obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
        exact ⟨k', h1, h2, h3⟩
      · rintro ⟨k, h1, h2, h3⟩
        exact ⟨i.succAbove k, h1, h2, h3⟩
    · ext a
      constructor
      · rintro ⟨k, h1, h2, h3⟩
        exact ⟨σ k, h1, h2, h3⟩
      · rintro ⟨k, h1, h2, h3⟩
        refine ⟨σ.symm k, ?_, ?_, h3⟩
        · simpa only [Config.comp, Function.comp_apply, Equiv.apply_symm_apply] using h1
        · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h2)

/-- The labelled cubes of the class `[c, y]` are the pairs `(cᵢ, yᵢ)` with `yᵢ` other than the
base point. -/
theorem mem_support_mk {c : Config n j} {y : Fin j → X} {a : Cube n × X} :
    a ∈ (mk x₀ c y).support ↔ ∃ i, c.1 i = a.1 ∧ y i = a.2 ∧ a.2 ≠ x₀ :=
  Iff.rfl

/-- Every class has a representative without the base point among its labels, obtained by
deleting cubes. -/
theorem exists_reduced (x₀ : X) : ∀ {j : ℕ} (c : Config n j) (y : Fin j → X),
    ∃ (k : ℕ) (f : Fin k → Fin j) (hf : Function.Injective f),
      mk x₀ (c.comp f hf) (y ∘ f) = mk x₀ c y ∧ ∀ r, y (f r) ≠ x₀ := by
  intro j
  induction j with
  | zero => exact fun c y => ⟨0, id, Function.injective_id, rfl, fun r => r.elim0⟩
  | succ j ih =>
    intro c y
    by_cases h : ∃ i, y i = x₀
    · obtain ⟨i, hi⟩ := h
      obtain ⟨k, f, hf, h1, h2⟩ :=
        ih (c.comp i.succAbove Fin.succAbove_right_injective) (y ∘ i.succAbove)
      exact ⟨k, i.succAbove ∘ f, Fin.succAbove_right_injective.comp hf,
        h1.trans (mk_comp_succAbove c y i hi), h2⟩
    · push Not at h
      exact ⟨j + 1, id, Function.injective_id, rfl, h⟩

/-- Two classes of `CₙX` are equal exactly when they have the same labelled cubes. -/
theorem eq_iff_support_eq {z z' : FreeSpace n x₀} : z = z' ↔ z.support = z'.support := by
  refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
  obtain ⟨j, c, y, rfl⟩ := exists_mk z
  obtain ⟨j', c', y', rfl⟩ := exists_mk z'
  obtain ⟨k, f, hf, h1, h2⟩ := exists_reduced x₀ c y
  obtain ⟨k', f', hf', h1', h2'⟩ := exists_reduced x₀ c' y'
  rw [← h1, ← h1'] at h ⊢
  generalize c.comp f hf = d at h ⊢
  generalize c'.comp f' hf' = d' at h ⊢
  generalize hv : y ∘ f = v at h ⊢
  generalize hv' : y' ∘ f' = v' at h ⊢
  have hr : ∀ r, v r ≠ x₀ := fun r => hv ▸ h2 r
  have hr' : ∀ r, v' r ≠ x₀ := fun r => hv' ▸ h2' r
  clear h1 h1' h2 h2' hv hv' c y c' y' f f' hf hf'
  have key : ∀ r, ∃ s, d'.1 s = d.1 r ∧ v' s = v r := fun r => by
    have hm : (d.1 r, v r) ∈ (mk x₀ d v).support := ⟨r, rfl, rfl, hr r⟩
    rw [h] at hm
    obtain ⟨s, h3, h4, -⟩ := hm
    exact ⟨s, h3, h4⟩
  have key' : ∀ s, ∃ r, d.1 r = d'.1 s ∧ v r = v' s := fun s => by
    have hm : (d'.1 s, v' s) ∈ (mk x₀ d' v').support := ⟨s, rfl, rfl, hr' s⟩
    rw [← h] at hm
    obtain ⟨r, h3, h4, -⟩ := hm
    exact ⟨r, h3, h4⟩
  choose e he using key
  choose e' he' using key'
  have hee' : ∀ s, e (e' s) = s := fun s =>
    d'.injective (((he (e' s)).1).trans (he' s).1)
  have he'e : ∀ r, e' (e r) = r := fun r =>
    d.injective (((he' (e r)).1).trans (he r).1)
  have hkk : k = k' := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ⟨e, e', he'e, hee'⟩
  subst hkk
  have hd : d = d'.comp (⟨e, e', he'e, hee'⟩ : Equiv.Perm (Fin k)) (Equiv.injective _) :=
    Subtype.ext (funext fun r => ((he r).1).symm)
  have hvv : v = v' ∘ (⟨e, e', he'e, hee'⟩ : Equiv.Perm (Fin k)) :=
    funext fun r => ((he r).2).symm
  rw [hd, hvv]
  exact mk_comp_perm d' v' _

/-- The classes of two pairs of cubes and labels are equal exactly when the pairs have the
same cubes with labels other than the base point, with the same labels. -/
theorem mk_eq_mk_iff {j' : ℕ} {c : Config n j} {y : Fin j → X} {c' : Config n j'}
    {y' : Fin j' → X} :
    mk x₀ c y = mk x₀ c' y' ↔
      (∀ r, y r ≠ x₀ → ∃ s, c'.1 s = c.1 r ∧ y' s = y r) ∧
        ∀ s, y' s ≠ x₀ → ∃ r, c.1 r = c'.1 s ∧ y r = y' s := by
  rw [eq_iff_support_eq, Set.ext_iff]
  constructor
  · intro h
    refine ⟨fun r hr => ?_, fun s hs => ?_⟩
    · obtain ⟨s, h1, h2, -⟩ := (h (c.1 r, y r)).1 ⟨r, rfl, rfl, hr⟩
      exact ⟨s, h1, h2⟩
    · obtain ⟨r, h1, h2, -⟩ := (h (c'.1 s, y' s)).2 ⟨s, rfl, rfl, hs⟩
      exact ⟨r, h1, h2⟩
  · rintro ⟨h1, h2⟩ a
    constructor
    · rintro ⟨r, h3, h4, h5⟩
      obtain ⟨s, h6, h7⟩ := h1 r (ne_of_eq_of_ne (show y r = a.2 from h4) h5)
      exact ⟨s, h6.trans h3, h7.trans h4, h5⟩
    · rintro ⟨s, h3, h4, h5⟩
      obtain ⟨r, h6, h7⟩ := h2 s (ne_of_eq_of_ne (show y' s = a.2 from h4) h5)
      exact ⟨r, h6.trans h3, h7.trans h4, h5⟩

end FreeSpace

section Membership

variable [NeZero n] {X : Type*} {x₀ : X} {A : Set X} {j : ℕ}

/-- The class of an admitted pair lies in `Eₙ(X, A)`. -/
theorem mk_mem_carrier (c : Config n j) (y : Fin j → X)
    (h : ∀ r s, s ≠ r → y r ∉ A → Disjoint (c.1 r).shadow (c.1 s).image) :
    FreeSpace.mk x₀ c y ∈ carrier n x₀ A :=
  ⟨j, c, y, rfl, h⟩

/-- When the base point lies in `A`, the class `[c, y]` lies in `Eₙ(X, A)` exactly when the
region to the right of every cube with a label outside `A` is disjoint from the other cubes
whose label is not the base point.  So membership is read off from any representative. -/
theorem mk_mem_carrier_iff (hA : x₀ ∈ A) {c : Config n j} {y : Fin j → X} :
    FreeSpace.mk x₀ c y ∈ carrier n x₀ A ↔
      ∀ r s, s ≠ r → y r ∉ A → y s ≠ x₀ → Disjoint (c.1 r).shadow (c.1 s).image := by
  constructor
  · rintro ⟨j', c', y', h, hE⟩ r s hsr hr hs
    have hr0 : y r ≠ x₀ := fun e => hr (e ▸ hA)
    rw [FreeSpace.mk_eq_mk_iff] at h
    obtain ⟨r', h1, h2⟩ := h.2 r hr0
    obtain ⟨s', h3, h4⟩ := h.2 s hs
    have hne : s' ≠ r' := by
      rintro rfl
      exact hsr (c.injective (h3.symm.trans h1))
    have h5 := hE r' s' hne (h2 ▸ hr)
    rwa [h1, h3] at h5
  · intro h
    obtain ⟨k, f, hf, h1, h2⟩ := FreeSpace.exists_reduced x₀ c y
    rw [← h1]
    exact mk_mem_carrier _ _ fun r s hsr hr =>
      h (f r) (f s) (fun e => hsr (hf e)) hr (h2 s)

end Membership

/-- The coefficients of a little cube depend continuously on the cube. -/
theorem Cube.continuous_val : Continuous fun c : Cube n => c.1 :=
  continuous_subtype_val

/-- The cubes of a tuple depend continuously on the tuple. -/
theorem Config.continuous_val {j : ℕ} : Continuous fun c : Config n j => c.1 :=
  continuous_subtype_val

namespace FreeSpace

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- The class map is continuous on the product `𝒞ₙ(j) × Xʲ` with its compactly generated
topology. -/
theorem continuous_mk_coherentification (j : ℕ) :
    Continuous fun p : 𝐤(Config n j × (Fin j → X)) =>
      mk x₀ ((CompactCoherentification.mk _).symm p).1 ((CompactCoherentification.mk _).symm p).2 :=
  (continuous_coinduced_rng (f := fun p : Σ j, 𝐤(Config n j × (Fin j → X)) =>
    mk x₀ ((CompactCoherentification.mk _).symm p.2).1
      ((CompactCoherentification.mk _).symm p.2).2)).comp continuous_sigmaMk

/-- A subset of `CₙX` is closed exactly when its preimages in the products `𝒞ₙ(j) × Xʲ`, with
their compactly generated topologies, are closed. -/
theorem isClosed_iff {S : Set (FreeSpace n x₀)} :
    IsClosed S ↔ ∀ j, IsClosed ((fun p : 𝐤(Config n j × (Fin j → X)) =>
      mk x₀ ((CompactCoherentification.mk _).symm p).1
        ((CompactCoherentification.mk _).symm p).2) ⁻¹' S) :=
  isClosed_coinduced.trans isClosed_sigma_iff

/-- A map out of `CₙX` is continuous exactly when it is continuous on the products
`𝒞ₙ(j) × Xʲ` with their compactly generated topologies. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {g : FreeSpace n x₀ → Y} :
    Continuous g ↔ ∀ j, Continuous fun p : 𝐤(Config n j × (Fin j → X)) =>
      g (mk x₀ ((CompactCoherentification.mk _).symm p).1
        ((CompactCoherentification.mk _).symm p).2) :=
  continuous_coinduced_dom.trans continuous_sigma_iff

/-- A subset of `CₙX` whose preimages in the products `𝒞ₙ(j) × Xʲ` are closed for the product
topologies is closed. -/
theorem isClosed_of_isClosed_preimage {S : Set (FreeSpace n x₀)}
    (h : ∀ j, IsClosed {p : Config n j × (Fin j → X) | mk x₀ p.1 p.2 ∈ S}) : IsClosed S :=
  isClosed_iff.2 fun j => (h j).preimage CompactCoherentification.continuous_mk_symm

/-- A family of classes `[c t, y t]` whose cubes and labels depend continuously on a parameter
`t` in a compactly coherent space is continuous. -/
theorem continuous_mk_of_compactlyCoherent {T : Type*} [TopologicalSpace T]
    [CompactlyCoherentSpace T] {j : ℕ} {c : T → Config n j} {y : T → Fin j → X}
    (hc : Continuous c) (hy : Continuous y) : Continuous fun t => mk x₀ (c t) (y t) :=
  ((continuous_mk_coherentification j).comp
    (CompactCoherentification.continuous_map_of_continuous (hc.prodMk hy))).comp
    CompactCoherentification.continuous_mk

/-- The map `Cₙf` of a continuous based map `f` is continuous. -/
theorem continuous_map {X' : Type*} [TopologicalSpace X'] {x₀' : X'} {f : X → X'}
    (hf : Continuous f) (h0 : f x₀ = x₀') : Continuous (map (n := n) f h0) := by
  rw [continuous_iff]
  intro j
  have h1 : Continuous fun p : Config n j × (Fin j → X) => (p.1, f ∘ p.2) :=
    continuous_fst.prodMk
      (continuous_pi fun i => hf.comp ((continuous_apply i).comp continuous_snd))
  exact (continuous_mk_coherentification j).comp
    (CompactCoherentification.continuous_map_of_continuous h1)

end FreeSpace

/-- For a closed subset `A` that contains the base point of a space `X` whose points are
closed, `Eₙ(X, A)` is closed in `CₙX`. -/
theorem isClosed_carrier [NeZero n] {X : Type*} [TopologicalSpace X] [T1Space X] {x₀ : X}
    {A : Set X} (hA : IsClosed A) (h0 : x₀ ∈ A) : IsClosed (carrier n x₀ A) := by
  refine FreeSpace.isClosed_of_isClosed_preimage fun j => ?_
  have hset : {p : Config n j × (Fin j → X) | FreeSpace.mk x₀ p.1 p.2 ∈ carrier n x₀ A} =
      ⋂ r, ⋂ s, ⋂ (_ : s ≠ r), ({p | p.2 r ∈ A} ∪ {p | p.2 s = x₀} ∪
        ({p | (p.1.1 s).1.1 0 + (p.1.1 s).1.2 0 ≤ (p.1.1 r).1.2 0} ∪
          ⋃ i, ⋃ (_ : i ≠ 0), ({p | (p.1.1 r).1.1 i + (p.1.1 r).1.2 i ≤ (p.1.1 s).1.2 i} ∪
            {p | (p.1.1 s).1.1 i + (p.1.1 s).1.2 i ≤ (p.1.1 r).1.2 i}))) := by
    ext p
    simp only [Set.mem_ofPred_eq, mk_mem_carrier_iff h0, Set.mem_iInter, Set.mem_union,
      Set.mem_iUnion, Cube.disjoint_shadow_image_iff, exists_prop]
    constructor
    · intro h r s hsr
      by_cases h1 : p.2 r ∈ A
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : p.2 s = x₀
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (h r s hsr h1 h2)
    · intro h r s hsr h1 h2
      rcases h r s hsr with (h3 | h3) | h3
      · exact absurd h3 h1
      · exact absurd h3 h2
      · exact h3
  rw [hset]
  have hscale : ∀ (t : Fin j) (i : Fin n),
      Continuous fun p : Config n j × (Fin j → X) => (p.1.1 t).1.1 i := fun t i =>
    (continuous_apply i).comp (continuous_fst.comp (Cube.continuous_val.comp
      ((continuous_apply t).comp (Config.continuous_val.comp continuous_fst))))
  have hshift : ∀ (t : Fin j) (i : Fin n),
      Continuous fun p : Config n j × (Fin j → X) => (p.1.1 t).1.2 i := fun t i =>
    (continuous_apply i).comp (continuous_snd.comp (Cube.continuous_val.comp
      ((continuous_apply t).comp (Config.continuous_val.comp continuous_fst))))
  refine isClosed_iInter fun r => isClosed_iInter fun s => isClosed_iInter fun _ =>
    ((hA.preimage ((continuous_apply r).comp continuous_snd)).union
      (isClosed_singleton.preimage ((continuous_apply s).comp continuous_snd))).union
      ((isClosed_le ((hscale s 0).add (hshift s 0)) (hshift r 0)).union
        (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
          (isClosed_le ((hscale r i).add (hshift r i)) (hshift s i)).union
            (isClosed_le ((hscale s i).add (hshift s i)) (hshift r i))))

end RelLittleCubes
