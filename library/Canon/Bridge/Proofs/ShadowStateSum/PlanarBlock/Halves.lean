/-
The exterior of a set lying over the plane as two balls glued along the plane.
-/
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Plane
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.ArchWindow
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Star

/-!
# Two balls round a thickened figure of the plane

An open set of space that meets each vertical line in an interval, with continuous ends, leaves
of the sphere two closed half spheres sheared along the verticals.  So a space made of two balls,
each carried onto a half of the sphere so that they meet over the points of the plane outside the
figure, is carried onto the complement of that set.

## Main definitions

* `Canon.CraneYetter.halfSphere`: the closed half of the sphere above or below the plane.
* `Canon.CraneYetter.betweenGraphs`: the points strictly between two graphs over the plane.

## Main results

* `Canon.CraneYetter.exists_picture_compl_betweenGraphs`: the picture from the two halves.
-/

open Set Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The closed upper half of the sphere, or the lower one. -/
def halfSphere (up : Bool) : Set SphereThree := {q | 0 ≤ sideSign up * q.1 2}

/-- The points of space that lie strictly between two graphs over the plane. -/
def betweenGraphs (g₁ g₂ : ℝ × ℝ → ℝ) : Set E :=
  {p | g₁ (groundPoint p) < p 2 ∧ p 2 < g₂ (groundPoint p)}

/-- The motion of space along the verticals by a continuous function of the point below. -/
def verticalShear {g : ℝ × ℝ → ℝ} (hg : Continuous g) : E ≃ₜ E where
  toFun p := !₂[p 0, p 1, p 2 + g (p 0, p 1)]
  invFun p := !₂[p 0, p 1, p 2 - g (p 0, p 1)]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

@[simp]
theorem groundPoint_verticalShear {g : ℝ × ℝ → ℝ} (hg : Continuous g) (p : E) :
    groundPoint (verticalShear hg p) = groundPoint p := by
  simp [groundPoint, verticalShear]

@[simp]
theorem verticalShear_apply_two {g : ℝ × ℝ → ℝ} (hg : Continuous g) (p : E) :
    verticalShear hg p 2 = p 2 + g (groundPoint p) := by
  simp [groundPoint, verticalShear]

theorem toSphereThree_mem_halfSphere {up : Bool} {p : E} :
    toSphereThree p ∈ halfSphere up ↔ 0 ≤ sideSign up * p 2 := by
  have h := sqLength_add_one_pos p
  have e : sideSign up * (toSphereThree p).1 2 = sideSign up * p 2 * (2 / (sqLength p + 1)) := by
    simp [toSphereThree, SphereThree.mk']
    ring
  show 0 ≤ sideSign up * (toSphereThree p).1 2 ↔ _
  rw [e]
  exact mul_nonneg_iff_of_pos_right (by positivity)

theorem northPole_mem_halfSphere (up : Bool) : SphereThree.northPole ∈ halfSphere up := by
  simp [halfSphere, SphereThree.northPole, SphereThree.mk']

/-- A point of the sphere is the pole or comes from space. -/
theorem eq_northPole_or_exists (q : SphereThree) :
    q = SphereThree.northPole ∨ ∃ p, toSphereThree p = q :=
  (eq_or_ne q SphereThree.northPole).imp id fun h =>
    (by rw [range_toSphereThree]; exact h : q ∈ range toSphereThree)

/-- **The picture from two halves.** Let two closed sets `Q true`, `Q false` be carried onto the
halves of the sphere so that their common points are exactly those over the pole or over points
of the plane where the two graphs agree, carried alike.  Then their union is carried onto the
complement of what lies between the graphs, each set by its map followed by the shear to its
graph. -/
theorem exists_picture_compl_betweenGraphs {Y : Type*} [TopologicalSpace Y] {g : Bool → ℝ × ℝ → ℝ}
    (hg : ∀ b, Continuous (g b)) (hle : ∀ x, g false x ≤ g true x) {Q : Bool → Set Y}
    (hQ : ∀ b, IsClosed (Q b)) {φ : Bool → Y → SphereThree}
    (hφ : ∀ b, ContinuousOn (φ b) (Q b)) (hbij : ∀ b, BijOn (φ b) (Q b) (halfSphere b))
    (hmeet : ∀ b, ∀ y ∈ Q b, (y ∈ Q (!b) ↔ φ b y = SphereThree.northPole ∨
      ∃ p : E, p 2 = 0 ∧ g false (groundPoint p) = g true (groundPoint p) ∧
        φ b y = toSphereThree p))
    (hagree : ∀ y ∈ Q true ∩ Q false, φ true y = φ false y) :
    ∃ (F : Y → SphereThree) (S : Bool → SphereThree ≃ₜ SphereThree),
      ContinuousOn F (Q true ∪ Q false) ∧ InjOn F (Q true ∪ Q false) ∧
      F '' (Q true ∪ Q false) = (toSphereThree '' betweenGraphs (g false) (g true))ᶜ ∧
      (∀ b, ∀ y ∈ Q b, F y = S b (φ b y)) ∧ (∀ b, S b SphereThree.northPole = SphereThree.northPole) ∧
      ∀ b p, S b (toSphereThree p) = toSphereThree (verticalShear (hg b) p) := by
  classical
  choose S hS using fun b => exists_sphereHomeomorph (verticalShear (hg b))
  have hSn : ∀ b, S b SphereThree.northPole = SphereThree.northPole := fun b => by
    by_contra h
    obtain ⟨p, hp⟩ := (eq_northPole_or_exists _).resolve_left h
    obtain ⟨p', rfl⟩ := (verticalShear (hg b)).surjective p
    rw [← hS] at hp
    exact toSphereThree_ne_northPole p' ((S b).injective hp)
  have hmem : ∀ b, ∀ y ∈ Q b, φ b y ∈ halfSphere b := fun b y hy => (hbij b).mapsTo hy
  have same : ∀ y ∈ Q true ∩ Q false, S true (φ true y) = S false (φ false y) := by
    rintro y ⟨ht, hf⟩
    rcases (hmeet true y ht).1 hf with h | ⟨p, -, hp, h⟩
    · rw [← hagree y ⟨ht, hf⟩, h, hSn, hSn]
    · rw [← hagree y ⟨ht, hf⟩, h, hS, hS]
      refine congrArg _ ?_
      ext i
      fin_cases i <;> simp [verticalShear, groundPoint] at hp ⊢
      linarith
  refine ⟨fun y => if y ∈ Q true then S true (φ true y) else S false (φ false y), S, ?_, ?_, ?_,
    ?_, hSn, hS⟩
  · refine ContinuousOn.union_of_isClosed ?_ ?_ (hQ true) (hQ false)
    · exact ((S true).continuous.comp_continuousOn (hφ true)).congr fun y hy => by simp [hy]
    · refine ((S false).continuous.comp_continuousOn (hφ false)).congr fun y hy => ?_
      by_cases ht : y ∈ Q true
      · simp [ht, same y ⟨ht, hy⟩]
      · simp [ht]
  · intro y hy y' hy' e
    have key : ∀ a ∈ Q true, ∀ c ∈ Q false, S true (φ true a) = S false (φ false c) →
        a = c := by
      intro a ha c hc e
      have hcommon : a ∈ Q false := by
        refine (hmeet true a ha).2 ?_
        rcases eq_northPole_or_exists (φ true a) with h | ⟨p, hp⟩
        · exact .inl h
        obtain ⟨q, hq⟩ : ∃ q, toSphereThree q = φ false c :=
          (eq_northPole_or_exists _).resolve_left fun h => by
            rw [h, hSn, ← hp, hS] at e
            exact toSphereThree_ne_northPole _ e
        rw [← hp, ← hq, hS, hS] at e
        have e' := toSphereThree_injective e
        have e₀ := congrArg groundPoint e'
        rw [groundPoint_verticalShear, groundPoint_verticalShear] at e₀
        have e₂ := congrArg (fun v : E => v 2) e'
        simp only [verticalShear_apply_two, e₀] at e₂
        have hp2 := toSphereThree_mem_halfSphere.1 (hp ▸ hmem true a ha)
        have hq2 := toSphereThree_mem_halfSphere.1 (hq ▸ hmem false c hc)
        simp only [sideSign, cond_true, cond_false, one_mul, neg_mul, Left.nonneg_neg_iff]
          at hp2 hq2
        have := hle (groundPoint q)
        refine .inr ⟨p, by linarith, ?_, hp.symm⟩
        rw [e₀]
        linarith
      refine (hbij false).injOn hcommon hc ((S false).injective ?_)
      rw [← same a ⟨ha, hcommon⟩, e]
    by_cases h : y ∈ Q true <;> by_cases h' : y' ∈ Q true
    · simp only [h, h', if_true] at e
      exact (hbij true).injOn h h' ((S true).injective e)
    · simp only [h, h', if_true, if_false] at e
      exact key y h y' (hy'.resolve_left h') e
    · simp only [h, h', if_true, if_false] at e
      exact (key y' h' y (hy.resolve_left h) e.symm).symm
    · simp only [h, h', if_false] at e
      exact (hbij false).injOn (hy.resolve_left h) (hy'.resolve_left h') ((S false).injective e)
  · refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨y, hy, rfl⟩ ⟨p, ⟨h₁, h₂⟩, e⟩
      have core : ∀ b, y ∈ Q b → toSphereThree p ≠ S b (φ b y) := fun b hb e => by
        obtain ⟨p', hp'⟩ : ∃ p', toSphereThree p' = φ b y :=
          (eq_northPole_or_exists _).resolve_left fun h => by
            rw [h, hSn] at e
            exact toSphereThree_ne_northPole _ e
        rw [← hp', hS] at e
        obtain rfl := toSphereThree_injective e
        have := toSphereThree_mem_halfSphere.1 (hp' ▸ hmem b y hb)
        rw [groundPoint_verticalShear, verticalShear_apply_two] at h₁ h₂
        cases b <;> simp only [sideSign, cond_true, cond_false] at this <;> linarith
      by_cases ht : y ∈ Q true
      · exact core true ht (e.trans (if_pos ht))
      · exact core false (hy.resolve_left ht) (e.trans (if_neg ht))
    · have lift : ∀ b x, x ∈ halfSphere b → S b x = q →
          q ∈ (fun y => if y ∈ Q true then S true (φ true y) else S false (φ false y)) ''
            (Q true ∪ Q false) := by
        intro b x hx e
        obtain ⟨y, hy, rfl⟩ := (hbij b).surjOn hx
        refine ⟨y, by cases b; exacts [.inr hy, .inl hy], ?_⟩
        cases b
        · by_cases ht : y ∈ Q true
          · simp [ht, same y ⟨ht, hy⟩, e]
          · simp [ht, e]
        · simp [hy, e]
      rcases eq_northPole_or_exists q with rfl | ⟨p, rfl⟩
      · exact lift true _ (northPole_mem_halfSphere true) (hSn true)
      · obtain ⟨b, hb⟩ : ∃ b, 0 ≤ sideSign b * (p 2 - g b (groundPoint p)) := by
          by_cases h : g true (groundPoint p) ≤ p 2
          · exact ⟨true, by simp [sideSign]; linarith⟩
          · refine ⟨false, ?_⟩
            have : ¬g false (groundPoint p) < p 2 := fun h' =>
              hq ⟨p, ⟨h', not_le.1 h⟩, rfl⟩
            simp [sideSign]
            linarith
        obtain ⟨p', rfl⟩ := (verticalShear (hg b)).surjective p
        refine lift b (toSphereThree p') (toSphereThree_mem_halfSphere.2 ?_) (hS b p')
        simpa using hb
  · intro b y hy
    cases b
    · by_cases ht : y ∈ Q true
      · simp [ht, same y ⟨ht, hy⟩]
      · simp [ht]
    · simp [hy]

end Canon.CraneYetter

end
