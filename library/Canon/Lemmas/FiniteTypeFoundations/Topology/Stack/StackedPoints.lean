/-
The tubes of two stacked cubes are disjoint.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StackedSeam

/-!
# The tubes of a stack are disjoint

The tubes of a tangle form one injective family, and the points of the tubes of a stack are
points of the tubes of the two tangles in the two halves, in a way that loses nothing.

## Main results

* `FiniteTypeFoundations.AreTubesOf.injOn_points`: the tubes of one tangle.
* `FiniteTypeFoundations.injOn_stackPoints`: those of the stack.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- The parameters of the points of closed tubes of radius two, each point once. -/
def tubeParams {X Y : Type*} : Set ((X ⊕ Y) × ℝ × ℂ) :=
  {p | ‖p.2.2‖ ≤ 2 ∧ Sum.elim (fun _ : X => p.2.1 ∈ Icc (0 : ℝ) 1)
    (fun _ : Y => p.2.1 ∈ Ico (0 : ℝ) 1) p.1}

/-- The point of a family of tubes at a parameter. -/
def familyPoint {X Y : Type*} (K : X → ℝ × ℂ → Space) (J : Y → ℝ × ℂ → Space)
    (p : (X ⊕ Y) × ℝ × ℂ) : Space :=
  Sum.elim K J p.1 p.2

variable {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}

/-- **The tubes of a tangle are one injective family.** -/
theorem AreTubesOf.injOn_points (h : AreTubesOf S K J) : InjOn (familyPoint K J) tubeParams := by
  obtain ⟨-, -, -, -, -, hK, hJ, hKJ⟩ := h
  rintro ⟨x | x, t, w⟩ ⟨hw, ht⟩ ⟨y | y, s, v⟩ ⟨hv, hs⟩ he
  · obtain ⟨rfl, rfl, rfl⟩ : x = y ∧ t = s ∧ w = v := by
      simpa [Prod.ext_iff] using hK (x₁ := (x, t, w)) ⟨ht, hw⟩ (x₂ := (y, s, v)) ⟨hs, hv⟩ he
    rfl
  · exact absurd he (hKJ x y t w s v ht hw hv)
  · exact absurd he.symm (hKJ y x s v t w hs hv hw)
  · obtain ⟨rfl, rfl, rfl⟩ : x = y ∧ t = s ∧ w = v := by
      simpa [Prod.ext_iff] using hJ (x₁ := (x, t, w)) ⟨ht, hw⟩ (x₂ := (y, s, v)) ⟨hs, hv⟩ he
    rfl

/-- The points of the closed tubes lie in the cube; the ends of the arcs alone reach the faces. -/
theorem AreTubesOf.point_mem (h : AreTubesOf S K J) {p : (ArcIndex g f ⊕ Fin k) × ℝ × ℂ}
    (hp : p ∈ tubeParams) :
    |familyPoint K J p 0| < 1 ∧ |familyPoint K J p 1| < 1 ∧
      (|familyPoint K J p 2| < 1 ∨ ∃ a, p.1 = .inl a ∧ (p.2.1 = 0 ∨ p.2.1 = 1) ∧
        familyPoint K J p 2 = faceHeight (ArcIndex.isTop a)) := by
  obtain ⟨-, -, hend, hK, hJ, -, -, -⟩ := h
  obtain ⟨x | x, t, w⟩ := p <;> obtain ⟨hw, ht⟩ := hp <;> simp only [Sum.elim_inl, Sum.elim_inr,
    familyPoint] at ht ⊢
  · have ends : ∀ b : Bool, (t = if b then 1 else 0) → |K x (t, w) 0| < 1 ∧ |K x (t, w) 1| < 1 ∧
        K x (t, w) 2 = faceHeight (ArcIndex.isTop x) := by
      intro b hb
      have e : K x (t, w) = (endPoint x b w : Space) := by
        subst hb
        cases b
        exacts [(hend x w hw).1, (hend x w hw).2]
      simpa only [e] using abs_endPoint_lt x b hw
    rcases eq_or_ne t 0 with h0 | h0
    · obtain ⟨e0, e1, e2⟩ := ends false h0
      exact ⟨e0, e1, .inr ⟨x, rfl, .inl h0, e2⟩⟩
    · rcases eq_or_ne t 1 with h1 | h1
      · obtain ⟨e0, e1, e2⟩ := ends true h1
        exact ⟨e0, e1, .inr ⟨x, rfl, .inr h1, e2⟩⟩
      · obtain ⟨e0, e1, e2⟩ := hK x t ⟨ht.1.lt_of_ne h0.symm, ht.2.lt_of_ne h1⟩ w hw
        exact ⟨e0, e1, .inl e2⟩
  · obtain ⟨e0, e1, e2⟩ := (hJ x t w hw).1
    exact ⟨e0, e1, .inl e2⟩

variable {h l : ℕ}

/-- The components of a stack: its arcs, the circles formed at the seam, those of the two
tangles. -/
abbrev StackIndex (h g f l k : ℕ) : Type :=
  ArcIndex h f ⊕ (Fin g ⊕ (Fin l ⊕ Fin k))

/-- The tubes of a stack. -/
def stackTubes (KA : ArcIndex h g → ℝ × ℂ → Space) (JA : Fin l → ℝ × ℂ → Space)
    (KB : ArcIndex g f → ℝ × ℂ → Space) (JB : Fin k → ℝ × ℂ → Space) :
    StackIndex h g f l k → ℝ × ℂ → Space :=
  Sum.elim (Sum.elim (fun i => upperHalf ∘ KA (.inl i)) fun i => lowerHalf ∘ KB (.inr i))
    (Sum.elim (fun j => periodicGlue (upperHalf ∘ KA (.inr j)) (lowerHalf ∘ KB (.inl j)))
      (Sum.elim (fun j => upperHalf ∘ JA j) fun j => lowerHalf ∘ JB j))

/-- Where a point of the stack comes from. -/
def stackSource : StackIndex h g f l k × ℝ × ℂ →
    ((ArcIndex h g ⊕ Fin l) × ℝ × ℂ) ⊕ ((ArcIndex g f ⊕ Fin k) × ℝ × ℂ)
  | (.inl (.inl i), s, w) => .inl (.inl (.inl i), s, w)
  | (.inl (.inr i), s, w) => .inr (.inl (.inr i), s, w)
  | (.inr (.inl j), s, w) =>
    if s ≤ 1 / 2 then .inl (.inl (.inr j), 2 * s, w) else .inr (.inl (.inl j), 2 * s - 1, w)
  | (.inr (.inr (.inl j)), s, w) => .inl (.inr j, s, w)
  | (.inr (.inr (.inr j)), s, w) => .inr (.inr j, s, w)

/-- The sources taken: on the lower side no point of the seam. -/
def sourceParams (h g f l k : ℕ) :
    Set (((ArcIndex h g ⊕ Fin l) × ℝ × ℂ) ⊕ ((ArcIndex g f ⊕ Fin k) × ℝ × ℂ)) :=
  {q | Sum.elim (fun p => p ∈ tubeParams)
    (fun p => p ∈ tubeParams ∧ ∀ j, p.1 = .inl (.inl j) → p.2.1 ∈ Ioo (0 : ℝ) 1) q}

theorem mapsTo_stackSource :
    MapsTo stackSource (tubeParams (X := ArcIndex h f) (Y := Fin g ⊕ (Fin l ⊕ Fin k)))
      (sourceParams h g f l k) := by
  rintro ⟨(i | i) | j | j | j, s, w⟩ ⟨hw, hs⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, stackSource] at hs ⊢
  · exact ⟨hw, hs⟩
  · exact ⟨⟨hw, hs⟩, fun j e => by simp at e⟩
  · split_ifs with h2
    · exact ⟨hw, ⟨by linarith [hs.1], by linarith⟩⟩
    · have h3 : 2 * s - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [not_le.1 h2], by linarith [hs.2]⟩
      exact ⟨⟨hw, Ioo_subset_Icc_self h3⟩, fun _ _ => h3⟩
  · exact ⟨hw, hs⟩
  · exact ⟨⟨hw, hs⟩, fun j e => by simp at e⟩

theorem injOn_stackSource :
    InjOn stackSource (tubeParams (X := ArcIndex h f) (Y := Fin g ⊕ (Fin l ⊕ Fin k))) := by
  rintro ⟨(i | i) | j | j | j, s, w⟩ - ⟨(i' | i') | j' | j' | j', s', w'⟩ - he <;>
    simp only [stackSource] at he <;> (try split_ifs at he) <;>
    simp_all [Prod.ext_iff]

variable {SA : FramedTangleB (h + g) l} {SB : FramedTangleB (g + f) k}
  {KA : ArcIndex h g → ℝ × ℂ → Space} {JA : Fin l → ℝ × ℂ → Space}
  {KB : ArcIndex g f → ℝ × ℂ → Space} {JB : Fin k → ℝ × ℂ → Space}

/-- A point of the stack is the point of its source in its half. -/
theorem stackTubes_eq_source {p : StackIndex h g f l k × ℝ × ℂ} (hp : p ∈ tubeParams) :
    familyPoint (fun x => stackTubes KA JA KB JB (.inl x))
        (fun x => stackTubes KA JA KB JB (.inr x)) p =
      Sum.elim (upperHalf ∘ familyPoint KA JA) (lowerHalf ∘ familyPoint KB JB) (stackSource p) := by
  obtain ⟨(i | i) | j | j | j, s, w⟩ := p <;>
    simp [familyPoint, stackSource, stackTubes]
  have hf : Int.fract s = s := Int.fract_eq_self.2 hp.2
  simp only [periodicGlue, hf, Function.comp_apply]
  norm_num
  split_ifs <;> rfl

/-- The lower side does not reach the seam. -/
theorem lowerPoint_lt (hB : AreTubesOf SB KB JB) {p : (ArcIndex g f ⊕ Fin k) × ℝ × ℂ}
    (hp : p ∈ tubeParams) (hp' : ∀ j, p.1 = .inl (.inl j) → p.2.1 ∈ Ioo (0 : ℝ) 1) :
    familyPoint KB JB p 2 < 1 := by
  obtain ⟨-, -, h2 | ⟨a, ha, he, hz⟩⟩ := hB.point_mem hp
  · exact (abs_lt.1 h2).2
  · rcases a with j | j
    · obtain ⟨h0, h1⟩ := hp' j ha
      rcases he with he | he <;> linarith
    · simp [hz, ArcIndex.isTop, faceHeight]

/-- **The tubes of a stack are disjoint.** -/
theorem injOn_stackPoints (hA : AreTubesOf SA KA JA) (hB : AreTubesOf SB KB JB) :
    InjOn (familyPoint (fun x => stackTubes KA JA KB JB (.inl x))
      (fun x => stackTubes KA JA KB JB (.inr x))) tubeParams := by
  intro p hp q hq he
  rw [stackTubes_eq_source hp, stackTubes_eq_source hq] at he
  refine injOn_stackSource hp hq ?_
  have hge : ∀ x ∈ tubeParams, -1 ≤ familyPoint KA JA x 2 := fun x hx => by
    obtain ⟨-, -, h2 | ⟨a, -, -, hz⟩⟩ := hA.point_mem hx
    · exact (abs_lt.1 h2).1.le
    · rw [hz]
      unfold faceHeight
      split_ifs <;> norm_num
  have hP := mapsTo_stackSource hp
  have hQ := mapsTo_stackSource hq
  rcases ha : stackSource p with a | a <;> rcases hb : stackSource q with b | b <;>
    rw [ha] at hP he <;> rw [hb] at hQ he <;>
    simp only [sourceParams, mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      at hP hQ he
  · rw [hA.injOn_points hP hQ (upperHalf_injective he)]
  · exact absurd he (upperHalf_ne_lowerHalf (hge a hP) (lowerPoint_lt hB hQ.1 hQ.2))
  · exact absurd he.symm (upperHalf_ne_lowerHalf (hge b hQ) (lowerPoint_lt hB hP.1 hP.2))
  · rw [hB.injOn_points hP.1 hQ.1 (lowerHalf_injective he)]

/-- **Off the outer ends the tubes of a stack lie in the open cube.** -/
theorem stackPoint_mem_openCube (hA : AreTubesOf SA KA JA) (hB : AreTubesOf SB KB JB)
    {p : StackIndex h g f l k × ℝ × ℂ} (hp : p ∈ tubeParams)
    (hp' : ∀ a, p.1 = .inl a → p.2.1 ∈ Ioo (0 : ℝ) 1) :
    familyPoint (fun x => stackTubes KA JA KB JB (.inl x))
      (fun x => stackTubes KA JA KB JB (.inr x)) p ∈ openCube := by
  have hP := mapsTo_stackSource hp
  rw [stackTubes_eq_source hp]
  rcases hs : stackSource p with a | a <;> rw [hs] at hP <;>
    simp only [sourceParams, mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      upperHalf_eq_halfMap, lowerHalf_eq_halfMap] at hP ⊢
  · obtain ⟨h0, h1, h2 | ⟨b, hb, he, hz⟩⟩ := hA.point_mem hP
    · exact halfMap_mem_openCube (by norm_num) h0 h1 (.inl h2)
    · refine halfMap_mem_openCube (by norm_num) h0 h1 (.inr ?_)
      rcases b with j | j
      · obtain ⟨(i | i) | i | i | i, s, w⟩ := p <;> simp only [stackSource] at hs
        · obtain ⟨h3, h4⟩ := hp' _ rfl
          obtain rfl : (.inl (.inl i), s, w) = a := by simpa using hs
          rcases he with he | he <;> simp at he <;> linarith
        · simp at hs
        · split_ifs at hs
          simp at hs
          subst hs
          simp at hb
        · obtain rfl : (.inr i, s, w) = a := by simpa using hs
          simp at hb
        · simp at hs
      · simp [hz, ArcIndex.isTop, faceHeight]
  · obtain ⟨h0, h1, h2 | ⟨b, hb, he, hz⟩⟩ := hB.point_mem hP.1
    · exact halfMap_mem_openCube (by norm_num) h0 h1 (.inl h2)
    · rcases b with j | j
      · obtain ⟨h3, h4⟩ := hP.2 j hb
        rcases he with he | he <;> linarith
      · obtain ⟨(i | i) | i | i | i, s, w⟩ := p <;> simp only [stackSource] at hs
        · simp at hs
        · obtain ⟨h3, h4⟩ := hp' _ rfl
          obtain rfl : (.inl (.inr i), s, w) = a := by simpa using hs
          rcases he with he | he <;> simp at he <;> linarith
        · split_ifs at hs
          simp at hs
          subst hs
          simp at hb
        · simp at hs
        · obtain rfl : (.inr i, s, w) = a := by simpa using hs
          simp at hb

end FiniteTypeFoundations

end
