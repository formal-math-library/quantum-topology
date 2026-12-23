/-
Properties of the deframing operator on the space of chord diagrams.
-/
import Canon.ChordDiagram.Deframing
import Canon.ChordDiagram.Algebra
import Canon.Lemmas.ChordDiagram.Deframe
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Degree

/-!
# The deframing operator is a projector

The deframing operator `p` on the space of chord diagrams and the map `p̄` it induces on the space
of unframed chord diagrams satisfy: `p̄` is a section of the projection onto unframed chord
diagrams, `p` is `p̄` after the projection, `p` is a projector whose kernel is the kernel of the
projection, and both respect the degree.

The deframing operator respects connected sums (`ChordDiagram.deframe_connectedSum`), so that on
one circle it is a homomorphism of algebras (`ChordDiagram.deframe_mul`), and on one circle it is
given by the formula of the source, `p(D) = ∑ (-Θ) ^ (n - |J|) · D_J`
(`ChordDiagram.deframe_of_mk_eq_sum_pow_mul`).

The file ends with the projection `ChordDiagram.Space.Completed.toReduced` of the completed space
of chord diagrams onto the completed space of unframed chord diagrams, which respects connected
sums, products and inverses, and with rules for iterated connected sums along all the circles.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ} (R : Type*) [CommRing R]

/-- The deframing operator sends the class of a diagram to the deframing of the diagram. -/
theorem deframe_of (D : OnCircles k) :
    deframe R k (Space.of R D) = OnCircles.isolateSum (-1 : R) D := by
  have h : deframe R k (Space.of R D)
      = Finsupp.linearCombination R (OnCircles.isolateSum (-1 : R)) (single D (1 : R)) :=
    LinearMap.liftQOrZero_mk (OnCircles.fourTerm_le_ker_isolateSum _) _
  rw [h, Finsupp.linearCombination_single, one_smul]

/-- The map induced by the deframing operator sends the class of a diagram to the deframing of the
diagram. -/
theorem unframedSection_of (D : OnCircles k) :
    unframedSection R k (ReducedSpace.of R D) = OnCircles.isolateSum (-1 : R) D := by
  have h : unframedSection R k (ReducedSpace.of R D)
      = Finsupp.linearCombination R (OnCircles.isolateSum (-1 : R)) (single D (1 : R)) :=
    LinearMap.liftQOrZero_mk (sup_le (OnCircles.fourTerm_le_ker_isolateSum _)
      (OnCircles.oneTerm_le_ker_isolateSum_neg_one R)) _
  rw [h, Finsupp.linearCombination_single, one_smul]

/-- The deframing operator is the projection onto unframed chord diagrams followed by the map it
induces there. -/
theorem unframedSection_comp_toReduced :
    (unframedSection R k).comp (Space.toReduced R k) = deframe R k :=
  Space.hom_ext fun D => by
    rw [LinearMap.comp_apply, Space.toReduced_of, unframedSection_of, deframe_of]

/-- The deframing operator is the projection onto unframed chord diagrams followed by the map it
induces there. -/
theorem unframedSection_toReduced (x : Space R k) :
    unframedSection R k (Space.toReduced R k x) = deframe R k x :=
  LinearMap.congr_fun (unframedSection_comp_toReduced R) x

/-- The map induced by the deframing operator is a section of the projection onto unframed chord
diagrams. -/
theorem toReduced_comp_unframedSection :
    (Space.toReduced R k).comp (unframedSection R k) = LinearMap.id :=
  ReducedSpace.hom_ext fun D => by
    rw [LinearMap.comp_apply, unframedSection_of, OnCircles.toReduced_isolateSum,
      LinearMap.id_apply]

/-- The map induced by the deframing operator is a section of the projection onto unframed chord
diagrams. -/
theorem toReduced_unframedSection (y : ReducedSpace R k) :
    Space.toReduced R k (unframedSection R k y) = y :=
  LinearMap.congr_fun (toReduced_comp_unframedSection R) y

/-- The map induced by the deframing operator on unframed chord diagrams is injective. -/
theorem unframedSection_injective : Function.Injective (unframedSection R k) :=
  Function.LeftInverse.injective (toReduced_unframedSection R)

/-- Deframing does not change the class modulo the one-term relations. -/
theorem toReduced_deframe (x : Space R k) :
    Space.toReduced R k (deframe R k x) = Space.toReduced R k x := by
  rw [← unframedSection_toReduced, toReduced_unframedSection]

/-- The deframing operator is a projector. -/
theorem deframe_deframe (x : Space R k) : deframe R k (deframe R k x) = deframe R k x := by
  rw [← unframedSection_toReduced R (deframe R k x), toReduced_deframe, unframedSection_toReduced]

/-- The kernel of the deframing operator is the kernel of the projection onto unframed chord
diagrams: the classes of the combinations of diagrams with an isolated chord. -/
theorem ker_deframe : LinearMap.ker (deframe R k) = LinearMap.ker (Space.toReduced R k) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    rw [← toReduced_deframe, h, map_zero]
  · intro h
    rw [← unframedSection_toReduced, h, map_zero]

/-- The deframing operator vanishes on the class of a diagram with an isolated chord. -/
theorem deframe_of_eq_zero {D : OnCircles k} (h : D.HasIsolatedChord) :
    deframe R k (Space.of R D) = 0 := by
  rw [deframe_of, OnCircles.isolateSum_neg_one_eq_zero_of_hasIsolatedChord R h]

/-- The deframing operator respects the degree. -/
theorem deframe_mem_degree {n : ℕ} {x : Space R k} (hx : x ∈ Space.degree R k n) :
    deframe R k x ∈ Space.degree R k n := by
  unfold Space.degree at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    rw [deframe_of, ← (hD : D.order = n)]
    exact OnCircles.isolateSum_mem_degree _ D
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

/-- The map induced by the deframing operator on unframed chord diagrams respects the degree. -/
theorem unframedSection_mem_degree {n : ℕ} {y : ReducedSpace R k}
    (hy : y ∈ ReducedSpace.degree R k n) : unframedSection R k y ∈ Space.degree R k n := by
  unfold ReducedSpace.degree at hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨D, hD, rfl⟩
    rw [unframedSection_of, ← (hD : D.order = n)]
    exact OnCircles.isolateSum_mem_degree _ D
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

/-- The diagram `Θ` with one chord on a circle has one chord. -/
theorem OnCircles.order_theta : (OnCircles.mk ![[0, 0]] (by decide) : OnCircles 1).order = 1 := by
  decide

/-- The `d`-th power of the class of the diagram `Θ` with one chord is homogeneous of
degree `d`. -/
theorem Space.theta_pow_mem_degree (d : ℕ) :
    Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ^ d ∈ Space.degree R 1 d := by
  have h := SetLike.pow_mem_graded d
    (Space.of_mem_degree R (OnCircles.mk ![[0, 0]] (by decide) : OnCircles 1))
  rwa [OnCircles.order_theta, smul_eq_mul, mul_one] at h

/-- The deframing of a diagram none of whose chords has both feet on one circle is the diagram
itself. -/
theorem OnCircles.isolateSum_mk_of_selfLetters_eq_empty {w : Fin k → List ℕ} (hw : IsCode w)
    (h : selfLetters w = ∅) :
    OnCircles.isolateSum (-1 : R) (OnCircles.mk w hw) = Space.of R (OnCircles.mk w hw) := by
  rw [OnCircles.isolateSum_mk, h, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    pow_zero, one_smul, isolate_empty, Space.ofWords_of_isCode]

/-- The map induced by the deframing operator sends the class of the diagram without chords to
the class of the diagram without chords. -/
theorem unframedSection_of_empty :
    unframedSection R k (ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty))
      = Space.of R (OnCircles.mk (fun _ => []) isCode_empty) := by
  rw [unframedSection_of, OnCircles.isolateSum_mk_of_selfLetters_eq_empty]
  ext a
  simp [selfLetters]

/-- The map induced by the deframing operator sends the unit of the algebra of unframed chord
diagrams to the unit of the algebra of chord diagrams. -/
theorem unframedSection_one : unframedSection R 1 1 = 1 :=
  unframedSection_of_empty R

/-- The projection onto unframed chord diagrams sends the unit to the unit. -/
theorem Space.toReduced_one : Space.toReduced R 1 (1 : Space R 1) = 1 :=
  Space.toReduced_of R _

/-- The projection onto unframed chord diagrams is multiplicative. -/
theorem Space.toReduced_mul (a b : Space R 1) :
    Space.toReduced R 1 (a * b) = Space.toReduced R 1 a * Space.toReduced R 1 b :=
  Space.toReduced_connectedSum 0 a b

/-- The diagram `Θ` with one chord on a circle has an isolated chord. -/
theorem OnCircles.hasIsolatedChord_theta :
    (OnCircles.mk ![[0, 0]] (by decide) : OnCircles 1).HasIsolatedChord := by
  decide

/-- The class of the diagram `Θ` with one chord vanishes among unframed chord diagrams. -/
theorem Space.toReduced_theta :
    Space.toReduced R 1 (Space.of R (OnCircles.mk ![[0, 0]] (by decide))) = 0 := by
  rw [Space.toReduced_of]
  exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R OnCircles.hasIsolatedChord_theta

/-- The positive powers of the class of the diagram `Θ` with one chord vanish among unframed chord
diagrams. -/
theorem Space.toReduced_theta_pow {d : ℕ} (hd : d ≠ 0) :
    Space.toReduced R 1 (Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ^ d) = 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [pow_succ, Space.toReduced_mul, Space.toReduced_theta, mul_zero]

/-! ### Connected sums, and the formula on one circle -/

/-- The word of the `i`-th circle of a spliced code. -/
theorem sumWords_self (i : Fin k) (u : Fin 1 → List ℕ) (w : Fin k → List ℕ) :
    sumWords i u w i = (u 0).map (fun a => 2 * a + 1) ++ (w i).map (fun a => 2 * a) := by
  unfold sumWords spliceWords prependAt
  rw [Function.update_self]

/-- The word of another circle of a spliced code. -/
theorem sumWords_of_ne (i : Fin k) (u : Fin 1 → List ℕ) (w : Fin k → List ℕ) {c : Fin k}
    (hc : c ≠ i) : sumWords i u w c = (w c).map (fun a => 2 * a) := by
  unfold sumWords spliceWords prependAt
  rw [Function.update_of_ne hc]

/-- An even letter occurs in a spliced code as often as its half occurs in the second code. -/
theorem count_sumWords_two_mul (i : Fin k) (u : Fin 1 → List ℕ) (w : Fin k → List ℕ) (c : Fin k)
    (a : ℕ) : (sumWords i u w c).count (2 * a) = (w c).count a := by
  have h1 : ((w c).map fun a => 2 * a).count (2 * a) = (w c).count a :=
    List.count_map_of_injective _ _ injective_two_mul a
  by_cases hc : c = i
  · subst hc
    rw [sumWords_self, List.count_append, h1, List.count_eq_zero_of_not_mem, Nat.zero_add]
    intro h
    obtain ⟨b, -, hb⟩ := List.mem_map.mp h
    exact two_mul_add_one_ne_two_mul b a hb
  · rw [sumWords_of_ne i u w hc, h1]

/-- An odd letter occurs in a spliced code as often as its half occurs in the first code, in the
word of the circle along which the codes are spliced. -/
theorem count_sumWords_two_mul_add_one (i : Fin k) (u : Fin 1 → List ℕ) (w : Fin k → List ℕ)
    (c : Fin k) (a : ℕ) :
    (sumWords i u w c).count (2 * a + 1) = if c = i then (u 0).count a else 0 := by
  have h1 : ∀ l : List ℕ, (l.map fun a => 2 * a).count (2 * a + 1) = 0 := by
    intro l
    refine List.count_eq_zero_of_not_mem fun h => ?_
    obtain ⟨b, -, hb⟩ := List.mem_map.mp h
    exact two_mul_add_one_ne_two_mul a b hb.symm
  by_cases hc : c = i
  · subst hc
    rw [sumWords_self, List.count_append, h1, Nat.add_zero, if_pos rfl]
    exact List.count_map_of_injective _ _ injective_two_mul_add_one a
  · rw [sumWords_of_ne i u w hc, h1, if_neg hc]

/-- The self letters of a spliced code are those of the two codes. -/
theorem selfLetters_sumWords (i : Fin k) (u : Fin 1 → List ℕ) (w : Fin k → List ℕ) :
    selfLetters (sumWords i u w)
      = (selfLetters u).image (fun a => 2 * a + 1) ∪ (selfLetters w).image (fun a => 2 * a) := by
  ext x
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image, mem_selfLetters]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' x
  · simp only [count_sumWords_two_mul]
    constructor
    · exact fun h => Or.inr ⟨m, mem_selfLetters.mpr h, rfl⟩
    · rintro (⟨a, -, ha⟩ | ⟨a, ha, h⟩)
      · exact absurd ha (two_mul_add_one_ne_two_mul a m)
      · rw [← injective_two_mul h]
        exact mem_selfLetters.mp ha
  · simp only [count_sumWords_two_mul_add_one]
    constructor
    · rintro ⟨c, hc⟩
      refine Or.inl ⟨m, mem_selfLetters.mpr ⟨0, ?_⟩, rfl⟩
      by_cases hci : c = i
      · rwa [if_pos hci] at hc
      · rw [if_neg hci] at hc
        omega
    · rintro (⟨a, ha, h⟩ | ⟨a, -, ha⟩)
      · obtain ⟨c, hc⟩ := mem_selfLetters.mp ha
        refine ⟨i, ?_⟩
        rw [if_pos rfl, ← injective_two_mul_add_one h, ← hc, Subsingleton.elim c 0]
      · exact absurd ha.symm (two_mul_add_one_ne_two_mul m a)

/-- Making chords isolated in a spliced code: the chords of each of the two codes are made
isolated in that code. -/
theorem isolate_sumWords (i : Fin k) (u : Fin 1 → List ℕ) (w : Fin k → List ℕ)
    (S₁ S₂ : Finset ℕ) :
    isolate (sumWords i u w) (S₁.image (fun a => 2 * a + 1) ∪ S₂.image (fun a => 2 * a))
      = sumWords i (isolate u S₁) (isolate w S₂) := by
  have hodd : ∀ x : ℕ, 2 * x + 1 ∈ S₁.image (fun a => 2 * a + 1) ∪ S₂.image (fun a => 2 * a)
      ↔ x ∈ S₁ := by
    intro x
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨a, ha, h⟩ | ⟨a, -, h⟩)
      · rwa [← injective_two_mul_add_one h]
      · exact absurd h.symm (two_mul_add_one_ne_two_mul x a)
    · exact fun h => Or.inl ⟨x, h, rfl⟩
  have heven : ∀ x : ℕ, 2 * x ∈ S₁.image (fun a => 2 * a + 1) ∪ S₂.image (fun a => 2 * a)
      ↔ x ∈ S₂ := by
    intro x
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨a, -, h⟩ | ⟨a, ha, h⟩)
      · exact absurd h (two_mul_add_one_ne_two_mul a x)
      · rwa [← injective_two_mul h]
    · exact fun h => Or.inr ⟨x, h, rfl⟩
  have h2 : ∀ (seen : Finset ℕ) (l : List ℕ), (∀ x ∈ l, 2 * x ∉ seen) →
      isolateAux (S₁.image (fun a => 2 * a + 1) ∪ S₂.image (fun a => 2 * a)) seen
          (l.map fun a => 2 * a)
        = (isolateAux S₂ ∅ l).map fun a => 2 * a := fun seen l hl =>
    isolateAux_map (fun a => 2 * a) (fun a _ b _ h => injective_two_mul h)
      (fun x _ => heven x) fun x hx => by simp [hl x hx]
  funext c
  rw [isolate_apply]
  by_cases hc : c = i
  · subst hc
    rw [sumWords_self, sumWords_self, isolateAux_append, isolate_apply, isolate_apply]
    congr 1
    · exact isolateAux_map (fun a => 2 * a + 1) (fun a _ b _ h => injective_two_mul_add_one h)
        (fun x _ => hodd x) fun x _ => by simp
    · refine h2 _ _ fun x _ h => ?_
      rw [Finset.mem_union, List.mem_toFinset, List.mem_map] at h
      obtain h | ⟨b, -, hb⟩ := h
      · exact Finset.notMem_empty _ h
      · exact two_mul_add_one_ne_two_mul b x hb
  · rw [sumWords_of_ne i u w hc, sumWords_of_ne i _ _ hc, isolate_apply]
    exact h2 ∅ _ fun x _ => Finset.notMem_empty _

/-- The deframing operator respects connected sums: the deframing of a connected sum is the
connected sum of the deframings. -/
theorem deframe_connectedSum (i : Fin k) (a : Space R 1) (x : Space R k) :
    deframe R k (Space.connectedSum i a x)
      = Space.connectedSum i (deframe R 1 a) (deframe R k x) := by
  have h1 : ∀ A : OnCircles 1, (deframe R k).comp (Space.connectedSum i (Space.of R A))
      = (Space.connectedSum i (deframe R 1 (Space.of R A))).comp (deframe R k) := by
    intro A
    refine Space.hom_ext fun D => ?_
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.connectedSum_of_mk_eq_of, deframe_of,
      deframe_of, deframe_of, OnCircles.isolateSum_mk, OnCircles.isolateSum_mk,
      OnCircles.isolateSum_mk, selfLetters_sumWords]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.sum_product']
    symm
    refine Finset.sum_bij
      (fun p _ => p.1.image (fun a => 2 * a + 1) ∪ p.2.image (fun a => 2 * a)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.mem_powerset]
      exact Finset.union_subset_union (Finset.image_subset_image hp.1)
        (Finset.image_subset_image hp.2)
    · intro p _ q _ h
      refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun x => ?_)
      · have := congrArg (fun T : Finset ℕ => 2 * x + 1 ∈ T) h
        simp only [Finset.mem_union, Finset.mem_image, eq_iff_iff] at this
        constructor
        · intro hx
          obtain ⟨b, hb, hbx⟩ | ⟨b, -, hbx⟩ := this.mp (Or.inl ⟨x, hx, rfl⟩)
          · rwa [← injective_two_mul_add_one hbx]
          · exact absurd hbx.symm (two_mul_add_one_ne_two_mul x b)
        · intro hx
          obtain ⟨b, hb, hbx⟩ | ⟨b, -, hbx⟩ := this.mpr (Or.inl ⟨x, hx, rfl⟩)
          · rwa [← injective_two_mul_add_one hbx]
          · exact absurd hbx.symm (two_mul_add_one_ne_two_mul x b)
      · have := congrArg (fun T : Finset ℕ => 2 * x ∈ T) h
        simp only [Finset.mem_union, Finset.mem_image, eq_iff_iff] at this
        constructor
        · intro hx
          obtain ⟨b, -, hbx⟩ | ⟨b, hb, hbx⟩ := this.mp (Or.inr ⟨x, hx, rfl⟩)
          · exact absurd hbx (two_mul_add_one_ne_two_mul b x)
          · rwa [← injective_two_mul hbx]
        · intro hx
          obtain ⟨b, -, hbx⟩ | ⟨b, hb, hbx⟩ := this.mpr (Or.inr ⟨x, hx, rfl⟩)
          · exact absurd hbx (two_mul_add_one_ne_two_mul b x)
          · rwa [← injective_two_mul hbx]
    · intro S hS
      rw [Finset.mem_powerset] at hS
      refine ⟨((selfLetters u).filter fun a => 2 * a + 1 ∈ S,
        (selfLetters w).filter fun a => 2 * a ∈ S), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
        exact ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩
      · ext x
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (⟨b, ⟨-, hb⟩, rfl⟩ | ⟨b, ⟨-, hb⟩, rfl⟩)
          · exact hb
          · exact hb
        · intro hx
          have := hS hx
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at this
          obtain ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ := this
          · exact Or.inl ⟨b, ⟨hb, hx⟩, rfl⟩
          · exact Or.inr ⟨b, ⟨hb, hx⟩, rfl⟩
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      have hdisj : Disjoint (p.1.image fun a => 2 * a + 1) (p.2.image fun a => 2 * a) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b', -, hb'⟩ := Finset.mem_image.mp hx'
        exact two_mul_add_one_ne_two_mul b b' hb'.symm
      rw [isolate_sumWords, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ injective_two_mul_add_one,
        Finset.card_image_of_injective _ injective_two_mul, pow_add, mul_smul,
        Space.ofWords_of_isCode R (hu.isolate hp.1), Space.ofWords_of_isCode R (hw.isolate hp.2),
        Space.connectedSum_of_mk, smul_comm]
  have h2 : ((deframe R k).comp ((Space.connectedSum i).flip x))
      = ((Space.connectedSum i).flip (deframe R k x)).comp (deframe R 1) :=
    Space.hom_ext fun A => LinearMap.congr_fun (h1 A) x
  exact LinearMap.congr_fun h2 a

/-- The deframing operator is multiplicative on the algebra of chord diagrams on a circle. -/
theorem deframe_mul (a b : Space R 1) : deframe R 1 (a * b) = deframe R 1 a * deframe R 1 b :=
  deframe_connectedSum R 0 a b

/-- A family with one word is a Gauss code when every letter of the word occurs twice in it. -/
theorem isCode_one_iff {w : Fin 1 → List ℕ} : IsCode w ↔ ∀ a ∈ w 0, (w 0).count a = 2 := by
  rw [isCode_iff_flat, flat_fin_one]

/-- A word in which a letter occurs twice, cut at the two occurrences. -/
theorem exists_eq_append_cons_append_cons {l : List ℕ} {a : ℕ} (h : l.count a = 2) :
    ∃ l₁ l₂ l₃, l = l₁ ++ a :: (l₂ ++ a :: l₃) ∧ a ∉ l₁ ∧ a ∉ l₂ ∧ a ∉ l₃ := by
  have ha : a ∈ l := List.count_pos_iff.mp (by omega)
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  simp only [List.count_append, List.count_cons_self] at h
  by_cases hs : a ∈ s
  · obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hs
    simp only [List.count_append, List.count_cons_self] at h
    refine ⟨s₁, s₂, t, by simp, ?_, ?_, ?_⟩ <;>
    · intro hmem
      have := List.count_pos_iff.mpr hmem
      omega
  · have hs0 : s.count a = 0 := List.count_eq_zero_of_not_mem hs
    have ht : a ∈ t := List.count_pos_iff.mp (by omega)
    obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem ht
    simp only [List.count_append, List.count_cons_self] at h
    refine ⟨s, t₁, t₂, rfl, hs, ?_, ?_⟩ <;>
    · intro hmem
      have := List.count_pos_iff.mpr hmem
      omega

/-- An isolated chord anywhere on the circle is a factor `Θ`: the class of a word `P a a Q` is
the product of the class of the diagram with one chord and the class of the word `P Q`. -/
theorem Space.ofWords_append_cons_cons (P Q : List ℕ) {a : ℕ} (hP : a ∉ P) (hQ : a ∉ Q) :
    Space.ofWords R (fun _ : Fin 1 => P ++ a :: a :: Q)
      = Space.of R (OnCircles.mk ![[0, 0]] (by decide))
        * Space.ofWords R (fun _ : Fin 1 => P ++ Q) := by
  have hrot : Space.ofWords R (fun _ : Fin 1 => P ++ Q)
      = Space.ofWords R (fun _ : Fin 1 => Q ++ P) :=
    Space.ofWords_of_isRotated R fun _ => List.isRotated_append
  have hrot' : Space.ofWords R (fun _ : Fin 1 => P ++ a :: a :: Q)
      = Space.ofWords R (fun _ : Fin 1 => a :: a :: (Q ++ P)) := by
    refine Space.ofWords_of_isRotated R fun _ => ?_
    have : a :: a :: (Q ++ P) = (a :: a :: Q) ++ P := by simp
    rw [this]
    exact List.isRotated_append
  rw [hrot, hrot']
  have haQP : a ∉ Q ++ P := fun h => (List.mem_append.mp h).elim hQ hP
  by_cases hc : IsCode (fun _ : Fin 1 => Q ++ P)
  · rw [Space.ofWords_of_isCode R hc, Space.mul_eq_connectedSum, Space.connectedSum_of_mk]
    have hg : ∀ x ∈ flat (fun _ : Fin 1 => a :: a :: (Q ++ P)),
        ∀ y ∈ flat (fun _ : Fin 1 => a :: a :: (Q ++ P)),
        (if x = a then 1 else 2 * x) = (if y = a then 1 else 2 * y) → x = y := by
      intro x _ y _ h
      by_cases hx : x = a <;> by_cases hy : y = a
      · rw [hx, hy]
      · rw [if_pos hx, if_neg hy] at h
        omega
      · rw [if_neg hx, if_pos hy] at h
        omega
      · rw [if_neg hx, if_neg hy] at h
        omega
    rw [← Space.ofWords_map R _ (fun x => if x = a then 1 else 2 * x) hg]
    congr 1
    funext c
    rw [Subsingleton.elim c 0, sumWords_self]
    simp only [List.map_cons, if_true, Matrix.cons_val_zero, List.map_nil, List.cons_append,
      List.nil_append, Nat.mul_zero, Nat.zero_add]
    congr 2
    refine List.map_congr_left fun x hx => ?_
    exact if_neg fun h : x = a => haQP (h ▸ hx)
  · have hc' : ¬ IsCode (fun _ : Fin 1 => a :: a :: (Q ++ P)) := by
      intro H
      refine hc (isCode_one_iff.mpr fun x hx => ?_)
      have hxa : x ≠ a := fun h => haQP (h ▸ hx)
      have := isCode_one_iff.mp H x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      simpa [List.count_cons, hxa.symm] using this
    rw [Space.ofWords_of_not_isCode R hc, Space.ofWords_of_not_isCode R hc', mul_zero]

/-- Making one more chord of a diagram on a circle isolated: the class is the product of the
class of the diagram with one chord and the class obtained when the chord is taken away. -/
theorem Space.ofWords_isolate_insert_eq_mul {w : Fin 1 → List ℕ} (hw : IsCode w) {a : ℕ}
    (ha : a ∈ w 0) (S : Finset ℕ) :
    Space.ofWords R (isolate w (insert a S))
      = Space.of R (OnCircles.mk ![[0, 0]] (by decide))
        * Space.ofWords R (isolate (fun _ : Fin 1 => (w 0).filter (· ≠ a)) S) := by
  obtain ⟨l₁, l₂, l₃, hl, h₁, h₂, h₃⟩ :=
    exists_eq_append_cons_append_cons (isCode_one_iff.mp hw a ha)
  have haS' : a ∈ insert a S := Finset.mem_insert_self a S
  have h23 : a ∉ l₂ ++ l₃ := fun h => (List.mem_append.mp h).elim h₂ h₃
  have hfilter : (w 0).filter (· ≠ a) = l₁ ++ (l₂ ++ l₃) := by
    have hf : ∀ l : List ℕ, a ∉ l → l.filter (· ≠ a) = l := fun l hl =>
      List.filter_eq_self.mpr fun x hx => by simpa using fun h : x = a => hl (h ▸ hx)
    rw [hl]
    simp only [List.filter_append, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, if_false]
    rw [hf l₁ h₁, hf l₂ h₂, hf l₃ h₃]
  have e1 : isolate w (insert a S) = fun _ : Fin 1 =>
      isolateAux S ∅ l₁ ++ a :: a :: isolateAux S (∅ ∪ l₁.toFinset) (l₂ ++ l₃) := by
    funext c
    rw [isolate_apply, Subsingleton.elim c 0, hl,
      isolateAux_append_cons_of_notMem haS' _ _ (Finset.notMem_empty _) h₁,
      isolateAux_append_cons_of_mem haS' _ _ (Or.inl (Finset.mem_insert_self _ _))]
    congr 1
    · refine isolateAux_congr (fun x hx => ?_) fun _ _ _ => Iff.rfl
      rw [Finset.mem_insert]
      exact ⟨fun h => h.resolve_left fun hxa => h₁ (hxa ▸ hx), Or.inr⟩
    · congr 2
      refine isolateAux_congr (fun x hx => ?_) fun x hx _ => ?_
      · rw [Finset.mem_insert]
        exact ⟨fun h => h.resolve_left fun hxa => h23 (hxa ▸ hx), Or.inr⟩
      · rw [Finset.mem_insert]
        exact ⟨fun h => h.resolve_left fun hxa => h23 (hxa ▸ hx), Or.inr⟩
  have e2 : isolate (fun _ : Fin 1 => (w 0).filter (· ≠ a)) S = fun _ : Fin 1 =>
      isolateAux S ∅ l₁ ++ isolateAux S (∅ ∪ l₁.toFinset) (l₂ ++ l₃) := by
    funext c
    rw [isolate_apply, hfilter, isolateAux_append]
  rw [e1, e2]
  exact Space.ofWords_append_cons_cons R _ _ (fun h => h₁ (mem_isolateAux.mp h).1)
    fun h => h23 (mem_isolateAux.mp h).1

/-- A Gauss code on a circle from which some chords are taken away is a Gauss code. -/
theorem IsCode.filter {w : Fin 1 → List ℕ} (hw : IsCode w) (p : ℕ → Bool) :
    IsCode (fun _ : Fin 1 => (w 0).filter p) := by
  refine isCode_one_iff.mpr fun x hx => ?_
  obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
  exact (List.count_filter hx2).trans (isCode_one_iff.mp hw x hx1)

/-- On a circle, the diagram in which the chords of `S` are made isolated is the product of
`Θ ^ |S|`, a power of the diagram with one chord, and the diagram of the remaining chords. -/
theorem Space.ofWords_isolate_eq_pow_mul {w : Fin 1 → List ℕ} (hw : IsCode w) {S : Finset ℕ}
    (hS : ∀ a ∈ S, a ∈ w 0) :
    Space.ofWords R (isolate w S)
      = Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ^ S.card
        * Space.ofWords R (fun _ : Fin 1 => (w 0).filter (· ∉ S)) := by
  induction S using Finset.induction_on generalizing w with
  | empty =>
    rw [isolate_empty, Finset.card_empty, pow_zero, one_mul]
    congr 1
    funext c
    rw [Subsingleton.elim c 0]
    exact (List.filter_eq_self.mpr fun x _ => by simp).symm
  | insert a S haS ih =>
    rw [Space.ofWords_isolate_insert_eq_mul R hw (hS a (Finset.mem_insert_self a S)),
      ih (hw.filter _) fun b hb => List.mem_filter.mpr
        ⟨hS b (Finset.mem_insert_of_mem hb), by simpa using fun h : b = a => haS (h ▸ hb)⟩,
      Finset.card_insert_of_notMem haS, pow_succ', mul_assoc, List.filter_filter]
    congr 3
    funext c
    refine List.filter_congr fun x _ => ?_
    simp only [Finset.mem_insert, not_or, ne_eq, Bool.decide_and, Bool.and_comm]

/-- The self letters of a Gauss code on one circle are all its letters. -/
theorem selfLetters_one {w : Fin 1 → List ℕ} (hw : IsCode w) : selfLetters w = (w 0).toFinset := by
  ext a
  rw [mem_selfLetters, List.mem_toFinset]
  constructor
  · rintro ⟨c, hc⟩
    rw [Subsingleton.elim c 0] at hc
    exact List.count_pos_iff.mp (by omega)
  · exact fun ha => ⟨0, isCode_one_iff.mp hw a ha⟩

/-- The formula of the source for the deframing operator on one circle: the class of a diagram
`D` with `n` chords goes to `∑ (-Θ) ^ (n - |J|) · D_J`, the sum over all sets `J` of chords of
`D`, where `D_J` is the diagram `D` with only the chords of `J` left. -/
theorem deframe_of_mk_eq_sum_pow_mul {w : Fin 1 → List ℕ} (hw : IsCode w) :
    deframe R 1 (Space.of R (OnCircles.mk w hw))
      = ∑ J ∈ (w 0).toFinset.powerset,
          (-Space.of R (OnCircles.mk ![[0, 0]] (by decide))) ^ ((w 0).toFinset.card - J.card)
            * Space.ofWords R (fun _ : Fin 1 => (w 0).filter (· ∈ J)) := by
  rw [deframe_of, OnCircles.isolateSum_mk, selfLetters_one hw]
  refine Finset.sum_nbij' (fun S => (w 0).toFinset \ S) (fun J => (w 0).toFinset \ J) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro J _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
  · intro J hJ
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)
  · intro S hS
    have hS' : S ⊆ (w 0).toFinset := Finset.mem_powerset.mp hS
    have hcard : (w 0).toFinset.card - ((w 0).toFinset \ S).card = S.card := by
      rw [Finset.card_sdiff_of_subset hS']
      have := Finset.card_le_card hS'
      omega
    have hfilter : (w 0).filter (· ∈ (w 0).toFinset \ S) = (w 0).filter (· ∉ S) := by
      refine List.filter_congr fun x hx => ?_
      simp [Finset.mem_sdiff, List.mem_toFinset, hx]
    rw [hcard, hfilter, Space.ofWords_isolate_eq_pow_mul R hw fun a ha =>
      List.mem_toFinset.mp (hS' ha)]
    rcases Nat.even_or_odd S.card with h | h
    · rw [h.neg_one_pow, h.neg_pow, one_smul]
    · rw [h.neg_one_pow, h.neg_pow, neg_smul, one_smul, neg_mul]

/-! ### The projection of the completed spaces -/

/-- The projection of the completed space of chord diagrams onto the completed space of unframed
chord diagrams: every term of a formal sum is projected. -/
def Space.Completed.toReduced (k : ℕ) : Space.Completed R k →ₗ[R] ChordDiagram.Completed R k where
  toFun x d := ⟨Space.toReduced R k (x d), by
    rw [ReducedSpace.degree_eq_map]
    exact Submodule.mem_map_of_mem (x d).2⟩
  map_add' x y := by
    funext d
    exact Subtype.ext (map_add (Space.toReduced R k) (x d : Space R k) (y d))
  map_smul' r x := by
    funext d
    exact Subtype.ext (map_smul (Space.toReduced R k) r (x d : Space R k))

/-- The terms of the projection of a formal sum are the projections of its terms. -/
theorem Space.Completed.toReduced_apply (x : Space.Completed R k) (d : ℕ) :
    (Space.Completed.toReduced R k x d : ReducedSpace R k) = Space.toReduced R k (x d) :=
  rfl

variable {R}

/-- The projection onto the completed space of unframed chord diagrams respects connected
sums. -/
theorem Space.Completed.toReduced_connectedSum (i : Fin k) (a : Space.Completed R 1)
    (x : Space.Completed R k) :
    Space.Completed.toReduced R k (Space.Completed.connectedSum i a x)
      = ChordDiagram.Completed.connectedSum i (Space.Completed.toReduced R 1 a)
          (Space.Completed.toReduced R k x) := by
  funext d
  apply Subtype.ext
  rw [Space.Completed.toReduced_apply, Space.Completed.connectedSum_apply,
    ChordDiagram.Completed.connectedSum_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ => Space.toReduced_connectedSum i _ _

/-- The projection onto the completed algebra of unframed chord diagrams sends the unit to the
unit. -/
theorem Space.Completed.toReduced_one :
    Space.Completed.toReduced R 1 (1 : Space.Completed R 1) = 1 := by
  funext d
  apply Subtype.ext
  rw [Space.Completed.toReduced_apply, Space.Completed.one_apply, ChordDiagram.Completed.one_apply]
  split_ifs
  · exact Space.toReduced_one R
  · exact map_zero _

/-- The projection onto the completed algebra of unframed chord diagrams is multiplicative. -/
theorem Space.Completed.toReduced_mul (a b : Space.Completed R 1) :
    Space.Completed.toReduced R 1 (a * b)
      = Space.Completed.toReduced R 1 a * Space.Completed.toReduced R 1 b :=
  Space.Completed.toReduced_connectedSum 0 a b

/-- The projection onto the completed algebra of unframed chord diagrams respects powers. -/
theorem Space.Completed.toReduced_pow (a : Space.Completed R 1) (n : ℕ) :
    Space.Completed.toReduced R 1 (a ^ n) = Space.Completed.toReduced R 1 a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Space.Completed.toReduced_one]
  | succ n ih => rw [pow_succ, pow_succ, Space.Completed.toReduced_mul, ih]

/-- The projection onto the completed algebra of unframed chord diagrams respects the inverses of
invertible formal sums. -/
theorem Space.Completed.toReduced_ringInverse {a : Space.Completed R 1} (ha : IsUnit a) :
    Space.Completed.toReduced R 1 (Ring.inverse a)
      = Ring.inverse (Space.Completed.toReduced R 1 a) := by
  have h : Space.Completed.toReduced R 1 a * Space.Completed.toReduced R 1 (Ring.inverse a)
      = 1 := by
    rw [← Space.Completed.toReduced_mul, Ring.mul_inverse_cancel a ha,
      Space.Completed.toReduced_one]
  have hu : IsUnit (Space.Completed.toReduced R 1 a) := IsUnit.of_mul_eq_one _ h
  calc Space.Completed.toReduced R 1 (Ring.inverse a)
      = Ring.inverse (Space.Completed.toReduced R 1 a)
          * (Space.Completed.toReduced R 1 a * Space.Completed.toReduced R 1 (Ring.inverse a)) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (Space.Completed.toReduced R 1 a) := by rw [h, mul_one]

/-- The projection of an iterated connected sum along the circles of a list is the iterated
connected sum of the projections. -/
theorem Space.Completed.toReduced_foldr_connectedSum (a : Fin k → Space.Completed R 1)
    (l : List (Fin k)) (x : Space.Completed R k) :
    Space.Completed.toReduced R k
        (l.foldr (fun i y => Space.Completed.connectedSum i (a i) y) x)
      = l.foldr (fun i y =>
          ChordDiagram.Completed.connectedSum i (Space.Completed.toReduced R 1 (a i)) y)
          (Space.Completed.toReduced R k x) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, Space.Completed.toReduced_connectedSum, ih]

/-- Taking connected sums with the products `a i * b i` along the circles of a list is taking
connected sums with the `b i` and then with the `a i`. -/
theorem Space.Completed.foldr_connectedSum_mul (a b : Fin k → Space.Completed R 1)
    (l : List (Fin k)) (x : Space.Completed R k) :
    l.foldr (fun i y => Space.Completed.connectedSum i (a i * b i) y) x
      = l.foldr (fun i y => Space.Completed.connectedSum i (a i) y)
          (l.foldr (fun i y => Space.Completed.connectedSum i (b i) y) x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih,
      Space.Completed.connectedSum_mul]
    congr 1
    generalize l.foldr (fun i y => Space.Completed.connectedSum i (b i) y) x = z
    clear ih
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.foldr_cons, List.foldr_cons, ← ih,
        Space.Completed.connectedSum_connectedSum_comm]

/-- A connected sum along one circle commutes with an iterated connected sum along the circles
of a list. -/
theorem Space.Completed.foldr_connectedSum_comm (a : Fin k → Space.Completed R 1)
    (l : List (Fin k)) (i : Fin k) (c : Space.Completed R 1) (x : Space.Completed R k) :
    l.foldr (fun j y => Space.Completed.connectedSum j (a j) y)
        (Space.Completed.connectedSum i c x)
      = Space.Completed.connectedSum i c
          (l.foldr (fun j y => Space.Completed.connectedSum j (a j) y) x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, Space.Completed.connectedSum_connectedSum_comm]

/-- Taking connected sums along all the circles, with a formal sum `c` on the circle `i` and the
unit on the other circles, is the connected sum with `c` along the circle `i`. -/
theorem Space.Completed.foldr_connectedSum_ite [DecidableEq (Fin k)] (i : Fin k)
    (c : Space.Completed R 1) (x : Space.Completed R k) :
    (List.finRange k).foldr
        (fun j y => Space.Completed.connectedSum j (if j = i then c else 1) y) x
      = Space.Completed.connectedSum i c x := by
  have key : ∀ l : List (Fin k), l.Nodup →
      l.foldr (fun j y => Space.Completed.connectedSum j (if j = i then c else 1) y) x
        = if i ∈ l then Space.Completed.connectedSum i c x else x := by
    intro l hl
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldr_cons, ih hl.2]
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, if_neg hl.1, if_pos List.mem_cons_self]
      · rw [if_neg hj, Space.Completed.connectedSum_one]
        have : i ∈ j :: l ↔ i ∈ l := by
          rw [List.mem_cons]
          exact or_iff_right (Ne.symm hj)
        simp only [this]
  rw [key _ (List.nodup_finRange k), if_pos (List.mem_finRange i)]

/-! ### Terms of low degree -/

/-- The term of degree zero of a connected sum of formal sums. -/
theorem Space.Completed.connectedSum_apply_zero (i : Fin k) (a : Space.Completed R 1)
    (x : Space.Completed R k) :
    (Space.Completed.connectedSum i a x 0 : Space R k)
      = Space.connectedSum i (a 0 : Space R 1) (x 0 : Space R k) := by
  rw [Space.Completed.connectedSum_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

/-- The term of degree one of a connected sum of formal sums. -/
theorem Space.Completed.connectedSum_apply_one (i : Fin k) (a : Space.Completed R 1)
    (x : Space.Completed R k) :
    (Space.Completed.connectedSum i a x 1 : Space R k)
      = Space.connectedSum i (a 0 : Space R 1) (x 1 : Space R k)
        + Space.connectedSum i (a 1 : Space R 1) (x 0 : Space R k) := by
  rw [Space.Completed.connectedSum_apply, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

/-- The term of degree zero of a product of formal sums of chord diagrams. -/
theorem Space.Completed.mul_apply_zero (a b : Space.Completed R 1) :
    ((a * b) 0 : Space R 1) = (a 0 : Space R 1) * (b 0 : Space R 1) :=
  Space.Completed.connectedSum_apply_zero 0 a b

/-- The term of degree one of a product of formal sums of chord diagrams. -/
theorem Space.Completed.mul_apply_one (a b : Space.Completed R 1) :
    ((a * b) 1 : Space R 1)
      = (a 0 : Space R 1) * (b 1 : Space R 1) + (a 1 : Space R 1) * (b 0 : Space R 1) :=
  Space.Completed.connectedSum_apply_one 0 a b

/-- The term of degree two of a product of formal sums of chord diagrams. -/
theorem Space.Completed.mul_apply_two (a b : Space.Completed R 1) :
    ((a * b) 2 : Space R 1)
      = (a 0 : Space R 1) * (b 2 : Space R 1) + (a 1 : Space R 1) * (b 1 : Space R 1)
        + (a 2 : Space R 1) * (b 0 : Space R 1) := by
  rw [Space.Completed.mul_apply, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    ← add_assoc]

/-- A power of a formal sum that begins with the diagram without chords begins with the diagram
without chords. -/
theorem Space.Completed.pow_apply_zero {a : Space.Completed R 1} (h0 : (a 0 : Space R 1) = 1)
    (n : ℕ) : ((a ^ n) 0 : Space R 1) = 1 := by
  induction n with
  | zero => rw [pow_zero, Space.Completed.one_apply, if_pos rfl]
  | succ n ih => rw [pow_succ, Space.Completed.mul_apply_zero, ih, h0, mul_one]

/-- The term of degree one of the `n`-th power of a formal sum that begins with the diagram
without chords is `n` times its term of degree one. -/
theorem Space.Completed.pow_apply_one {a : Space.Completed R 1} (h0 : (a 0 : Space R 1) = 1)
    (n : ℕ) : ((a ^ n) 1 : Space R 1) = n • (a 1 : Space R 1) := by
  induction n with
  | zero => rw [pow_zero, Space.Completed.one_apply, if_neg one_ne_zero, zero_smul]
  | succ n ih =>
    rw [pow_succ, Space.Completed.mul_apply_one, ih, h0, Space.Completed.pow_apply_zero h0,
      one_mul, mul_one, succ_nsmul, add_comm]

/-- The inverse of a formal sum that begins with the diagram without chords begins with the
diagram without chords. -/
theorem Space.Completed.ringInverse_apply_zero {a : Space.Completed R 1}
    (h0 : (a 0 : Space R 1) = 1) : (Ring.inverse a 0 : Space R 1) = 1 := by
  have h := congrArg (fun x : Space.Completed R 1 => (x 0 : Space R 1))
    (Ring.mul_inverse_cancel a (Space.Completed.isUnit_of_apply_zero a h0))
  simp only [Space.Completed.mul_apply_zero, h0, one_mul, Space.Completed.one_apply,
    if_pos] at h
  exact h

/-- The term of degree one of the inverse of a formal sum that begins with the diagram without
chords is the opposite of its term of degree one. -/
theorem Space.Completed.ringInverse_apply_one {a : Space.Completed R 1}
    (h0 : (a 0 : Space R 1) = 1) : (Ring.inverse a 1 : Space R 1) = -(a 1 : Space R 1) := by
  have h := congrArg (fun x : Space.Completed R 1 => (x 1 : Space R 1))
    (Ring.mul_inverse_cancel a (Space.Completed.isUnit_of_apply_zero a h0))
  simp only [Space.Completed.mul_apply_one, h0, one_mul,
    Space.Completed.ringInverse_apply_zero h0, mul_one, Space.Completed.one_apply,
    if_neg one_ne_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The term of degree two of the inverse of a formal sum that begins with the diagram without
chords and has no term of degree one is the opposite of its term of degree two. -/
theorem Space.Completed.ringInverse_apply_two {a : Space.Completed R 1}
    (h0 : (a 0 : Space R 1) = 1) (h1 : (a 1 : Space R 1) = 0) :
    (Ring.inverse a 2 : Space R 1) = -(a 2 : Space R 1) := by
  have h := congrArg (fun x : Space.Completed R 1 => (x 2 : Space R 1))
    (Ring.mul_inverse_cancel a (Space.Completed.isUnit_of_apply_zero a h0))
  simp only [Space.Completed.mul_apply_two, h0, h1, one_mul, zero_mul, add_zero,
    Space.Completed.ringInverse_apply_zero h0, mul_one, Space.Completed.one_apply,
    if_neg two_ne_zero] at h
  exact eq_neg_of_add_eq_zero_left h

end ChordDiagram

end
