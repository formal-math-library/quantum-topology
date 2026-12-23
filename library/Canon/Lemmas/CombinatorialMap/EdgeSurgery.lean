/-
Cutting and joining edges of a combinatorial map of genus zero.
-/
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion
import Canon.Lemmas.CombinatorialMap.Surgery
import Canon.Lemmas.Diagram.DetachSmooth

/-!
# Cutting and joining edges of a combinatorial map of genus zero

A finite combinatorial map is a finite type `X` of darts with a rotation `ρ` of the darts about
the vertices and a pairing `e` of the darts into edges.  A rational one-cycle is a function `z` on
the darts that changes sign along every edge and is orthogonal to the functions that are constant
about every vertex; a face potential of `z` is a function `g` on the darts, constant around every
face, with `z d = g d - g (e d)`.  The map has genus zero exactly when every one-cycle has a face
potential (`CombinatorialMapB.hasFacePotentials_iff_euler`).

Here the rotation and the pairing are plain maps `X → X`, so that pairings such as
`Diagram.detach e a b` can be used as they are; for permutations the property is
`CombinatorialMapB.HasPotentials` of `Canon/Lemmas/CombinatorialMap/Surgery.lean`
(`CombinatorialMapB.hasPotentials_iff_hasFacePotentials`).  In this form the property is easy to
carry through changes of the map, because no orbit has to be counted:

* `CombinatorialMapB.HasFacePotentials.of_equiv`: a relabelling of the darts;
* `CombinatorialMapB.HasFacePotentials.sumMap`: a disjoint union of two maps;
* `CombinatorialMapB.HasFacePotentials.of_sum_inl`: a map that is a union of pieces of a map;
* `CombinatorialMapB.HasFacePotentials.detach_of_invariant`: two edges that lie in different
  pieces are cut and joined crosswise (a connected sum of two spheres);
* `CombinatorialMapB.HasFacePotentials.detach_of_face`: two edges on a common face are cut and
  joined crosswise inside that face;
* `CombinatorialMapB.HasFacePotentials.detach_of_rot`: the special case of two edges that leave
  one vertex next to each other.

The last three concern `Diagram.detach e a b`, the pairing in which `a` and `b` are partners,
their former partners are partners, and nothing else changes.
-/

namespace CombinatorialMapB

variable {X : Type*} [Fintype X]

/-- A rational one-cycle of the map with rotation `ρ` and pairing `e`: a function on the darts
that changes sign along every edge and whose weighted sum against every function constant about
the vertices vanishes. -/
def IsOneCycle (ρ e : X → X) (z : X → ℚ) : Prop :=
  (∀ d, z (e d) = -z d) ∧ ∀ u : X → ℚ, (∀ d, u (ρ d) = u d) → ∑ d, u d * z d = 0

/-- A face potential of a function `z` on the darts of the map with rotation `ρ` and pairing `e`:
a function `g` on the darts that is constant around every face, with `z d = g d - g (e d)`. -/
def IsFacePotential (ρ e : X → X) (z g : X → ℚ) : Prop :=
  (∀ d, g (ρ (e d)) = g d) ∧ ∀ d, z d = g d - g (e d)

/-- Every rational one-cycle of the map with rotation `ρ` and pairing `e` has a face potential:
the map has genus zero. -/
def HasFacePotentials (ρ e : X → X) : Prop :=
  ∀ z, IsOneCycle ρ e z → ∃ g, IsFacePotential ρ e z g

/-- An integer function that is orthogonal to the integer functions constant about the vertices is
orthogonal to the rational ones. -/
theorem sum_mul_intCast_eq_zero {ρ : X → X} {z : X → ℤ}
    (h : ∀ u : X → ℤ, (∀ d, u (ρ d) = u d) → ∑ d, u d * z d = 0)
    (u : X → ℚ) (hu : ∀ d, u (ρ d) = u d) : ∑ d, u d * (z d : ℚ) = 0 := by
  classical
  set m : ℕ := ∏ d, (u d).den with hm
  have hm0 : (m : ℚ) ≠ 0 := by
    rw [hm]
    exact_mod_cast Finset.prod_ne_zero_iff.2 fun d _ => (u d).den_nz
  have hint : ∀ q : ℚ, ∃ k : ℤ, q.den ∣ m → (k : ℚ) = q * m := by
    intro q
    by_cases hq : q.den ∣ m
    · obtain ⟨r, hr⟩ := hq
      refine ⟨q.num * r, fun _ => ?_⟩
      rw [hr]
      push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num]
    · exact ⟨0, fun h => absurd h hq⟩
  choose F hF using hint
  have hF' : ∀ d, (F (u d) : ℚ) = u d * m := fun d =>
    hF (u d) (Finset.dvd_prod_of_mem _ (Finset.mem_univ d))
  have h1 := h (fun d => F (u d)) (fun d => by rw [hu d])
  have h2 : ((∑ d, F (u d) * z d : ℤ) : ℚ) = 0 := by rw [h1, Int.cast_zero]
  push_cast at h2
  simp only [hF'] at h2
  have h3 : ∑ d, u d * (m : ℚ) * (z d : ℚ) = (m : ℚ) * ∑ d, u d * (z d : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [h3] at h2
  exact (mul_eq_zero.1 h2).resolve_left hm0

/-- **Genus zero through cycles and faces.**  For a rotation `σ` and a pairing `α` without fixed
points, every rational one-cycle has a face potential exactly when the numbers of orbits satisfy
Euler's formula `V + F = E + 2 c`. -/
theorem hasFacePotentials_iff_euler [DecidableEq X] (σ α : Equiv.Perm X)
    (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) :
    HasFacePotentials σ α ↔
      numOrbits ({σ} : Set (Equiv.Perm X)) + numOrbits ({σ * α} : Set (Equiv.Perm X)) =
        numOrbits ({α} : Set (Equiv.Perm X)) + 2 * numOrbits ({σ, α} : Set (Equiv.Perm X)) := by
  constructor
  · intro h
    refine euler_of_integer_cycles_coboundaries σ α hα hα' fun z hz hcyc => ?_
    exact h (fun d => (z d : ℚ)) ⟨fun d => by
      show ((z (α d) : ℤ) : ℚ) = -(z d : ℚ)
      rw [hz d, Int.cast_neg], fun u hu => sum_mul_intCast_eq_zero hcyc u hu⟩
  · intro h z hz
    exact exists_face_potential σ α hα hα' h z hz.1 hz.2

/-- For permutations, the face potentials of the one-cycles are those of
`CombinatorialMapB.HasPotentials`. -/
theorem hasPotentials_iff_hasFacePotentials [DecidableEq X] (σ α : Equiv.Perm X) :
    HasPotentials σ α ↔ HasFacePotentials σ α :=
  ⟨fun h z hz => h z hz.1 hz.2, fun h z hz hc => h z ⟨hz, hc⟩⟩

/-- Every one-cycle has a face potential after a relabelling of the darts. -/
theorem HasFacePotentials.of_equiv {Y : Type*} [Fintype Y] (f : X ≃ Y) {ρ e : X → X}
    {ρ' e' : Y → Y} (hρ : ∀ x, ρ' (f x) = f (ρ x)) (he : ∀ x, e' (f x) = f (e x))
    (h : HasFacePotentials ρ e) : HasFacePotentials ρ' e' := by
  have hρs : ∀ y, f.symm (ρ' y) = ρ (f.symm y) := fun y => by
    rw [Equiv.symm_apply_eq, ← hρ, Equiv.apply_symm_apply]
  have hes : ∀ y, f.symm (e' y) = e (f.symm y) := fun y => by
    rw [Equiv.symm_apply_eq, ← he, Equiv.apply_symm_apply]
  intro z hz
  obtain ⟨g, hg1, hg2⟩ := h (fun x => z (f x)) ⟨fun x => by
    show z (f (e x)) = -z (f x)
    rw [← he, hz.1], fun u hu => by
    have h1 := hz.2 (fun y => u (f.symm y)) (fun y => by
      show u (f.symm (ρ' y)) = u (f.symm y)
      rw [hρs, hu])
    rw [← Equiv.sum_comp f] at h1
    simpa using h1⟩
  refine ⟨fun y => g (f.symm y), fun y => ?_, fun y => ?_⟩
  · show g (f.symm (ρ' (e' y))) = g (f.symm y)
    rw [hρs, hes, hg1]
  · have h2 : z (f (f.symm y)) = g (f.symm y) - g (e (f.symm y)) := hg2 (f.symm y)
    rw [Equiv.apply_symm_apply] at h2
    show z y = g (f.symm y) - g (f.symm (e' y))
    rw [hes, h2]

/-- Every one-cycle of a disjoint union of two maps of genus zero has a face potential. -/
theorem HasFacePotentials.sumMap {Y : Type*} [Fintype Y] {ρ₁ e₁ : X → X} {ρ₂ e₂ : Y → Y}
    (h₁ : HasFacePotentials ρ₁ e₁) (h₂ : HasFacePotentials ρ₂ e₂) :
    HasFacePotentials (Sum.map ρ₁ ρ₂) (Sum.map e₁ e₂) := by
  intro z hz
  obtain ⟨g₁, hg₁, hg₁'⟩ := h₁ (fun x => z (Sum.inl x)) ⟨fun x => hz.1 (Sum.inl x), fun u hu => by
    have h1 := hz.2 (Sum.elim u 0) (by rintro (x | y) <;> simp [hu])
    rw [Fintype.sum_sum_type] at h1
    simpa using h1⟩
  obtain ⟨g₂, hg₂, hg₂'⟩ := h₂ (fun y => z (Sum.inr y)) ⟨fun y => hz.1 (Sum.inr y), fun u hu => by
    have h1 := hz.2 (Sum.elim 0 u) (by rintro (x | y) <;> simp [hu])
    rw [Fintype.sum_sum_type] at h1
    simpa using h1⟩
  refine ⟨Sum.elim g₁ g₂, ?_, ?_⟩
  · rintro (x | y)
    · exact hg₁ x
    · exact hg₂ y
  · rintro (x | y)
    · exact hg₁' x
    · exact hg₂' y

/-- Let the darts of a map of genus zero be those of the summands of a sum type, with a rotation
that preserves the summands and a pairing that pairs the darts of the first summand among
themselves.  Then the map on the first summand has genus zero. -/
theorem HasFacePotentials.of_sum_inl {Y : Type*} [Fintype Y] {ρ₁ e₁ : X → X} {ρ₂ : Y → Y}
    {e : X ⊕ Y → X ⊕ Y} (he2 : ∀ d, e (e d) = d) (he : ∀ x, e (Sum.inl x) = Sum.inl (e₁ x))
    (h : HasFacePotentials (Sum.map ρ₁ ρ₂) e) : HasFacePotentials ρ₁ e₁ := by
  have hr : ∀ y, ∃ y', e (Sum.inr y) = Sum.inr y' := by
    intro y
    rcases hy : e (Sum.inr y) with x | y'
    · have h1 := he2 (Sum.inr y)
      rw [hy, he] at h1
      exact absurd h1 (by simp)
    · exact ⟨y', rfl⟩
  intro z hz
  obtain ⟨g, hg1, hg2⟩ := h (Sum.elim z 0) ⟨by
    rintro (x | y)
    · rw [he]
      exact hz.1 x
    · obtain ⟨y', hy'⟩ := hr y
      rw [hy']
      simp, fun u hu => by
    rw [Fintype.sum_sum_type]
    have h1 := hz.2 (fun x => u (Sum.inl x)) (fun x => hu (Sum.inl x))
    simpa using h1⟩
  refine ⟨fun x => g (Sum.inl x), fun x => ?_, fun x => ?_⟩
  · have h1 := hg1 (Sum.inl x)
    rwa [he] at h1
  · have h1 := hg2 (Sum.inl x)
    rwa [he] at h1

section Detach

variable [DecidableEq X] {ρ e : X → X}

omit [Fintype X] in
/-- A function that changes sign along the edges of the pairing with the pair `a`, `b` cut out,
and takes opposite values at `a` and at its former partner, changes sign along the edges of the
pairing. -/
theorem neg_of_detach (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) {a b : X} (hab : a ≠ b)
    {z : X → ℚ} (hz : ∀ d, z (Diagram.detach e a b d) = -z d) (hza : z a + z (e a) = 0) (d : X) :
    z (e d) = -z d := by
  have h1 := hz a
  rw [Diagram.detach_left he hne hab] at h1
  have h2 := hz (e a)
  rw [Diagram.detach_partner he hne hab] at h2
  by_cases ha : d = a
  · rw [ha]
    linarith
  by_cases hb : d = b
  · rw [hb]
    linarith
  by_cases hea : d = e a
  · rw [hea, he]
    linarith
  by_cases heb : d = e b
  · rw [heb, he]
    linarith
  rw [← Diagram.detach_of_ne he ha hb hea heb, hz]

omit [Fintype X] in
/-- A face potential stays a face potential when the pair `a`, `b` is cut out of the pairing,
provided that the function takes opposite values at `a` and `b` and that the potential takes the
same value at `a` and at the former partner of `b`. -/
theorem IsFacePotential.detach (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) {a b : X}
    (hab : a ≠ b) {z g : X → ℚ} (hg : IsFacePotential ρ e z g) (hz : z b = -z a)
    (hgab : g a = g (e b)) : IsFacePotential ρ (Diagram.detach e a b) z g := by
  obtain ⟨hg1, hg2⟩ := hg
  have hgb : g b = g (e a) := by
    have h1 := hg2 a
    have h2 := hg2 b
    linarith
  have e1 : Diagram.detach e a b a = b := Diagram.detach_left he hne hab
  have e2 : Diagram.detach e a b b = a := Diagram.detach_right hne hab
  have e3 : Diagram.detach e a b (e a) = e b := Diagram.detach_partner he hne hab
  have e4 : Diagram.detach e a b (e b) = e a :=
    Diagram.detach_apply_of_eq_right he hne hab (he b)
  have key : ∀ d, g (ρ (Diagram.detach e a b d)) = g d ∧ g (Diagram.detach e a b d) = g (e d) := by
    intro d
    by_cases ha : d = a
    · rw [ha, e1]
      refine ⟨?_, hgb⟩
      have h1 := hg1 (e b)
      rw [he] at h1
      rw [h1, hgab]
    by_cases hb : d = b
    · rw [hb, e2]
      refine ⟨?_, hgab⟩
      have h1 := hg1 (e a)
      rw [he] at h1
      rw [h1, hgb]
    by_cases hea : d = e a
    · rw [hea, e3, he]
      exact ⟨by rw [hg1 b, hgb], hgab.symm⟩
    by_cases heb : d = e b
    · rw [heb, e4, he]
      exact ⟨by rw [hg1 a, hgab], hgb.symm⟩
    rw [Diagram.detach_of_ne he ha hb hea heb]
    exact ⟨hg1 d, rfl⟩
  exact ⟨fun d => (key d).1, fun d => by rw [(key d).2]; exact hg2 d⟩

/-- **Joining two pieces.**  Let `χ` be a function on the darts of a map of genus zero that is
constant about the vertices and along the edges, with `χ a = 0` and `χ b = 1`: so `a` and `b`
lie in different pieces of the map.  Then the map in which the edges at `a` and at `b` are cut
and joined crosswise, `a` to `b` and their former partners to each other, has genus zero. -/
theorem HasFacePotentials.detach_of_invariant (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d)
    (χ : X → ℚ) (hχρ : ∀ d, χ (ρ d) = χ d) (hχe : ∀ d, χ (e d) = χ d) {a b : X} (ha : χ a = 0)
    (hb : χ b = 1) (h : HasFacePotentials ρ e) : HasFacePotentials ρ (Diagram.detach e a b) := by
  have hab : a ≠ b := fun h => by rw [h, hb] at ha; exact one_ne_zero ha
  intro z hz
  have e1 : Diagram.detach e a b a = b := Diagram.detach_left he hne hab
  have e3 : Diagram.detach e a b (e a) = e b := Diagram.detach_partner he hne hab
  have h1 := hz.1 a
  rw [e1] at h1
  have h2 := hz.1 (e a)
  rw [e3] at h2
  -- the flow through the two new edges vanishes
  have hsum : z a + z (e a) = 0 := by
    have s1 := hz.2 χ hχρ
    have s2 : ∑ d, χ d * z (e d) = 0 := by
      have s3 : ∑ d, χ (e d) * z (e d) = ∑ d, χ d * z d :=
        Function.Bijective.sum_comp (Function.Involutive.bijective he) fun d => χ d * z d
      rw [← s1, ← s3]
      exact Finset.sum_congr rfl fun d _ => by rw [hχe]
    have s4 : ∑ d, χ d * (z d + z (e d)) = 0 := by
      simp only [mul_add, Finset.sum_add_distrib, s1, s2, add_zero]
    have hs : ∀ d, d ∉ ({a, e a, b, e b} : Finset X) → χ d * (z d + z (e d)) = 0 := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      obtain ⟨d1, d2, d3, d4⟩ := hd
      rw [← Diagram.detach_of_ne he d1 d3 d2 d4, hz.1 d]
      ring
    rw [← Finset.sum_subset (Finset.subset_univ ({a, e a, b, e b} : Finset X))
      (fun d _ hd => hs d hd)] at s4
    have n1 : a ≠ e a := fun h => hne a h.symm
    have n2 : a ≠ e b := fun h => by
      have := hχe b
      rw [← h, ha, hb] at this
      exact zero_ne_one this
    have n3 : e a ≠ b := fun h => by
      have := hχe a
      rw [h, ha, hb] at this
      exact one_ne_zero this
    have n4 : e a ≠ e b := fun h => hab (by rw [← he a, h, he])
    have n5 : b ≠ e b := fun h => hne b h.symm
    rw [Finset.sum_insert (by simp [n1, hab, n2]), Finset.sum_insert (by simp [n3, n4]),
      Finset.sum_insert (by simp [n5]), Finset.sum_singleton, he, he, hχe a, hχe b, ha, hb] at s4
    linarith
  have hze : ∀ d, z (e d) = -z d := neg_of_detach he hne hab hz.1 hsum
  obtain ⟨g, hg1, hg2⟩ := h z ⟨hze, hz.2⟩
  refine ⟨fun d => g d + (g a - g (e b)) * χ d, ?_⟩
  refine IsFacePotential.detach he hne hab ⟨fun d => ?_, fun d => ?_⟩ h1 ?_
  · show g (ρ (e d)) + (g a - g (e b)) * χ (ρ (e d)) = g d + (g a - g (e b)) * χ d
    rw [hg1, hχρ, hχe]
  · show z d = g d + (g a - g (e b)) * χ d - (g (e d) + (g a - g (e b)) * χ (e d))
    rw [hχe, hg2 d]
    ring
  · show g a + (g a - g (e b)) * χ a = g (e b) + (g a - g (e b)) * χ (e b)
    rw [hχe, ha, hb]
    ring

/-- **A saddle inside a face.**  Let `a ≠ b` be darts of a map of genus zero such that the walk
around the face at the former partner of `b` reaches `a`, after `m + 1` steps.  Let `χ` be a
function on the darts that is constant around the faces of the map in which the edges at `a` and
at `b` are cut and joined crosswise, `a` to `b` and their former partners to each other, with
`χ a = 1` and `χ = 0` at `b` and at the two former partners: the new face at `a` does not pass
through the other three darts.  Then the new map has genus zero. -/
theorem HasFacePotentials.detach_of_faceFunction (hρ : Function.Bijective ρ) (he : ∀ d, e (e d) = d)
    (hne : ∀ d, e d ≠ d) {a b : X} (hab : a ≠ b) (χ : X → ℚ)
    (hχ : ∀ d, χ (ρ (Diagram.detach e a b d)) = χ d) (ha : χ a = 1) (hb : χ b = 0)
    (hea : χ (e a) = 0) (heb : χ (e b) = 0) (m : ℕ) (hm : (ρ ∘ e)^[m] (ρ b) = a)
    (h : HasFacePotentials ρ e) : HasFacePotentials ρ (Diagram.detach e a b) := by
  intro z hz
  have hdd : ∀ d, Diagram.detach e a b (Diagram.detach e a b d) = d := Diagram.detach_detach he a b
  have e1 : Diagram.detach e a b a = b := Diagram.detach_left he hne hab
  have e2 : Diagram.detach e a b b = a := Diagram.detach_right hne hab
  have e3 : Diagram.detach e a b (e a) = e b := Diagram.detach_partner he hne hab
  -- remove the flow around the new face at `a`
  set δ : ℚ := z a + z (e a) with hδ
  set z' : X → ℚ := fun d => z d - δ * (χ d - χ (Diagram.detach e a b d)) with hz'
  have hz'1 : ∀ d, z' (Diagram.detach e a b d) = -z' d := by
    intro d
    show z (Diagram.detach e a b d) - δ * (χ (Diagram.detach e a b d) -
      χ (Diagram.detach e a b (Diagram.detach e a b d))) = -(z d - δ * (χ d - χ (Diagram.detach e a b d)))
    rw [hdd, hz.1 d]
    ring
  have hz'2 : ∀ u : X → ℚ, (∀ d, u (ρ d) = u d) → ∑ d, u d * z' d = 0 := by
    intro u hu
    have s1 := hz.2 u hu
    have hbij : Function.Bijective fun d => ρ (Diagram.detach e a b d) :=
      hρ.comp (Function.Involutive.bijective hdd)
    have s2 : ∑ d, u d * χ (Diagram.detach e a b d) = ∑ d, u d * χ d := by
      have s3 : ∑ d, u (Diagram.detach e a b d) * χ (Diagram.detach e a b (Diagram.detach e a b d)) =
          ∑ d, u d * χ (Diagram.detach e a b d) :=
        Function.Bijective.sum_comp (Function.Involutive.bijective hdd)
          fun d => u d * χ (Diagram.detach e a b d)
      have s4 : ∑ d, u (ρ (Diagram.detach e a b d)) * χ (ρ (Diagram.detach e a b d)) =
          ∑ d, u d * χ d := Function.Bijective.sum_comp hbij fun d => u d * χ d
      rw [← s3, ← s4]
      exact Finset.sum_congr rfl fun d _ => by rw [hdd, hu, hχ]
    have s5 : ∑ d, u d * z' d =
        ∑ d, u d * z d - δ * (∑ d, u d * χ d - ∑ d, u d * χ (Diagram.detach e a b d)) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by rw [hz']; ring
    rw [s5, s1, s2]
    ring
  have hz'a : z' a + z' (e a) = 0 := by
    show z a - δ * (χ a - χ (Diagram.detach e a b a)) +
      (z (e a) - δ * (χ (e a) - χ (Diagram.detach e a b (e a)))) = 0
    rw [e1, e3, ha, hb, hea, heb, hδ]
    ring
  have hz'e : ∀ d, z' (e d) = -z' d := neg_of_detach he hne hab hz'1 hz'a
  obtain ⟨g, hg1, hg2⟩ := h z' ⟨hz'e, hz'2⟩
  -- the potential takes one value along the walk from the former partner of `b` to `a`
  have hwalk : ∀ (k : ℕ) (d : X), g ((ρ ∘ e)^[k] d) = g d := by
    intro k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
      intro d
      rw [Function.iterate_succ_apply, ih]
      exact hg1 d
  have hgab : g a = g (e b) := by
    rw [← hm, hwalk]
    have h1 := hg1 (e b)
    rwa [he] at h1
  have hzb : z' b = -z' a := by
    have h1 := hz'1 a
    rwa [e1] at h1
  obtain ⟨hG1, hG2⟩ := IsFacePotential.detach (ρ := ρ) he hne hab ⟨hg1, hg2⟩ hzb hgab
  refine ⟨fun d => g d + δ * χ d, fun d => ?_, fun d => ?_⟩
  · show g (ρ (Diagram.detach e a b d)) + δ * χ (ρ (Diagram.detach e a b d)) = g d + δ * χ d
    rw [hG1, hχ]
  · show z d = g d + δ * χ d - (g (Diagram.detach e a b d) + δ * χ (Diagram.detach e a b d))
    have h1 := hG2 d
    rw [hz'] at h1
    simp only at h1
    linarith

/-- **A saddle inside a face**, for a set of darts.  Let `a ≠ b` be darts of a map of genus zero
such that the walk around the face at the former partner of `b` reaches `a`, after `m + 1` steps.
Let `A` be a set of darts that contains `a`, does not contain `b` nor the former partners of `a`
and `b`, and is closed under the walk around the faces of the map in which the edges at `a` and
at `b` are cut and joined crosswise.  Then this new map has genus zero. -/
theorem HasFacePotentials.detach_of_face (hρ : Function.Bijective ρ) (he : ∀ d, e (e d) = d)
    (hne : ∀ d, e d ≠ d) {a b : X} (hab : a ≠ b) (A : Finset X) (haA : a ∈ A) (hbA : b ∉ A)
    (heaA : e a ∉ A) (hebA : e b ∉ A) (hA : ∀ d ∈ A, ρ (Diagram.detach e a b d) ∈ A) (m : ℕ)
    (hm : (ρ ∘ e)^[m] (ρ b) = a) (h : HasFacePotentials ρ e) :
    HasFacePotentials ρ (Diagram.detach e a b) := by
  have hinj : Function.Injective fun d => ρ (Diagram.detach e a b d) :=
    hρ.injective.comp (Function.Involutive.injective (Diagram.detach_detach he a b))
  have himg : A.image (fun d => ρ (Diagram.detach e a b d)) = A :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hA)
      (by rw [Finset.card_image_of_injective _ hinj])
  have hiff : ∀ d, ρ (Diagram.detach e a b d) ∈ A ↔ d ∈ A := by
    intro d
    refine ⟨fun hd => ?_, hA d⟩
    rw [← himg] at hd
    obtain ⟨d', hd', hdd'⟩ := Finset.mem_image.1 hd
    rwa [← hinj hdd']
  refine h.detach_of_faceFunction hρ he hne hab (fun d => if d ∈ A then 1 else 0) (fun d => ?_)
    (if_pos haA) (if_neg hbA) (if_neg heaA) (if_neg hebA) m hm
  show (if ρ (Diagram.detach e a b d) ∈ A then (1 : ℚ) else 0) = if d ∈ A then 1 else 0
  rw [if_congr (hiff d) rfl rfl]

/-- **Closing a corner.**  In a map of genus zero let `a ≠ b` be darts at one vertex, `a` next
after `b` in the rotation.  Then the map in which `a` and `b` are joined by an edge, and their
former partners by another edge, has genus zero. -/
theorem HasFacePotentials.detach_of_rot (hρ : Function.Bijective ρ) (he : ∀ d, e (e d) = d)
    (hne : ∀ d, e d ≠ d) {a b : X} (hab : a ≠ b) (hrot : ρ b = a) (h : HasFacePotentials ρ e) :
    HasFacePotentials ρ (Diagram.detach e a b) := by
  by_cases h1 : e a = b
  · rw [Diagram.detach_of_eq he h1]
    exact h
  refine h.detach_of_face hρ he hne hab {a} (Finset.mem_singleton_self a)
    (fun hb => hab (Finset.mem_singleton.1 hb).symm) (fun hb => hne a (Finset.mem_singleton.1 hb))
    (fun hb => h1 (by rw [← Finset.mem_singleton.1 hb, he])) (fun d hd => ?_) 0 hrot
  rw [Finset.mem_singleton.1 hd, Diagram.detach_left he hne hab, hrot]
  exact Finset.mem_singleton_self a

/-- **Closing a corner**, with the two darts in the other order: `b` is next after `a` in the
rotation about their vertex. -/
theorem HasFacePotentials.detach_of_rot' (hρ : Function.Bijective ρ) (he : ∀ d, e (e d) = d)
    (hne : ∀ d, e d ≠ d) {a b : X} (hab : a ≠ b) (hrot : ρ a = b) (h : HasFacePotentials ρ e) :
    HasFacePotentials ρ (Diagram.detach e a b) := by
  rw [Diagram.detach_comm he hne hab]
  exact h.detach_of_rot hρ he hne hab.symm hrot

end Detach

end CombinatorialMapB
