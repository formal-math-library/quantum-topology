import Canon.Braid.OrthoschemeComplex
import Canon.Lemmas.Braid.DualGarsideValues
import Canon.Lemmas.Braid.DualSelfDuality
import Canon.Lemmas.Braid.OrthoschemeComplex.LocalToGlobal
import Canon.Lemmas.Braid.OrthoschemeComplex.SimplexIsometry
import Canon.Lemmas.Braid.DualSimplesPartition
import Canon.Lemmas.Braid.OrthoschemeComplex.CoveringSection
import Canon.Lemmas.FurtherTheory.OrthoschemeSplitting
import Canon.Lemmas.Geometry.OrthoschemeComplex
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Tests for the orthoscheme complex of the braid group

The prefix order is a left-invariant partial order, and between `1` and `δ` it is the lattice of
noncrossing partitions, self-dual, on any number of strands; simplices and non-simplices; edge
lengths; finiteness of the distance and isometry of the action; simplices isometrically embedded,
also in the metric that the space carries as a bundle; a free action with a compact fundamental
set on a geodesic space; the exact distances along the columns `g δᵏ`; the splitting as a slice
times a line; and on two strands the exact distances of all vertices.
-/

namespace Braid.OrthoschemeComplexSanity

open scoped ENNReal

open Multiplicative OrthoschemeComplex BraidGroup Geometry.OrthoschemeComplex

variable {n : ℕ}

/-- The exponent sum of a braid, as an integer. -/
def height (g : BraidGroup n) : ℤ := toAdd (exponentSum n g)

/-- The exponent sum is additive along a left division. -/
theorem height_div (g h : BraidGroup n) : height (g⁻¹ * h) = height h - height g := by
  simp [height, map_mul, map_inv, sub_eq_neg_add]

/-- The length of a product of band generators is its exponent sum. -/
theorem natCast_length {g h : BraidGroup n} (hle : dualPrefixLE g h) :
    (Garside.positiveLength (bandGenerators n) (g⁻¹ * h) : ℤ) = height h - height g := by
  rw [dual_natCast_positiveLength_of_mem hle, ← height_div]
  rfl

/-- The prefix order is a partial order. -/
theorem isPartialOrder_dualPrefixLE : IsPartialOrder (BraidGroup n) dualPrefixLE where
  refl := dualPrefixLE_refl
  trans _ _ _ := dualPrefixLE_trans
  antisymm g h h₁ h₂ := inv_mul_eq_one.1 (DualGarside.eq_one_of_mem_of_inv_mem h₁
    (show (g⁻¹ * h)⁻¹ ∈ bandSubmonoid n by rw [mul_inv_rev, inv_inv]; exact h₂))

/-- The prefix order is invariant under left multiplication. -/
theorem dualPrefixLE_mul_left (k g h : BraidGroup n) :
    dualPrefixLE (k * g) (k * h) ↔ dualPrefixLE g h := by
  rw [dualPrefixLE, dualPrefixLE, show (k * g)⁻¹ * (k * h) = g⁻¹ * h by group]

/-- `1 ≼ σ`, and not the other way round. -/
theorem one_le_σ (i : Fin (n - 1)) : dualPrefixLE 1 (σ i) ∧ ¬ dualPrefixLE (σ i) 1 := by
  refine ⟨by simpa [dualPrefixLE] using σ_mem_bandSubmonoid i, fun h => ?_⟩
  refine notMem_bandSubmonoid_of_exponentSum_neg ?_ h
  simp

/-- Value. The band generator of the outer strands, which is no positive braid, lies between `1`
and `δ` on three strands. -/
theorem band_two_zero_between :
    dualPrefixLE 1 (band (2 : Fin 3) 0) ∧ dualPrefixLE (band (2 : Fin 3) 0) (dualGarside 3) := by
  obtain ⟨h₁, h₂⟩ := dual_band_mem_simples (n := 3) (t := 2) (s := 0) (by decide)
  exact ⟨by rwa [dualPrefixLE, inv_one, one_mul], h₂⟩

/-- Value. On three strands `δ` has five left divisors above `1`, the third Catalan number. -/
theorem ncard_between_one_delta :
    {g : BraidGroup 3 | dualPrefixLE 1 g ∧ dualPrefixLE g (dualGarside 3)}.ncard = 5 := by
  have h : {g : BraidGroup 3 | dualPrefixLE 1 g ∧ dualPrefixLE g (dualGarside 3)} =
      Garside.simples (bandGenerators 3) (dualGarside 3) := by
    ext g
    simp [dualPrefixLE, Garside.simples, bandSubmonoid]
  rw [h, dual_ncard_simples_three]

/-- The interval of the prefix order between `1` and `δ`: the non-crossing partitions. -/
def betweenOneDelta (n : ℕ) : Set (BraidGroup n) :=
  {g | dualPrefixLE 1 g ∧ dualPrefixLE g (dualGarside n)}

/-- Value. On three strands the prefix order between `1` and `δ` has `1` at the bottom, `δ` at
the top and the other three braids pairwise incomparable. -/
theorem dualPrefixLE_iff_three {x y : BraidGroup 3} (hx : x ∈ betweenOneDelta 3)
    (hy : y ∈ betweenOneDelta 3) :
    dualPrefixLE x y ↔ x = 1 ∨ y = dualGarside 3 ∨ x = y := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hne
    push Not at hne
    obtain ⟨h1, h2, h3⟩ := hne
    have hx' : x ∈ bandSubmonoid 3 := by simpa [dualPrefixLE] using hx.1
    have e1 := DualGarside.toAdd_exponentSum_nonneg hx'
    have e2 := DualGarside.toAdd_exponentSum_nonneg hy.2
    have e3 := DualGarside.toAdd_exponentSum_nonneg h
    rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv] at e2 e3
    rw [DualThree.toAdd_exponentSum_dualGarside_three] at e2
    have n1 : toAdd (exponentSum 3 x) ≠ 0 := fun e =>
      h1 (DualGarside.eq_one_of_exponentSum_eq_zero hx' e)
    have n2 : toAdd (exponentSum 3 y) ≠ 2 := fun e =>
      h2 (inv_mul_eq_one.1 (DualGarside.eq_one_of_exponentSum_eq_zero hy.2 (by
        rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv,
          DualThree.toAdd_exponentSum_dualGarside_three, e]
        norm_num)))
    exact h3 (inv_mul_eq_one.1 (DualGarside.eq_one_of_exponentSum_eq_zero h (by
      rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv]
      omega)))
  · rintro (rfl | rfl | rfl)
    · exact hy.1
    · exact hx.2
    · exact dualPrefixLE_refl _

/-- Value. On three strands any two braids between `1` and `δ` have a least upper and a greatest
lower bound there: the non-crossing partitions form a lattice. -/
theorem exists_isLUB_isGLB_three {x y : BraidGroup 3} (hx : x ∈ betweenOneDelta 3)
    (hy : y ∈ betweenOneDelta 3) :
    (∃ j ∈ betweenOneDelta 3, dualPrefixLE x j ∧ dualPrefixLE y j ∧
        ∀ z ∈ betweenOneDelta 3, dualPrefixLE x z → dualPrefixLE y z → dualPrefixLE j z) ∧
      ∃ m ∈ betweenOneDelta 3, dualPrefixLE m x ∧ dualPrefixLE m y ∧
        ∀ z ∈ betweenOneDelta 3, dualPrefixLE z x → dualPrefixLE z y → dualPrefixLE z m := by
  by_cases hxy : dualPrefixLE x y
  · exact ⟨⟨y, hy, hxy, dualPrefixLE_refl _, fun _ _ _ h => h⟩,
      ⟨x, hx, dualPrefixLE_refl _, hxy, fun _ _ h _ => h⟩⟩
  by_cases hyx : dualPrefixLE y x
  · exact ⟨⟨x, hx, dualPrefixLE_refl _, hyx, fun _ _ h _ => h⟩,
      ⟨y, hy, hyx, dualPrefixLE_refl _, fun _ _ _ h => h⟩⟩
  have hδ : dualPrefixLE 1 (dualGarside 3) := dualPrefixLE_trans hx.1 hx.2
  refine ⟨⟨dualGarside 3, ⟨hδ, dualPrefixLE_refl _⟩, hx.2, hy.2, fun z hz hxz hyz => ?_⟩,
    ⟨1, ⟨dualPrefixLE_refl _, hδ⟩, hx.1, hy.1, fun z hz hzx hzy => ?_⟩⟩
  · rcases (dualPrefixLE_iff_three hx hz).1 hxz with rfl | rfl | rfl
    · exact absurd hy.1 hxy
    · exact dualPrefixLE_refl _
    · exact absurd hyz hyx
  · rcases (dualPrefixLE_iff_three hz hx).1 hzx with rfl | rfl | rfl
    · exact dualPrefixLE_refl _
    · exact absurd hy.2 hyx
    · exact absurd hzy hxy

/-- The complement `x ↦ x⁻¹ δ` maps the braids between `1` and `δ` to themselves. -/
theorem inv_mul_dualGarside_mem {x : BraidGroup n} (hx : x ∈ betweenOneDelta n) :
    x⁻¹ * dualGarside n ∈ betweenOneDelta n := by
  have hx' : x ∈ bandSubmonoid n := by simpa [dualPrefixLE] using hx.1
  refine ⟨?_, ?_⟩
  · rw [dualPrefixLE, inv_one, one_mul]
    exact hx.2
  · rw [dualPrefixLE, show (x⁻¹ * dualGarside n)⁻¹ * dualGarside n =
      (dualGarside n)⁻¹ * x * dualGarside n by group]
    exact DualGarside.dualGarside_inv_conj_mem hx'

/-- Value. On three strands the complement reverses the order: the lattice is self-dual. -/
theorem dualPrefixLE_complement_three {x y : BraidGroup 3} (hx : x ∈ betweenOneDelta 3)
    (hy : y ∈ betweenOneDelta 3) :
    dualPrefixLE (y⁻¹ * dualGarside 3) (x⁻¹ * dualGarside 3) ↔ dualPrefixLE x y := by
  rw [dualPrefixLE_iff_three (inv_mul_dualGarside_mem hy) (inv_mul_dualGarside_mem hx),
    dualPrefixLE_iff_three hx hy, inv_mul_eq_one, mul_left_inj, inv_inj, mul_eq_right,
    inv_eq_one, eq_comm (a := y) (b := x)]
  tauto

/-- The interval between `1` and `δ` consists of the simple elements. -/
theorem betweenOneDelta_eq_simples :
    betweenOneDelta n = Garside.simples (bandGenerators n) (dualGarside n) := by
  ext g
  simp [betweenOneDelta, dualPrefixLE, Garside.simples, bandSubmonoid]

/-- Property. On any number of strands the interval between `1` and `δ` is, with the prefix order,
the lattice of noncrossing partitions with refinement: any two of its braids have a least upper
and a greatest lower bound there. -/
theorem exists_isLUB_isGLB (hn : 0 < n) {x y : BraidGroup n} (hx : x ∈ betweenOneDelta n)
    (hy : y ∈ betweenOneDelta n) :
    (∃ j ∈ betweenOneDelta n, dualPrefixLE x j ∧ dualPrefixLE y j ∧
        ∀ z ∈ betweenOneDelta n, dualPrefixLE x z → dualPrefixLE y z → dualPrefixLE j z) ∧
      ∃ m ∈ betweenOneDelta n, dualPrefixLE m x ∧ dualPrefixLE m y ∧
        ∀ z ∈ betweenOneDelta n, dualPrefixLE z x → dualPrefixLE z y → dualPrefixLE z m := by
  obtain ⟨hl, e, he⟩ := DualSimples.exists_partition_lattice_and_equiv hn
  rw [betweenOneDelta_eq_simples] at *
  obtain ⟨⟨j, hj⟩, ⟨m, hm⟩⟩ := hl (e ⟨x, hx⟩) (e ⟨y, hy⟩)
  obtain ⟨j, rfl⟩ := e.surjective j
  obtain ⟨m, rfl⟩ := e.surjective m
  refine ⟨⟨j, j.2, (he _ j).1 (hj.1 (Or.inl rfl)), (he _ j).1 (hj.1 (Or.inr rfl)),
      fun z hz h1 h2 => (he j ⟨z, hz⟩).1 (hj.2 ?_)⟩,
    ⟨m, m.2, (he m _).1 (hm.1 (Or.inl rfl)), (he m _).1 (hm.1 (Or.inr rfl)),
      fun z hz h1 h2 => (he ⟨z, hz⟩ m).1 (hm.2 ?_)⟩⟩
  · rintro _ (rfl | rfl)
    exacts [(he _ ⟨z, hz⟩).2 h1, (he _ ⟨z, hz⟩).2 h2]
  · rintro _ (rfl | rfl)
    exacts [(he ⟨z, hz⟩ _).2 h1, (he ⟨z, hz⟩ _).2 h2]

/-- Property. On any number of strands the complement `x ↦ x⁻¹ δ` reverses the prefix order on
the interval between `1` and `δ`: the lattice is self-dual. -/
theorem dualPrefixLE_complement {x y : BraidGroup n} (hx : x ∈ betweenOneDelta n)
    (hy : y ∈ betweenOneDelta n) :
    x⁻¹ * dualGarside n ∈ betweenOneDelta n ∧
      (dualPrefixLE (y⁻¹ * dualGarside n) (x⁻¹ * dualGarside n) ↔ dualPrefixLE x y) := by
  rw [betweenOneDelta_eq_simples] at *
  exact ⟨DualSimples.complement_mem_simples hx, DualSimples.complement_le_iff hx hy⟩

/-- Value. The interval between `1` and `δ` is a copy of the noncrossing partitions of `n` points,
ordered by refinement, the rank being `n` less the number of blocks. -/
theorem exists_equiv_noncrossingPartition (hn : 0 < n) :
    ∃ e : betweenOneDelta n ≃ NoncrossingPartition n,
      (∀ s t, e s ≤ e t ↔ dualPrefixLE (s : BraidGroup n) t) ∧
      ∀ s : betweenOneDelta n, dualRank (s : BraidGroup n) + Nat.card (Quotient (e s).1) = n := by
  rw [betweenOneDelta_eq_simples]
  exact DualSimples.exists_equiv_noncrossingPartition hn

/-- The simplices are exactly the translates of the non-empty chains of the interval between `1`
and `δ`, the source's complex of chains of noncrossing partitions. -/
theorem mem_faces_iff_translate {t : Finset (BraidGroup n)} :
    t ∈ (dualComplex n).faces ↔ t.Nonempty ∧
      (∀ x ∈ t, ∀ y ∈ t, dualPrefixLE x y ∨ dualPrefixLE y x) ∧
        ∃ g : BraidGroup n, ∀ x ∈ t, g⁻¹ * x ∈ betweenOneDelta n := by
  constructor
  · rintro ⟨htot, a, ha, b, hb, hbet, hab⟩
    refine ⟨⟨a, ha⟩, htot, a, fun x hx => ?_⟩
    rw [betweenOneDelta_eq_simples]
    exact mem_simples_of_between hab (dualPrefixLE_refl a) (hbet x hx).1 (hbet x hx).2
  · rintro ⟨hne, htot, g, hg⟩
    obtain ⟨a, ha, hle⟩ := exists_least_of_chain hne htot
    obtain ⟨b, hb, hge⟩ := exists_greatest_of_chain hne htot
    refine ⟨htot, a, ha, b, hb, fun x hx => ⟨hle x hx, hge x hx⟩, ?_⟩
    have hgb := hg b hb
    rw [betweenOneDelta_eq_simples] at hgb
    exact mem_simples_of_between hgb (by simpa [dualPrefixLE] using (hg a ha).1) (hle b hb)
      (dualPrefixLE_refl b)

/-- A simplex has no two incomparable vertices: `σ₁` and `σ₂` on three strands span none. -/
theorem pair_σ_notMem [DecidableEq (BraidGroup 3)] :
    ({σ 0, σ 1} : Finset (BraidGroup 3)) ∉ (dualComplex 3).faces := by
  intro h
  have h0 : ∀ x y : BraidGroup 3, height x = height y →
      dualPrefixLE x y → x = y := fun x y e hle =>
    inv_mul_eq_one.1 (DualGarside.eq_one_of_exponentSum_eq_zero hle
      ((height_div x y).trans (sub_eq_zero.2 e.symm)))
  have e : height (σ 0 : BraidGroup 3) = height (σ 1 : BraidGroup 3) := by
    simp [height]
  rcases h.1 (σ 0) (by simp) (σ 1) (by simp) with hle | hle
  · exact DualThree.σ_zero_ne_σ_one (h0 _ _ e hle)
  · exact DualThree.σ_zero_ne_σ_one (h0 _ _ e.symm hle).symm

/-- A pair `g ≼ h` spans a simplex when `g⁻¹ * h` is simple. -/
theorem pair_mem [DecidableEq (BraidGroup n)] {g h : BraidGroup n}
    (hs : g⁻¹ * h ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    ({g, h} : Finset (BraidGroup n)) ∈ (dualComplex n).faces := by
  refine ⟨fun x hx y hy => ?_, g, by simp, h, by simp, fun x hx => ?_, hs⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl (dualPrefixLE_refl _)
    · exact Or.inl hs.1
    · exact Or.inr hs.1
    · exact Or.inl (dualPrefixLE_refl _)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨dualPrefixLE_refl _, hs.1⟩
    · exact ⟨hs.1, dualPrefixLE_refl _⟩

/-- The chain `1 ≺ σ₁ ≺ δ` spans a triangle. -/
theorem triangle_mem [DecidableEq (BraidGroup n)] (i : Fin (n - 1)) :
    ({1, σ i, dualGarside n} : Finset (BraidGroup n)) ∈ (dualComplex n).faces := by
  have h1 : dualPrefixLE 1 (σ i) := (one_le_σ i).1
  have h2 : dualPrefixLE (σ i) (dualGarside n) := (dual_σ_mem_simples i).2
  have h3 : dualPrefixLE 1 (dualGarside n) := dualPrefixLE_trans h1 h2
  refine ⟨fun x hx y hy => ?_, 1, by simp, dualGarside n, by simp, fun x hx => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp only [dualPrefixLE_refl, h1, h2, h3, or_true, true_or]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨by first | exact dualPrefixLE_refl _ | assumption,
      by first | exact dualPrefixLE_refl _ | assumption⟩
  · simpa using dual_dualGarside_mem_simples n

/-- `1` and `δ²` do not span an edge. -/
theorem pair_delta_sq_notMem [DecidableEq (BraidGroup n)] (hn : 2 ≤ n) :
    ({1, dualGarside n ^ 2} : Finset (BraidGroup n)) ∉ (dualComplex n).faces := by
  rintro ⟨-, a, ha, b, hb, hbet, hab⟩
  have h1 := hbet 1 (by simp)
  have h2 := hbet (dualGarside n ^ 2) (by simp)
  have e1 := natCast_length h1.1
  have e2 := natCast_length h2.2
  have e3 : height b - height a ≤ (n - 1 : ℕ) := by
    have := natCast_length (show dualPrefixLE b (a * dualGarside n) by
      have := hab.2; rwa [dualPrefixLE, show b⁻¹ * (a * dualGarside n) =
        (a⁻¹ * b)⁻¹ * dualGarside n by group])
    have hd : height (a * dualGarside n) = height a + (n - 1 : ℕ) := by
      rw [height, map_mul, toAdd_mul, DualGarside.toAdd_exponentSum_dualGarside]
      rfl
    omega
  have hd2 : height (dualGarside n ^ 2) = 2 * ((n - 1 : ℕ) : ℤ) := by
    rw [height, map_pow, toAdd_pow, DualGarside.toAdd_exponentSum_dualGarside, nsmul_eq_mul]
    rfl
  have h0 : height (1 : BraidGroup n) = 0 := by simp [height]
  omega

/-- The vertex at a braid, as a point of the complex. -/
noncomputable def vertex (g : BraidGroup n) : OrthoschemeComplex n :=
  Geometry.OrthoschemeComplex.vertex (dualComplex n) dualRank g

/-- Every braid is a point of the complex. -/
theorem exists_weight_single (g : BraidGroup n) :
    ∃ p : OrthoschemeComplex n, p.weight = Finsupp.single g 1 :=
  ⟨vertex g, rfl⟩

/-- The action moves vertices by left multiplication. -/
theorem smul_vertex (g h : BraidGroup n) : g • vertex h = vertex (g * h) := by
  apply Geometry.OrthoschemeComplex.Point.ext
  exact Finsupp.embDomain_single _ _ _

/-- The action carries the point at a braid `h` to the point at `g * h`. -/
theorem smul_weight_single (g h : BraidGroup n) (p : OrthoschemeComplex n)
    (hp : p.weight = Finsupp.single h 1) : (g • p).weight = Finsupp.single (g * h) 1 := by
  show p.weight.embDomain _ = _
  rw [hp]
  exact Finsupp.embDomain_single _ _ _

/-- The rank is a rank function: a difference of ranks is a length in band generators. -/
theorem dualRank_sub_eq_length {g h : BraidGroup n} (hle : dualPrefixLE g h) :
    dualRank h - dualRank g = (Garside.positiveLength (bandGenerators n) (g⁻¹ * h) : ℤ) :=
  (natCast_length hle).symm

/-- The ranks in a simplex differ by at most `n - 1`. -/
theorem dualRank_le_add (t : Finset (BraidGroup n)) (ht : t ∈ (dualComplex n).faces)
    (v : BraidGroup n) (hv : v ∈ t) (w : BraidGroup n) (hw : w ∈ t) :
    dualRank w ≤ dualRank v + (n - 1 : ℕ) := by
  obtain ⟨-, a, ha, b, hb, hbet, hab⟩ := ht
  have e1 := dualRank_sub_eq_length (hbet v hv).1
  have e2 := dualRank_sub_eq_length (hbet w hw).2
  have e3 := dualRank_sub_eq_length (show dualPrefixLE b (a * dualGarside n) by
    have := hab.2; rwa [dualPrefixLE, show b⁻¹ * (a * dualGarside n) =
      (a⁻¹ * b)⁻¹ * dualGarside n by group])
  have hd : dualRank (a * dualGarside n) = dualRank a + (n - 1 : ℕ) := by
    rw [dualRank, map_mul, toAdd_mul, DualGarside.toAdd_exponentSum_dualGarside]
    rfl
  omega

/-- Value. An edge `g ≼ h` of the complex is a segment of length exactly `√k`, where `k` is the
length of `g⁻¹ * h`. -/
theorem stepLength_vertex {g h : BraidGroup n}
    (hs : g⁻¹ * h ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    stepLength (vertex g) (vertex h) =
      ENNReal.ofReal √(Garside.positiveLength (bandGenerators n) (g⁻¹ * h)) := by
  classical
  have e := dualRank_sub_eq_length hs.1
  refine (stepLength_eq (K := dualComplex n) (rank := dualRank) (pair_mem hs)
    (by simp [vertex]) (by simp [vertex])).trans (congrArg ENNReal.ofReal ?_)
  refine (coordDist_vertex (K := dualComplex n) (rank := dualRank) (by omega)).trans ?_
  rw [← Int.cast_sub, e, Int.cast_natCast]

/-- An edge bounds the distance of its ends by the square root of its length. -/
theorem edist_vertex_le {g h : BraidGroup n}
    (hs : g⁻¹ * h ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    edist (vertex g) (vertex h) ≤
      ENNReal.ofReal √(Garside.positiveLength (bandGenerators n) (g⁻¹ * h)) :=
  iInf_le_of_le [] (stepLength_vertex hs).le

/-- Value. The edge from `g` to `g * s`, `s` simple of rank `k`, has length exactly `√k` in the
length metric, on any number of strands: no path through other simplices is shorter. -/
theorem edist_vertex_eq (g : BraidGroup n) {s : BraidGroup n}
    (hs : s ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    edist (vertex g) (vertex (g * s)) = ENNReal.ofReal √(dualRank s : ℝ) :=
  edist_vertex_mul_simple g hs

/-- Property. Every simplex keeps the Euclidean distances of its orthoscheme in the length
metric: no path through other simplices is shorter. -/
theorem edist_eq_coordDist {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces)
    {p q : OrthoschemeComplex n} (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    edist p q = ENNReal.ofReal (coordDist p q) :=
  edist_eq_coordDist_of_subset ht hp hq

/-- Property. It is a complete metric space. -/
theorem isMetric_and_completeSpace :
    (∀ p q : OrthoschemeComplex n, edist p q = 0 → p = q) ∧
      CompleteSpace (OrthoschemeComplex n) :=
  ⟨fun _ _ => eq_of_edist_eq_zero, completeSpace⟩

/-- Property. It is the universal cover it claims to be: every covering of it has a continuous
section through each point, and the braids move the vertices freely and transitively. -/
theorem covering_section_and_vertices {E : Type*} [TopologicalSpace E]
    {π : E → OrthoschemeComplex n} (hπ : IsCoveringMap π) (e : E) :
    (∃ s : OrthoschemeComplex n → E, Continuous s ∧ (∀ q, π (s q) = q) ∧ s (π e) = e) ∧
      ∀ g h : BraidGroup n, ∃! k : BraidGroup n, k • vertex g = vertex h := by
  refine ⟨exists_continuous_section hπ e, fun g h => ⟨h * g⁻¹, ?_, fun k hk => ?_⟩⟩
  · show (h * g⁻¹) • vertex g = vertex h
    rw [smul_vertex, inv_mul_cancel_right]
  · replace hk : k • vertex g = vertex h := hk
    rw [smul_vertex] at hk
    have hw := congrArg (fun p : OrthoschemeComplex n => p.weight) hk
    change Finsupp.single (k * g) (1 : ℝ) = Finsupp.single h 1 at hw
    rw [← (Finsupp.single_left_injective one_ne_zero hw), mul_inv_cancel_right]

/-- A vertex is at finite distance from any point whose simplex contains it. -/
theorem edist_vertex_ne_top (p : OrthoschemeComplex n) {g : BraidGroup n}
    (hg : g ∈ p.weight.support) : edist (vertex g) p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (edist_le_coordDist (K := dualComplex n)
    (rank := dualRank) p.support_mem (by simpa [vertex] using hg) subset_rfl)

/-- Translation shifts the places of the coordinates. -/
theorem coord_smul (g : BraidGroup n) (p : OrthoschemeComplex n) (i : ℤ) :
    coord (g • p) i = coord p (i - dualRank g) := by
  show (Finsupp.embDomain _ _).sum _ = _
  rw [Finsupp.sum_embDomain]
  refine Finsupp.sum_congr fun x _ => if_congr ?_ rfl rfl
  simp only [Function.Embedding.coeFn_mk, dualRank, map_mul, toAdd_mul]
  omega

/-- Left multiplication does not increase segments. -/
theorem stepLength_smul_le (g : BraidGroup n) (p q : OrthoschemeComplex n) :
    stepLength (g • p) (g • q) ≤ stepLength p q := by
  classical
  by_cases h : ∃ t ∈ (dualComplex n).faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t
  · obtain ⟨t, ht, hp, hq⟩ := h
    have hsub : ∀ r : OrthoschemeComplex n, r.weight.support ⊆ t →
        (g • r).weight.support ⊆ t.image (g * ·) := fun r hr => by
      show (Finsupp.embDomain _ _).support ⊆ _
      rw [Finsupp.support_embDomain, Finset.map_eq_image]
      exact Finset.image_subset_image hr
    rw [stepLength_eq ht hp hq,
      stepLength_eq (dualComplex_smul_mem g ht) (hsub p hp) (hsub q hq)]
    refine (congrArg ENNReal.ofReal ?_).le
    simp only [coordDist, coord_smul]
    congr 1
    exact finsum_comp_equiv (Equiv.subRight (dualRank g))
      (f := fun i => (coord p i - coord q i) ^ 2)
  · exact le_top.trans (if_neg h).ge

/-- The braid group acts by isometries. -/
theorem isometry_smul (g : BraidGroup n) :
    Isometry fun p : OrthoschemeComplex n => g • p := by
  have key : ∀ (h : BraidGroup n) (p q : OrthoschemeComplex n),
      edist (h • p) (h • q) ≤ edist p q := fun h p q =>
      le_iInf fun (l : List (OrthoschemeComplex n)) => by
    refine iInf_le_of_le
      (List.map (fun r : OrthoschemeComplex n => (h • r : OrthoschemeComplex n)) l) ?_
    induction l generalizing p with
    | nil => exact stepLength_smul_le h p q
    | cons r l ih => exact add_le_add (stepLength_smul_le h p r) (ih r)
  intro p q
  refine le_antisymm (key g p q) ?_
  simpa using key g⁻¹ (g • p) (g • q)

/-- Any two points are at finite distance. -/
theorem edist_ne_top (p q : OrthoschemeComplex n) : edist p q ≠ ⊤ := by
  have hgen : ∀ h : BraidGroup n, edist (vertex 1) (vertex h) ≠ ⊤ := by
    intro h
    have hmem : h ∈ Subgroup.closure (bandGenerators n) := by
      rw [DualGarside.closure_bandGenerators_eq_top]; trivial
    induction hmem using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨t, s, hst, rfl⟩ := hx
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (edist_vertex_le ?_)
      simpa using dual_band_mem_simples hst
    | one => simp
    | mul x y _ _ hx hy =>
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, ?_⟩)
        (edist_triangle _ (vertex x) _)
      have := (isometry_smul x).edist_eq (vertex 1) (vertex y)
      simp only [smul_vertex, mul_one] at this
      rwa [this]
    | inv x _ hx =>
      have := (isometry_smul x⁻¹).edist_eq (vertex 1) (vertex x)
      simp only [smul_vertex, mul_one, inv_mul_cancel] at this
      rw [edist_comm, this]
      exact hx
  have hne : ∀ r : OrthoschemeComplex n, ∃ g, g ∈ r.weight.support := fun r => by
    obtain ⟨-, a, ha, -⟩ := mem_dualComplex_iff.1 r.support_mem
    exact ⟨a, ha⟩
  obtain ⟨g, hg⟩ := hne p
  obtain ⟨h, hh⟩ := hne q
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨?_, ?_⟩, hgen h⟩, edist_vertex_ne_top q hh⟩) (?_ : edist p q ≤ edist p (vertex g) +
      edist (vertex g) (vertex 1) + edist (vertex 1) (vertex h) + edist (vertex h) q)
  · rw [edist_comm]; exact edist_vertex_ne_top p hg
  · rw [edist_comm]; exact hgen g
  · exact (edist_triangle4 p (vertex 1) (vertex h) q).trans
      (add_le_add_left (add_le_add_left (edist_triangle _ _ _) _) _)

/-- The average rank moves by at most `√(n - 1)` times the distance. -/
theorem abs_height_sub_le_edist (p q : OrthoschemeComplex n) :
    ENNReal.ofReal
        (|Geometry.OrthoschemeComplex.height p - Geometry.OrthoschemeComplex.height q| /
          √(n - 1 : ℕ))
      ≤ edist p q :=
  abs_height_sub_div_le_edist (n - 1) dualRank_le_add p q

/-- From `1` to `δ` the distance is exactly `√(n - 1)`, the diagonal of the orthoscheme. -/
theorem edist_one_dualGarside :
    edist (vertex (1 : BraidGroup n)) (vertex (dualGarside n)) =
      ENNReal.ofReal √(n - 1 : ℕ) := by
  refine le_antisymm ?_ (le_trans (le_of_eq ?_) (abs_height_sub_le_edist _ _))
  · refine (edist_vertex_le (by simpa using dual_dualGarside_mem_simples n)).trans_eq ?_
    rw [inv_one, one_mul, dual_positiveLength_dualGarside]
  · congr 1
    simp [Geometry.OrthoschemeComplex.height, vertex, Geometry.OrthoschemeComplex.vertex,
      dualRank, DualGarside.toAdd_exponentSum_dualGarside]

/-- Value. The orthoschemes fit together into columns, each a product with a line: the vertices
`g δᵏ` lie on a straight line of the metric, `√(n - 1)` apart. -/
theorem edist_vertex_dualGarside_zpow (g : BraidGroup n) (k : ℤ) :
    edist (vertex g) (vertex (g * dualGarside n ^ k)) =
      ENNReal.ofReal (|(k : ℝ)| * √(n - 1 : ℕ)) := by
  have hup : ∀ (m : ℕ) (x : BraidGroup n),
      edist (vertex x) (vertex (x * dualGarside n ^ m)) ≤
        ENNReal.ofReal (m * √(n - 1 : ℕ)) := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      refine (edist_triangle _ (vertex (x * dualGarside n ^ m)) _).trans ?_
      rw [Nat.cast_succ, add_one_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add ih (le_of_eq ?_)
      rw [pow_succ, ← mul_assoc]
      simpa only [smul_vertex, mul_one] using
        ((isometry_smul (x * dualGarside n ^ m)).edist_eq (vertex 1)
          (vertex (dualGarside n))).trans edist_one_dualGarside
  refine le_antisymm ?_ ((le_of_eq ?_).trans (abs_height_sub_le_edist _ _))
  · obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using hup m g
    · rw [edist_comm]
      simpa using hup m (g * (dualGarside n ^ m)⁻¹)
  · congr 1
    have hh : height (g * dualGarside n ^ k) = height g + k * (n - 1 : ℕ) := by
      simp [height, map_mul, map_zpow, DualGarside.toAdd_exponentSum_dualGarside]
    have e : ∀ x : BraidGroup n,
        Geometry.OrthoschemeComplex.height (vertex x) = (height x : ℝ) := fun x => by
      simp [Geometry.OrthoschemeComplex.height, vertex, Geometry.OrthoschemeComplex.vertex,
        dualRank, height]
    rw [e, e, hh]
    push_cast
    rw [sub_add_cancel_left, abs_neg, abs_mul, Nat.abs_cast,
      mul_div_assoc, Real.div_sqrt]

/-- Property. The columns make the complex a metric product of its slice at height `0` and a
line, with the Euclidean rule for distances: the vertices `g δᵏ` of one column lie over one point
of the slice, `√(n - 1)` apart on the line, as the lattice of `n` points has rank `n - 1`. -/
theorem splits_as_product (hn : 2 ≤ n) :
    ∃ e : OrthoschemeComplex n ≃
        {p : OrthoschemeComplex n // Geometry.OrthoschemeComplex.height p = 0} × ℝ,
      (∀ p q, edist p q = ENNReal.ofReal √((edist (e p).1.1 (e q).1.1).toReal ^ 2 +
        ((e p).2 - (e q).2) ^ 2)) ∧
      ∀ (g : BraidGroup n) (k : ℤ),
        e (vertex (g * dualGarside n ^ k)) =
          ((e (vertex g)).1, (e (vertex g)).2 + k * √(n - 1 : ℕ)) :=
  FurtherTheory.OrthoschemeSplitting.exists_equiv_slice_prod hn

/-- Example. Columns: in the translates `x δᵏ` of the vertices of a simplex every finite set whose
heights spread over at most `n - 1` is again a simplex. So a maximal chain runs on to a bi-infinite
sequence in which any `n` consecutive braids are the corners of an orthoscheme. -/
theorem column_faces {t u : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces)
    (hu : u.Nonempty) (hut : ∀ x ∈ u, ∃ y ∈ t, ∃ k : ℤ, x = y * dualGarside n ^ k)
    (hb : ∀ x ∈ u, ∀ y ∈ u, dualRank y ≤ dualRank x + (n - 1 : ℕ)) :
    u ∈ (dualComplex n).faces :=
  (FurtherTheory.OrthoschemeSplitting.isColumn_orbit ht).mem_faces hu hut hb

/-- Example. On four strands the cross-section of a column is an equilateral triangle: projected to
height `0` along the diagonals, the ends `g` and `g s` of every edge with `s` of rank one or two
are `√(2/3)` apart. -/
theorem column_section_four :
    ∃ π : OrthoschemeComplex 4 → OrthoschemeComplex 4,
      (∀ p, Geometry.OrthoschemeComplex.height (π p) = 0) ∧
      (∀ p q, edist p q = ENNReal.ofReal √((edist (π p) (π q)).toReal ^ 2 +
        (Geometry.OrthoschemeComplex.height p - Geometry.OrthoschemeComplex.height q) ^ 2 / 3)) ∧
      ∀ (g : BraidGroup 4), π (vertex (g * dualGarside 4)) = π (vertex g) ∧
        ∀ s ∈ Garside.simples (bandGenerators 4) (dualGarside 4),
          dualRank s = 1 ∨ dualRank s = 2 →
            edist (π (vertex g)) (π (vertex (g * s))) = ENNReal.ofReal √(2 / 3) := by
  refine ⟨FurtherTheory.OrthoschemeSplitting.slice (by norm_num),
    FurtherTheory.OrthoschemeSplitting.height_slice _, fun p q => ?_,
    fun g => ⟨?_, fun s hs hk => ?_⟩⟩
  · rw [FurtherTheory.OrthoschemeSplitting.edist_eq_sqrt (by norm_num) p q]
    norm_num [FurtherTheory.OrthoschemeSplitting.width]
  · have h := FurtherTheory.OrthoschemeSplitting.flow_vertex (n := 4) (by norm_num) g 1
    rw [zpow_one] at h
    exact (congrArg (FurtherTheory.OrthoschemeSplitting.slice _) h).symm.trans
      (FurtherTheory.OrthoschemeSplitting.slice_flow _ _ _)
  have h := FurtherTheory.OrthoschemeSplitting.edist_eq_sqrt (n := 4) (by norm_num)
    (vertex g) (vertex (g * s))
  rw [edist_vertex_eq g hs, ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    Real.sqrt_inj (by rcases hk with e | e <;> norm_num [e]) (add_nonneg (sq_nonneg _)
      (div_nonneg (sq_nonneg _) (by norm_num [FurtherTheory.OrthoschemeSplitting.width])))] at h
  have hh : Geometry.OrthoschemeComplex.height (vertex g) -
      Geometry.OrthoschemeComplex.height (vertex (g * s)) = -(dualRank s : ℝ) := by
    simp [Geometry.OrthoschemeComplex.height, vertex, Geometry.OrthoschemeComplex.vertex,
      dualRank, map_mul]
  rw [hh] at h
  set d := edist (FurtherTheory.OrthoschemeSplitting.slice (by norm_num) (vertex g))
    (FurtherTheory.OrthoschemeSplitting.slice (by norm_num) (vertex (g * s)))
  have hd : d.toReal ^ 2 = 2 / 3 := by
    rcases hk with e | e <;> rw [e] at h <;>
      norm_num [FurtherTheory.OrthoschemeSplitting.width] at h <;> linarith
  rw [← hd, Real.sqrt_sq ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (OrthoschemeComplex.edist_lt_top _ _).ne]

/-- On two strands the points `1` and `δ` are one apart. -/
theorem edist_one_dualGarside_two :
    ∀ p q : OrthoschemeComplex 2, p.weight = Finsupp.single 1 1 →
      q.weight = Finsupp.single (dualGarside 2) 1 → edist p q = 1 := by
  intro p q hp hq
  obtain rfl : p = vertex 1 := Geometry.OrthoschemeComplex.Point.ext hp
  obtain rfl : q = vertex (dualGarside 2) := Geometry.OrthoschemeComplex.Point.ext hq
  simpa using edist_one_dualGarside (n := 2)

/-- On two strands the complex is a line with vertices one apart: the vertices `g` and `h` are
at the distance of their exponent sums. -/
theorem edist_vertex_two (g h : BraidGroup 2) :
    edist (vertex g) (vertex h) = ENNReal.ofReal |(height g : ℝ) - height h| := by
  refine le_antisymm ?_ ?_
  · have hup : ∀ (m : ℕ) (x : BraidGroup 2),
        edist (vertex x) (vertex (x * dualGarside 2 ^ m)) ≤ ENNReal.ofReal m := by
      intro m x
      induction m with
      | zero => simp
      | succ m ih =>
        refine (edist_triangle _ (vertex (x * dualGarside 2 ^ m)) _).trans ?_
        rw [Nat.cast_succ, ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
        refine add_le_add ih ((edist_vertex_le ?_).trans_eq ?_)
        · rw [show (x * dualGarside 2 ^ m)⁻¹ * (x * dualGarside 2 ^ (m + 1)) = dualGarside 2 by
            rw [pow_succ]; group]
          exact dual_dualGarside_mem_simples 2
        · rw [show (x * dualGarside 2 ^ m)⁻¹ * (x * dualGarside 2 ^ (m + 1)) = dualGarside 2 by
            rw [pow_succ]; group, dual_positiveLength_dualGarside]
          simp
    have hgen : ∀ x : BraidGroup 2, ∃ k : ℤ, x = dualGarside 2 ^ k := by
      intro x
      have hmem : x ∈ Subgroup.closure (bandGenerators 2) := by
        rw [DualGarside.closure_bandGenerators_eq_top]; trivial
      have hb : bandGenerators 2 ⊆ {dualGarside 2} := by
        rintro _ ⟨t, s, hst, rfl⟩
        obtain ⟨rfl, rfl⟩ : t = 1 ∧ s = 0 := by omega
        simp [band, dualGarside, descendingSegment, List.finRange]
      have := Subgroup.closure_mono hb hmem
      rw [← Subgroup.zpowers_eq_closure, Subgroup.mem_zpowers_iff] at this
      exact ⟨this.choose, this.choose_spec.symm⟩
    have hh : ∀ k : ℤ, height (dualGarside 2 ^ k) = k := fun k => by
      rw [height, toAdd_exponentSum_dualGarside_zpow]
      simp
    obtain ⟨k, rfl⟩ := hgen g
    obtain ⟨l, rfl⟩ := hgen h
    rw [hh, hh]
    rcases le_total k l with hkl | hlk
    · refine (le_of_eq ?_).trans ((hup (l - k).toNat (dualGarside 2 ^ k)).trans ?_)
      · rw [← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega)]
        congr 3; ring
      · apply ENNReal.ofReal_le_ofReal
        rw [abs_of_nonpos (by exact_mod_cast (by omega : k - l ≤ 0)),
          ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
        push_cast; linarith
    · rw [edist_comm]
      refine (le_of_eq ?_).trans ((hup (k - l).toNat (dualGarside 2 ^ l)).trans ?_)
      · rw [← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega)]
        congr 3; ring
      · apply ENNReal.ofReal_le_ofReal
        rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ k - l)),
          ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
        push_cast; linarith
  · refine le_trans (le_of_eq ?_) (abs_height_sub_le_edist (vertex g) (vertex h))
    congr 1
    simp [Geometry.OrthoschemeComplex.height, vertex, Geometry.OrthoschemeComplex.vertex,
      dualRank, height]

/-- Property. The metric that the space itself carries is the orthoscheme metric: in it the edge
from `g` to `g * s`, `s` simple of rank `k`, has length `√k` and distinct points are apart. -/
theorem edist_str_vertex_eq :
    (∀ (g : BraidGroup n) {s : BraidGroup n},
      s ∈ Garside.simples (bandGenerators n) (dualGarside n) →
        (Braid.OrthoschemeComplex n).str.edist (vertex g) (vertex (g * s)) =
          ENNReal.ofReal √(dualRank s : ℝ)) ∧
      ∀ p q : OrthoschemeComplex n,
        (Braid.OrthoschemeComplex n).str.edist p q = 0 → p = q :=
  ⟨fun g _ hs => edist_vertex_eq g hs, fun _ _ => eq_of_edist_eq_zero⟩

/-- Property. The metric that the space carries and the one found on its points agree. -/
theorem edist_str_eq (p q : OrthoschemeComplex n) :
    (Braid.OrthoschemeComplex n).str.edist p q = edist p q :=
  rfl

/-- Property. The braid group acts freely on all points, so that it is the group of deck
transformations of the one-vertex complex below. -/
theorem smul_eq_self_iff (g : BraidGroup n) (p : OrthoschemeComplex n) : g • p = p ↔ g = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, one_smul]⟩
  have hs := support_smul g p
  rw [h] at hs
  have hne : p.weight.support.Nonempty :=
    let ⟨_, a, ha, _⟩ := mem_dualComplex_iff.1 p.support_mem
    ⟨a, ha⟩
  have hg0 : dualRank g = 0 := by
    have hsum := congrArg (fun t : Finset (BraidGroup n) => ∑ x ∈ t, dualRank x) hs
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk, dualRank_mul,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have h0 : (p.weight.support.card : ℤ) * dualRank g = 0 := by linarith
    exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast (Finset.card_pos.2 hne).ne')
  obtain ⟨x, hx⟩ := hne
  have hgx : g * x ∈ p.weight.support := hs ▸ Finset.mem_map_of_mem _ hx
  exact mul_eq_right.1 (injOn_dualRank p.support_mem (Finset.mem_coe.2 hgx)
    (Finset.mem_coe.2 hx) (by rw [dualRank_mul, hg0, zero_add]))

/-- Property. The one-vertex complex below is compact: the translates of a compact set cover the
space, and the action is proper and by isometries. -/
theorem geometric_action :
    EMetric.IsGeometricAction (BraidGroup n) (OrthoschemeComplex n) :=
  isGeometricAction

/-- Property. It is a geodesic space: two points are the ends of a curve of constant speed equal
to their distance, so the space is path connected. -/
theorem exists_geodesic (p q : OrthoschemeComplex n) :
    ∃ γ : ℝ → OrthoschemeComplex n, γ 0 = p ∧ γ 1 = q ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
        edist (γ u) (γ w) = edist p q * ENNReal.ofReal |u - w| := by
  obtain ⟨γ, h0, h1, hγ⟩ := OrthoschemeComplex.hasGeodesics (n := n) p q
  refine ⟨γ, h0, h1, fun u hu w hw => ?_⟩
  let := OrthoschemeComplex.metricSpace n
  have e : ∀ a b : OrthoschemeComplex n, edist a b = ENNReal.ofReal (dist a b) := edist_dist
  rw [e (γ u), e p q, hγ u hu w hw, ENNReal.ofReal_mul dist_nonneg]

end Braid.OrthoschemeComplexSanity
