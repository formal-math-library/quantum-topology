/-
The labels and the loop functionals of the exponents of the classes of the auxiliary quadruple.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxLoops
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxSectors
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedSums

/-!
# Labels and loops of exponents

Points `w` with steps `m` read the label when the weighted sum of the values of every function at
them is its label; they read a loop when that sum is the increase across a graph on its fibre.  For
a class that is non-negative at the points the sums of its exponent are then those of its domain,
so they obey the identities of the labels and the loops.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.sum_exponent_label_eq_zero`: discs have label zero.
* `FloerAnalysis.Surgery.TriangleFrame.sum_exponent_loop_eq_zero`, `sum_exponent_loop_add`: loops.
* `FloerAnalysis.Surgery.TriangleFrame.lowCrossing_mem_iff_of_class`: the sectors.
* `FloerAnalysis.Surgery.TriangleFrame.sum_triangleExponent_upper`, `sum_triangleExponent_middle`,
  `sum_triangleExponent_longitude`, `sum_triangleExponent_meridian`: the lines of the triangles.
-/

open Set Filter Topology Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real
open FloerAnalysis.Degeneration (Gen Cls exponent)

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- **The four points are off the four families.** -/
theorem labelPoint_notMem (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    (j : Fin 4) : F.labelPoint ε j ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a) := by
  intro h
  obtain ⟨a, ha⟩ := mem_iUnion.1 h
  refine F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (A := univ)
    (mem_bands_of_coord (p := labelCoord j) (Or.inl (by fin_cases j <;> rfl))) ?_
    (mem_iUnion₂.2 ⟨a, mem_univ a, ha⟩)
  intro b _ m
  obtain ⟨e₀, e₁, e₂, e₃⟩ := labelCoord_values
  have e₄ : auxAlong 2 = 1 ∧ auxAcross 2 = 1 ∧ auxOffset 2 = 3 / 10 ∧ auxAlong 3 = 0 ∧
      auxAcross 3 = 1 ∧ auxOffset 3 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e₅ : auxAlong 0 = 1 ∧ auxAcross 0 = -1 ∧ auxOffset 0 = 7 / 20 ∧ auxAlong 1 = 1 ∧
      auxAcross 1 = 0 ∧ auxOffset 1 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  match b, j with
  | 0, 2 | 2, 1 | 3, 0 | 3, 1 | 1, 0 | 1, 1 | 1, 2 | 1, 3 =>
    refine ne_add_intCast_of_mem_Ioo 0 ?_ m
    norm_num [e₀, e₁, e₂, e₃, e₄, e₅]
  | 0, 0 | 0, 1 | 0, 3 | 2, 0 | 2, 2 | 2, 3 | 3, 2 | 3, 3 =>
    refine ne_add_intCast_of_mem_Ioo (-1) ?_ m
    norm_num [e₀, e₁, e₂, e₃, e₄, e₅]

variable [RiemannSurface S] [Nonempty S] {l : ℕ} {w : Fin l → S} {M : Type*} [AddCommGroup M]
  {m : Fin l → M}

/-- The sums of the exponent of a class of discs are those of its domain. -/
theorem exists_disc_sum (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    (hoff : ∀ k a, w k ∉ circleSet (F.auxFamilies hε hε' a)) {i j : Fin 4}
    {x y : Gen (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j)}
    (φ : Cls (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) x y)
    (hnn : ∀ k n, IsClassMultiplicity (range ∘ F.auxFamilies hε hε' i)
      (range ∘ F.auxFamilies hε hε' j) (w k) φ n → 0 ≤ n) :
    ∃ f : S → ℤ,
      (∀ u ∈ (circleSet (F.auxFamilies hε hε' i) ∪ circleSet (F.auxFamilies hε hε' j))ᶜ,
        ∀ u' ∈ connectedComponentIn
          (circleSet (F.auxFamilies hε hε' i) ∪ circleSet (F.auxFamilies hε hε' j))ᶜ u,
          f u' = f u) ∧
      HS.HasEdgeJumps f (F.auxFamilies hε hε' i) (circleSet (F.auxFamilies hε hε' j)) x.1 y.1 ∧
      HS.HasEdgeJumps f (F.auxFamilies hε hε' j) (circleSet (F.auxFamilies hε hε' i)) y.1 x.1 ∧
      ∑ k, exponent (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) w φ k • m k =
        ∑ k, f (w k) • m k := by
  obtain ⟨f, hf, hi, hj, hmult⟩ := Plus.exists_discDomain
    (F.isCurveFamily_auxFamilies hε hε' hε2 hr i) (F.isCurveFamily_auxFamilies hε hε' hε2 hr j) φ
  exact ⟨f, hf, hi, hj,
    Plus.sum_exponentOf_smul (fun k => hmult _ (hoff k i) (hoff k j)) hnn m⟩

omit [RiemannSurface S] [Nonempty S] in
/-- The two families of a pair are among those of a set that holds both. -/
theorem pair_subset_biUnion (hε : 0 < ε) (hε' : ε ≤ 1) {i j : Fin 4} {A : Set (Fin 4)}
    (hi : i ∈ A) (hj : j ∈ A) :
    circleSet (F.auxFamilies hε hε' i) ∪ circleSet (F.auxFamilies hε hε' j) ⊆
      ⋃ a ∈ A, circleSet (F.auxFamilies hε hε' a) :=
  union_subset (subset_biUnion_of_mem (u := fun a => circleSet (F.auxFamilies hε hε' a)) hi)
    (subset_biUnion_of_mem (u := fun a => circleSet (F.auxFamilies hε hε' a)) hj)

/-- **Discs have label zero.** -/
theorem sum_exponent_label_eq_zero (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4)
    (hr : ε ≤ F.radius) (hoff : ∀ k a, w k ∉ circleSet (F.auxFamilies hε hε' a))
    {m : Fin l → ℤ × ℤ} (hm : ∀ g : S → ℤ, ∑ k, g (w k) • m k = F.label ε g) {i j : Fin 4}
    (hij : i < j) {x y : Gen (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j)}
    (φ : Cls (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) x y)
    (hnn : ∀ k n, IsClassMultiplicity (range ∘ F.auxFamilies hε hε' i)
      (range ∘ F.auxFamilies hε hε' j) (w k) φ n → 0 ≤ n) :
    ∑ k, exponent (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) w φ k • m k = 0 := by
  obtain ⟨f, hf, hi, hj, hsum⟩ :=
    F.exists_disc_sum (m := m) hε hε' (by linarith) hr hoff φ hnn
  rw [hsum, hm]
  exact (F.label_of_disc hε hε' hε4 hr hij hf hi hj).1

/-- **No class joins the two sectors.** -/
theorem lowCrossing_mem_iff_of_class (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4)
    (hr : ε ≤ F.radius) {x y : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)}
    (φ : Cls (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2) x y) :
    F.lowCrossing ε ∈ SymmetricProductSpace.points x.1 ↔
      F.lowCrossing ε ∈ SymmetricProductSpace.points y.1 := by
  obtain ⟨f, hf, hi, hj, -⟩ := Plus.exists_discDomain
    (F.isCurveFamily_auxFamilies hε hε' (by linarith) hr 0)
    (F.isCurveFamily_auxFamilies hε hε' (by linarith) hr 2) φ
  exact (F.label_of_disc hε hε' hε4 hr (by decide) hf hi hj).2 rfl rfl

section Loops

variable {Λ : Type*} [CommRing Λ] {a a' : Fin l → Λ}

/-- **A loop does not see the discs off its family.** -/
theorem sum_exponent_loop_eq_zero (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8)
    (hr : ε ≤ F.radius) (hoff : ∀ k b, w k ∉ circleSet (F.auxFamilies hε hε' b)) {n : Fin t}
    {c : Fin 4} (ha : ∀ g : S → ℤ, ∑ k, g (w k) • a k = (F.loopJump ε n c g : Λ)) {i j : Fin 4}
    (hci : c ≠ i) (hcj : c ≠ j) {x y : Gen (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j)}
    (φ : Cls (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) x y)
    (hnn : ∀ k r, IsClassMultiplicity (range ∘ F.auxFamilies hε hε' i)
      (range ∘ F.auxFamilies hε hε' j) (w k) φ r → 0 ≤ r) :
    ∑ k, exponent (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) w φ k • a k = 0 := by
  obtain ⟨f, hf, -, -, hsum⟩ := F.exists_disc_sum (m := a) hε hε' (by linarith) hr hoff φ hnn
  rw [hsum, ha, F.loopJump_eq_zero hf hε hε' hε8 hr n (A := {b | b ≠ c})
    (F.pair_subset_biUnion hε hε' hci.symm hcj.symm) (fun h => h rfl), Int.cast_zero]

/-- **On the auxiliary family and the longitude the two loops are opposite.** -/
theorem sum_exponent_loop_add (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius)
    (hoff : ∀ k b, w k ∉ circleSet (F.auxFamilies hε hε' b)) {n : Fin t}
    (ha : ∀ g : S → ℤ, ∑ k, g (w k) • a k = (F.loopJump ε n 0 g : Λ))
    (ha' : ∀ g : S → ℤ, ∑ k, g (w k) • a' k = (F.loopJump ε n 3 g : Λ))
    {x y : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)}
    (φ : Cls (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) x y)
    (hnn : ∀ k r, IsClassMultiplicity (range ∘ F.auxFamilies hε hε' 0)
      (range ∘ F.auxFamilies hε hε' 3) (w k) φ r → 0 ≤ r) :
    ∑ k, exponent (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) w φ k • a k +
      ∑ k, exponent (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) w φ k • a' k = 0 := by
  obtain ⟨f, hf, -, -, hsum⟩ :=
    F.exists_disc_sum (m := fun k => a k + a' k) hε hε' (by linarith) hr hoff φ hnn
  simp only [smul_add, Finset.sum_add_distrib] at hsum
  rw [hsum, ha, ha', ← Int.cast_add,
    F.loopJump_zero_add_three hf hε hε' hε8 hr n (F.pair_subset_biUnion hε hε' (by simp) (by simp)),
    Int.cast_zero]

end Loops

/-- The sums of the exponent of a class of triangles are those of its domain. -/
theorem exists_triangle_sum (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    (hoff : ∀ k a, w k ∉ circleSet (F.auxFamilies hε hε' a)) {i j c : Fin 4}
    {x : Gen (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j)}
    {y : Gen (F.auxFamilies hε hε' j) (F.auxFamilies hε hε' c)}
    {v : Gen (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' c)}
    (ψ : TriangleClass (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' i))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' j))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' c)) x.1 y.1 v.1)
    (hnn : ∀ k n, IsTriangleMultiplicity (w k) ψ n → 0 ≤ n) :
    ∃ f : S → ℤ, HS.IsTriangleDomain (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j)
        (F.auxFamilies hε hε' c) x.1 y.1 v.1 f ∧
      ∑ k, Weighted.triangleExponent (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j)
        (F.auxFamilies hε hε' c) w ψ k • m k = ∑ k, f (w k) • m k := by
  obtain ⟨f, hf, hmult⟩ := Plus.exists_triangleDomain
    (F.isCurveFamily_auxFamilies hε hε' hε2 hr i) (F.isCurveFamily_auxFamilies hε hε' hε2 hr j)
    (F.isCurveFamily_auxFamilies hε hε' hε2 hr c) ψ
  exact ⟨f, hf,
    Plus.sum_exponentOf_smul (fun k => hmult _ (hoff k i) (hoff k j) (hoff k c)) hnn m⟩

variable {m : Fin l → ℤ × ℤ} (hm : ∀ g : S → ℤ, ∑ k, g (w k) • m k = F.label ε g)
include hm

/-- **Triangles of the three upper families have no second label.** -/
theorem sum_triangleExponent_upper (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius) (hoff : ∀ k a, w k ∉ circleSet (F.auxFamilies hε hε' a))
    {x : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)}
    {y : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3)}
    {v : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3)}
    (ψ : TriangleClass (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 1))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 2))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 3)) x.1 y.1 v.1)
    (hnn : ∀ k n, IsTriangleMultiplicity (w k) ψ n → 0 ≤ n) :
    (∑ k, Weighted.triangleExponent (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
      (F.auxFamilies hε hε' 3) w ψ k • m k).2 = 0 := by
  obtain ⟨f, hf, hsum⟩ := F.exists_triangle_sum (m := m) hε hε' hε2 hr hoff ψ hnn
  rw [hsum, hm]
  exact F.label_of_triangle_upper hε hε' hε2 hr hf

/-- **Triangles without the middle family have no first label.** -/
theorem sum_triangleExponent_middle (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius) (hoff : ∀ k a, w k ∉ circleSet (F.auxFamilies hε hε' a))
    {x : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)}
    {y : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3)}
    {v : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)}
    (ψ : TriangleClass (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 0))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 1))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 3)) x.1 y.1 v.1)
    (hnn : ∀ k n, IsTriangleMultiplicity (w k) ψ n → 0 ≤ n) :
    (∑ k, Weighted.triangleExponent (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 3) w ψ k • m k).1 = 0 := by
  obtain ⟨f, hf, hsum⟩ := F.exists_triangle_sum (m := m) hε hε' hε2 hr hoff ψ hnn
  rw [hsum, hm]
  exact F.label_of_triangle_middle hε hε' hε2 hr hf

/-- **Triangles without the longitude have equal labels.** -/
theorem sum_triangleExponent_longitude (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius) (hoff : ∀ k a, w k ∉ circleSet (F.auxFamilies hε hε' a))
    {x : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)}
    {y : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)}
    {v : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)}
    (ψ : TriangleClass (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 0))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 1))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 2)) x.1 y.1 v.1)
    (hnn : ∀ k n, IsTriangleMultiplicity (w k) ψ n → 0 ≤ n) :
    (∑ k, Weighted.triangleExponent (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
        (F.auxFamilies hε hε' 2) w ψ k • m k).1 -
      (∑ k, Weighted.triangleExponent (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
        (F.auxFamilies hε hε' 2) w ψ k • m k).2 = 0 := by
  obtain ⟨f, hf, hsum⟩ := F.exists_triangle_sum (m := m) hε hε' hε2 hr hoff ψ hnn
  rw [hsum, hm, F.label_of_triangle_longitude hε hε' hε2 hr hf, sub_self]

open scoped Classical in
/-- **Triangles without the meridian**: the sum of the labels tells the sector. -/
theorem sum_triangleExponent_meridian (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4)
    (hr : ε ≤ F.radius) (hoff : ∀ k a, w k ∉ circleSet (F.auxFamilies hε hε' a))
    {x : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)}
    {y : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3)}
    {v : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)}
    (ψ : TriangleClass (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 0))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 2))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 3)) x.1 y.1 v.1)
    (hnn : ∀ k n, IsTriangleMultiplicity (w k) ψ n → 0 ≤ n) :
    (∑ k, Weighted.triangleExponent (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)
        (F.auxFamilies hε hε' 3) w ψ k • m k).1 +
      (∑ k, Weighted.triangleExponent (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)
        (F.auxFamilies hε hε' 3) w ψ k • m k).2 =
      if F.lowCrossing ε ∈ SymmetricProductSpace.points x.1 then 0 else 1 := by
  obtain ⟨f, hf, hsum⟩ := F.exists_triangle_sum (m := m) hε hε' (by linarith) hr hoff ψ hnn
  rw [hsum, hm]
  obtain ⟨hlow, hhigh⟩ := F.label_of_triangle_meridian hε hε' hε4 hr hf
  split_ifs with h
  exacts [hlow h, hhigh h]

end FloerAnalysis.Surgery.TriangleFrame

end
