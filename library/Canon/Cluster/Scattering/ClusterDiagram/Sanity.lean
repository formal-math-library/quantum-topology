import Canon.Cluster.Scattering.ClassicalConsistent.Sanity
import Canon.Cluster.Scattering.ClusterDiagram
import Canon.Lemmas.Cluster.Scattering.EquivalentCriterion

/-!
# Tests for cluster scattering diagrams with multipliers

The basis dual to that of `N°`; for `d = 1` the cluster diagrams are the quantum cluster diagrams
for the quantum parameter `1`; the diagrams of type `A₁` and `A₂`, and diagrams that are not
cluster diagrams; diagrams with trivial walls are equivalent to the diagram without walls, and
the diagram of one line is not.  The diagram of type `B₂` with the multipliers `(1, 2)`, with its
four walls, is a cluster diagram; a line is equivalent to its two halves; for consistent diagrams
equivalence is equality of the wall functions at general points, so it is transitive.
-/

namespace Cluster.ClusterDiagramSanity

open Matrix Cluster.WallSanity Cluster.DiagramSanity Cluster.ConsistentSanity
  Cluster.ClassicalConsistentSanity Filter Topology

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

omit [DecidableEq ι] in
/-- The points `dualBasisPoint d g` are exactly the points of `M°`. -/
theorem isMultiplierExponent_iff_exists (d : ι → ℕ+) (m : ι → ℤ) :
    IsMultiplierExponent d m ↔ ∃ g, dualBasisPoint d g = m := by
  constructor
  · intro h
    have : ∀ i, ∃ g : ℤ, ((multiplierLcm d / d i : ℕ) : ℤ) * g = m i := by
      intro i
      obtain ⟨c, hc⟩ := h i
      refine ⟨c, mul_left_cancel₀ (a := ((d i : ℕ) : ℤ)) (by simp) ?_⟩
      rw [hc, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (dvd_multiplierLcm d i)]
    choose g hg using this
    exact ⟨g, funext hg⟩
  · rintro ⟨g, rfl⟩ i
    refine ⟨g i, ?_⟩
    rw [dualBasisPoint, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (dvd_multiplierLcm d i)]

omit [DecidableEq ι] in
/-- The coordinate at an exchangeable `j` is the value on `d j • e j`, the generator of
`ℝ≥0 e j ∩ N°`: the basis is dual to that of `N°`. -/
theorem dualNormalPairing_single_dualBasisPoint (d : ι → ℕ+) (g : ι → ℤ) (j : ex) :
    dualNormalPairing d (Finsupp.single j 1) (dualBasisPoint d g) = g j := by
  classical
  have hc : normalMultiplier d (Finsupp.single j 1) = (d j : ℕ) := by
    refine Nat.dvd_antisymm ((normalMultiplier_dvd_iff _ _ _).2 fun i => ?_) ?_
    · by_cases h : i = j
      · subst h
        simp
      · simp [Ne.symm h]
    · simpa using (normalMultiplier_dvd_iff d (Finsupp.single j 1) _).1 dvd_rfl j
  have hh : wallHeight (Finsupp.single j 1) (dualBasisPoint d g) =
      ((multiplierLcm d / d j : ℕ) : ℤ) * g j := by
    rw [show wallHeight (Finsupp.single j 1) (dualBasisPoint d g) =
        ∑ i : ex, dualBasisPoint d g i * ((Finsupp.single j 1 : ex →₀ ℕ) i : ℤ) from
        dotProduct_wallNormal_eq _ _]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    simp [dualBasisPoint]
  rw [dualNormalPairing, hc, hh, ← mul_assoc, ← Nat.cast_mul,
    Nat.mul_div_cancel' (dvd_multiplierLcm d j), Int.mul_ediv_cancel_left]
  simp only [ne_eq, Nat.cast_eq_zero, multiplierLcm, Finset.lcm_eq_zero_iff]
  rintro ⟨i, -, hi⟩
  exact (d i).ne_zero hi

/-- For type `B₂`, with the multipliers `(1, 2)`, the basis is `(2, 0)`, `(0, 1)`. -/
theorem dualBasisPoint_b2 (g : Fin 2 → ℤ) : dualBasisPoint b2d g = ![2 * g 0, g 1] := by
  funext i
  rw [dualBasisPoint, multiplierLcm_b2d]
  fin_cases i <;> simp [b2d]

/-- Link. For `d = 1` the cluster diagrams are the quantum cluster diagrams
(`Cluster.ScatteringDiagram.IsQuantumClusterDiagram`) for the quantum parameter `1`. -/
theorem isClusterDiagram_one_iff (𝔇 : ScatteringDiagram B k) :
    𝔇.IsClusterDiagram 1 ↔ 𝔇.IsQuantumClusterDiagram 1 :=
  ⟨fun h => ⟨(isConsistent_iff_isQuantumConsistent_one 𝔇).1 h.2.1, h.2.2⟩,
    fun h => ⟨(multipliers_one (B := B)).1, (isConsistent_iff_isQuantumConsistent_one 𝔇).2 h.1,
      h.2⟩⟩

/-- A consistent diagram is equivalent to itself. -/
theorem isEquivalent_self {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+} (h : 𝔇.IsConsistent d) :
    𝔇.IsEquivalent d 𝔇 :=
  fun γ hγ _ ν l l' hl hl' m hm => h γ γ hγ hγ rfl rfl ν l l' hl hl' m hm

/-- Equivalence is symmetric. -/
theorem isEquivalent_symm {𝔇 𝔇' : ScatteringDiagram B k} {d : ι → ℕ+}
    (h : 𝔇.IsEquivalent d 𝔇') : 𝔇'.IsEquivalent d 𝔇 :=
  fun γ hγ hγ' ν l l' hl hl' m hm => (h γ hγ' hγ ν l' l hl' hl m hm).symm

/-- Diagrams whose walls all have the function `1` are equivalent, whatever their supports. -/
theorem isEquivalent_of_series_eq_one (d : ι → ℕ+) {𝔇 𝔇' : ScatteringDiagram B k}
    (h : ∀ W ∈ 𝔇.walls, W.series = 1) (h' : ∀ W ∈ 𝔇'.walls, W.series = 1) :
    𝔇.IsEquivalent d 𝔇' := by
  intro γ _ _ ν l l' hl hl' m _
  have key : ∀ {𝔈 : ScatteringDiagram B k}, (∀ W ∈ 𝔈.walls, W.series = 1) →
      ∀ {l : List (ℝ × Wall B k)}, 𝔈.IsCrossingList γ ν.degree l → l = [] := by
    intro 𝔈 h𝔈 l hl
    refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    obtain ⟨-, -, hW, ⟨j, hj, -, hne⟩, -⟩ := (hl.2.2 x).1 hx
    rw [h𝔈 _ hW, PowerSeries.coeff_one, if_neg hj.ne'] at hne
    exact hne rfl
  rw [key h hl, key h' hl']

end General

section Examples

/-- Example. The diagram of type `A₁` with one frozen index. -/
theorem a1Diagram_isClusterDiagram : a1Diagram.IsClusterDiagram 1 :=
  (isClusterDiagram_one_iff _).2 (a1Diagram_isQuantumClusterDiagram 1)

/-- Example. The diagram of type `A₂`: the two lines and the ray of `(1, -1)`. -/
theorem a2Diagram_isClusterDiagram : a2Diagram.IsClusterDiagram 1 := by
  refine ⟨(multipliers_one (B := a2B)).1, a2Diagram_isConsistent, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact ⟨a2Wall1, by simp [a2Diagram, ofFinite], a2Wall1_isInitial⟩
    · exact ⟨a2Wall2, by simp [a2Diagram, ofFinite], a2Wall2_isInitial⟩
  · intro W hW h
    simp only [a2Diagram, ofFinite, Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with rfl | rfl | rfl
    · exact absurd a2Wall1_isInitial (h _)
    · exact absurd a2Wall2_isInitial (h _)
    · exact a2Wall3_not_isIncoming

/-- Non-examples. The diagram of type `A₂` is none for the multipliers `(1, 2)`, which its form
does not have; the two lines of type `A₂` alone and those of type `B₂` alone are not consistent;
the first line alone lacks an initial wall; and the ray of `(-1, 1)` is incoming. -/
theorem not_isClusterDiagram :
    ¬ a2Diagram.IsClusterDiagram b2d ∧ ¬ a2Initial.IsClusterDiagram 1 ∧
      ¬ b2Initial.IsClusterDiagram b2d ∧
      ¬ (ofFinite {a2Wall1} (Set.toFinite _)).IsClusterDiagram 1 ∧
      ¬ (ofFinite {a2Wall1, a2Wall2, a2Wall4} (Set.toFinite _)).IsClusterDiagram 1 :=
  ⟨fun h => hasMultipliers_b2.2 h.1,
    fun h => not_isQuantumClusterDiagram_a2Initial 1 ((isClusterDiagram_one_iff _).1 h),
    fun h => not_isConsistent_b2Initial.1 h.2.1,
    fun h => not_isQuantumClusterDiagram_a2Wall1 1 ((isClusterDiagram_one_iff _).1 h),
    fun h => not_isQuantumClusterDiagram_a2Wall4 1 ((isClusterDiagram_one_iff _).1 h)⟩

/-- Non-examples. The diagram of type `A₁` with one frozen index is a cluster diagram neither for the
multipliers `(1, 2)` nor for `(2, 1)`, although for both it is consistent and has its initial wall
and no other. The form does not have these multipliers: with `(1, 2)` it is not integral on
`N × (N_uf ∩ N°)`, and with `(2, 1)` not on `N_uf × N°`. -/
theorem not_isClusterDiagram_a1Diagram :
    ¬ a1Diagram.IsClusterDiagram ![1, 2] ∧ ¬ a1Diagram.IsClusterDiagram ![2, 1] := by
  have hD : multiplierLcm ![1, 2] = 2 ∧ multiplierLcm ![2, 1] = 2 := by decide
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h.1 1 ⟨0, Finset.mem_singleton_self 0⟩).2
    rw [hD.1] at this
    simp [a1B] at this
  · have := (h.1 1 ⟨0, Finset.mem_singleton_self 0⟩).1
    rw [hD.2] at this
    simp [a1B] at this

/-- A diagram of incoming walls only can fail to be a cluster diagram although it is consistent:
without walls the initial walls are missing. -/
theorem not_isClusterDiagram_empty :
    ¬ (ofFinite (∅ : Set (Wall a1B ℚ)) Set.finite_empty).IsClusterDiagram 1 := fun h =>
  not_isQuantumClusterDiagram_of_walls_eq_empty _ rfl 1 ((isClusterDiagram_one_iff _).1 h)

/-- Non-example. Beside the initial wall of type `A₁` a wall with the function `1` on the same line
is consistent, but it is incoming and not initial. -/
theorem not_isClusterDiagram_trivial_incoming :
    ¬ (ofFinite {a1Wall, { a1Wall with series := 1, series_constantCoeff := by simp }}
      (Set.toFinite _)).IsClusterDiagram 1 := by
  intro h
  set W : Wall a1B ℚ := { a1Wall with series := 1, series_constantCoeff := by simp } with hW
  refine h.2.2.2 W (by simp [ofFinite]) (fun j hj => ?_) ?_
  · have h1 := congrArg (PowerSeries.coeff 1) hj.2.2
    simp [hW] at h1
  · change (Int.cast ∘ wallExponent a1B a1e) ∈ a1Wall.support
    simp [a1Wall, mkWall, wallHyperplane, wallExponent, intPairing_eq_sum, a1B, a1e, wallNormal_apply,
      Matrix.mulVec, dotProduct]

/-- The diagram of one line with the function `1 + X` is not equivalent to the diagram without
walls: a path that crosses the line multiplies `z ^ (1, 0)` by `1 + X`. -/
theorem not_isEquivalent_lineDiagram :
    ¬ lineDiagram.IsEquivalent 1 (ofFinite (∅ : Set (Wall lineB ℚ)) Set.finite_empty) := by
  intro h
  obtain ⟨-, hadm, -, -, -, hl, -, hc, hc0⟩ := lineDiagram_isConsistent_crossPath
  obtain ⟨hsmooth, hne, -⟩ := id hadm
  have hadm' : (ofFinite (∅ : Set (Wall lineB ℚ)) Set.finite_empty).IsAdmissiblePath
      lineCrossPath := by
    refine ⟨hsmooth, hne, fun t _ => ?_, ?_, ?_, fun t _ W hW => absurd hW (Set.notMem_empty W)⟩ <;>
      simp [ScatteringDiagram.singularLocus, ScatteringDiagram.support, ofFinite]
  have hdeg : lineNormal.degree = 1 := by simp [lineNormal]
  have key := h lineCrossPath hadm hadm' lineNormal [(1 / 2, lineWall)] [] (by rw [hdeg]; exact hl)
    ⟨List.nodup_nil, List.Pairwise.nil, fun x => by simp [ofFinite]⟩ ![1, 0]
    ((multipliers_one (B := lineB)).2.1 _)
  rw [classicalPathOrderedProduct_one, classicalPathOrderedProduct_one, hc] at key
  rw [show MvPowerSeries.coeff lineNormal (pathOrderedProduct 1 lineCrossPath
      ([] : List (ℝ × Wall lineB ℚ)) ![1, 0]) = 0 by
    rw [Cluster.pathOrderedProduct_nil, coeff_lineNormal_one]] at key
  exact one_ne_zero key

end Examples

noncomputable section

section TypeB2

/-- Example. The diagram of type `B₂` with the multipliers `(1, 2)` is a cluster diagram: beside
the two lines it has the outgoing rays of `(1, -1)` and `(2, -1)`. -/
theorem b2Diagram_isClusterDiagram : b2Diagram.IsClusterDiagram b2d := by
  refine ⟨hasMultipliers_b2.1, b2Diagram_isConsistent, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact ⟨b2Wall1, Or.inl rfl, rfl, by simp [b2Wall1, mkWall, a2e], rfl⟩
    · exact ⟨b2Wall2, Or.inr (Or.inl rfl), rfl, by simp [b2Wall2, mkWall, a2e], rfl⟩
  · intro W hW h
    rcases hW with rfl | rfl | rfl | rfl
    · exact absurd ⟨rfl, by simp [b2Wall1, mkWall, a2e], rfl⟩ (h ⟨0, Finset.mem_univ 0⟩)
    · exact absurd ⟨rfl, by simp [b2Wall2, mkWall, a2e], rfl⟩ (h ⟨1, Finset.mem_univ 1⟩)
    · intro hin
      have := ((mem_b2Wall3_support _).1 hin).2
      norm_num [b2_wallExponent, b2Wall3, mkWall, a2e] at this
    · intro hin
      have := ((mem_b2Wall4_support _).1 hin).2
      norm_num [b2_wallExponent, b2Wall4, mkWall, a2e] at this

end TypeB2

section Split

/-- The half `x₁ ≥ 0` of the second line of type `B₂`. -/
def b2RightHalf : Wall b2B ℚ :=
  mkWall b2B b2B_skew b2B_injective (a2e 1) {![1, 0]} (1 + PowerSeries.X)
    (a2_gcd_eq_one 1 (by simp [a2e])) (by simp)
    ![1, 0] (by rw [a2_wallHyperplane]; simp [a2e]) (by simp [intPairing_eq_sum])

/-- The half `x₁ ≤ 0` of the second line of type `B₂`. -/
def b2LeftHalf : Wall b2B ℚ :=
  mkWall b2B b2B_skew b2B_injective (a2e 1) {![-1, 0]} (1 + PowerSeries.X)
    (a2_gcd_eq_one 1 (by simp [a2e])) (by simp)
    ![-1, 0] (by rw [a2_wallHyperplane]; simp [a2e]) (by simp [intPairing_eq_sum])

/-- The two halves make up the line and share only the origin. -/
theorem b2Halves_support (x : Fin 2 → ℝ) :
    (x ∈ b2RightHalf.support ↔ x 1 = 0 ∧ 0 ≤ x 0) ∧
      (x ∈ b2LeftHalf.support ↔ x 1 = 0 ∧ x 0 ≤ 0) := by
  simp [b2RightHalf, b2LeftHalf, mkWall, a2_wallHyperplane, a2e, intPairing_eq_sum]

/-- A wall split in two: the line with the function `1 + X` and the diagram of its two halves with
this function are equivalent, although no wall of one is a wall of the other. -/
theorem isEquivalent_split :
    (ofFinite {b2Wall2} (Set.toFinite _)).IsEquivalent b2d
      (ofFinite {b2RightHalf, b2LeftHalf} (Set.toFinite _)) := by
  intro γ hγ hγ' ν l l' hl hl' m _
  have hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬(γ t 0 = 0 ∧ γ t 1 = 0) := by
    intro t ht h
    refine hγ'.2.2.1 t ht (Or.inr (Set.mem_iUnion₂.2 ⟨b2RightHalf, Or.inl rfl,
      Set.mem_iUnion₂.2 ⟨b2LeftHalf, Or.inr rfl, ⟨?_, ?_⟩, ?_⟩⟩))
    · exact (b2Halves_support _).1.2 ⟨h.2, h.1.ge⟩
    · exact (b2Halves_support _).2.2 ⟨h.2, h.1.le⟩
    · have : b2RightHalf.support ∩ b2LeftHalf.support = {0} := by
        refine Set.eq_singleton_iff_unique_mem.2
          ⟨⟨(b2Halves_support _).1.2 (by simp), (b2Halves_support _).2.2 (by simp)⟩, fun y hy => ?_⟩
        have h1 := (b2Halves_support y).1.1 hy.1
        have h2 := (b2Halves_support y).2.1 hy.2
        funext i
        fin_cases i
        · simpa using le_antisymm h2.2 h1.2
        · simpa using h1.1
      rw [this, Submodule.span_zero_singleton, finrank_bot]
      simp
  have hnodup : ∀ {D : ScatteringDiagram b2B ℚ} {L : List (ℝ × Wall b2B ℚ)},
      D.IsCrossingList γ ν.degree L → (∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2 = y.2) →
      (L.map Prod.fst).Nodup := fun hL h =>
    List.Nodup.map_on (fun x hx y hy e => Prod.ext e (h x hx y hy e)) hL.1
  have huniq' : ∀ x ∈ l', ∀ y ∈ l', x.1 = y.1 → x.2 = y.2 := by
    intro x hx y hy e
    obtain ⟨hx0, hx1, hxW, -, hxs⟩ := (hl'.2.2 x).1 hx
    obtain ⟨-, -, hyW, -, hys⟩ := (hl'.2.2 y).1 hy
    rw [← e] at hys
    rcases hxW with hxW | hxW <;> rcases hyW with hyW | hyW <;>
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hxW hyW hxs hys
    · rw [hxW, hyW]
    · rw [hxW] at hxs; rw [hyW] at hys
      exact absurd ⟨le_antisymm ((b2Halves_support _).2.1 hys).2 ((b2Halves_support _).1.1 hxs).2,
        ((b2Halves_support _).1.1 hxs).1⟩ (hzero _ ⟨hx0.le, hx1.le⟩)
    · rw [hxW] at hxs; rw [hyW] at hys
      exact absurd ⟨le_antisymm ((b2Halves_support _).2.1 hxs).2 ((b2Halves_support _).1.1 hys).2,
        ((b2Halves_support _).2.1 hxs).1⟩ (hzero _ ⟨hx0.le, hx1.le⟩)
    · rw [hxW, hyW]
  have hmem : ∀ t, t ∈ l.map Prod.fst ↔ t ∈ l'.map Prod.fst := by
    intro t
    simp only [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h0, h1, hW, ⟨j, hj⟩, hs⟩ := (hl.2.2 x).1 hx
      rw [Set.mem_singleton_iff.1 hW] at hj
      rw [Set.mem_preimage, Set.mem_singleton_iff.1 hW, mem_b2Wall2_support] at hs
      rcases le_total 0 (γ x.1 0) with h | h
      · exact ⟨(x.1, b2RightHalf), (hl'.2.2 _).2 ⟨h0, h1, Or.inl rfl, ⟨j, hj⟩,
          (b2Halves_support _).1.2 ⟨hs, h⟩⟩, rfl⟩
      · exact ⟨(x.1, b2LeftHalf), (hl'.2.2 _).2 ⟨h0, h1, Or.inr rfl, ⟨j, hj⟩,
          (b2Halves_support _).2.2 ⟨hs, h⟩⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h0, h1, hW, ⟨j, hj⟩, hs⟩ := (hl'.2.2 x).1 hx
      rw [Set.mem_preimage] at hs
      rcases hW with (hW : x.2 = b2RightHalf) | (hW : x.2 = b2LeftHalf) <;> rw [hW] at hj hs
      · exact ⟨(x.1, b2Wall2), (hl.2.2 _).2 ⟨h0, h1, rfl, ⟨j, hj⟩,
          (mem_b2Wall2_support _).2 ((b2Halves_support _).1.1 hs).1⟩, rfl⟩
      · exact ⟨(x.1, b2Wall2), (hl.2.2 _).2 ⟨h0, h1, rfl, ⟨j, hj⟩,
          (mem_b2Wall2_support _).2 ((b2Halves_support _).2.1 hs).1⟩, rfl⟩
  have hn1 : (l.map Prod.fst).Nodup := hnodup hl fun x hx y hy _ =>
    (Set.mem_singleton_iff.1 ((hl.2.2 x).1 hx).2.2.1).trans
      (Set.mem_singleton_iff.1 ((hl.2.2 y).1 hy).2.2.1).symm
  have htimes : l.map Prod.fst = l'.map Prod.fst :=
    ((List.perm_ext_iff_of_nodup hn1 (hnodup hl' huniq')).2 hmem).eq_of_pairwise
      (fun a b _ _ h h' => le_antisymm h h') (List.pairwise_map.2 hl.2.1)
      (List.pairwise_map.2 hl'.2.1)
  have hcross : ∀ x ∈ l ++ l', ∀ σ : SignType, x.2.normal = a2e 1 ∧
      x.2.classicalCrossing b2d σ = b2Wall2.classicalCrossing b2d σ := by
    intro x hx σ
    rcases List.mem_append.1 hx with hx | hx
    · rw [Set.mem_singleton_iff.1 ((hl.2.2 x).1 hx).2.2.1]
      exact ⟨rfl, rfl⟩
    · rcases ((hl'.2.2 x).1 hx).2.2.1 with
        (hW : x.2 = b2RightHalf) | (hW : x.2 = b2LeftHalf) <;> rw [hW] <;> exact ⟨rfl, rfl⟩
  have key : ∀ L : List (ℝ × Wall b2B ℚ), (∀ x ∈ L, ∀ σ : SignType, x.2.normal = a2e 1 ∧
      x.2.classicalCrossing b2d σ = b2Wall2.classicalCrossing b2d σ) →
      classicalPathOrderedProduct b2d γ L =
        classicalPathOrderedProduct b2d γ ((L.map Prod.fst).map fun t => (t, b2Wall2)) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons x L ih =>
      simp only [List.map_cons, classicalPathOrderedProduct]
      obtain ⟨hn, hc⟩ := hL x List.mem_cons_self
        (SignType.sign (intPairing (wallNormal (a2e 1)) (deriv γ x.1)))
      rw [ih fun y hy => hL y (List.mem_cons_of_mem x hy), hn, hc]
      rfl
  rw [key l fun x hx => hcross x (List.mem_append_left _ hx),
    key l' fun x hx => hcross x (List.mem_append_right _ hx), htimes]

end Split

section Lemma19

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [Field k] [CharZero k] {𝔇 𝔇' 𝔇'' : ScatteringDiagram B k} {d : ι → ℕ+}

/-- Lemma 1.9 of the source for consistent diagrams: they are equivalent exactly when at every
general point of a hyperplane the products of their wall functions agree. -/
theorem isEquivalent_iff_wallFunctions (hd : HasMultipliers B d)
    (hB : ∀ i j : ex, B i j = -B j i) (h : 𝔇.IsConsistent d) (h' : 𝔇'.IsConsistent d) :
    𝔇.IsEquivalent d 𝔇' ↔ ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (Cluster.wallNormal n) y → 𝔇.wallFunctionAt n y = 𝔇'.wallFunctionAt n y :=
  ScatteringDiagram.isEquivalent_iff_wallFunctionAt hd hB h h'

/-- Equivalence of consistent diagrams is transitive. -/
theorem isEquivalent_trans (hd : HasMultipliers B d) (hB : ∀ i j : ex, B i j = -B j i)
    (h : 𝔇.IsConsistent d) (h' : 𝔇'.IsConsistent d) (h'' : 𝔇''.IsConsistent d)
    (e : 𝔇.IsEquivalent d 𝔇') (e' : 𝔇'.IsEquivalent d 𝔇'') : 𝔇.IsEquivalent d 𝔇'' :=
  (isEquivalent_iff_wallFunctions hd hB h h'').2 fun n hn y hy =>
    ((isEquivalent_iff_wallFunctions hd hB h h').1 e n hn y hy).trans
      ((isEquivalent_iff_wallFunctions hd hB h' h'').1 e' n hn y hy)

/-- Uniqueness: two cluster diagrams of one seed are equivalent. -/
theorem isEquivalent_of_isClusterDiagram (h : 𝔇.IsClusterDiagram d)
    (h' : 𝔇'.IsClusterDiagram d) : 𝔇.IsEquivalent d 𝔇' :=
  h.isEquivalent h'

end Lemma19

end

end Cluster.ClusterDiagramSanity
