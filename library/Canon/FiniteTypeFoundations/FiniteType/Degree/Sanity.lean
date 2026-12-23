/-
Tests for invariants of finite degree of cobordisms.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree
import Canon.FiniteTypeFoundations.FiniteType.YSurgery.Sanity
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedExample
import Canon.Lemmas.FiniteTypeFoundations.Topology.DegreeMono
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphClassSurgery
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.YFiltration
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DegreeOne.NonzeroClass
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests for invariants of finite degree

* Values: constants have every degree; an invariant of degree `0` does not change under surgery
  along a Y-graph.
* The invariants of degree at most `n` are closed under sums, negation and additive maps of the
  values.
* Those of degree at most `0` are exactly the ones unchanged by surgery along Y-graphs.
* The degree filtration increases.
* Link: on a Y-equivalence class, with rational values, degree at most `n` is vanishing on the
  step `n + 1` of the Y-filtration; a vector is of degree at most `n` when its coordinates are.
* Degree at most `1` is the vanishing of the second difference.
* Overlapping Y-graphs do not count: there is no surgery along a solid torus taken twice.
* Setting: in a Y-equivalence class the surgeries along disjoint Y-graphs have a result, so every
  alternating sum is tested.
* Non-example: on the Y-equivalence class of the cube, the indicator of the cube is not of degree
  at most `0`, as surgery along the Y-graph with twisted leaves changes the cube.
* Example: what depends on the linking matrix alone has degree at most `0`.
* Example: in genus three some rational invariant has degree at most `1` and not at most `0`.
-/

namespace FiniteTypeFoundations.DegreeSanity

noncomputable section

open Set Topology
open scoped Manifold

variable {g f : ℕ} {V : Type*} [AddCommGroup V] {S : Set (LagrangianClass g f)}

/-- A constant has degree at most `n` for every `n`: the signs cancel. -/
theorem isDegreeLE_const (n : ℕ) (a : V) : IsDegreeLE S n fun _ => a := by
  intro c M _ P G U κ R W _ _ _
  rw [← Finset.sum_smul, ← Finset.powerset_univ,
    Finset.sum_powerset_neg_one_pow_card_of_nonempty Finset.univ_nonempty, zero_smul]

/-- Sums of invariants of degree at most `n` have degree at most `n`. -/
theorem IsDegreeLE.add {n : ℕ} {v w : S → V} (hv : IsDegreeLE S n v) (hw : IsDegreeLE S n w) :
    IsDegreeLE S n fun c => v c + w c := by
  intro c M hM P G U κ R W hG hU hR
  simp only [smul_add, Finset.sum_add_distrib, hv c M hM P G U κ R W hG hU hR,
    hw c M hM P G U κ R W hG hU hR, add_zero]

/-- Negatives of invariants of degree at most `n` have degree at most `n`. -/
theorem IsDegreeLE.neg {n : ℕ} {v : S → V} (hv : IsDegreeLE S n v) :
    IsDegreeLE S n fun c => -v c := by
  intro c M hM P G U κ R W hG hU hR
  simp only [smul_neg, Finset.sum_neg_distrib, hv c M hM P G U κ R W hG hU hR, neg_zero]

/-- The sets of indices of a family with one member are the empty set and the whole. -/
theorem finset_fin_one (p : Finset (Fin 1)) : p = ∅ ∨ p = Finset.univ := by
  rcases p.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · exact Or.inl h
  · exact Or.inr (Finset.eq_univ_iff_forall.2 fun j => Subsingleton.elim i j ▸ hi)

/-- Surgery along no solid torus gives the cobordism back. -/
theorem isSurgeryAlong_self_of_isEmpty (M : Cobordism g f) (P : M.InteriorPiece) {ι : Type}
    [IsEmpty ι] (κ : ι → ℝ × ℂ → P.space.carrier) : M.IsSurgeryAlong P κ M :=
  isSurgeryRelBoundary_self_of_isEmpty _ _

/-- Surgery along a family with one member is surgery along that member. -/
theorem isSurgeryAlong_sigma_univ_iff {M N : Cobordism g f} {P : M.InteriorPiece}
    {β : Fin 1 → Type} (κ : ∀ i, β i → ℝ × ℂ → P.space.carrier) :
    M.IsSurgeryAlong P (fun x : (Σ i : (Finset.univ : Finset (Fin 1)), β i) => κ x.1 x.2) N ↔
      M.IsSurgeryAlong P (κ 0) N := by
  refine ⟨fun h => ?_, fun h => IsSurgeryRelBoundary.finOne (j := P.map) h⟩
  exact IsSurgeryRelBoundary.reindex (finOneSigmaEquiv β).symm h

/-- Value: an invariant of degree `0` does not change under surgery along a Y-graph. -/
theorem eq_of_isDegreeLE_zero {v : S → V} (h : IsDegreeLE S 0 v) {a b : S} {M N : Cobordism g f}
    (hM : Quot.mk _ M = a.1.1) (hN : Quot.mk _ N = b.1.1) (hMN : M.IsYGraphSurgery N) :
    v b = v a := by
  obtain ⟨P, G, hG, U, κ, hκ, hMN⟩ := hMN
  let R : Finset (Fin (0 + 1)) → Cobordism g f := fun p => if p = ∅ then M else N
  let W : Finset (Fin (0 + 1)) → S := fun p => if p = ∅ then a else b
  have h' := h a M hM P (fun _ => G) (fun _ => U) (fun _ => κ) R W (fun _ => ⟨hG, hκ⟩)
    (fun i j hij => absurd (Fin.ext (by omega)) hij) fun p => by
      rcases finset_fin_one p with rfl | rfl
      · exact ⟨by simpa [R, W] using hM, by
          simpa [R] using isSurgeryAlong_self_of_isEmpty M P _⟩
      · have hne : (Finset.univ : Finset (Fin 1)) ≠ ∅ := Finset.univ_nonempty.ne_empty
        refine ⟨by simpa [R, W, hne] using hN, ?_⟩
        simp only [R, if_neg hne]
        exact (isSurgeryAlong_sigma_univ_iff fun _ => κ).2 hMN
  have e : (Finset.univ : Finset (Finset (Fin (0 + 1)))) = {∅, Finset.univ} := by decide
  rw [e, Finset.sum_pair (by decide)] at h'
  have h0 : v a - v b = 0 := by simpa [W, sub_eq_add_neg] using h'
  exact (sub_eq_zero.1 h0).symm

/-- The invariants of degree at most `0` are exactly those that no surgery along a Y-graph
changes. -/
theorem isDegreeLE_zero_iff {v : S → V} :
    IsDegreeLE S 0 v ↔ ∀ (a b : S) (M N : Cobordism g f), Quot.mk _ M = a.1.1 →
      Quot.mk _ N = b.1.1 → M.IsYGraphSurgery N → v b = v a := by
  refine ⟨fun h a b M N hM hN hMN => eq_of_isDegreeLE_zero h hM hN hMN,
    fun h c M hM P G U κ R W hG _ hR => ?_⟩
  have h0 : W ∅ = c := by
    obtain ⟨hW, hs⟩ := hR ∅
    refine Subtype.ext (Subtype.ext (hW.symm.trans ((Quot.sound ?_).symm.trans hM)))
    exact (YSurgerySanity.isSurgeryAlong_iff_equivalent_of_isEmpty P _).1 hs
  have h1 : v (W Finset.univ) = v (W ∅) := by
    refine h _ _ M (R Finset.univ) (hM.trans (congrArg (fun d : S => d.1.1) h0.symm))
      (hR Finset.univ).1 ⟨P, G 0, (hG 0).1, U 0, κ 0, (hG 0).2, ?_⟩
    exact (isSurgeryAlong_sigma_univ_iff κ).1 (hR Finset.univ).2
  have e : (Finset.univ : Finset (Finset (Fin (0 + 1)))) = {∅, Finset.univ} := by decide
  rw [e, Finset.sum_pair (by decide), h1]
  simp

/-- A linear map of the values keeps the degree. -/
theorem IsDegreeLE.map {W' : Type*} [AddCommGroup W'] {n : ℕ} {v : S → V}
    (hv : IsDegreeLE S n v) (φ : V →+ W') : IsDegreeLE S n fun c => φ (v c) := by
  intro c M hM P G U κ R W hG hU hR
  rw [← map_zero φ, ← hv c M hM P G U κ R W hG hU hR, map_sum]
  simp only [map_zsmul]

/-- The filtration by the degree increases. -/
theorem isDegreeLE_mono {n m : ℕ} (hnm : n ≤ m) {v : S → V} (hv : IsDegreeLE S n v) :
    IsDegreeLE S m v :=
  FiniteTypeFoundations.IsDegreeLE.mono hnm hv

/-- In the setting of the source, a Y-equivalence class and rational values, degree at most `n`
is vanishing on step `n + 1` of the Y-filtration of the span of the class. -/
theorem isDegreeLE_yGraphClass_iff (M₀ : LagrangianClass g f) (n : ℕ) (u : yGraphClass M₀ → ℚ) :
    IsDegreeLE (yGraphClass M₀) n u ↔
      ∀ x ∈ yFiltration M₀ (n + 1), Finsupp.linearCombination ℚ u x = 0 :=
  isDegreeLE_iff_vanishes M₀ n u

/-- With values in a rational vector space the degree is that of the coordinates. -/
theorem isDegreeLE_iff_dual {W' : Type*} [AddCommGroup W'] [Module ℚ W'] {n : ℕ} (v : S → W') :
    IsDegreeLE S n v ↔ ∀ φ : W' →ₗ[ℚ] ℚ, IsDegreeLE S n fun c => φ (v c) := by
  refine ⟨fun h φ => IsDegreeLE.map h φ.toAddMonoidHom,
    fun h c M hM P G U κ R W hG hU hR => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_⟩
  rw [← h φ c M hM P G U κ R W hG hU hR, map_sum]
  simp only [map_zsmul]

/-- In a Y-equivalence class every disjoint family of Y-graphs gives its alternating sum: each
subfamily has a result, and all the results are one member of the class. -/
theorem exists_results_in_yGraphClass {M₀ : LagrangianClass g f} (c : yGraphClass M₀)
    {M : Cobordism g f} (hM : Quot.mk _ M = c.1.1) {P : Cobordism.InteriorPiece M} {k : ℕ}
    {G : Fin k → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : Fin k → Set P.space.carrier}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃! d : yGraphClass M₀, ∃ R : Cobordism g f, Quot.mk _ R = d.1.1 ∧
      M.IsSurgeryAlong P (fun x : (Σ i : Fin k, Fin (G i).numEdges × Bool) => κ x.1 x.2) R :=
  existsUnique_yGraphClass_isSurgeryAlong c hM P hG hU

/-- Value in degree `1`: the results of surgery along neither, each and both of two disjoint
Y-graphs have vanishing second difference. -/
theorem secondDifference_of_isDegreeLE_one {v : S → V} (h : IsDegreeLE S 1 v) {c : S}
    {M : Cobordism g f} (hM : Quot.mk _ M = c.1.1) {P : Cobordism.InteriorPiece M}
    {G : Fin 2 → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : Fin 2 → Set P.space.carrier}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    {R : Finset (Fin 2) → Cobordism g f} {W : Finset (Fin 2) → S}
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hR : ∀ p : Finset (Fin 2), Quot.mk _ (R p) = (W p).1.1 ∧
      M.IsSurgeryAlong P (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ x.1 x.2) (R p)) :
    v (W ∅) - v (W {0}) - v (W {1}) + v (W {0, 1}) = 0 := by
  have e : (Finset.univ : Finset (Finset (Fin (1 + 1)))) = {∅, {0}, {1}, {0, 1}} := by decide
  have h' := h c M hM P G U κ R W hG hU hR
  rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h'
  rw [← h']
  simp [sub_eq_add_neg, add_assoc]

/-- Non-example: nothing is a result of surgery along one solid torus taken twice, so Y-graphs
which overlap give no alternating sum. -/
theorem not_isSurgeryAlong_twice {M N : Cobordism g f} {P : M.InteriorPiece} {ι : Type} (x : ι)
    (κ : ι → ℝ × ℂ → P.space.carrier) :
    ¬ M.IsSurgeryAlong P (fun y : Bool × ι => κ y.2) N := by
  intro h
  have e := ((h.1.2 (false, x) (true, x) (0, 0) ⟨trivial, by simp⟩ (0, 0)
    ⟨trivial, by simp⟩).1 rfl).1
  simp at e

/-- Non-example: the indicator of the cube on its Y-equivalence class is not of degree at most
`0`. -/
theorem exists_not_isDegreeLE_zero :
    ∃ u : yGraphClass cubeClass → ℤ, ¬ IsDegreeLE (yGraphClass cubeClass) 0 u := by
  classical
  obtain ⟨N, hN, hL, hne⟩ := exists_isYGraphSurgery_not_equivalent_cube
  let a : yGraphClass cubeClass := ⟨cubeClass, YSurgerySanity.mem_yGraphClass_self _⟩
  let b : yGraphClass cubeClass := ⟨⟨Quot.mk _ N, N, rfl, hL⟩,
    YSurgerySanity.mem_yGraphClass_of_isYGraphSurgery a.2 rfl rfl hN⟩
  refine ⟨fun c => if c = a then 1 else 0, fun h => ?_⟩
  have hba : b ≠ a := fun e =>
    hne (Cobordism.equivalent_of_mk_eq (congrArg (fun c : yGraphClass cubeClass => c.1.1) e).symm)
  have e := eq_of_isDegreeLE_zero h (a := a) (b := b) rfl rfl hN
  simp only [if_neg hba, if_pos] at e
  exact zero_ne_one e

/-- **Linking numbers have degree `0`**: an invariant of Lagrangian cobordisms that depends on the
linking matrix alone has degree at most `0`. -/
theorem isDegreeLE_zero_of_hasLinking {v : S → V}
    (h : ∀ (a b : S) (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ),
      a.1.HasLinking L → b.1.HasLinking L → v a = v b) : IsDegreeLE S 0 v := by
  refine isDegreeLE_zero_iff.2 fun a b M N hM hN hMN => ?_
  obtain ⟨L, hL⟩ := a.1.exists_hasLinking
  exact h b a L (hasLinking_of_mem_yGraphClass hL
    (YSurgerySanity.mem_yGraphClass_of_isYGraphSurgery (YSurgerySanity.mem_yGraphClass_self _) hM
      hN hMN)) hL

open FurtherTheory.HomologyCylinders in
/-- **An invariant of degree one**: on the Y-equivalence class of the product cobordism of genus
three some rational invariant has degree at most `1` and not at most `0`. -/
theorem exists_isDegreeLE_one_not_zero : ∃ (M₀ : LagrangianClass 3 3) (u : yGraphClass M₀ → ℚ),
    IsDegreeLE (yGraphClass M₀) 1 u ∧ ¬ IsDegreeLE (yGraphClass M₀) 0 u := by
  obtain ⟨N, θ, hN, h1, h2⟩ := exists_isYGraphSurgery_not_extendsTo le_rfl
  let M₀ : LagrangianClass 3 3 :=
    ⟨Quot.mk _ (Cobordism.identity 3), _, rfl, Cobordism.isLagrangian_identity 3⟩
  let a : yGraphClass M₀ := ⟨M₀, YSurgerySanity.mem_yGraphClass_self _⟩
  let b : yGraphClass M₀ :=
    ⟨⟨Quot.mk _ N, N, rfl, hN.isLagrangian (Cobordism.isLagrangian_identity 3)⟩,
      YSurgerySanity.mem_yGraphClass_of_isYGraphSurgery a.2 rfl rfl hN⟩
  obtain ⟨φ, hφ, h0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (single_sub_single_notMem (by norm_num) (Cobordism.firstHomologyMap_identity_ends 3) hN h1 h2
      (a := a) (b := b) rfl rfl) inferInstance
  have hu : Finsupp.linearCombination ℚ (fun c => φ (Finsupp.single c 1)) = φ :=
    Finsupp.lhom_ext' fun c => LinearMap.ext_ring (by simp)
  refine ⟨M₀, fun c => φ (Finsupp.single c 1), (isDegreeLE_yGraphClass_iff M₀ 1 _).2 fun x hx => ?_,
    fun h => hφ ?_⟩
  · rw [hu]
    exact (Submodule.mem_bot ℚ).1 (h0 ▸ Submodule.mem_map_of_mem hx)
  · rw [map_sub, sub_eq_zero]
    exact (eq_of_isDegreeLE_zero h (a := a) (b := b) rfl rfl hN).symm

end

end FiniteTypeFoundations.DegreeSanity
