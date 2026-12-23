import Canon.FiniteTypeFoundations.FiniteType.Filtration
import Canon.FiniteTypeFoundations.FiniteType.YSurgery.Sanity
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.YFiltration
import Canon.Lemmas.FiniteTypeFoundations.Topology.OneGraphFamily
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Composite
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Families
import Canon.Lemmas.FurtherTheory.SurgeryBracket.FirstStep
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.PuncturedBracket
import Mathlib.Data.Nat.Choose.Sum

/-!
# Tests for the Y-filtration of a class of cobordisms

* The filtration starts with everything, decreases and, in every positive step, has coefficient
  sum zero, so that it is proper.
* The bracket of one Y-graph is the cobordism minus the result; on the class of the cube this
  gives a non-zero element of the first step.
* The bracket of the empty family is the cobordism itself; a single member is the bracket of no
  non-empty family.
* The step `n + 1` is the common kernel of the invariants of degree at most `n`.
* Disjoint Y-graphs in a member have exactly one bracket.
* The step `k` is also the span of the brackets of claspers with `k` nodes, each given by the
  Y-graphs into which it splits.
* Composition sends the steps `k` and `l` to the step `k + l`, and induces a product on the graded
  pieces.
* The graded piece of degree zero is the line of the coefficient sums.  In that of degree one, a
  surgery along two disjoint Y-graphs counts as the sum of the two surgeries.
* The linear forms on the graded piece of degree `n + 1` are the invariants of degree at most
  `n + 1`, up to those of degree at most `n`.
* The Y-filtration of the homology spheres, `Manifold3.yFiltration`, comes from that of the homology
  cubes, which are the homology spheres without a ball.
-/

noncomputable section

namespace FiniteTypeFoundations.FiltrationSanity

open Set
open scoped Manifold

variable {g f : ℕ} {M₀ : LagrangianClass g f}

/-- Step zero is everything and the steps decrease. -/
theorem yFiltration_zero_antitone :
    yFiltration M₀ 0 = ⊤ ∧ Antitone (yFiltration M₀) :=
  ⟨rfl, yFiltration_antitone M₀⟩

/-- The coefficients of an element of a positive step add up to zero. -/
theorem sum_eq_zero {k : ℕ} {x : yGraphClass M₀ →₀ ℚ} (hx : x ∈ yFiltration M₀ (k + 1)) :
    Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) x = 0 := by
  refine LinearMap.mem_ker.mp (Submodule.span_le.mpr (fun y hy => LinearMap.mem_ker.mpr ?_) hx)
  obtain ⟨c, M, hM, P, G, U, κ, R, W, -, -, -, rfl⟩ := hy
  rw [linearCombination_alternatingSum]
  simp only [← Finset.sum_smul, ← Finset.powerset_univ,
    Finset.sum_powerset_neg_one_pow_card_of_nonempty Finset.univ_nonempty, zero_smul]

/-- A single member is in no positive step, so these are proper. -/
theorem single_notMem (c : yGraphClass M₀) (k : ℕ) :
    Finsupp.single c (1 : ℚ) ∉ yFiltration M₀ (k + 1) := fun h => by
  simpa using sum_eq_zero h

/-- Value: the bracket of one Y-graph is the cobordism minus the result of the surgery. -/
theorem exists_bracket_one {a b : yGraphClass M₀} {M N : Cobordism g f}
    (hM : Quot.mk _ M = a.1.1) (hN : Quot.mk _ N = b.1.1) (h : M.IsYGraphSurgery N) :
    ∃ (P : Cobordism.InteriorPiece M)
      (G : Fin 1 → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsSurgeryBracket M₀ P G (Finsupp.single a 1 - Finsupp.single b 1) := by
  obtain ⟨P, G, U, κ, hG, hU, hR⟩ := h.exists_family
  refine ⟨P, G, U, κ, fun p => if p = ∅ then M else N, fun p => if p = ∅ then a else b, hG, hU,
    fun p => ⟨?_, hR p⟩, ?_⟩
  · by_cases hp : p = ∅
    · subst hp; exact hM
    · simp only [if_neg hp]; exact hN
  · have e : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by decide
    rw [e, Finset.sum_pair (by decide)]
    simp [sub_eq_add_neg]

/-- The difference across a surgery along a Y-graph lies in the first step. -/
theorem sub_mem_yFiltration_one {a b : yGraphClass M₀} {M N : Cobordism g f}
    (hM : Quot.mk _ M = a.1.1) (hN : Quot.mk _ N = b.1.1) (h : M.IsYGraphSurgery N) :
    Finsupp.single a (1 : ℚ) - Finsupp.single b 1 ∈ yFiltration M₀ 1 :=
  let ⟨P, G, hx⟩ := exists_bracket_one hM hN h
  Submodule.subset_span ⟨a, M, hM, P, G, hx⟩

/-- Value: the bracket of the empty family is the cobordism. -/
theorem bracket_empty {c : yGraphClass M₀} {M : Cobordism g f} (hM : Quot.mk _ M = c.1.1)
    (P : Cobordism.InteriorPiece M)
    (G : Fin 0 → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)) :
    IsSurgeryBracket M₀ P G (Finsupp.single c 1) :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun _ => M, fun _ => c, fun i => i.elim0, fun i => i.elim0,
    fun _ => ⟨hM, isSurgeryRelBoundary_self_of_isEmpty _ _⟩, by
      simp [Finset.univ_unique, Finset.eq_empty_of_isEmpty]⟩

/-- A bracket of `k` Y-graphs lies in the step `k`. -/
theorem isSurgeryBracket_mem (c : yGraphClass M₀) {M : Cobordism g f} (hM : Quot.mk _ M = c.1.1)
    {P : Cobordism.InteriorPiece M} {k : ℕ}
    {G : Fin k → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {x : yGraphClass M₀ →₀ ℚ} (hx : IsSurgeryBracket M₀ P G x) : x ∈ yFiltration M₀ k := by
  cases k with
  | zero => exact Submodule.mem_top
  | succ k => exact Submodule.subset_span ⟨c, M, hM, P, G, hx⟩

/-- Non-example: a single member is the bracket of no non-empty family in a member. -/
theorem not_isSurgeryBracket_single {c d : yGraphClass M₀} {M : Cobordism g f}
    (hM : Quot.mk _ M = c.1.1) (P : Cobordism.InteriorPiece M) {k : ℕ}
    (G : Fin (k + 1) → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)) :
    ¬ IsSurgeryBracket M₀ P G (Finsupp.single d 1) := fun h =>
  single_notMem d k (Submodule.subset_span ⟨c, M, hM, P, G, h⟩)

/-- Example: on the class of the cube the first step has a non-zero element. -/
theorem exists_ne_zero_mem_one :
    ∃ x ∈ yFiltration cubeClass 1, x ≠ 0 := by
  obtain ⟨N, hN, hL, hne⟩ := exists_isYGraphSurgery_not_equivalent_cube
  let a : yGraphClass cubeClass := ⟨cubeClass, YSurgerySanity.mem_yGraphClass_self _⟩
  let b : yGraphClass cubeClass := ⟨⟨Quot.mk _ N, N, rfl, hL⟩,
    YSurgerySanity.mem_yGraphClass_of_isYGraphSurgery a.2 rfl rfl hN⟩
  refine ⟨_, sub_mem_yFiltration_one (a := a) (b := b) rfl rfl hN, sub_ne_zero.2 fun e => hne ?_⟩
  have hab : a = b := Finsupp.single_left_injective one_ne_zero e
  exact Cobordism.equivalent_of_mk_eq (congrArg (fun c : yGraphClass cubeClass => c.1.1) hab)

/-- Link: the step `n + 1` is what the rational invariants of degree at most `n` kill. -/
theorem mem_yFiltration_succ_iff (n : ℕ) (x : yGraphClass M₀ →₀ ℚ) :
    x ∈ yFiltration M₀ (n + 1) ↔
      ∀ u : yGraphClass M₀ → ℚ, IsDegreeLE (yGraphClass M₀) n u →
        Finsupp.linearCombination ℚ u x = 0 := by
  refine ⟨fun hx u hu => (isDegreeLE_iff_vanishes M₀ n u).mp hu x hx, fun h => ?_⟩
  by_contra hno
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hno inferInstance
  have hu : Finsupp.linearCombination ℚ (fun c => φ (Finsupp.single c 1)) = φ := by
    ext c
    simp
  refine hφx ?_
  rw [← hu]
  refine h (fun c => φ (Finsupp.single c 1)) ((isDegreeLE_iff_vanishes M₀ n _).mpr ?_)
  rw [hu]
  exact fun y hy => (Submodule.eq_bot_iff _).mp hφ _ (Submodule.mem_map_of_mem hy)

/-- A class is zero in the graded piece exactly when it lies in the next step. -/
theorem mk_eq_zero_iff {i : ℕ} (x : yFiltration M₀ i) :
    (Submodule.Quotient.mk x : YGraded M₀ i) = 0 ↔ x.1 ∈ yFiltration M₀ (i + 1) :=
  Submodule.Quotient.mk_eq_zero _

/-- The graded piece of degree zero has two elements, zero and the class of any member. -/
theorem nontrivial_yGraded_zero (c : yGraphClass M₀) :
    ∃ q q' : YGraded M₀ 0, q ≠ q' :=
  ⟨Submodule.Quotient.mk ⟨Finsupp.single c 1, Submodule.mem_top⟩, 0,
    fun h => single_notMem c 0 ((mk_eq_zero_iff _).1 h)⟩

/-! ### Brackets -/

open Clasper FurtherTheory.SurgeryBracket

variable {M : Cobordism g f} {P : M.InteriorPiece}

/-- **The bracket is determined by the Y-graphs**: disjoint Y-graphs in a member of the class have
exactly one bracket, whatever solid tori and results of surgeries are used. -/
theorem existsUnique_bracket (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1) {k : ℕ}
    {G : Fin k → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hG : ∀ i, (G i).IsYGraph) (hd : Pairwise fun i j => Disjoint (G i).carrier (G j).carrier) :
    ∃! x, IsSurgeryBracket M₀ P G x :=
  existsUnique_isSurgeryBracket c hM hG hd

/-- **Six components**: surgery along a member of the family is surgery along a framed link with six
components, three around the node and three along the leaves. -/
theorem card_components_eq_six {k : ℕ}
    {G : Fin k → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {x : yGraphClass M₀ →₀ ℚ} (h : IsSurgeryBracket M₀ P G x) (i : Fin k) :
    Fintype.card (Fin (G i).numEdges × Bool) = 6 := by
  obtain ⟨U, κ, R, W, hG, -⟩ := h
  obtain ⟨hn, hl, hd, -⟩ := (hG i).1
  obtain ⟨ends, -⟩ := (G i).exists_atlas'
  simpa [hn, hl, hd] using (Fintype.card_congr ends).symm

/-- `x` is the bracket of a clasper in `M` with `m` components.  The component `i` has `n i > 0`
nodes and is given by the disjoint Y-graphs `S ⟨i, a⟩` into which it splits: surgery along a set `q`
of these Y-graphs is surgery along the components with all their Y-graphs in `q`. -/
def IsSplitBracket (M₀ : LagrangianClass g f) {M : Cobordism g f} (P : M.InteriorPiece) {m : ℕ}
    (n : Fin m → ℕ)
    (S : (Σ i, Fin (n i)) → GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (x : yGraphClass M₀ →₀ ℚ) : Prop :=
  ∃ (V : (Σ i, Fin (n i)) → Set P.space.carrier)
    (θ : ∀ y, Fin (S y).numEdges × Bool → ℝ × ℂ → P.space.carrier)
    (R : Finset (Fin m) → Cobordism g f) (W : Finset (Fin m) → yGraphClass M₀),
    (∀ i, 0 < n i) ∧ (∀ y, (S y).IsYGraph ∧ (S y).IsSurgeryTube (V y) (θ y)) ∧
    Pairwise (fun y z => Disjoint (V y) (V z)) ∧ (∀ p, Quot.mk _ (R p) = (W p).1.1) ∧
    (∀ q : Finset (Σ i, Fin (n i)),
      M.IsSurgeryAlong P (fun x : (Σ y : q, Fin (S y).numEdges × Bool) => θ x.1 x.2)
        (R (Finset.univ.filter fun i => ∀ a, ⟨i, a⟩ ∈ q))) ∧
    x = ∑ p : Finset (Fin m), ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1

/-- **Claspers with `k` nodes**: their brackets span the step `k` of the filtration, as the bracket
of a clasper is up to a sign that of its Y-graphs.  Every clasper with nodes splits in this way
(`FurtherTheory.SurgeryBracket.exists_split`), so the step `k` is the span of the brackets of all of
them (`FurtherTheory.SurgeryBracket.yFiltration_eq_span_isClasperBracket`). -/
theorem yFiltration_eq_span_isSplitBracket (M₀ : LagrangianClass g f) (k : ℕ) :
    yFiltration M₀ k = Submodule.span ℚ {x | ∃ (c : yGraphClass M₀) (M : Cobordism g f)
      (_ : Quot.mk _ M = c.1.1) (P : M.InteriorPiece) (m : ℕ) (n : Fin m → ℕ)
      (S : (Σ i, Fin (n i)) → GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      ∑ i, n i = k ∧ IsSplitBracket M₀ P n S x} := by
  rw [yFiltration_eq_span]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro x ⟨c, M, hM, P, G, U, κ, R, W, hG, hU, hR, rfl⟩
    let e : (Σ _ : Fin k, Fin 1) ≃ Fin k := Equiv.sigmaUnique _ _
    refine ⟨c, M, hM, P, k, fun _ => 1, fun y => G (e y), by simp, fun y => U (e y),
      fun y => κ (e y), R, W, fun _ => one_pos, fun y => hG (e y),
      fun y z hyz => hU (e.injective.ne hyz), fun p => (hR p).1, fun q => ?_, rfl⟩
    rw [show (Finset.univ.filter fun i => ∀ a, ⟨i, a⟩ ∈ q) = q.map e.toEmbedding by
      ext i
      simp [e, Finset.mem_map_equiv, Unique.forall_iff]]
    exact (isSurgeryAlong_map_iff e κ q).2 (hR _).2
  · rintro _ ⟨c, M, hM, P, m, n, S, rfl, V, θ, R, W, hn, hS, hV, hW, hR, rfl⟩
    obtain ⟨G, hG⟩ := exists_isSurgeryBracket_of_blocks hn hS hV hW hR
    exact (Submodule.smul_mem_iff _ (pow_ne_zero _ (by norm_num))).1
      (Submodule.subset_span ⟨c, M, hM, P, G, hG⟩)

/-! ### Products -/

variable {h : ℕ} {N₀ : LagrangianClass h f} {L₀ : LagrangianClass g h}

/-- The composition of combinations is that of the members, extended bilinearly. -/
theorem memberComp_single (hK : LagrangianClass.comp L₀ N₀ ∈ yGraphClass M₀) (c : yGraphClass L₀)
    (d : yGraphClass N₀) :
    memberComp hK (Finsupp.single c 1) (Finsupp.single d 1) =
      Finsupp.single ⟨LagrangianClass.comp c.1 d.1,
        .trans _ _ _ hK (comp_mem_yGraphClass c.2 d.2)⟩ 1 := by
  simp [memberComp]

/-- **The filtration is multiplicative**: the composite of elements of the steps `k` and `l` lies in
the step `k + l`. -/
theorem memberComp_mem (hK : LagrangianClass.comp L₀ N₀ ∈ yGraphClass M₀) {k l : ℕ}
    {x : yGraphClass L₀ →₀ ℚ} (hx : x ∈ yFiltration L₀ k) {y : yGraphClass N₀ →₀ ℚ}
    (hy : y ∈ yFiltration N₀ l) : memberComp hK x y ∈ yFiltration M₀ (k + l) :=
  memberComp_mem_yFiltration hK hx hy

/-- The composition induces a product on the graded pieces. -/
theorem exists_graded_product (hK : LagrangianClass.comp L₀ N₀ ∈ yGraphClass M₀) (i j : ℕ) :
    ∃ μ : YGraded L₀ i →ₗ[ℚ] YGraded N₀ j →ₗ[ℚ] YGraded M₀ (i + j),
      ∀ (x : yFiltration L₀ i) (y : yFiltration N₀ j),
        μ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
          Submodule.Quotient.mk ⟨memberComp hK x.1 y.1, memberComp_mem hK x.2 y.2⟩ :=
  exists_yGraded_comp hK i j

/-! ### Graded pieces -/

/-- Value: the graded piece of degree zero is a line, by the sum of the coefficients. -/
theorem exists_yGraded_zero_equiv (M₀ : LagrangianClass g f) :
    ∃ e : YGraded M₀ 0 ≃ₗ[ℚ] ℚ, ∀ x : yFiltration M₀ 0,
      e (Submodule.Quotient.mk x) = Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) x.1 := by
  let L : yFiltration M₀ 0 →ₗ[ℚ] ℚ :=
    (Finsupp.linearCombination ℚ fun _ => (1 : ℚ)).domRestrict (yFiltration M₀ 0)
  have hL : LinearMap.ker L = (yFiltration M₀ 1).submoduleOf (yFiltration M₀ 0) :=
    Submodule.ext fun x => mem_yFiltration_one_iff.symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hL.symm).trans (L.quotKerEquivOfSurjective fun r =>
    ⟨⟨Finsupp.single ⟨M₀, .refl _⟩ r, Submodule.mem_top⟩, by simp [L]⟩), fun x => rfl⟩

/-- The class in degree one of the difference of two members. -/
def difference (a b : yGraphClass M₀) : YGraded M₀ 1 :=
  Submodule.Quotient.mk ⟨Finsupp.single a 1 - Finsupp.single b 1, single_sub_single_mem a b⟩

/-- Value in degree one: surgery along two disjoint Y-graphs counts as the sum of the two
surgeries. -/
theorem difference_eq_add {c : yGraphClass M₀} (hM : Quot.mk _ M = c.1.1)
    {G : Fin 2 → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : Fin 2 → Set P.space.carrier} {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    {R : Finset (Fin 2) → Cobordism g f} {W : Finset (Fin 2) → yGraphClass M₀}
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hR : ∀ p : Finset (Fin 2), Quot.mk _ (R p) = (W p).1.1 ∧
      M.IsSurgeryAlong P (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ x.1 x.2) (R p)) :
    difference (W ∅) (W {0, 1}) = difference (W ∅) (W {0}) + difference (W ∅) (W {1}) := by
  have e : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have h : ∑ p : Finset (Fin 2), ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1 ∈ yFiltration M₀ 2 :=
    Submodule.subset_span ⟨c, M, hM, P, G, U, κ, R, W, hG, hU, hR, rfl⟩
  rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  refine (Submodule.Quotient.eq _).2 ?_
  show Finsupp.single (W ∅) (1 : ℚ) - Finsupp.single (W {0, 1}) 1 -
    (Finsupp.single (W ∅) 1 - Finsupp.single (W {0}) 1 +
      (Finsupp.single (W ∅) 1 - Finsupp.single (W {1}) 1)) ∈ yFiltration M₀ 2
  convert neg_mem h using 1
  simp only [Finset.card_empty, pow_zero, one_smul, Finset.card_singleton, pow_one, neg_smul,
    Finset.card_pair zero_ne_one, neg_one_sq]
  abel

/-- An invariant of degree at most `n + 1` is a linear form on the graded piece of this degree, zero
exactly when the invariant has degree at most `n`. -/
theorem exists_linearForm_of_isDegreeLE {n : ℕ} {u : yGraphClass M₀ → ℚ}
    (hu : IsDegreeLE (yGraphClass M₀) (n + 1) u) :
    ∃ φ : YGraded M₀ (n + 1) →ₗ[ℚ] ℚ,
      (∀ x : yFiltration M₀ (n + 1),
        φ (Submodule.Quotient.mk x) = Finsupp.linearCombination ℚ u x.1) ∧
      (φ = 0 ↔ IsDegreeLE (yGraphClass M₀) n u) := by
  refine ⟨Submodule.liftQ _ ((Finsupp.linearCombination ℚ u).domRestrict _)
    fun x hx => (isDegreeLE_iff_vanishes M₀ (n + 1) u).1 hu x.1 hx, fun x => rfl, ?_⟩
  refine Iff.trans ?_ (isDegreeLE_iff_vanishes M₀ n u).symm
  refine ⟨fun h x hx => LinearMap.congr_fun h (Submodule.Quotient.mk ⟨x, hx⟩), fun h =>
    LinearMap.ext fun q => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact h x.1 x.2

/-- Every linear form on a graded piece comes from an invariant of this degree. -/
theorem exists_isDegreeLE_of_linearForm {n : ℕ} (φ : YGraded M₀ n →ₗ[ℚ] ℚ) :
    ∃ u : yGraphClass M₀ → ℚ, IsDegreeLE (yGraphClass M₀) n u ∧ ∀ x : yFiltration M₀ n,
      φ (Submodule.Quotient.mk x) = Finsupp.linearCombination ℚ u x.1 := by
  obtain ⟨ψ, hψ⟩ := (φ.comp (Submodule.mkQ _)).exists_extend
  have hu : Finsupp.linearCombination ℚ (fun c => ψ (Finsupp.single c 1)) = ψ := by
    ext c
    simp
  have h : ∀ x : yFiltration M₀ n, φ (Submodule.Quotient.mk x) = ψ x.1 := fun x =>
    (LinearMap.congr_fun hψ x).symm
  refine ⟨_, (isDegreeLE_iff_vanishes M₀ n _).2 fun x hx => ?_, fun x => by rw [hu, h]⟩
  rw [hu]
  have hx' := yFiltration_antitone M₀ n.le_succ hx
  exact (h ⟨x, hx'⟩).symm.trans ((congrArg φ ((Submodule.Quotient.mk_eq_zero _).2 hx)).trans
    (map_zero φ))

/-! ### Homology spheres -/

/-- **Homology spheres.** Capped with a ball, a homology cube is a homology sphere, and brackets in
homology spheres are capped brackets. So a linear form `v` on homology spheres, with the value `u c`
on those that cap the cube `c`, vanishes on the step `k` of their Y-filtration if `u` vanishes on
the step `k` here. -/
theorem homologySphere_yFiltration_le_ker {k : ℕ}
    {v : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] ℚ} {u : LagrangianClass 0 0 → ℚ}
    (huv : ∀ (c : LagrangianClass 0 0) (C : Cobordism 0 0) (N : BordismB.ClosedOrientedManifold 3)
      (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier), Quot.mk _ C = c.1 →
        C.IsCappedBy N → v (Finsupp.single (.mk N hN) 1) = u c)
    (hu : ∀ M₀ : LagrangianClass 0 0, yFiltration M₀ k ≤
      LinearMap.ker (Finsupp.linearCombination ℚ fun c : yGraphClass M₀ => u c.1)) :
    Manifold3.yFiltration ℚ k ≤ LinearMap.ker v := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨N, S, κ, hN, hy⟩
  obtain ⟨C, hC, P, T, c, W, hW, -, hcap, hx, rfl⟩ :=
    FurtherTheorems.FiniteTypeHomologySphere.exists_isSurgeryBracket_of_isYBracket hN hy
  have h := LinearMap.mem_ker.1 (hu _ (isSurgeryBracket_mem ⟨_, .refl _⟩ rfl hx))
  refine LinearMap.mem_ker.2 (Eq.trans ?_ h)
  simp only [map_sum, map_smul, Finsupp.linearCombination_single, one_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨D, hD, hDW⟩ := hcap s
  rw [huv _ D (W s) (hW s) hD hDW]

end FiniteTypeFoundations.FiltrationSanity

end
