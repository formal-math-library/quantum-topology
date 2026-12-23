import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Canon.Lemmas.ComplementaryLemmas.SklyaninGroup
import Canon.Lemmas.ComplementaryLemmas.SklyaninPolynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.GroupTheory.Perm.Cycle.Type

noncomputable section

open MvPolynomial TensorProduct MeasureTheory
open scoped Kronecker

namespace LatticeChernSimonsSanity

/-- One edge between two vertices; link `b` points towards vertex `b`. -/
def segment : FatGraph Bool Bool where
  reverse := not
  reverse_reverse := by decide
  reverse_ne := by decide
  target := id
  next := 1
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := by simp
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- One loop at a single vertex (two links, swapped by the cyclic order). -/
def loop : FatGraph Unit Bool where
  reverse := not
  reverse_reverse := by decide
  reverse_ne := by decide
  target _ := ()
  next := Equiv.swap false true
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := by simp
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- The one-vertex graph of the torus, clockwise order `0 1 2 3` = `a b a⁻¹ b⁻¹`. -/
def torus : CiliatedGraph Unit (Fin 4) where
  reverse i := i + 2
  reverse_reverse := by decide
  reverse_ne := by decide
  target _ := ()
  next := Equiv.addRight 1
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim
  marked_eq_empty := rfl
  markedVertices_eq_empty := rfl
  cilium := {c | c = 0}
  exists_cilium := by decide
  cilium_unique := by decide

/-- Links `0`, `1` point into vertex `0`; `2 = -0`, `3 = -1` point to leaves `1`, `2`. -/
def star : CiliatedGraph (Fin 3) (Fin 4) where
  reverse i := i + 2
  reverse_reverse := by decide
  reverse_ne := by decide
  target := ![0, 0, 1, 2]
  next := Equiv.swap 0 1
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim
  marked_eq_empty := rfl
  markedVertices_eq_empty := rfl
  cilium := {c | c ≠ 1}
  exists_cilium := by decide
  cilium_unique := by decide

/-- A single oriented link cannot form a graph: `-i ≠ i`. -/
theorem linkGraph_unit_isEmpty (V : Type*) : IsEmpty (LinkGraph V Unit) :=
  ⟨fun Γ => Γ.reverse_ne () rfl⟩

/-- The source of the reversed link is the target: `s(-i) = t(i)`. -/
theorem source_reverse {V L : Type*} (Γ : LinkGraph V L) (i : L) :
    Γ.source (Γ.reverse i) = Γ.target i := by
  simp [LinkGraph.source, Γ.reverse_reverse]

/-- The segment on the sphere has one plaquette: its two links bound the same face. -/
theorem segment_one_plaquette : segment.facePerm.SameCycle true false := by decide

/-- A loop on the sphere has two plaquettes (inside, outside): its links bound different faces. -/
theorem loop_two_plaquettes : ¬ loop.facePerm.SameCycle true false := by decide

/-- The segment on the sphere has exactly one plaquette. -/
theorem segment_plaquette_subsingleton : Subsingleton segment.Plaquette :=
  ⟨fun p q => match p, q with
    | .inl p, .inl q => congrArg Sum.inl <| Quotient.inductionOn₂ p q fun a b => Quotient.sound <|
        (by decide : ∀ a b, segment.facePerm.SameCycle a b) a b
    | .inr x, _ => (x.2 x.1 rfl).elim
    | _, .inr x => (x.2 x.1 rfl).elim⟩

/-- The torus graph has one plaquette (`χ = 1 - 2 + 1 = 0`). -/
theorem torus_one_plaquette : ∀ i j, torus.facePerm.SameCycle i j := by decide

/-- One vertex without links, on the sphere, the point at infinity marked. -/
def point : FatGraph Unit Empty where
  reverse i := i.elim
  reverse_reverse i := i.elim
  reverse_ne i := i.elim
  target i := i.elim
  next := 1
  target_next i := i.elim
  sameCycle i := i.elim
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face i := i.elim
  markedVertices := Set.univ
  target_ne_markedVertices i := i.elim

/-- The one vertex without links is a connected fat graph of genus `0`: the complement of a point
in the sphere is one plaquette, and it carries the marked point. -/
theorem point_sphere : point.IsFiniteConnected ∧ Nat.card point.Plaquette = 1 ∧
    point.eulerChar = 2 ∧ point.genus = 0 ∧ point.markedPlaquette = Set.univ := by
  have hP : Nat.card point.Plaquette = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun p q => match p, q with
      | .inl p, _ => (Quotient.inductionOn p fun i => i.elim)
      | _, .inl q => (Quotient.inductionOn q fun i => i.elim)
      | .inr x, .inr y => congrArg Sum.inr (Subtype.ext rfl)⟩,
      ⟨Sum.inr ⟨(), fun i => i.elim⟩⟩⟩
  have hE : point.eulerChar = 2 := by
    simp [FatGraph.eulerChar, hP]
  refine ⟨⟨inferInstance, inferInstance, fun _ _ => Relation.ReflTransGen.refl⟩, hP, hE,
    by simp [FatGraph.genus, hE], Set.eq_univ_of_forall fun p => ?_⟩
  match p with
  | .inl p => exact Quotient.inductionOn p fun i => i.elim
  | .inr x => exact (Set.mem_univ x.1 : x.1 ∈ point.markedVertices)

/-- In a graph in which every vertex meets a link, the plaquettes are the cycles of the face
permutation. -/
def plaquetteEquiv {V L : Type*} (Γ : FatGraph V L) (h : ∀ x, ∃ i, Γ.target i = x) :
    Γ.Plaquette ≃ Quotient (Equiv.Perm.SameCycle.setoid Γ.facePerm) :=
  haveI : IsEmpty {x : V // ∀ i, Γ.target i ≠ x} :=
    ⟨fun x => (h x.1).elim fun i hi => x.2 i hi⟩
  Equiv.sumEmpty _ _

/-- The links at a vertex form one cycle: both ends of a loop cannot be fixed by `next`. -/
theorem fatGraph_unit_next_ne_one (Γ : FatGraph Unit Bool) : Γ.next ≠ 1 := by
  intro h
  have := Γ.sameCycle true false rfl
  rw [h, Equiv.Perm.sameCycle_one] at this
  exact Bool.noConfusion this

/-- At the torus vertex, `b ≤ a⁻¹` (clockwise from the cilium, `b` comes first). -/
theorem torus_linkLE : torus.linkLE 1 2 :=
  ⟨0, rfl, 1, 2, by norm_num, by decide, by decide, by decide⟩

/-- At the torus vertex, `a⁻¹ ≤ b` fails: the order is linear, not cyclic. -/
theorem torus_not_linkLE : ¬ torus.linkLE 2 1 := by
  rintro ⟨c, hc, m, n, hmn, hm, hn, hw⟩
  replace hc : c = 0 := hc
  subst hc
  have hn4 : n < 4 := by
    by_contra h
    exact hw 4 (by omega) (by norm_num) (by decide)
  clear hw
  interval_cases n <;> interval_cases m <;> revert hm hn <;> decide

/-- A vertex carries one cilium: the two links of a loop are not both first. -/
theorem ciliatedGraph_unit_cilium (Γ : CiliatedGraph Unit Bool) :
    ¬ (true ∈ Γ.cilium ∧ false ∈ Γ.cilium) := fun h =>
  Bool.noConfusion (Γ.cilium_unique _ h.1 _ h.2 rfl)

/-- Two links into two different vertices are each alone in their cyclic order: with one link at
each vertex the successor is the identity. -/
theorem fatGraph_next_eq_one (Γ : FatGraph Bool Bool) (h : Function.Injective Γ.target) :
    Γ.next = 1 :=
  Equiv.ext fun i => h (Γ.target_next i)

/-- A vertex with links has a cilium: the cilia of a graph with a link do not form the empty
set. -/
theorem ciliatedGraph_cilium_nonempty (Γ : CiliatedGraph Unit Bool) : Γ.cilium.Nonempty :=
  let ⟨c, hc, _⟩ := Γ.exists_cilium true
  ⟨c, hc⟩

/-- A ciliated graph carries no marked point: none of its plaquettes is marked. -/
theorem ciliatedGraph_markedPlaquette {V L : Type*} (Γ : CiliatedGraph V L) :
    Γ.toFatGraph.markedPlaquette = ∅ :=
  Set.eq_empty_of_forall_notMem fun p hp => match p, hp with
    | .inl _, ⟨_, hi, _⟩ => (Γ.marked_eq_empty ▸ hi : _ ∈ (∅ : Set L))
    | .inr x, hx => (Γ.markedVertices_eq_empty ▸ (hx : x.1 ∈ Γ.markedVertices) : x.1 ∈ (∅ : Set V))

/-- A ciliated graph may have a vertex without links: there is then no cilium to record. -/
theorem ciliatedGraph_point : ∃ Γ : CiliatedGraph Unit Empty, Γ.cilium = ∅ :=
  ⟨{ point with
      markedVertices := ∅
      target_ne_markedVertices := fun i => i.elim
      marked_eq_empty := rfl
      markedVertices_eq_empty := rfl
      cilium := ∅
      exists_cilium := fun i => i.elim
      cilium_unique := fun i => i.elim }, rfl⟩

/-- `U(true) = 1`, `U(false) = -1` in `Multiplicative ℤ` is a graph connection on the segment. -/
theorem segment_isGraphConnection : segment.toLinkGraph.IsGraphConnection
    (fun i => if i then Multiplicative.ofAdd (1 : ℤ) else Multiplicative.ofAdd (-1)) := by
  unfold LinkGraph.IsGraphConnection; decide

/-- A constant nontrivial assignment is not a graph connection. -/
theorem segment_not_isGraphConnection :
    ¬ segment.toLinkGraph.IsGraphConnection (fun _ => Multiplicative.ofAdd (1 : ℤ)) := by
  unfold LinkGraph.IsGraphConnection; decide

/-- In a group, the convention says `U(-i) = U(i)⁻¹`. -/
theorem isGraphConnection_iff {V L G : Type*} [Group G] (Γ : LinkGraph V L) (U : L → G) :
    Γ.IsGraphConnection U ↔ ∀ i, U (Γ.reverse i) = (U i)⁻¹ :=
  ⟨fun h i => eq_inv_of_mul_eq_one_right (h i).1, fun h i => by
    rw [h i]; exact ⟨mul_inv_cancel _, inv_mul_cancel _⟩⟩

/-- Gauge transformations form a right action: `(U^h)^{h'} = U^{h h'}`. -/
theorem gaugeTransform_gaugeTransform {V L G : Type*} [Group G] (Γ : LinkGraph V L)
    (h h' : V → G) (U : L → G) :
    Γ.gaugeTransform h' (Γ.gaugeTransform h U) = Γ.gaugeTransform (h * h') U := by
  funext i
  simp [LinkGraph.gaugeTransform, mul_assoc, mul_inv_rev]

/-- Gauge transformations preserve graph connections. -/
theorem isGraphConnection_gaugeTransform {V L G : Type*} [Group G] (Γ : LinkGraph V L)
    (h : V → G) (U : L → G) (hU : Γ.IsGraphConnection U) :
    Γ.IsGraphConnection (Γ.gaugeTransform h U) := by
  rw [isGraphConnection_iff] at hU ⊢
  intro i
  simp [LinkGraph.gaugeTransform, LinkGraph.source, Γ.reverse_reverse, hU, mul_inv_rev, mul_assoc]

/-- On the segment, `h(false) = g` acts on link `true` (from `false` to `true`) by `g⁻¹ U`. -/
theorem segment_gaugeTransform : segment.toLinkGraph.gaugeTransform
    (fun x => if x then 1 else Multiplicative.ofAdd (1 : ℤ)) 1 true =
      Multiplicative.ofAdd (-1) := by
  decide

/-- Link variables transform as `ρ(h(s i))⁻¹ U^I(i) ρ(h(t i))`. -/
theorem linkVariable_gaugeTransform {V L G R n : Type*} [Group G] [Semiring R] [Fintype n]
    [DecidableEq n] (Γ : LinkGraph V L) (ρ : G →* Matrix n n R) (h : V → G) (U : L → G) (i : L) :
    linkVariable ρ i (Γ.gaugeTransform h U) =
      ρ (h (Γ.source i))⁻¹ * linkVariable ρ i U * ρ (h (Γ.target i)) := by
  simp only [linkVariable, LinkGraph.gaugeTransform, map_mul]

/-- For a graph connection, `U^I(-i) U^I(i) = 1`. -/
theorem linkVariable_reverse_mul {V L G R n : Type*} [Group G] [Semiring R] [Fintype n]
    [DecidableEq n] (Γ : LinkGraph V L) (ρ : G →* Matrix n n R) (U : L → G)
    (hU : Γ.IsGraphConnection U) (i : L) :
    linkVariable ρ (Γ.reverse i) U * linkVariable ρ i U = 1 := by
  simp [linkVariable, ← map_mul, (hU i).2]

/-- Evaluating the coordinate matrix `U(i)` at matrices `U` gives the link variable `U(i)`. -/
theorem linkMatrix_map_eval {L R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (U : L → Matrix n n R) (i : L) :
    (linkMatrix (n := n) R i).map (MvPolynomial.eval fun v => U v.1 v.2.1 v.2.2) =
      linkVariable (MonoidHom.id _) i U := by
  ext a b
  simp [linkMatrix, linkVariable]

section Holonomy
open scoped Manifold ContDiff Topology

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] {HG : Type*}
  [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup I (minSmoothness ℝ 3) G] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I' ∞ M]

omit [CompleteSpace EG] [FiniteDimensional ℝ EG] in
/-- A path in `G` with zero derivative everywhere is constant. -/
theorem apply_eq_apply_zero_of_hasMFDerivAt_zero {g : ℝ → G}
    (hg : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I g t 0) (t : ℝ) : g t = g 0 := by
  have : IsManifold I 1 G :=
    IsManifold.of_le (n := minSmoothness ℝ 3) ((by norm_num : (1 : WithTop ℕ∞) ≤ 3).trans
      le_minSmoothness)
  have hc : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg t).continuousAt
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq g).2 fun t₀ ↦ ?_) t 0
  set e := extChartAt I (g t₀)
  have hs : IsOpen (g ⁻¹' (chartAt HG (g t₀)).source) :=
    (chartAt HG (g t₀)).open_source.preimage hc
  have hd : ∀ t ∈ g ⁻¹' (chartAt HG (g t₀)).source, HasFDerivAt (e ∘ g) 0 t := fun t ht ↦ by
    have := (hasMFDerivAt_extChartAt (I := I) ht).comp t (hg t)
    erw [ContinuousLinearMap.comp_zero] at this
    exact this.hasFDerivAt
  have hopen := hs.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).fderiv) {e (g t₀)}
  have ht₀ : t₀ ∈ g ⁻¹' (chartAt HG (g t₀)).source := mem_chart_source HG (g t₀)
  filter_upwards [hopen.mem_nhds ⟨ht₀, rfl⟩] with t ⟨ht, hte⟩
  exact (extChartAt I (g t₀)).injOn (by simpa using ht) (mem_extChartAt_source (g t₀)) hte

/-- For the trivial field `A = 0`, the trivial configuration `U = 1` is the configuration
of link variables along any admissible drawing of the graph. -/
theorem isLinkHolonomy_zero_one {V L : Type*} (Γ : LinkGraph V L) (p : V → M) (c : L → ℝ → M)
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (c i)) (h₀ : ∀ i, c i 0 = p (Γ.source i))
    (h₁ : ∀ i, c i 1 = p (Γ.target i)) (hrev : ∀ i t, c (Γ.reverse i) t = c i (1 - t)) :
    Γ.IsLinkHolonomy I I' (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) p c 1 :=
  fun i ↦ ⟨hc i, h₀ i, h₁ i, hrev i, fun _ ↦ 1, ⟨rfl, fun t ↦ by
    have h0 : ∀ x (v : TangentSpace I' x),
        (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) x v = 0 := fun _ _ ↦ rfl
    refine (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) (1 : G) t).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun r ↦ ?_
    simp only [h0, map_zero]
    exact (smul_zero _).symm⟩, rfl⟩

/-- Characterisation: for the trivial field `A = 0` every link variable is `1` (a transport of
`A = 0` has zero derivative, hence is constant at `g 0 = 1`). -/
theorem eq_one_of_isLinkHolonomy_zero {V L : Type*} (Γ : LinkGraph V L) (p : V → M)
    (c : L → ℝ → M) (U : L → G)
    (hU : Γ.IsLinkHolonomy I I' (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) p c U) :
    U = 1 := by
  funext i
  obtain ⟨-, -, -, -, g, hg, hgi⟩ := hU i
  rw [hgi]
  refine (apply_eq_apply_zero_of_hasMFDerivAt_zero I (fun t ↦ ?_) 1).trans hg.apply_zero
  have h0 : ∀ x (v : TangentSpace I' x),
      (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) x v = 0 := fun _ _ ↦ rfl
  refine (hg.hasMFDerivAt t).congr_mfderiv ?_
  refine ContinuousLinearMap.ext fun r ↦ ?_
  simp only [h0, map_zero]
  exact smul_zero _

/-- Eq. (2.43) for the link variables of the trivial field: `U(i) U(-i) = U(-i) U(i) = 1`. -/
theorem isGraphConnection_of_isLinkHolonomy_zero {V L : Type*} (Γ : LinkGraph V L) (p : V → M)
    (c : L → ℝ → M) (U : L → G)
    (hU : Γ.IsLinkHolonomy I I' (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) p c U) :
    Γ.IsGraphConnection U := by
  obtain rfl := eq_one_of_isLinkHolonomy_zero I I' Γ p c U hU
  exact fun _ ↦ ⟨mul_one _, mul_one _⟩

/-- Non-instance: a drawing whose path for `i` does not start at the position of `s(i)` carries
no configuration of link variables. -/
theorem not_isLinkHolonomy_of_ne_source {V L : Type*} (Γ : LinkGraph V L)
    (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) (p : V → M) (c : L → ℝ → M)
    (U : L → G) (i : L) (h : c i 0 ≠ p (Γ.source i)) : ¬ Γ.IsLinkHolonomy I I' A p c U :=
  fun hU ↦ h (hU i).2.1

end Holonomy

/-- The sign: `{A₀(f), A₁(g)} = -2π/k` for unit smearings at a point. -/
theorem gaugeFieldBracket_dirac (k : ℝ) :
    gaugeFieldBracket (ι := Unit) (Measure.dirac ()) k (fun _ i _ => ![1, 0] i)
      (fun _ i _ => ![0, 1] i) =
      -(2 * Real.pi / k) := by
  simp [gaugeFieldBracket]

/-- The bracket is antisymmetric. -/
theorem gaugeFieldBracket_comm {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] (μ : Measure Z)
    (k : ℝ) (f g : Z → Fin 2 → ι → ℝ) :
    gaugeFieldBracket μ k f g = -gaugeFieldBracket μ k g f := by
  unfold gaugeFieldBracket
  have : ∀ z, ∑ a, (g z 0 a * f z 1 a - g z 1 a * f z 0 a) =
      -∑ a, (f z 0 a * g z 1 a - f z 1 a * g z 0 a) := fun z => by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  simp only [this, integral_neg]; ring

/-- Different Lie algebra components commute (`δ^{ab}`). -/
theorem gaugeFieldBracket_ne_component (k : ℝ) :
    gaugeFieldBracket (ι := Bool) (Measure.dirac ()) k
      (fun _ i a => if a = true then ![1, 0] i else 0)
      (fun _ i a => if a = true then 0 else ![0, 1] i) = 0 := by
  simp [gaugeFieldBracket]

/-- The degenerate level `k = 0`, excluded by the source, gives the zero bracket (`2π/0 = 0`). -/
theorem gaugeFieldBracket_level_zero {Z ι : Type*} [MeasurableSpace Z] [Fintype ι]
    (μ : Measure Z) (f g : Z → Fin 2 → ι → ℝ) :
    gaugeFieldBracket μ 0 f g = 0 := by
  simp [gaugeFieldBracket]

/-- The bracket `{p, q} = p' q'` on `ℚ[X]`, which vanishes on constants. -/
def derivBracket : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ →ₗ[ℚ] Polynomial ℚ :=
  (LinearMap.mul ℚ (Polynomial ℚ)).compl₁₂ Polynomial.derivative Polynomial.derivative

/-- Every bracket is consistent with itself. -/
theorem consistentBrackets_refl {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (b : A →ₗ[R] A →ₗ[R] A) (S : Subalgebra R A) : ConsistentBrackets b b (AlgHom.id R A) S :=
  fun _ _ _ _ => rfl

/-- Brackets agreeing on gauge-invariant (here: constant) functions but not elsewhere are
consistent. -/
theorem consistentBrackets_off_invariants :
    ConsistentBrackets 0 derivBracket (AlgHom.id ℚ (Polynomial ℚ)) ⊥ ∧
      derivBracket Polynomial.X Polynomial.X ≠ 0 := by
  refine ⟨fun f hf g hg => ?_, by simp [derivBracket]⟩
  rw [Algebra.mem_bot] at hf hg
  obtain ⟨c, rfl⟩ := hf
  obtain ⟨d, rfl⟩ := hg
  simp [derivBracket]

/-- A bracket and its negative are not consistent on all functions. -/
theorem not_consistentBrackets_neg :
    ¬ ConsistentBrackets derivBracket (-derivBracket) (AlgHom.id ℚ (Polynomial ℚ)) ⊤ := by
  intro h
  have h1 := congrArg (Polynomial.eval 0)
    (h Polynomial.X Algebra.mem_top Polynomial.X Algebra.mem_top)
  norm_num [derivBracket] at h1

/-- The biderivation takes the prescribed values on the variables. -/
theorem bracketOfGenerators_X {σ R : Type*} [CommRing R] [Fintype σ]
    (P : σ → σ → MvPolynomial σ R) (v w : σ) :
    MvPolynomial.bracketOfGenerators P (X v) (X w) = P v w := by
  classical
  simp [MvPolynomial.bracketOfGenerators, Pi.single_apply]

/-- The biderivation with given values is that of the bivector with these values. -/
theorem bracketOfGenerators_eq_bivectorBracket {σ R : Type*} [CommRing R] [Fintype σ]
    (P : σ → σ → MvPolynomial σ R) (f g : MvPolynomial σ R) :
    MvPolynomial.bracketOfGenerators P f g = MvPolynomial.bivectorBracket P f g := by
  simp only [MvPolynomial.bracketOfGenerators, MvPolynomial.bivectorBracket, LinearMap.mk₂_apply]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring

/-- `{U_{ab}, U_{cd}} = Σ_{e,f} U_{ae} U_{cf} r^{ef}_{bd} - Σ_{e,f} r^{ac}_{ef} U_{eb} U_{fd}`: the
legs of `U₁ U₂ r - r U₁ U₂`. -/
theorem rMatrixBracket_X_X {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (r : Matrix (n × n) (n × n) R) (a b c d : n) :
    MvPolynomial.rMatrixBracket r (X (a, b)) (X (c, d)) =
      ∑ e, ∑ f, X (a, e) * X (c, f) * C (r (e, f) (b, d)) -
        ∑ e, ∑ f, C (r (a, c) (e, f)) * (X (e, b) * X (f, d)) := by
  simp only [MvPolynomial.rMatrixBracket, bracketOfGenerators_X, mul_assoc (Matrix.map r C)]
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- **The r-matrix bracket is a Poisson bracket**, for a solution `r` of the classical Yang–Baxter
equation whose symmetric part is a combination of the identity and the flip. -/
theorem rMatrixBracket_isPoisson {R n : Type*} [CommRing R] [Invertible (2 : R)] [Fintype n]
    [DecidableEq n] {r : Matrix (n × n) (n × n) R} {a b : R}
    (h : r + r.submatrix Prod.swap Prod.swap =
      a • 1 + b • .of fun x y => if y = x.swap then 1 else 0)
    (hr : ComplementaryLemmas.Sklyanin.yangBaxter r = 0) :
    (∀ f, MvPolynomial.rMatrixBracket r f f = 0) ∧ ∀ f g k,
      MvPolynomial.rMatrixBracket r f (MvPolynomial.rMatrixBracket r g k) =
        MvPolynomial.rMatrixBracket r (MvPolynomial.rMatrixBracket r f g) k +
          MvPolynomial.rMatrixBracket r g (MvPolynomial.rMatrixBracket r f k) := by
  simp only [MvPolynomial.rMatrixBracket, bracketOfGenerators_eq_bivectorBracket]
  exact ComplementaryLemmas.Sklyanin.bivectorBracket_isPoisson h hr

/-- The values of the bracket of the standard r-matrix
`∑ᵢ Eᵢᵢ ⊗ Eᵢᵢ + 2 ∑_{i < j} Eᵢⱼ ⊗ Eⱼᵢ` of `gl m`. -/
theorem rMatrixBracket_standard {R m : Type*} [CommRing R] [Fintype m] [LinearOrder m]
    (a b c d : m) :
    MvPolynomial.rMatrixBracket (ComplementaryLemmas.Sklyanin.standard R) (X (a, b)) (X (c, d)) =
      C (ComplementaryLemmas.Sklyanin.weight R d b - ComplementaryLemmas.Sklyanin.weight R a c) *
        (X (a, d) * X (c, b)) := by
  have h := ComplementaryLemmas.Sklyanin.table_standard (R := R) a b c d
  rw [ComplementaryLemmas.Sklyanin.table_apply] at h
  rw [rMatrixBracket_X_X, ← neg_sub, h, ← neg_mul, ← map_neg, neg_sub]

/-- The bracket of the standard r-matrix is a Poisson bracket. -/
theorem rMatrixBracket_standard_isPoisson {R m : Type*} [CommRing R] [Invertible (2 : R)]
    [Fintype m] [LinearOrder m] :
    let B : MvPolynomial (m × m) R → MvPolynomial (m × m) R → MvPolynomial (m × m) R :=
      MvPolynomial.rMatrixBracket (ComplementaryLemmas.Sklyanin.standard R)
    (∀ f, B f f = 0) ∧ ∀ f g k, B f (B g k) = B (B f g) k + B g (B f k) := by
  refine rMatrixBracket_isPoisson (a := 0) (b := 2) ?_ ComplementaryLemmas.Sklyanin.yangBaxter_standard
  refine (ComplementaryLemmas.Sklyanin.standard_add_flip (R := R) (m := m)).trans ?_
  ext x y
  simp [Prod.swap]

/-- On the entries of a matrix representation of an affine group the r-matrix bracket is the
Sklyanin bracket of the group. -/
theorem sklyaninBracket_eq_rMatrixBracket.{u, v} {R : Type u} [CommRing R]
    {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ} {n : Type v} [Fintype n] [DecidableEq n]
    (t : HopfAlgebra.TangentLieAlgebra R G ⊗[R] HopfAlgebra.TangentLieAlgebra R G)
    (u : Matrix n n (HopfAlgebra.FunctionAlgebra R G))
    (hu : ∀ a b, Coalgebra.comul (R := R) (u a b) = ∑ c, u a c ⊗ₜ[R] u c b)
    (f g : MvPolynomial (n × n) R) :
    let r : Matrix (n × n) (n × n) R := .of fun x y =>
      TensorProduct.dualDistrib R _ _ (TensorProduct.map (HopfAlgebra.TangentLieAlgebra.toDual R G)
        (HopfAlgebra.TangentLieAlgebra.toDual R G) t) (u x.1 y.1 ⊗ₜ u x.2 y.2)
    let φ : MvPolynomial (n × n) R →ₐ[R] HopfAlgebra.FunctionAlgebra R G :=
      aeval fun v => u v.1 v.2
    HopfAlgebra.sklyaninBracket R G t (φ f) (φ g) = φ (MvPolynomial.rMatrixBracket r f g) := by
  intro r φ
  rw [MvPolynomial.rMatrixBracket, bracketOfGenerators_eq_bivectorBracket]
  exact (ComplementaryLemmas.Sklyanin.aeval_bivectorBracket t u hu f g).symm

/-- For `sl₂` (`h = H/√2`, `t_α = E`, `t_{-α} = F`), `r = ½ H ⊗ H + 2 E ⊗ F`, the `r₊` of the
classical r-matrix node. -/
theorem standardRMatrix_sl2 {L : Type*} [AddCommGroup L] [Module ℝ L] (H E F : L) :
    LieAlgebra.standardRMatrix ℝ (fun _ : Unit => (√2)⁻¹ • H) (fun _ : Unit => E) (fun _ => F) =
      (1 / 2 : ℝ) • H ⊗ₜ H + (2 : ℝ) • E ⊗ₜ F := by
  simp only [LieAlgebra.standardRMatrix, Finset.univ_unique, Finset.sum_singleton, smul_tmul_smul]
  rw [show (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num]

/-- `r'` is the flip of `r`. -/
theorem standardRMatrix'_eq_comm {R L ι Φ : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [Fintype ι] [Fintype Φ] (h : ι → L) (e f : Φ → L) :
    LieAlgebra.standardRMatrix' R h e f =
      TensorProduct.comm R L L (LieAlgebra.standardRMatrix R h e f) := by
  simp [LieAlgebra.standardRMatrix, LieAlgebra.standardRMatrix', map_sum]

/-- Rule (1), locality: links without a common endpoint commute. -/
theorem graphConnectionBracket_local {V L R n : Type*} [Fintype L] [CommRing R] [Fintype n]
    [DecidableEq n] (Γ : CiliatedGraph V L) (κ : R) (r : Matrix (n × n) (n × n) R) (i j : L)
    (a b c d : n) (h1 : Γ.target i ≠ Γ.target j) (h2 : Γ.target i ≠ Γ.toLinkGraph.source j)
    (h3 : Γ.toLinkGraph.source i ≠ Γ.target j)
    (h4 : Γ.toLinkGraph.source i ≠ Γ.toLinkGraph.source j) :
    Γ.graphConnectionBracket κ r (X (i, a, b)) (X (j, c, d)) = 0 := by
  simp [CiliatedGraph.graphConnectionBracket, bracketOfGenerators_X, CiliatedGraph.linkBracket,
    h1, h2, h3, h4]

/-- The bracket of two link matrix elements is the `((a, c), (b, d))` entry of `{U(i)₁, U(j)₂}`. -/
theorem graphConnectionBracket_X_X {V L R n : Type*} [Fintype L] [CommRing R] [Fintype n]
    [DecidableEq n] (Γ : CiliatedGraph V L) (κ : R) (r : Matrix (n × n) (n × n) R) (i j : L)
    (a b c d : n) :
    Γ.graphConnectionBracket κ r (X (i, a, b)) (X (j, c, d)) =
      Γ.linkBracket κ r i j (a, c) (b, d) := by
  simp only [CiliatedGraph.graphConnectionBracket, bracketOfGenerators_X]

/-- In the star, link `0` is elder than link `1`. -/
theorem star_linkLE : star.linkLE 0 1 :=
  ⟨0, (by decide : (0 : Fin 4) ≠ 1), 0, 1, by norm_num, rfl, by decide, by decide⟩

/-- In the star, link `1` is not elder than link `0`. -/
theorem star_not_linkLE : ¬ star.linkLE 1 0 := by
  rintro ⟨c, hc, m, n, hmn, hm, hn, hw⟩
  replace hc : c ≠ 1 := hc
  have h2 : ∀ c : Fin 4, (star.next ^ 2) c = c := by decide
  have hn2 : n < 2 := by
    by_contra h
    exact hw 2 (by omega) (by norm_num) (h2 c)
  clear hw h2
  interval_cases n <;> interval_cases m <;> revert c <;> decide

/-- Rule (3): `{U(0)₁, U(1)₂} = κ U(0)₁ U(1)₂ r` for the elder link `0`. -/
theorem star_linkBracket_elder {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (κ : R)
    (r : Matrix (n × n) (n × n) R) :
    star.linkBracket κ r 0 1 =
      (linkMatrix R 0 ⊗ₖ 1) * (1 ⊗ₖ linkMatrix R 1) * (κ • r).map C := by
  simp only [CiliatedGraph.linkBracket]
  rw [if_pos (show star.target 0 = star.target 1 by decide),
    if_neg (show ¬ star.target 0 = star.toLinkGraph.source 1 by decide),
    if_neg (show ¬ star.toLinkGraph.source 0 = star.target 1 by decide),
    if_neg (show ¬ star.toLinkGraph.source 0 = star.toLinkGraph.source 1 by decide),
    if_pos (show star.linkLE 0 1 ∧ (0 : Fin 4) ≠ 1 from ⟨star_linkLE, by decide⟩)]
  simp only [sub_zero, add_zero]

/-- Rule (3), otherwise: `{U(1)₁, U(0)₂} = -κ U(1)₁ U(0)₂ r'`. -/
theorem star_linkBracket_younger {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (κ : R)
    (r : Matrix (n × n) (n × n) R) :
    star.linkBracket κ r 1 0 = (linkMatrix R 1 ⊗ₖ 1) * (1 ⊗ₖ linkMatrix R 0) *
      -(κ • r.submatrix Prod.swap Prod.swap).map C := by
  simp only [CiliatedGraph.linkBracket]
  rw [if_pos (show star.target 1 = star.target 0 by decide),
    if_neg (show ¬ star.target 1 = star.toLinkGraph.source 0 by decide),
    if_neg (show ¬ star.toLinkGraph.source 1 = star.target 0 by decide),
    if_neg (show ¬ star.toLinkGraph.source 1 = star.toLinkGraph.source 0 by decide),
    if_neg (show ¬ (star.linkLE 1 0 ∧ (1 : Fin 4) ≠ 0) from fun h => star_not_linkLE h.1)]
  simp only [sub_zero, add_zero]

/-- Rule (2): `{U(0)₁, U(0)₂} = κ (r U(0)₁ U(0)₂ - U(0)₁ U(0)₂ r')`. -/
theorem star_linkBracket_self {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (κ : R)
    (r : Matrix (n × n) (n × n) R) :
    star.linkBracket κ r 0 0 = (κ • r).map C * (linkMatrix R 0 ⊗ₖ 1) * (1 ⊗ₖ linkMatrix R 0) -
      (linkMatrix R 0 ⊗ₖ 1) * (1 ⊗ₖ linkMatrix R 0) *
        (κ • r.submatrix Prod.swap Prod.swap).map C := by
  simp only [CiliatedGraph.linkBracket]
  rw [if_pos trivial, if_pos trivial,
    if_neg (show ¬ star.target 0 = star.toLinkGraph.source 0 by decide),
    if_neg (show ¬ star.toLinkGraph.source 0 = star.target 0 by decide),
    if_neg (show ¬ (star.linkLE 0 0 ∧ (0 : Fin 4) ≠ 0) from fun h => h.2 rfl),
    if_pos (show star.linkLE (star.reverse 0) (star.reverse 0) from
      ⟨2, (by decide : (2 : Fin 4) ≠ 1), 0, 0, le_rfl, rfl, rfl, by decide⟩)]
  rw [sub_zero, sub_zero, mul_neg, neg_add_eq_sub]

/-- A pair of links related by a power of `f` lies on one cycle of `f`. -/
theorem sameCycle_of_exists_pow {α : Type*} (f : Equiv.Perm α) {x y : α} {m : ℕ}
    (h : ∃ k : Fin m, (f ^ (k : ℕ)) x = y) : f.SameCycle x y :=
  let ⟨k, hk⟩ := h
  ⟨((k : ℕ) : ℤ), by rw [zpow_natCast]; exact hk⟩

/-- The target map of the tetrahedron. Vertices `0 1 2 3`; the edges `01 02 03 12 13 23`
are the links `0 … 5`, each pointing towards its larger vertex; `i + 6 = -i` points back. -/
def tetrahedronTarget : Fin 12 → Fin 4 := ![1, 2, 3, 2, 3, 3, 0, 0, 0, 1, 1, 2]

/-- The graph of oriented links of the tetrahedron, the smallest triangulation of a closed
oriented surface (the sphere): `t(k) = ` larger end of edge `k`, `t(k + 6) = ` smaller end. -/
def tetrahedron : LinkGraph (Fin 4) (Fin 12) where
  reverse i := i + 6
  reverse_reverse := by decide
  reverse_ne := by decide
  target := tetrahedronTarget

/-- `s(i) = t(-i)`: link `0` (edge `01`) runs from vertex `0` to vertex `1`. -/
theorem tetrahedron_source_zero : tetrahedron.source 0 = 0 ∧ tetrahedron.target 0 = 1 := by
  decide

/-- Every vertex of the tetrahedron is the target of exactly three links (a 3-valent graph). -/
theorem tetrahedron_three_links :
    ∀ x : Fin 4, (Finset.univ.filter fun i => tetrahedron.target i = x).card = 3 := by
  decide

/-- The clockwise successor on the tetrahedron drawn on the sphere, vertex `3` inside
the triangle `0 1 2` (counterclockwise in the plane): the 3-cycles `(7 8 6)` at vertex `0`,
`(0 10 9)` at vertex `1`, `(3 11 1)` at vertex `2` and `(4 2 5)` at vertex `3`. -/
def tetrahedronNext : Equiv.Perm (Fin 12) :=
  Equiv.swap 7 8 * Equiv.swap 8 6 * (Equiv.swap 0 10 * Equiv.swap 10 9) *
    (Equiv.swap 3 11 * Equiv.swap 11 1) * (Equiv.swap 4 2 * Equiv.swap 2 5)

/-- The successor as a table. -/
theorem tetrahedronNext_apply :
    ∀ i, tetrahedronNext i = ![10, 3, 5, 11, 2, 4, 7, 8, 6, 0, 9, 1] i := by
  decide

/-- Links with a common target are related by `next`, `next²` or `next⁰`. -/
theorem tetrahedron_sameCycle_aux : ∀ i j : Fin 12, tetrahedronTarget i = tetrahedronTarget j →
    ∃ k : Fin 3, (tetrahedronNext ^ (k : ℕ)) i = j := by
  decide

/-- The tetrahedron as an oriented fat graph on the sphere; the marked plaquette is the
triangle `0 4 8` (edges `01`, `13`, `30`). -/
def tetrahedronFat : FatGraph (Fin 4) (Fin 12) :=
  { tetrahedron with
    next := tetrahedronNext
    target_next := by decide
    sameCycle := fun i j h => sameCycle_of_exists_pow _ (tetrahedron_sameCycle_aux i j h)
    finite_links := inferInstance
    finite_vertices := inferInstance
    marked := {i | i = 0 ∨ i = 4 ∨ i = 8}
    marked_face := by decide
    markedVertices := ∅
    target_ne_markedVertices := fun _ _ => False.elim }

/-- The face permutation `i ↦ -(next i) = next i + 6` of the tetrahedron as a table: the four
triangles `(0 4 8)`, `(1 9 6)`, `(2 11 7)`, `(3 5 10)`. -/
theorem tetrahedronFat_facePerm_apply :
    ∀ i, tetrahedronFat.facePerm i = ![4, 9, 11, 5, 8, 10, 1, 2, 0, 6, 3, 7] i := by
  decide

/-- The plaquettes of the tetrahedron are triangles: the face permutation has order `3` and no
fixed point, and `0 → 4 → 8 → 0` is one of its four cycles. -/
theorem tetrahedronFat_plaquettes :
    (∀ i, tetrahedronFat.facePerm (tetrahedronFat.facePerm (tetrahedronFat.facePerm i)) = i) ∧
      (∀ i, tetrahedronFat.facePerm i ≠ i) ∧
        tetrahedronFat.facePerm 0 = 4 ∧ tetrahedronFat.facePerm 4 = 8 := by
  have h := tetrahedronFat_facePerm_apply
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [h, h, h]; revert i; decide
  · rw [h]; revert i; decide
  · rw [h]; decide
  · rw [h]; decide

/-- The target map of the theta graph: edges `a b c` are the links `0 1 2` pointing
towards vertex `0`; `i + 3 = -i` points towards vertex `1`. -/
def thetaTarget : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]

/-- The clockwise successor of the theta graph on the torus, `a → b → c → a` at both
vertices (the 3-cycles `(0 1 2)` and `(3 4 5)`). -/
def thetaNext : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 3 4 * Equiv.swap 4 5)

/-- Links with a common target are related by `next`, `next²` or `next⁰`. -/
theorem theta_sameCycle_aux : ∀ i j : Fin 6, thetaTarget i = thetaTarget j →
    ∃ k : Fin 3, (thetaNext ^ (k : ℕ)) i = j := by
  decide

/-- The theta graph drawn on the torus: two 3-valent vertices, three edges `a b c`, clockwise
order `a b c` at both vertices; the face permutation is one 6-cycle, so the complement is one
hexagonal plaquette (`χ = 2 - 3 + 1 = 0`), which carries the marked point. -/
def theta : FatGraph (Fin 2) (Fin 6) where
  reverse i := i + 3
  reverse_reverse := by decide
  reverse_ne := by decide
  target := thetaTarget
  next := thetaNext
  target_next := by decide
  sameCycle i j h := sameCycle_of_exists_pow _ (theta_sameCycle_aux i j h)
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := Set.univ
  marked_face _ := by simp
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- Any two links of the theta graph on the torus lie on one cycle of the face
permutation (`0 → 4 → 2 → 3 → 1 → 5 → 0`). -/
theorem theta_facePerm_aux : ∀ i j : Fin 6, ∃ k : Fin 6, (theta.facePerm ^ (k : ℕ)) i = j := by
  decide

/-- The theta graph on the torus has one plaquette. -/
theorem theta_one_plaquette : ∀ i j, theta.facePerm.SameCycle i j := fun i j =>
  sameCycle_of_exists_pow _ (theta_facePerm_aux i j)

/-- The theta graph on the torus has exactly one plaquette. -/
theorem theta_plaquette_subsingleton : Subsingleton theta.Plaquette :=
  haveI : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid theta.facePerm)) :=
    ⟨fun p q => Quotient.inductionOn₂ p q fun a b => Quotient.sound (theta_one_plaquette a b)⟩
  (plaquetteEquiv theta (by decide)).subsingleton

/-- The ciliated theta graph on the torus: cilium before `a` at vertex `0` (link `0`) and before
`-a` at vertex `1` (link `3`), so `a ≤ b ≤ c` at vertex `0` and `-a ≤ -b ≤ -c` at vertex `1`. -/
def thetaCil : CiliatedGraph (Fin 2) (Fin 6) :=
  { theta with
    marked := ∅
    marked_face := fun _ => Iff.rfl
    markedVertices := ∅
    target_ne_markedVertices := fun _ _ => False.elim
    marked_eq_empty := rfl
    markedVertices_eq_empty := rfl
    cilium := {c | c = 0 ∨ c = 3}
    exists_cilium := by decide
    cilium_unique := by decide }

/-- At vertex `0` of the ciliated theta graph, `a ≤ b` and `b ≤ c`. -/
theorem thetaCil_linkLE : thetaCil.linkLE 0 1 ∧ thetaCil.linkLE 1 2 :=
  ⟨⟨0, Or.inl rfl, 0, 1, by norm_num, by decide, by decide, by decide⟩,
    ⟨0, Or.inl rfl, 1, 2, by norm_num, by decide, by decide, by decide⟩⟩

/-- At vertex `0`, `c ≤ a` fails: the order is linear, not cyclic (the cilium sits between `c`
and `a`). -/
theorem thetaCil_not_linkLE : ¬ thetaCil.linkLE 2 0 := by
  rintro ⟨c, hc, m, n, hmn, hm, hn, hw⟩
  replace hc : c = 0 ∨ c = 3 := hc
  have h3 : ∀ c : Fin 6, (thetaCil.next ^ 3) c = c := by decide
  have hn3 : n < 3 := by
    by_contra h
    exact hw 3 (by omega) (by norm_num) (h3 c)
  clear hw h3
  interval_cases n <;> interval_cases m <;> revert c <;> decide

/-- The vertex of the one-vertex cell decomposition of the torus (a named one-point carrier). -/
inductive TorusVertex
  | pt
  deriving DecidableEq

/-- Oriented links of the one-vertex torus graph: `a = 0`, `b = 1`, `-a = 2`, `-b = 3`. -/
def torusLink : LinkGraph TorusVertex (Fin 4) where
  reverse i := i + 2
  reverse_reverse := by decide
  reverse_ne := by decide
  target _ := TorusVertex.pt

/-- The one-vertex fat graph of the torus, clockwise order `a b a⁻¹ b⁻¹`, its plaquette marked. -/
def torusFat : FatGraph TorusVertex (Fin 4) :=
  { torusLink with
    next := Equiv.addRight 1
    target_next := by decide
    sameCycle := by decide
    finite_links := inferInstance
    finite_vertices := Finite.of_surjective (fun _ : Unit => TorusVertex.pt) fun x =>
      ⟨(), by cases x; rfl⟩
    marked := Set.univ
    marked_face := fun _ => by simp
    markedVertices := ∅
    target_ne_markedVertices := fun _ _ => False.elim }

/-- The ciliated torus graph: cilium just before `a = 0`. -/
def torusCil : CiliatedGraph TorusVertex (Fin 4) :=
  { torusFat with
    marked := ∅
    marked_face := fun _ => Iff.rfl
    markedVertices := ∅
    target_ne_markedVertices := fun _ _ => False.elim
    marked_eq_empty := rfl
    markedVertices_eq_empty := rfl
    cilium := {c | c = 0}
    exists_cilium := by decide
    cilium_unique := by decide }

/-- Iterating the cyclic order keeps the target: `t(next^m i) = t(i)`. -/
theorem target_next_pow {V L : Type*} (Γ : FatGraph V L) (m : ℕ) (i : L) :
    Γ.target ((Γ.next ^ m) i) = Γ.target i := by
  induction m generalizing i with
  | zero => simp
  | succ m ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, Γ.target_next]

/-- Comparable links share their target: the order of a ciliated graph lives at one vertex. -/
theorem target_eq_of_linkLE {V L : Type*} (Γ : CiliatedGraph V L) {i j : L}
    (h : Γ.linkLE i j) : Γ.target i = Γ.target j := by
  obtain ⟨c, -, m, n, -, hm, hn, -⟩ := h
  rw [← hm, ← hn, target_next_pow Γ.toFatGraph, target_next_pow Γ.toFatGraph]

/-- The two loops of the torus graph are distinct edges: `-a = a⁻¹ ≠ b`. -/
theorem torusLink_reverse_zero : torusLink.reverse 0 = 2 ∧ torusLink.reverse 0 ≠ 1 := by decide

/-- The torus graph has one vertex: `next` is a single 4-cycle. -/
theorem torusFat_next_sameCycle : ∀ i j, torusFat.next.SameCycle i j := by decide

/-- The torus graph has one plaquette (`χ = 1 - 2 + 1 = 0`). -/
theorem torusFat_one_plaquette : ∀ i j, torusFat.facePerm.SameCycle i j := by decide

/-- At the torus vertex, `b ≤ a⁻¹` from the cilium (clockwise `a b a⁻¹ b⁻¹`). -/
theorem torusCil_linkLE : torusCil.linkLE 1 2 :=
  ⟨0, rfl, 1, 2, by norm_num, by decide, by decide, by decide⟩

/-- At the torus vertex, `a⁻¹ ≤ b` fails: the order from the cilium is linear, not cyclic. -/
theorem torusCil_not_linkLE : ¬ torusCil.linkLE 2 1 := by
  rintro ⟨c, hc, m, n, hmn, hm, hn, hw⟩
  replace hc : c = 0 := hc
  subst hc
  have hn4 : n < 4 := by
    by_contra h
    exact hw 4 (by omega) (by norm_num) (by decide)
  clear hw
  interval_cases n <;> interval_cases m <;> revert hm hn <;> decide

/-- Links at different vertices of the theta graph are not comparable (`t(0) = 0 ≠ 1 = t(3)`). -/
theorem thetaCil_not_linkLE_of_ne_target : ¬ thetaCil.linkLE 0 3 := fun h =>
  absurd (target_eq_of_linkLE thetaCil h) (by decide)

/-- The theta graph drawn on the torus: `V - E + F = 2 - 3 + 1 = 0`, so genus `1`. -/
theorem theta_eulerChar : theta.eulerChar = 0 ∧ theta.genus = 1 := by
  have hP : Nat.card theta.Plaquette = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨theta_plaquette_subsingleton, ⟨theta.plaquetteOf 0⟩⟩
  have hE : FatGraph.eulerChar theta = 0 := by
    simp only [FatGraph.eulerChar, hP, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num
  exact ⟨hE, by simp only [FatGraph.genus, hE]; norm_num⟩

/-- The one plaquette of the theta graph carries the marked point; the segment has none. -/
theorem theta_markedPlaquette :
    theta.markedPlaquette = Set.univ ∧ segment.markedPlaquette = ∅ := by
  refine ⟨Set.eq_univ_of_forall fun p => ?_, Set.eq_empty_of_forall_notMem fun p hp => ?_⟩
  · match p with
    | .inl p => exact Quotient.inductionOn p fun i => ⟨i, Set.mem_univ _, rfl⟩
    | .inr x => exact ((by decide : ∀ x, ∃ i, theta.target i = x) x.1).elim fun i hi =>
        (x.2 i hi).elim
  · match p, hp with
    | .inl _, ⟨_, hi, _⟩ => exact hi
    | .inr _, hx => exact hx

/-- The vertices of the theta graph are equal or joined by a link. -/
theorem theta_adjacent : ∀ x y : Fin 2,
    x = y ∨ ∃ i, thetaTarget (i + 3) = x ∧ thetaTarget i = y := by
  decide

/-- The theta graph is finite and connected, though no link joins a vertex to itself. -/
theorem theta_isFiniteConnected : theta.IsFiniteConnected := by
  refine ⟨inferInstance, ⟨0⟩, fun x y => ?_⟩
  rcases theta_adjacent x y with rfl | h
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h

/-- The cyclic order of the theta graph at vertex `0` is `a b c` (`next` is the clockwise
successor): `next a = b`, `next b = c`, `next c = a`, and at vertex `1` likewise. -/
theorem theta_next_clockwise :
    theta.next 0 = 1 ∧ theta.next 1 = 2 ∧ theta.next 2 = 0 ∧ theta.next 3 = 4 := by
  decide

/-- Two disjoint segments (a disconnected fat graph on the sphere ⊔ sphere): links
`0 ↔ 1` and `2 ↔ 3`, each pointing towards its own vertex. -/
def twoSegments : FatGraph (Fin 4) (Fin 4) where
  reverse := ![1, 0, 3, 2]
  reverse_reverse := by decide
  reverse_ne := by decide
  target := id
  next := 1
  target_next := by decide
  sameCycle i j (h : i = j) := h ▸ Equiv.Perm.SameCycle.refl _ _
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- Two disjoint segments are finite but not connected: no path of links
leads from vertex `0` to vertex `2`. -/
theorem twoSegments_not_isFiniteConnected : ¬ twoSegments.IsFiniteConnected := by
  rintro ⟨-, -, h⟩
  have key : ∀ y, Relation.ReflTransGen
      (fun a b => ∃ i, twoSegments.source i = a ∧ twoSegments.target i = b) 0 y →
      y = 0 ∨ y = 1 := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ hl ih =>
      obtain ⟨i, hs, ht⟩ := hl
      rw [← ht]
      rcases ih with h0 | h0 <;> rw [h0] at hs <;> clear ht <;> revert i <;> decide
  exact absurd (key 2 (h 0 2)) (by decide)

/-- The empty fat graph (no vertex, no link). -/
def emptyFat : FatGraph Empty Empty where
  reverse i := i.elim
  reverse_reverse i := i.elim
  reverse_ne i := i.elim
  target i := i.elim
  next := 1
  target_next i := i.elim
  sameCycle i := i.elim
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face i := i.elim
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- The empty fat graph is finite and vacuously connected, but not finite connected: it has no
vertex (its genus would read `1`). -/
theorem emptyFat_not_isFiniteConnected : ¬ emptyFat.IsFiniteConnected :=
  fun ⟨_, ⟨i⟩, _⟩ => i.elim

/-- The plaquette of each link of the tetrahedron: `0` for `(0 4 8)`, `1` for `(1 9 6)`,
`2` for `(2 11 7)`, `3` for `(3 5 10)`. -/
def tetrahedronFace : Fin 12 → Fin 4 := ![0, 1, 2, 3, 0, 3, 1, 2, 0, 1, 3, 2]

/-- The face permutation keeps the plaquette. -/
theorem tetrahedronFace_facePerm (i : Fin 12) :
    tetrahedronFace (tetrahedronFat.facePerm i) = tetrahedronFace i := by
  rw [tetrahedronFat_facePerm_apply]
  revert i
  decide

/-- The powers of the face permutation keep the plaquette. -/
theorem tetrahedronFace_pow (k : ℕ) (i : Fin 12) :
    tetrahedronFace ((tetrahedronFat.facePerm ^ k) i) = tetrahedronFace i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, tetrahedronFace_facePerm]

/-- Two links on one plaquette of the tetrahedron are related by `facePerm⁰`, `facePerm`
or `facePerm²`. -/
theorem tetrahedron_sameFace : ∀ i j : Fin 12, tetrahedronFace i = tetrahedronFace j →
    j = i ∨ j = tetrahedronFat.facePerm i ∨
      j = tetrahedronFat.facePerm (tetrahedronFat.facePerm i) := by
  simp only [tetrahedronFat_facePerm_apply]
  decide

/-- Links on one cycle of the face permutation of the tetrahedron have one plaquette
index. -/
theorem tetrahedronFace_eq_of_sameCycle {i j : Fin 12}
    (h : tetrahedronFat.facePerm.SameCycle i j) : tetrahedronFace i = tetrahedronFace j := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact (tetrahedronFace_pow k i).symm

/-- Links with one plaquette index lie on one cycle of the face permutation. -/
theorem sameCycle_of_tetrahedronFace_eq {i j : Fin 12}
    (h : tetrahedronFace i = tetrahedronFace j) : tetrahedronFat.facePerm.SameCycle i j := by
  obtain hj | hj | hj := tetrahedron_sameFace i j h
  · subst hj
    exact Equiv.Perm.SameCycle.refl _ _
  · rw [hj]
    exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  · rw [hj]
    exact Equiv.Perm.sameCycle_apply_right.2
      (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))

/-- The tetrahedron on the sphere: `V - E + F = 4 - 6 + 4 = 2`, so genus `0`. -/
theorem tetrahedronFat_eulerChar : tetrahedronFat.eulerChar = 2 ∧ tetrahedronFat.genus = 0 := by
  have hP : Nat.card tetrahedronFat.Plaquette = 4 := by
    rw [Nat.card_congr (plaquetteEquiv tetrahedronFat (by decide))]
    let g : Quotient (Equiv.Perm.SameCycle.setoid tetrahedronFat.facePerm) → Fin 4 :=
      Quotient.lift tetrahedronFace fun _ _ h => tetrahedronFace_eq_of_sameCycle h
    have hg : Function.Bijective g := by
      refine ⟨fun p q => Quotient.inductionOn₂ p q fun i j h =>
        Quotient.sound (sameCycle_of_tetrahedronFace_eq h), fun x => ?_⟩
      fin_cases x
      exacts [⟨Quotient.mk _ 0, rfl⟩, ⟨Quotient.mk _ 1, rfl⟩, ⟨Quotient.mk _ 2, rfl⟩,
        ⟨Quotient.mk _ 3, rfl⟩]
    exact (Nat.card_eq_of_bijective g hg).trans (Nat.card_fin 4)
  have hE : FatGraph.eulerChar tetrahedronFat = 2 := by
    simp only [FatGraph.eulerChar, hP, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num
  exact ⟨hE, by simp only [FatGraph.genus, hE]; norm_num⟩

/-- The marked links `0 4 8` of the tetrahedron bound one triangle: of its four plaquettes
exactly the class of link `0` carries the marked point. -/
theorem tetrahedronFat_markedPlaquette :
    tetrahedronFat.markedPlaquette = {tetrahedronFat.plaquetteOf 0} := by
  ext p
  match p with
  | .inl q =>
    induction q using Quotient.inductionOn with
    | h i =>
      constructor
      · rintro ⟨j, hj, hji⟩
        refine Set.mem_singleton_iff.2 (congrArg Sum.inl
          (hji ▸ Quotient.sound (sameCycle_of_tetrahedronFace_eq ?_)))
        rcases hj with rfl | rfl | rfl <;> rfl
      · intro h
        exact ⟨0, Or.inl rfl, (Sum.inl.inj (Set.mem_singleton_iff.1 h)).symm⟩
  | .inr x =>
    exact ((by decide : ∀ x, ∃ i, tetrahedronFat.target i = x) x.1).elim fun i hi =>
      (x.2 i hi).elim

/-- On the segment (`n = 1`, `G = ℚˣ` acting by scalars) `X_t X_f` is gauge invariant:
`X_t ↦ h(f)⁻¹ X_t h(t)` and `X_f ↦ h(t)⁻¹ X_f h(f)`. -/
theorem segment_mem_gaugeInvariants :
    (X (true, (), ()) * X (false, (), ()) : MvPolynomial (Bool × Unit × Unit) ℚ) ∈
      LinkGraph.gaugeInvariants
        ({ reverse := not, reverse_reverse := Bool.not_not,
           reverse_ne := fun b => by cases b <;> decide, target := id } : LinkGraph Bool Bool)
        ((Matrix.scalar Unit : ℚ →+* Matrix Unit Unit ℚ).toMonoidHom.comp (Units.coeHom ℚ)) := by
  simp only [LinkGraph.gaugeInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer]
  intro h
  simp only [RingHom.toMonoidHom_eq_coe, LinkGraph.source, id_eq, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Function.comp_apply, Units.coeHom_apply, Units.val_inv_eq_inv_val,
    Matrix.scalar_apply, C_0, Matrix.diagonal_map, linkMatrix, Matrix.mul_apply,
    Finset.univ_unique, PUnit.default_eq_unit, Matrix.diagonal_apply_eq, Matrix.of_apply,
    Finset.sum_singleton, map_mul, aeval_X, Bool.not_true, Bool.not_false, AlgHom.coe_id]
  have h1 : ((h false : ℚ))⁻¹ * (h false : ℚ) = 1 := inv_mul_cancel₀ (h false).ne_zero
  have h2 : ((h true : ℚ))⁻¹ * (h true : ℚ) = 1 := inv_mul_cancel₀ (h true).ne_zero
  calc _ = C (((h false : ℚ))⁻¹ * (h false : ℚ)) * C (((h true : ℚ))⁻¹ * (h true : ℚ)) *
        (X (true, (), ()) * X (false, (), ())) := by simp only [C_mul]; ring
    _ = _ := by rw [h1, h2, C_1, one_mul, one_mul]

/-- On the segment (`n = 1`, `G = ℚˣ` acting by scalars) the bracket `{f, g} = ∂_t f ∂_f g` and
the zero bracket are not consistent: `X_t X_f` is gauge invariant and
`{X_t X_f, X_t X_f} = X_f X_t ≠ 0`. -/
theorem not_consistentBracketsGauge_segment :
    ¬ ConsistentBracketsGauge
      ({ reverse := not, reverse_reverse := Bool.not_not,
         reverse_ne := fun b => by cases b <;> decide, target := id } : LinkGraph Bool Bool)
      ((Matrix.scalar Unit : ℚ →+* Matrix Unit Unit ℚ).toMonoidHom.comp (Units.coeHom ℚ)) 0
      ((LinearMap.mul ℚ (MvPolynomial (Bool × Unit × Unit) ℚ)).compl₁₂
        (pderiv (true, (), ())).toLinearMap (pderiv (false, (), ())).toLinearMap)
      (AlgHom.id ℚ _) := by
  intro H
  have := H _ segment_mem_gaugeInvariants _ segment_mem_gaugeInvariants
  simp only [LinearMap.compl₁₂_apply, Derivation.coeFn_coe, Derivation.leibniz, pderiv_X, ne_eq,
    Prod.mk.injEq, Bool.false_eq_true, and_true, not_false_eq_true, Pi.single_eq_of_ne,
    smul_eq_mul, mul_zero, Pi.single_eq_same, mul_one, zero_add, Bool.true_eq_false, add_zero,
    LinearMap.mul_apply_apply, AlgHom.coe_id, id_eq, LinearMap.zero_apply, mul_eq_zero,
    X_ne_zero, or_self] at this

/-- On the segment (`n = 1`, `G = ℚˣ` acting by scalars) `X_t` alone is not gauge invariant:
`h(t) = 2`, `h(f) = 1` sends it to `h(f)⁻¹ X_t h(t) = 2 X_t`. -/
theorem segment_not_mem_gaugeInvariants :
    (X (true, (), ()) : MvPolynomial (Bool × Unit × Unit) ℚ) ∉
      LinkGraph.gaugeInvariants
        ({ reverse := not, reverse_reverse := Bool.not_not,
           reverse_ne := fun b => by cases b <;> decide, target := id } : LinkGraph Bool Bool)
        ((Matrix.scalar Unit : ℚ →+* Matrix Unit Unit ℚ).toMonoidHom.comp (Units.coeHom ℚ)) := by
  intro hmem
  simp only [LinkGraph.gaugeInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer] at hmem
  have h := congrArg (MvPolynomial.eval fun _ => (1 : ℚ))
    (hmem fun b => if b then Units.mk0 2 two_ne_zero else 1)
  simp only [RingHom.toMonoidHom_eq_coe, LinkGraph.source, id_eq, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Function.comp_apply, Units.coeHom_apply, Units.val_inv_eq_inv_val,
    Matrix.scalar_apply, C_0, Matrix.diagonal_map, linkMatrix, Matrix.mul_apply,
    Finset.univ_unique, PUnit.default_eq_unit, Matrix.diagonal_apply_eq, Matrix.of_apply,
    Finset.sum_singleton, aeval_X, Bool.not_true, AlgHom.coe_id, eval_mul, eval_C, eval_X,
    if_true, if_false, Units.val_mk0, Units.val_one, Bool.false_eq_true] at h
  norm_num at h

/-- On Cartan–Weyl data, `r'` is the flip of `r`. -/
theorem cartanWeylData_rMatrix'_eq_comm {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    {b : (LieAlgebra.IsKilling.rootSystem H).Base} {ι : Type*} [Fintype ι]
    (d : LieAlgebra.CartanWeylData H b ι) :
    d.rMatrix' = TensorProduct.comm K L L d.rMatrix :=
  letI : Fintype {α : H.root // b.IsPos α} := Fintype.ofFinite _
  standardRMatrix'_eq_comm d.h d.e d.f

namespace Sl2
open LieAlgebra LieAlgebra.SpecialLinear Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

abbrev sl2 : LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := sl (Fin 2) ℂ

/-- The basis vector `e = E₀₁` of `sl₂(ℂ)`. -/
def eSl2 : sl2 := single (0 : Fin 2) 1 (by decide) (1 : ℂ)

/-- The basis vector `f = E₁₀` of `sl₂(ℂ)`. -/
def fSl2 : sl2 := single (1 : Fin 2) 0 (by decide) (1 : ℂ)

/-- The basis vector `h = E₀₀ - E₁₁` of `sl₂(ℂ)`. -/
def hSl2 : sl2 := singleSubSingle (0 : Fin 2) 1 (1 : ℂ)

theorem val_one_one (x : sl2) :
    (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  have h : Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℂ) = 0 := LinearMap.mem_ker.mp x.prop
  rw [Matrix.trace_fin_two] at h
  linear_combination h

theorem decomp (x : sl2) :
    x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 • eSl2 + (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 • fSl2 +
      (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eSl2, fSl2, hSl2, val_one_one]

theorem lie_e_lie_e (x : sl2) :
    ⁅eSl2, ⁅eSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

theorem lie_f_lie_f (x : sl2) :
    ⁅fSl2, ⁅fSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

theorem lie_h_e : ⁅hSl2, eSl2⁆ = (2 : ℂ) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

theorem lie_h_f : ⁅hSl2, fSl2⁆ = (-2 : ℂ) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

theorem lie_e_h : ⁅eSl2, hSl2⁆ = (-2 : ℂ) • eSl2 := by
  rw [← lie_skew, lie_h_e, neg_smul]

theorem lie_f_h : ⁅fSl2, hSl2⁆ = (2 : ℂ) • fSl2 := by
  rw [← lie_skew, lie_h_f, neg_smul, neg_neg]

theorem lie_e_f : ⁅eSl2, fSl2⁆ = hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, fSl2, hSl2, Ring.lie_def]

theorem lie_f_e : ⁅fSl2, eSl2⁆ = -hSl2 := by
  rw [← lie_skew, lie_e_f]

theorem mem_of_smul_mem {I : LieIdeal ℂ sl2} {c : ℂ} (hc : c ≠ 0) {y : sl2} (h : c • y ∈ I) :
    y ∈ I := by
  have := SMulMemClass.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

theorem eq_top_of_h_mem {I : LieIdeal ℂ sl2} (hh : hSl2 ∈ I) : I = ⊤ := by
  have he : eSl2 ∈ I := by
    have := I.lie_mem (x := eSl2) hh
    rw [lie_e_h] at this
    exact mem_of_smul_mem (by norm_num) this
  have hf : fSl2 ∈ I := by
    have := I.lie_mem (x := fSl2) hh
    rw [lie_f_h] at this
    exact mem_of_smul_mem (by norm_num) this
  rw [eq_top_iff]
  intro x _
  rw [decomp x]
  exact add_mem (add_mem (SMulMemClass.smul_mem _ he) (SMulMemClass.smul_mem _ hf))
    (SMulMemClass.smul_mem _ hh)

theorem eq_top_of_ne_bot (I : LieIdeal ℂ sl2) (hI : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    refine not_forall_not.mp fun hcon => hI ((LieSubmodule.eq_bot_iff I).mpr fun m hm => ?_)
    by_contra h0
    exact hcon m ⟨hm, h0⟩
  by_cases hc : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · by_cases hb : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0
    · have hxh : x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 := by
        conv_lhs => rw [decomp x]
        rw [hb, hc]
        simp
      have ha : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := by
        intro ha
        apply hx0
        rw [hxh, ha, zero_smul]
      have : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 ∈ I := by rwa [← hxh]
      exact eq_top_of_h_mem (mem_of_smul_mem ha this)
    · have := I.lie_mem (x := fSl2) (I.lie_mem (x := fSl2) hxI)
      rw [lie_f_lie_f] at this
      have hf := mem_of_smul_mem (mul_ne_zero (by norm_num) hb) this
      have := I.lie_mem (x := eSl2) hf
      rw [lie_e_f] at this
      exact eq_top_of_h_mem this
  · have := I.lie_mem (x := eSl2) (I.lie_mem (x := eSl2) hxI)
    rw [lie_e_lie_e] at this
    have he := mem_of_smul_mem (mul_ne_zero (by norm_num) hc) this
    have := I.lie_mem (x := fSl2) he
    rw [lie_f_e] at this
    exact eq_top_of_h_mem (neg_mem_iff.mp this)

/-- `sl₂(ℂ)` is simple. -/
instance isSimple_sl2 : IsSimple ℂ sl2 where
  eq_bot_or_eq_top I := (eq_or_ne I ⊥).imp_right (eq_top_of_ne_bot I)
  non_abelian := by
    intro hab
    have h1 : ⁅hSl2, eSl2⁆ = 0 := hab.trivial _ _
    rw [lie_h_e] at h1
    have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h1
    simp [eSl2] at this

instance finite_sl2 : Module.Finite ℂ sl2 :=
  Module.Finite.of_injective (LieSubalgebra.incl sl2).toLinearMap Subtype.val_injective

/-- `sl₂(ℂ)` has non-degenerate Killing form (Cartan's criterion). -/
instance isKilling_sl2 : IsKilling ℂ sl2 := HasTrivialRadical.instIsKilling ℂ sl2

/-- The diagonal Cartan subalgebra of `sl₂(ℂ)`: the trace-zero diagonal matrices. -/
def cartanSl2 : LieSubalgebra ℂ sl2 where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
  add_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨by simp [hx1, hy1], by simp [hx2, hy2]⟩
  zero_mem' := by simp
  smul_mem' c x hx := by
    obtain ⟨hx1, hx2⟩ := hx
    exact ⟨by simp [hx1], by simp [hx2]⟩
  lie_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩ <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2,
      hy1, hy2]

theorem hSl2_mem : hSl2 ∈ cartanSl2 := by
  constructor <;> simp [hSl2]

/-- `h` as an element of `𝔥`. -/
def h₀ : cartanSl2 := ⟨hSl2, hSl2_mem⟩

/-- The coordinate `x ↦ x₀₀` on `𝔥`, so that `x = x₀₀ • h`. -/
def coord : cartanSl2 →ₗ[ℂ] ℂ where
  toFun x := ((x : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coord_h₀ : coord h₀ = 1 := by
  show (hSl2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
  simp [hSl2]

theorem eq_coord_smul (x : cartanSl2) : x = coord x • h₀ := by
  apply Subtype.ext
  have h := decomp (x : sl2)
  rw [x.2.1, x.2.2, zero_smul, zero_smul, zero_add, zero_add] at h
  exact h

instance isLieAbelian_cartanSl2 : IsLieAbelian cartanSl2 := by
  refine ⟨fun x y => ?_⟩
  rw [eq_coord_smul x, eq_coord_smul y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- `𝔥` is a Cartan subalgebra: abelian and self-normalising (`⁅h, x⁆ ∈ 𝔥` forces `x ∈ 𝔥`). -/
instance isCartanSubalgebra_cartanSl2 : cartanSl2.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    have hx' := (LieSubalgebra.mem_normalizer_iff' cartanSl2 x).mp hx hSl2 hSl2_mem
    obtain ⟨h01, h10⟩ := hx'
    simp [hSl2, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply,
      Fin.sum_univ_two] at h01 h10
    refine ⟨?_, ?_⟩
    · linear_combination h01
    · linear_combination -h10 / 2

theorem lie_cartan_e (x : cartanSl2) :
    ⁅(x : sl2), eSl2⁆ = (2 * coord x) • eSl2 := by
  conv_lhs => rw [eq_coord_smul x]
  change ⁅coord x • hSl2, eSl2⁆ = _
  rw [smul_lie, lie_h_e, smul_smul, mul_comm]

theorem lie_cartan_f (x : cartanSl2) :
    ⁅(x : sl2), fSl2⁆ = (-(2 * coord x)) • fSl2 := by
  conv_lhs => rw [eq_coord_smul x]
  change ⁅coord x • hSl2, fSl2⁆ = _
  rw [smul_lie, lie_h_f, smul_smul]
  congr 1
  ring

/-- The root `α` of `(sl₂, 𝔥)`: the weight `x ↦ 2 x₀₀` of `e`. -/
def alphaWeight : LieModule.Weight ℂ cartanSl2 sl2 where
  toFun x := 2 * coord x
  genWeightSpace_ne_bot' := by
    rw [← LieSubmodule.nontrivial_iff_ne_bot]
    refine ⟨⟨⟨eSl2, ?_⟩, 0, fun h => ?_⟩⟩
    · rw [LieModule.mem_genWeightSpace]
      intro x
      refine ⟨1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
        LieSubalgebra.coe_bracket_of_module, lie_cartan_e]
      simp
    · have h' : eSl2 = 0 := congrArg Subtype.val h
      have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h'
      simp [eSl2] at this

theorem alphaWeight_apply (x : cartanSl2) : alphaWeight x = 2 * coord x := rfl

theorem alphaWeight_isNonZero : alphaWeight.IsNonZero := by
  intro h
  have := congrFun h h₀
  simp [alphaWeight_apply, coord_h₀] at this

/-- The coroot of `α` is `h`. -/
theorem coroot_alphaWeight : IsKilling.coroot alphaWeight = h₀ := by
  have h2 := IsKilling.root_apply_coroot alphaWeight_isNonZero
  rw [alphaWeight_apply] at h2
  rw [eq_coord_smul (IsKilling.coroot alphaWeight),
    show coord (IsKilling.coroot alphaWeight) = 1 by linear_combination h2 / 2, one_smul]

theorem eSl2_mem_rootSpace : eSl2 ∈ rootSpace cartanSl2 alphaWeight := by
  rw [rootSpace, LieModule.mem_genWeightSpace]
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
    LieSubalgebra.coe_bracket_of_module, lie_cartan_e]
  simp [alphaWeight_apply]

theorem fSl2_mem_rootSpace : fSl2 ∈ rootSpace cartanSl2 (-alphaWeight) := by
  rw [rootSpace, LieModule.mem_genWeightSpace]
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
    LieSubalgebra.coe_bracket_of_module, lie_cartan_f]
  simp [alphaWeight_apply]

/-- `B(h, h) ≠ 0` for the Killing form `B` of `sl₂(ℂ)` and `h = E₀₀ - E₁₁`: the Killing
form stays non-singular on the Cartan subalgebra `ℂ h`. -/
theorem killingForm_hSl2_ne_zero : killingForm ℂ sl2 hSl2 hSl2 ≠ 0 := by
  intro h0
  have hk : h₀ ∈ LinearMap.ker ((killingForm ℂ sl2).restrict cartanSl2.toSubmodule) := by
    refine LinearMap.mem_ker.mpr (LinearMap.ext fun y => ?_)
    rw [LinearMap.zero_apply, LinearMap.BilinForm.restrict_apply, eq_coord_smul y]
    change killingForm ℂ sl2 hSl2 (coord y • hSl2) = 0
    rw [map_smul, h0, smul_zero]
  rw [IsKilling.ker_restrict_eq_bot_of_isCartanSubalgebra, Submodule.mem_bot] at hk
  have h1 := coord_h₀
  rw [hk, map_zero] at h1
  exact zero_ne_one h1

/-- The scale `c` with `c² B(h, h) = 1` (a square root of `B(h, h)⁻¹`). -/
def hScale : ℂ :=
  (Classical.choose (IsAlgClosed.exists_eq_mul_self (killingForm ℂ sl2 hSl2 hSl2)))⁻¹

/-- `c² B(h, h) = 1`. -/
theorem hScale_mul_self : hScale * hScale * killingForm ℂ sl2 hSl2 hSl2 = 1 := by
  have hz := Classical.choose_spec (IsAlgClosed.exists_eq_mul_self (killingForm ℂ sl2 hSl2 hSl2))
  have hz0 : Classical.choose (IsAlgClosed.exists_eq_mul_self (killingForm ℂ sl2 hSl2 hSl2)) ≠ 0 :=
    fun h => killingForm_hSl2_ne_zero (by rw [hz, h, mul_zero])
  have key : ∀ {b z : ℂ}, b = z * z → z ≠ 0 → z⁻¹ * z⁻¹ * b = 1 := fun hb hz => by
    rw [hb, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero hz hz)]
  exact key hz hz0

/-- For each root `α`, vectors `e ∈ 𝔤_α`, `f ∈ 𝔤_{-α}` with `B(e, f) ≠ 0`. -/
theorem exists_rootVector_pair (α : cartanSl2.root) :
    ∃ e ∈ rootSpace cartanSl2 (α.1 : cartanSl2 → ℂ),
      ∃ f ∈ rootSpace cartanSl2 (-(α.1 : cartanSl2 → ℂ)), killingForm ℂ sl2 e f ≠ 0 := by
  obtain ⟨e, heα, he₀⟩ := α.1.exists_ne_zero
  refine ⟨e, heα, ?_⟩
  by_contra hcon
  push Not at hcon
  have hk := mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg ℂ sl2 cartanSl2 heα hcon
  rw [IsKilling.ker_killingForm_eq_bot, Submodule.mem_bot] at hk
  exact he₀ hk

/-- A base of the root system of `(sl₂(ℂ), ℂ h)`. -/
def sl2Base : (IsKilling.rootSystem cartanSl2).Base :=
  Classical.choice (RootPairing.nonempty_base _)

/-- The root vector `t_α`. -/
def rootE (α : cartanSl2.root) : sl2 := Classical.choose (exists_rootVector_pair α)

/-- A vector of `𝔤_{-α}` pairing non-trivially with `t_α`. -/
def rootF (α : cartanSl2.root) : sl2 :=
  Classical.choose (Classical.choose_spec (exists_rootVector_pair α)).2

theorem rootE_mem (α : cartanSl2.root) : rootE α ∈ rootSpace cartanSl2 (α.1 : cartanSl2 → ℂ) :=
  (Classical.choose_spec (exists_rootVector_pair α)).1

theorem rootF_mem (α : cartanSl2.root) :
    rootF α ∈ rootSpace cartanSl2 (-(α.1 : cartanSl2 → ℂ)) :=
  (Classical.choose_spec (Classical.choose_spec (exists_rootVector_pair α)).2).1

theorem killingForm_rootE_rootF (α : cartanSl2.root) :
    killingForm ℂ sl2 (rootE α) (rootF α) ≠ 0 :=
  (Classical.choose_spec (Classical.choose_spec (exists_rootVector_pair α)).2).2

theorem root_apply_h₀_ne_zero (α : cartanSl2.root) : (α.1 : cartanSl2 → ℂ) h₀ ≠ 0 := by
  intro h0
  refine (Finset.mem_filter.1 α.2).2 (funext fun x => ?_)
  show (LieModule.Weight.toLinear ℂ cartanSl2 sl2 α.1) x = 0
  rw [eq_coord_smul x, map_smul]
  show coord x • (α.1 : cartanSl2 → ℂ) h₀ = 0
  rw [h0, smul_zero]

theorem lie_h_of_mem_rootSpace (α : cartanSl2.root) {y : sl2}
    (hy : y ∈ rootSpace cartanSl2 (α.1 : cartanSl2 → ℂ)) :
    ⁅hSl2, y⁆ = (α.1 : cartanSl2 → ℂ) h₀ • y :=
  IsKilling.lie_eq_smul_of_mem_rootSpace hy h₀

/-- Cartan–Weyl data of `sl₂(ℂ)` with its diagonal Cartan subalgebra: the Killing form, one
Cartan element `h = c (E₀₀ - E₁₁)` with `B(h, h) = 1`, and for each positive root a root vector
`t_α` with `t_{-α}` rescaled so that `B(t_α, t_{-α}) = 1`. -/
def sl2CartanWeylData : LieAlgebra.CartanWeylData cartanSl2 sl2Base Unit where
  B := killingForm ℂ sl2
  invariant x y z := LieModule.traceForm_apply_lie_apply ℂ sl2 sl2 x y z
  h _ := hScale • hSl2
  h_mem _ := cartanSl2.smul_mem _ hSl2_mem
  h_self _ := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      hScale_mul_self]
  h_ne i j hij := absurd (Subsingleton.elim i j) hij
  h_span := by
    have hc : hScale ≠ 0 := fun h => by
      have := hScale_mul_self
      rw [h, zero_mul, zero_mul] at this
      exact zero_ne_one this
    rw [Set.range_const, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc)]
    ext x
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact cartanSl2.smul_mem a hSl2_mem
    · intro hx
      exact ⟨coord ⟨x, hx⟩, (congrArg Subtype.val (eq_coord_smul ⟨x, hx⟩)).symm⟩
  e α := rootE α.1
  f α := (killingForm ℂ sl2 (rootE α.1) (rootF α.1))⁻¹ • rootF α.1
  e_mem α := rootE_mem α.1
  f_mem α := Submodule.smul_mem _ _ (rootF_mem α.1)
  pairing α := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (killingForm_rootE_rootF α.1)]

/-- Since the form is invariant, the Cartan subalgebra is orthogonal to the root vectors, for all
Cartan–Weyl data of `sl₂(ℂ)`. -/
theorem cartanWeylData_B_hSl2_e (d : LieAlgebra.CartanWeylData cartanSl2 sl2Base Unit)
    (α : {α : cartanSl2.root // sl2Base.IsPos α}) : d.B hSl2 (d.e α) = 0 := by
  have h := d.invariant hSl2 hSl2 (d.e α)
  rw [lie_self, map_zero, LinearMap.zero_apply, lie_h_of_mem_rootSpace α.1 (d.e_mem α),
    map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (root_apply_h₀_ne_zero α.1)

end Sl2

end LatticeChernSimonsSanity

namespace LatticeChernSimonsSanity

/-- Test for the source map on the tetrahedron: link `k < 6` runs along edge `k` (the edges
`01 02 03 12 13 23`) from its smaller end, link `k + 6` from its larger end, so the sources are
`0 0 0 1 1 2 1 2 3 2 3 3`. The targets are `1 2 3 2 3 3 0 0 0 1 1 2`: a source read off as the
target, or as a constant vertex, fails the test.
Catalogue: qt-def-graph-oriented-links-and-target-map-of-a-triangulated-surfac. -/
theorem tetrahedron_source_table :
    ∀ i, tetrahedron.source i = ![0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 3, 3] i := by
  decide

/-- Test for the orientation-reversal convention on the tetrahedron, gauge group
`Multiplicative ℤ` (written additively, `U(i) U(-i) = 1` reads `w(i) + w(-i) = 0`). The weights
`1 … 6` on the links `0 … 5` and `-1 … -6` on their reversals give a graph connection; the weights
`1 … 6` repeated on the reversals do not (`1 + 1 ≠ 0`). A definition reading `U(-i) = U(i)`, or
one that holds always or never, fails one half of the test.
Catalogue: qt-not-orientation-reversal-convention-for-link-variables. -/
theorem tetrahedron_graphConnection_test :
    tetrahedron.IsGraphConnection (fun i => Multiplicative.ofAdd
      ((![1, 2, 3, 4, 5, 6, -1, -2, -3, -4, -5, -6] : Fin 12 → ℤ) i)) ∧
    ¬ tetrahedron.IsGraphConnection (fun i => Multiplicative.ofAdd
      ((![1, 2, 3, 4, 5, 6, 1, 2, 3, 4, 5, 6] : Fin 12 → ℤ) i)) := by
  unfold LinkGraph.IsGraphConnection
  decide

/-- Test for the gauge action on the tetrahedron, gauge group `Multiplicative ℤ` written
additively, so `U(i)^h = h(s(i))⁻¹ U(i) h(t(i))` reads `w(i) - h(s(i)) + h(t(i))`. With the
link weights `1 … 6, -1 … -6` of the graph connection above and `h = 0, 10, 100, 1000` on the
vertices `0 1 2 3`, link `0` (from `0` to `1`) becomes `1 - 0 + 10 = 11`, link `5` (from `2` to
`3`) becomes `6 - 100 + 1000 = 906`, link `6 = -0` becomes `-1 - 10 + 0 = -11`, and so on.
Swapping source and target (`-9` on link `0`), or leaving `U` unchanged, fails the test.
Catalogue: qt-con-gauge-transformation-action-on-edge-variables-of-a-graph. -/
theorem tetrahedron_gaugeTransform_table :
    ∀ i, tetrahedron.gaugeTransform
        (fun x => Multiplicative.ofAdd ((![0, 10, 100, 1000] : Fin 4 → ℤ) x))
        (fun j => Multiplicative.ofAdd
          ((![1, 2, 3, 4, 5, 6, -1, -2, -3, -4, -5, -6] : Fin 12 → ℤ) j)) i =
      Multiplicative.ofAdd
        ((![11, 102, 1003, 94, 995, 906, -11, -102, -1003, -94, -995, -906] : Fin 12 → ℤ) i) := by
  unfold LinkGraph.gaugeTransform
  decide

/-- Test for the link variable in a matrix representation: the monoid `Multiplicative ℕ` acts
on `ℤ²` by `n ↦ [[1, n], [0, 1]]` (the powers of the shear `[[1, 1], [0, 1]]`), and the
configuration on the links of the tetrahedron sends link `k` to `k`. The link variable of link
`3` is the cube of the shear, `[[1, 3], [0, 1]]`; its transpose `[[1, 0], [3, 1]]`, the identity
matrix or the zero matrix fail the test.
Catalogue: qt-def-edge-holonomy-link-variable. -/
theorem linkVariable_unipotent_test :
    linkVariable (powersHom (Matrix (Fin 2) (Fin 2) ℤ) !![1, 1; 0, 1]) (3 : Fin 12)
      (fun k => Multiplicative.ofAdd (k : ℕ)) = !![1, 3; 0, 1] := by
  show !![(1 : ℤ), 1; 0, 1] ^ 3 = !![1, 3; 0, 1]
  rw [pow_three, Matrix.mul_fin_two, Matrix.mul_fin_two]
  norm_num

/-- Test for the matrix of coordinate functions of a link: on the links of the tetrahedron with
`2 × 2` matrices, evaluate every coordinate `X (i, a, b)` at the number `100 i + 10 a + b`. The
matrix of link `3` then reads `[[300, 301], [310, 311]]`: entry `(a, b)` is the coordinate
`X (3, a, b)`. The transposed matrix `[[300, 310], [301, 311]]`, the coordinates of another
link, or a constant matrix fail the test.
Catalogue: qt-def-edge-holonomy-link-variable. -/
theorem linkMatrix_eval_test :
    (linkMatrix (n := Fin 2) ℤ (3 : Fin 12)).map
      (MvPolynomial.eval fun p : Fin 12 × Fin 2 × Fin 2 =>
        (100 * (p.1 : ℕ) + 10 * (p.2.1 : ℕ) + (p.2.2 : ℕ) : ℤ)) = !![300, 301; 310, 311] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [linkMatrix]

/-- Test for the face permutation on the theta graph drawn on the torus: the clockwise order is
`0 → 1 → 2 → 0` at vertex `0` and `3 → 4 → 5 → 3` at vertex `1`, the reversal is `i ↦ i + 3`,
so `i ↦ -(next i)` sends `0 1 2 3 4 5` to `4 5 3 1 2 0`, one hexagon `0 → 4 → 2 → 3 → 1 → 5`.
The cyclic order alone (`1 2 0 4 5 3`), the reversal alone (`3 4 5 0 1 2`) or the identity fail
the test.
Catalogue: qt-def-ribbon-graph-fat-graph. -/
theorem theta_facePerm_table : ∀ i, theta.facePerm i = ![4, 5, 3, 1, 2, 0] i := by
  decide

/-- Test for the plaquettes of the tetrahedron on the sphere: there are exactly four (the four
triangles), and the links `0` and `4`, which bound the triangle `0 1 3` together, give one
plaquette although they point to different vertices (`1` and `3`). A one-point type or the
twelve links fail the count; the vertices taken as the cycles of `next` separate `0` from `4`.
Catalogue: qt-def-ribbon-graph-fat-graph. -/
theorem tetrahedronFat_plaquette_test :
    Nat.card tetrahedronFat.Plaquette = 4 ∧
      tetrahedronFat.plaquetteOf 0 = tetrahedronFat.plaquetteOf 4 := by
  refine ⟨?_, congrArg Sum.inl (Quotient.sound (sameCycle_of_tetrahedronFace_eq rfl))⟩
  have hE := tetrahedronFat_eulerChar.1
  simp only [FatGraph.eulerChar, Nat.card_eq_fintype_card (α := Fin 4),
    Nat.card_eq_fintype_card (α := Fin 12), Fintype.card_fin] at hE
  omega

end LatticeChernSimonsSanity

namespace LatticeChernSimonsSanity

/-- Test for the canonical bracket of the gauge field on the two-point space `{true, false}`
with unit masses (`μ = δ_true + δ_false`), two Lie algebra components and level `k = 4`. The
smearings, as matrices (row = form component `i`, column = Lie algebra component `a`), are
`f(true) = [[1, 2], [0, 0]]`, `f(false) = [[0, 0], [3, 0]]`, `g(true) = [[0, 0], [5, 7]]`,
`g(false) = [[1, 0], [0, 0]]`. The integrand `Σ_a (f₀ᵃ g₁ᵃ - f₁ᵃ g₀ᵃ)` is `1·5 + 2·7 = 19` at
`true` and `-(3·1) = -3` at `false`, so the integral is `16` and the bracket is
`-(2π/4)·16 = -8π`. The opposite sign (`8π`), a bracket without the antisymmetric `ε_{ij}`
(`19 + 3 = 22` in place of `16`) or the zero bracket fail the test.
Catalogue: qt-def-canonical-poisson-bracket-of-the-2d-gauge-field. -/
theorem gaugeFieldBracket_twoPoint_test :
    gaugeFieldBracket (ι := Fin 2) (Measure.dirac true + Measure.dirac false) 4
      (fun z => if z then !![1, 2; 0, 0] else !![0, 0; 3, 0])
      (fun z => if z then !![0, 0; 5, 7] else !![1, 0; 0, 0]) = -8 * Real.pi := by
  unfold gaugeFieldBracket
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac,
    integral_dirac]
  simp [Fin.sum_univ_two]
  ring

/-- Test for the intertwining of two brackets by an algebra map, on `ℚ[X]` with the rescaling
`φ : p(X) ↦ p(2X)` and the test subalgebra all of `ℚ[X]`. Since `(p(2X))' = 2 p'(2X)`, `φ`
carries the bracket `{p, q} = 4 p' q'` to the bracket `{p, q} = p' q'` of the images; with
`{p, q} = p' q'` on both sides it fails at `p = q = X`: `φ(1 · 1) = 1` against `2 · 2 = 4`. A
definition that holds always, or that leaves `φ` out on one side, fails the second half; one that
holds never fails the first.
Catalogue: qt-def-consistency-of-the-a-bracket-and-the-u-bracket. -/
theorem consistentBrackets_rescale_test :
    ConsistentBrackets derivBracket ((4 : ℚ) • derivBracket)
        (Polynomial.aeval (2 * Polynomial.X : Polynomial ℚ)) ⊤ ∧
      ¬ ConsistentBrackets derivBracket derivBracket
        (Polynomial.aeval (2 * Polynomial.X : Polynomial ℚ)) ⊤ := by
  refine ⟨fun p _ q _ => ?_, fun h => ?_⟩
  · simp only [derivBracket, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', map_mul, ← Polynomial.comp_eq_aeval,
      Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_ofNat, zero_mul, mul_one, zero_add, Polynomial.smul_eq_C_mul]
    simp only [map_ofNat, Polynomial.ofNat_comp, Nat.cast_ofNat]
    ring
  · have h1 := congrArg (Polynomial.eval 0)
      (h Polynomial.X Algebra.mem_top Polynomial.X Algebra.mem_top)
    norm_num [derivBracket, ← Polynomial.comp_eq_aeval] at h1

/-- Test for the biderivation with prescribed values on the generators, on `ℚ[x, y]`
(`x = X 0`, `y = X 1`) with the log-canonical values `P(x, y) = x y`, `P(y, x) = -x y`,
`P(x, x) = P(y, y) = 0`. For `f = x²` and `g = y³` only `∂_x f = 2x` and `∂_y g = 3y²` are
non-zero, so `{f, g} = 2x · 3y² · P(x, y) = 6 x² y³`. The transposed values `P(y, x)` give
`-6 x² y³`, the zero bracket `0`, a bracket that forgets the values `6 x y²`.
Catalogue: qt-def-r-matrix-poisson-bracket-sklyanin-bracket. -/
theorem bracketOfGenerators_logCanonical_test :
    MvPolynomial.bracketOfGenerators
      (![![0, X 0 * X 1], ![-(X 0 * X 1), 0]] : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℚ)
      (X 0 ^ 2) (X 1 ^ 3) = 6 * X 0 ^ 2 * X 1 ^ 3 := by
  simp [MvPolynomial.bracketOfGenerators, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
  ring

/-- The r-matrix bracket on `2 × 2` matrices over `ℚ`, with the r-matrix of `gl₂` in the defining
representation, `r = E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁ + 2 E₀₁ ⊗ E₁₀`, whose entry `r^{ef}_{bd}` is `1` at
`(e f, b d) = (00, 00)` and `(11, 11)`, `2` at `(01, 10)` and `0` elsewhere. By a computation not proved here,
`U₁ U₂ r` and `r U₁ U₂` have in the place of `{U₀₁, U₀₀}` the entries `2 U₀₀ U₀₁` and `U₀₀ U₀₁`, in
that of `{U₀₀, U₁₀}` the entries `U₀₀ U₁₀` and `2 U₀₀ U₁₀`, in that of `{U₀₀, U₁₁}` the entries `0`
and `2 U₀₁ U₁₀`, and in that of `{U₀₀, U₀₀}` both the entry `U₀₀²`. The first term alone gives `U₀₀`
a nonzero bracket with itself.
Catalogue: qt-def-r-matrix-poisson-bracket-sklyanin-bracket. -/
theorem rMatrixBracket_gl2_test :
    let r : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
      Matrix.single (0, 0) (0, 0) 1 + Matrix.single (1, 1) (1, 1) 1 + Matrix.single (0, 1) (1, 0) 2
    MvPolynomial.rMatrixBracket r (X (0, 1)) (X (0, 0)) = X (0, 0) * X (0, 1) ∧
      MvPolynomial.rMatrixBracket r (X (0, 0)) (X (1, 0)) = -(X (0, 0) * X (1, 0)) ∧
      MvPolynomial.rMatrixBracket r (X (0, 0)) (X (1, 1)) = -(2 * X (0, 1) * X (1, 0)) ∧
      MvPolynomial.rMatrixBracket r (X (0, 0)) (X (0, 0)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [MvPolynomial.rMatrixBracket, bracketOfGenerators_X] <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.single_apply,
      Matrix.one_apply, map_ofNat] <;> ring

/-- Test for the formula `Σ_i h_i ⊗ h_i + 2 Σ_α e α ⊗ f α` on `gl₂ = M₂(ℚ)` with the trace
form: the Cartan elements `E₀₀`, `E₁₁` (orthonormal: `tr(E₀₀E₀₀) = tr(E₁₁E₁₁) = 1`,
`tr(E₀₀E₁₁) = 0`) and the one positive root with `e = E₀₁`, `f = E₁₀` (`tr(E₀₁E₁₀) = 1`). Read
in the defining representation (`x ⊗ y ↦ x ⊗ₖ y`, a `4 × 4` matrix indexed by pairs), the
r-matrix is `E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁ + 2 E₀₁ ⊗ E₁₀`: `1` at `(00, 00)` and `(11, 11)`, `2` at
`(01, 10)`. The factor `1` in place of `2` gives `1` at `(01, 10)`; the flipped term `E₁₀ ⊗ E₀₁`
puts the `2` at `(10, 01)`; the zero tensor gives the zero matrix.
Catalogue: qt-con-standard-drinfeld-classical-r-matrix. -/
theorem standardRMatrix_gl2_test :
    TensorProduct.lift (Matrix.kroneckerBilinear (R := ℚ))
        (LieAlgebra.standardRMatrix ℚ
          ![Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ), Matrix.single 1 1 1]
          (fun _ : Fin 1 => Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))
          (fun _ : Fin 1 => Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ))) =
      Matrix.single ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) (1 : ℚ) +
        Matrix.single (1, 1) (1, 1) 1 + Matrix.single (0, 1) (1, 0) 2 := by
  simp [LieAlgebra.standardRMatrix, Fin.sum_univ_two, Matrix.kroneckerBilinear,
    Matrix.single_kronecker_single, Matrix.smul_single]

/-- Test for the second formula `Σ_i h_i ⊗ h_i + 2 Σ_α f α ⊗ e α` on the same data of
`gl₂ = M₂(ℚ)` (Cartan elements `E₀₀`, `E₁₁`; `e = E₀₁`, `f = E₁₀`). In the defining
representation it is `E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁ + 2 E₁₀ ⊗ E₀₁`: `1` at `(00, 00)` and `(11, 11)`,
`2` at `(10, 01)`, the transpose position of the `2` of the first r-matrix. Reading `r'` as `r`
puts the `2` at `(01, 10)` and fails the test, as does the zero tensor.
Catalogue: qt-con-standard-drinfeld-classical-r-matrix. -/
theorem standardRMatrix'_gl2_test :
    TensorProduct.lift (Matrix.kroneckerBilinear (R := ℚ))
        (LieAlgebra.standardRMatrix' ℚ
          ![Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ), Matrix.single 1 1 1]
          (fun _ : Fin 1 => Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))
          (fun _ : Fin 1 => Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ))) =
      Matrix.single ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) (1 : ℚ) +
        Matrix.single (1, 1) (1, 1) 1 + Matrix.single (1, 0) (0, 1) 2 := by
  simp [LieAlgebra.standardRMatrix', Fin.sum_univ_two, Matrix.kroneckerBilinear,
    Matrix.single_kronecker_single, Matrix.smul_single]

end LatticeChernSimonsSanity

namespace LatticeChernSimonsSanity

/-- Within one finite cycle of `next`, a link reached by an integer power is reached by a
natural one. -/
theorem exists_nat_pow_of_sameCycle {V L : Type*} (Γ : FatGraph V L) {c i : L}
    (h : Γ.next.SameCycle c i) : ∃ a : ℕ, (Γ.next ^ a) c = i := by
  obtain ⟨p, q, hpq, he⟩ := (haveI := Γ.finite_links; Set.toFinite (Γ.target ⁻¹' {Γ.target c})).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => (Γ.next ^ k) c) (fun k => target_next_pow Γ k c)
  have hq : (Γ.next ^ q) c = (Γ.next ^ p) ((Γ.next ^ (q - p)) c) := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hpq.le]
  have hper : (Γ.next ^ (q - p)) c = c := ((Γ.next ^ p).injective (he.trans hq)).symm
  have hr : (0 : ℤ) < ((q - p : ℕ) : ℤ) := by omega
  obtain ⟨z, hz⟩ := h
  have h0 : 0 ≤ z % ((q - p : ℕ) : ℤ) := Int.emod_nonneg _ hr.ne'
  refine ⟨(z % ((q - p : ℕ) : ℤ)).toNat, ?_⟩
  have hsplit : z = (((z % ((q - p : ℕ) : ℤ)).toNat : ℕ) : ℤ) +
      ((q - p : ℕ) : ℤ) * (z / ((q - p : ℕ) : ℤ)) := by
    rw [Int.toNat_of_nonneg h0]
    exact (Int.emod_add_mul_ediv z _).symm
  rw [← hz]
  conv_rhs => rw [hsplit]
  rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, Equiv.Perm.mul_apply,
    Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hper]

/-- The least natural power of `next` that carries `c` to `i` makes no full turn before it. -/
theorem exists_pow_noReturn {V L : Type*} (Γ : FatGraph V L) {c i : L}
    (h : Γ.next.SameCycle c i) :
    ∃ a : ℕ, (Γ.next ^ a) c = i ∧ ∀ k ≤ a, 0 < k → (Γ.next ^ k) c ≠ c := by
  classical
  have hex := exists_nat_pow_of_sameCycle Γ h
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk hk0 hkc => ?_⟩
  have hi : (Γ.next ^ (Nat.find hex - k)) c = i :=
    calc (Γ.next ^ (Nat.find hex - k)) c = (Γ.next ^ (Nat.find hex - k)) ((Γ.next ^ k) c) := by
          rw [hkc]
      _ = (Γ.next ^ Nat.find hex) c := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hk]
      _ = i := Nat.find_spec hex
  exact Nat.find_min hex (by omega) hi

/-- Before the first full turn, powers of `next` at a link are pairwise distinct. -/
theorem eq_of_pow_eq_noReturn {V L : Type*} (Γ : FatGraph V L) {c : L} {N a b : ℕ}
    (hN : ∀ k ≤ N, 0 < k → (Γ.next ^ k) c ≠ c) (ha : a ≤ N) (hb : b ≤ N)
    (h : (Γ.next ^ a) c = (Γ.next ^ b) c) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    apply hN (b - a) (by omega) (by omega)
    apply (Γ.next ^ a).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, h]
  · exact hab
  · exfalso
    apply hN (a - b) (by omega) (by omega)
    apply (Γ.next ^ b).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, h]

/-- Comparable links have the same cilium as base. -/
theorem cilium_eq_of_linkLE {V L : Type*} (Γ : CiliatedGraph V L) {c c' i j : L}
    (hc : c ∈ Γ.cilium) (hc' : c' ∈ Γ.cilium) {m m' : ℕ} (hm : (Γ.next ^ m) c = i)
    (hm' : (Γ.next ^ m') c' = j) (hij : Γ.target i = Γ.target j) : c = c' := by
  have h1 := target_next_pow Γ.toFatGraph m c
  have h2 := target_next_pow Γ.toFatGraph m' c'
  rw [hm] at h1
  rw [hm'] at h2
  exact Γ.cilium_unique c hc c' hc' (h1.symm.trans (hij.trans h2))

/-- The classes of `SameCycle` are the nontrivial cycles and the fixed points: their number plus
the size of the support is the size of the type plus the number of nontrivial cycles. -/
theorem card_quotient_sameCycle_add {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) + σ.cycleType.sum =
      Fintype.card α + Multiset.card σ.cycleType := by
  classical
  let g : α → σ.cycleFactorsFinset ⊕ Function.fixedPoints σ := fun x =>
    if hx : σ x = x then Sum.inr ⟨x, hx⟩
    else Sum.inl ⟨σ.cycleOf x,
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hx)⟩
  have hg : ∀ x y, σ.SameCycle x y → g x = g y := by
    intro x y h
    by_cases hx : σ x = x
    · obtain rfl := h.eq_of_left hx
      rfl
    · have hy : σ y ≠ y := fun hy => hx (h.apply_eq_self_iff.mpr hy)
      simp only [g, dif_neg hx, dif_neg hy, h.cycleOf_eq]
  let G : Quotient (Equiv.Perm.SameCycle.setoid σ) →
      σ.cycleFactorsFinset ⊕ Function.fixedPoints σ := Quotient.lift g hg
  have hinj : Function.Injective G := by
    rintro ⟨x⟩ ⟨y⟩ hxy
    change g x = g y at hxy
    by_cases hx : σ x = x <;> by_cases hy : σ y = y
    · simp only [g, dif_pos hx, dif_pos hy, Sum.inr.injEq] at hxy
      obtain rfl : x = y := congrArg Subtype.val hxy
      rfl
    · simp [g, hx, hy] at hxy
    · simp [g, hx, hy] at hxy
    · simp only [g, dif_neg hx, dif_neg hy, Sum.inl.injEq, Subtype.mk.injEq] at hxy
      have hmem : y ∈ (σ.cycleOf x).support := by
        rw [hxy]
        exact Equiv.Perm.mem_support_cycleOf_iff.mpr
          ⟨Equiv.Perm.SameCycle.refl _ _, Equiv.Perm.mem_support.mpr hy⟩
      exact Quot.sound (Equiv.Perm.mem_support_cycleOf_iff.mp hmem).1
  have hsurj : Function.Surjective G := by
    rintro (⟨c, hc⟩ | ⟨x, hx⟩)
    · obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      have haσ : σ a ≠ a :=
        Equiv.Perm.mem_support.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hc ha)
      refine ⟨Quot.mk _ a, ?_⟩
      change g a = _
      simp only [g, dif_neg haσ]
      exact congrArg Sum.inl (Subtype.ext (Equiv.Perm.cycle_is_cycleOf ha hc).symm)
    · refine ⟨Quot.mk _ x, ?_⟩
      change g x = _
      simp only [g]
      rw [dif_pos (show σ x = x from hx)]
  have hcard := Nat.card_congr (Equiv.ofBijective G ⟨hinj, hsurj⟩)
  have hfix : Nat.card (Function.fixedPoints σ) = Fintype.card α - σ.cycleType.sum := by
    rw [Nat.card_eq_fintype_card]
    convert σ.card_fixedPoints
  have hcf : Nat.card σ.cycleFactorsFinset = Multiset.card σ.cycleType := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Equiv.Perm.cycleType_def, Multiset.card_map]
    rfl
  have hle := σ.sum_cycleType_le
  rw [hcard, Nat.card_sum, hfix, hcf]
  omega

/-- The sign of a permutation is `(-1) ^ (n + c)`, `c` the number of its cycles (fixed points
counted). -/
theorem sign_eq_neg_one_pow_card_quotient {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    Equiv.Perm.sign σ =
      (-1) ^ (Fintype.card α + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) := by
  have h := card_quotient_sameCycle_add σ
  have e1 : ∀ m : ℕ, (-1 : ℤˣ) ^ (2 * m) = 1 := fun m => by rw [pow_mul]; simp
  rw [Equiv.Perm.sign_of_cycleType]
  set n := Fintype.card α
  set c := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))
  set s := σ.cycleType.sum
  set k := Multiset.card σ.cycleType
  have hexp : s + k + 2 * n = n + c + 2 * s := by omega
  calc (-1 : ℤˣ) ^ (s + k) = (-1) ^ (s + k) * (-1) ^ (2 * n) := by rw [e1, mul_one]
    _ = (-1) ^ (n + c) * (-1) ^ (2 * s) := by rw [← pow_add, ← pow_add, hexp]
    _ = (-1) ^ (n + c) := by rw [e1, mul_one]

/-- Two powers of `-1` in `ℤˣ` agree exactly when their exponents have the same parity. -/
theorem mod_two_eq_of_units_pow_eq {a b : ℕ} (h : (-1 : ℤˣ) ^ a = (-1) ^ b) :
    a % 2 = b % 2 := by
  have h' := congrArg (fun u : ℤˣ => (u : ℤ)) h
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h'
  rw [neg_one_pow_eq_pow_mod_two a, neg_one_pow_eq_pow_mod_two b] at h'
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rw [ha, hb] at h' <;> norm_num at h' <;>
    omega

/-- The vertices of a fat graph are the cycles of `next` and the vertices without links. -/
theorem card_vertex_eq {V L : Type*} (Γ : FatGraph V L) :
    Nat.card V = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid Γ.next)) +
      Nat.card {x : V // ∀ i, Γ.target i ≠ x} := by
  have := Γ.finite_links
  have := Γ.finite_vertices
  have hwd : ∀ a b, Γ.next.SameCycle a b → Γ.target a = Γ.target b := by
    intro a b h
    obtain ⟨k, hk⟩ := exists_nat_pow_of_sameCycle Γ h
    rw [← hk, target_next_pow Γ]
  rw [← Nat.card_sum]
  refine (Nat.card_congr (Equiv.ofBijective
    (Sum.elim (Quotient.lift Γ.target hwd) Subtype.val) ⟨?_, ?_⟩)).symm
  · rintro (⟨⟨a⟩⟩ | x) (⟨⟨b⟩⟩ | y) h
    · exact congrArg Sum.inl (Quot.sound (Γ.sameCycle a b h))
    · exact (y.2 a h).elim
    · exact (x.2 b h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro x
    by_cases hx : ∃ i, Γ.target i = x
    · obtain ⟨i, hi⟩ := hx
      exact ⟨.inl (Quot.mk _ i), hi⟩
    · exact ⟨.inr ⟨x, not_exists.1 hx⟩, rfl⟩

end LatticeChernSimonsSanity

section LinearOrder

/-- `linkLE` is a linear order on the links at each vertex, with the cilium's link least: it is
transitive and antisymmetric, two links are comparable exactly when they share their target,
and the link first after the cilium lies below every link at its vertex. This pays the order
only; which way round `next` turns (clockwise in the print) is not fixed by it.
Catalogue: qt-def-ciliated-graph-and-the-cyclic-linear-order-on-links-at-a-ver. -/
theorem CiliatedGraph.linkLE_linearOrder {V L : Type*} (Γ : CiliatedGraph V L) :
    IsTrans L Γ.linkLE ∧ IsAntisymm L Γ.linkLE ∧
      (∀ i j, Γ.linkLE i j ∨ Γ.linkLE j i ↔ Γ.target i = Γ.target j) ∧
      ∀ c ∈ Γ.cilium, ∀ i, Γ.target c = Γ.target i → Γ.linkLE c i := by
  refine ⟨⟨fun i j k hij hjk => ?_⟩, ⟨fun i j hij hji => ?_⟩, fun i j => ⟨?_, fun h => ?_⟩,
    fun c hc i h => ?_⟩
  · have hT := LatticeChernSimonsSanity.target_eq_of_linkLE Γ hij
    obtain ⟨c, hc, m, n, hmn, hm, hn, hw⟩ := hij
    obtain ⟨c', hc', m', n', hmn', hm', hn', hw'⟩ := hjk
    obtain rfl := LatticeChernSimonsSanity.cilium_eq_of_linkLE Γ hc hc' hm hm' hT
    have hnm : n = m' := LatticeChernSimonsSanity.eq_of_pow_eq_noReturn Γ.toFatGraph
      (N := max n n') (fun k hk hk0 => (le_max_iff.mp hk).elim (fun h => hw k h hk0)
        (fun h => hw' k h hk0)) (le_max_left _ _) (hmn'.trans (le_max_right _ _))
      (hn.trans hm'.symm)
    exact ⟨c, hc, m, n', by omega, hm, hn', hw'⟩
  · have hT := LatticeChernSimonsSanity.target_eq_of_linkLE Γ hij
    obtain ⟨c, hc, m, n, hmn, hm, hn, hw⟩ := hij
    obtain ⟨c', hc', m', n', hmn', hm', hn', hw'⟩ := hji
    obtain rfl := LatticeChernSimonsSanity.cilium_eq_of_linkLE Γ hc hc' hm hm' hT
    have hN : ∀ k ≤ max n n', 0 < k → (Γ.next ^ k) c ≠ c := fun k hk hk0 =>
      (le_max_iff.mp hk).elim (fun h => hw k h hk0) (fun h => hw' k h hk0)
    have h1 : m = n' := LatticeChernSimonsSanity.eq_of_pow_eq_noReturn Γ.toFatGraph hN
      (hmn.trans (le_max_left _ _)) (le_max_right _ _) (hm.trans hn'.symm)
    have h2 : n = m' := LatticeChernSimonsSanity.eq_of_pow_eq_noReturn Γ.toFatGraph hN
      (le_max_left _ _) (hmn'.trans (le_max_right _ _)) (hn.trans hm'.symm)
    rw [← hm, ← hn, show m = n by omega]
  · rintro (h | h)
    · exact LatticeChernSimonsSanity.target_eq_of_linkLE Γ h
    · exact (LatticeChernSimonsSanity.target_eq_of_linkLE Γ h).symm
  · obtain ⟨c, hc, hci⟩ := Γ.exists_cilium i
    obtain ⟨a, ha, hwa⟩ :=
      LatticeChernSimonsSanity.exists_pow_noReturn Γ.toFatGraph (Γ.sameCycle c i hci)
    obtain ⟨b, hb, hwb⟩ :=
      LatticeChernSimonsSanity.exists_pow_noReturn Γ.toFatGraph (Γ.sameCycle c j (hci.trans h))
    rcases le_total a b with hab | hab
    · exact Or.inl ⟨c, hc, a, b, hab, ha, hb, hwb⟩
    · exact Or.inr ⟨c, hc, b, a, hab, hb, ha, hwa⟩
  · obtain ⟨a, ha, hwa⟩ :=
      LatticeChernSimonsSanity.exists_pow_noReturn Γ.toFatGraph (Γ.sameCycle c i h)
    exact ⟨c, hc, 0, a, Nat.zero_le _, by simp, ha, hwa⟩

/-- For a finite connected fat graph, `2 - χ` is even: `V - E + F` has the parity of `2 - 2g`.
Only finiteness is used: `sign (facePerm) = sign (reversal) * sign (next)`.
Catalogue: qt-def-ribbon-graph-fat-graph. -/
theorem FatGraph.even_two_sub_eulerChar {V L : Type*} (Γ : FatGraph V L)
    (h : Γ.IsFiniteConnected) : Even (2 - Γ.eulerChar) := by
  classical
  obtain ⟨hfin, -, -⟩ := h
  have := Fintype.ofFinite L
  let r : Equiv.Perm L := Function.Involutive.toPerm Γ.reverse Γ.reverse_reverse
  have hface : Γ.facePerm = r * Γ.next := rfl
  have hr2 : r ^ 2 = 1 := by
    ext i
    rw [pow_two, Equiv.Perm.mul_apply]
    exact Γ.reverse_reverse i
  have hfix0 : Fintype.card (Function.fixedPoints r) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun x => Γ.reverse_ne x.1 x.2⟩
  have hsum : Fintype.card L - r.cycleType.sum = 0 := by
    rw [← r.card_fixedPoints]
    convert hfix0
  have hle := r.sum_cycleType_le
  have hrep := Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) hr2
  have hsum2 : r.cycleType.sum = 2 * Multiset.card r.cycleType := by
    rw [hrep, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, mul_comm]
  have hsign := Equiv.Perm.sign_mul r Γ.next
  rw [← hface, LatticeChernSimonsSanity.sign_eq_neg_one_pow_card_quotient,
    LatticeChernSimonsSanity.sign_eq_neg_one_pow_card_quotient Γ.next,
    Equiv.Perm.sign_of_cycleType r, ← pow_add] at hsign
  have hmod := LatticeChernSimonsSanity.mod_two_eq_of_units_pow_eq hsign
  have hV := LatticeChernSimonsSanity.card_vertex_eq Γ
  have := Γ.finite_vertices
  have hF : Nat.card Γ.Plaquette = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid Γ.facePerm)) +
      Nat.card {x : V // ∀ i, Γ.target i ≠ x} := Nat.card_sum
  rw [Int.even_iff, FatGraph.eulerChar, hV, hF, Nat.card_eq_fintype_card (α := L)]
  omega

/-- For a finite connected fat graph, `χ = 2 - 2g`: the genus undoes the Euler characteristic.
Catalogue: qt-def-ribbon-graph-fat-graph. -/
theorem FatGraph.eulerChar_eq {V L : Type*} (Γ : FatGraph V L) (h : Γ.IsFiniteConnected) :
    Γ.eulerChar = 2 - 2 * Γ.genus := by
  obtain ⟨k, hk⟩ := Γ.even_two_sub_eulerChar h
  rw [FatGraph.genus, hk]
  omega

end LinearOrder

namespace LatticeChernSimonsSanity

/-- `r'` on the families `h`, `e`, `f` is `r` on `h`, `f`, `e`: the second helper is the first
with the root vectors `e` and `f` exchanged.
Catalogue: qt-con-standard-drinfeld-classical-r-matrix. -/
theorem standardRMatrix'_eq_standardRMatrix_swap (R : Type*) {L ι Φ : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [Fintype ι] [Fintype Φ] (h : ι → L) (e f : Φ → L) :
    LieAlgebra.standardRMatrix' R h e f = LieAlgebra.standardRMatrix R h f e :=
  rfl

end LatticeChernSimonsSanity

namespace LatticeChernSimonsSanity

/-- For a graph in which every vertex meets a link, connectedness is the same read on links: any
link reaches any other by steps to the next link at its target and by reversals. -/
theorem isFiniteConnected_iff_links {V L : Type*} (Γ : FatGraph V L)
    (hV : ∀ x, ∃ i, Γ.target i = x) :
    Γ.IsFiniteConnected ↔ Nonempty L ∧
      ∀ i j, Relation.ReflTransGen (fun a b => b = Γ.next a ∨ b = Γ.reverse a) i j := by
  constructor
  · rintro ⟨-, ⟨x₀⟩, h⟩
    obtain ⟨i₀, -⟩ := hV x₀
    refine ⟨⟨i₀⟩, fun i j => ?_⟩
    have hpow : ∀ a b, Γ.target a = Γ.target b →
        Relation.ReflTransGen (fun a b => b = Γ.next a ∨ b = Γ.reverse a) a b := by
      intro a b hab
      obtain ⟨k, rfl⟩ := exists_nat_pow_of_sameCycle Γ (Γ.sameCycle a b hab)
      clear hab
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.tail (Or.inl rfl)
    have key : ∀ y, Relation.ReflTransGen
        (fun x y => ∃ l, Γ.source l = x ∧ Γ.target l = y) (Γ.target i) y →
        ∀ b, Γ.target b = y →
          Relation.ReflTransGen (fun a b => b = Γ.next a ∨ b = Γ.reverse a) i b := by
      intro y hy
      induction hy with
      | refl => exact fun b hb => hpow i b hb.symm
      | tail _ hl ih =>
        obtain ⟨l, hs, ht⟩ := hl
        intro b hb
        exact ((ih (Γ.reverse l) hs).tail (Or.inr (Γ.reverse_reverse l).symm)).trans
          (hpow l b (ht.trans hb.symm))
    exact key _ (h _ _) j rfl
  · rintro ⟨⟨i₀⟩, h⟩
    refine ⟨Γ.finite_links, ⟨Γ.target i₀⟩, fun x y => ?_⟩
    obtain ⟨i, rfl⟩ := hV x
    obtain ⟨j, rfl⟩ := hV y
    induction h i j with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      rcases hab with rfl | rfl
      · rwa [Γ.target_next]
      · refine ih.tail ⟨Γ.reverse a, ?_, rfl⟩
        simp [LinkGraph.source, Γ.reverse_reverse]

/-- Any two vertices of the tetrahedron are equal or joined by a link. -/
theorem tetrahedron_adjacent : ∀ x y : Fin 4,
    x = y ∨ ∃ i, tetrahedron.source i = x ∧ tetrahedron.target i = y := by
  decide

/-- The tetrahedron is finite and connected, though no face walk meets more than three of its
twelve links. -/
theorem tetrahedronFat_isFiniteConnected : tetrahedronFat.IsFiniteConnected := by
  refine ⟨inferInstance, ⟨0⟩, fun x y => ?_⟩
  rcases tetrahedron_adjacent x y with rfl | h
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h

/-- A fat graph is a finite graph: it has finitely many vertices and finitely many links. -/
theorem fatGraph_finite {V L : Type*} (Γ : FatGraph V L) : Finite V ∧ Finite L :=
  ⟨Γ.finite_vertices, Γ.finite_links⟩

/-- No fat graph has the infinite line as its graph, though each vertex of the line meets only
two links. -/
theorem isEmpty_fatGraph_infiniteLine : IsEmpty (FatGraph ℤ (ℤ × Bool)) :=
  ⟨fun Γ => Infinite.not_finite (α := ℤ × Bool) Γ.finite_links⟩

end LatticeChernSimonsSanity
