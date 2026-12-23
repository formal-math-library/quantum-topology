/-
The winding cocycle of a principal circle bundle.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.ChernSimons.CircleLevel.SimplexLifts
import Canon.Lemmas.CobordismLow.Equivariant.SimplexLift
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# The winding cocycle

With chosen lifts of the points and of the edges of the base of a principal circle bundle, a lift
of a triangle has three phases against the lifts of its edges, and the alternating sum of their
increments is `2π` times an integer that does not depend on the lift.  This is an integral
two-cocycle of the base; its square is a four-cocycle.

## Main definitions

* `CircleLevel.windingNumber`: the two-cochain.
* `CircleLevel.windingSquare`: its square, as a four-cocycle.

## Main results

* `CircleLevel.windingNumber_spec`, `CircleLevel.sum_windingNumber_eq_zero`.
-/

open Set Filter Manifold CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped ContDiff Topology Real

noncomputable section

namespace CircleLevel

variable {B : Type} [TopologicalSpace B] {k m l : ℕ}

/-- A singular simplex in affine coordinates, extended by the retraction. -/
def coordMap (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌) (x : Fin k → ℝ) : B :=
  (TopCat.of B).toSSetObjEquiv (op ⦋k⦌) σ (affineSimplex.toStdSimplex ⟨retract x, retract_mem x⟩)

/-- A singular simplex in affine coordinates is continuous. -/
theorem continuous_coordMap (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌) :
    Continuous (coordMap σ) := by
  have h : Continuous fun x : Fin k → ℝ =>
      affineSimplex.toStdSimplex ⟨retract x, retract_mem x⟩ :=
    ((AffineSimplex.contDiff_cons k).continuous.comp continuous_retract).subtype_mk _
  exact ((TopCat.of B).toSSetObjEquiv (op ⦋k⦌) σ).continuous.comp h

/-- The value of a simplex at a point of the affine simplex. -/
theorem coordMap_of_mem (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌) {x : Fin k → ℝ}
    (hx : x ∈ affineSimplex k) :
    coordMap σ x =
        (TopCat.of B).toSSetObjEquiv (op ⦋k⦌) σ (affineSimplex.toStdSimplex ⟨x, hx⟩) := by
  simp only [coordMap, retract_of_mem hx]

/-- The composite of a singular simplex with the affine map of a map of vertices. -/
def restrictSimplex (f : Fin (m + 1) → Fin (k + 1))
    (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌) : (TopCat.toSSet.obj (TopCat.of B)) _⦋m⦌ :=
  ((TopCat.of B).toSSetObjEquiv (op ⦋m⦌)).symm
    (((TopCat.of B).toSSetObjEquiv (op ⦋k⦌) σ).comp
      ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩)

/-- A composite simplex in affine coordinates. -/
theorem coordMap_restrictSimplex (f : Fin (m + 1) → Fin (k + 1))
    (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌) {x : Fin m → ℝ} (hx : x ∈ affineSimplex m) :
    coordMap (restrictSimplex f σ) x = coordMap σ (affMap f x) := by
  rw [coordMap_of_mem _ hx, coordMap_of_mem _ (affMap_mem f hx), restrictSimplex,
    Equiv.apply_symm_apply, toStdSimplex_affMap f hx]
  rfl

/-- Composites compose. -/
theorem restrictSimplex_restrictSimplex (g : Fin (k + 1) → Fin (l + 1))
    (f : Fin (m + 1) → Fin (k + 1)) (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋l⦌) :
    restrictSimplex f (restrictSimplex g σ) = restrictSimplex (g ∘ f) σ := by
  simp only [restrictSimplex, Equiv.apply_symm_apply, ContinuousMap.comp_assoc]
  refine congrArg _ (congrArg _ (ContinuousMap.ext fun x => ?_))
  exact stdSimplex.map_comp_apply f g x

/-- The faces are composites with the face maps of vertices. -/
theorem δ_eq_restrictSimplex (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k + 1⦌) (i : Fin (k + 2)) :
    (TopCat.toSSet.obj (TopCat.of B)).δ i σ = restrictSimplex i.succAbove σ := by
  apply ((TopCat.of B).toSSetObjEquiv (op ⦋k⦌)).injective
  rw [restrictSimplex, Equiv.apply_symm_apply]
  exact ContinuousMap.ext fun x => rfl

/-- The increment of a function along the interval. -/
def increment (θ : (Fin 1 → ℝ) → ℝ) : ℝ :=
  θ (vertexPoint 1) - θ (vertexPoint 0)

/-- The two vertices lie in the interval. -/
theorem vertexPoint_mem (j : Fin (k + 1)) : vertexPoint j ∈ affineSimplex k :=
  tail_mem (stdSimplex.vertex j)

variable {EG : Type} [TopologicalSpace EG] [MulAction Circle EG] [ContinuousSMul Circle EG]
  {q : EG → B} (hq : IsPrincipalBundle Circle q)

/-- A chosen point over a point of the base. -/
def vertexLift (b : B) : EG :=
  (hq.surjective b).choose

omit [ContinuousSMul Circle EG] in
/-- The chosen point lies over the point. -/
theorem proj_vertexLift (b : B) : q (vertexLift hq b) = b :=
  (hq.surjective b).choose_spec

/-- An edge has a lift that starts and ends at the chosen points. -/
theorem exists_edgeLift (e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌) :
    ∃ L : (Fin 1 → ℝ) → EG, Continuous L ∧ (∀ x ∈ affineSimplex 1, q (L x) = coordMap e x) ∧
      ∀ j, L (vertexPoint j) = vertexLift hq (coordMap e (vertexPoint j)) := by
  obtain ⟨L, hL, hLq⟩ := exists_lift hq (continuous_coordMap e).continuousOn
  have hv : ∀ j : Fin 2, ∃ a : ℝ,
      Circle.exp a • L (vertexPoint j) = vertexLift hq (coordMap e (vertexPoint j)) := fun j => by
    obtain ⟨c, hc⟩ := hq.exists_smul_eq
      ((hLq _ (vertexPoint_mem j)).trans (proj_vertexLift hq _).symm)
    exact ⟨Complex.arg (c : ℂ), by rw [Circle.exp_arg, hc]⟩
  choose a ha using hv
  refine ⟨fun x => Circle.exp (a 0 * (1 - x 0) + a 1 * x 0) • L x,
    (Circle.exp.continuous.comp (by fun_prop)).smul hL, fun x hx => ?_, fun j => ?_⟩
  · rw [hq.map_smul, hLq x hx]
  · rw [← ha j]
    fin_cases j
    · simp [vertexPoint, Fin.tail]
    · simp [vertexPoint, Fin.tail]

/-- The chosen lift of an edge. -/
def edgeLift (e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌) : (Fin 1 → ℝ) → EG :=
  (exists_edgeLift hq e).choose

/-- The chosen lift of an edge is continuous, lifts it and has the chosen ends. -/
theorem edgeLift_spec (e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌) :
    Continuous (edgeLift hq e) ∧ (∀ x ∈ affineSimplex 1, q (edgeLift hq e x) = coordMap e x) ∧
      ∀ j, edgeLift hq e (vertexPoint j) = vertexLift hq (coordMap e (vertexPoint j)) :=
  (exists_edgeLift hq e).choose_spec

/-- `L` is a lift of the simplex `σ`. -/
def IsLift (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌) (q : EG → B) (L : (Fin k → ℝ) → EG) :
    Prop :=
  Continuous L ∧ ∀ x ∈ affineSimplex k, q (L x) = coordMap σ x

/-- `θ` is a phase of the chosen lift of the edge `f` of `σ` against the lift `L`. -/
def IsPhase (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌) (L : (Fin k → ℝ) → EG)
    (f : Fin 2 → Fin (k + 1)) (θ : (Fin 1 → ℝ) → ℝ) : Prop :=
  ContinuousOn θ (affineSimplex 1) ∧ ∀ x ∈ affineSimplex 1,
    Circle.exp (θ x) • L (affMap f x) = edgeLift hq (restrictSimplex f σ) x

omit [MulAction Circle EG] [ContinuousSMul Circle EG] in
/-- A lift of a simplex gives lifts of its composites. -/
theorem IsLift.restrict {σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌} {L : (Fin k → ℝ) → EG}
    (hL : IsLift σ q L) (f : Fin (m + 1) → Fin (k + 1)) :
    IsLift (restrictSimplex f σ) q (L ∘ affMap f) :=
  ⟨hL.1.comp (contDiff_affMap f).continuous, fun x hx => by
    rw [Function.comp_apply, hL.2 _ (affMap_mem f hx), coordMap_restrictSimplex f σ hx]⟩

/-- Every edge has a phase. -/
theorem exists_isPhase {σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌} {L : (Fin k → ℝ) → EG}
    (hL : IsLift σ q L) (f : Fin 2 → Fin (k + 1)) : ∃ θ, IsPhase hq σ L f θ := by
  have hc : Continuous fun x : affineSimplex 1 => L (affMap f x.1) :=
    (hL.restrict f).1.comp continuous_subtype_val
  obtain ⟨g, hg⟩ := CobordismLow.exists_continuous_smul_eq hq
    (⟨_, hc⟩ : C(affineSimplex 1, EG))
    ⟨fun x => edgeLift hq (restrictSimplex f σ) x.1,
      (edgeLift_spec hq _).1.comp continuous_subtype_val⟩
    fun x => ((hL.restrict f).2 x.1 x.2).trans ((edgeLift_spec hq _).2.1 x.1 x.2).symm
  obtain ⟨θ, hθ, hθe⟩ := exists_log_of_continuousOn (k := 1)
    (φ := fun x => g ⟨retract x, retract_mem x⟩)
    (g.continuous.comp (continuous_retract.subtype_mk _)).continuousOn
  refine ⟨θ, hθ.continuousOn, fun x hx => ?_⟩
  rw [hθe x hx]
  simp only [retract_of_mem hx]
  exact hg ⟨x, hx⟩

omit [ContinuousSMul Circle EG] in
include hq in
/-- The element carrying one point to another is unique. -/
theorem smul_right_cancel_of_isPrincipalBundle {c d : Circle} {p : EG} (h : c • p = d • p) :
    c = d :=
  CobordismLow.eq_of_smul_eq_smul hq h

/-- The exponentials of the increments of phases are quotients of numbers of the vertices. -/
theorem exists_vertexPhase {σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌} {L : (Fin k → ℝ) → EG}
    (hL : IsLift σ q L) :
    ∃ g : Fin (k + 1) → Circle, ∀ f θ, IsPhase hq σ L f θ →
      Circle.exp (increment θ) = g (f 1) / g (f 0) := by
  choose g hg using fun j : Fin (k + 1) => hq.exists_smul_eq
    ((hL.2 _ (vertexPoint_mem j)).trans (proj_vertexLift hq _).symm)
  refine ⟨g, fun f θ hθ => ?_⟩
  have h : ∀ j, Circle.exp (θ (vertexPoint j)) = g (f j) := fun j => by
    refine smul_right_cancel_of_isPrincipalBundle hq (p := L (vertexPoint (f j))) ?_
    have h1 := hθ.2 _ (vertexPoint_mem j)
    rw [affMap_vertexPoint, (edgeLift_spec hq _).2.2,
      coordMap_restrictSimplex f σ (vertexPoint_mem j), affMap_vertexPoint] at h1
    rw [h1, hg]
  rw [increment, Circle.exp_sub, h, h]

/-- The alternating sum of the increments of the phases of a triangle is a multiple of `2π`. -/
theorem exists_sum_increment_eq {σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋2⦌}
    {L : (Fin 2 → ℝ) → EG} (hL : IsLift σ q L) {θ : Fin 3 → (Fin 1 → ℝ) → ℝ}
    (hθ : ∀ i, IsPhase hq σ L i.succAbove (θ i)) :
    ∃ n : ℤ, ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * increment (θ i) = 2 * π * n := by
  obtain ⟨g, hg⟩ := exists_vertexPhase hq hL
  have h1 : Circle.exp (increment (θ 0) - increment (θ 1) + increment (θ 2)) = 1 := by
    rw [Circle.exp_add, Circle.exp_sub, hg _ _ (hθ 0), hg _ _ (hθ 1), hg _ _ (hθ 2),
      show (0 : Fin 3).succAbove 0 = 1 from rfl, show (0 : Fin 3).succAbove 1 = 2 from rfl,
      show (1 : Fin 3).succAbove 0 = 0 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl,
      show (2 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl,
      div_div_div_cancel_left, div_mul_div_cancel, div_self']
  rw [← Circle.exp_zero] at h1
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
  exact ⟨n, by rw [Fin.sum_univ_three]; norm_num; linarith⟩

/-- The alternating sum of the increments does not depend on the lift and the phases. -/
theorem sum_increment_eq {σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋2⦌}
    {L L' : (Fin 2 → ℝ) → EG} (hL : IsLift σ q L) (hL' : IsLift σ q L')
    {θ θ' : Fin 3 → (Fin 1 → ℝ) → ℝ} (hθ : ∀ i, IsPhase hq σ L i.succAbove (θ i))
    (hθ' : ∀ i, IsPhase hq σ L' i.succAbove (θ' i)) :
    ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * increment (θ i) =
      ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * increment (θ' i) := by
  obtain ⟨g, hg⟩ := CobordismLow.exists_continuous_smul_eq hq
    (⟨fun x => L x.1, hL.1.comp continuous_subtype_val⟩ : C(affineSimplex 2, EG))
    ⟨fun x => L' x.1, hL'.1.comp continuous_subtype_val⟩
    fun x => (hL.2 x.1 x.2).trans (hL'.2 x.1 x.2).symm
  obtain ⟨Ψ, hΨ, hΨe⟩ := exists_log_of_continuousOn (k := 2)
    (φ := fun x => g ⟨retract x, retract_mem x⟩)
    (g.continuous.comp (continuous_retract.subtype_mk _)).continuousOn
  have key : ∀ i : Fin 3, increment (θ i) = increment (θ' i) +
      (Ψ (vertexPoint (i.succAbove 1)) - Ψ (vertexPoint (i.succAbove 0))) := by
    intro i
    have he : ∀ x ∈ affineSimplex 1,
        Circle.exp (θ i x) = Circle.exp (θ' i x + Ψ (affMap i.succAbove x)) := by
      intro x hx
      refine smul_right_cancel_of_isPrincipalBundle hq (p := L (affMap i.succAbove x)) ?_
      have hm := affMap_mem i.succAbove hx
      rw [(hθ i).2 x hx, Circle.exp_add, mul_smul, hΨe _ hm]
      simp only [retract_of_mem hm]
      exact ((hθ' i).2 x hx).symm.trans (congrArg _ (hg ⟨_, hm⟩).symm)
    have h := log_sub_eq (AffineSimplex.convex 1).isPreconnected (hθ i).1
      ((hθ' i).1.add (hΨ.comp (contDiff_affMap i.succAbove).continuous).continuousOn) he
      (vertexPoint_mem 0) (vertexPoint_mem 1)
    simp only [Pi.add_apply, Function.comp_apply, affMap_vertexPoint] at h
    simp only [increment]
    linarith
  simp only [Fin.sum_univ_three, key, show (0 : Fin 3).succAbove 0 = 1 from rfl,
    show (0 : Fin 3).succAbove 1 = 2 from rfl, show (1 : Fin 3).succAbove 0 = 0 from rfl,
    show (1 : Fin 3).succAbove 1 = 2 from rfl, show (2 : Fin 3).succAbove 0 = 0 from rfl,
    show (2 : Fin 3).succAbove 1 = 1 from rfl, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- The winding number of a triangle exists. -/
theorem exists_windingNumber (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋2⦌) :
    ∃ n : ℤ, ∀ L, IsLift σ q L → ∀ θ : Fin 3 → (Fin 1 → ℝ) → ℝ,
      (∀ i, IsPhase hq σ L i.succAbove (θ i)) →
        ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * increment (θ i) = 2 * π * n := by
  obtain ⟨L₀, h0, h1⟩ := exists_lift hq (continuous_coordMap σ).continuousOn
  choose θ₀ hθ₀ using fun i : Fin 3 => exists_isPhase hq (σ := σ) (L := L₀) ⟨h0, h1⟩ i.succAbove
  obtain ⟨n, hn⟩ := exists_sum_increment_eq hq ⟨h0, h1⟩ hθ₀
  exact ⟨n, fun L hL θ hθ => (sum_increment_eq hq hL ⟨h0, h1⟩ hθ hθ₀).trans hn⟩

/-- The winding number of a triangle: the two-cochain. -/
def windingNumber (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋2⦌) : ℤ :=
  (exists_windingNumber hq σ).choose

/-- The winding number is read on every lift with every phases. -/
theorem windingNumber_spec {σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋2⦌} {L : (Fin 2 → ℝ) → EG}
    (hL : IsLift σ q L) {θ : Fin 3 → (Fin 1 → ℝ) → ℝ}
    (hθ : ∀ i, IsPhase hq σ L i.succAbove (θ i)) :
    ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * increment (θ i) = 2 * π * windingNumber hq σ :=
  (exists_windingNumber hq σ).choose_spec L hL θ hθ

/-- **The winding numbers of the faces of a tetrahedron balance.** -/
theorem sum_windingNumber_eq_zero (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋3⦌) :
    ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) * windingNumber hq (restrictSimplex j.succAbove σ) = 0 := by
  obtain ⟨L, h0, h1⟩ := exists_lift hq (continuous_coordMap σ).continuousOn
  have hL : IsLift σ q L := ⟨h0, h1⟩
  choose θ hθ using exists_isPhase hq hL
  have hface : ∀ j : Fin 4, ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) *
      increment (θ (j.succAbove ∘ i.succAbove)) =
        2 * π * windingNumber hq (restrictSimplex j.succAbove σ) := fun j => by
    refine windingNumber_spec hq (hL.restrict j.succAbove) fun i => ?_
    refine ⟨(hθ _).1, fun x hx => ?_⟩
    rw [Function.comp_apply, affMap_affMap, restrictSimplex_restrictSimplex]
    exact (hθ _).2 x hx
  have hs : ∑ j : Fin 4, (-1 : ℝ) ^ (j : ℕ) *
      ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * increment (θ (j.succAbove ∘ i.succAbove)) = 0 := by
    have e0 : (0 : Fin 4).succAbove ∘ (0 : Fin 3).succAbove =
        (1 : Fin 4).succAbove ∘ (0 : Fin 3).succAbove := by decide
    have e1 : (0 : Fin 4).succAbove ∘ (1 : Fin 3).succAbove =
        (2 : Fin 4).succAbove ∘ (0 : Fin 3).succAbove := by decide
    have e2 : (0 : Fin 4).succAbove ∘ (2 : Fin 3).succAbove =
        (3 : Fin 4).succAbove ∘ (0 : Fin 3).succAbove := by decide
    have e3 : (1 : Fin 4).succAbove ∘ (1 : Fin 3).succAbove =
        (2 : Fin 4).succAbove ∘ (1 : Fin 3).succAbove := by decide
    have e4 : (1 : Fin 4).succAbove ∘ (2 : Fin 3).succAbove =
        (3 : Fin 4).succAbove ∘ (1 : Fin 3).succAbove := by decide
    have e5 : (2 : Fin 4).succAbove ∘ (2 : Fin 3).succAbove =
        (3 : Fin 4).succAbove ∘ (2 : Fin 3).succAbove := by decide
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, e0, e1, e2, e3, e4, e5]
    ring
  simp only [hface] at hs
  have h2 : 2 * π * ((∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) *
      windingNumber hq (restrictSimplex j.succAbove σ) : ℤ) : ℝ) = 0 := by
    rw [← hs]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  exact_mod_cast (mul_eq_zero.1 h2).resolve_left (by positivity)

/-- The square of the winding number on a simplex of dimension four. -/
def windingSquareValue : singularCochain B ℤ 4 := fun σ =>
  windingNumber hq (restrictSimplex ![0, 1, 2] σ) * windingNumber hq (restrictSimplex ![2, 3, 4] σ)

/-- The square of the winding number is a cocycle. -/
theorem windingSquareValue_mem : windingSquareValue hq ∈ singularCocyclesB ℤ B ℤ 4 := by
  rw [singularCocyclesB, LinearMap.mem_ker]
  funext σ
  have hA := sum_windingNumber_eq_zero hq (restrictSimplex ![0, 1, 2, 3] σ)
  have hB := sum_windingNumber_eq_zero hq (restrictSimplex ![2, 3, 4, 5] σ)
  show ∑ i : Fin 6, ((-1) ^ (i : ℕ) : ℤ) • windingSquareValue hq
    ((TopCat.toSSet.obj (TopCat.of B)).δ i σ) = 0
  simp only [δ_eq_restrictSimplex, windingSquareValue, restrictSimplex_restrictSimplex,
    Fin.sum_univ_four, Fin.sum_univ_six, smul_eq_mul] at hA hB ⊢
  rw [show (![0, 1, 2, 3] : Fin 4 → Fin 6) ∘ (0 : Fin 4).succAbove = ![1, 2, 3] by decide,
    show (![0, 1, 2, 3] : Fin 4 → Fin 6) ∘ (1 : Fin 4).succAbove = ![0, 2, 3] by decide,
    show (![0, 1, 2, 3] : Fin 4 → Fin 6) ∘ (2 : Fin 4).succAbove = ![0, 1, 3] by decide,
    show (![0, 1, 2, 3] : Fin 4 → Fin 6) ∘ (3 : Fin 4).succAbove = ![0, 1, 2] by decide] at hA
  rw [show (![2, 3, 4, 5] : Fin 4 → Fin 6) ∘ (0 : Fin 4).succAbove = ![3, 4, 5] by decide,
    show (![2, 3, 4, 5] : Fin 4 → Fin 6) ∘ (1 : Fin 4).succAbove = ![2, 4, 5] by decide,
    show (![2, 3, 4, 5] : Fin 4 → Fin 6) ∘ (2 : Fin 4).succAbove = ![2, 3, 5] by decide,
    show (![2, 3, 4, 5] : Fin 4 → Fin 6) ∘ (3 : Fin 4).succAbove = ![2, 3, 4] by decide] at hB
  rw [show (0 : Fin 6).succAbove ∘ (![0, 1, 2] : Fin 3 → Fin 5) = ![1, 2, 3] by decide,
    show (0 : Fin 6).succAbove ∘ (![2, 3, 4] : Fin 3 → Fin 5) = ![3, 4, 5] by decide,
    show (1 : Fin 6).succAbove ∘ (![0, 1, 2] : Fin 3 → Fin 5) = ![0, 2, 3] by decide,
    show (1 : Fin 6).succAbove ∘ (![2, 3, 4] : Fin 3 → Fin 5) = ![3, 4, 5] by decide,
    show (2 : Fin 6).succAbove ∘ (![0, 1, 2] : Fin 3 → Fin 5) = ![0, 1, 3] by decide,
    show (2 : Fin 6).succAbove ∘ (![2, 3, 4] : Fin 3 → Fin 5) = ![3, 4, 5] by decide,
    show (3 : Fin 6).succAbove ∘ (![0, 1, 2] : Fin 3 → Fin 5) = ![0, 1, 2] by decide,
    show (3 : Fin 6).succAbove ∘ (![2, 3, 4] : Fin 3 → Fin 5) = ![2, 4, 5] by decide,
    show (4 : Fin 6).succAbove ∘ (![0, 1, 2] : Fin 3 → Fin 5) = ![0, 1, 2] by decide,
    show (4 : Fin 6).succAbove ∘ (![2, 3, 4] : Fin 3 → Fin 5) = ![2, 3, 5] by decide,
    show (5 : Fin 6).succAbove ∘ (![0, 1, 2] : Fin 3 → Fin 5) = ![0, 1, 2] by decide,
    show (5 : Fin 6).succAbove ∘ (![2, 3, 4] : Fin 3 → Fin 5) = ![2, 3, 4] by decide]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
    show ((5 : Fin 6) : ℕ) = 5 from rfl] at hA hB ⊢
  linear_combination windingNumber hq (restrictSimplex ![3, 4, 5] σ) * hA +
    windingNumber hq (restrictSimplex ![0, 1, 2] σ) * hB

/-- The square of the winding number, as a four-cocycle. -/
def windingSquare : singularCocyclesB ℤ B ℤ 4 :=
  ⟨windingSquareValue hq, windingSquareValue_mem hq⟩

end CircleLevel
