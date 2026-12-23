import Canon.AlgebraicTopology.ObstructionTheory.Postnikov
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Lifting

universe u v w

open Set Metric Topology unitInterval Topology.RelCWComplex

noncomputable section

namespace ObstructionTheory.PostnikovSanity

/-- Every homotopy group of a point is trivial. -/
theorem subsingleton_homotopyGroup_punit (j : ℕ) : Subsingleton (π_ j PUnit.{1} PUnit.unit) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun _p _q =>
    congrArg (Quotient.mk _) (Subtype.ext (Subsingleton.elim _ _))⟩

/-- A continuous `Bool`-valued map on `I × Z` does not depend on the time coordinate. -/
theorem bool_const {Z : Type*} [TopologicalSpace Z] {φ : I × Z → Bool}
    (hφ : Continuous φ) (t t' : I) (z : Z) : φ (t, z) = φ (t', z) :=
  PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
    (hφ.comp (continuous_id.prodMk continuous_const)) (x := t) (y := t')

/-- The identity of the circle is not nullhomotopic. -/
theorem not_nullhomotopic_id_circle : ¬ (ContinuousMap.id Circle).Nullhomotopic := by
  intro h
  have := (contractible_iff_id_nullhomotopic Circle).2 h
  let e : Circle.exp ⁻¹' {1} := ⟨0, by simp⟩
  have := (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e).symm.toEquiv.subsingleton
  have h2 := congrArg (fun g ↦ ((Multiplicative.toAdd (MulOpposite.unop g) :
      AddSubgroup.zmultiples (2 * Real.pi)) : ℝ))
    (Subsingleton.elim (MulOpposite.op (Multiplicative.ofAdd
      (⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩ : AddSubgroup.zmultiples (2 * Real.pi)))) 1)
  simp only [MulOpposite.unop_op, toAdd_ofAdd, MulOpposite.unop_one, toAdd_one,
    ZeroMemClass.coe_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h2
  exact Real.pi_ne_zero h2

section Lifting

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]
  {B : Type w} [TopologicalSpace B]

/-- The second coordinate on a fibre of `B × Y → B`. -/
def fibreSnd {Y : Type v} [TopologicalSpace Y] (b : B) :
    C((ContinuousMap.fst : C(B × Y, B)) ⁻¹' {b}, Y) :=
  ⟨fun z ↦ z.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The lift `(f, h)` of `f` over `Xⁿ ∪ A` to `B × Y`. -/
def pairLift {Y : Type v} [TopologicalSpace Y] (f : C(C, B)) {m : ℕ}
    (h : C(skeletonLT C (m : ℕ), Y)) : C(skeletonLT C (m : ℕ), B × Y) :=
  (f.comp ⟨inclusion (Subcomplex.subset_complex _), continuous_inclusion _⟩).prodMk h

/-- The graph lift `(t, x) ↦ (f(Φⱼ((1 - t)x)), h(Φⱼ x))` of the radial nullhomotopy for
the product fibration. -/
def graphLift {Y : Type v} [TopologicalSpace Y] (f : C(C, B)) {n : ℕ}
    (h : C(skeletonLT C (n + 1 : ℕ), Y)) (j : cell C (n + 1)) :
    LiftingObstructionLift C ContinuousMap.fst f (pairLift C f h) j where
  toFun q := (f ⟨map (n + 1) j ((σ q.1 : ℝ) • (q.2 : Fin (n + 1) → ℝ)),
      closedCell_subset_complex (n + 1) j ⟨_, (convex_closedBall 0 1).smul_mem_of_zero_mem
        (mem_closedBall_self zero_le_one) (sphere_subset_closedBall q.2.2) (σ q.1).2, rfl⟩⟩,
    h ⟨map (n + 1) j q.2, cellFrontier_subset_skeletonLT _ j ⟨q.2, q.2.2, rfl⟩⟩)
  continuous_toFun := by
    refine (f.continuous.comp (((continuousOn (n + 1) j).comp_continuous
      (((continuous_subtype_val.comp (continuous_symm.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd))) fun q ↦ ?_).subtype_mk _)).prodMk
      (h.continuous.comp (((continuousOn (n + 1) j).comp_continuous
        (continuous_subtype_val.comp continuous_snd)
        fun q ↦ sphere_subset_closedBall q.2.2).subtype_mk _))
    exact (convex_closedBall 0 1).smul_mem_of_zero_mem (mem_closedBall_self zero_le_one)
      (sphere_subset_closedBall q.2.2) (σ q.1).2
  apply_zero x := Prod.ext (congrArg f (Subtype.ext (by
    simp only [symm_zero, Icc.coe_one, one_smul]; rfl))) rfl
  proj_apply _ _ := rfl

end Lifting

section Lifting

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]
  {B : Type w} [TopologicalSpace B]

/-- For the product fibration `B × Y → B` and a lift `g`, the class `θⁿ⁺¹(g)(j)` (for any lifted
nullhomotopies) pushes forward along the fibre coordinate to the obstruction cochain
`θⁿ⁺¹(snd ∘ g)(j) = [snd ∘ g ∘ Φⱼ|Sⁿ]`.
Catalogue: ht-con-obstruction-cochain-to-lifting-through-a-fibration. -/
theorem liftingObstructionCochain_prod {Y : Type v} [TopologicalSpace Y] {n : ℕ} (f : C(C, B))
    {g : C(skeletonLT C (n + 1 : ℕ), B × Y)}
    (G : ∀ j, LiftingObstructionLift C ContinuousMap.fst f g j) (j : cell C (n + 1))
    (c : C(sphere (0 : Fin (n + 1) → ℝ) 1, (ContinuousMap.fst : C(B × Y, B)) ⁻¹'
      {f ⟨map (n + 1) j 0, closedCell_subset_complex (n + 1) j
        ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩}))
    (hc : liftingObstructionCochain C ContinuousMap.fst f G j = Quot.mk _ c) :
    Quot.mk _ ((fibreSnd _).comp c) = obstructionCochain C (ContinuousMap.snd.comp g) j := by
  unfold liftingObstructionCochain at hc
  have h := (Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).1 (Quot.eqvGen_exact hc)
  unfold obstructionCochain
  refine Quot.sound ((ContinuousMap.Homotopic.refl (fibreSnd _)).comp h.symm |>.trans ⟨{
    toFun := fun q ↦ ((G j).toContinuousMap (σ q.1, q.2)).2
    continuous_toFun := continuous_snd.comp ((G j).continuous.comp
      ((continuous_symm.comp continuous_fst).prodMk continuous_snd))
    map_zero_left := fun x ↦ congrArg (fun t ↦ ((G j).toContinuousMap (t, x)).2) symm_zero
    map_one_left := fun x ↦ (congrArg (fun t ↦ ((G j).toContinuousMap (t, x)).2) symm_one).trans
      (congrArg Prod.snd ((G j).apply_zero x)) }⟩)

/-- Discrete fibre `Bool`: `θⁿ⁺¹(g)(j)` is the class of the constant map at `(f(Φⱼ 0), y)` iff the
fibre coordinate of `g` is `y` on the whole boundary `∂eⱼ`, i.e. iff `g` extends over the cell.
Catalogue: ht-con-obstruction-cochain-to-lifting-through-a-fibration. -/
theorem liftingObstructionCochain_prod_bool {n : ℕ} (f : C(C, B))
    {g : C(skeletonLT C (n + 1 : ℕ), B × Bool)}
    (G : ∀ j, LiftingObstructionLift C ContinuousMap.fst f g j) (j : cell C (n + 1)) (y : Bool) :
    liftingObstructionCochain C ContinuousMap.fst f G j =
        Quot.mk _ (ContinuousMap.const _ ⟨(f ⟨map (n + 1) j 0, closedCell_subset_complex (n + 1) j
          ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩, y), rfl⟩) ↔
      ∀ (x : Fin (n + 1) → ℝ) (hx : x ∈ sphere 0 1),
        (g ⟨map (n + 1) j x, cellFrontier_subset_skeletonLT (n + 1) j ⟨x, hx, rfl⟩⟩).2 = y := by
  have hG : ∀ x, ((G j).toContinuousMap (1, x)).2 =
      (g ⟨map (n + 1) j x, cellFrontier_subset_skeletonLT (n + 1) j ⟨x, x.2, rfl⟩⟩).2 := fun x ↦
    (bool_const (continuous_snd.comp (G j).continuous) 1 0 x).trans
      (congrArg Prod.snd ((G j).apply_zero x))
  unfold liftingObstructionCochain
  constructor
  · intro h x hx
    obtain ⟨H⟩ := (Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).1
      (Quot.eqvGen_exact h)
    have := bool_const (continuous_snd.comp (continuous_subtype_val.comp H.continuous)) 0 1
      ⟨x, hx⟩
    simp only [Function.comp_apply, ContinuousMap.Homotopy.apply_zero,
      ContinuousMap.Homotopy.apply_one, ContinuousMap.const_apply] at this
    exact (hG ⟨x, hx⟩).symm.trans this
  · intro h
    refine congrArg (Quot.mk _) (ContinuousMap.ext fun x ↦ Subtype.ext (Prod.ext ?_ ?_))
    · exact ((G j).proj_apply 1 x).trans
        (congrArg f (Subtype.ext (by simp only [symm_one, Icc.coe_zero, zero_smul])))
    · exact (hG x).trans (h x.1 x.2)

/-- For the product fibration, every element of the primary lifting obstruction relative to `g₀`
pushes forward along the fibre coordinate to an element of the primary extension obstruction
`γⁿ⁺¹(snd ∘ g₀)` of `Topology.RelCWComplex.primaryObstruction`.
Catalogue: ht-def-primary-obstruction-3. -/
theorem primaryLiftingObstruction_prod {Y : Type v} [TopologicalSpace Y] {n : ℕ} (f : C(C, B))
    (g₀ : C(D, B × Y)) (c) (hc : c ∈ primaryLiftingObstruction C ContinuousMap.fst f n g₀) :
    ∃ d ∈ primaryObstruction C n (ContinuousMap.snd.comp g₀), ∀ j (e : C(sphere
      (0 : Fin (n + 1) → ℝ) 1, (ContinuousMap.fst : C(B × Y, B)) ⁻¹' {f ⟨map (n + 1) j 0,
        closedCell_subset_complex (n + 1) j ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩})),
      c j = Quot.mk _ e → Quot.mk _ ((fibreSnd _).comp e) = d j := by
  obtain ⟨g, G, -, hg₀, rfl⟩ := hc
  refine ⟨obstructionCochain C (ContinuousMap.snd.comp g), ⟨_, fun a ↦ ?_, rfl⟩,
    fun j e he ↦ liftingObstructionCochain_prod C f G j e he⟩
  exact congrArg Prod.snd (hg₀ a)

/-- A primary lifting obstruction is only formed from genuine lifts: each of its elements comes
from a lift `g : Xⁿ ∪ A → E` of `f` along `p` that extends `g₀`.
Catalogue: ht-def-primary-obstruction-3. -/
theorem exists_lift_of_mem_primaryLiftingObstruction {E : Type v} [TopologicalSpace E]
    (p : C(E, B)) (f : C(C, B)) {n : ℕ} (g₀ : C(D, E)) {c}
    (hc : c ∈ primaryLiftingObstruction C p f n g₀) :
    ∃ g : C(skeletonLT C (n + 1 : ℕ), E), (∀ x, p (g x) = f ⟨x, Subcomplex.subset_complex _ x.2⟩) ∧
      ∀ a : D, g ⟨a, skeletonLT_mono zero_le (by rw [skeletonLT_zero_eq_base]; exact a.2)⟩ =
        g₀ a := by
  obtain ⟨g, -, hg, hg₀, -⟩ := hc
  exact ⟨g, fun x ↦ DFunLike.congr_fun hg x, hg₀⟩

/-- The primary lifting obstruction for a product fibration is nonempty whenever the fibre part
`h₀` of `g₀` extends over `Xⁿ ∪ A`: it contains the cochain of the graph lift of `(f, h)`, whose
fibre part is `θⁿ⁺¹(h)`.
Catalogue: ht-def-primary-obstruction-3. -/
theorem liftingObstructionCochain_graphLift_mem {Y : Type v} [TopologicalSpace Y] {n : ℕ}
    (f : C(C, B)) (h : C(skeletonLT C (n + 1 : ℕ), Y)) (g₀ : C(D, B × Y))
    (hg₀ : ∀ a : D, pairLift C f h ⟨a, skeletonLT_mono zero_le
      (by rw [skeletonLT_zero_eq_base]; exact a.2)⟩ = g₀ a) :
    liftingObstructionCochain C ContinuousMap.fst f (graphLift C f h) ∈
      primaryLiftingObstruction C ContinuousMap.fst f n g₀ :=
  ⟨pairLift C f h, graphLift C f h, rfl, hg₀, rfl⟩

end Lifting

section DiscPair

/-- The complex number `x₀ + x₁ i` of a point of `ℝ²`. -/
def planeToComplex (x : Fin 2 → ℝ) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

theorem continuous_planeToComplex : Continuous planeToComplex := by
  unfold planeToComplex; fun_prop

theorem planeToComplex_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) : planeToComplex x ≠ 0 := by
  intro h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp [planeToComplex] at h0 h1
  exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])

/-- Radial projection of the boundary `S¹ = ∂[-1, 1]²` of the square onto the circle. -/
def squareToCircle : C(sphere (0 : Fin 2 → ℝ) 1, Circle) where
  toFun x := ⟨(‖planeToComplex x‖⁻¹ : ℝ) • planeToComplex x, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (planeToComplex_ne_zero (ne_zero_of_mem_unit_sphere x))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (((continuous_planeToComplex.comp continuous_subtype_val).norm.inv₀
      fun x ↦ norm_ne_zero_iff.2 (planeToComplex_ne_zero (ne_zero_of_mem_unit_sphere x))).smul
      (continuous_planeToComplex.comp continuous_subtype_val)) _

/-- Radial projection of the circle onto the boundary of the square. -/
def circleToSquare : C(Circle, sphere (0 : Fin 2 → ℝ) 1) where
  toFun z := ⟨‖![(z : ℂ).re, (z : ℂ).im]‖⁻¹ • ![(z : ℂ).re, (z : ℂ).im], by
    rw [mem_sphere_zero_iff_norm]
    refine norm_smul_inv_norm (𝕜 := ℝ) fun h ↦ Circle.coe_ne_zero z (Complex.ext ?_ ?_)
    · simpa using congrFun h 0
    · simpa using congrFun h 1⟩
  continuous_toFun := by
    have hv : Continuous fun z : Circle ↦ ![(z : ℂ).re, (z : ℂ).im] :=
      continuous_pi fun i ↦ by
        fin_cases i
        · exact Complex.continuous_re.comp continuous_subtype_val
        · exact Complex.continuous_im.comp continuous_subtype_val
    refine Continuous.subtype_mk ((hv.norm.inv₀ fun z h ↦ Circle.coe_ne_zero z
      (Complex.ext ?_ ?_)).smul hv) _
    · simpa using congrFun (norm_eq_zero.1 h) 0
    · simpa using congrFun (norm_eq_zero.1 h) 1

theorem squareToCircle_comp_circleToSquare :
    squareToCircle.comp circleToSquare = ContinuousMap.id Circle := by
  ext z
  have hc : 0 < ‖![(z : ℂ).re, (z : ℂ).im]‖⁻¹ := inv_pos.2 (norm_pos_iff.2 fun h ↦
    Circle.coe_ne_zero z (Complex.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)))
  have hw : planeToComplex (circleToSquare z) = ‖![(z : ℂ).re, (z : ℂ).im]‖⁻¹ • (z : ℂ) := by
    apply Complex.ext <;> simp [planeToComplex, circleToSquare]
  change (‖planeToComplex (circleToSquare z)‖⁻¹ : ℝ) • planeToComplex (circleToSquare z) = z
  rw [hw, norm_smul, Real.norm_of_nonneg hc.le, Circle.norm_coe, mul_one, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

/-- The open `n`-cell of `(Dⁿ, Sⁿ⁻¹)`: the identity of the open cube. -/
def diskPairChart (n : ℕ) : PartialEquiv (Fin n → ℝ) (Fin n → ℝ) where
  toFun := id
  invFun := id
  source := ball 0 1
  target := ball 0 1
  map_source' _ h := h
  map_target' _ h := h
  left_inv' _ _ := rfl
  right_inv' _ _ := rfl

/-- The characteristic maps of `(Dⁿ, Sⁿ⁻¹)`: one cell, in dimension `n`. -/
def diskPairCellMap (n : ℕ) : (m : ℕ) → PLift (m = n) → PartialEquiv (Fin m → ℝ) (Fin n → ℝ)
  | _, ⟨rfl⟩ => diskPairChart n

/-- The relative CW complex `(Dⁿ, Sⁿ⁻¹)`: the cube `Dⁿ = closedBall 0 1 ⊆ ℝⁿ` (sup norm) over its
boundary sphere, with one `n`-cell, the identity. -/
@[instance_reducible]
def diskPairRelCWComplex (n : ℕ) :
    RelCWComplex (closedBall (0 : Fin n → ℝ) 1) (sphere 0 1) :=
  RelCWComplex.mkFinite _ _ (fun m ↦ PLift (m = n)) (diskPairCellMap n)
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨n + 1, fun m hm ↦
      ⟨fun h ↦ by have := h.down; omega⟩⟩)
    (finite_cell := fun m ↦ Finite.of_subsingleton)
    (source_eq := fun m i ↦ by obtain ⟨rfl⟩ := i; rfl)
    (continuousOn := fun m i ↦ by obtain ⟨rfl⟩ := i; exact continuous_id.continuousOn)
    (continuousOn_symm := fun m i ↦ by obtain ⟨rfl⟩ := i; exact continuous_id.continuousOn)
    (pairwiseDisjoint' := by
      rintro ⟨m, ⟨hm⟩⟩ - ⟨k, ⟨hk⟩⟩ - hne
      subst hm hk
      exact absurd rfl hne)
    (disjointBase' := fun m i ↦ by
      obtain ⟨rfl⟩ := i
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hs
      exact (mem_ball.1 hx).ne (mem_sphere.1 hs))
    (mapsTo := fun m i ↦ by
      obtain ⟨rfl⟩ := i
      exact fun x hx ↦ Or.inl hx)
    (isClosedBase := isClosed_sphere)
    (union' := by
      refine subset_antisymm (union_subset sphere_subset_closedBall ?_) fun x hx ↦ Or.inr ?_
      · refine iUnion₂_subset fun m i ↦ ?_
        obtain ⟨rfl⟩ := i
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      · exact mem_iUnion₂.2 ⟨n, ⟨rfl⟩, x, hx, rfl⟩)

attribute [local instance] diskPairRelCWComplex

/-- The `2`-cell of `(D², S¹)`. -/
def discCell : cell (closedBall (0 : Fin 2 → ℝ) 1) (1 + 1) := ⟨rfl⟩

/-- The `1`-skeleton of `(D², S¹)` is the boundary `S¹`. -/
theorem skeletonLT_discPair_subset :
    (skeletonLT (closedBall (0 : Fin 2 → ℝ) 1) (1 + 1 : ℕ) : Set (Fin 2 → ℝ)) ⊆ sphere 0 1 := by
  intro x hx
  simp only [coe_skeletonLT, mem_union, mem_iUnion] at hx
  obtain hx | ⟨m, hm, j, -⟩ := hx
  · exact hx
  · have := j.down
    have : (m : ℕ∞) < 2 := by exact_mod_cast hm
    subst_vars
    exact absurd this (by norm_num)

/-- The boundary identification `S¹ → S¹` on the `1`-skeleton of `(D², S¹)`, as a map to the
circle. -/
def boundaryCircle : C(skeletonLT (closedBall (0 : Fin 2 → ℝ) 1) (1 + 1 : ℕ), Circle) :=
  squareToCircle.comp ⟨fun x ↦ ⟨x, skeletonLT_discPair_subset x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Davis–Kirk's lift (§7.10) of the radial nullhomotopy `(t, x) ↦ Φ((1 - t)x)` on the `2`-cell of
`(D², S¹)`, for the product fibration `D² × S¹ → D²` with fibre `S¹` (`π₁ S¹ = ℤ ≠ 0`), `f` the
identity of `D²`, and the lift `(f, h)` of `f` over the `1`-skeleton `S¹` whose fibre part `h` is
the boundary identification `S¹ → S¹` (radial projection of the square onto the circle): the
graph lift `(t, x) ↦ ((1 - t)x, h x)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.10.
See more: Bohr, On the relation between lifting obstructions and ordinary obstructions,
arXiv:math/9812054, §1.
Catalogue: ht-con-obstruction-cochain-to-lifting-through-a-fibration. -/
def discCircleLift :
    LiftingObstructionLift (closedBall (0 : Fin 2 → ℝ) 1) ContinuousMap.fst (ContinuousMap.id _)
      (pairLift (closedBall (0 : Fin 2 → ℝ) 1) (ContinuousMap.id _) boundaryCircle) discCell :=
  graphLift _ (ContinuousMap.id _) boundaryCircle discCell

/-- The obstruction cochain `θ²(g)` of the model `discCircleLift` is not the class of any constant
map into the fibre `S¹`: its end map is the boundary identification `S¹ → S¹`, which is not
nullhomotopic, so `(id, h)` does not extend over the `2`-cell as a lift.
Catalogue: ht-con-obstruction-cochain-to-lifting-through-a-fibration. -/
theorem liftingObstructionCochain_discCircleLift_ne (e) :
    liftingObstructionCochain (closedBall (0 : Fin 2 → ℝ) 1) ContinuousMap.fst
        (ContinuousMap.id _) (graphLift _ (ContinuousMap.id _) boundaryCircle) discCell ≠
      Quot.mk _ (ContinuousMap.const _ e) := by
  intro hc
  unfold liftingObstructionCochain at hc
  obtain ⟨H⟩ := (Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).1
    (Quot.eqvGen_exact hc)
  have h1 := ((ContinuousMap.Homotopic.refl (fibreSnd _)).comp ⟨H⟩).comp
    (ContinuousMap.Homotopic.refl circleToSquare)
  refine not_nullhomotopic_id_circle ⟨e.1.2, ?_⟩
  convert h1 using 1
  · rw [← squareToCircle_comp_circleToSquare]
    rfl
  · rfl

end DiscPair

section Postnikov

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X}

/-- The k-invariant is the class of the classifying map: `k_{n+2} = [g]` iff the classifying map
of `p_{n+1}` is freely homotopic to `g`.
Catalogue: ht-def-k-invariant-of-a-postnikov-tower. -/
theorem kInvariant_eq_mk_iff (P : PostnikovSystem X x₀) (n : ℕ)
    (g : C(P.stage n, (P.principal n).K)) :
    P.kInvariant n = Quot.mk _ g ↔ (P.principal n).k.Homotopic g :=
  ⟨fun h ↦ (Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).1 (Quot.eqvGen_exact h),
    fun h ↦ Quot.sound h⟩

/-- If the k-invariant `k_{n+2}` vanishes (is the class of the constant map at the basepoint of
`K(G, n + 2)`), then `p_{n+1} : X_{n+1} → X_n` has a section.
Catalogue: ht-def-k-invariant-of-a-postnikov-tower. -/
theorem exists_section_of_kInvariant_eq_const (P : PostnikovSystem X x₀) (n : ℕ)
    (h : P.kInvariant n = Quot.mk _ (ContinuousMap.const _ (P.principal n).k₀)) :
    ∃ s : C(P.stage n, P.stage (n + 1)), (P.proj n).comp s = ContinuousMap.id _ := by
  obtain ⟨H⟩ := (kInvariant_eq_mk_iff P n _).1 h
  let γ : C(P.stage n, C(I, (P.principal n).K)) :=
    ContinuousMap.curry (H.toContinuousMap.comp ⟨fun q ↦ (σ q.2, q.1),
      (continuous_symm.comp continuous_snd).prodMk continuous_fst⟩)
  have h0 : ∀ b, γ b 0 = (P.principal n).k₀ := fun b ↦ by
    change H (σ 0, b) = _
    rw [symm_zero, H.apply_one]
    rfl
  have h1 : ∀ b, γ b 1 = (P.principal n).k b := fun b ↦ by
    change H (σ 1, b) = _
    rw [symm_one, H.apply_zero]
  refine ⟨⟨fun b ↦ (P.principal n).equiv.symm ⟨(b, γ b), h0 b, h1 b⟩,
    (P.principal n).equiv.symm.continuous.comp
      ((continuous_id.prodMk γ.continuous).subtype_mk _)⟩, ContinuousMap.ext fun b ↦ ?_⟩
  change P.proj n ((P.principal n).equiv.symm _) = b
  rw [← (P.principal n).fst_equiv, Homeomorph.apply_symm_apply]

/-- Every stage `X_n` of a Postnikov system is path connected (`π₀(X_n) = 0`).
Catalogue: ht-def-k-invariant-of-a-postnikov-tower. -/
theorem pathConnectedSpace_stage (P : PostnikovSystem X x₀) (n : ℕ) :
    PathConnectedSpace (P.stage n) := by
  have := P.subsingleton_homotopyGroup n 0 (.inl rfl)
  exact pathConnectedSpace_iff_zerothHomotopy.2
    ⟨⟨Quotient.mk _ (P.base n)⟩,
      (HomotopyGroup.pi0EquivZerothHomotopy (x := P.base n)).symm.subsingleton⟩

/-- The Postnikov system of a point: every stage a point (a CW complex), every `p_{n+1}` the
identity, pulled back from the path fibration of `K(0, n + 2) = pt`. -/
def pointSystem : PostnikovSystem PUnit.{1} PUnit.unit where
  stage _ := PUnit
  base _ := PUnit.unit
  proj _ := ContinuousMap.id _
  proj_base _ := rfl
  toStage _ := ContinuousMap.id _
  toStage_base _ := rfl
  proj_comp_toStage _ := rfl
  bijective_mapHom _ k _ := by
    have := subsingleton_homotopyGroup_punit (k + 1)
    exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun b ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  subsingleton_homotopyGroup _ k _ := subsingleton_homotopyGroup_punit k
  principal n :=
    { G := PUnit
      K := PUnit
      k₀ := PUnit.unit
      homotopyGroupEquiv :=
        haveI := subsingleton_homotopyGroup_punit (n + 1 + 1)
        { toFun := fun _ ↦ 1
          invFun := fun _ ↦ 1
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      subsingleton_homotopyGroup := fun j _ ↦ subsingleton_homotopyGroup_punit j
      k := ContinuousMap.const _ PUnit.unit
      equiv :=
        { toFun := fun x ↦ ⟨(x, ContinuousMap.const I PUnit.unit), rfl, rfl⟩
          invFun := fun q ↦ q.1.1
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
          continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
          continuous_invFun := continuous_fst.comp continuous_subtype_val }
      fst_equiv := fun _ ↦ rfl }
  hasCWHomotopyType _ :=
    ⟨PUnit, inferInstance, inferInstance, inferInstance, ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩

/-- The Postnikov system of a point has every k-invariant trivial (`K(π, n)` in its easiest instance,
`π = 0`): `k_{n+2}` is the class of the constant map.
Catalogue: ht-def-k-invariant-of-a-postnikov-tower. -/
theorem kInvariant_pointSystem (n : ℕ) :
    pointSystem.kInvariant n = Quot.mk _ (ContinuousMap.const _ (pointSystem.principal n).k₀) :=
  (kInvariant_eq_mk_iff pointSystem n _).2 (ContinuousMap.Homotopic.refl _)

end Postnikov

end ObstructionTheory.PostnikovSanity
