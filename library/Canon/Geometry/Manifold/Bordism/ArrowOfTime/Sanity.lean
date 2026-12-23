import Canon.Geometry.Manifold.Bordism.ArrowOfTime
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Instances.Sign
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Tests for arrows of time

The two constant arrows of time; on a connected space, such as the sphere `S²`, there are exactly
these two, and on the two-point space `S⁰` there are four; an arrow of time is the same as a
nowhere vanishing section of the trivial line bundle up to positive functions, and a choice of
orientations that jumps is not one.  The canonical arrow is given by the positive vectors; on the
two ends of an interval the arrow of index `-1` is fixed by that of the interval and the one of
index `-2` is free, its vector `1` being the vector `-1` of the line at the left end and `1` at
the right one.
-/

namespace Bordism

namespace ArrowOfTime

universe u

/-- The standard orientation of the real line, that of the basis vector `1`. -/
noncomputable abbrev std : Orientation ℝ ℝ (Fin 1) := (Module.Basis.singleton (Fin 1) ℝ).orientation

/-- The real line has exactly two orientations. -/
theorem card_orientation : Nat.card (Orientation ℝ ℝ (Fin 1)) = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨std, -std, Module.Ray.ne_neg_self _, ?_⟩
  refine Set.eq_univ_of_forall fun o => ?_
  rcases o.eq_or_eq_neg std (by simp) with h | h
  · exact Or.inl h
  · exact Or.inr h

section Constant

variable {Y : Type u} [TopologicalSpace Y]

/-- An arrow of time is determined by its orientations of the fibres. -/
theorem eq_of_orientation_eq {a b : ArrowOfTime Y} (h : ∀ y, a.orientation y = b.orientation y) :
    a = b := by
  obtain ⟨f, hf⟩ := a
  obtain ⟨f', hf'⟩ := b
  obtain rfl : f = f' := funext h
  rfl

/-- Example: each orientation of the line gives a constant arrow of time. -/
theorem exists_const (o : Orientation ℝ ℝ (Fin 1)) :
    ∃ a : ArrowOfTime Y, ∀ y, a.orientation y = o :=
  ⟨⟨fun _ => o, IsLocallyConstant.const o⟩, fun _ => rfl⟩

/-- On a connected space an arrow of time is the same orientation at all points. -/
theorem orientation_eq [PreconnectedSpace Y] (a : ArrowOfTime Y) (y y' : Y) :
    a.orientation y = a.orientation y' :=
  a.isLocallyConstant.apply_eq_of_preconnectedSpace y y'

/-- A connected space has exactly two arrows of time. -/
theorem card_eq_two [ConnectedSpace Y] : Nat.card (ArrowOfTime Y) = 2 := by
  rw [← card_orientation]
  exact Nat.card_congr
    { toFun := fun a => a.orientation (Classical.arbitrary Y)
      invFun := fun o => ⟨fun _ => o, IsLocallyConstant.const o⟩
      left_inv := fun a => eq_of_orientation_eq fun y =>
        a.isLocallyConstant.apply_eq_of_preconnectedSpace _ y
      right_inv := fun _ => rfl }

/-- Example: the sphere `S²` has exactly two arrows of time. -/
theorem card_sphere :
    Nat.card (ArrowOfTime (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) = 2 :=
  haveI : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  card_eq_two

/-- Example: the two-point space `S⁰` has four arrows of time, one orientation for each
point. -/
theorem card_bool : Nat.card (ArrowOfTime Bool) = 4 := by
  have e : ArrowOfTime Bool ≃ (Bool → Orientation ℝ ℝ (Fin 1)) :=
    { toFun := fun a => a.orientation
      invFun := fun f => ⟨f, IsLocallyConstant.of_discrete f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, card_orientation, Nat.card_eq_fintype_card,
    Fintype.card_bool]
  rfl

end Constant

section Sections

variable {Y : Type u} [TopologicalSpace Y]

/-- A nowhere vanishing section `s` of the trivial line bundle orients it: by the standard
orientation where `s` is positive and by the opposite one where `s` is negative. -/
theorem exists_of_section (s : C(Y, ℝ)) (hs : ∀ y, s y ≠ 0) :
    ∃ a : ArrowOfTime Y, ∀ y, a.orientation y = if 0 < s y then std else -std := by
  refine ⟨⟨fun y => if 0 < s y then std else -std, ?_⟩, fun _ => rfl⟩
  have h : IsLocallyConstant fun y => SignType.sign (s y) :=
    (IsLocallyConstant.iff_continuous _).2 (continuous_iff_continuousAt.2 fun y =>
      (continuousAt_sign_of_ne_zero (hs y)).comp s.continuous.continuousAt)
  have e : (fun y => if 0 < s y then std else -std) =
      (fun σ : SignType => if σ = 1 then std else -std) ∘ fun y => SignType.sign (s y) := by
    funext y
    simp [sign_eq_one_iff]
  rw [e]
  exact h.comp _

/-- Every arrow of time is given in this way by a nowhere vanishing section. -/
theorem exists_section (a : ArrowOfTime Y) :
    ∃ s : C(Y, ℝ), (∀ y, s y ≠ 0) ∧ ∀ y, a.orientation y = if 0 < s y then std else -std := by
  classical
  refine ⟨⟨fun y => if a.orientation y = std then 1 else -1,
    (a.isLocallyConstant.comp fun o => if o = std then (1 : ℝ) else -1).continuous⟩,
    fun y => ?_, fun y => ?_⟩
  · show (if a.orientation y = std then (1 : ℝ) else -1) ≠ 0
    split_ifs <;> norm_num
  · show a.orientation y =
      if 0 < (if a.orientation y = std then (1 : ℝ) else -1) then std else -std
    by_cases h : a.orientation y = std
    · simp [h]
    · rcases (a.orientation y).eq_or_eq_neg std (by simp) with h' | h'
      · exact absurd h' h
      · rw [if_neg h, if_neg (by norm_num)]
        exact h'

/-- Two nowhere vanishing sections give the same arrow of time exactly when their quotient is
positive. -/
theorem section_eq_iff (s s' : C(Y, ℝ)) (hs : ∀ y, s y ≠ 0) (hs' : ∀ y, s' y ≠ 0) (y : Y) :
    ((if 0 < s y then std else -std) = if 0 < s' y then std else -std) ↔ 0 < s y * s' y := by
  have hne : std ≠ -std := Module.Ray.ne_neg_self _
  rcases lt_or_gt_of_ne (hs y) with h | h <;> rcases lt_or_gt_of_ne (hs' y) with h' | h'
  · simp [not_lt.2 h.le, not_lt.2 h'.le, mul_pos_of_neg_of_neg h h']
  · simp [not_lt.2 h.le, h', hne.symm]
  · simp [h, not_lt.2 h'.le, hne]
  · simp [h, h', mul_pos h h']

/-- Non-example: the orientations of the fibres over the real line that are standard over the
positive numbers and opposite over the others are not an arrow of time: they jump at `0`. -/
theorem not_exists_jump :
    ¬ ∃ a : ArrowOfTime ℝ, ∀ y, a.orientation y = if 0 < y then std else -std := by
  rintro ⟨a, ha⟩
  have h := orientation_eq a 1 0
  rw [ha, ha] at h
  simp only [zero_lt_one, if_true, lt_irrefl, if_false] at h
  exact Module.Ray.ne_neg_self _ h

/-- Reversing the orientation of every fibre gives another arrow of time, the opposite one. -/
theorem exists_neg (a : ArrowOfTime Y) :
    ∃ b : ArrowOfTime Y, (∀ y, b.orientation y = -a.orientation y) ∧ (Nonempty Y → b ≠ a) := by
  refine ⟨⟨fun y => -a.orientation y, a.isLocallyConstant.comp _⟩, fun _ => rfl, ?_⟩
  rintro ⟨y⟩ h
  exact Module.Ray.ne_neg_self _ (congrArg (fun c : ArrowOfTime Y => c.orientation y) h).symm

end Sections

end ArrowOfTime

namespace ArrowsOfTime

open scoped ContDiff Manifold

universe u

/-- The standard orientation as it is written in the tests of a single arrow. -/
theorem standard_eq_std : standard = ArrowOfTime.std := rfl

/-- A basis `{r}` of the line induces the standard orientation exactly when `r` is positive. -/
theorem orientation_eq_standard_iff (b : Module.Basis (Fin 1) ℝ ℝ) :
    b.orientation = standard ↔ 0 < b 0 := by
  have hdet : (Module.Basis.singleton (Fin 1) ℝ).det b = b 0 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_one, Module.Basis.toMatrix_apply,
      Module.Basis.singleton_repr]
  rw [eq_comm]
  exact ((Module.Basis.singleton (Fin 1) ℝ).orientation_eq_iff_det_pos b).trans (by rw [hdet])

section General

variable {m : ℕ} [NeZero m] {k : ℕ} {W : Type u} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) ∞ W]

/-- The positive unit vector lies on the same side as every positive basis. -/
theorem positive_mul_pos {Y : Type*} [TopologicalSpace Y] (a : ArrowOfTime Y) (y : Y)
    (b : Module.Basis (Fin 1) ℝ ℝ) (hb : b.orientation = a.orientation y) :
    0 < b 0 * a.positive y := by
  by_cases h : a.orientation y = standard
  · simpa [ArrowOfTime.positive, h] using (orientation_eq_standard_iff b).1 (hb.trans h)
  · have h0 : ¬ 0 < b 0 := fun h0 => h (hb.symm.trans ((orientation_eq_standard_iff b).2 h0))
    simpa [ArrowOfTime.positive, h] using lt_of_le_of_ne (not_lt.1 h0) (b.ne_zero 0)

/-- Two arrows have the same positive unit vector exactly when their orientations agree. -/
theorem positive_eq_iff {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    (a : ArrowOfTime Y) (a' : ArrowOfTime Y') (y : Y) (y' : Y') :
    a.positive y = a'.positive y' ↔ a.orientation y = a'.orientation y' := by
  have hne : -standard ≠ standard := (Module.Ray.ne_neg_self _).symm
  rcases (a.orientation y).eq_or_eq_neg standard (by simp) with h | h <;>
    rcases (a'.orientation y').eq_or_eq_neg standard (by simp) with h' | h' <;>
    norm_num [ArrowOfTime.positive, h, h', hne, hne.symm]

/-- Along the boundary each of the first `k` lines is carried to the line of `W` of the same
index, vector for vector. -/
theorem boundaryIdentification_single_castSucc (x : (𝓡∂ m).boundary W) (i : Fin k) (r : ℝ) :
    boundaryIdentification x (Pi.single i.castSucc r, 0) = (Pi.single i r, 0) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · simp [boundaryIdentification, Pi.single_apply]
  · simp [boundaryIdentification, (Fin.castSucc_lt_last i).ne']

/-- A vector of the last line of the boundary has the opposite inward coordinate. -/
theorem inwardCoordinate_single_last (x : (𝓡∂ m).boundary W) (r : ℝ) :
    inwardCoordinate (x : W) (boundaryIdentification x
      (Pi.single (Fin.last k) r, (0 : LinearMap.ker (inwardCoordinate (m := m) (x : W))))).2 =
      -r := by
  simp [boundaryIdentification, inwardCoordinate_outwardVector]

/-- The vector `1` of the last line is the vector `-1` of the axis `0` of the chart at the point. -/
theorem snd_boundaryIdentification_single_last (x : (𝓡∂ m).boundary W) :
    (boundaryIdentification x
      (Pi.single (Fin.last k) 1, (0 : LinearMap.ker (inwardCoordinate (m := m) (x : W))))).2 =
        (-EuclideanSpace.single (0 : Fin m) (1 : ℝ) : EuclideanSpace ℝ (Fin m)) := by
  have h : (outwardVector (x : W) : TangentSpace (𝓡∂ m) (x : W)) =
      (-EuclideanSpace.single (0 : Fin m) (1 : ℝ) : EuclideanSpace ℝ (Fin m)) := by
    rw [outwardVector, mfderivWithin_range_extChartAt_symm]
    rfl
  exact Eq.trans (by simp [boundaryIdentification]) h

/-- A point is incoming exactly when its arrow of last index is opposite to the standard one. -/
theorem mem_incoming_iff_orientation (A : ArrowsOfTime m k W) (x : (𝓡∂ m).boundary W) :
    x ∈ A.incoming ↔ (A.boundary (Fin.last k)).orientation x = -standard := by
  show 0 < inwardCoordinate (x : W) (A.lastArrowVector x) ↔ _
  rw [lastArrowVector, inwardCoordinate_single_last]
  rcases ((A.boundary (Fin.last k)).orientation x).eq_or_eq_neg standard (by simp) with h | h
  · refine iff_of_false ?_ (by rw [h]; exact Module.Ray.ne_neg_self _)
    simp [ArrowOfTime.positive, h]
  · refine iff_of_true ?_ h
    simp [ArrowOfTime.positive, h, (Module.Ray.ne_neg_self standard).symm]

/-- A point is outgoing exactly when its arrow of last index is standard. -/
theorem mem_outgoing_iff_orientation (A : ArrowsOfTime m k W) (x : (𝓡∂ m).boundary W) :
    x ∈ A.outgoing ↔ (A.boundary (Fin.last k)).orientation x = standard := by
  show inwardCoordinate (x : W) (A.lastArrowVector x) < 0 ↔ _
  rw [lastArrowVector, inwardCoordinate_single_last]
  rcases ((A.boundary (Fin.last k)).orientation x).eq_or_eq_neg standard (by simp) with h | h
  · refine iff_of_true ?_ h
    simp [ArrowOfTime.positive, h]
  · refine iff_of_false ?_ (by rw [h]; exact (Module.Ray.ne_neg_self _).symm)
    simp [ArrowOfTime.positive, h, (Module.Ray.ne_neg_self standard).symm]

/-- The arrows of `W` are induced by the positive vectors of its added lines. -/
theorem body_orientation_iff (A : ArrowsOfTime m k W) (i : Fin k) (x : W)
    (b : Module.Basis (Fin 1) ℝ ℝ) : b.orientation = (A.body i).orientation x ↔ 0 < b 0 := by
  rw [A.body_eq, orientation_eq_standard_iff]

/-- Every choice of the arrow of last index on the boundary extends, in one way, to arrows of
time: all the other arrows are determined. -/
theorem existsUnique_boundary_last (a : ArrowOfTime ((𝓡∂ m).boundary W)) :
    ∃! A : ArrowsOfTime m k W, A.boundary (Fin.last k) = a := by
  classical
  refine ⟨{ body := fun _ => ⟨fun _ => standard, IsLocallyConstant.const _⟩
            body_eq := fun _ _ => rfl
            boundary := fun i => if i = Fin.last k then a else
              ⟨fun _ => standard, IsLocallyConstant.const _⟩
            compatible := fun i x => by
              refine (boundaryIdentification_single_castSucc x i _).trans
                (congrArg (fun r => (Pi.single i r, 0)) ((positive_eq_iff _ _ _ _).2 ?_))
              simp [(Fin.castSucc_lt_last i).ne] }, by simp, ?_⟩
  rintro ⟨b, hb, c, hc⟩ h
  have e1 : b = fun _ => ⟨fun _ => standard, IsLocallyConstant.const _⟩ :=
    funext fun i => ArrowOfTime.eq_of_orientation_eq (hb i)
  subst e1
  congr
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using h
  · refine ArrowOfTime.eq_of_orientation_eq fun x => ?_
    simp only [(Fin.castSucc_lt_last i).ne, if_false]
    have h0 := congrArg (fun p => p.1 i) ((boundaryIdentification_single_castSucc x i _).symm.trans
      (hc i x))
    simp only [Pi.single_eq_same] at h0
    exact (positive_eq_iff _ _ _ _).1 h0

/-- An arrow of index below the last carries no information: it is standard on the boundary. -/
theorem boundary_castSucc_eq (A : ArrowsOfTime m k W) (i : Fin k)
    (x : (𝓡∂ m).boundary W) : (A.boundary i.castSucc).orientation x = standard :=
  by
  have h0 := congrArg (fun p => p.1 i) ((boundaryIdentification_single_castSucc x i _).symm.trans
    (A.compatible i x))
  simp only [Pi.single_eq_same] at h0
  exact ((positive_eq_iff _ _ _ _).1 h0).trans (A.body_eq i x)

/-- The incoming and the outgoing parts are complementary. -/
theorem incoming_eq_compl (A : ArrowsOfTime m k W) : A.incoming = A.outgoingᶜ := by
  ext x
  rw [Set.mem_compl_iff, mem_incoming_iff_orientation, mem_outgoing_iff_orientation]
  refine ⟨fun h h' => Module.Ray.ne_neg_self standard (h'.symm.trans h), fun h => ?_⟩
  exact (((A.boundary (Fin.last k)).orientation x).eq_or_eq_neg standard (by simp)).resolve_left h

/-- Both parts are open: they are unions of components of the boundary. -/
theorem isOpen_incoming_outgoing (A : ArrowsOfTime m k W) :
    IsOpen A.incoming ∧ IsOpen A.outgoing := by
  rw [Set.ext fun x => mem_incoming_iff_orientation A x,
    Set.ext fun x => mem_outgoing_iff_orientation A x]
  exact ⟨(A.boundary _).isLocallyConstant {-standard}, (A.boundary _).isLocallyConstant {standard}⟩

/-- A point with both sides of the unit positive: it is incoming exactly when the positive
vectors of its last arrow are the negatives of the outward unit. -/
theorem mem_incoming_iff (A : ArrowsOfTime m k W) (x : (𝓡∂ m).boundary W)
    (b : Module.Basis (Fin 1) ℝ ℝ)
    (hb : b.orientation = (A.boundary (Fin.last k)).orientation x) :
    x ∈ A.incoming ↔ b 0 < 0 := by
  have hb0 : b 0 ≠ 0 := b.ne_zero 0
  rw [mem_incoming_iff_orientation, ← hb]
  rcases b.orientation.eq_or_eq_neg standard (by simp) with h | h
  · have h0 := (orientation_eq_standard_iff b).1 h
    exact iff_of_false (by rw [h]; exact Module.Ray.ne_neg_self _) (not_lt.2 h0.le)
  · refine iff_of_true h (lt_of_le_of_ne (not_lt.1 fun h0 => ?_) hb0)
    exact Module.Ray.ne_neg_self standard (((orientation_eq_standard_iff b).2 h0).symm.trans h)

end General

section Interval

variable {x y : ℝ} [hxy : Fact (x < y)]

local instance : Fact (x ≤ y) := ⟨hxy.out.le⟩

/-- The left end of the interval as a point of its boundary. -/
noncomputable def leftEnd : (𝓡∂ 1).boundary (Set.Icc x y) :=
  ⟨⊥, by rw [boundary_Icc]; exact Set.mem_insert _ _⟩

/-- The right end of the interval as a point of its boundary. -/
noncomputable def rightEnd : (𝓡∂ 1).boundary (Set.Icc x y) :=
  ⟨⊤, by rw [boundary_Icc]; exact Set.mem_insert_of_mem _ rfl⟩

/-- Example, a 1-morphism of `Bord₂`: the interval from its left to its right end.  The left end
is incoming, the right one outgoing, and at both the arrow of index `-1` is that of the interval,
while the arrow of index `-2` differs from it at the left end only. -/
theorem exists_interval :
    ∃ A : ArrowsOfTime 1 1 (Set.Icc x y), leftEnd ∈ A.incoming ∧ rightEnd ∈ A.outgoing ∧
      (∀ e, (A.boundary 0).orientation e = standard) ∧
      (A.boundary 1).orientation leftEnd ≠ (A.boundary 0).orientation leftEnd ∧
      (A.boundary 1).orientation rightEnd = (A.boundary 0).orientation rightEnd := by
  classical
  have hfin : ((𝓡∂ 1).boundary (Set.Icc x y)).Finite := by
    rw [boundary_Icc]
    exact Set.toFinite _
  have := hfin.to_subtype
  have hne : (rightEnd : (𝓡∂ 1).boundary (Set.Icc x y)) ≠ leftEnd := fun h => by
    have : y = x := congrArg (fun e : (𝓡∂ 1).boundary (Set.Icc x y) => (e.1 : ℝ)) h
    exact hxy.out.ne this.symm
  obtain ⟨A, hA, -⟩ := existsUnique_boundary_last (m := 1) (k := 1) (W := Set.Icc x y)
    ⟨fun e => if e = leftEnd then -standard else standard, IsLocallyConstant.of_discrete _⟩
  have h1 : A.boundary 1 = _ := hA
  have h0 : ∀ e, (A.boundary 0).orientation e = standard := boundary_castSucc_eq A 0
  refine ⟨A, ?_, ?_, h0, ?_, ?_⟩
  · rw [mem_incoming_iff_orientation, hA]
    exact if_pos rfl
  · rw [mem_outgoing_iff_orientation, hA]
    exact if_neg hne
  · rw [h1, h0]
    show (if leftEnd = leftEnd then -standard else standard) ≠ _
    rw [if_pos rfl]
    exact (Module.Ray.ne_neg_self _).symm
  · rw [h1, h0]
    exact if_neg hne

/-- Non-example: ends whose arrow of index `-1` is reversed do not occur, whatever the other
arrow is. -/
theorem boundary_zero_ne_neg (A : ArrowsOfTime 1 1 (Set.Icc x y)) :
    (A.boundary 0).orientation leftEnd ≠ -standard := fun h =>
  Module.Ray.ne_neg_self standard ((boundary_castSucc_eq A 0 leftEnd).symm.trans h)

omit hxy in
/-- The first coordinate, as a derivative of a function of one variable. -/
private theorem hasFDerivWithinAt_affine (a c : ℝ) (s : Set (EuclideanSpace ℝ (Fin 1)))
    (e : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivWithinAt (fun v : EuclideanSpace ℝ (Fin 1) => c + a * v 0)
      (a • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) s e :=
  (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivWithinAt
    ).const_mul a).const_add c

/-- At the two ends of an interval the vector `1` of the last line, seen in the tangent space of
the interval and so in the real line, is `-1` on the left and `1` on the right: it points out of
the interval. -/
theorem mfderiv_boundaryIdentification_ends :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Set.Icc x y → ℝ) ⊥
        (boundaryIdentification (k := 1) (leftEnd : (𝓡∂ 1).boundary (Set.Icc x y))
          (Pi.single 1 1, 0)).2 = (-1 : ℝ) ∧
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Set.Icc x y → ℝ) ⊤
        (boundaryIdentification (k := 1) (rightEnd : (𝓡∂ 1).boundary (Set.Icc x y))
          (Pi.single 1 1, 0)).2 = (1 : ℝ) := by
  have hlt := hxy.out
  constructor
  · have h : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Set.Icc x y → ℝ) ⊥
        ((1 : ℝ) • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := by
      refine ⟨continuous_subtype_val.continuousAt, ?_⟩
      refine HasFDerivWithinAt.congr_of_eventuallyEq (hasFDerivWithinAt_affine 1 x _ _) ?_
        (by simp [writtenInExtChartAt, hlt, hlt.le, chartAt_self_eq, IccLeftChart, modelWithCornersEuclideanHalfSpace_symm_apply])
      have hn : {v : EuclideanSpace ℝ (Fin 1) | v 0 < y - x} ∈
          nhdsWithin (extChartAt (𝓡∂ 1) (⊥ : Set.Icc x y) ⊥) (Set.range (𝓡∂ 1)) := by
        refine mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_)
        simp [hlt, IccLeftChart]
      filter_upwards [hn, self_mem_nhdsWithin] with v hv hv'
      rw [range_modelWithCornersEuclideanHalfSpace] at hv'
      simp_all [writtenInExtChartAt, modelWithCornersEuclideanHalfSpace_symm_apply,
        IccLeftChart_symm_apply, chartAt_self_eq]
      rw [min_eq_left (by linarith)]
      ring
    rw [h.mfderiv]
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => (1 : ℝ) * v 0)
      (snd_boundaryIdentification_single_last (k := 1) leftEnd)).trans (by simp)
  · have h : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Set.Icc x y → ℝ) ⊤
        ((-1 : ℝ) • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := by
      refine ⟨continuous_subtype_val.continuousAt, ?_⟩
      refine HasFDerivWithinAt.congr_of_eventuallyEq (hasFDerivWithinAt_affine (-1) y _ _) ?_
        (by simp [writtenInExtChartAt, hlt.le, chartAt_self_eq, IccRightChart, modelWithCornersEuclideanHalfSpace_symm_apply])
      have hn : {v : EuclideanSpace ℝ (Fin 1) | v 0 < y - x} ∈
          nhdsWithin (extChartAt (𝓡∂ 1) (⊤ : Set.Icc x y) ⊤) (Set.range (𝓡∂ 1)) := by
        refine mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_)
        simp [hlt, IccRightChart]
      filter_upwards [hn, self_mem_nhdsWithin] with v hv hv'
      rw [range_modelWithCornersEuclideanHalfSpace] at hv'
      simp_all [writtenInExtChartAt, modelWithCornersEuclideanHalfSpace_symm_apply,
        IccRightChart, chartAt_self_eq]
      rw [max_eq_left (by linarith)]
      ring
    rw [h.mfderiv]
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => (-1 : ℝ) * v 0)
      (snd_boundaryIdentification_single_last (k := 1) rightEnd)).trans (by simp)

/-- An interval has arrows with both ends incoming and others with both ends outgoing: the
elbows. -/
theorem exists_elbows :
    (∃ A : ArrowsOfTime 1 1 (Set.Icc x y), A.incoming = Set.univ) ∧
      ∃ A : ArrowsOfTime 1 1 (Set.Icc x y), A.outgoing = Set.univ := by
  constructor
  · obtain ⟨A, hA, -⟩ := existsUnique_boundary_last (m := 1) (k := 1) (W := Set.Icc x y)
      ⟨fun _ => -standard, IsLocallyConstant.const _⟩
    exact ⟨A, Set.eq_univ_of_forall fun e => by rw [mem_incoming_iff_orientation, hA]⟩
  · obtain ⟨A, hA, -⟩ := existsUnique_boundary_last (m := 1) (k := 1) (W := Set.Icc x y)
      ⟨fun _ => standard, IsLocallyConstant.const _⟩
    exact ⟨A, Set.eq_univ_of_forall fun e => by rw [mem_outgoing_iff_orientation, hA]⟩

end Interval

section Closed

variable {C : Type u} [TopologicalSpace C] [ChartedSpace (EuclideanHalfSpace 1) C]
  [IsManifold (𝓡∂ 1) ∞ C] [BoundarylessManifold (𝓡∂ 1) C]

/-- A closed 1-manifold has exactly one system of arrows of time: its canonical arrow. -/
theorem existsUnique_of_boundaryless :
    ∃! A : ArrowsOfTime 1 1 C, ∀ x, (A.body 0).orientation x = standard := by
  have : IsEmpty ((𝓡∂ 1).boundary C) := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    infer_instance
  obtain ⟨A, -, hu⟩ := existsUnique_boundary_last (m := 1) (k := 1) (W := C)
    ⟨isEmptyElim, fun s => by convert isOpen_empty; exact Set.eq_empty_of_isEmpty _⟩
  exact ⟨A, A.body_eq 0, fun B _ => hu B (ArrowOfTime.eq_of_orientation_eq isEmptyElim)⟩

end Closed

/-- Example: the boundary circle of a surface gives one arrow and no arrow of the surface; on a
surface whose boundary is connected there are exactly two systems of arrows. -/
theorem card_surface {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    [IsManifold (𝓡∂ 2) ∞ Y] [ConnectedSpace ((𝓡∂ 2).boundary Y)] :
    Nat.card (ArrowsOfTime 2 0 Y) = 2 := by
  refine Eq.trans ?_ (ArrowOfTime.card_eq_two (Y := (𝓡∂ 2).boundary Y))
  exact Nat.card_eq_of_bijective (fun A => A.boundary (Fin.last 0))
    (Function.bijective_iff_existsUnique _ |>.2 fun a => existsUnique_boundary_last a)

end ArrowsOfTime

end Bordism
