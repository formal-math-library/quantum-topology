import Canon.Geometry.Manifold.StructuredManifold.Site
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold.StructuredSiteComparison
import Canon.Lemmas.Manifold.StructuredFibrewise
import Canon.Lemmas.Manifold.StructuredSubmersionSurjective
import Canon.Geometry.Manifold.StructuredManifold.OpenEmbedding
import Canon.Geometry.Manifold.StructuredManifold.Site.Widening.FurtherChecks
import Canon.Geometry.Manifold.StructuredManifold.SubmersionPullback
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Tests for the site of cartesian spaces

Objects of `Cart` are described in terms of ordinary calculus, with `ℝⁿ`, open boxes and regions
under a parabola as examples and the empty set and the punctured line as non-examples; morphisms
are exactly the smooth maps. Good open covers are told apart from plain open covers, from
open covers in which only the intersections of two members are empty or diffeomorphic to `ℝⁿ`
(a cover of the open unit cube of `ℝ³` by four cartesian spaces, three of which meet in a set
with two components), from
covers by smooth homeomorphisms and from the empty family, and the Grothendieck topology is
shown to consist of the sieves that contain a good open cover: the empty sieve is not covering,
the boxes of the plane generate a covering sieve that is not the maximal one, and the points of
a space of positive dimension, a family of smooth maps that is jointly onto, do not cover it.
-/

namespace CartesianSpace.SiteSanity

open CategoryTheory Topology TopologicalSpace
open scoped Manifold ContDiff

/-! ### Calculus on open subsets of `ℝⁿ` -/

/-- The coordinate functions of `ℝⁿ` are smooth. -/
theorem contDiff_coord {d : ℕ} (j : Fin d) :
    ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin d) => v j := by
  have smooth_self : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin d) => v := contDiff_id
  exact contDiff_euclidean.1 smooth_self j

/-- If a map is smooth on an open `V ⊆ ℝᵏ` in the calculus sense, then its restriction to `V` is
smooth as a map out of the manifold `V`. -/
theorem contMDiff_of_contDiffOn {k d : ℕ} (V : Opens (EuclideanSpace ℝ (Fin k)))
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (smooth : ContDiffOn ℝ ∞ φ V) :
    ContMDiff (𝓡 k) (𝓡 d) ∞ (fun v : V => φ v) := by
  intro v
  suffices near : ContDiffAt ℝ ∞ φ v from
    contMDiffAt_subtype_iff.2 (contMDiffAt_iff_contDiffAt.2 near)
  exact smooth.contDiffAt (V.isOpen.mem_nhds v.2)

/-- A recipe for diffeomorphisms between an open `V ⊆ ℝⁿ` and `ℝⁿ`: it suffices to have a smooth
`emb` with values in `V` and a map `ret`, smooth on `V`, that is inverse to `emb` on both sides. -/
theorem nonempty_diffeomorph_of_contDiff {d : ℕ} (V : Opens (EuclideanSpace ℝ (Fin d)))
    (emb ret : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (emb_smooth : ContDiff ℝ ∞ emb) (ret_smooth : ContDiffOn ℝ ∞ ret V)
    (emb_mem : ∀ y, emb y ∈ V) (ret_emb : ∀ y, ret (emb y) = y)
    (emb_ret : ∀ v ∈ V, emb (ret v) = v) :
    Nonempty (Diffeomorph (𝓡 d) (𝓡 d) V (EuclideanSpace ℝ (Fin d)) ∞) := by
  have lifted : ContMDiff (𝓡 d) (𝓡 d) ∞
      (fun y : EuclideanSpace ℝ (Fin d) => (⟨emb y, emb_mem y⟩ : V)) :=
    (ContMDiff.subtypeVal_comp_iff V _).1 (contMDiff_iff_contDiff.2 emb_smooth)
  exact ⟨⟨⟨fun v => ret v, fun y => ⟨emb y, emb_mem y⟩,
    fun v => Subtype.ext (emb_ret v v.2), ret_emb⟩,
    contMDiff_of_contDiffOn V ret ret_smooth, lifted⟩⟩

/-- The whole space, seen as the open subset `⊤` of `ℝⁿ`, is diffeomorphic to `ℝⁿ`. -/
theorem nonempty_diffeomorph_top (d : ℕ) :
    Nonempty (Diffeomorph (𝓡 d) (𝓡 d)
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)) ∞) :=
  nonempty_diffeomorph_of_contDiff ⊤ id id contDiff_id contDiff_id.contDiffOn
    (fun _ => trivial) (fun _ => rfl) (fun _ _ => rfl)

/-- Calculus form of the fact that a bounded open interval is diffeomorphic to the line. -/
theorem exists_contDiff_Ioo {l r : ℝ} (lr : l < r) :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiffOn ℝ ∞ g (Set.Ioo l r) ∧
      (∀ x, f x ∈ Set.Ioo l r) ∧ (∀ x, g (f x) = x) ∧
        ∀ y ∈ Set.Ioo l r, f (g y) = y := by
  have den_pos (x : ℝ) : 0 < 1 + Real.exp x := by positivity
  have right_pos (x : ℝ) : 0 < (r - l) / (1 + Real.exp x) :=
    div_pos (sub_pos.2 lr) (den_pos x)
  -- the distance to the left end is `exp x` times the distance to the right end
  have left_eq (x : ℝ) : r - (r - l) / (1 + Real.exp x) - l =
      (r - l) / (1 + Real.exp x) * Real.exp x := by
    have whole : r - l = (r - l) / (1 + Real.exp x) * (1 + Real.exp x) :=
      (div_eq_iff (den_pos x).ne').1 rfl
    linear_combination whole
  refine ⟨fun x => r - (r - l) / (1 + Real.exp x),
    fun y => Real.log (y - l) - Real.log (r - y),
    ?_, ?_, fun x => ?_, fun x => ?_, fun y hy => ?_⟩
  · exact contDiff_const.sub (contDiff_const.div (contDiff_const.add Real.contDiff_exp)
      fun x => (den_pos x).ne')
  · have left_log : ContDiffOn ℝ ∞ (fun y : ℝ => Real.log (y - l)) (Set.Ioo l r) := by
      refine ContDiffOn.log (contDiffOn_id.sub contDiffOn_const) fun y hy => ?_
      exact (sub_pos.2 hy.1).ne'
    have right_log : ContDiffOn ℝ ∞ (fun y : ℝ => Real.log (r - y)) (Set.Ioo l r) := by
      refine ContDiffOn.log (contDiffOn_const.sub contDiffOn_id) fun y hy => ?_
      exact (sub_pos.2 hy.2).ne'
    exact left_log.sub right_log
  · have left_pos := mul_pos (right_pos x) (Real.exp_pos x)
    rw [← left_eq x] at left_pos
    exact ⟨sub_pos.1 left_pos, sub_lt_self r (right_pos x)⟩
  · calc
      Real.log (r - (r - l) / (1 + Real.exp x) - l) -
          Real.log (r - (r - (r - l) / (1 + Real.exp x))) =
          Real.log ((r - l) / (1 + Real.exp x)) + x -
            Real.log ((r - l) / (1 + Real.exp x)) := by
        rw [left_eq, sub_sub_cancel r, Real.log_mul (right_pos x).ne' (Real.exp_pos x).ne',
          Real.log_exp]
      _ = x := by ring
  · have from_left : 0 < y - l := sub_pos.2 hy.1
    have to_right : 0 < r - y := sub_pos.2 hy.2
    have ratio : Real.exp (Real.log (y - l) - Real.log (r - y)) * (r - y) = y - l := by
      rw [Real.exp_sub, Real.exp_log from_left, Real.exp_log to_right]
      exact Eq.symm ((div_eq_iff to_right.ne').1 rfl)
    have gap_eq :
        (r - l) / (1 + Real.exp (Real.log (y - l) - Real.log (r - y))) = r - y := by
      rw [div_eq_iff (den_pos _).ne']
      linear_combination (-1 : ℝ) * ratio
    calc
      r - (r - l) / (1 + Real.exp (Real.log (y - l) - Real.log (r - y))) = r - (r - y) := by
        rw [gap_eq]
      _ = y := sub_sub_cancel r y

/-! ### Open boxes -/

/-- A box cut out by strict inequalities on the coordinates is an open set. -/
theorem isOpen_box {d : ℕ} (lo hi : Fin d → ℝ) :
    IsOpen {v : EuclideanSpace ℝ (Fin d) | ∀ j, lo j < v j ∧ v j < hi j} := by
  have above (j : Fin d) : IsOpen {v : EuclideanSpace ℝ (Fin d) | lo j < v j} :=
    isOpen_lt continuous_const (contDiff_coord j).continuous
  have below (j : Fin d) : IsOpen {v : EuclideanSpace ℝ (Fin d) | v j < hi j} :=
    isOpen_lt (contDiff_coord j).continuous continuous_const
  have as_inter : {v : EuclideanSpace ℝ (Fin d) | ∀ j, lo j < v j ∧ v j < hi j} =
      ⋂ j, ({v : EuclideanSpace ℝ (Fin d) | lo j < v j} ∩
        {v : EuclideanSpace ℝ (Fin d) | v j < hi j}) := by
    ext v
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [as_inter]
  exact isOpen_iInter_of_finite fun j => (above j).inter (below j)

/-- Every point of an open set of `ℝⁿ` lies in an open box inside that set, so the boxes are a
basis of the topology. -/
theorem exists_box_subset {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (S_open : IsOpen S)
    {c : EuclideanSpace ℝ (Fin d)} (c_mem : c ∈ S) :
    ∃ lo hi : Fin d → ℝ, (∀ j, lo j < c j ∧ c j < hi j) ∧
      {v : EuclideanSpace ℝ (Fin d) | ∀ j, lo j < v j ∧ v j < hi j} ⊆ S := by
  let coords := EuclideanSpace.equiv (Fin d) ℝ
  have pre_open : IsOpen (coords.symm ⁻¹' S) := S_open.preimage coords.symm.continuous
  have c_pre : coords c ∈ coords.symm ⁻¹' S := by
    simpa only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using c_mem
  obtain ⟨ε, ε_pos, ball_sub⟩ := Metric.isOpen_iff.1 pre_open (coords c) c_pre
  refine ⟨fun j => c j - ε, fun j => c j + ε,
    fun j => ⟨sub_lt_self _ ε_pos, lt_add_of_pos_right _ ε_pos⟩, fun v hv => ?_⟩
  have near : dist (coords v) (coords c) < ε := by
    rw [dist_pi_lt_iff ε_pos]
    intro j
    have bounds : c j - ε < v j ∧ v j < c j + ε := hv j
    have close : |v j - c j| < ε :=
      abs_sub_lt_iff.2 ⟨by linarith [bounds.2], by linarith [bounds.1]⟩
    rw [Real.dist_eq]
    exact close
  have v_pre : coords v ∈ coords.symm ⁻¹' S := ball_sub (Metric.mem_ball.2 near)
  simpa only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using v_pre

/-- Open boxes with sides of positive length are diffeomorphic to `ℝⁿ`. -/
theorem nonempty_diffeomorph_box {d : ℕ} (lo hi : Fin d → ℝ) (lo_lt_hi : ∀ j, lo j < hi j) :
    Nonempty (Diffeomorph (𝓡 d) (𝓡 d)
      (⟨{v : EuclideanSpace ℝ (Fin d) | ∀ j, lo j < v j ∧ v j < hi j}, isOpen_box lo hi⟩ :
        Opens (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)) ∞) := by
  -- work one coordinate at a time
  choose into back into_smooth back_smooth into_mem back_into into_back using
    fun j => exists_contDiff_Ioo (lo_lt_hi j)
  have all_smooth : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin d) =>
      (WithLp.toLp 2 fun j => into j (v j) : EuclideanSpace ℝ (Fin d)) :=
    contDiff_euclidean.2 fun j => (into_smooth j).comp (contDiff_coord j)
  refine nonempty_diffeomorph_of_contDiff _ (fun v => WithLp.toLp 2 fun j => into j (v j))
    (fun v => WithLp.toLp 2 fun j => back j (v j)) all_smooth ?_ ?_ ?_ ?_
  · refine contDiffOn_euclidean.2 fun j => ?_
    refine (back_smooth j).comp (contDiff_coord j).contDiffOn fun v hv => ?_
    exact hv j
  · intro v j
    exact into_mem j (v j)
  · intro v
    ext j
    exact back_into j (v j)
  · intro v hv
    ext j
    exact into_back j (v j) (hv j)

/-- Intersecting finitely many open boxes gives an open box again, which may be empty. -/
theorem iInter_box {d m : ℕ} (lo hi : Fin (m + 1) → Fin d → ℝ) :
    ∃ lo' hi' : Fin d → ℝ,
      (⋂ t, {v : EuclideanSpace ℝ (Fin d) | ∀ j, lo t j < v j ∧ v j < hi t j}) =
        {v : EuclideanSpace ℝ (Fin d) | ∀ j, lo' j < v j ∧ v j < hi' j} := by
  refine ⟨fun j => Finset.univ.sup' Finset.univ_nonempty fun t => lo t j,
    fun j => Finset.univ.inf' Finset.univ_nonempty fun t => hi t j, ?_⟩
  ext v
  simp only [Finset.sup'_lt_iff, Finset.lt_inf'_iff, Finset.mem_univ, true_implies,
    Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun H j => ⟨fun t => (H t j).1, fun t => (H t j).2⟩,
    fun H t j => ⟨(H j).1 t, (H j).2 t⟩⟩

/-- Intermediate values for coordinates: if a coordinate is negative somewhere and positive
somewhere else on a preconnected subset of `ℝⁿ`, it is zero at some point of the subset. -/
theorem exists_coord_eq_zero {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (conn : IsPreconnected A) (j : Fin d) {p q : EuclideanSpace ℝ (Fin d)}
    (p_mem : p ∈ A) (q_mem : q ∈ A) (p_neg : p j < 0) (q_pos : 0 < q j) :
    ∃ z ∈ A, z j = 0 := by
  have between : (0 : ℝ) ∈ Set.Icc (p j) (q j) := ⟨p_neg.le, q_pos.le⟩
  obtain ⟨z, z_mem, z_zero⟩ := conn.intermediate_value p_mem q_mem
    (contDiff_coord j).continuous.continuousOn between
  exact ⟨z, z_mem, z_zero⟩

/-! ### Objects -/

/-- The example given in the source: for each `d`, the full space `⊤ ⊆ ℝᵈ` is an object of
`Cart`. Taking `d = 2` gives the plane. -/
theorem exists_carrier_eq_top (d : ℕ) :
    ∃ X : CartesianSpace,
      (⟨X.dim, X.carrier⟩ : Σ m, Opens (EuclideanSpace ℝ (Fin m))) = ⟨d, ⊤⟩ :=
  ⟨⟨d, ⊤, nonempty_diffeomorph_top d⟩, rfl⟩

/-- A calculus criterion for objects of `Cart`: an open `O ⊆ ℝⁿ` carries an object if and only if
it is the image of a smooth `emb : ℝⁿ → ℝⁿ` that has a left inverse smooth on `O`. -/
theorem exists_carrier_eq_iff (d : ℕ) (O : Opens (EuclideanSpace ℝ (Fin d))) :
    (∃ X : CartesianSpace,
        (⟨X.dim, X.carrier⟩ : Σ m, Opens (EuclideanSpace ℝ (Fin m))) = ⟨d, O⟩) ↔
      ∃ emb ret : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ ∞ emb ∧ ContDiffOn ℝ ∞ ret O ∧ Set.range emb = O ∧
          ∀ y, ret (emb y) = y := by
  classical
  constructor
  · rintro ⟨⟨m, V, ⟨Φ⟩⟩, same⟩
    obtain ⟨rfl, same_carrier⟩ := Sigma.mk.inj_iff.1 same
    obtain rfl : V = O := eq_of_heq same_carrier
    -- extending `Φ` by zero does not change it on `V`
    have on_V : ∀ v : V,
        (if hv : (v : EuclideanSpace ℝ (Fin m)) ∈ V then Φ ⟨v, hv⟩ else 0) = Φ v :=
      fun v => dif_pos v.2
    refine ⟨fun y => (Φ.symm y : EuclideanSpace ℝ (Fin m)),
      fun v => if hv : v ∈ V then Φ ⟨v, hv⟩ else 0, ?_, ?_, ?_, ?_⟩
    · have incl : ContMDiff (𝓡 m) (𝓡 m) ∞ fun y : EuclideanSpace ℝ (Fin m) =>
          (Φ.symm y : EuclideanSpace ℝ (Fin m)) :=
        contMDiff_subtype_val.comp Φ.symm.contMDiff
      exact contMDiff_iff_contDiff.1 incl
    · intro v v_mem
      refine ContDiffAt.contDiffWithinAt ?_
      refine contMDiffAt_iff_contDiffAt.1 ?_
      refine (contMDiffAt_subtype_iff (U := V) (x := ⟨v, v_mem⟩)).1 ?_
      have restrict : (fun w : V =>
          if hw : (w : EuclideanSpace ℝ (Fin m)) ∈ V then Φ ⟨w, hw⟩ else 0) = Φ :=
        funext on_V
      rw [restrict]
      exact Φ.contMDiff _
    · refine Set.Subset.antisymm ?_ fun v v_mem => ?_
      · rintro _ ⟨y, rfl⟩
        exact (Φ.symm y).2
      · exact ⟨Φ ⟨v, v_mem⟩, congrArg Subtype.val (Φ.symm_apply_apply ⟨v, v_mem⟩)⟩
    · intro y
      exact (on_V (Φ.symm y)).trans (Φ.apply_symm_apply y)
  · rintro ⟨emb, ret, emb_smooth, ret_smooth, range_eq, ret_emb⟩
    have emb_mem : ∀ y, emb y ∈ O := by
      intro y
      have hit : emb y ∈ Set.range emb := ⟨y, rfl⟩
      rw [range_eq] at hit
      exact hit
    have emb_ret : ∀ v ∈ O, emb (ret v) = v := by
      intro v v_mem
      have hit : v ∈ Set.range emb := by
        rw [range_eq]
        exact v_mem
      obtain ⟨y, rfl⟩ := hit
      exact congrArg emb (ret_emb y)
    have model := nonempty_diffeomorph_of_contDiff O emb ret emb_smooth ret_smooth
      emb_mem ret_emb emb_ret
    exact ⟨⟨d, O, model⟩, rfl⟩

/-- Objects need not be all of `ℝⁿ`: any nonempty open box is one, such as the open unit square
in the plane. -/
theorem exists_carrier_eq_box {d : ℕ} (lo hi : Fin d → ℝ) (lo_lt_hi : ∀ j, lo j < hi j) :
    ∃ X : CartesianSpace,
      (⟨X.dim, X.carrier⟩ : Σ m, Opens (EuclideanSpace ℝ (Fin m))) =
        ⟨d, ⟨{v : EuclideanSpace ℝ (Fin d) | ∀ j, lo j < v j ∧ v j < hi j},
          isOpen_box lo hi⟩⟩ := by
  have model := nonempty_diffeomorph_box lo hi lo_lt_hi
  exact ⟨⟨d, _, model⟩, rfl⟩

/-- Every object has at least one point. -/
theorem nonempty_carrier (X : CartesianSpace) : Nonempty X.carrier := by
  obtain ⟨Φ⟩ := X.diffeomorphic
  exact ⟨Φ.symm 0⟩

/-- Every object is connected, as a subset of its ambient `ℝⁿ`. -/
theorem isConnected_carrier (X : CartesianSpace) :
    IsConnected (X.carrier : Set (EuclideanSpace ℝ (Fin X.dim))) := by
  obtain ⟨Φ⟩ := X.diffeomorphic
  have cont : Continuous fun y : EuclideanSpace ℝ (Fin X.dim) =>
      (Φ.symm y : EuclideanSpace ℝ (Fin X.dim)) :=
    continuous_subtype_val.comp Φ.symm.continuous
  have covers : Set.range (fun y : EuclideanSpace ℝ (Fin X.dim) =>
      (Φ.symm y : EuclideanSpace ℝ (Fin X.dim))) =
        (X.carrier : Set (EuclideanSpace ℝ (Fin X.dim))) := by
    refine Set.Subset.antisymm ?_ fun v v_mem => ?_
    · rintro _ ⟨y, rfl⟩
      exact (Φ.symm y).2
    · exact ⟨Φ ⟨v, v_mem⟩, congrArg Subtype.val (Φ.symm_apply_apply ⟨v, v_mem⟩)⟩
  rw [← covers]
  exact isConnected_range cont

/-- Some open subsets of `ℝⁿ` are not objects; removing the origin from the line gives one. -/
theorem not_exists_carrier_eq_punctured_line : ¬ ∃ X : CartesianSpace,
    (⟨X.dim, X.carrier⟩ : Σ m, Opens (EuclideanSpace ℝ (Fin m))) =
      ⟨1, ⟨{v : EuclideanSpace ℝ (Fin 1) | v 0 ≠ 0}, isOpen_ne_fun
        (contDiff_coord 0).continuous continuous_const⟩⟩ := by
  rintro ⟨⟨m, V, model⟩, same⟩
  obtain ⟨rfl, same_carrier⟩ := Sigma.mk.inj_iff.1 same
  obtain rfl := eq_of_heq same_carrier
  have conn := (isConnected_carrier ⟨1, _, model⟩).isPreconnected
  have left_neg : (-1 : ℝ) < 0 := by norm_num
  have right_pos : (0 : ℝ) < 1 := by norm_num
  have left_ne : (-1 : ℝ) ≠ 0 := left_neg.ne
  have right_ne : (1 : ℝ) ≠ 0 := right_pos.ne'
  -- a connected set containing `-1` and `1` would have to contain the origin
  obtain ⟨z, z_mem, z_zero⟩ := exists_coord_eq_zero conn 0
    (p := WithLp.toLp 2 fun _ => -1) (q := WithLp.toLp 2 fun _ => 1)
    left_ne right_ne left_neg right_pos
  exact z_mem z_zero

/-- Connectedness does not suffice: removing the origin from the plane leaves a connected open set
that is not an object, because it retracts onto the unit circle, which would then be
contractible. -/
theorem not_exists_carrier_eq_punctured_plane : IsConnected
      {v : EuclideanSpace ℝ (Fin 2) | v ≠ 0} ∧ ¬ ∃ X : CartesianSpace,
    (⟨X.dim, X.carrier⟩ : Σ m, Opens (EuclideanSpace ℝ (Fin m))) =
      ⟨2, ⟨{v : EuclideanSpace ℝ (Fin 2) | v ≠ 0}, isOpen_ne⟩⟩ := by
  have rank_gt : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    have rank_eq := Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin 2))
    rw [finrank_euclideanSpace_fin] at rank_eq
    rw [← rank_eq]
    norm_num
  refine ⟨(isPathConnected_compl_singleton_of_one_lt_rank rank_gt 0).isConnected, ?_⟩
  rintro ⟨⟨m, V, ⟨Φ⟩⟩, same⟩
  obtain ⟨rfl, same_carrier⟩ := Sigma.mk.inj_iff.1 same
  obtain rfl := eq_of_heq same_carrier
  let toPlane := Complex.orthonormalBasisOneI.repr
  have plane_ne : ∀ z : Circle, toPlane (z : ℂ) ≠ 0 := fun z =>
    (map_ne_zero_iff toPlane toPlane.injective).2 z.coe_ne_zero
  -- the circle, placed in the punctured plane and carried over to `ℝ²`
  let loop : C(Circle, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun z => Φ ⟨toPlane z, plane_ne z⟩, Φ.continuous.comp
      ((toPlane.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  -- the way back, as a nowhere vanishing complex function
  let back : EuclideanSpace ℝ (Fin 2) → ℂ := fun y =>
    toPlane.symm (Φ.symm y : EuclideanSpace ℝ (Fin 2))
  have back_ne : ∀ y, back y ≠ 0 := by
    intro y
    have off_origin : (Φ.symm y : EuclideanSpace ℝ (Fin 2)) ≠ 0 := (Φ.symm y).2
    exact (map_ne_zero_iff toPlane.symm toPlane.symm.injective).2 off_origin
  have incl_cont : Continuous fun y : EuclideanSpace ℝ (Fin 2) =>
      (Φ.symm y : EuclideanSpace ℝ (Fin 2)) :=
    continuous_subtype_val.comp Φ.symm.continuous
  have back_cont : Continuous back := toPlane.symm.continuous.comp incl_cont
  have back_loop : ∀ z : Circle, back (loop z) = (z : ℂ) := by
    intro z
    change toPlane.symm
      (Φ.symm (Φ ⟨toPlane z, plane_ne z⟩) : EuclideanSpace ℝ (Fin 2)) = (z : ℂ)
    simp
  have norm_back_ne : ∀ y, (‖back y‖ : ℂ) ≠ 0 := fun y =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (back_ne y))
  have unit_norm : ∀ y, ‖back y / (‖back y‖ : ℂ)‖ = 1 := by
    intro y
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (back_ne y))]
  let retract : C(EuclideanSpace ℝ (Fin 2), Circle) :=
    ⟨fun y => ⟨back y / (‖back y‖ : ℂ), mem_sphere_zero_iff_norm.2 (unit_norm y)⟩,
      (back_cont.div (Complex.continuous_ofReal.comp back_cont.norm)
        norm_back_ne).subtype_mk _⟩
  have retract_loop : retract.comp loop = ContinuousMap.id Circle := by
    ext z
    change back (loop z) / (‖back (loop z)‖ : ℂ) = (z : ℂ)
    rw [back_loop z, Circle.norm_coe, Complex.ofReal_one, div_one]
  have id_null : (ContinuousMap.id Circle).Nullhomotopic := by
    rw [← retract_loop]
    exact ((id_nullhomotopic _).comp_right retract).comp_left loop
  have contractible : ContractibleSpace Circle :=
    (contractible_iff_id_nullhomotopic _).2 id_null
  refine Circle.not_simplyConnectedSpace ?_
  infer_instance

/-! ### Morphisms -/

/-- The map underlying a morphism of `Cart` is smooth. -/
theorem contMDiff_hom {X Y : CartesianSpace} (φ : X ⟶ Y) :
    ContMDiff (𝓡 X.dim) (𝓡 Y.dim) ∞ φ :=
  φ.2

/-- A map between carriers underlies a morphism if and only if it is smooth. -/
theorem exists_hom_iff (X Y : CartesianSpace) (g : X.carrier → Y.carrier) :
    (∃ φ : X ⟶ Y, ⇑φ = g) ↔ ContMDiff (𝓡 X.dim) (𝓡 Y.dim) ∞ g := by
  refine ⟨?_, fun smooth => ⟨⟨g, smooth⟩, rfl⟩⟩
  rintro ⟨φ, rfl⟩
  exact contMDiff_hom φ

/-- Morphisms compose as maps do. -/
theorem comp_apply {X Y Z : CartesianSpace} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (x : X.carrier) :
    (φ ≫ ψ) x = ψ (φ x) := rfl

/-- Two morphisms with the same values are equal. -/
theorem hom_ext {X Y : CartesianSpace} (φ ψ : X ⟶ Y) (agree : ∀ x, φ x = ψ x) : φ = ψ :=
  ContMDiffMap.ext agree

/-- Continuity alone does not make a morphism: for `n ≥ 1`, the map of `ℝⁿ` that replaces every
coordinate by its absolute value is not one. -/
theorem not_exists_hom_abs (X : CartesianSpace) (full : X.carrier = ⊤) (j : Fin X.dim) :
    ¬ ∃ φ : X ⟶ X, ∀ v i, (φ v : EuclideanSpace ℝ (Fin X.dim)) i =
      |(v : EuclideanSpace ℝ (Fin X.dim)) i| := by
  rintro ⟨φ, φ_abs⟩
  have mem_all : ∀ v : EuclideanSpace ℝ (Fin X.dim), v ∈ X.carrier := by
    intro v
    rw [full]
    trivial
  -- restrict to the diagonal line
  let diag : ℝ → X.carrier := fun t => ⟨WithLp.toLp 2 fun _ => t, mem_all _⟩
  have line_smooth : ContDiff ℝ ∞ fun t : ℝ =>
      (WithLp.toLp 2 fun _ => t : EuclideanSpace ℝ (Fin X.dim)) :=
    contDiff_euclidean.2 fun _ => contDiff_id
  have diag_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 X.dim) ∞ diag :=
    (ContMDiff.subtypeVal_comp_iff X.carrier _).1 (contMDiff_iff_contDiff.2 line_smooth)
  have path_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 X.dim) ∞ fun t : ℝ =>
      (φ (diag t) : EuclideanSpace ℝ (Fin X.dim)) :=
    contMDiff_subtype_val.comp ((contMDiff_hom φ).comp diag_smooth)
  have coord_smooth : ContDiff ℝ ∞ fun t : ℝ =>
      (φ (diag t) : EuclideanSpace ℝ (Fin X.dim)) j :=
    (contDiff_coord j).comp (contMDiff_iff_contDiff.1 path_smooth)
  have is_abs : (fun t : ℝ => (φ (diag t) : EuclideanSpace ℝ (Fin X.dim)) j) = abs :=
    funext fun t => φ_abs (diag t) j
  rw [is_abs] at coord_smooth
  have abs_diff : Differentiable ℝ (abs : ℝ → ℝ) := by
    refine coord_smooth.differentiable ?_
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  exact not_differentiableAt_abs_zero (abs_diff 0)

/-! ### Inclusions, factorisations and the local description of covering sieves -/

/-- If an open `O` inside a cartesian space `X` is diffeomorphic to `ℝⁿ`, then it is itself an
object, and including it in `X` gives a morphism of `Cart` that is an open embedding and a local
diffeomorphism. -/
theorem exists_inclusion (X : CartesianSpace) (O : Opens (EuclideanSpace ℝ (Fin X.dim)))
    (sub : O ≤ X.carrier) (model : Nonempty
      (Diffeomorph (𝓡 X.dim) (𝓡 X.dim) O (EuclideanSpace ℝ (Fin X.dim)) ∞)) :
    ∃ ι : (⟨X.dim, O, model⟩ : CartesianSpace) ⟶ X,
      (∀ w, (ι w : EuclideanSpace ℝ (Fin X.dim)) = w) ∧
        IsOpenEmbedding ι ∧ IsLocalDiffeomorph (𝓡 X.dim) (𝓡 X.dim) ∞ ι := by
  classical
  let ι : (⟨X.dim, O, model⟩ : CartesianSpace) ⟶ X :=
    ⟨fun w => ⟨w.1, sub w.2⟩,
      (ContMDiff.subtypeVal_comp_iff X.carrier _).1 contMDiff_subtype_val⟩
  have part_open : IsOpen {u : X.carrier | (u : EuclideanSpace ℝ (Fin X.dim)) ∈ O} :=
    O.isOpen.preimage continuous_subtype_val
  refine ⟨ι, fun _ => rfl,
    (IsOpenEmbedding.of_comp_iff _ X.carrier.isOpenEmbedding').1 O.isOpenEmbedding',
    fun base => ?_⟩
  -- the inverse on `O`, extended by a constant to the rest of `X`
  let ret : X.carrier → O := fun u =>
    if h : (u : EuclideanSpace ℝ (Fin X.dim)) ∈ O then ⟨u, h⟩ else base
  have ret_eq : ∀ (u : X.carrier) (u_mem : (u : EuclideanSpace ℝ (Fin X.dim)) ∈ O),
      ret u = ⟨u, u_mem⟩ :=
    fun u u_mem => dif_pos u_mem
  have ret_smooth : ContMDiffOn (𝓡 X.dim) (𝓡 X.dim) ∞ ret
      {u : X.carrier | (u : EuclideanSpace ℝ (Fin X.dim)) ∈ O} := by
    intro u u_mem
    have agree : (fun z : X.carrier => (ret z : EuclideanSpace ℝ (Fin X.dim))) =ᶠ[𝓝 u]
        fun z : X.carrier => (z : EuclideanSpace ℝ (Fin X.dim)) := by
      filter_upwards [part_open.mem_nhds u_mem] with z z_mem
      have val_eq := congrArg Subtype.val (ret_eq z z_mem)
      exact val_eq
    have composite : ContMDiffAt (𝓡 X.dim) (𝓡 X.dim) ∞
        (fun z : X.carrier => (ret z : EuclideanSpace ℝ (Fin X.dim))) u :=
      contMDiff_subtype_val.contMDiffAt.congr_of_eventuallyEq agree
    have at_u : ContMDiffAt (𝓡 X.dim) (𝓡 X.dim) ∞ ret u := by
      rw [← ContMDiffAt.subtypeVal_comp_iff]; exact composite
    exact at_u.contMDiffWithinAt
  exact ⟨{ toFun := ι, invFun := ret, source := Set.univ,
           target := {u : X.carrier | (u : EuclideanSpace ℝ (Fin X.dim)) ∈ O},
           map_source' := fun w _ => w.2,
           map_target' := fun u _ => Set.mem_univ (ret u),
           left_inv' := fun w _ => ret_eq (ι w) w.2,
           right_inv' := fun u u_mem => by
             have val_eq := congrArg Subtype.val (ret_eq u u_mem)
             exact Subtype.ext val_eq
           open_source := isOpen_univ, open_target := part_open,
           contMDiffOn_toFun := (contMDiff_hom ι).contMDiffOn,
           contMDiffOn_invFun := ret_smooth }, Set.mem_univ _, fun _ _ => rfl⟩

/-- Let `ι` be an open embedding and a local diffeomorphism. Any morphism with image inside the
image of `ι` lifts through `ι`. -/
theorem exists_comp_eq {X Y Z : CartesianSpace} (ι : Y ⟶ X) (ι_emb : IsOpenEmbedding ι)
    (ι_loc : IsLocalDiffeomorph (𝓡 Y.dim) (𝓡 X.dim) ∞ ι) (g : Z ⟶ X)
    (g_sub : Set.range g ⊆ Set.range ι) :
    ∃ φ : Z ⟶ Y, φ ≫ ι = g := by
  choose lift lift_eq using fun z => g_sub (Set.mem_range_self z)
  refine ⟨⟨lift, fun z => ?_⟩, hom_ext _ _ lift_eq⟩
  have loc := ι_loc (lift z)
  have source_nhds : loc.localInverse.source ∈ 𝓝 (g z) := by
    refine loc.localInverse_open_source.mem_nhds ?_
    rw [← lift_eq z]
    exact loc.localInverse_mem_source
  have g_cont : ContinuousAt g z := (contMDiff_hom g).continuous.continuousAt
  have near : g ⁻¹' loc.localInverse.source ∈ 𝓝 z := g_cont.preimage_mem_nhds source_nhds
  have inv_smooth := loc.localInverse_contMDiffAt
  rw [lift_eq z] at inv_smooth
  -- near `z` the lift is `g` followed by a local inverse of `ι`
  refine (inv_smooth.comp z (contMDiff_hom g).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [near] with y y_near
  apply ι_emb.injective
  rw [lift_eq y]
  exact (loc.localInverse_right_inv y_near).symm

/-- A nonempty open box contained in `X` is the image of an object of `Cart` under an inclusion
into `X`. -/
theorem exists_box_inclusion (X : CartesianSpace) (lo hi : Fin X.dim → ℝ)
    (lo_lt_hi : ∀ j, lo j < hi j)
    (box_sub : {v : EuclideanSpace ℝ (Fin X.dim) | ∀ j, lo j < v j ∧ v j < hi j} ⊆
      X.carrier) :
    ∃ (Y : CartesianSpace) (ι : Y ⟶ X)
      (_ : Nonempty (Diffeomorph (𝓡 Y.dim) (𝓡 X.dim)
        Y.carrier (EuclideanSpace ℝ (Fin X.dim)) ∞)),
      IsOpenEmbedding ι ∧ IsLocalDiffeomorph (𝓡 Y.dim) (𝓡 X.dim) ∞ ι ∧
        Set.range ι = {u : X.carrier | ∀ j,
          lo j < (u : EuclideanSpace ℝ (Fin X.dim)) j ∧
            (u : EuclideanSpace ℝ (Fin X.dim)) j < hi j} := by
  have model := nonempty_diffeomorph_box lo hi lo_lt_hi
  obtain ⟨ι, ι_val, ι_emb, ι_loc⟩ := exists_inclusion X ⟨_, isOpen_box lo hi⟩ box_sub model
  refine ⟨_, ι, model, ι_emb, ι_loc, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨w, rfl⟩
    intro j
    rw [ι_val w]
    exact w.2 j
  · intro u u_mem
    exact ⟨⟨u, u_mem⟩, Subtype.ext (ι_val _)⟩

/-- Covering sieves are local: around each point of `X` there is an open box contained in `X` for
which the covering sieve contains all morphisms to `X` with values in the box. -/
theorem exists_box_of_mem_grothendieckTopology {X : CartesianSpace} {S : Sieve X}
    (covering : S ∈ grothendieckTopology X) (x : X.carrier) :
    ∃ lo hi : Fin X.dim → ℝ,
      (∀ j, lo j < (x : EuclideanSpace ℝ (Fin X.dim)) j ∧
        (x : EuclideanSpace ℝ (Fin X.dim)) j < hi j) ∧
      {v : EuclideanSpace ℝ (Fin X.dim) | ∀ j, lo j < v j ∧ v j < hi j} ⊆ X.carrier ∧
      ∀ ⦃Y : CartesianSpace⦄ (g : Y ⟶ X),
        (∀ y j, lo j < (g y : EuclideanSpace ℝ (Fin X.dim)) j ∧
          (g y : EuclideanSpace ℝ (Fin X.dim)) j < hi j) → S g := by
  have saturated : goodOpenCover.Saturate X S := covering
  clear covering
  induction saturated with
  | of A R R_good =>
    -- a box inside the image of a member of the cover
    obtain ⟨members, jointly, -⟩ := R_good
    obtain ⟨B, f, f_mem, x_hit⟩ := jointly x
    have f_good := members f f_mem
    have image_open :
        IsOpen (Subtype.val '' Set.range f : Set (EuclideanSpace ℝ (Fin A.dim))) :=
      A.carrier.isOpenEmbedding'.isOpenMap _ f_good.1.isOpen_range
    obtain ⟨lo, hi, x_box, box_sub⟩ :=
      exists_box_subset image_open (Set.mem_image_of_mem _ x_hit)
    refine ⟨lo, hi, x_box, fun v v_box => ?_, fun C g g_box => ?_⟩
    · obtain ⟨u, -, rfl⟩ := box_sub v_box
      exact u.2
    · have g_sub : Set.range g ⊆ Set.range f := by
        rintro _ ⟨c, rfl⟩
        obtain ⟨u, u_hit, val_eq⟩ := box_sub (g_box c)
        have u_eq : u = g c := Subtype.ext val_eq
        rw [← u_eq]
        exact u_hit
      obtain ⟨φ, factor⟩ := exists_comp_eq f f_good.1 f_good.2 g g_sub
      exact ⟨B, φ, f, f_mem, factor⟩
  | top A =>
    obtain ⟨lo, hi, x_box, box_sub⟩ := exists_box_subset A.carrier.isOpen x.2
    exact ⟨lo, hi, x_box, box_sub, fun _ _ _ => trivial⟩
  | pullback A T _ B f ih =>
    -- a box inside the preimage of a box around `f x`
    obtain ⟨lo, hi, fx_box, -, T_box⟩ := ih (f x)
    have pre_open : IsOpen (Subtype.val '' (f ⁻¹' {u : A.carrier | ∀ j,
        lo j < (u : EuclideanSpace ℝ (Fin A.dim)) j ∧
          (u : EuclideanSpace ℝ (Fin A.dim)) j < hi j}) :
        Set (EuclideanSpace ℝ (Fin B.dim))) :=
      B.carrier.isOpenEmbedding'.isOpenMap _
        (((isOpen_box lo hi).preimage continuous_subtype_val).preimage
          (contMDiff_hom f).continuous)
    obtain ⟨lo', hi', x_box, box_sub⟩ :=
      exists_box_subset pre_open (Set.mem_image_of_mem _ fx_box)
    refine ⟨lo', hi', x_box, fun v v_box => ?_, fun C g g_box => T_box (g ≫ f) fun c => ?_⟩
    · obtain ⟨b, -, rfl⟩ := box_sub v_box
      exact b.2
    · obtain ⟨b, b_mem, val_eq⟩ := box_sub (g_box c)
      have b_eq : b = g c := Subtype.ext val_eq
      rw [b_eq] at b_mem
      exact b_mem
  | transitive A T R _ _ ih_first ih_second =>
    -- a box for the first sieve is an object, over which the second sieve is covering
    obtain ⟨lo, hi, x_box, box_sub, T_box⟩ := ih_first x
    have model := nonempty_diffeomorph_box lo hi fun j => (x_box j).1.trans (x_box j).2
    obtain ⟨ι, ι_val, ι_emb, ι_loc⟩ :=
      exists_inclusion A ⟨_, isOpen_box lo hi⟩ box_sub model
    obtain ⟨lo', hi', x_box', box_sub', R_box⟩ :=
      ih_second (T_box ι fun w => by rw [ι_val w]; exact w.2) ⟨x, x_box⟩
    refine ⟨lo', hi', x_box', fun v v_box => box_sub (box_sub' v_box), fun C g g_box => ?_⟩
    have g_sub : Set.range g ⊆ Set.range ι := by
      rintro _ ⟨c, rfl⟩
      exact ⟨⟨g c, box_sub' (g_box c)⟩, Subtype.ext (ι_val _)⟩
    obtain ⟨φ, factor⟩ := exists_comp_eq ι ι_emb ι_loc g g_sub
    have φ_val : ∀ c, (φ c : EuclideanSpace ℝ (Fin A.dim)) = g c := fun c => by
      rw [← factor, ← ι_val (φ c)]
      rfl
    have in_R := R_box φ fun c => by rw [φ_val c]; exact g_box c
    rwa [Sieve.pullback_apply, factor] at in_R

/-- Suppose a sieve on `X` contains, around each point, every morphism landing in some small open
box. Then those of its members that are open embeddings and local diffeomorphisms with image an
open box inside `X` constitute a good open cover. -/
theorem boxes_mem_goodOpenCover (X : CartesianSpace) (T : Sieve X)
    (local_box : ∀ x : X.carrier, ∃ lo hi : Fin X.dim → ℝ,
      (∀ j, lo j < (x : EuclideanSpace ℝ (Fin X.dim)) j ∧
        (x : EuclideanSpace ℝ (Fin X.dim)) j < hi j) ∧
      {v : EuclideanSpace ℝ (Fin X.dim) | ∀ j, lo j < v j ∧ v j < hi j} ⊆ X.carrier ∧
      ∀ ⦃Y : CartesianSpace⦄ (g : Y ⟶ X),
        (∀ y j, lo j < (g y : EuclideanSpace ℝ (Fin X.dim)) j ∧
          (g y : EuclideanSpace ℝ (Fin X.dim)) j < hi j) → T g) :
    (fun Y => {φ : Y ⟶ X | T φ ∧ IsOpenEmbedding φ ∧
      IsLocalDiffeomorph (𝓡 Y.dim) (𝓡 X.dim) ∞ φ ∧
      ∃ lo hi : Fin X.dim → ℝ,
        {v : EuclideanSpace ℝ (Fin X.dim) | ∀ j, lo j < v j ∧ v j < hi j} ⊆ X.carrier ∧
        Set.range φ = {u : X.carrier | ∀ j,
          lo j < (u : EuclideanSpace ℝ (Fin X.dim)) j ∧
            (u : EuclideanSpace ℝ (Fin X.dim)) j < hi j}} : Presieve X) ∈ goodOpenCover X := by
  refine ⟨fun _ _ mem => ⟨mem.2.1, mem.2.2.1⟩, fun x => ?_, fun m Y φ mem => ?_⟩
  · -- the box around `x` supplied by the hypothesis is itself a member
    obtain ⟨lo, hi, x_box, box_sub, all_in⟩ := local_box x
    obtain ⟨B, ι, -, ι_emb, ι_loc, ι_range⟩ :=
      exists_box_inclusion X lo hi (fun j => (x_box j).1.trans (x_box j).2) box_sub
    have ι_box : ∀ w j, lo j < (ι w : EuclideanSpace ℝ (Fin X.dim)) j ∧
        (ι w : EuclideanSpace ℝ (Fin X.dim)) j < hi j :=
      fun w => (Set.ext_iff.1 ι_range (ι w)).1 (Set.mem_range_self w)
    exact ⟨B, ι, ⟨all_in ι ι_box, ι_emb, ι_loc, lo, hi, box_sub, ι_range⟩,
      (Set.ext_iff.1 ι_range x).2 x_box⟩
  · -- a finite intersection of boxes is a box, unless it is empty
    choose lo hi box_sub range_eq using fun i => (mem i).2.2.2
    rcases (⋂ i, Set.range (φ i)).eq_empty_or_nonempty with no_meet | ⟨u₀, u₀_mem⟩
    · exact Or.inl no_meet
    obtain ⟨lo', hi', boxes_eq⟩ := iInter_box lo hi
    have inter_eq : (⋂ i, Set.range (φ i)) =
        {u : X.carrier | ∀ j, lo' j < (u : EuclideanSpace ℝ (Fin X.dim)) j ∧
          (u : EuclideanSpace ℝ (Fin X.dim)) j < hi' j} := by
      ext u
      have in_boxes : ((u : EuclideanSpace ℝ (Fin X.dim)) ∈
          ⋂ i, {v : EuclideanSpace ℝ (Fin X.dim) | ∀ j, lo i j < v j ∧ v j < hi i j}) ↔
            ∀ i, u ∈ Set.range (φ i) := by
        rw [Set.mem_iInter]
        exact forall_congr' fun i => (Set.ext_iff.1 (range_eq i) u).symm
      exact Set.mem_iInter.trans (in_boxes.symm.trans (Set.ext_iff.1 boxes_eq u.1))
    have small : {v : EuclideanSpace ℝ (Fin X.dim) | ∀ j, lo' j < v j ∧ v j < hi' j} ⊆
        X.carrier := fun v v_mem =>
      box_sub 0 (Set.mem_iInter.1 ((Set.ext_iff.1 boxes_eq v).2 v_mem) 0)
    have u₀_box := (Set.ext_iff.1 inter_eq u₀).1 u₀_mem
    obtain ⟨B, ι, ⟨Ψ⟩, ι_emb, ι_loc, ι_range⟩ :=
      exists_box_inclusion X lo' hi' (fun j => lt_trans (u₀_box j).1 (u₀_box j).2) small
    have onto : Function.Surjective ⇑Ψ.symm := fun w => ⟨Ψ w, Ψ.symm_apply_apply w⟩
    refine Or.inr ⟨ι ∘ Ψ.symm, ι_emb.comp Ψ.symm.toHomeomorph.isOpenEmbedding,
      fun y => IsLocalDiffeomorphAt.comp (hf := Ψ.symm.isLocalDiffeomorph y)
        (hg := ι_loc (Ψ.symm y)), ?_⟩
    exact (onto.range_comp ⇑ι).trans (ι_range.trans inter_eq.symm)

/-! ### Good open covers -/

/-- Every cartesian space `X` is covered, in the good sense, by itself alone. -/
theorem singleton_id_mem_goodOpenCover (X : CartesianSpace) :
    Presieve.singleton (𝟙 X) ∈ goodOpenCover X := by
  have members : ∀ ⦃Y : CartesianSpace⦄ (φ : Y ⟶ X), Presieve.singleton (𝟙 X) φ →
      (IsOpenEmbedding φ ∧ IsLocalDiffeomorph (𝓡 Y.dim) (𝓡 X.dim) ∞ φ) ∧
        Set.range φ = Set.univ := by
    rintro Y φ ⟨⟩
    refine ⟨⟨IsOpenEmbedding.id, (Diffeomorph.refl _ _ _).isLocalDiffeomorph⟩, ?_⟩
    exact Set.range_eq_univ.2 fun x => ⟨x, rfl⟩
  obtain ⟨Ψ⟩ := X.diffeomorphic
  have onto : Function.Surjective ⇑Ψ.symm := fun w => ⟨Ψ w, Ψ.symm_apply_apply w⟩
  refine ⟨fun _ φ φ_mem => (members φ φ_mem).1,
    fun x => ⟨X, 𝟙 X, Presieve.singleton.mk, x, rfl⟩, fun _ _ φ φ_mem => Or.inr ?_⟩
  have whole := Set.iInter_eq_univ.2 fun i => (members (φ i) (φ_mem i)).2
  exact ⟨Ψ.symm, Ψ.symm.toHomeomorph.isOpenEmbedding, Ψ.symm.isLocalDiffeomorph,
    onto.range_eq.trans whole.symm⟩

/-- A cartesian space has a point, so the family without members does not cover it. -/
theorem bot_not_mem_goodOpenCover (X : CartesianSpace) :
    (⊥ : Presieve X) ∉ goodOpenCover X := by
  rintro ⟨-, jointly, -⟩
  obtain ⟨x⟩ := nonempty_carrier X
  obtain ⟨_, _, impossible, -⟩ := jointly x
  exact impossible

/-- Any two members of a good open cover meet in the empty set or in a copy of `ℝⁿ`. -/
theorem inter_range_of_mem_goodOpenCover {X : CartesianSpace} {C : Presieve X}
    (good : C ∈ goodOpenCover X) {Y Z : CartesianSpace} (φ : Y ⟶ X) (ψ : Z ⟶ X)
    (φ_mem : C φ) (ψ_mem : C ψ) :
    Set.range φ ∩ Set.range ψ = ∅ ∨
      ∃ e : EuclideanSpace ℝ (Fin X.dim) → X.carrier, IsOpenEmbedding e ∧
        IsLocalDiffeomorph (𝓡 X.dim) (𝓡 X.dim) ∞ e ∧
          Set.range e = Set.range φ ∩ Set.range ψ := by
  let objs : Fin 2 → CartesianSpace :=
    Fin.cases (motive := fun _ => CartesianSpace) Y fun _ => Z
  let arrows : ∀ i, objs i ⟶ X := Fin.cases (motive := fun i => objs i ⟶ X) φ fun _ => ψ
  have pair_eq : (⋂ i, Set.range (arrows i)) = Set.range φ ∩ Set.range ψ :=
    Set.ext fun u =>
      ⟨fun hit => ⟨Set.mem_iInter.1 hit 0, Set.mem_iInter.1 hit 1⟩,
        fun hit => Set.mem_iInter.2 (Fin.forall_fin_two.2 ⟨hit.1, hit.2⟩)⟩
  have dichotomy := good.2.2 1 objs arrows
    (Fin.cases (motive := fun i => C (arrows i)) φ_mem fun _ => ψ_mem)
  rwa [pair_eq] at dichotomy

/-- A family one of whose members fails to be injective is never a good open cover, since members
are required to be embeddings. -/
theorem not_mem_goodOpenCover_of_not_injective {X Y : CartesianSpace} (φ : Y ⟶ X)
    (C : Presieve X) (φ_mem : C φ) (not_inj : ¬ Function.Injective φ) :
    C ∉ goodOpenCover X :=
  fun good => not_inj (good.1 φ φ_mem).1.injective

/-- Empty intersections do occur in good open covers, as the source permits: there, a finite
intersection need only be a copy of `ℝᵐ` up to diffeomorphism when it has a point. Here the plane
is covered by its open boxes, and some pairs of these are disjoint. -/
theorem exists_mem_goodOpenCover_disjoint : ∃ (X : CartesianSpace) (C : Presieve X),
    C ∈ goodOpenCover X ∧ ∃ (Y Z : CartesianSpace) (φ : Y ⟶ X) (ψ : Z ⟶ X),
      C φ ∧ C ψ ∧ Disjoint (Set.range φ) (Set.range ψ) := by
  let plane : CartesianSpace := ⟨2, ⊤, nonempty_diffeomorph_top 2⟩
  have sub_plane : ∀ lo hi : Fin 2 → ℝ,
      {v : EuclideanSpace ℝ (Fin 2) | ∀ j, lo j < v j ∧ v j < hi j} ⊆ plane.carrier :=
    fun _ _ _ _ => trivial
  have covered := boxes_mem_goodOpenCover plane ⊤ fun x =>
    exists_box_of_mem_grothendieckTopology (grothendieckTopology.top_mem plane) x
  -- the boxes `(0, 1)²` and `(2, 3)²`
  obtain ⟨A, ι, -, ι_emb, ι_loc, ι_range⟩ := exists_box_inclusion plane
    (fun _ => 0) (fun _ => 1) (fun _ => zero_lt_one) (sub_plane _ _)
  obtain ⟨B, κ, -, κ_emb, κ_loc, κ_range⟩ := exists_box_inclusion plane
    (fun _ => 2) (fun _ => 3) (fun _ => by norm_num) (sub_plane _ _)
  refine ⟨plane, _, covered, A, B, ι, κ,
    ⟨trivial, ι_emb, ι_loc, _, _, sub_plane _ _, ι_range⟩,
    ⟨trivial, κ_emb, κ_loc, _, _, sub_plane _ _, κ_range⟩, ?_⟩
  rw [ι_range, κ_range, Set.disjoint_left]
  intro u in_first in_second
  have below := (in_first 0).2
  have above := (in_second 0).1
  linarith

/-- The inequality `c·y < x² - 1` defines an open region of the plane, bounded by a parabola. -/
theorem isOpen_parabola (c : ℝ) :
    IsOpen {v : EuclideanSpace ℝ (Fin 2) | c * v 1 < v 0 ^ 2 - 1} := by
  have cont : ∀ j : Fin 2, Continuous fun v : EuclideanSpace ℝ (Fin 2) => v j :=
    fun j => (contDiff_coord j).continuous
  exact isOpen_lt (continuous_const.mul (cont 1)) (((cont 0).pow 2).sub continuous_const)

/-- For `c = 1` the region lies below the parabola `y = x² - 1`, for `c = -1` it lies above the
parabola `y = 1 - x²`; in both cases it is diffeomorphic to the plane. -/
theorem nonempty_diffeomorph_parabola (c : ℝ) (c_sq : c * c = 1) :
    Nonempty (Diffeomorph (𝓡 2) (𝓡 2) (⟨{v : EuclideanSpace ℝ (Fin 2) |
        c * v 1 < v 0 ^ 2 - 1}, isOpen_parabola c⟩ : Opens (EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace ℝ (Fin 2)) ∞) := by
  have coord : ∀ j : Fin 2, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v j :=
    fun j => contDiff_coord j
  have cancel : ∀ t : ℝ, c * (c * t) = t := fun t => by rw [← mul_assoc, c_sq, one_mul]
  have gap_pos : ∀ v : EuclideanSpace ℝ (Fin 2), c * v 1 < v 0 ^ 2 - 1 →
      0 < v 0 ^ 2 - 1 - c * v 1 := fun _ lt => sub_pos.2 lt
  have quad : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 ^ 2 - 1 :=
    ((coord 0).pow 2).sub contDiff_const
  have emb_snd : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      c * (w 0 ^ 2 - 1 - Real.exp (w 1)) :=
    contDiff_const.mul (quad.sub (Real.contDiff_exp.comp (coord 1)))
  have gap : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 ^ 2 - 1 - c * v 1 :=
    quad.sub (contDiff_const.mul (coord 1))
  refine nonempty_diffeomorph_of_contDiff _
    (fun w => WithLp.toLp 2 ![w 0, c * (w 0 ^ 2 - 1 - Real.exp (w 1))])
    (fun v => WithLp.toLp 2 ![v 0, Real.log (v 0 ^ 2 - 1 - c * v 1)])
    (contDiff_euclidean.2 fun j => ?_) (contDiffOn_euclidean.2 fun j => ?_)
    (fun w => ?_) (fun w => ?_) (fun v v_mem => ?_)
  · fin_cases j
    · exact coord 0
    · exact emb_snd
  · fin_cases j
    · exact (coord 0).contDiffOn
    · exact ContDiffOn.log gap.contDiffOn fun v v_mem => (gap_pos v v_mem).ne'
  · change c * (c * (w 0 ^ 2 - 1 - Real.exp (w 1))) < w 0 ^ 2 - 1
    rw [cancel]
    exact sub_lt_self _ (Real.exp_pos (w 1))
  · ext j
    fin_cases j
    · rfl
    · change Real.log (w 0 ^ 2 - 1 - c * (c * (w 0 ^ 2 - 1 - Real.exp (w 1)))) = w 1
      rw [cancel, sub_sub_cancel]
      exact Real.log_exp _
  · ext j
    fin_cases j
    · rfl
    · change c * (v 0 ^ 2 - 1 - Real.exp (Real.log (v 0 ^ 2 - 1 - c * v 1))) = v 1
      rw [Real.exp_log (gap_pos v v_mem), sub_sub_cancel]
      exact cancel _

/-- Convexity is not required of an object: the region below a parabola is a counterexample. -/
theorem exists_carrier_not_convex : ∃ X : CartesianSpace,
    ¬ Convex ℝ (X.carrier : Set (EuclideanSpace ℝ (Fin X.dim))) := by
  refine ⟨⟨2, _, nonempty_diffeomorph_parabola 1 (one_mul 1)⟩, fun convex => ?_⟩
  -- `(-2, 0)` and `(2, 0)` lie in the region, their midpoint does not
  have left_mem : (1 : ℝ) * 0 < (-2) ^ 2 - 1 := by norm_num
  have right_mem : (1 : ℝ) * 0 < 2 ^ 2 - 1 := by norm_num
  have half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have center := convex (x := WithLp.toLp 2 ![-2, 0]) left_mem
    (y := WithLp.toLp 2 ![2, 0]) right_mem half_nonneg half_nonneg (add_halves 1)
  simp at center
  norm_num at center

/-- Not every open cover by cartesian spaces is good. Take all open subsets of the plane that are
diffeomorphic to the plane: among them are the region below the parabola `y = x² - 1` and the
region above the parabola `y = 1 - x²`, whose intersection has two components. -/
theorem exists_openCover_not_mem_goodOpenCover : ∃ (X : CartesianSpace) (C : Presieve X),
    (∀ ⦃Y : CartesianSpace⦄ (φ : Y ⟶ X), C φ →
      IsOpenEmbedding φ ∧ IsLocalDiffeomorph (𝓡 Y.dim) (𝓡 X.dim) ∞ φ) ∧
    (∀ x : X.carrier, ∃ (Y : CartesianSpace) (φ : Y ⟶ X), C φ ∧ x ∈ Set.range φ) ∧
    C ∉ goodOpenCover X := by
  let plane : CartesianSpace := ⟨2, ⊤, nonempty_diffeomorph_top 2⟩
  refine ⟨plane,
    fun Y => {φ | IsOpenEmbedding φ ∧ IsLocalDiffeomorph (𝓡 Y.dim) (𝓡 2) ∞ φ},
    fun _ _ φ_mem => φ_mem,
    fun x => ⟨plane, 𝟙 plane, ⟨IsOpenEmbedding.id,
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph⟩, x, rfl⟩,
    fun good => ?_⟩
  have lower_model := nonempty_diffeomorph_parabola 1 (one_mul 1)
  have upper_model := nonempty_diffeomorph_parabola (-1) (by norm_num)
  obtain ⟨ι, ι_val, ι_emb, ι_loc⟩ :=
    exists_inclusion plane ⟨_, isOpen_parabola 1⟩ le_top lower_model
  obtain ⟨κ, κ_val, κ_emb, κ_loc⟩ :=
    exists_inclusion plane ⟨_, isOpen_parabola (-1)⟩ le_top upper_model
  -- the inequalities satisfied by the points of the two regions
  have lower : ∀ z : plane.carrier, z ∈ Set.range ι →
      (1 : ℝ) * (z : EuclideanSpace ℝ (Fin 2)) 1 <
        (z : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 - 1 := by
    rintro _ ⟨w, rfl⟩
    rw [ι_val w]
    exact w.2
  have upper : ∀ z : plane.carrier, z ∈ Set.range κ →
      (-1 : ℝ) * (z : EuclideanSpace ℝ (Fin 2)) 1 <
        (z : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 - 1 := by
    rintro _ ⟨w, rfl⟩
    rw [κ_val w]
    exact w.2
  -- points of the horizontal axis far from the origin lie in both
  have axis : ∀ t : ℝ, 1 < t ^ 2 →
      (⟨WithLp.toLp 2 ![t, 0], trivial⟩ : plane.carrier) ∈ Set.range ι ∩ Set.range κ := by
    intro t t_far
    have in_lower : (1 : ℝ) * 0 < t ^ 2 - 1 := by linarith
    have in_upper : (-1 : ℝ) * 0 < t ^ 2 - 1 := by linarith
    exact ⟨⟨⟨WithLp.toLp 2 ![t, 0], in_lower⟩, Subtype.ext (ι_val _)⟩,
      ⟨⟨WithLp.toLp 2 ![t, 0], in_upper⟩, Subtype.ext (κ_val _)⟩⟩
  rcases inter_range_of_mem_goodOpenCover good ι κ ⟨ι_emb, ι_loc⟩ ⟨κ_emb, κ_loc⟩ with
    no_meet | ⟨e, e_emb, -, e_range⟩
  · have hit := axis 2 (by norm_num)
    rw [no_meet] at hit
    exact hit
  · have connected : IsPreconnected
        (Subtype.val '' (Set.range ι ∩ Set.range κ) : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← e_range]
      have e_conn := isPreconnected_range e_emb.continuous
      exact e_conn.image _ continuous_subtype_val.continuousOn
    have left_neg : (-2 : ℝ) < 0 := by norm_num
    have right_pos : (0 : ℝ) < 2 := by norm_num
    -- so the intersection would have to cross the vertical axis
    obtain ⟨_, ⟨z, ⟨z_lower, z_upper⟩, rfl⟩, z_axis⟩ := exists_coord_eq_zero connected 0
      (Set.mem_image_of_mem _ (axis (-2) (by norm_num)))
      (Set.mem_image_of_mem _ (axis 2 (by norm_num))) left_neg right_pos
    have from_lower := lower z z_lower
    have from_upper := upper z z_upper
    rw [z_axis] at from_lower from_upper
    linarith

/-! ### Goodness concerns all finite intersections -/

/-- The smooth function `t ↦ 4t² / (4t² + 1)`, used as a step. Its values lie in `[0, 1)`; it is
below the diagonal at `1/4` and at `3/4`, and from `1/2` on it is at least `1/2`. -/
noncomputable def step (t : ℝ) : ℝ :=
  4 * t ^ 2 / (4 * t ^ 2 + 1)

/-- Smoothness of the step function. -/
theorem contDiff_step : ContDiff ℝ ∞ step :=
  have numer : ContDiff ℝ ∞ fun t : ℝ => 4 * t ^ 2 := contDiff_const.mul (contDiff_id.pow 2)
  have denom : ContDiff ℝ ∞ fun t : ℝ => 4 * t ^ 2 + 1 := numer.add contDiff_const
  have denom_ne : ∀ t : ℝ, 4 * t ^ 2 + 1 ≠ 0 := fun t => by positivity
  numer.div denom denom_ne

/-- The step function is nowhere negative. -/
theorem step_nonneg (t : ℝ) : 0 ≤ step t := by
  unfold step
  positivity

/-- The step function stays strictly below `1`. -/
theorem step_lt_one (t : ℝ) : step t < 1 := by
  have denom_pos : 0 < 4 * t ^ 2 + 1 := by positivity
  unfold step
  rw [div_lt_one denom_pos]
  linarith

/-- From `1/2` on, the step function has values at least `1/2`. -/
theorem half_le_step {t : ℝ} (t_ge : 1 / 2 ≤ t) : 1 / 2 ≤ step t := by
  have sq_ge : 1 / 4 ≤ t ^ 2 := by nlinarith
  have denom_pos : 0 < 4 * t ^ 2 + 1 := by positivity
  unfold step
  rw [le_div_iff₀ denom_pos]
  linarith

/-- To check a property for all three coordinates, one may start at any coordinate `k` and check
it there and at its two cyclic successors. -/
theorem forall_fin_three_of_add (k : Fin 3) {P : Fin 3 → Prop} (at_k : P k)
    (at_next : P (k + 1)) (at_last : P (k + 2)) (j : Fin 3) : P j := by
  have cyclic : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
  obtain rfl | rfl | rfl := cyclic k j
  exacts [at_k, at_next, at_last]

/-- For continuous `f` and `g`, the points of the open unit cube of `ℝ³` whose consecutive
coordinates satisfy `f(x_k) < x_{k+1}` and `g(x_{k+1}) < x_{k+2}` form an open set. -/
theorem isOpen_stair (f g : ℝ → ℝ) (f_cont : Continuous f) (g_cont : Continuous g)
    (k : Fin 3) :
    IsOpen {v : EuclideanSpace ℝ (Fin 3) | (∀ j, 0 < v j ∧ v j < 1) ∧
      f (v k) < v (k + 1) ∧ g (v (k + 1)) < v (k + 2)} := by
  have cont : ∀ j : Fin 3, Continuous fun v : EuclideanSpace ℝ (Fin 3) => v j :=
    fun j => (contDiff_coord j).continuous
  have first_open := isOpen_lt (f_cont.comp (cont k)) (cont (k + 1))
  have second_open := isOpen_lt (g_cont.comp (cont (k + 1))) (cont (k + 2))
  exact (isOpen_box (fun _ => 0) (fun _ => 1)).inter (first_open.inter second_open)

/-- The open unit cube of `ℝ³` contains a region for each pair of smooth functions `f` and `g` with
values in `[0, 1)`, and this region is diffeomorphic to `ℝ³`. Indeed, the coordinates range one
after the other over intervals whose lower end depends only on the preceding coordinate, so each
can be rescaled to the unit interval. -/
theorem nonempty_diffeomorph_stair (f g : ℝ → ℝ)
    (f_smooth : ContDiff ℝ ∞ f) (g_smooth : ContDiff ℝ ∞ g)
    (f_nonneg : ∀ t, 0 ≤ f t) (f_lt : ∀ t, f t < 1)
    (g_nonneg : ∀ t, 0 ≤ g t) (g_lt : ∀ t, g t < 1) (k : Fin 3) :
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) (⟨{v : EuclideanSpace ℝ (Fin 3) |
        (∀ j, 0 < v j ∧ v j < 1) ∧
          f (v k) < v (k + 1) ∧ g (v (k + 1)) < v (k + 2)},
      isOpen_stair f g f_smooth.continuous g_smooth.continuous k⟩ :
        Opens (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) ∞) := by
  -- `up t` maps the line onto `(t, 1)`, with inverse `down t`, both smoothly in `t` as well
  obtain ⟨up, down, up_smooth, down_smooth, up_mem, down_up, up_down⟩ :
      ∃ up down : ℝ → ℝ → ℝ,
        (∀ F G : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
          ContDiff ℝ ∞ fun v => up (F v) (G v)) ∧
        (∀ (S : Set (EuclideanSpace ℝ (Fin 3))) (F G : EuclideanSpace ℝ (Fin 3) → ℝ),
          ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → (∀ v, F v < 1) →
          (∀ v ∈ S, F v < G v ∧ G v < 1) →
          ContDiffOn ℝ ∞ (fun v => down (F v) (G v)) S) ∧
        (∀ t s : ℝ, t < 1 → t < up t s ∧ up t s < 1) ∧
        (∀ t s : ℝ, t < 1 → down t (up t s) = s) ∧
        (∀ t y : ℝ, t < y → y < 1 → up t (down t y) = y) := by
    obtain ⟨squash, spread, squash_smooth, spread_smooth, squash_mem, spread_squash,
      squash_spread⟩ := exists_contDiff_Ioo (zero_lt_one' ℝ)
    have quot_mem : ∀ t y : ℝ, t < y → y < 1 →
        (y - t) / (1 - t) ∈ Set.Ioo (0 : ℝ) 1 := by
      intro t y t_lt y_lt
      have gap : 0 < 1 - t := by linarith
      have rise : 0 < y - t := by linarith
      exact Set.mem_Ioo.2 ⟨div_pos rise gap, (div_lt_one gap).2 (by linarith)⟩
    refine ⟨fun t s => t + squash s * (1 - t), fun t y => spread ((y - t) / (1 - t)),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro F G F_smooth G_smooth
      have formula : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
          F v + squash (G v) * (1 - F v) :=
        F_smooth.add ((squash_smooth.comp G_smooth).mul (contDiff_const.sub F_smooth))
      exact formula
    · intro S F G F_smooth G_smooth F_lt between
      have quot : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
          (G v - F v) / (1 - F v) :=
        (G_smooth.sub F_smooth).div (contDiff_const.sub F_smooth)
          fun v => (sub_pos.2 (F_lt v)).ne'
      change ContDiffOn ℝ ∞ (fun v => spread ((G v - F v) / (1 - F v))) S
      exact spread_smooth.comp quot.contDiffOn fun v v_mem =>
        quot_mem (F v) (G v) (between v v_mem).1 (between v v_mem).2
    · intro t s t_lt
      have above := mul_pos (squash_mem s).1 (sub_pos.2 t_lt)
      have below := mul_pos (sub_pos.2 (squash_mem s).2) (sub_pos.2 t_lt)
      have upper : t + squash s * (1 - t) < 1 := by nlinarith
      exact ⟨lt_add_of_pos_right t above, upper⟩
    · intro t s t_lt
      have undo : (t + squash s * (1 - t) - t) / (1 - t) = squash s :=
        (div_eq_iff (sub_pos.2 t_lt).ne').2 (add_sub_cancel_left _ _)
      exact (congrArg spread undo).trans (spread_squash s)
    · intro t y t_lt y_lt
      have gap : 1 - t ≠ 0 := (sub_pos.2 (t_lt.trans y_lt)).ne'
      have undo : y - t = (y - t) / (1 - t) * (1 - t) := (div_eq_iff gap).1 rfl
      change t + squash (spread ((y - t) / (1 - t))) * (1 - t) = y
      rw [squash_spread _ (quot_mem t y t_lt y_lt), ← undo]
      ring
  -- `place a b c` is the vector with entries `a`, `b`, `c`, read cyclically from position `k`
  have index : ∀ i : Fin 3, i - i = 0 ∧ i + 1 - i = 1 ∧ i + 2 - i = 2 := by decide
  obtain ⟨place, at_zero, at_one, at_two⟩ :
      ∃ place : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
        (∀ a b c, place a b c k = a) ∧ (∀ a b c, place a b c (k + 1) = b) ∧
          (∀ a b c, place a b c (k + 2) = c) :=
    ⟨fun a b c => WithLp.toLp 2 fun j => ![a, b, c] (j - k),
      fun a b c => (congrArg (![a, b, c] : Fin 3 → ℝ) (index k).1 :),
      fun a b c => (congrArg (![a, b, c] : Fin 3 → ℝ) (index k).2.1 :),
      fun a b c => (congrArg (![a, b, c] : Fin 3 → ℝ) (index k).2.2 :)⟩
  have place_eq : ∀ (a b c : ℝ) (v : EuclideanSpace ℝ (Fin 3)),
      a = v k → b = v (k + 1) → c = v (k + 2) → place a b c = v := by
    intro a b c v a_eq b_eq c_eq
    ext j
    exact forall_fin_three_of_add (P := fun i => place a b c i = v i) k
      ((at_zero a b c).trans a_eq) ((at_one a b c).trans b_eq)
      ((at_two a b c).trans c_eq) j
  have place_smooth : ∀ (S : Set (EuclideanSpace ℝ (Fin 3)))
      (a b c : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiffOn ℝ ∞ a S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ c S →
      ContDiffOn ℝ ∞ (fun v => place (a v) (b v) (c v)) S := by
    intro S a b c a_on b_on c_on
    refine contDiffOn_euclidean.2 (forall_fin_three_of_add k ?_ ?_ ?_)
    · exact a_on.congr fun v _ => at_zero (a v) (b v) (c v)
    · exact b_on.congr fun v _ => at_one (a v) (b v) (c v)
    · exact c_on.congr fun v _ => at_two (a v) (b v) (c v)
  have coord : ∀ j : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v j :=
    fun j => contDiff_coord j
  -- the three coordinates of the embedding
  let x : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => up 0 (w k)
  let y : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => up (f (x w)) (w (k + 1))
  let z : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => up (g (y w)) (w (k + 2))
  have x_smooth : ContDiff ℝ ∞ x :=
    up_smooth (fun _ => 0) (fun w => w k) contDiff_const (coord k)
  have y_smooth : ContDiff ℝ ∞ y :=
    up_smooth (fun w => f (x w)) (fun w => w (k + 1)) (f_smooth.comp x_smooth) (coord (k + 1))
  have z_smooth : ContDiff ℝ ∞ z :=
    up_smooth (fun w => g (y w)) (fun w => w (k + 2)) (g_smooth.comp y_smooth) (coord (k + 2))
  have x_zone : ∀ w, 0 < x w ∧ x w < 1 := fun w => up_mem 0 (w k) zero_lt_one
  have y_zone : ∀ w, f (x w) < y w ∧ y w < 1 :=
    fun w => up_mem (f (x w)) (w (k + 1)) (f_lt (x w))
  have z_zone : ∀ w, g (y w) < z w ∧ z w < 1 :=
    fun w => up_mem (g (y w)) (w (k + 2)) (g_lt (y w))
  refine nonempty_diffeomorph_of_contDiff _ (fun w => place (x w) (y w) (z w))
    (fun v => place (down 0 (v k)) (down (f (v k)) (v (k + 1)))
      (down (g (v (k + 1))) (v (k + 2)))) ?_ ?_ ?_ ?_ ?_
  · exact contDiffOn_univ.1 (place_smooth Set.univ x y z
      x_smooth.contDiffOn y_smooth.contDiffOn z_smooth.contDiffOn)
  · refine place_smooth _ (fun v => down 0 (v k)) (fun v => down (f (v k)) (v (k + 1)))
      (fun v => down (g (v (k + 1))) (v (k + 2))) ?_ ?_ ?_
    · refine down_smooth _ (fun _ => 0) (fun v => v k) contDiff_const (coord k)
        (fun _ => zero_lt_one) ?_
      exact fun v v_mem => v_mem.1 k
    · refine down_smooth _ (fun v => f (v k)) (fun v => v (k + 1))
        (f_smooth.comp (coord k)) (coord (k + 1)) (fun v => f_lt (v k)) ?_
      exact fun v v_mem => ⟨v_mem.2.1, (v_mem.1 (k + 1)).2⟩
    · refine down_smooth _ (fun v => g (v (k + 1))) (fun v => v (k + 2))
        (g_smooth.comp (coord (k + 1))) (coord (k + 2)) (fun v => g_lt (v (k + 1))) ?_
      exact fun v v_mem => ⟨v_mem.2.2, (v_mem.1 (k + 2)).2⟩
  · intro w
    have in_cube : ∀ j : Fin 3,
        0 < place (x w) (y w) (z w) j ∧ place (x w) (y w) (z w) j < 1 :=
      forall_fin_three_of_add k
        (by rw [at_zero]; exact x_zone w)
        (by rw [at_one]; exact ⟨(f_nonneg _).trans_lt (y_zone w).1, (y_zone w).2⟩)
        (by rw [at_two]; exact ⟨(g_nonneg _).trans_lt (z_zone w).1, (z_zone w).2⟩)
    have first_step : f (place (x w) (y w) (z w) k) < place (x w) (y w) (z w) (k + 1) := by
      rw [at_zero, at_one]
      exact (y_zone w).1
    have second_step :
        g (place (x w) (y w) (z w) (k + 1)) < place (x w) (y w) (z w) (k + 2) := by
      rw [at_one, at_two]
      exact (z_zone w).1
    exact ⟨in_cube, first_step, second_step⟩
  · intro w
    refine place_eq _ _ _ w ?_ ?_ ?_
    · rw [at_zero]
      exact down_up 0 (w k) zero_lt_one
    · rw [at_zero, at_one]
      exact down_up (f (x w)) (w (k + 1)) (f_lt (x w))
    · rw [at_one, at_two]
      exact down_up (g (y w)) (w (k + 2)) (g_lt (y w))
  · intro v v_mem
    suffices back : ∀ u : EuclideanSpace ℝ (Fin 3), u k = down 0 (v k) →
        u (k + 1) = down (f (v k)) (v (k + 1)) →
        u (k + 2) = down (g (v (k + 1))) (v (k + 2)) →
        place (x u) (y u) (z u) = v from
      back _ (at_zero _ _ _) (at_one _ _ _) (at_two _ _ _)
    intro u u_zero u_one u_two
    have x_eq : x u = v k := by
      change up 0 (u k) = v k
      rw [u_zero]
      exact up_down 0 (v k) (v_mem.1 k).1 (v_mem.1 k).2
    have y_eq : y u = v (k + 1) := by
      change up (f (x u)) (u (k + 1)) = v (k + 1)
      rw [x_eq, u_one]
      exact up_down (f (v k)) (v (k + 1)) v_mem.2.1 (v_mem.1 (k + 1)).2
    have z_eq : z u = v (k + 2) := by
      change up (g (y u)) (u (k + 2)) = v (k + 2)
      rw [y_eq, u_two]
      exact up_down (g (v (k + 1))) (v (k + 2)) v_mem.2.2 (v_mem.1 (k + 2)).2
    exact place_eq _ _ _ v x_eq y_eq z_eq

/-- An open subset of a cartesian space that is diffeomorphic to `ℝⁿ` is the image of an open
embedding of `ℝⁿ` that is a local diffeomorphism. -/
theorem exists_isOpenEmbedding_range_eq (X : CartesianSpace)
    (V : Opens (EuclideanSpace ℝ (Fin X.dim))) (V_le : V ≤ X.carrier)
    (model : Nonempty (V ≃ₘ⟮𝓡 X.dim, 𝓡 X.dim⟯ EuclideanSpace ℝ (Fin X.dim))) :
    ∃ e : EuclideanSpace ℝ (Fin X.dim) → X.carrier,
      IsOpenEmbedding e ∧ IsLocalDiffeomorph (𝓡 X.dim) (𝓡 X.dim) ∞ e ∧
        Set.range e = {z : X.carrier | (z : EuclideanSpace ℝ (Fin X.dim)) ∈ V} := by
  obtain ⟨Ψ⟩ := model
  let inc : V → X.carrier := fun v => ⟨v, V_le v.2⟩
  have inc_smooth : ContMDiff (𝓡 X.dim) (𝓡 X.dim) ∞ inc := contMDiff_inclusion V_le
  let e : EuclideanSpace ℝ (Fin X.dim) → X.carrier := fun w => inc (Ψ.symm w)
  have e_smooth : ContMDiff (𝓡 X.dim) (𝓡 X.dim) ∞ e := inc_smooth.comp Ψ.symm.contMDiff
  have through := V.isOpen.isOpenEmbedding_subtypeVal.comp Ψ.symm.toHomeomorph.isOpenEmbedding
  have e_emb : IsOpenEmbedding e :=
    IsOpenEmbedding.of_comp e X.carrier.isOpen.isOpenEmbedding_subtypeVal through
  -- the inverse, extended to the whole euclidean space
  obtain ⟨φ, φ_eq⟩ : ∃ φ : EuclideanSpace ℝ (Fin X.dim) → EuclideanSpace ℝ (Fin X.dim),
      ∀ v : V, φ v = Ψ v :=
    ⟨Function.extend (fun v : V => (v : EuclideanSpace ℝ (Fin X.dim))) (fun v : V => Ψ v)
      (fun _ => 0), fun v => Subtype.val_injective.extend_apply _ _ v⟩
  have φ_smooth (v : V) : ContMDiffAt (𝓡 X.dim) (𝓡 X.dim) ∞ φ
      (v : EuclideanSpace ℝ (Fin X.dim)) := by
    have same : (fun u : V => φ u) = fun u : V => Ψ u := funext φ_eq
    have near : ContMDiffAt (𝓡 X.dim) (𝓡 X.dim) ∞ (fun u : V => φ u) v := by
      rw [same]
      exact Ψ.contMDiff v
    exact contMDiffAt_subtype_iff.1 near
  have back_smooth : ContMDiffOn (𝓡 X.dim) (𝓡 X.dim) ∞ (fun z : X.carrier => φ z)
      {z : X.carrier | (z : EuclideanSpace ℝ (Fin X.dim)) ∈ V} := by
    intro z z_mem
    have near : ContMDiffAt (𝓡 X.dim) (𝓡 X.dim) ∞ (fun u : X.carrier => φ u) z :=
      contMDiffAt_subtype_iff.2 (φ_smooth ⟨z, z_mem⟩)
    exact near.contMDiffWithinAt
  have undo (z : X.carrier) (z_mem : (z : EuclideanSpace ℝ (Fin X.dim)) ∈ V) :
      e (φ z) = z := by
    have point : φ z = Ψ ⟨z, z_mem⟩ := φ_eq ⟨z, z_mem⟩
    have back_eq : Ψ.symm (φ z) = ⟨z, z_mem⟩ := by
      rw [point, Ψ.symm_apply_apply]
    have inc_eq := congrArg inc back_eq
    exact inc_eq
  have target_open : IsOpen {z : X.carrier | (z : EuclideanSpace ℝ (Fin X.dim)) ∈ V} :=
    V.isOpen.preimage continuous_subtype_val
  let pe : PartialEquiv (EuclideanSpace ℝ (Fin X.dim)) X.carrier :=
    { toFun := e
      invFun := fun z => φ z
      source := Set.univ
      target := {z : X.carrier | (z : EuclideanSpace ℝ (Fin X.dim)) ∈ V}
      map_source' := fun w _ => (Ψ.symm w).2
      map_target' := fun _ _ => Set.mem_univ _
      left_inv' := fun w _ => (φ_eq (Ψ.symm w)).trans (Ψ.apply_symm_apply w)
      right_inv' := fun z z_mem => undo z z_mem }
  refine ⟨e, e_emb, ?_, ?_⟩
  · intro w
    exact ⟨⟨pe, isOpen_univ, target_open, e_smooth.contMDiffOn, back_smooth⟩,
      Set.mem_univ w, fun _ _ => rfl⟩
  · refine Set.ext fun z => ⟨?_, fun z_mem => ⟨φ z, undo z z_mem⟩⟩
    rintro ⟨w, rfl⟩
    exact (Ψ.symm w).2

/-- Any two distinct coordinates of `ℝ³` are neighbours in the cyclic order: one is the successor
of the other. -/
theorem fin_three_eq_or_succ (i j : Fin 3) :
    i = j ∨ j = i + 1 ∨ i = j + 1 := by
  revert i j
  decide

/-- Checking pairs of members is not enough for goodness; all finite intersections matter. The
open unit cube of `ℝ³` is covered by four cartesian spaces, any two of which meet in the empty set
or in a set diffeomorphic to `ℝ³`, although the cover is not good. The members are the whole cube
and, for `r` running through the three indices in cyclic order, the part `W_r` of the cube given by
`s(x_r) < x_{r+1}`, where `s(u) = 4u²/(4u²+1)`. The intersection of two of the `W_r` can be
straightened one coordinate at a time. The intersection of all three has two components, one
containing `(1/4, 1/4, 1/4)` and the other `(3/4, 3/4, 3/4)`, since it has no point whose first
coordinate is `1/2`. -/
theorem exists_pairwise_good_not_mem_goodOpenCover : ∃ (X : CartesianSpace) (C : Presieve X),
    (∀ ⦃A : CartesianSpace⦄ (a : A ⟶ X), C a → IsOpenEmbedding a ∧
      IsLocalDiffeomorph (𝓡 A.dim) (𝓡 X.dim) ∞ a) ∧
    (∀ p : X.carrier, ∃ (A : CartesianSpace) (a : A ⟶ X), C a ∧ p ∈ Set.range a) ∧
    (∀ ⦃A B : CartesianSpace⦄ (a : A ⟶ X) (b : B ⟶ X), C a → C b →
      Set.range a ∩ Set.range b = ∅ ∨
        ∃ e : EuclideanSpace ℝ (Fin X.dim) → X.carrier, IsOpenEmbedding e ∧
          IsLocalDiffeomorph (𝓡 X.dim) (𝓡 X.dim) ∞ e ∧
          Set.range e = Set.range a ∩ Set.range b) ∧
    C ∉ goodOpenCover X := by
  have zero_smooth : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ) := contDiff_const
  have step_cont : Continuous step := contDiff_step.continuous
  let cube : CartesianSpace :=
    ⟨3, ⟨_, isOpen_box (fun _ => 0) fun _ => 1⟩,
      nonempty_diffeomorph_box (fun _ => 0) (fun _ => 1) (fun _ => zero_lt_one)⟩
  -- the proper members `part k` of the cover, and the overlap `cross k` of `part k` with the next
  let part : Fin 3 → Opens (EuclideanSpace ℝ (Fin 3)) :=
    fun k => ⟨_, isOpen_stair step (fun _ => 0) step_cont zero_smooth.continuous k⟩
  let cross : Fin 3 → Opens (EuclideanSpace ℝ (Fin 3)) :=
    fun k => ⟨_, isOpen_stair step step step_cont step_cont k⟩
  have part_le (k : Fin 3) : part k ≤ cube.carrier := fun _ v_mem => v_mem.1
  have cross_le (k : Fin 3) : cross k ≤ cube.carrier := fun _ v_mem => v_mem.1
  have part_model (k : Fin 3) :
      Nonempty (Diffeomorph (𝓡 3) (𝓡 3) (part k) (EuclideanSpace ℝ (Fin 3)) ∞) :=
    nonempty_diffeomorph_stair step (fun _ => 0) contDiff_step zero_smooth
      step_nonneg step_lt_one (fun _ => le_rfl) (fun _ => zero_lt_one) k
  have cross_model (k : Fin 3) :
      Nonempty (Diffeomorph (𝓡 3) (𝓡 3) (cross k) (EuclideanSpace ℝ (Fin 3)) ∞) :=
    nonempty_diffeomorph_stair step step contDiff_step contDiff_step
      step_nonneg step_lt_one step_nonneg step_lt_one k
  -- the common part of all three has points on both sides of `1/2`, but none over `1/2`
  have broken : ¬ IsPreconnected {v : EuclideanSpace ℝ (Fin 3) | ∀ k, v ∈ part k} := by
    intro conn
    have diagonal (a : ℝ) (a_pos : 0 < a) (a_lt : a < 1) (a_step : step a < a) :
        (WithLp.toLp 2 (fun _ => a) : EuclideanSpace ℝ (Fin 3)) ∈
          {v : EuclideanSpace ℝ (Fin 3) | ∀ k, v ∈ part k} :=
      fun _ => ⟨fun _ => ⟨a_pos, a_lt⟩, a_step, a_pos⟩
    have low := diagonal (1 / 4) (by norm_num) (by norm_num) (by norm_num [step])
    have high := diagonal (3 / 4) (by norm_num) (by norm_num) (by norm_num [step])
    have first_cont : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 0 :=
      (contDiff_coord (0 : Fin 3)).continuous
    have half_mem : (1 / 2 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
      ⟨by norm_num, by norm_num⟩
    obtain ⟨v, v_mem, v_half⟩ :=
      conn.intermediate_value low high first_cont.continuousOn half_mem
    have v_zero : v 0 = 1 / 2 := v_half
    have climb : ∀ k : Fin 3, 1 / 2 ≤ v k → 1 / 2 < v (k + 1) :=
      fun k large => (half_le_step large).trans_lt (v_mem k).2.1
    have at_one : 1 / 2 < v 1 := climb 0 v_zero.ge
    have at_two : 1 / 2 < v 2 := climb 1 at_one.le
    have around : 1 / 2 < v 0 := climb 2 at_two.le
    exact around.ne' v_zero
  have succ_succ : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
  -- open subsets of `ℝ³`, seen inside the cube
  let shadow (V : Opens (EuclideanSpace ℝ (Fin 3))) : Set cube.carrier :=
    {z : cube.carrier | (z : EuclideanSpace ℝ (Fin 3)) ∈ V}
  have overlap : ∀ k, shadow (part k) ∩ shadow (part (k + 1)) = shadow (cross k) := by
    intro k
    have same (v : EuclideanSpace ℝ (Fin 3)) :
        v ∈ part k ∧ v ∈ part (k + 1) ↔ v ∈ cross k := by
      constructor
      · intro both
        have rise : step (v (k + 1)) < v (k + 1 + 1) := both.2.2.1
        rw [succ_succ k] at rise
        exact ⟨both.1.1, both.1.2.1, rise⟩
      · intro inside
        have rise : step (v (k + 1)) < v (k + 2) := inside.2.2
        rw [← succ_succ k] at rise
        exact ⟨⟨inside.1, inside.2.1, (inside.1 _).1⟩, ⟨inside.1, rise, (inside.1 _).1⟩⟩
    exact Set.ext fun z => same z
  -- the cube, its parts and their overlaps are all parametrised by `ℝ³`
  have whole_param : ∃ e : EuclideanSpace ℝ (Fin 3) → cube.carrier,
      IsOpenEmbedding e ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e ∧
        Set.range e = Set.univ := by
    obtain ⟨Ψ⟩ := cube.diffeomorphic
    have onto : Function.Surjective Ψ.symm := fun z => ⟨Ψ z, Ψ.symm_apply_apply z⟩
    exact ⟨Ψ.symm, Ψ.symm.toHomeomorph.isOpenEmbedding,
      Ψ.symm.isLocalDiffeomorph, onto.range_eq⟩
  have part_param (k : Fin 3) :=
    exists_isOpenEmbedding_range_eq cube (part k) (part_le k) (part_model k)
  have cross_param (k : Fin 3) :=
    exists_isOpenEmbedding_range_eq cube (cross k) (cross_le k) (cross_model k)
  refine ⟨cube, fun A => {a |
    (Set.range a = Set.univ ∨ ∃ k, Set.range a = shadow (part k)) ∧
      IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 A.dim) (𝓡 3) ∞ a}, ?_, ?_, ?_, ?_⟩
  · rintro A a ⟨-, a_emb, a_loc⟩
    exact ⟨a_emb, a_loc⟩
  · intro p
    refine ⟨cube, 𝟙 cube, ⟨?_, IsOpenEmbedding.id, ?_⟩, p, rfl⟩
    · exact Or.inl (Set.range_eq_univ.2 fun q => ⟨q, rfl⟩)
    · exact (Diffeomorph.refl _ _ _).isLocalDiffeomorph
  · rintro A B a b ⟨a_range, -, -⟩ ⟨b_range, -, -⟩
    refine Or.inr ?_
    rcases a_range with a_all | ⟨k, a_part⟩
    · rw [a_all, Set.univ_inter]
      rcases b_range with b_all | ⟨l, b_part⟩
      · rw [b_all]
        exact whole_param
      · rw [b_part]
        exact part_param l
    · rcases b_range with b_all | ⟨l, b_part⟩
      · rw [a_part, b_all, Set.inter_univ]
        exact part_param k
      · rw [a_part, b_part]
        obtain l_eq | l_eq | k_eq := fin_three_eq_or_succ k l
        · rw [← l_eq, Set.inter_self]
          exact part_param k
        · rw [l_eq, overlap]
          exact cross_param k
        · rw [k_eq, Set.inter_comm, overlap]
          exact cross_param l
  · intro good
    have inclusions (k : Fin 3) :=
      exists_inclusion cube (part k) (part_le k) (part_model k)
    choose inc inc_val inc_emb inc_loc using inclusions
    have inc_range : ∀ k, Set.range (inc k) = shadow (part k) := by
      intro k
      have member : ∀ z : cube.carrier, z ∈ Set.range (inc k) →
          (z : EuclideanSpace ℝ (Fin 3)) ∈ part k := by
        rintro _ ⟨w, rfl⟩
        rw [inc_val k w]
        exact w.2
      exact Set.ext fun z =>
        ⟨member z, fun z_mem => ⟨⟨z, z_mem⟩, Subtype.ext (inc_val k _)⟩⟩
    have core_eq : Subtype.val '' (⋂ k, Set.range (inc k)) =
        {v : EuclideanSpace ℝ (Fin 3) | ∀ k, v ∈ part k} := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨z, z_mem, rfl⟩ k
        have z_in : z ∈ shadow (part k) :=
          (Set.ext_iff.1 (inc_range k) z).1 (Set.mem_iInter.1 z_mem k)
        exact z_in
      · intro v v_mem
        refine ⟨⟨v, (v_mem 0).1⟩, Set.mem_iInter.2 ?_, rfl⟩
        intro k
        rw [inc_range k]
        exact v_mem k
    have third := good.2.2 2 (fun k => ⟨3, part k, part_model k⟩) inc
      (fun k => ⟨Or.inr ⟨k, inc_range k⟩, inc_emb k, inc_loc k⟩)
    refine broken ?_
    rw [← core_eq]
    obtain nothing | ⟨e, e_emb, -, e_range⟩ := third
    · rw [nothing, Set.image_empty]
      exact isPreconnected_empty
    · rw [← e_range, ← Set.range_comp]
      exact isPreconnected_range (continuous_subtype_val.comp e_emb.continuous)

/-- Being a smooth homeomorphism does not suffice for being a cover. The map of the plane that cubes
both coordinates is smooth, bijective and an open embedding, yet its inverse fails to be smooth at
the origin; hence the family consisting of this map alone is not a good open cover. -/
theorem exists_homeomorph_not_mem_goodOpenCover : ∃ (X : CartesianSpace) (φ : X ⟶ X),
    IsOpenEmbedding φ ∧ Function.Surjective φ ∧
      Presieve.singleton φ ∉ goodOpenCover X := by
  -- by the chain rule, a cube root near `0` cannot be differentiable at `0`
  have no_root : ∀ r : ℝ → ℝ, DifferentiableAt ℝ r 0 →
      ¬ ((fun t : ℝ => r (t ^ 3)) =ᶠ[𝓝 0] (fun t => t)) := by
    intro r r_diff r_root
    have inner : HasDerivAt (fun t : ℝ => t ^ 3) 0 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).congr_deriv (by norm_num)
    have outer : HasDerivAt r (deriv r 0) ((0 : ℝ) ^ 3) := by
      rw [zero_pow three_ne_zero]
      exact r_diff.hasDerivAt
    have chain : HasDerivAt (fun t : ℝ => r (t ^ 3)) (deriv r 0 * 0) 0 :=
      HasDerivAt.comp (h := fun t : ℝ => t ^ 3) (h₂ := r) (0 : ℝ) outer inner
    have slope : deriv r 0 * 0 = 1 :=
      (chain.congr_of_eventuallyEq r_root.symm).unique (hasDerivAt_id' (0 : ℝ))
    exact zero_ne_one ((mul_zero (deriv r 0)).symm.trans slope)
  have onto : Function.Surjective (fun t : ℝ => t ^ 3) := by
    suffices hit : ∀ y : ℝ, y ∈ Set.range (fun t : ℝ => t ^ 3) from
      fun y => Set.mem_range.1 (hit y)
    intro y
    have size : |y| ≤ (|y| + 1) ^ 3 := by
      nlinarith [abs_nonneg y, sq_nonneg (|y|), pow_nonneg (abs_nonneg y) 3]
    refine mem_range_of_exists_le_of_exists_ge (continuous_pow 3)
      ⟨-(|y| + 1), ?_⟩ ⟨|y| + 1, ?_⟩
    · have odd_cube : (-(|y| + 1)) ^ 3 = -((|y| + 1) ^ 3) := by ring
      change (-(|y| + 1)) ^ 3 ≤ y
      rw [odd_cube]
      linarith [neg_abs_le y]
    · exact (le_abs_self y).trans size
  have mono : StrictMono (fun t : ℝ => t ^ 3) :=
    Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)
  let cubing : ℝ ≃o ℝ := mono.orderIsoOfSurjective _ onto
  let plane : CartesianSpace :=
    ⟨2, ⊤, nonempty_diffeomorph_top 2⟩
  have power_smooth : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      (WithLp.toLp 2 fun j => v j ^ 3 : EuclideanSpace ℝ (Fin 2)) :=
    contDiff_euclidean.2 fun j => (contDiff_coord j).pow 3
  let κ : plane ⟶ plane :=
    ⟨fun z => ⟨WithLp.toLp 2 fun j => (z : EuclideanSpace ℝ (Fin 2)) j ^ 3, trivial⟩,
      (ContMDiff.subtypeVal_comp_iff (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) _).1 <|
        contMDiff_of_contDiffOn ⊤ (fun v => WithLp.toLp 2 fun j => v j ^ 3)
          power_smooth.contDiffOn⟩
  have κ_cont : Continuous κ := (contMDiff_hom κ).continuous
  have entries : Continuous fun (z : plane.carrier) (j : Fin 2) =>
      cubing.symm ((z : EuclideanSpace ℝ (Fin 2)) j) :=
    continuous_pi fun j =>
      cubing.symm.continuous.comp ((contDiff_coord j).continuous.comp continuous_subtype_val)
  let homeo : plane.carrier ≃ₜ plane.carrier :=
    { toFun := κ
      invFun := fun z =>
        ⟨WithLp.toLp 2 fun j => cubing.symm ((z : EuclideanSpace ℝ (Fin 2)) j), trivial⟩
      left_inv := by
        intro z
        refine Subtype.ext ?_
        ext j
        exact cubing.symm_apply_apply _
      right_inv := by
        intro z
        refine Subtype.ext ?_
        ext j
        exact cubing.apply_symm_apply _
      continuous_toFun := κ_cont
      continuous_invFun :=
        Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp entries) _ }
  refine ⟨plane, κ, homeo.isOpenEmbedding, homeo.surjective, ?_⟩
  intro good
  have member := good.1 κ Presieve.singleton.mk
  have loc := member.2 ⟨0, trivial⟩
  -- look at the diagonal of the plane only
  let diag : ℝ → plane.carrier :=
    fun t => ⟨WithLp.toLp 2 fun _ => t, trivial⟩
  have diag_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ diag :=
    (ContMDiff.subtypeVal_comp_iff (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) _).1 <|
      contMDiff_iff_contDiff.2 <| contDiff_euclidean.2 fun _ => contDiff_id
  have inv_smooth : ContMDiffAt (𝓡 2) (𝓡 2) ∞ loc.localInverse (diag 0) := by
    have fixed : κ ⟨0, trivial⟩ = diag 0 := by
      refine Subtype.ext ?_
      ext j
      change (0 : ℝ) ^ 3 = 0
      exact zero_pow three_ne_zero
    rw [← fixed]
    exact loc.localInverse_contMDiffAt
  -- the first coordinate of the inverse along the diagonal would be a smooth cube root
  have root_smooth : ContDiffAt ℝ ∞
      (fun t : ℝ => (loc.localInverse (diag t) : EuclideanSpace ℝ (Fin 2)) 0) 0 := by
    have path : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞
        (fun t : ℝ => (loc.localInverse (diag t) : EuclideanSpace ℝ (Fin 2))) 0 :=
      contMDiff_subtype_val.contMDiffAt.comp 0
        (inv_smooth.comp 0 diag_smooth.contMDiffAt)
    exact (contDiff_coord (0 : Fin 2)).contDiffAt.comp 0
      (contMDiffAt_iff_contDiffAt.1 path)
  have root_eq :
      (fun t : ℝ => (loc.localInverse (diag (t ^ 3)) : EuclideanSpace ℝ (Fin 2)) 0)
        =ᶠ[𝓝 0] fun t => t := by
    have undo : ∀ᶠ z in 𝓝 (⟨0, trivial⟩ : plane.carrier), loc.localInverse (κ z) = z :=
      loc.localInverse_eventuallyEq_left
    have start : Filter.Tendsto diag (𝓝 0) (𝓝 ⟨0, trivial⟩) :=
      diag_smooth.continuous.tendsto 0
    filter_upwards [start.eventually undo] with t t_undo
    have entry := congrArg
      (fun z : plane.carrier => (z : EuclideanSpace ℝ (Fin 2)) 0) t_undo
    exact entry
  have root_diff := root_smooth.differentiableAt (by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
  exact no_root _ root_diff root_eq

/-! ### The Grothendieck topology -/

/-- The covering sieves on a cartesian space are those that contain a good open cover. -/
theorem mem_grothendieckTopology_iff (X : CartesianSpace) (S : Sieve X) :
    S ∈ grothendieckTopology X ↔
      ∃ C : Presieve X, C ∈ goodOpenCover X ∧ Sieve.generate C ≤ S := by
  constructor
  · intro covering
    -- the boxes that belong to `S` form a good open cover
    have boxes := boxes_mem_goodOpenCover X S fun z =>
      exists_box_of_mem_grothendieckTopology covering z
    refine ⟨_, boxes, ?_⟩
    intro B b b_mem
    obtain ⟨A, p, a, a_mem, rfl⟩ := b_mem
    obtain ⟨a_in, -⟩ := a_mem
    exact S.downward_closed a_in p
  · rintro ⟨C, C_good, C_le⟩
    have generated : Sieve.generate C ∈ grothendieckTopology X :=
      Precoverage.generate_mem_toGrothendieck C_good
    exact GrothendieckTopology.superset_covering _ C_le generated

/-- No cartesian space is covered by the empty sieve. -/
theorem bot_not_mem_grothendieckTopology (X : CartesianSpace) :
    (⊥ : Sieve X) ∉ grothendieckTopology X := by
  intro covers
  obtain ⟨C, C_good, C_le⟩ := (mem_grothendieckTopology_iff X ⊥).1 covers
  obtain ⟨z⟩ := nonempty_carrier X
  -- some member of the cover passes through `z`, so the empty sieve would contain it
  obtain ⟨A, a, a_mem, -⟩ := C_good.2.1 z
  exact C_le a ⟨A, 𝟙 A, a, a_mem, Category.id_comp a⟩

/-- There are covering sieves other than the maximal one. The open boxes of the plane generate a
covering sieve, and the identity of the plane does not belong to it because no box contains the
whole plane. -/
theorem exists_mem_grothendieckTopology_not_id : ∃ (X : CartesianSpace) (T : Sieve X),
    T ∈ grothendieckTopology X ∧ ¬ T (𝟙 X) := by
  let plane : CartesianSpace :=
    ⟨2, ⊤, nonempty_diffeomorph_top 2⟩
  have boxes := boxes_mem_goodOpenCover plane ⊤ fun z =>
    exists_box_of_mem_grothendieckTopology (grothendieckTopology.top_mem plane) z
  refine ⟨plane, _, Precoverage.generate_mem_toGrothendieck boxes, ?_⟩
  rintro ⟨A, into, box, ⟨-, -, -, lo, hi, -, box_range⟩, factor⟩
  -- the box would be the whole plane
  have reached : ∀ z : plane.carrier, z ∈ Set.range box := by
    intro z
    refine ⟨into z, ?_⟩
    rw [← comp_apply, factor]
    rfl
  -- but it misses the points whose first coordinate is the upper end of its first side
  have corner := reached ⟨WithLp.toLp 2 fun _ => hi 0, trivial⟩
  rw [box_range] at corner
  exact lt_irrefl _ (corner 0).2

/-- Points do not cover. Let `X` be a cartesian space of positive dimension and take, for each point
of `X`, the constant map at it from a fixed cartesian space `Q`. These smooth maps are jointly
onto, and yet the sieve they generate is not covering: the members of a good open cover have open
image, which a constant map into `X` never has. -/
theorem generate_const_not_mem_grothendieckTopology (X Q : CartesianSpace)
    (dim_pos : 0 < X.dim) :
    Sieve.generate (Presieve.ofArrows (fun _ : X.carrier => Q)
      fun z => (⟨fun _ => z, contMDiff_const⟩ : Q ⟶ X)) ∉ grothendieckTopology X := by
  intro covers
  obtain ⟨C, C_good, C_le⟩ := (mem_grothendieckTopology_iff X _).1 covers
  obtain ⟨z⟩ := nonempty_carrier X
  obtain ⟨A, a, a_mem, -⟩ := C_good.2.1 z
  obtain ⟨v⟩ := nonempty_carrier A
  obtain ⟨B, into, pt, ⟨q⟩, factor⟩ := C_le a ⟨A, 𝟙 A, a, a_mem, Category.id_comp a⟩
  -- this member of the cover factors through the point `q`, so it takes no other value
  have only_q : ∀ w : A.carrier, a w = q := by
    intro w
    rw [← factor]
    rfl
  have range_eq : Set.range a = {q} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨v, only_q v⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact only_q w
  have q_open : IsOpen ({q} : Set X.carrier) := by
    rw [← range_eq]
    exact (C_good.1 a a_mem).1.isOpen_range
  have isolated : IsOpen ({(q : EuclideanSpace ℝ (Fin X.dim))} :
      Set (EuclideanSpace ℝ (Fin X.dim))) := by
    have pushed := X.carrier.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ q_open
    rwa [Set.image_singleton] at pushed
  -- however, a euclidean space of positive dimension has no isolated point
  have spread : Nontrivial (EuclideanSpace ℝ (Fin X.dim)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, dim_pos⟩ 1, ?_⟩⟩
    intro same
    have entry := congrFun (congrArg (WithLp.ofLp) same) ⟨0, dim_pos⟩
    simp at entry
  have crowded := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin X.dim))
    (q : EuclideanSpace ℝ (Fin X.dim))
  exact not_isOpen_singleton _ isolated

end CartesianSpace.SiteSanity

/-!
# Tests for the small category of manifolds

The objects of `SmallSmoothManifoldCat` are the smooth manifolds whose points are a subset of
`ℝ`. The real line is one, with underlying set all of `ℝ`, dimension `1` and one chart, and so
is every `ℝⁿ`, on the same underlying set for `n ≥ 1`: the structure of an object need bear no
relation to the one of `ℝ`, and an object on the set `ℝ` is shown whose points do not include
continuously in `ℝ`. The underlying set of an object of dimension `0` is countable and the
one of an object of positive dimension with a point is not; the changes of charts are smooth in
the sense of calculus, and no two charts of an object differ by the kink `t ↦ t + |t| / 2`; the
morphisms are the smooth maps and the isomorphisms are the diffeomorphisms; the objects on the
empty set, one in each dimension, are all isomorphic.
-/

namespace SmallSmoothManifoldCat.SmallSanity

open CategoryTheory Topology Set
open scoped Manifold ContDiff Cardinal

/-! ### The points over a subset of `ℝ` -/

/-- The empty subset of `ℝ` has no points over it. -/
theorem isEmpty_pts_empty :
    IsEmpty (Pts ∅) :=
  ⟨fun r => r.2⟩

/-- Over a two-element subset of `ℝ` there are exactly two points. -/
theorem natCard_pts_pair :
    Nat.card (Pts {0, 1}) = 2 :=
  calc
    Nat.card (Pts {0, 1}) = ({0, 1} : Set ℝ).ncard := Nat.card_coe_set_eq ({0, 1} : Set ℝ)
    _ = 2 := Set.ncard_pair zero_ne_one

/-- The points over `A` are just the elements of `A`: they include injectively in `ℝ`, and the
range of the inclusion is `A`. -/
theorem injective_val_and_range_eq (A : Set ℝ) :
    Function.Injective (fun r : Pts A => (r.1 : ℝ)) ∧
      range (fun r : Pts A => (r.1 : ℝ)) = A :=
  ⟨Subtype.val_injective, Subtype.range_coe⟩

/-! ### Objects with one chart -/

/-- A bijection onto a topological space, seen as a homeomorphism for the topology it induces on
its source. -/
def homeomorphOfEquiv {S T : Type} [TopologicalSpace T] (b : S ≃ T) :
    @Homeomorph S T (TopologicalSpace.induced b inferInstance) _ :=
  letI : TopologicalSpace S := TopologicalSpace.induced b inferInstance
  b.toHomeomorphOfIsInducing ⟨rfl⟩

/-- A bijection `b` of a subset `A` of `ℝ` with `ℝᵈ` makes `A` into an object with one chart, by
transporting the topology and the smooth structure of `ℝᵈ` to `A` along `b`. -/
noncomputable def ofEquiv (A : Set ℝ) (d : ℕ) (b : Pts A ≃ EuclideanSpace ℝ (Fin d)) :
    SmallSmoothManifoldCat :=
  letI : TopologicalSpace (Pts A) := TopologicalSpace.induced b inferInstance
  letI : ChartedSpace (EuclideanSpace ℝ (Fin d)) (Pts A) :=
    (homeomorphOfEquiv b).toOpenPartialHomeomorph.singletonChartedSpace rfl
  haveI : IsManifold (𝓡 d) ∞ (Pts A) :=
    (homeomorphOfEquiv b).toOpenPartialHomeomorph.isManifold_singleton rfl
  haveI : T2Space (Pts A) := (homeomorphOfEquiv b).symm.t2Space
  haveI : SecondCountableTopology (Pts A) := (homeomorphOfEquiv b).secondCountableTopology
  { set := A, dim := d }

/-- The only chart in the atlas of `ofEquiv A d b` is `b` itself, with all of `A` as its
domain. -/
theorem exists_atlas_ofEquiv_eq_singleton (A : Set ℝ) (d : ℕ)
    (b : Pts A ≃ EuclideanSpace ℝ (Fin d)) :
    ∃ χ : OpenPartialHomeomorph (ofEquiv A d b) (EuclideanSpace ℝ (Fin (ofEquiv A d b).dim)),
      atlas (EuclideanSpace ℝ (Fin (ofEquiv A d b).dim)) (ofEquiv A d b) = {χ} ∧
        χ.source = univ ∧ (χ : ofEquiv A d b → EuclideanSpace ℝ (Fin d)) = b :=
  ⟨_, rfl, rfl, rfl⟩

/-- The object `ofEquiv A d b` is diffeomorphic to `ℝᵈ` by means of `b`. -/
noncomputable def ofEquivDiffeomorph (A : Set ℝ) (d : ℕ)
    (b : Pts A ≃ EuclideanSpace ℝ (Fin d)) :
    Diffeomorph (𝓡 (ofEquiv A d b).dim) (𝓡 d) (ofEquiv A d b) (EuclideanSpace ℝ (Fin d)) ∞ where
  toEquiv := b
  contMDiff_toFun := by
    have forth := contMDiffOn_chart (I := 𝓡 (ofEquiv A d b).dim) (n := ∞)
      (M := ofEquiv A d b) (x := b.symm 0)
    exact contMDiffOn_univ.1 forth
  contMDiff_invFun := by
    have back := contMDiffOn_chart_symm (I := 𝓡 (ofEquiv A d b).dim) (n := ∞)
      (M := ofEquiv A d b) (x := b.symm 0)
    exact contMDiffOn_univ.1 back

/-! ### The real line -/

/-- `ℝ¹` and `ℝ`, identified linearly through the single coordinate. -/
noncomputable def coordEquiv :
    EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans <|
    ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

/-- The points over the whole of `ℝ` correspond bijectively to those of `ℝ¹`. -/
noncomputable def realLineEquiv :
    Pts univ ≃ EuclideanSpace ℝ (Fin 1) :=
  (Equiv.Set.univ ℝ).trans <|
    coordEquiv.symm.toEquiv

/-- The real line as an object: it lives on the whole set `ℝ`, has dimension `1`, and its single
chart is the identity of `ℝ`. -/
noncomputable def realLine : SmallSmoothManifoldCat :=
  ofEquiv univ 1 realLineEquiv

/-- The real line has underlying set `ℝ`, dimension `1` and an atlas with exactly one chart. -/
theorem realLine_set_dim_atlas : realLine.set = univ ∧
    realLine.dim = 1 ∧ (atlas (EuclideanSpace ℝ (Fin realLine.dim)) realLine).ncard = 1 :=
  ⟨rfl, rfl, Set.ncard_singleton _⟩

/-- The object `realLine` is diffeomorphic to the usual real line, by the identity of `ℝ`. -/
noncomputable def realLineDiffeomorph :
    Diffeomorph (𝓡 realLine.dim) 𝓘(ℝ, ℝ) realLine ℝ ∞ :=
  (ofEquivDiffeomorph univ 1 realLineEquiv).trans <|
    coordEquiv.toDiffeomorph

/-- On points, `realLineDiffeomorph` is the inclusion in `ℝ`. -/
theorem realLineDiffeomorph_apply (r : realLine) :
    realLineDiffeomorph r = r.1 := by
  have cancel : coordEquiv (coordEquiv.symm r.1) = r.1 :=
    coordEquiv.apply_symm_apply r.1
  exact cancel

/-- The object `realLine` carries the usual topology of `ℝ`. -/
theorem isHomeomorph_realLine_val :
    IsHomeomorph fun r : realLine => (r.1 : ℝ) := by
  have same : (realLineDiffeomorph : realLine → ℝ) = fun r : realLine => (r.1 : ℝ) :=
    funext fun r => realLineDiffeomorph_apply r
  have homeo : IsHomeomorph (realLineDiffeomorph : realLine → ℝ) :=
    realLineDiffeomorph.toHomeomorph.isHomeomorph
  rwa [same] at homeo

/-! ### Structures that bear no relation to the one of `ℝ` -/

/-- The sets `ℝ` and `ℝᵈ` are in bijection as soon as `d ≥ 1`. -/
theorem nonempty_pts_univ_equiv_euclideanSpace (d : ℕ) (d_pos : 1 ≤ d) :
    Nonempty (Pts univ ≃ EuclideanSpace ℝ (Fin d)) := by
  have size : Cardinal.mk (EuclideanSpace ℝ (Fin d)) = 𝔠 :=
    calc
      Cardinal.mk (EuclideanSpace ℝ (Fin d)) = Cardinal.mk (Fin d → ℝ) :=
        Cardinal.mk_congr (EuclideanSpace.equiv (Fin d) ℝ).toEquiv
      _ = 𝔠 ^ d := by
        rw [Cardinal.mk_arrow, Cardinal.mk_fin, Cardinal.mk_real,
          Cardinal.lift_id, Cardinal.lift_id, Cardinal.power_natCast]
      _ = 𝔠 := Cardinal.power_nat_eq Cardinal.aleph0_le_continuum d_pos
  exact Cardinal.eq.1 (Cardinal.mk_univ_real.trans size.symm)

/-- For `d ≥ 1`, the space `ℝᵈ` occurs as an object on the whole set `ℝ`. -/
theorem exists_set_eq_univ_diffeomorph (d : ℕ) (d_pos : 1 ≤ d) :
    ∃ N : SmallSmoothManifoldCat, N.set = univ ∧ N.dim = d ∧
      Nonempty (Diffeomorph (𝓡 N.dim) (𝓡 d) N (EuclideanSpace ℝ (Fin d)) ∞) := by
  obtain ⟨b⟩ := nonempty_pts_univ_equiv_euclideanSpace d d_pos
  exact ⟨ofEquiv univ d b, rfl, rfl, ⟨ofEquivDiffeomorph univ d b⟩⟩

/-- The one-point space `ℝ⁰` occurs as an object on a one-element subset of `ℝ`. -/
theorem exists_set_eq_singleton_diffeomorph : ∃ N : SmallSmoothManifoldCat,
    N.set = {0} ∧ N.dim = 0 ∧
      Nonempty (Diffeomorph (𝓡 N.dim) (𝓡 0) N (EuclideanSpace ℝ (Fin 0)) ∞) := by
  let origin : Pts {0} ≃ EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨0, rfl⟩
      left_inv := fun r => Subtype.ext r.2.symm
      right_inv := fun _ => Subsingleton.elim _ _ }
  exact ⟨ofEquiv {0} 0 origin, rfl, rfl, ⟨ofEquivDiffeomorph {0} 0 origin⟩⟩

/-- Exchanging `0` and `1`, and fixing every other real number, is not continuous. -/
theorem not_continuous_swap :
    ¬ Continuous (Equiv.swap (0 : ℝ) 1) := by
  intro swap_cont
  have fixed : ∀ t : ℝ, t ≠ 0 → t ≠ 1 → Equiv.swap (0 : ℝ) 1 t = t :=
    fun _ ne_zero ne_one => Equiv.swap_apply_of_ne_of_ne ne_zero ne_one
  -- by the intermediate value theorem `3 / 4` would be a value on `[0, 1 / 2]`
  have reached : (3 / 4 : ℝ) ∈ Equiv.swap (0 : ℝ) 1 '' Icc 0 (1 / 2) := by
    refine intermediate_value_Icc' (by norm_num) swap_cont.continuousOn ⟨?_, ?_⟩
    · rw [fixed (1 / 2) (by norm_num) (by norm_num)]
      norm_num
    · rw [Equiv.swap_apply_left]
      norm_num
  obtain ⟨t, ⟨-, t_le⟩, t_val⟩ := reached
  have t_ne_one : t ≠ 1 := by
    intro t_one
    linarith
  rcases eq_or_ne t 0 with t_zero | t_ne_zero
  · rw [t_zero, Equiv.swap_apply_left] at t_val
    norm_num at t_val
  · rw [fixed t t_ne_zero t_ne_one] at t_val
    linarith

/-- An object on the set `ℝ` may have a structure unrelated to that of `ℝ`: some object with
underlying set all of `ℝ` is diffeomorphic to the real line although its points do not include
continuously in `ℝ`. -/
theorem exists_not_continuous_val : ∃ N : SmallSmoothManifoldCat,
    N.set = univ ∧ N.dim = 1 ∧ Nonempty (Diffeomorph (𝓡 N.dim) 𝓘(ℝ, ℝ) N ℝ ∞) ∧
      ¬ Continuous fun r : N => (r.1 : ℝ) := by
  let b : Pts univ ≃ EuclideanSpace ℝ (Fin 1) :=
    ((Equiv.Set.univ ℝ).trans (Equiv.swap (0 : ℝ) 1)).trans <|
      coordEquiv.symm.toEquiv
  let ψ : Diffeomorph (𝓡 (ofEquiv univ 1 b).dim) 𝓘(ℝ, ℝ) (ofEquiv univ 1 b) ℝ ∞ :=
    (ofEquivDiffeomorph univ 1 b).trans coordEquiv.toDiffeomorph
  have ψ_apply : ∀ r : ofEquiv univ 1 b, ψ r = Equiv.swap (0 : ℝ) 1 r.1 :=
    fun r => coordEquiv.apply_symm_apply (Equiv.swap (0 : ℝ) 1 r.1)
  refine ⟨ofEquiv univ 1 b, rfl, rfl, ⟨ψ⟩, fun incl_cont => not_continuous_swap ?_⟩
  -- the inclusion composed with the inverse of `ψ` is the exchange of `0` and `1`
  refine (incl_cont.comp ψ.symm.continuous).congr fun t => ?_
  have once : Equiv.swap (0 : ℝ) 1 (ψ.symm t).1 = t :=
    (ψ_apply (ψ.symm t)).symm.trans (ψ.apply_symm_apply t)
  have twice := congrArg (Equiv.swap (0 : ℝ) 1) once
  rw [Equiv.swap_apply_self] at twice
  exact twice

/-! ### Properties of the objects -/

/-- Any two charts of an object are related by a change of charts that is smooth, as a map between
open subsets of `ℝⁿ`, in the sense of calculus. -/
theorem contDiffOn_symm_trans (N : SmallSmoothManifoldCat)
    (χ χ' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin N.dim)))
    (χ_mem : χ ∈ atlas (EuclideanSpace ℝ (Fin N.dim)) N)
    (χ'_mem : χ' ∈ atlas (EuclideanSpace ℝ (Fin N.dim)) N) :
    ContDiffOn ℝ ∞ (χ.symm ≫ₕ χ') (χ.symm ≫ₕ χ').source := by
  have change_mem := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 N.dim)) χ_mem χ'_mem
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at change_mem
  simpa [contDiffPregroupoid] using change_mem.1

/-- No kink can appear between two charts of an object: if the dimension is positive, the atlas has
no charts `χ`, `χ'` such that `χ` vanishes at some point and, on the whole domain of `χ`, every
coordinate of `χ'` is obtained from the same coordinate `s` of `χ` as `s + |s| / 2`. (Applying
`s ↦ s + |s| / 2` to all coordinates is a homeomorphism from `ℝⁿ` onto `ℝⁿ` which fails to be
differentiable at the origin; hence `χ'` is still a chart of the underlying topological
manifold.) -/
theorem not_exists_atlas_kink :
    ¬ ∃ (N : SmallSmoothManifoldCat)
      (χ χ' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin N.dim))) (p : N),
      χ ∈ atlas (EuclideanSpace ℝ (Fin N.dim)) N ∧
        χ' ∈ atlas (EuclideanSpace ℝ (Fin N.dim)) N ∧
        0 < N.dim ∧ p ∈ χ.source ∧ χ p = 0 ∧ χ.source ⊆ χ'.source ∧
          ∀ q ∈ χ.source, ∀ j, χ' q j = χ q j + |χ q j| / 2 := by
  rintro ⟨N, χ, χ', p, χ_mem, χ'_mem, dim_pos, p_mem, χ_p, source_le, kink⟩
  obtain ⟨j⟩ : Nonempty (Fin N.dim) := ⟨⟨0, dim_pos⟩⟩
  -- the line through the origin in the direction of the coordinate `j`
  obtain ⟨axis, axis_diff, axis_zero, axis_coord⟩ :
      ∃ axis : ℝ → EuclideanSpace ℝ (Fin N.dim),
        DifferentiableAt ℝ axis 0 ∧ axis 0 = 0 ∧ ∀ s, axis s j = s := by
    refine ⟨fun s => s • EuclideanSpace.single j (1 : ℝ), ?_, ?_, fun s => ?_⟩
    · exact differentiableAt_id.smul_const _
    · simp
    · simp
  have zero_target : (0 : EuclideanSpace ℝ (Fin N.dim)) ∈ χ.target := by
    have image_mem := χ.map_source p_mem
    rwa [χ_p] at image_mem
  have zero_source : (0 : EuclideanSpace ℝ (Fin N.dim)) ∈ (χ.symm ≫ₕ χ').source := by
    have lands : χ.symm 0 ∈ χ'.source := source_le (χ.map_target zero_target)
    exact ⟨zero_target, lands⟩
  have change_diff : DifferentiableAt ℝ (χ.symm ≫ₕ χ') (axis 0) := by
    have smooth := (contDiffOn_symm_trans N χ χ' χ_mem χ'_mem).contDiffAt
      ((χ.symm ≫ₕ χ').open_source.mem_nhds zero_source)
    rw [axis_zero]
    exact smooth.differentiableAt (by simp)
  have composite_diff := change_diff.comp (0 : ℝ) axis_diff
  have coord_diff : DifferentiableAt ℝ (fun s : ℝ => (χ.symm ≫ₕ χ') (axis s) j) 0 :=
    differentiableAt_euclidean.1 composite_diff j
  have abs_diff : DifferentiableAt ℝ (fun s : ℝ => 2 * ((χ.symm ≫ₕ χ') (axis s) j - s)) 0 :=
    (coord_diff.sub differentiableAt_id).const_mul 2
  have near : ∀ᶠ s in 𝓝 (0 : ℝ), axis s ∈ χ.target := by
    refine axis_diff.continuousAt.preimage_mem_nhds (χ.open_target.mem_nhds ?_)
    rwa [axis_zero]
  -- the function just seen to be differentiable is the absolute value near `0`
  refine not_differentiableAt_abs_zero (abs_diff.congr_of_eventuallyEq ?_)
  filter_upwards [near] with s s_mem
  have value : (χ.symm ≫ₕ χ') (axis s) j = s + |s| / 2 := by
    have formula := kink (χ.symm (axis s)) (χ.map_target s_mem) j
    rw [χ.right_inv s_mem, axis_coord] at formula
    exact formula
  change |s| = 2 * ((χ.symm ≫ₕ χ') (axis s) j - s)
  rw [value]
  ring

/-- Objects of dimension `0` carry the discrete topology. -/
theorem discreteTopology_of_dim_eq_zero (N : SmallSmoothManifoldCat) (dim_zero : N.dim = 0) :
    DiscreteTopology N := by
  have one_point : Subsingleton (EuclideanSpace ℝ (Fin N.dim)) := by
    rw [dim_zero]
    infer_instance
  rw [discreteTopology_iff_isOpen_singleton]
  intro p
  let χ := chartAt (EuclideanSpace ℝ (Fin N.dim)) p
  have p_mem : p ∈ χ.source := mem_chart_source _ p
  have domain : χ.source = {p} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨p_mem, fun q q_mem => ?_⟩
    exact χ.injOn q_mem p_mem (Subsingleton.elim _ _)
  have domain_open : IsOpen χ.source := χ.open_source
  rwa [domain] at domain_open

/-- Objects of dimension `0` have a countable underlying set. -/
theorem countable_set_of_dim_eq_zero (N : SmallSmoothManifoldCat) (dim_zero : N.dim = 0) :
    N.set.Countable := by
  haveI : DiscreteTopology N := discreteTopology_of_dim_eq_zero N dim_zero
  have points : Countable N := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  exact Set.countable_coe_iff.1 points

/-- If an object of positive dimension has a point, then its underlying set is uncountable. -/
theorem not_countable_set_of_dim_pos (N : SmallSmoothManifoldCat) (dim_pos : 0 < N.dim) (p : N) :
    ¬ N.set.Countable := by
  intro few
  haveI : Nontrivial (EuclideanSpace ℝ (Fin N.dim)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, dim_pos⟩ 1, fun same => ?_⟩⟩
    have coord := congrArg (fun v : EuclideanSpace ℝ (Fin N.dim) => v ⟨0, dim_pos⟩) same
    simp at coord
  let χ := chartAt (EuclideanSpace ℝ (Fin N.dim)) p
  have size : Cardinal.mk χ.target = Cardinal.mk (EuclideanSpace ℝ (Fin N.dim)) :=
    cardinal_eq_of_isOpen ℝ χ.open_target ⟨χ p, χ.map_source (mem_chart_source _ p)⟩
  have inj : Function.Injective (fun v : χ.target => χ.symm v) := fun v w same =>
    Subtype.ext (χ.symm.injOn v.2 w.2 same)
  have small : (𝔠 : Cardinal.{0}) ≤ ℵ₀ :=
    calc
      (𝔠 : Cardinal.{0}) ≤ Cardinal.mk (EuclideanSpace ℝ (Fin N.dim)) :=
        continuum_le_cardinal_of_module ℝ (EuclideanSpace ℝ (Fin N.dim))
      _ = Cardinal.mk χ.target := size.symm
      _ ≤ Cardinal.mk N := Cardinal.mk_le_of_injective inj
      _ ≤ ℵ₀ := few.le_aleph0
  exact lt_irrefl _ (Cardinal.aleph0_lt_continuum.trans_le small)

/-! ### The category -/

/-- The map underlying a composite is the composite of the underlying maps. -/
theorem coe_comp {X Y Z : SmallSmoothManifoldCat} (u : X ⟶ Y) (v : Y ⟶ Z) :
    ⇑(u ≫ v) = ⇑v ∘ ⇑u := rfl

/-- A map underlies a morphism if and only if it is smooth. -/
theorem exists_hom_coe_eq_iff {X Y : SmallSmoothManifoldCat} (θ : X → Y) :
    (∃ u : X ⟶ Y, ⇑u = θ) ↔ ContMDiff (𝓡 X.dim) (𝓡 Y.dim) ∞ θ := by
  refine ⟨?_, fun smooth => ⟨⟨θ, smooth⟩, rfl⟩⟩
  rintro ⟨u, rfl⟩
  exact u.contMDiff

/-- Morphisms with the same underlying map are equal. -/
theorem coe_injective {X Y : SmallSmoothManifoldCat} :
    Function.Injective fun u : X ⟶ Y => (u : X → Y) :=
  DFunLike.coe_injective

/-- Two objects are isomorphic exactly when they are diffeomorphic. -/
theorem nonempty_iso_iff (X Y : SmallSmoothManifoldCat) :
    Nonempty (X ≅ Y) ↔ Nonempty (Diffeomorph (𝓡 X.dim) (𝓡 Y.dim) X Y ∞) := by
  constructor
  · rintro ⟨e⟩
    have on_source := congrArg (fun u : X ⟶ X => (u : X → X)) e.hom_inv_id
    have on_target := congrArg (fun u : Y ⟶ Y => (u : Y → Y)) e.inv_hom_id
    exact ⟨⟨⟨e.hom, e.inv, fun p => congrFun on_source p, fun q => congrFun on_target q⟩,
      e.hom.contMDiff, e.inv.contMDiff⟩⟩
  · rintro ⟨ψ⟩
    exact ⟨⟨⟨ψ, ψ.contMDiff⟩, ⟨ψ.symm, ψ.symm.contMDiff⟩,
      coe_injective (funext ψ.symm_apply_apply), coe_injective (funext ψ.apply_symm_apply)⟩⟩

/-! ### The empty manifold -/

/-- In every dimension there is an object whose underlying set is the empty subset of `ℝ`. -/
theorem exists_set_eq_empty (d : ℕ) :
    ∃ N : SmallSmoothManifoldCat, N.set = ∅ ∧ N.dim = d := by
  letI : TopologicalSpace (Pts ∅) := ⊥
  haveI : IsEmpty (Pts ∅) := isEmpty_pts_empty
  letI : ChartedSpace (EuclideanSpace ℝ (Fin d)) (Pts ∅) := ChartedSpace.empty _ _
  exact ⟨{ set := ∅, dim := d }, rfl, rfl⟩

/-- Any two objects on the empty subset of `ℝ` are isomorphic, even if their dimensions
differ. -/
theorem nonempty_iso_of_set_eq_empty (X Y : SmallSmoothManifoldCat)
    (X_empty : X.set = ∅) (Y_empty : Y.set = ∅) :
    Nonempty (X ≅ Y) := by
  have no_points : ∀ Z : SmallSmoothManifoldCat, Z.set = ∅ → IsEmpty Z := fun Z Z_empty =>
    ⟨fun p => Set.eq_empty_iff_forall_notMem.1 Z_empty p.1 p.2⟩
  haveI X_none : IsEmpty X := no_points X X_empty
  haveI Y_none : IsEmpty Y := no_points Y Y_empty
  exact ⟨⟨⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩,
    ⟨fun q => isEmptyElim q, fun q => isEmptyElim q⟩,
    DFunLike.ext _ _ fun p => isEmptyElim p,
    DFunLike.ext _ _ fun q => isEmptyElim q⟩⟩

end SmallSmoothManifoldCat.SmallSanity

/-!
# Tests for open covers, open embeddings and submersions of structured manifolds

The covering sieves of the open-cover topology on manifolds are the sieves containing open
embeddings through every point; families of open subsets generate a covering sieve exactly when
they cover, and neither a jointly surjective family of points nor the empty family does. Open
embeddings of manifolds contain the inclusions of the open subsets and the diffeomorphisms, and
are diffeomorphisms when onto; neither a smooth homeomorphism (cubing on the line) nor a local
diffeomorphism (two points onto one) need be one. Open
embeddings of structured manifolds are, for `StMan = Man`, the smooth open embeddings; they
contain the isomorphisms, compose, are monomorphisms, are isomorphisms when onto, exist over
every open subset of the reduction and make up the covering sieves, and a cartesian arrow whose
reduction is merely an embedding is not one. The model projection `ι(ℝᵈ) × U → U` is a
submersion with `d`-dimensional fibres, a submersion has this form near every point and reduces
to a submersion of manifolds, whose pullbacks are fibre products on tangent spaces; the
inclusion of a point in the line is not a submersion, the dimension of the fibres is
determined on a one-point source, two points over a point are a submersion that is a
projection only near each point, and the inclusion of one of two points is a submersion that is
not onto. The structured cartesian spaces contain the point and the
line and not the empty manifold, and are closed under isomorphism; the total space of an object
of `FEmb_d` is its source, which need not be cartesian. The objects of `FEmb_d` contain the model
projections and two points over the point, and neither a point in the line nor a submersion
over two points. Fibrewise open embeddings do not depend on the pullback chosen, are over a
fixed base the open embeddings of total spaces, and are injective on fibres for `StMan = Man`:
one of two points over the point includes, the two points do not fold onto the point, and the
line over itself maps to the point over itself without being injective. The morphisms of
`FEmb_d` contain the fibrewise open embeddings and, where the pullbacks exist, nothing else.
For the manifolds they are the maps that restrict to open embeddings of the fibres, and a covering
family of `FEmb_0` reaches every point of the total space. Open embeddings and cartesian objects
are also tested for reductions that forget everything but a fixed manifold.
-/

namespace StructuredManifoldSite.SiteSanity

open CategoryTheory Limits Topology TopologicalSpace SmallSmoothManifoldCat.Sanity
  SmallSmoothManifoldCat.SmallSanity StructuredManifoldSite.Sanity
open scoped Manifold ContDiff

noncomputable section

/-! ### The open-cover topology on manifolds -/

/-- The covering sieves on a manifold are those whose open embeddings together reach every
point. -/
theorem mem_grothendieckTopology_iff (X : SmallSmoothManifoldCat) (S : Sieve X) :
    S ∈ SmallSmoothManifoldCat.grothendieckTopology X ↔
      ∀ p : X, ∃ (V : SmallSmoothManifoldCat) (u : V ⟶ X),
        S u ∧ Manifold.IsSmoothOpenEmbedding u ∧ p ∈ Set.range u := by
  constructor
  · intro covering
    exact isLocallyOpen_of_mem covering
  · intro reached
    -- it is enough to look at the sieve generated by the open embeddings in `S`
    let E : Presieve X := fun V => {u | S u ∧ Manifold.IsSmoothOpenEmbedding u}
    have generated : Sieve.generate E ∈ SmallSmoothManifoldCat.grothendieckTopology X := by
      refine Precoverage.generate_mem_toGrothendieck ⟨fun V u u_mem => u_mem.2, fun p => ?_⟩
      obtain ⟨V, u, u_mem, u_open, p_mem⟩ := reached p
      exact ⟨V, u, ⟨u_mem, u_open⟩, p_mem⟩
    refine GrothendieckTopology.superset_covering _ ?_ generated
    rw [Sieve.generate_le_iff]
    exact fun V u u_mem => u_mem.1

/-- A manifold is covered by the empty sieve if and only if it is empty. -/
theorem bot_mem_grothendieckTopology_iff (X : SmallSmoothManifoldCat) :
    (⊥ : Sieve X) ∈ SmallSmoothManifoldCat.grothendieckTopology X ↔ IsEmpty X := by
  rw [mem_grothendieckTopology_iff]
  constructor
  · refine fun reached => ⟨fun p => ?_⟩
    obtain ⟨V, u, u_mem, -⟩ := reached p
    exact u_mem
  · exact fun no_points p => (no_points.false p).elim

/-- Covering families are open covers: the sieve generated by the inclusions of some open subsets
of a manifold is covering if and only if the union of these subsets is the manifold. -/
theorem generate_subIncl_mem_iff (X : SmallSmoothManifoldCat) {ι : Type} (V : ι → Opens X) :
    Sieve.generate (Presieve.ofArrows (fun j => subObj X (V j)) fun j => subIncl X (V j)) ∈
      SmallSmoothManifoldCat.grothendieckTopology X ↔ ⨆ j, V j = ⊤ := by
  constructor
  · intro covering
    have reached := (mem_grothendieckTopology_iff X _).1 covering
    refine eq_top_iff.2 fun p _ => ?_
    obtain ⟨W, u, ⟨Y, g, k, ⟨j⟩, rfl⟩, -, w, rfl⟩ := reached p
    refine Opens.mem_iSup.2 ⟨j, ?_⟩
    exact (subDiffeo X (V j) (g w)).2
  · intro union_top
    refine Precoverage.generate_mem_toGrothendieck ⟨?_, fun p => ?_⟩
    · rintro W u ⟨j⟩
      exact subIncl_isOpenEmbedding X (V j)
    · have p_mem : p ∈ ⨆ j, V j := by
        rw [union_top]
        exact Opens.mem_top p
      obtain ⟨j, p_mem_j⟩ := Opens.mem_iSup.1 p_mem
      exact ⟨_, subIncl X (V j), ⟨j⟩, mem_range_subIncl X (V j) p_mem_j⟩

/-- The real line has no open singletons. -/
theorem not_isOpen_singleton_realLine (r : realLine) :
    ¬ IsOpen ({r} : Set realLine) := by
  intro r_open
  have image_open : IsOpen ((fun s : realLine => (s.1 : ℝ)) '' {r}) :=
    isHomeomorph_realLine_val.isOpenMap _ r_open
  rw [Set.image_singleton] at image_open
  exact not_isOpen_singleton _ image_open

/-- The sieve generated by all points of the real line is not covering, although the points are
jointly surjective: covering families consist of open embeddings. -/
theorem generate_pt_not_mem_grothendieckTopology : Sieve.generate
      (Presieve.ofArrows (fun _ : realLine => point) fun r => pt r)
      ∉ SmallSmoothManifoldCat.grothendieckTopology realLine := by
  intro covering
  have reached := (mem_grothendieckTopology_iff realLine _).1 covering
  obtain ⟨V, u, ⟨Y, g, k, ⟨r⟩, rfl⟩, u_open, w, -⟩ := reached (realLineDiffeomorph.symm 0)
  have one_value : Set.range (g ≫ pt r) = {r} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨w, rfl⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    rfl
  have range_open := u_open.1.isOpen_range
  exact not_isOpen_singleton_realLine r (one_value ▸ range_open)

/-- Joint surjectivity does not make a sieve covering. -/
theorem exists_jointly_surjective_not_mem_grothendieckTopology : ∃ (X : SmallSmoothManifoldCat)
    (S : Sieve X),
      (∀ p : X, ∃ (V : SmallSmoothManifoldCat) (u : V ⟶ X), S u ∧ p ∈ Set.range u) ∧
        S ∉ SmallSmoothManifoldCat.grothendieckTopology X := by
  refine ⟨realLine, _, fun r => ?_, generate_pt_not_mem_grothendieckTopology⟩
  exact ⟨point, pt r, Sieve.le_generate _ _ _ ⟨r⟩, default, rfl⟩

/-- There is a manifold that the empty sieve does not cover. -/
theorem exists_bot_not_mem_grothendieckTopology : ∃ X : SmallSmoothManifoldCat,
    (⊥ : Sieve X) ∉ SmallSmoothManifoldCat.grothendieckTopology X := by
  refine ⟨point, fun covering => ?_⟩
  have no_points := (bot_mem_grothendieckTopology_iff point).1 covering
  exact no_points.false default

/-! ### Open embeddings of structured manifolds -/

/-- When `StMan = Man` and `ℜ` is the identity functor, all arrows are cartesian. -/
theorem isStronglyCartesian_manSite {A B : SmallSmoothManifoldCat} (u : A ⟶ B) :
    manSite.reduction.IsStronglyCartesian (manSite.reduction.map u) u := by
  change (𝟭 SmallSmoothManifoldCat).IsStronglyCartesian u u
  exact
    { toIsHomLift := IsHomLift.map (𝟭 _) u
      universal_property' := fun {_} v w _ => by
        refine ⟨v, ⟨IsHomLift.map (𝟭 _) v, IsHomLift.eq_of_isHomLift (𝟭 _) (v ≫ u) w⟩, ?_⟩
        rintro t ⟨_, _⟩
        exact (IsHomLift.eq_of_isHomLift (𝟭 _) v t).symm }

/-- When `StMan = Man` and `ℜ` is the identity functor, an open embedding is the same as a smooth
open embedding of manifolds, that is, a local diffeomorphism which is injective and open. -/
theorem isOpenEmbedding_manSite_iff {A B : SmallSmoothManifoldCat} (u : A ⟶ B) :
    StructuredManifoldSite.IsOpenEmbedding (S := manSite) u ↔ Topology.IsOpenEmbedding u ∧
      _root_.IsLocalDiffeomorph (𝓡 A.dim) (𝓡 B.dim) ∞ u :=
  manSite_isOpenEmbedding_iff u

/-- Every isomorphism is an open embedding. -/
theorem isOpenEmbedding_of_isIso {S : StructuredManifoldSite} {A B : S.C} (u : A ⟶ B) [IsIso u] :
    StructuredManifoldSite.IsOpenEmbedding u :=
  StructuredManifoldSite.Sanity.isOpenEmbedding_of_isIso u

/-- The composite of two open embeddings is an open embedding. -/
theorem isOpenEmbedding_comp {S : StructuredManifoldSite} {A B D : S.C}
    {u : A ⟶ B} {v : B ⟶ D} (u_open : StructuredManifoldSite.IsOpenEmbedding u)
    (v_open : StructuredManifoldSite.IsOpenEmbedding v) :
    StructuredManifoldSite.IsOpenEmbedding (u ≫ v) :=
  isOpenEmbedding_comp_of u_open v_open

/-- Composing an open embedding with isomorphisms on both sides gives an open embedding. -/
theorem isOpenEmbedding_iso_comp_iso {S : StructuredManifoldSite} {A A₁ B B₁ : S.C}
    (i : A₁ ≅ A) (j : B ≅ B₁) {u : A ⟶ B}
    (u_open : StructuredManifoldSite.IsOpenEmbedding u) :
    StructuredManifoldSite.IsOpenEmbedding (i.hom ≫ u ≫ j.hom) :=
  isOpenEmbedding_comp (isOpenEmbedding_of_isIso i.hom)
    (isOpenEmbedding_comp u_open (isOpenEmbedding_of_isIso j.hom))

/-- An open embedding is a monomorphism: its reduction is injective, so two arrows with the same
composite have the same reduction, and cartesianness then makes them equal. -/
theorem mono_of_isOpenEmbedding {S : StructuredManifoldSite} {A B : S.C} {u : A ⟶ B}
    (u_open : StructuredManifoldSite.IsOpenEmbedding u) : Mono u := by
  have cartesian := u_open.1
  constructor
  intro Z a b same
  have same_composite : S.reduction.map a ≫ S.reduction.map u =
      S.reduction.map b ≫ S.reduction.map u :=
    calc S.reduction.map a ≫ S.reduction.map u
        = S.reduction.map (a ≫ u) := (S.reduction.map_comp a u).symm
      _ = S.reduction.map (b ≫ u) := by rw [same]
      _ = S.reduction.map b ≫ S.reduction.map u := S.reduction.map_comp b u
  have same_reduction : S.reduction.map a = S.reduction.map b := by
    refine ContMDiffMap.ext fun p => u_open.2.1.injective ?_
    exact congrArg (fun k : S.reduction.obj Z ⟶ S.reduction.obj B => k p) same_composite
  have b_lift : S.reduction.IsHomLift (S.reduction.map a) b := by
    rw [same_reduction]
    infer_instance
  have composite := S.reduction.map_comp a u
  have a_uniq := Functor.IsStronglyCartesian.map_uniq S.reduction (S.reduction.map u) u composite
    (a ≫ u) a rfl
  have b_uniq := Functor.IsStronglyCartesian.map_uniq S.reduction (S.reduction.map u) u composite
    (a ≫ u) b same.symm
  exact a_uniq.trans b_uniq.symm

/-- If the reduction of an open embedding is onto, the open embedding is invertible. -/
theorem isIso_of_isOpenEmbedding_of_surjective {S : StructuredManifoldSite} {A B : S.C}
    {u : A ⟶ B} (u_open : StructuredManifoldSite.IsOpenEmbedding u)
    (onto : Function.Surjective (S.reduction.map u)) : IsIso u := by
  have cartesian := u_open.1
  have monic := mono_of_isOpenEmbedding u_open
  let θ := u_open.2.2.diffeomorphOfBijective ⟨u_open.2.1.injective, onto⟩
  let back : S.reduction.obj B ⟶ S.reduction.obj A :=
    (⟨θ.symm, θ.symm.contMDiff⟩ : C^∞⟮𝓡 (S.reduction.obj B).dim, S.reduction.obj B;
      𝓡 (S.reduction.obj A).dim, S.reduction.obj A⟯)
  have back_section : 𝟙 (S.reduction.obj B) = back ≫ S.reduction.map u :=
    ContMDiffMap.ext fun q => (θ.apply_symm_apply q).symm
  let r : B ⟶ A :=
    Functor.IsStronglyCartesian.map S.reduction (S.reduction.map u) u back_section (𝟙 B)
  have r_section : r ≫ u = 𝟙 B :=
    Functor.IsStronglyCartesian.fac S.reduction (S.reduction.map u) u back_section (𝟙 B)
  refine ⟨r, (cancel_mono u).1 ?_, r_section⟩
  rw [Category.assoc, r_section, Category.comp_id, Category.id_comp]

/-- Given an open subset of the reduction of a structured manifold, some open embedding of
structured manifolds has a reduction with exactly this image. -/
theorem exists_isOpenEmbedding_range_eq {S : StructuredManifoldSite} (A : S.C)
    (V : Opens (S.reduction.obj A)) :
    ∃ (B : S.C) (u : B ⟶ A),
      StructuredManifoldSite.IsOpenEmbedding u ∧ Set.range (S.reduction.map u) = V := by
  obtain ⟨B, u, u_open, same_range⟩ :=
    exists_isOpenEmbedding_lift (subIncl _ V) (subIncl_isOpenEmbedding _ V)
  refine ⟨B, u, u_open, same_range.trans ?_⟩
  refine Set.ext fun p => ⟨?_, fun p_mem => mem_range_subIncl _ V p_mem⟩
  rintro ⟨v, rfl⟩
  exact (subDiffeo _ V v).2

/-- Covering sieves in terms of local sections: a sieve on a structured manifold covers if and
only if each point of the reduction has an open neighbourhood over which the reduction of a
member of the sieve admits a section. -/
theorem mem_topology_iff_exists_section {S : StructuredManifoldSite} {A : S.C} (R : Sieve A) :
    R ∈ S.topology A ↔ ∀ p : S.reduction.obj A,
      ∃ (M : SmallSmoothManifoldCat) (u : M ⟶ S.reduction.obj A),
        Manifold.IsSmoothOpenEmbedding u ∧ p ∈ Set.range u ∧
          ∃ (B : S.C) (v : B ⟶ A) (s : M ⟶ S.reduction.obj B),
            R v ∧ s ≫ S.reduction.map v = u := by
  rw [S.mem_topology_iff]
  refine (mem_grothendieckTopology_iff _ _).trans (forall_congr' fun p => ⟨?_, ?_⟩)
  · rintro ⟨M, u, ⟨B, v, s, v_mem, rfl⟩, u_open, p_mem⟩
    exact ⟨M, _, u_open, p_mem, B, v, s, v_mem, rfl⟩
  · rintro ⟨M, u, u_open, p_mem, B, v, s, v_mem, rfl⟩
    exact ⟨M, _, ⟨B, v, s, v_mem, rfl⟩, u_open, p_mem⟩

/-- A family of arrows is covering if and only if the family of its reductions is. -/
theorem generate_mem_topology_iff_map {S : StructuredManifoldSite} {A : S.C} (F : Presieve A) :
    Sieve.generate F ∈ S.topology A ↔ Sieve.generate (F.map S.reduction) ∈
      SmallSmoothManifoldCat.grothendieckTopology (S.reduction.obj A) := by
  rw [Sieve.generate_map_eq_functorPushforward, S.mem_topology_iff]

/-- A family of open embeddings of structured manifolds is covering as soon as the images of the
reductions exhaust the reduction of the target. -/
theorem generate_mem_topology_of_isOpenEmbedding (S : StructuredManifoldSite) (A : S.C)
    (F : Presieve A)
    (all_open : ∀ ⦃B⦄ (u : B ⟶ A), F u → StructuredManifoldSite.IsOpenEmbedding u)
    (reached : ∀ p : S.reduction.obj A, ∃ (B : S.C) (u : B ⟶ A),
      F u ∧ p ∈ Set.range (S.reduction.map u)) :
    Sieve.generate F ∈ S.topology A :=
  generate_mem_topology F all_open reached

/-- An arrow whose reduction is an isomorphism covers by itself; it need not be cartesian. -/
theorem singleton_mem_topology_of_isIso_map {S : StructuredManifoldSite} {A B : S.C} (u : B ⟶ A)
    [IsIso (S.reduction.map u)] :
    Sieve.generate (Presieve.singleton u) ∈ S.topology A := by
  rw [generate_mem_topology_iff_map]
  apply GrothendieckTopology.covering_of_eq_top
  apply Sieve.id_mem_iff_eq_top.mp
  exact ⟨_, inv (S.reduction.map u), S.reduction.map u, Presieve.map.of Presieve.singleton.mk,
    IsIso.inv_hom_id _⟩

/-- No point of the real line is included by an open embedding. -/
theorem not_isOpenEmbedding_pt (r : realLine) :
    ¬ StructuredManifoldSite.IsOpenEmbedding (S := manSite) (pt r) := by
  intro pt_open
  have one_value : Set.range (pt r) = {r} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨default, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    rfl
  have range_open : IsOpen (Set.range (pt r)) :=
    ((manSite_isOpenEmbedding_iff _).1 pt_open).1.isOpen_range
  exact not_isOpen_singleton_realLine r (one_value ▸ range_open)

/-- Collapsing the real line to the point is not an open embedding, for want of injectivity. -/
theorem not_isOpenEmbedding_from_realLine (u : realLine ⟶ point) :
    ¬ StructuredManifoldSite.IsOpenEmbedding (S := manSite) u := by
  intro u_open
  have one_to_one := ((manSite_isOpenEmbedding_iff _).1 u_open).1.injective
  have same_point : realLineDiffeomorph.symm 0 = realLineDiffeomorph.symm 1 :=
    one_to_one (Subsingleton.elim _ _)
  exact absurd (realLineDiffeomorph.symm.injective same_point) zero_ne_one

/-- There is a cartesian arrow that reduces to a topological embedding without being an open
embedding. -/
theorem exists_isStronglyCartesian_isEmbedding_not_isOpenEmbedding : ∃ (T : StructuredManifoldSite)
    (A B : T.C) (u : A ⟶ B),
      T.reduction.IsStronglyCartesian (T.reduction.map u) u ∧
        Topology.IsEmbedding (T.reduction.map u) ∧
          ¬ StructuredManifoldSite.IsOpenEmbedding u := by
  have origin_embedding : Topology.IsEmbedding (pt (realLineDiffeomorph.symm 0)) :=
    Topology.IsEmbedding.of_subsingleton _
  exact ⟨manSite, point, realLine, pt (realLineDiffeomorph.symm 0),
    isStronglyCartesian_manSite _, origin_embedding, not_isOpenEmbedding_pt _⟩

/-! ### Submersions with `d`-dimensional fibres -/

/-- The model case: if `F` is diffeomorphic to `ℝᵏ` and `W` is a structured cartesian space, then
`ι(F) × W → W` is a submersion whose fibres have dimension `k`. -/
theorem isSubmersion_snd (S : StructuredManifoldSite) (k : ℕ) (F : SmallSmoothManifoldCat)
    (F_model : F.IsDiffeomorphicEuclidean k) (W : S.C) (W_cartesian : S.cartesian W) :
    StructuredManifoldSite.IsSubmersion k (prod.snd : S.embedding.obj F ⨯ W ⟶ W) := by
  have everything := S.topology.top_mem (S.embedding.obj F ⨯ W)
  refine S.topology.superset_covering ?_ everything
  intro V a _
  exact ⟨_, a, 𝟙 _,
    ⟨isOpenEmbedding_of_isIso _, F, W, 𝟙 W, Iso.refl _, F_model, W_cartesian,
      isOpenEmbedding_of_isIso _, by simp⟩,
    Category.comp_id a⟩

/-- Local form of a submersion with `k`-dimensional fibres: each point of the source is reached by
an open embedding on which the submersion becomes, after an isomorphism, a projection
`ι(F) × W → W` composed with an open embedding of `W` into the target; here `F` is diffeomorphic
to `ℝᵏ` and `W` is a structured cartesian space. -/
theorem exists_local_model_of_isSubmersion {S : StructuredManifoldSite} {k : ℕ} {A B : S.C}
    {u : A ⟶ B} (u_sub : StructuredManifoldSite.IsSubmersion k u) (p : S.reduction.obj A) :
    ∃ (G : S.C) (i : G ⟶ A) (F : SmallSmoothManifoldCat) (W : S.C) (j : W ⟶ B)
      (θ : G ≅ S.embedding.obj F ⨯ W), StructuredManifoldSite.IsOpenEmbedding i ∧
        p ∈ Set.range (S.reduction.map i) ∧ F.IsDiffeomorphicEuclidean k ∧ S.cartesian W ∧
          StructuredManifoldSite.IsOpenEmbedding j ∧ i ≫ u = θ.hom ≫ prod.snd ≫ j := by
  obtain ⟨Z, c, c_mem, z, rfl⟩ := exists_mem_range_of_mem u_sub p
  obtain ⟨G, l, i, ⟨i_open, F, W, j, θ, F_model, W_cartesian, j_open, square⟩, rfl⟩ := c_mem
  refine ⟨G, i, F, W, j, θ, i_open, ⟨S.reduction.map l z, ?_⟩, F_model, W_cartesian, j_open,
    square⟩
  rw [S.reduction.map_comp]
  rfl

/-- Reducing a submersion with `k`-dimensional fibres yields a submersion of manifolds, again with
`k`-dimensional fibres. -/
theorem isSubmersion_manSite_reduction_map {S : StructuredManifoldSite} {k : ℕ} {A B : S.C}
    {u : A ⟶ B} (u_sub : StructuredManifoldSite.IsSubmersion k u) :
    StructuredManifoldSite.IsSubmersion (S := manSite) k (S.reduction.map u) :=
  isSubmersion_reduction_map u_sub

/-- The local form in the case `StMan = Man`: each point of the source of a submersion with
`k`-dimensional fibres is reached by a smooth open embedding on which the submersion becomes,
after a diffeomorphism, a projection `F × W → W` composed with a smooth open embedding of `W`
into the target; here `F` is diffeomorphic to `ℝᵏ` and `W` to `ℝⁿ` for some `n`. -/
theorem exists_local_model_of_isSubmersion_manSite {k : ℕ} {A B : SmallSmoothManifoldCat}
    {u : A ⟶ B} (u_sub : StructuredManifoldSite.IsSubmersion (S := manSite) k u) (p : A) :
    ∃ (G : SmallSmoothManifoldCat) (i : G ⟶ A) (F W : SmallSmoothManifoldCat) (j : W ⟶ B)
      (θ : G ≅ (F ⨯ W : SmallSmoothManifoldCat)), Manifold.IsSmoothOpenEmbedding i ∧
        p ∈ Set.range i ∧ F.IsDiffeomorphicEuclidean k ∧
          SmallSmoothManifoldCat.IsCartesian (𝟭 _) W ∧
            Manifold.IsSmoothOpenEmbedding j ∧ i ≫ u = θ.hom ≫ prod.snd ≫ j := by
  obtain ⟨G, i, F, W, j, θ, i_open, p_mem, F_model, W_cartesian, j_open, square⟩ :=
    exists_local_model_of_isSubmersion (S := manSite) u_sub p
  have i_smooth := (manSite_isOpenEmbedding_iff i).1 i_open
  have j_smooth := (manSite_isOpenEmbedding_iff j).1 j_open
  exact ⟨G, i, F, W, j, θ, i_smooth, p_mem, F_model, W_cartesian, j_smooth, square⟩

/-- In the case `StMan = Man`, pulling back a submersion gives a fibre product of tangent spaces:
at a point of the pullback, each vector killed by the differential of the submersion comes from a
vector killed by the differential of the opposite projection. -/
theorem exists_mem_ker_mfderiv_eq (k : ℕ) {Q A B D : SmallSmoothManifoldCat}
    {a : Q ⟶ A} {b : Q ⟶ B} {u : A ⟶ D} {v : B ⟶ D} (square : IsPullback a b u v)
    (u_sub : StructuredManifoldSite.IsSubmersion (S := manSite) k u) (z : Q) :
    ∀ ξ ∈ LinearMap.ker (mfderiv (𝓡 A.dim) (𝓡 D.dim) u (a z)).toLinearMap,
      ∃ ζ ∈ LinearMap.ker (mfderiv (𝓡 Q.dim) (𝓡 B.dim) b z).toLinearMap,
        mfderiv (𝓡 Q.dim) (𝓡 A.dim) a z ζ = ξ := by
  intro ξ ξ_ker
  obtain ⟨ζ, ζ_ker, ζ_image⟩ :=
    exists_mfderiv_eq k square u_sub z ξ (LinearMap.mem_ker.1 ξ_ker)
  refine ⟨ζ, ?_, ζ_image⟩
  exact LinearMap.mem_ker.2 ζ_ker

/-- A morphism out of the point is the inclusion of its value. -/
theorem pt_default {A : SmallSmoothManifoldCat} (u : point ⟶ A) : pt (u default) = u := by
  refine ContMDiffMap.ext fun p => ?_
  exact congrArg u (Subsingleton.elim default p)

/-- Any two points of two manifolds are the components of a point of the product. -/
theorem exists_fst_eq_snd_eq {A B : SmallSmoothManifoldCat} (a : A) (b : B) :
    ∃ p : (A ⨯ B : SmallSmoothManifoldCat),
      (prod.fst : A ⨯ B ⟶ A) p = a ∧ (prod.snd : A ⨯ B ⟶ B) p = b := by
  refine ⟨prod.lift (pt a) (pt b) default, ?_, ?_⟩
  · exact congrArg (fun k : point ⟶ A => k default) (prod.lift_fst (pt a) (pt b))
  · exact congrArg (fun k : point ⟶ B => k default) (prod.lift_snd (pt a) (pt b))

/-- Two points of a product of manifolds with the same components are equal. -/
theorem prod_ext {A B : SmallSmoothManifoldCat} {p q : (A ⨯ B : SmallSmoothManifoldCat)}
    (same_fst : (prod.fst : A ⨯ B ⟶ A) p = (prod.fst : A ⨯ B ⟶ A) q)
    (same_snd : (prod.snd : A ⨯ B ⟶ B) p = (prod.snd : A ⨯ B ⟶ B) q) : p = q := by
  have same_pt : pt p = pt q := by
    apply Limits.prod.hom_ext
    · rw [pt_comp, pt_comp, same_fst]
    · rw [pt_comp, pt_comp, same_snd]
  exact congrArg (fun k : point ⟶ (A ⨯ B : SmallSmoothManifoldCat) => k default) same_pt

/-- The one-point manifold is a copy of `ℝ⁰`. -/
theorem point_isDiffeomorphicEuclidean :
    point.IsDiffeomorphicEuclidean 0 :=
  ⟨⟨⟨fun _ => 0, fun _ => default, fun p => Subsingleton.elim _ p,
    fun v => Subsingleton.elim _ v⟩, contMDiff_const, contMDiff_const⟩⟩

/-- A manifold diffeomorphic to a euclidean space of positive dimension has at least two
points. -/
theorem exists_ne_of_isDiffeomorphicEuclidean
    {M : SmallSmoothManifoldCat} {d : ℕ} (M_model : M.IsDiffeomorphicEuclidean (d + 1)) :
    ∃ a b : M, a ≠ b := by
  rcases M_model with ⟨chart⟩
  obtain ⟨v, w, v_ne_w⟩ := exists_pair_ne (EuclideanSpace ℝ (Fin (d + 1)))
  refine ⟨chart.symm v, chart.symm w, fun same => v_ne_w ?_⟩
  exact chart.symm.injective same

/-- If the source of a submersion of manifolds is a single point, then the fibres have dimension
`0` and the image is open. -/
theorem eq_zero_and_isOpen_range_of_isSubmersion
    {X B : SmallSmoothManifoldCat} [Subsingleton X] [Nonempty X] {k : ℕ} {u : X ⟶ B}
    (u_sub : StructuredManifoldSite.IsSubmersion (S := manSite) k u) :
    k = 0 ∧ IsOpen (Set.range u) := by
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨G, i, F, W, j, θ, i_open, ⟨g, -⟩, F_model, -, j_open, square⟩ :=
    exists_local_model_of_isSubmersion_manSite u_sub p
  -- `G` embeds into a point, and `F × W` is isomorphic to `G`.
  have i_injective : Function.Injective i := i_open.1.injective
  have G_single : ∀ a b : G, a = b := fun a b => i_injective (Subsingleton.elim _ _)
  have back : ∀ y : (F ⨯ W : SmallSmoothManifoldCat), θ.hom (θ.inv y) = y := fun y =>
    congrArg (fun h : (F ⨯ W : SmallSmoothManifoldCat) ⟶ _ => h y) θ.inv_hom_id
  have product_single : ∀ y z : (F ⨯ W : SmallSmoothManifoldCat), y = z := by
    intro y z
    rw [← back y, ← back z, G_single (θ.inv y) (θ.inv z)]
  let f₀ : F := (prod.fst : F ⨯ W ⟶ F) (θ.hom g)
  let w₀ : W := (prod.snd : F ⨯ W ⟶ W) (θ.hom g)
  -- So `F` and `W` have one point each.
  have F_single : ∀ a b : F, a = b := by
    intro a b
    obtain ⟨y, y_fst, -⟩ := exists_fst_eq_snd_eq a w₀
    obtain ⟨z, z_fst, -⟩ := exists_fst_eq_snd_eq b w₀
    rw [← y_fst, ← z_fst, product_single y z]
  have W_single : ∀ a b : W, a = b := by
    intro a b
    obtain ⟨y, -, y_snd⟩ := exists_fst_eq_snd_eq f₀ a
    obtain ⟨z, -, z_snd⟩ := exists_fst_eq_snd_eq f₀ b
    rw [← y_snd, ← z_snd, product_single y z]
  have k_zero : k = 0 := by
    rcases k with _ | m
    · rfl
    · obtain ⟨a, b, a_ne_b⟩ := exists_ne_of_isDiffeomorphicEuclidean F_model
      exact (a_ne_b (F_single a b)).elim
  -- The only value of `u` is the only value of the open embedding `j`.
  have at_g := congrArg (fun h : G ⟶ B => h g) square
  have value : u (i g) = j w₀ := at_g
  have same_range : Set.range j = Set.range u := by
    refine Set.ext fun b => Iff.intro ?_ ?_
    · rintro ⟨w, rfl⟩
      refine ⟨i g, ?_⟩
      rw [W_single w w₀]
      exact value
    · rintro ⟨q, rfl⟩
      refine ⟨w₀, ?_⟩
      rw [Subsingleton.elim q (i g)]
      exact value.symm
  refine ⟨k_zero, ?_⟩
  rw [← same_range]
  exact j_open.1.isOpen_range

/-- The same for structured manifolds: if the reduction of the source of a submersion is a single
point, the fibres have dimension `0` and the reduced map has open image. -/
theorem eq_zero_and_isOpen_range_of_isSubmersion_of_subsingleton
    {S : StructuredManifoldSite} {A B : S.C}
    [Subsingleton (S.reduction.obj A)] [Nonempty (S.reduction.obj A)]
    {k : ℕ} {u : A ⟶ B} (u_sub : StructuredManifoldSite.IsSubmersion k u) :
    k = 0 ∧ IsOpen (Set.range (S.reduction.map u)) := by
  have reduced_sub := isSubmersion_manSite_reduction_map u_sub
  exact eq_zero_and_isOpen_range_of_isSubmersion reduced_sub

/-- For no `d` is the inclusion of a point into the real line a submersion with `d`-dimensional
fibres. -/
theorem not_isSubmersion_pt (k : ℕ) (r : realLine) :
    ¬ StructuredManifoldSite.IsSubmersion (S := manSite) k (pt r) := by
  intro pt_sub
  have range_open : IsOpen (Set.range (pt r)) :=
    (eq_zero_and_isOpen_range_of_isSubmersion pt_sub).2
  have one_value : Set.range (pt r) = {r} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨default, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    rfl
  exact not_isOpen_singleton_realLine r (one_value ▸ range_open)

/-- The projection `ℝ⁰ × ℝ⁰ → ℝ⁰`, which is the identity of the point, is a submersion with fibres
of dimension `0`, but not with fibres of dimension `1`. -/
theorem isSubmersion_zero_snd_point_and_not_one : StructuredManifoldSite.IsSubmersion
      (S := manSite) 0 (prod.snd : manSite.embedding.obj point ⨯ point ⟶ point) ∧
    ¬ StructuredManifoldSite.IsSubmersion
      (S := manSite) 1 (prod.snd : manSite.embedding.obj point ⨯ point ⟶ point) := by
  have point_cartesian : manSite.cartesian point := ⟨0, point_isDiffeomorphicEuclidean⟩
  refine ⟨isSubmersion_snd manSite 0 point point_isDiffeomorphicEuclidean point
    point_cartesian, fun sub_one => ?_⟩
  have one_point : Subsingleton (point ⨯ point : SmallSmoothManifoldCat) :=
    ⟨fun _ _ => prod_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have some_point : Nonempty (point ⨯ point : SmallSmoothManifoldCat) := by
    obtain ⟨q, -⟩ := exists_fst_eq_snd_eq (default : point) (default : point)
    exact ⟨q⟩
  have dim_zero := (eq_zero_and_isOpen_range_of_isSubmersion
    (X := (point ⨯ point : SmallSmoothManifoldCat)) sub_one).1
  exact Nat.one_ne_zero dim_zero

/-- Being a submersion depends on the dimension of the fibres: there is a morphism that is one for
dimension `0` and fails to be one for dimension `1`. -/
theorem exists_isSubmersion_zero_not_isSubmersion_one : ∃ (T : StructuredManifoldSite)
    (A B : T.C) (u : A ⟶ B), StructuredManifoldSite.IsSubmersion 0 u ∧
      ¬ StructuredManifoldSite.IsSubmersion 1 u := by
  obtain ⟨sub_zero, not_sub_one⟩ := isSubmersion_zero_snd_point_and_not_one
  exact ⟨manSite, _, _, _, sub_zero, not_sub_one⟩

/-! ### Structured cartesian spaces -/

/-- Both the point and the line are cartesian. -/
theorem cartesian_point_and_line : manSite.cartesian point ∧ manSite.cartesian line := by
  constructor
  · exact ⟨0, point_isDiffeomorphicEuclidean⟩
  · exact ⟨1, line_isDiffeomorphicEuclidean⟩

/-- Structured cartesian spaces have nonempty reduction. -/
theorem nonempty_of_cartesian {S : StructuredManifoldSite} {A : S.C}
    (A_cartesian : S.cartesian A) : Nonempty (S.reduction.obj A) := by
  rcases A_cartesian with ⟨_, ⟨chart⟩⟩
  exact ⟨chart.symm 0⟩

/-- Being a structured cartesian space is invariant under isomorphism. -/
theorem cartesian_of_iso {S : StructuredManifoldSite} {A B : S.C} (θ : A ≅ B)
    (A_cartesian : S.cartesian A) : S.cartesian B := by
  rcases A_cartesian with ⟨n, ⟨chart⟩⟩
  let ρ := S.reduction.mapIso θ
  have on_source : ∀ a : S.reduction.obj A, ρ.inv (ρ.hom a) = a := fun a =>
    congrArg (fun h : S.reduction.obj A ⟶ S.reduction.obj A => h a) ρ.hom_inv_id
  have on_target : ∀ b : S.reduction.obj B, ρ.hom (ρ.inv b) = b := fun b =>
    congrArg (fun h : S.reduction.obj B ⟶ S.reduction.obj B => h b) ρ.inv_hom_id
  let reduced : Diffeomorph (𝓡 (S.reduction.obj B).dim)
      (𝓡 (S.reduction.obj A).dim) (S.reduction.obj B) (S.reduction.obj A) ∞ :=
    ⟨⟨ρ.inv, ρ.hom, on_target, on_source⟩, ρ.inv.2, ρ.hom.2⟩
  exact ⟨n, ⟨reduced.trans chart⟩⟩

/-- Manifolds diffeomorphic to `ℝⁿ` become structured cartesian spaces under the embedding `ι`. -/
theorem cartesian_embedding_obj (S : StructuredManifoldSite)
    {F : SmallSmoothManifoldCat} {k : ℕ} (F_model : F.IsDiffeomorphicEuclidean k) :
    S.cartesian (S.embedding.obj F) := by
  have reduced_model :
      (S.reduction.obj (S.embedding.obj F)).IsDiffeomorphicEuclidean k := by
    have back_to_F := Functor.congr_obj S.embedding_comp_reduction F
    change S.reduction.obj (S.embedding.obj F) = F at back_to_F
    rw [back_to_F]
    exact F_model
  exact ⟨k, reduced_model⟩

/-- Some structured manifold is not a structured cartesian space, for instance the empty
manifold. -/
theorem exists_not_cartesian :
    ∃ (T : StructuredManifoldSite) (A : T.C), ¬ T.cartesian A := by
  obtain ⟨E, E_set, -⟩ := exists_set_eq_empty 0
  have no_point : IsEmpty (SmallSmoothManifoldCat.Pts E.set) := by
    rw [E_set]
    exact isEmpty_pts_empty
  refine ⟨manSite, E, fun E_cartesian => ?_⟩
  exact (nonempty_of_cartesian (S := manSite) E_cartesian).elim fun p => no_point.false p

/-- There is a structured manifold with empty reduction, and it is not a structured cartesian
space: every `ℝⁿ` has a point, whereas an open subset of it may have none. -/
theorem exists_isEmpty_not_cartesian : ∃ (T : StructuredManifoldSite) (A : T.C),
    IsEmpty (T.reduction.obj A) ∧ ¬ T.cartesian A := by
  obtain ⟨E, E_set, -⟩ := exists_set_eq_empty 0
  have no_point : IsEmpty (SmallSmoothManifoldCat.Pts E.set) := by
    rw [E_set]
    exact isEmpty_pts_empty
  refine ⟨manSite, E, no_point, fun E_cartesian => ?_⟩
  obtain ⟨p⟩ := nonempty_of_cartesian (S := manSite) E_cartesian
  exact no_point.false p

/-- Every `ℝⁿ` is allowed as a reduction: there are structured cartesian spaces over a one-point
manifold and others over a manifold with several points. -/
theorem exists_cartesian_subsingleton_and_nontrivial :
    (∃ (T : StructuredManifoldSite) (A : T.C),
        T.cartesian A ∧ Subsingleton (T.reduction.obj A)) ∧
      ∃ (T : StructuredManifoldSite) (A : T.C),
        T.cartesian A ∧ Nontrivial (T.reduction.obj A) := by
  obtain ⟨point_cartesian, line_cartesian⟩ := cartesian_point_and_line
  have one_point : Subsingleton point := inferInstance
  have more_points : Nontrivial line :=
    ⟨exists_ne_of_isDiffeomorphicEuclidean (d := 0) line_isDiffeomorphicEuclidean⟩
  exact ⟨⟨manSite, point, point_cartesian, one_point⟩,
    ⟨manSite, line, line_cartesian, more_points⟩⟩

/-- The category `StCart` has an object for some site of structured manifolds. -/
theorem exists_nonempty_stCart :
    ∃ T : StructuredManifoldSite, Nonempty T.StCart := by
  refine ⟨manSite, ⟨⟨point, ?_⟩⟩⟩
  exact cartesian_point_and_line.1

/-- There is an object of `StCart`, and what underlies it is a structured cartesian space. -/
theorem exists_stCart_cartesian :
    ∃ (T : StructuredManifoldSite) (A : T.StCart), T.cartesian A.obj := by
  obtain ⟨T, ⟨A⟩⟩ := exists_nonempty_stCart
  exact ⟨T, A, A.property⟩

/-- `StCart` contains objects with one-point reduction, such as the point, and objects whose
reduction has several points, such as the line. -/
theorem exists_stCart_subsingleton_and_nontrivial :
    (∃ (T : StructuredManifoldSite) (A : T.StCart), Subsingleton (T.reduction.obj A.obj)) ∧
      ∃ (T : StructuredManifoldSite) (A : T.StCart), Nontrivial (T.reduction.obj A.obj) := by
  obtain ⟨⟨T, A, A_cartesian, one_point⟩, ⟨T', B, B_cartesian, more_points⟩⟩ :=
    exists_cartesian_subsingleton_and_nontrivial
  exact ⟨⟨T, ⟨A, A_cartesian⟩, one_point⟩, ⟨T', ⟨B, B_cartesian⟩, more_points⟩⟩

/-- Some structured manifold underlies no object of `StCart`, namely one with empty reduction. -/
theorem exists_isEmpty_forall_stCart_obj_ne : ∃ (T : StructuredManifoldSite) (A : T.C),
    IsEmpty (T.reduction.obj A) ∧ ∀ B : T.StCart, B.obj ≠ A := by
  obtain ⟨T, A, no_point, not_cartesian⟩ := exists_isEmpty_not_cartesian
  refine ⟨T, A, no_point, fun B same => ?_⟩
  subst same
  exact not_cartesian B.property

/-- The subcategory `StCart` of `StMan` is full: between two of its objects it has the same
morphisms as `StMan`. -/
theorem bijective_stCart_hom {S : StructuredManifoldSite} (A B : S.StCart) :
    Function.Bijective fun u : A ⟶ B => ((ObjectProperty.ι _).map u : A.obj ⟶ B.obj) := by
  constructor
  · exact fun _ _ same => (ObjectProperty.ι _).map_injective same
  · exact fun h => (ObjectProperty.ι _).map_surjective h

/-! ### The total space of an object of `FEmb_d` -/

/-- Under the functor `FEmb_d → StMan`, which takes the source of a submersion, a morphism goes to
its upper component; this forms a commutative square with the component on the bases. -/
theorem total_map_comp_hom (S : StructuredManifoldSite) (k : ℕ) {A B : S.FEmb k} (ψ : A ⟶ B) :
    (FEmb.total S k).map ψ ≫ B.obj.obj.hom = A.obj.obj.hom ≫ ψ.hom.hom.right :=
  Arrow.w ψ.hom.hom

/-- A morphism whose source is an empty manifold is a submersion with `d`-dimensional fibres for
every `d`. -/
theorem isSubmersion_of_isEmpty (k : ℕ) {A B : SmallSmoothManifoldCat} [IsEmpty A]
    (u : A ⟶ B) : StructuredManifoldSite.IsSubmersion (S := manSite) k u := by
  have nothing_covers := (bot_mem_grothendieckTopology_iff A).2 inferInstance
  refine manSite.topology.superset_covering ?_ nothing_covers
  exact fun _ _ impossible => False.elim impossible

/-- An object of `FEmb_d` has a structured cartesian space as its base, but its total space may
fail to be one, as the empty manifold over the point shows. -/
theorem exists_not_cartesian_total : ∃ (T : StructuredManifoldSite) (k : ℕ) (A : T.FEmb k),
    ¬ T.cartesian ((FEmb.total T k).obj A) := by
  obtain ⟨M, M_set, -⟩ := exists_set_eq_empty 0
  have no_point : IsEmpty M := by
    change IsEmpty (SmallSmoothManifoldCat.Pts M.set)
    rw [M_set]
    exact isEmpty_pts_empty
  let collapse : M ⟶ point := isTerminalPoint.from M
  refine ⟨manSite, 0, ⟨⟨Arrow.mk collapse, isSubmersion_of_isEmpty 0 collapse,
    cartesian_point_and_line.1⟩⟩, fun total_cartesian => ?_⟩
  obtain ⟨p⟩ := nonempty_of_cartesian (S := manSite) total_cartesian
  exact no_point.false p

/-! ### Open embeddings of manifolds -/

/-- When `StMan = Man`, open embeddings in the structured sense and open embeddings of manifolds
are the same thing. -/
theorem isOpenEmbedding_manSite_iff_small {A B : SmallSmoothManifoldCat} (u : A ⟶ B) :
    StructuredManifoldSite.IsOpenEmbedding (S := manSite) u ↔ Manifold.IsSmoothOpenEmbedding u :=
  manSite_isOpenEmbedding_iff u

/-- An open subset of a manifold, given the induced smooth structure, includes by an open embedding
of manifolds whose image is the subset itself. -/
theorem small_isOpenEmbedding_subIncl (A : SmallSmoothManifoldCat) (V : Opens A) :
    Manifold.IsSmoothOpenEmbedding (subIncl A V) ∧ Set.range (subIncl A V) = V := by
  refine ⟨subIncl_isOpenEmbedding A V, Set.ext fun p => Iff.intro ?_ ?_⟩
  · rintro ⟨q, rfl⟩
    exact (subDiffeo _ V q).2
  · exact fun p_mem => mem_range_subIncl _ V p_mem

/-- Every isomorphism of `Man`, that is, every diffeomorphism, is an open embedding of
manifolds. -/
theorem small_isOpenEmbedding_of_isIso {A B : SmallSmoothManifoldCat} (u : A ⟶ B) [IsIso u] :
    Manifold.IsSmoothOpenEmbedding u := by
  apply (isOpenEmbedding_manSite_iff_small u).1
  exact @isOpenEmbedding_of_isIso manSite A B u ‹_›

/-- An open embedding of manifolds that is onto has a smooth inverse, so it is a
diffeomorphism. -/
theorem isIso_of_small_isOpenEmbedding_of_surjective {A B : SmallSmoothManifoldCat}
    {u : A ⟶ B} (u_open : Manifold.IsSmoothOpenEmbedding u) (onto : Function.Surjective u) :
    IsIso u := by
  have structured_open := (isOpenEmbedding_manSite_iff_small u).2 u_open
  exact isIso_of_isOpenEmbedding_of_surjective (S := manSite) structured_open onto

/-- A point of the real line does not include by an open embedding of manifolds, since it is not
an open subset. -/
theorem not_small_isOpenEmbedding_pt (r : realLine) :
    ¬ Manifold.IsSmoothOpenEmbedding (pt r) := by
  intro pt_open
  have structured_open := (isOpenEmbedding_manSite_iff_small (pt r)).2 pt_open
  exact not_isOpenEmbedding_pt r structured_open

/-- The smooth map `x ↦ x³` of the real line to itself. -/
def cube :
    realLine ⟶ realLine :=
  ⟨fun x => realLineDiffeomorph.symm (realLineDiffeomorph x ^ 3),
    realLineDiffeomorph.symm.contMDiff.comp <|
      (contMDiff_iff_contDiff.2 <| contDiff_id.pow 3).comp
        realLineDiffeomorph.contMDiff⟩

/-- The map `x ↦ x³` as a homeomorphism of the real line with itself. -/
def cubeHomeomorph :
    realLine ≃ₜ realLine :=
  have onto : Function.Surjective fun t : ℝ => t ^ 3 := by
    have up : Filter.Tendsto (fun t : ℝ => t ^ 3) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop three_ne_zero
    have reflected : Filter.Tendsto (fun t : ℝ => -((-t) ^ 3)) Filter.atBot Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (up.comp Filter.tendsto_neg_atBot_atTop)
    have down : Filter.Tendsto (fun t : ℝ => t ^ 3) Filter.atBot Filter.atBot := by
      refine reflected.congr fun t => ?_
      change -((-t) ^ 3) = t ^ 3
      ring
    exact Continuous.surjective (continuous_pow 3) up down
  realLineDiffeomorph.toHomeomorph.trans <|
    ((Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).orderIsoOfSurjective
      _ onto).toHomeomorph.trans
      realLineDiffeomorph.symm.toHomeomorph

theorem cubeHomeomorph_apply (t : realLine) :
    cubeHomeomorph t = cube t := rfl

/-- Being smooth and a homeomorphism does not make a map an open embedding of manifolds. The
cubing map of the real line is smooth, bijective and a topological open embedding, and yet its
inverse has no derivative at `0`. -/
theorem exists_isOpenEmbedding_surjective_not_small_isOpenEmbedding : ∃
    (A B : SmallSmoothManifoldCat) (u : A ⟶ B), Topology.IsOpenEmbedding u ∧
      Function.Surjective u ∧ ¬ Manifold.IsSmoothOpenEmbedding u := by
  have topological : Topology.IsOpenEmbedding (cube : realLine → realLine) :=
    cubeHomeomorph.isOpenEmbedding
  have onto : Function.Surjective (cube : realLine → realLine) := cubeHomeomorph.surjective
  refine ⟨realLine, realLine, cube, topological, onto, fun smooth_emb => ?_⟩
  -- An open embedding that is onto has a smooth inverse, which here is the cube root.
  let Λ := smooth_emb.2.diffeomorphOfBijective ⟨smooth_emb.1.injective, onto⟩
  have Λ_apply : ∀ x, Λ x = cube x := fun _ => rfl
  let root : ℝ → ℝ := fun t => realLineDiffeomorph (Λ.symm (realLineDiffeomorph.symm t))
  have root_smooth : ContDiff ℝ ∞ root := by
    refine contMDiff_iff_contDiff.1 ?_
    exact realLineDiffeomorph.contMDiff.comp
      (Λ.symm.contMDiff.comp realLineDiffeomorph.symm.contMDiff)
  have root_pow : ∀ t : ℝ, root (t ^ 3) = t := by
    intro t
    have cubed : Λ (realLineDiffeomorph.symm t) = realLineDiffeomorph.symm (t ^ 3) :=
      calc Λ (realLineDiffeomorph.symm t) = cube (realLineDiffeomorph.symm t) := Λ_apply _
        _ = realLineDiffeomorph.symm
              (realLineDiffeomorph (realLineDiffeomorph.symm t) ^ 3) := rfl
        _ = realLineDiffeomorph.symm (t ^ 3) := by rw [realLineDiffeomorph.apply_symm_apply]
    calc root (t ^ 3)
        = realLineDiffeomorph (Λ.symm (realLineDiffeomorph.symm (t ^ 3))) := rfl
      _ = realLineDiffeomorph (Λ.symm (Λ (realLineDiffeomorph.symm t))) := by rw [cubed]
      _ = realLineDiffeomorph (realLineDiffeomorph.symm t) := by rw [Λ.symm_apply_apply]
      _ = t := realLineDiffeomorph.apply_symm_apply t
  -- Cubing has derivative `0` at `0`, so the composite with `root` would have derivative `0` too.
  have flat : HasDerivAt (fun t : ℝ => t ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
  have root_deriv : HasDerivAt root (deriv root 0) ((0 : ℝ) ^ 3) := by
    have root_diff : DifferentiableAt ℝ root 0 :=
      root_smooth.contDiffAt.differentiableAt (by simp)
    have zero_cubed : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [zero_cubed]
    exact root_diff.hasDerivAt
  have composed : HasDerivAt (fun t : ℝ => root (t ^ 3)) (deriv root 0 * 0) 0 :=
    HasDerivAt.comp (h₂ := root) (h := fun t : ℝ => t ^ 3) (0 : ℝ) root_deriv flat
  have identity : HasDerivAt (fun t : ℝ => root (t ^ 3)) 1 0 := by
    rw [show (fun t : ℝ => root (t ^ 3)) = fun t => t from funext root_pow]
    exact hasDerivAt_id' (0 : ℝ)
  have impossible := composed.unique identity
  rw [mul_zero] at impossible
  exact zero_ne_one impossible

/-- The set `{0, 1}` as a discrete manifold of dimension `0`. -/
def twoPoints :
    SmallSmoothManifoldCat :=
  letI : TopologicalSpace
      (SmallSmoothManifoldCat.Pts {0, 1}) := ⊥
  haveI : DiscreteTopology
      (SmallSmoothManifoldCat.Pts {0, 1}) := ⟨rfl⟩
  haveI : Finite (SmallSmoothManifoldCat.Pts {0, 1}) :=
    inferInstanceAs (Finite ({0, 1} : Set ℝ))
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0))
      (SmallSmoothManifoldCat.Pts {0, 1}) := ChartedSpace.ofDiscreteTopology
  haveI : IsManifold (𝓡 0) ∞
      (SmallSmoothManifoldCat.Pts {0, 1}) := IsManifold.of_discreteTopology ∞
  { set := {0, 1}
    dim := 0 }

/-- Local diffeomorphisms are not always open embeddings of manifolds: collapsing the two-point
manifold to the point is a local diffeomorphism that identifies two points. -/
theorem exists_isLocalDiffeomorph_not_small_isOpenEmbedding : ∃ (A B : SmallSmoothManifoldCat)
    (u : A ⟶ B), _root_.IsLocalDiffeomorph (𝓡 A.dim) (𝓡 B.dim) ∞ u ∧
      ¬ Manifold.IsSmoothOpenEmbedding u := by
  have discrete : DiscreteTopology twoPoints := ⟨rfl⟩
  let merge : twoPoints ⟶ point := ContMDiffMap.const default
  refine ⟨twoPoints, point, merge, fun p => ?_, fun smooth_emb => ?_⟩
  · exact ⟨{
      toFun := fun _ => default, invFun := fun _ => p
      source := {p}, target := {default}
      map_source' := fun _ _ => rfl, map_target' := fun _ _ => rfl
      left_inv' := fun _ mem => mem.symm, right_inv' := fun _ mem => mem.symm
      open_source := isOpen_discrete _, open_target := isOpen_discrete _
      contMDiffOn_toFun := contMDiffOn_const, contMDiffOn_invFun := contMDiffOn_const },
      rfl, fun _ _ => rfl⟩
  · have glued : (⟨0, Or.inl rfl⟩ : twoPoints) = ⟨1, Or.inr rfl⟩ :=
      smooth_emb.1.injective rfl
    exact absurd (congrArg Subtype.val glued) zero_ne_one

/-! ### A submersion that is a projection only near each point -/

/-- Each point of the two-point manifold is included by an open embedding of manifolds. -/
theorem small_isOpenEmbedding_pt_twoPoints (p : twoPoints) :
    Manifold.IsSmoothOpenEmbedding (pt p) := by
  have discrete : DiscreteTopology twoPoints := ⟨rfl⟩
  refine ⟨⟨Topology.IsEmbedding.of_subsingleton _, isOpen_discrete _⟩, fun q => ?_⟩
  exact ⟨{
    toFun := fun _ => p, invFun := fun _ => default
    source := {q}, target := {p}
    map_source' := fun _ _ => rfl, map_target' := fun _ _ => Subsingleton.elim _ _
    left_inv' := fun _ _ => Subsingleton.elim _ _, right_inv' := fun _ mem => mem.symm
    open_source := isOpen_discrete _, open_target := isOpen_discrete _
    contMDiffOn_toFun := contMDiffOn_const, contMDiffOn_invFun := contMDiffOn_const },
    rfl, fun _ _ => rfl⟩

/-- The identification of the point with `ι(ℝ⁰) × ℝ⁰`, a product of two points. -/
def pointIsoProd :
    (point : manSite.C) ≅ manSite.embedding.obj point ⨯ point :=
  have all_equal : ∀ u v : (manSite.embedding.obj point ⨯ point : manSite.C) ⟶ point, u = v :=
    fun u v => isTerminalPoint.hom_ext u v
  { hom := prod.lift (𝟙 _) (𝟙 _)
    inv := prod.fst
    hom_inv_id := prod.lift_fst _ _
    inv_hom_id := Limits.prod.hom_ext (all_equal _ _) (all_equal _ _) }

/-- Here the source of a submersion really has to be covered: the two-point manifold maps to the
point by a submersion with `0`-dimensional fibres, because each of its points is a copy of
`ℝ⁰ × ℝ⁰` over the point, but this map is not injective. -/
theorem isSubmersion_zero_twoPoints_and_not_injective (u : twoPoints ⟶ point) :
    StructuredManifoldSite.IsSubmersion (S := manSite) 0 u ∧ ¬ Function.Injective u := by
  refine ⟨?_, fun u_inj => ?_⟩
  · refine (mem_grothendieckTopology_iff twoPoints _).2 fun p => ?_
    have p_open := small_isOpenEmbedding_pt_twoPoints p
    have p_structured := (isOpenEmbedding_manSite_iff_small (pt p)).2 p_open
    refine ⟨point, pt p, ?_, p_open, default, rfl⟩
    refine ⟨point, 𝟙 _, pt p, ⟨p_structured, point, point, 𝟙 _, pointIsoProd,
      point_isDiffeomorphicEuclidean, cartesian_point_and_line.1, ?_,
      isTerminalPoint.hom_ext _ _⟩, Category.id_comp _⟩
    exact isOpenEmbedding_of_isIso (S := manSite) (𝟙 _)
  · have glued : (⟨0, Or.inl rfl⟩ : twoPoints) = ⟨1, Or.inr rfl⟩ :=
      u_inj (Subsingleton.elim _ _)
    exact absurd (congrArg Subtype.val glued) zero_ne_one

/-- Submersions are not always surjective. Including one of two points is a submersion with
`0`-dimensional fibres: its source is a copy of `ℝ⁰ × ℝ⁰` over an open embedding of the point,
whose image leaves out the other point of the base. -/
theorem isSubmersion_zero_pt_twoPoints_and_not_surjective (p : twoPoints) :
    StructuredManifoldSite.IsSubmersion (S := manSite) 0 (pt p) ∧
      ¬ Function.Surjective (pt p) := by
  refine ⟨?_, fun onto => ?_⟩
  · have p_structured := (isOpenEmbedding_manSite_iff_small (pt p)).2
      (small_isOpenEmbedding_pt_twoPoints p)
    refine manSite.topology.superset_covering ?_ (manSite.topology.top_mem _)
    intro W v _
    refine ⟨point, v, 𝟙 _, ⟨isOpenEmbedding_of_isIso (S := manSite) (𝟙 _), point, point, pt p,
      pointIsoProd, point_isDiffeomorphicEuclidean, cartesian_point_and_line.1, p_structured,
      ?_⟩, Category.comp_id v⟩
    change 𝟙 _ ≫ pt p = prod.lift (𝟙 _) (𝟙 _) ≫ prod.snd ≫ pt p
    rw [prod.lift_snd_assoc]
  · obtain ⟨_, hits_zero⟩ := onto ⟨0, Or.inl rfl⟩
    obtain ⟨_, hits_one⟩ := onto ⟨1, Or.inr rfl⟩
    have at_zero : p = ⟨0, Or.inl rfl⟩ := hits_zero
    have at_one : p = ⟨1, Or.inr rfl⟩ := hits_one
    exact absurd (congrArg Subtype.val (at_zero.symm.trans at_one)) zero_ne_one

/-- The reduction of a submersion with `0`-dimensional fibres can fail to be injective: the
source looks like a product over an open embedding around each point, but not globally. -/
theorem exists_isSubmersion_zero_not_injective : ∃ (T : StructuredManifoldSite) (A B : T.C)
    (u : A ⟶ B), StructuredManifoldSite.IsSubmersion 0 u ∧
      ¬ Function.Injective (T.reduction.map u) := by
  let merge : twoPoints ⟶ point := ContMDiffMap.const default
  exact ⟨manSite, twoPoints, point, merge, isSubmersion_zero_twoPoints_and_not_injective merge⟩

/-! ### Manifolds diffeomorphic to `ℝⁿ`, and cartesian manifolds -/

/-- If a manifold is diffeomorphic to `ℝⁿ`, its dimension is `n`, since differentiating the
diffeomorphism at a point yields a linear isomorphism of the model spaces. -/
theorem dim_eq_of_isDiffeomorphicEuclidean {A : SmallSmoothManifoldCat} {k : ℕ}
    (model : A.IsDiffeomorphicEuclidean k) : A.dim = k := by
  rcases model with ⟨chart⟩
  have tangent : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin A.dim) :=
    chart.symm.mfderivToContinuousLinearEquiv (by simp) (0 : EuclideanSpace ℝ (Fin k))
  have ranks := tangent.toLinearEquiv.finrank_eq
  simp only [finrank_euclideanSpace_fin] at ranks
  exact ranks.symm

/-- Manifolds diffeomorphic to `ℝⁿ` are connected. -/
theorem connectedSpace_of_isDiffeomorphicEuclidean {A : SmallSmoothManifoldCat} {k : ℕ}
    (model : A.IsDiffeomorphicEuclidean k) : ConnectedSpace A := by
  obtain ⟨chart⟩ := model
  exact chart.symm.surjective.connectedSpace chart.symm.continuous

/-- There is a manifold diffeomorphic to `ℝ⁰` with a single point, namely the point, and there is
one diffeomorphic to `ℝ¹` with several points, namely the line. -/
theorem exists_isDiffeomorphicEuclidean_subsingleton_and_nontrivial : (∃ A : SmallSmoothManifoldCat,
      A.IsDiffeomorphicEuclidean 0 ∧ Subsingleton A) ∧
    ∃ A : SmallSmoothManifoldCat, A.IsDiffeomorphicEuclidean 1 ∧ Nontrivial A := by
  have one_point : Subsingleton point := inferInstance
  have more_points : Nontrivial line :=
    ⟨exists_ne_of_isDiffeomorphicEuclidean (d := 0) line_isDiffeomorphicEuclidean⟩
  exact ⟨⟨point, point_isDiffeomorphicEuclidean, one_point⟩,
    ⟨line, line_isDiffeomorphicEuclidean, more_points⟩⟩

/-- The right dimension is not enough: the two-point manifold is nonempty and has dimension `0`
like `ℝ⁰`, but no `ℝⁿ` is diffeomorphic to it. Nor is the line, whose dimension is one,
diffeomorphic to `ℝ⁰` or to the plane. -/
theorem not_isDiffeomorphicEuclidean_twoPoints : twoPoints.dim = 0 ∧ Nonempty twoPoints ∧
    (∀ k, ¬ twoPoints.IsDiffeomorphicEuclidean k) ∧ ¬ line.IsDiffeomorphicEuclidean 0 ∧
      ¬ line.IsDiffeomorphicEuclidean 2 := by
  refine ⟨rfl, ⟨⟨0, Or.inl rfl⟩⟩, fun k model => ?_, fun model => ?_, fun model => ?_⟩
  · have discrete : DiscreteTopology twoPoints := ⟨rfl⟩
    have connected := connectedSpace_of_isDiffeomorphicEuclidean model
    have all_equal := (isPreconnected_univ (α := twoPoints)).subsingleton
    have glued : (⟨0, Or.inl rfl⟩ : twoPoints) = ⟨1, Or.inr rfl⟩ :=
      all_equal (Set.mem_univ _) (Set.mem_univ _)
    exact absurd (congrArg Subtype.val glued) zero_ne_one
  · exact absurd (dim_eq_of_isDiffeomorphicEuclidean model) (by decide)
  · exact absurd (dim_eq_of_isDiffeomorphicEuclidean model) (by decide)

/-- Cartesian manifolds are connected. This rules out open subsets of `ℝⁿ` with several pieces,
as well as discrete manifolds with at least two points. -/
theorem connectedSpace_of_isCartesian {A : SmallSmoothManifoldCat}
    (A_cartesian : SmallSmoothManifoldCat.IsCartesian (𝟭 _) A) : ConnectedSpace A := by
  obtain ⟨k, model⟩ := A_cartesian
  exact connectedSpace_of_isDiffeomorphicEuclidean model

/-- A manifold is cartesian if and only if it is diffeomorphic to the `ℝⁿ` of its own dimension:
no other `n` can occur. -/
theorem isCartesian_iff_isDiffeomorphicEuclidean_dim (A : SmallSmoothManifoldCat) :
    SmallSmoothManifoldCat.IsCartesian (𝟭 _) A ↔ A.IsDiffeomorphicEuclidean A.dim := by
  refine ⟨?_, fun model => ⟨A.dim, model⟩⟩
  rintro ⟨k, model⟩
  have plain : A.IsDiffeomorphicEuclidean k := model
  rwa [dim_eq_of_isDiffeomorphicEuclidean plain]

/-- The cartesian manifolds are those diffeomorphic to some object of the site `Cart`, that is, to
an open subset of an `ℝⁿ` which is itself diffeomorphic to `ℝⁿ`. -/
theorem isCartesian_iff_exists_cartesianSpace (A : SmallSmoothManifoldCat) :
    SmallSmoothManifoldCat.IsCartesian (𝟭 _) A ↔ ∃ V : CartesianSpace,
      Nonempty (Diffeomorph (𝓡 A.dim) (𝓡 V.dim) A V.carrier ∞) := by
  constructor
  · rintro ⟨k, ⟨chart⟩⟩
    obtain ⟨whole⟩ := CartesianSpace.SiteSanity.nonempty_diffeomorph_top k
    exact ⟨⟨k, ⊤, ⟨whole⟩⟩, ⟨chart.trans whole.symm⟩⟩
  · rintro ⟨V, ⟨onto_V⟩⟩
    obtain ⟨chart⟩ := V.diffeomorphic
    exact ⟨V.dim, ⟨onto_V.trans chart⟩⟩

/-- Among cartesian manifolds are the point and the line; the two-point manifold, though
nonempty, is not among them. -/
theorem isCartesian_point_line_not_twoPoints : SmallSmoothManifoldCat.IsCartesian (𝟭 _) point ∧
    SmallSmoothManifoldCat.IsCartesian (𝟭 _) line ∧ Nonempty twoPoints ∧
      ¬ SmallSmoothManifoldCat.IsCartesian (𝟭 _) twoPoints := by
  have facts := not_isDiffeomorphicEuclidean_twoPoints
  refine ⟨⟨0, point_isDiffeomorphicEuclidean⟩, ⟨1, line_isDiffeomorphicEuclidean⟩,
    facts.2.1, ?_⟩
  rintro ⟨k, model⟩
  exact facts.2.2.1 k model

/-- Among the cartesian manifolds there are small and large ones: one of them consists of a single
point, and another has at least two points. -/
theorem exists_isCartesian_subsingleton_and_nontrivial : (∃ A : SmallSmoothManifoldCat,
      SmallSmoothManifoldCat.IsCartesian (𝟭 _) A ∧ Subsingleton A) ∧
    ∃ A : SmallSmoothManifoldCat, SmallSmoothManifoldCat.IsCartesian (𝟭 _) A ∧ Nontrivial A := by
  obtain ⟨⟨A, A_model, A_small⟩, ⟨B, B_model, B_large⟩⟩ :=
    exists_isDiffeomorphicEuclidean_subsingleton_and_nontrivial
  exact ⟨⟨A, ⟨0, A_model⟩, A_small⟩, ⟨B, ⟨1, B_model⟩, B_large⟩⟩

/-! ### Objects of `FEmb_d` -/

/-- Multiplying a manifold `X` by the point changes nothing, `X ≅ ℝ⁰ × X`. -/
def isoPointProd (A : SmallSmoothManifoldCat) :
    (A : manSite.C) ≅ manSite.embedding.obj point ⨯ A :=
  have all_equal : ∀ u v : (manSite.embedding.obj point ⨯ A : manSite.C) ⟶ point, u = v :=
    fun u v => isTerminalPoint.hom_ext u v
  { hom := prod.lift (isTerminalPoint.from A) (𝟙 _)
    inv := prod.snd
    hom_inv_id := prod.lift_snd _ _
    inv_hom_id := Limits.prod.hom_ext (all_equal _ _) ((Category.assoc _ _ _).trans
      ((whisker_eq _ (prod.lift_snd _ _)).trans ((Category.comp_id _).trans
        (Category.id_comp _).symm))) }

/-- For a cartesian manifold `U` the identity is a submersion whose fibres have dimension `0`,
since `U` is the product `ℝ⁰ × U` over `U`. -/
theorem isSubmersion_zero_id {A : SmallSmoothManifoldCat} (A_cartesian : manSite.cartesian A) :
    StructuredManifoldSite.IsSubmersion (S := manSite) 0 (𝟙 A) := by
  have full_sieve := manSite.topology.top_mem A
  refine manSite.topology.superset_covering ?_ full_sieve
  intro W v _
  refine ⟨A, v, 𝟙 _, ?_, Category.comp_id v⟩
  exact ⟨isOpenEmbedding_of_isIso (S := manSite) (𝟙 _), point, A, 𝟙 A, isoPointProd A,
    point_isDiffeomorphicEuclidean, A_cartesian,
    isOpenEmbedding_of_isIso (S := manSite) (𝟙 _), (prod.lift_snd_assoc _ _ _).symm⟩

/-- Two points over one point form an object of `FEmb_0`. Its source is a product over the base
in a neighbourhood of each point, but not globally. -/
theorem fembObj_twoPoints (u : twoPoints ⟶ point) : manSite.fembObj 0 (Arrow.mk u) := by
  have facts := isSubmersion_zero_twoPoints_and_not_injective u
  exact ⟨facts.1, cartesian_point_and_line.1⟩

/-- The standard objects of `FEmb_d` are the projections `ι(D) × U → U`, where `D` is
diffeomorphic to `ℝᵈ` and `U` is a structured cartesian space. -/
theorem fembObj_snd (T : StructuredManifoldSite) (k : ℕ) (F : SmallSmoothManifoldCat)
    (F_model : F.IsDiffeomorphicEuclidean k) (B : T.C) (B_cartesian : T.cartesian B) :
    T.fembObj k (Arrow.mk (prod.snd : T.embedding.obj F ⨯ B ⟶ B)) := by
  have submersive := isSubmersion_snd T k F F_model B B_cartesian
  exact ⟨submersive, B_cartesian⟩

/-- For manifolds, an object of `FEmb_d` is a submersion in the usual sense, with `d`-dimensional
fibres and cartesian base: at each point of the source the differential is onto and the dimension
of the source exceeds that of the base by `d`. -/
theorem fembObj_iff_surjective_mfderiv {A B : SmallSmoothManifoldCat} (k : ℕ) (u : A ⟶ B) :
    manSite.fembObj k (Arrow.mk u) ↔
      (∀ a, Function.Surjective (mfderiv (𝓡 A.dim) (𝓡 B.dim) u a) ∧ A.dim = B.dim + k) ∧
        SmallSmoothManifoldCat.IsCartesian (𝟭 _) B :=
  StructuredManifoldSite.Sanity.fembObj_manSite_iff u

/-- For no `d` does a point included into the real line give an object of `FEmb_d`, because the
inclusion fails to be a submersion. -/
theorem not_fembObj_pt (k : ℕ) (r : realLine) : ¬ manSite.fembObj k (Arrow.mk (pt r)) := by
  intro member
  exact not_isSubmersion_pt k r member.1

/-- The condition that the base be cartesian matters: including one of two points is a submersion
with `0`-dimensional fibres, yet it does not belong to `FEmb_0`. -/
theorem isSubmersion_and_not_fembObj_pt_twoPoints (p : twoPoints) :
    StructuredManifoldSite.IsSubmersion (S := manSite) 0 (pt p) ∧
      ¬ manSite.fembObj 0 (Arrow.mk (pt p)) := by
  refine ⟨(isSubmersion_zero_pt_twoPoints_and_not_surjective p).1, fun member => ?_⟩
  exact isCartesian_point_line_not_twoPoints.2.2.2 member.2

/-- No cartesian condition holds for the source of an object of `FEmb_d`, as two points over the
point show. -/
theorem exists_fembObj_not_cartesian_left : ∃ (T : StructuredManifoldSite) (k : ℕ)
    (q : Arrow T.C), T.fembObj k q ∧ ¬ T.cartesian q.left := by
  refine ⟨manSite, 0, Arrow.mk (isTerminalPoint.from twoPoints), fembObj_twoPoints _, ?_⟩
  exact isCartesian_point_line_not_twoPoints.2.2.2

/-! ### Fibrewise open embeddings -/

/-- Any pullback can serve to test whether a bundle map is a fibrewise open embedding: if `P` is
a pullback of the target submersion along the map of the bases, the condition says that the
induced map from the source to `P` is an open embedding. -/
theorem fiberwiseOpenEmbedding_iff_of_isPullback (T : StructuredManifoldSite) (k : ℕ)
    {V W : (T.fembObj k).FullSubcategory} (β : V ⟶ W) {Q : T.C} {toBase : Q ⟶ V.obj.right}
    {toTotal : Q ⟶ W.obj.left} (pb : IsPullback toTotal toBase W.obj.hom β.hom.right) :
    T.pullbackOpenEmbedding k β ↔
      StructuredManifoldSite.IsOpenEmbedding (pb.lift _ _ (Arrow.w β.hom)) :=
  openEmbeddingSquare_iff_of_isPullback β.hom pb

/-- When the map of the bases is an isomorphism, for instance an identity, a bundle map is a
fibrewise open embedding if and only if its map of total spaces is an open embedding. -/
theorem fiberwiseOpenEmbedding_iff_isOpenEmbedding_left (T : StructuredManifoldSite) (k : ℕ)
    {V W : (T.fembObj k).FullSubcategory} (β : V ⟶ W) [IsIso β.hom.right] :
    T.pullbackOpenEmbedding k β ↔ StructuredManifoldSite.IsOpenEmbedding β.hom.left := by
  have pb : IsPullback (𝟙 W.obj.left) (W.obj.hom ≫ inv β.hom.right) W.obj.hom β.hom.right :=
    .of_horiz_isIso ⟨by simp⟩
  have lift_eq : pb.lift _ _ (Arrow.w β.hom) = β.hom.left :=
    (Category.comp_id _).symm.trans (pb.lift_fst _ _ (Arrow.w β.hom))
  refine (fiberwiseOpenEmbedding_iff_of_isPullback T k β pb).trans ?_
  rw [lift_eq]

/-- The identity of the point, as an object of `FEmb_0` in the case `StMan = Man`. -/
def pointOverPoint : (manSite.fembObj 0).FullSubcategory := ⟨Arrow.mk (𝟙 point),
  isSubmersion_zero_id cartesian_point_and_line.1, cartesian_point_and_line.1⟩

/-- The identity of the line, as an object of `FEmb_0` in the case `StMan = Man`. -/
def lineOverLine : (manSite.fembObj 0).FullSubcategory := ⟨Arrow.mk (𝟙 line),
  isSubmersion_zero_id cartesian_point_and_line.2, cartesian_point_and_line.2⟩

/-- The map from two points to one point, as an object of `FEmb_0` in the case
`StMan = Man`. -/
def twoPointsOverPoint : (manSite.fembObj 0).FullSubcategory := ⟨Arrow.mk
  (isTerminalPoint.from twoPoints), fembObj_twoPoints _⟩

/-- The inclusion of `x` into the two points, seen as a bundle map over the point. -/
def inclPoint (p : twoPoints) : pointOverPoint ⟶ twoPointsOverPoint :=
  ObjectProperty.homMk (Arrow.homMk (pt p) (𝟙 point) (isTerminalPoint.hom_ext _ _))

/-- The bundle map over the point that folds the two points into one. -/
def foldPoints : twoPointsOverPoint ⟶ pointOverPoint := ObjectProperty.homMk
  (Arrow.homMk (isTerminalPoint.from twoPoints) (𝟙 point) (isTerminalPoint.hom_ext _ _))

/-- The collapse of the line to the point, on total spaces and on bases alike, as a
bundle map between the two identities. -/
def lineToPoint : lineOverLine ⟶ pointOverPoint := ObjectProperty.homMk
  (Arrow.homMk (isTerminalPoint.from line)
    (isTerminalPoint.from line) (isTerminalPoint.hom_ext _ _))

/-- Including one of two points is a fibrewise open embedding over the point. -/
theorem fiberwiseOpenEmbedding_inclPoint (p : twoPoints) :
    manSite.pullbackOpenEmbedding 0 (inclPoint p) := by
  have base_iso : IsIso (inclPoint p).hom.right := (inferInstance : IsIso (𝟙 point))
  refine (fiberwiseOpenEmbedding_iff_isOpenEmbedding_left manSite 0 (inclPoint p)).2 ?_
  exact (isOpenEmbedding_manSite_iff_small _).2 (small_isOpenEmbedding_pt_twoPoints p)

/-- Folding two points into one is a bundle map over the point that identifies two elements of
the fibre, so it is no fibrewise open embedding. -/
theorem not_fiberwiseOpenEmbedding_foldPoints : ¬ manSite.pullbackOpenEmbedding 0 foldPoints := by
  intro fold_open
  have base_iso : IsIso foldPoints.hom.right := (inferInstance : IsIso (𝟙 point))
  have total_open : StructuredManifoldSite.IsOpenEmbedding
      (S := manSite) (isTerminalPoint.from twoPoints) :=
    (fiberwiseOpenEmbedding_iff_isOpenEmbedding_left manSite 0 foldPoints).1 fold_open
  have total_inj := ((isOpenEmbedding_manSite_iff_small _).1 total_open).1.injective
  exact (isSubmersion_zero_twoPoints_and_not_injective
    (isTerminalPoint.from twoPoints)).2 total_inj

/-- The map of the bases under a fibrewise open embedding may fail to be an isomorphism. From the
line over itself to the point over itself, every fibre is a point and is carried onto the point;
on total spaces the line collapses to the point, which is not injective and hence not an open
embedding. -/
theorem fiberwiseOpenEmbedding_lineToPoint : manSite.pullbackOpenEmbedding 0 lineToPoint ∧
    ¬ Function.Injective (manSite.reduction.map lineToPoint.hom.left) ∧ ¬
      StructuredManifoldSite.IsOpenEmbedding lineToPoint.hom.left := by
  have not_inj : ¬ Function.Injective (isTerminalPoint.from line) := by
    intro collapse_inj
    obtain ⟨r, t, apart⟩ := exists_ne_of_isDiffeomorphicEuclidean line_isDiffeomorphicEuclidean
    exact apart (collapse_inj (Subsingleton.elim _ _))
  have not_open : ¬ StructuredManifoldSite.IsOpenEmbedding
      (S := manSite) (isTerminalPoint.from line) := fun collapse_open =>
    not_inj ((isOpenEmbedding_manSite_iff_small _).1 collapse_open).1.injective
  refine ⟨?_, not_inj, not_open⟩
  have pb : IsPullback (isTerminalPoint.from line) (𝟙 line)
      (𝟙 point) (isTerminalPoint.from line) :=
    IsPullback.of_vert_isIso ⟨isTerminalPoint.hom_ext _ _⟩
  refine pullbackOpenEmbedding_of_isPullback pb ?_
  have retract : pb.lift _ _ (Arrow.w lineToPoint.hom) ≫ 𝟙 line = 𝟙 line :=
    pb.lift_snd _ _ (Arrow.w lineToPoint.hom)
  have lift_iso : IsIso (pb.lift _ _ (Arrow.w lineToPoint.hom)) :=
    ⟨⟨𝟙 line, retract,
      (Category.id_comp _).trans ((Category.comp_id _).symm.trans retract)⟩⟩
  exact @isOpenEmbedding_of_isIso manSite _ _ _ lift_iso

/-- There are fibrewise open embeddings whose map of total spaces is not an open embedding. -/
theorem exists_fiberwiseOpenEmbedding_not_isOpenEmbedding_left : ∃ (T : StructuredManifoldSite)
    (k : ℕ) (V W : (T.fembObj k).FullSubcategory) (β : V ⟶ W),
      T.pullbackOpenEmbedding k β ∧ ¬ StructuredManifoldSite.IsOpenEmbedding β.hom.left := by
  have facts := fiberwiseOpenEmbedding_lineToPoint
  exact ⟨manSite, 0, _, _, lineToPoint, facts.1, facts.2.2⟩

/-- For `StMan = Man` a fibrewise open embedding is injective on every fibre: two points of the
source that lie over the same point of the base and have the same image are equal. -/
theorem eq_of_fiberwiseOpenEmbedding {d : ℕ} {X Y : (manSite.fembObj d).FullSubcategory}
    (φ : X ⟶ Y) (hφ : manSite.pullbackOpenEmbedding d φ)
    (x x' : manSite.reduction.obj X.obj.left)
    (hb : manSite.reduction.map X.obj.hom x = manSite.reduction.map X.obj.hom x')
    (hf : manSite.reduction.map φ.hom.left x = manSite.reduction.map φ.hom.left x') :
    x = x' := by
  let A : SmallSmoothManifoldCat := X.obj.left
  let B : SmallSmoothManifoldCat := X.obj.right
  let N : SmallSmoothManifoldCat := Y.obj.left
  let pA : A ⟶ B := X.obj.hom
  let fA : A ⟶ N := φ.hom.left
  let V : SmallSmoothManifoldCat := Y.obj.right
  let q : N ⟶ V := Y.obj.hom
  let g : B ⟶ V := φ.hom.right
  have hw : fA ≫ q = pA ≫ g := Arrow.w φ.hom
  have hfs : pt (fA x) ≫ q = pt (pA x) ≫ g :=
    (pt_comp _ q).trans ((congrArg pt (congrArg (fun k : A ⟶ V => k x) hw :)).trans
      (pt_comp _ g).symm)
  obtain ⟨P, a, b, ha, -, -, huniv⟩ := hφ (pt (pA x)) (pt (fA x)) hfs
  obtain ⟨u, hua, hub⟩ := huniv (𝟙 point) (pt x)
    ((Category.id_comp _).trans (pt_comp x pA).symm)
    ((Category.id_comp _).trans (pt_comp x fA).symm)
  obtain ⟨u', hua', hub'⟩ := huniv (𝟙 point) (pt x')
    ((Category.id_comp _).trans ((congrArg pt hb).trans (pt_comp x' pA).symm))
    ((Category.id_comp _).trans ((congrArg pt hf).trans (pt_comp x' fA).symm))
  have := ha.mono
  have hu : u = u' := (cancel_mono a).1 (hua.trans hua'.symm)
  subst hu
  exact congrArg (fun k : point ⟶ A => k default) (hub.symm.trans hub')

/-! ### Morphisms of `FEmb_d` -/

/-- A fibrewise open embedding always defines a morphism of `FEmb_d`. -/
theorem exists_femb_hom_of_fiberwiseOpenEmbedding (T : StructuredManifoldSite) (k : ℕ)
    {V W : (T.fembObj k).FullSubcategory} (β : V ⟶ W) (β_open : T.pullbackOpenEmbedding k β) :
    ∃ χ : (⟨V⟩ : T.FEmb k) ⟶ ⟨W⟩, χ.hom = β :=
  ⟨⟨β, β_open⟩, rfl⟩

/-- A bundle map is a morphism of `FEmb_d` if and only if it is a fibrewise open embedding. No
assumption on the existence of pullbacks is needed, as the fibrewise open embeddings include the
identities and are stable under composition. -/
theorem exists_femb_hom_iff (T : StructuredManifoldSite) (k : ℕ)
    {V W : (T.fembObj k).FullSubcategory} (β : V ⟶ W) :
    (∃ χ : (⟨V⟩ : T.FEmb k) ⟶ ⟨W⟩, χ.hom = β) ↔ T.pullbackOpenEmbedding k β := by
  refine ⟨?_, exists_femb_hom_of_fiberwiseOpenEmbedding T k β⟩
  rintro ⟨χ, rfl⟩
  exact χ.property

/-- In the case `StMan = Man`, a morphism of `FEmb_d` restricts to an injective map on each fibre
of its source. -/
theorem eq_of_femb_hom {k : ℕ} {V W : manSite.FEmb k} (χ : V ⟶ W)
    (a b : manSite.reduction.obj ((FEmb.total manSite k).obj V))
    (same_base : manSite.reduction.map V.obj.obj.hom a = manSite.reduction.map V.obj.obj.hom b)
    (same_image : manSite.reduction.map ((FEmb.total manSite k).map χ) a =
      manSite.reduction.map ((FEmb.total manSite k).map χ) b) : a = b := by
  refine eq_of_fiberwiseOpenEmbedding χ.hom χ.property a b ?_ ?_
  exacts [same_base, same_image]

/-- Including one of two points, over the point, is an example of a morphism of `FEmb_0`. -/
theorem exists_femb_hom_inclPoint (p : twoPoints) :
    ∃ χ : (⟨pointOverPoint⟩ : manSite.FEmb 0) ⟶ ⟨twoPointsOverPoint⟩, χ.hom = inclPoint p :=
  (exists_femb_hom_iff manSite 0 (inclPoint p)).2 (fiberwiseOpenEmbedding_inclPoint p)

/-- A bundle map need not be a morphism of `FEmb_d`. Folding two points over the point onto the
point over itself is a bundle map, yet `FEmb_0` has no morphism at all from the first of these
objects to the second. -/
theorem isEmpty_femb_hom_twoPoints_point : IsEmpty
    ((⟨twoPointsOverPoint⟩ : manSite.FEmb 0) ⟶ ⟨pointOverPoint⟩) := by
  refine ⟨fun fold => ?_⟩
  have collide : (⟨0, Or.inl rfl⟩ : twoPoints) = ⟨1, Or.inr rfl⟩ :=
    eq_of_femb_hom fold _ _
      (Subsingleton.elim (α := point) _ _)
      (Subsingleton.elim (α := point) _ _)
  exact zero_ne_one (congrArg Subtype.val collide)

/-- On total spaces a morphism of `FEmb_d` can fail to be injective, as the map from the line over
itself to the point over itself shows. -/
theorem exists_femb_hom_not_injective : ∃ (T : StructuredManifoldSite) (k : ℕ)
    (V W : T.FEmb k) (χ : V ⟶ W),
      ¬ Function.Injective (T.reduction.map ((FEmb.total T k).map χ)) := by
  have facts := fiberwiseOpenEmbedding_lineToPoint
  exact ⟨manSite, 0, ⟨lineOverLine⟩, ⟨pointOverPoint⟩, ⟨lineToPoint, facts.1⟩, facts.2.1⟩

/-! ### Other reductions -/

/-- Taking the identity as reduction functor gives back the open embeddings of manifolds. -/
theorem isOpenEmbedding_id_iff {V W : SmallSmoothManifoldCat} (g : V ⟶ W) :
    SmallSmoothManifoldCat.IsOpenEmbedding (𝟭 _) g ↔ Manifold.IsSmoothOpenEmbedding g :=
  ⟨fun emb => emb.2, fun emb => ⟨isStronglyCartesian_id g, emb⟩⟩

/-- Both ways of presenting open embeddings over a reduction functor give the same notion. -/
theorem isOpenEmbedding_iff_isStructuredOpenEmbedding
    {D : Type*} [Category D] (F : D ⥤ SmallSmoothManifoldCat) {V W : D} (g : V ⟶ W) :
    SmallSmoothManifoldCat.IsOpenEmbedding F g ↔ Manifold.IsStructuredOpenEmbedding F g :=
  ⟨fun emb => emb, fun emb => emb⟩

/-- Let the reduction of every manifold be the point. Isomorphisms remain open embeddings, but the
map from two points to one is not an open embedding: it reduces to the identity of the point and
fails to be cartesian. -/
theorem isOpenEmbedding_const_point : SmallSmoothManifoldCat.IsOpenEmbedding ((Functor.const
      SmallSmoothManifoldCat).obj point) (𝟙 twoPoints) ∧ Manifold.IsSmoothOpenEmbedding
    (((Functor.const SmallSmoothManifoldCat).obj point).map
      (isTerminalPoint.from twoPoints)) ∧ ¬ SmallSmoothManifoldCat.IsOpenEmbedding
    ((Functor.const SmallSmoothManifoldCat).obj point)
      (isTerminalPoint.from twoPoints) := by
  refine ⟨⟨inferInstance, ?_⟩, ?_, fun fold_open => ?_⟩
  · exact SmallSmoothManifoldCat.Sanity.isOpenEmbedding_id point
  · exact SmallSmoothManifoldCat.Sanity.isOpenEmbedding_id point
  · let toPoint := (Functor.const SmallSmoothManifoldCat).obj point
    -- a cartesian arrow over an isomorphism is invertible, and the fold is not
    have fold_cart : toPoint.IsStronglyCartesian (𝟙 point) (isTerminalPoint.from twoPoints) :=
      fold_open.1
    have fold_iso : IsIso (isTerminalPoint.from twoPoints) :=
      Functor.IsStronglyCartesian.isIso_of_base_isIso toPoint (𝟙 point) _
    have fold_inj :=
      (small_isOpenEmbedding_of_isIso (isTerminalPoint.from twoPoints)).1.injective
    exact (isSubmersion_zero_twoPoints_and_not_injective
      (isTerminalPoint.from twoPoints)).2 fold_inj

/-- Which objects are cartesian is a matter of the reduction functor: all of them are if the
reduction is constantly the point, and none is if it is constantly two points. -/
theorem isCartesian_const (V : SmallSmoothManifoldCat) : SmallSmoothManifoldCat.IsCartesian
      ((Functor.const SmallSmoothManifoldCat).obj point) V ∧ ¬ SmallSmoothManifoldCat.IsCartesian
      ((Functor.const SmallSmoothManifoldCat).obj twoPoints) V := by
  constructor
  · exact ⟨0, point_isDiffeomorphicEuclidean⟩
  · rintro ⟨m, chart⟩
    exact not_isDiffeomorphicEuclidean_twoPoints.2.2.1 m chart

/-- Some smooth homeomorphism is not an open embedding over the identity functor. -/
theorem exists_isOpenEmbedding_surjective_not_isOpenEmbedding_id : ∃ (V W : SmallSmoothManifoldCat)
    (g : V ⟶ W), Topology.IsOpenEmbedding g ∧ Function.Surjective g ∧
      ¬ SmallSmoothManifoldCat.IsOpenEmbedding (𝟭 _) g := by
  obtain ⟨V, W, g, top_open, onto, not_small⟩ :=
    exists_isOpenEmbedding_surjective_not_small_isOpenEmbedding
  exact ⟨V, W, g, top_open, onto,
    fun over_id => not_small ((isOpenEmbedding_id_iff g).1 over_id)⟩

/-- Some local diffeomorphism is not an open embedding over the identity functor. -/
theorem exists_isLocalDiffeomorph_not_isOpenEmbedding_id : ∃ (V W : SmallSmoothManifoldCat)
    (g : V ⟶ W), _root_.IsLocalDiffeomorph (𝓡 V.dim) (𝓡 W.dim) ∞ g ∧
      ¬ SmallSmoothManifoldCat.IsOpenEmbedding (𝟭 _) g := by
  obtain ⟨V, W, g, loc, not_small⟩ := exists_isLocalDiffeomorph_not_small_isOpenEmbedding
  exact ⟨V, W, g, loc, fun over_id => not_small ((isOpenEmbedding_id_iff g).1 over_id)⟩

/-- The cartesian condition in the definition of an open embedding cannot be dropped: there are
morphisms that reduce to an open embedding of manifolds without being open embeddings. -/
theorem exists_isSmoothOpenEmbedding_map_not_isOpenEmbedding : ∃
    (F : SmallSmoothManifoldCat ⥤ SmallSmoothManifoldCat)
    (V W : SmallSmoothManifoldCat) (g : V ⟶ W),
      Manifold.IsSmoothOpenEmbedding (F.map g) ∧ ¬ SmallSmoothManifoldCat.IsOpenEmbedding F g :=
  ⟨(Functor.const SmallSmoothManifoldCat).obj point, twoPoints, point,
    isTerminalPoint.from twoPoints, isOpenEmbedding_const_point.2⟩

/-! ### Sites -/

/-- Manifolds themselves are a site of structured manifolds. Reduction and embedding do nothing to
a manifold, a sieve covers when its open embeddings reach every point, and the open embeddings of
the site are those of manifolds. -/
theorem ofMan_agrees (V : SmallSmoothManifoldCat) :
    StructuredManifoldSite.ofMan.reduction.obj V = V ∧
      StructuredManifoldSite.ofMan.embedding.obj V = V ∧
      (StructuredManifoldSite.ofMan.cartesian V ↔ SmallSmoothManifoldCat.IsCartesian (𝟭 _) V) ∧
      (∀ R : Sieve V, R ∈ StructuredManifoldSite.ofMan.topology V ↔
        ∀ a : V, ∃ (W : SmallSmoothManifoldCat) (g : W ⟶ V),
          R g ∧ Manifold.IsSmoothOpenEmbedding g ∧ a ∈ Set.range g) ∧
      ∀ ⦃W : SmallSmoothManifoldCat⦄ (g : W ⟶ V),
        StructuredManifoldSite.IsOpenEmbedding (S := StructuredManifoldSite.ofMan) g ↔
          Manifold.IsSmoothOpenEmbedding g := by
  refine ⟨rfl, rfl, Iff.rfl, fun R => mem_grothendieckTopology_iff V R, ?_⟩
  intro W g
  exact isOpenEmbedding_manSite_iff_small g

/-- A structured manifold is covered by the empty family precisely when its reduction has no
points. -/
theorem bot_mem_topology_iff (T : StructuredManifoldSite) (V : T.C) :
    (⊥ : Sieve V) ∈ T.topology V ↔ IsEmpty (T.reduction.obj V) := by
  rw [T.mem_topology_iff, Sieve.functorPushforward_bot]
  rw [bot_mem_grothendieckTopology_iff]

/-- Passing from a site of structured manifolds to the other presentation changes neither the open
embeddings, nor the submersions, nor the cartesian spaces, nor the fibrewise open embeddings. -/
theorem toStructuredSite_agrees (T : StructuredManifoldSite) (k : ℕ) :
    (∀ ⦃V W : T.C⦄ (g : V ⟶ W), StructuredManifoldSite.IsOpenEmbedding g ↔
      Manifold.IsStructuredOpenEmbedding T.toStructuredSite.reduction g) ∧
    (∀ ⦃V W : T.C⦄ (g : V ⟶ W), StructuredManifoldSite.IsSubmersion k g ↔
      T.toStructuredSite.IsSubmersion k g) ∧
    (∀ V : T.C, T.cartesian V ↔ T.toStructuredSite.cartesian V) ∧
    ∀ ⦃V W : (T.fembObj k).FullSubcategory⦄ (β : V ⟶ W), T.pullbackOpenEmbedding k β ↔
      T.toStructuredSite.IsFiberwiseOpenEmbedding V.obj.hom W.obj.hom β.hom.left β.hom.right := by
  refine ⟨fun _ _ _ => Iff.rfl, ?_, fun _ => Iff.rfl, ?_⟩
  · intro V W g
    exact isSubmersion_iff_toStructuredSite g
  · intro V W β
    exact openEmbeddingSquare_iff_toStructuredSite β.hom

/-- In the site of manifolds, a bundle map is a fibrewise open embedding if and only if it embeds
each fibre of the source as an open submanifold of a fibre of the target. -/
theorem pullbackOpenEmbedding_iff_fibres {k : ℕ} {V W : (manSite.fembObj k).FullSubcategory}
    (β : V ⟶ W) : manSite.pullbackOpenEmbedding k β ↔
      Manifold.FEmb.IsFiberwiseOpenEmbedding (𝓡 (manSite.reduction.obj V.obj.left).dim)
        (𝓡 (manSite.reduction.obj W.obj.left).dim) (𝓡 (manSite.reduction.obj V.obj.right).dim)
        (manSite.reduction.map V.obj.hom) (manSite.reduction.map W.obj.hom)
        (manSite.reduction.map β.hom.left) (manSite.reduction.map β.hom.right) := by
  exact pullbackOpenEmbedding_manSite_iff β

/-! ### The covers of `FEmb_d` -/

/-- The covers of an object of `FEmb_d` are the collections of morphisms whose maps of total
spaces are open embeddings and together hit every point of the total space. -/
theorem mem_precoverage_iff (T : StructuredManifoldSite) (k : ℕ) (V : T.FEmb k)
    (P : Presieve V) : P ∈ FEmb.precoverage T k V ↔
      (∀ ⦃W⦄ (χ : W ⟶ V), P χ → StructuredManifoldSite.IsOpenEmbedding χ.hom.hom.left) ∧
      ∀ a : T.reduction.obj ((FEmb.total T k).obj V), ∃ (W : T.FEmb k) (χ : W ⟶ V),
        P χ ∧ a ∈ Set.range (T.reduction.map ((FEmb.total T k).map χ)) := by
  refine and_congr_right fun all_open =>
    (generate_mem_topology_iff _ ?_).trans (forall_congr' fun a => ?_)
  · rintro _ _ ⟨member⟩
    exact all_open _ member
  · constructor
    · rintro ⟨_, _, ⟨member⟩, hit⟩
      exact ⟨_, _, member, hit⟩
    · rintro ⟨W, χ, member, hit⟩
      exact ⟨_, _, Presieve.map.of member, hit⟩

/-- The morphism of `FEmb_0` that includes the point `p` into the two points. -/
def inclHom (p : twoPoints) :
    (⟨pointOverPoint⟩ : manSite.FEmb 0) ⟶ ⟨twoPointsOverPoint⟩ :=
  ⟨inclPoint p, fiberwiseOpenEmbedding_inclPoint p⟩

/-- Left cancellation for fibrewise open embeddings: if `γ` followed by `β` is one and `β` is a
monomorphism on total spaces, then `γ` is one. -/
theorem openEmbeddingSquare_of_comp {T : StructuredManifoldSite} {A B D : Arrow T.C}
    (γ : A ⟶ B) (β : B ⟶ D) [Mono β.left] (comp_open : T.openEmbeddingSquare (γ ≫ β)) :
    T.openEmbeddingSquare γ := by
  intro Q b e square
  obtain ⟨P, inc, top, inc_open, over_base, over_total, factor⟩ := comp_open b (e ≫ β.left) (by
    rw [Category.assoc, Arrow.w β, ← Category.assoc]
    rw [square, Category.assoc, Arrow.comp_right])
  refine ⟨P, inc, top, inc_open, over_base, ?_, ?_⟩
  · apply (cancel_mono β.left).1
    rw [Category.assoc, over_total, Arrow.comp_left, Category.assoc]
  · intro Z z w z_base z_total
    refine factor z w z_base ?_
    rw [← Category.assoc, z_total, Category.assoc, Arrow.comp_left]

/-- Any morphism from the point over itself to an object of `FEmb_0` lies in every covering sieve
of that object. -/
theorem mem_of_mem_fembTopology {V : manSite.FEmb 0} {R : Sieve V}
    (covers : R ∈ FEmb.grothendieckTopology manSite 0 V)
    (s : (⟨pointOverPoint⟩ : manSite.FEmb 0) ⟶ V) : R s := by
  induction covers with
  | of W P P_cov =>
    obtain ⟨all_open, reach⟩ := (mem_precoverage_iff manSite 0 W P).1 P_cov
    -- a member of the cover reaches the image of the point
    obtain ⟨U, χ, χ_mem, a, a_image⟩ :=
      reach (manSite.reduction.map s.hom.hom.left (default : point))
    let total₁ : SmallSmoothManifoldCat := U.obj.obj.left
    let base₁ : SmallSmoothManifoldCat := U.obj.obj.right
    let total₂ : SmallSmoothManifoldCat := W.obj.obj.left
    let base₂ : SmallSmoothManifoldCat := W.obj.obj.right
    let proj₁ : total₁ ⟶ base₁ := U.obj.obj.hom
    let proj₂ : total₂ ⟶ base₂ := W.obj.obj.hom
    let upper : total₁ ⟶ total₂ := χ.hom.hom.left
    let lower : base₁ ⟶ base₂ := χ.hom.hom.right
    let sTotal : point ⟶ total₂ := s.hom.hom.left
    let sBase : point ⟶ base₂ := s.hom.hom.right
    let e : total₁ := a
    -- the preimage of that point gives a factorisation of `s` through the member
    let u : pointOverPoint ⟶ U.obj :=
      ObjectProperty.homMk (Arrow.homMk (pt e) (pt (proj₁ e))
        ((pt_comp e proj₁).trans (Category.id_comp (pt (proj₁ e))).symm))
    have on_total : pt e ≫ upper = sTotal :=
      (pt_comp e upper).trans ((congrArg pt a_image).trans (pt_default sTotal))
    have on_base : pt (proj₁ e) ≫ lower = sBase := by
      have χ_square : upper ≫ proj₂ = proj₁ ≫ lower := Arrow.w χ.hom.hom
      have s_square : sTotal ≫ proj₂ = 𝟙 point ≫ sBase := Arrow.w s.hom.hom
      rw [← pt_comp e proj₁, Category.assoc, ← χ_square, ← Category.assoc, on_total, s_square,
        Category.id_comp]
    have through : u ≫ χ.hom = s.hom := by
      apply ObjectProperty.hom_ext
      exact Arrow.hom_ext _ _ on_total on_base
    have upper_mono : Mono χ.hom.hom.left := mono_of_isOpenEmbedding (all_open χ χ_mem)
    refine ⟨U, ⟨u, openEmbeddingSquare_of_comp u.hom χ.hom.hom ?_⟩, χ, χ_mem,
      InducedWideCategory.Hom.ext through⟩
    have through_arrow : u.hom ≫ χ.hom.hom = s.hom.hom :=
      congrArg InducedCategory.Hom.hom through
    rw [through_arrow]
    exact s.property
  | top _ => trivial
  | pullback _ _ _ _ m ih => exact ih (s ≫ m)
  | transitive _ _ _ _ _ on_first on_second =>
    have along := on_second (on_first s) (𝟙 _)
    rwa [Sieve.pullback_apply, Category.id_comp] at along

/-- Two points over the point are covered by the inclusions of both points, but neither by a
single one of these inclusions nor by the empty family. -/
theorem fembTopology_twoPoints : Sieve.generate (Presieve.ofArrows
      (fun _ : twoPoints => (⟨pointOverPoint⟩ : manSite.FEmb 0)) inclHom) ∈
        FEmb.grothendieckTopology manSite 0 ⟨twoPointsOverPoint⟩ ∧ (∀ p,
      Sieve.generate (Presieve.singleton (inclHom p)) ∉ FEmb.grothendieckTopology manSite 0
        ⟨twoPointsOverPoint⟩) ∧
      (⊥ : Sieve (⟨twoPointsOverPoint⟩ : manSite.FEmb 0)) ∉ FEmb.grothendieckTopology
        manSite 0 ⟨twoPointsOverPoint⟩ := by
  refine ⟨?_, fun p alone => ?_, fun none_covers => ?_⟩
  · refine Precoverage.generate_mem_toGrothendieck ((mem_precoverage_iff manSite 0 _ _).2
      ⟨?_, fun p => ⟨_, inclHom p, ⟨p⟩, (default : point), rfl⟩⟩)
    rintro _ _ ⟨p⟩
    exact (isOpenEmbedding_manSite_iff_small _).2
      (small_isOpenEmbedding_pt_twoPoints p)
  · -- if `p` alone covered, every point would be equal to `p`
    have only : ∀ q : twoPoints, q = p := by
      intro q
      obtain ⟨_, u, _, ⟨⟩, u_eq⟩ := mem_of_mem_fembTopology alone (inclHom q)
      exact (congrArg (fun m :
          (⟨pointOverPoint⟩ : manSite.FEmb 0) ⟶ ⟨twoPointsOverPoint⟩ =>
        (show point ⟶ twoPoints from m.hom.hom.left) default) u_eq).symm
    have collide : (⟨0, Or.inl rfl⟩ : twoPoints) = ⟨1, Or.inr rfl⟩ :=
      (only ⟨0, Or.inl rfl⟩).trans (only ⟨1, Or.inr rfl⟩).symm
    exact zero_ne_one (congrArg Subtype.val collide)
  · exact mem_of_mem_fembTopology none_covers (inclHom ⟨0, Or.inl rfl⟩)

/-- There is an object of some `FEmb_d` that the empty sieve does not cover. -/
theorem exists_bot_not_mem_fembTopology : ∃ (T : StructuredManifoldSite) (k : ℕ)
    (V : T.FEmb k), (⊥ : Sieve V) ∉ FEmb.grothendieckTopology T k V :=
  ⟨manSite, 0, ⟨twoPointsOverPoint⟩, fembTopology_twoPoints.2.2⟩

/-- A member of a cover need not be an open embedding on bases: the identity, together with the
empty family over the line, covers the point over the point. -/
theorem exists_mem_precoverage_not_isOpenEmbedding_base : ∃ (T : StructuredManifoldSite) (k : ℕ)
    (V W : T.FEmb k) (χ : W ⟶ V) (P : Presieve V), P ∈ FEmb.precoverage T k V ∧ P χ ∧
      ¬ StructuredManifoldSite.IsOpenEmbedding χ.hom.hom.right := by
  obtain ⟨r₀, r₁, distinct⟩ :=
    exists_ne_of_isDiffeomorphicEuclidean line_isDiffeomorphicEuclidean
  obtain ⟨E, E_empty, -⟩ := exists_set_eq_empty 0
  have no_points : IsEmpty E :=
    ⟨fun e => Set.eq_empty_iff_forall_notMem.1 E_empty e.1 e.2⟩
  -- the empty manifold has one map to each manifold, and that map is an open embedding
  have maps_agree : ∀ {M : SmallSmoothManifoldCat} (f g : E ⟶ M), f = g := by
    intro M f g
    exact ContMDiffMap.ext fun e => isEmptyElim e
  have all_open : ∀ {M : SmallSmoothManifoldCat} (f : E ⟶ M),
      StructuredManifoldSite.IsOpenEmbedding (S := manSite) f := by
    intro M f
    refine (isOpenEmbedding_manSite_iff_small f).2 ⟨?_, fun e => isEmptyElim e⟩
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap f.contMDiff.continuous
      (fun e => isEmptyElim e) (fun O _ => ?_)
    rw [Set.eq_empty_of_isEmpty O, Set.image_empty]
    exact isOpen_empty
  let intoLine : E ⟶ line := ⟨fun e => isEmptyElim e, fun e => isEmptyElim e⟩
  let emptyFamily : (manSite.fembObj 0).FullSubcategory :=
    ⟨Arrow.mk intoLine, isSubmersion_of_isEmpty 0 intoLine, cartesian_point_and_line.2⟩
  let β : emptyFamily ⟶ pointOverPoint := ObjectProperty.homMk
    (Arrow.homMk (isTerminalPoint.from E) (isTerminalPoint.from line)
      (isTerminalPoint.hom_ext _ _))
  have β_open : manSite.pullbackOpenEmbedding 0 β := by
    intro (Q : SmallSmoothManifoldCat) (toLine : Q ⟶ line)
      (toPoint : Q ⟶ point) _
    let i : E ⟶ Q := ⟨fun e => isEmptyElim e, fun e => isEmptyElim e⟩
    refine ⟨E, i, 𝟙 E, all_open i, ?_, ?_, ?_⟩
    · exact show i ≫ toLine = 𝟙 E ≫ intoLine from maps_agree _ _
    · exact show i ≫ toPoint = 𝟙 E ≫ isTerminalPoint.from E from maps_agree _ _
    · intro (Z : SmallSmoothManifoldCat) (z : Z ⟶ Q) (u : Z ⟶ E) _ _
      have u_i : u ≫ i = z := ContMDiffMap.ext fun c => isEmptyElim (u c)
      exact ⟨u, u_i, Category.comp_id u⟩
  refine ⟨manSite, 0, ⟨pointOverPoint⟩, ⟨emptyFamily⟩, ⟨β, β_open⟩,
    fun _ γ => StructuredManifoldSite.IsOpenEmbedding γ.hom.hom.left,
    (mem_precoverage_iff _ _ _ _).2 ⟨fun _ _ γ_open => γ_open, fun a => ⟨_, 𝟙 _,
      @isOpenEmbedding_of_isIso manSite point _ (𝟙 _)
        (inferInstance : IsIso (𝟙 point)), a, rfl⟩⟩,
    all_open _, fun base_open => ?_⟩
  -- on bases we have the map from the line to the point, which identifies `r₀` and `r₁`
  have base_injective : Function.Injective (isTerminalPoint.from line) :=
    ((isOpenEmbedding_manSite_iff_small
      (isTerminalPoint.from line)).1 base_open).1.injective
  exact distinct (base_injective (Subsingleton.elim (α := point) _ _))

/-- Given a covering sieve, each point of the total space is hit by a member whose maps of
total spaces and of bases are both open embeddings. -/
theorem exists_openEmbeddings_of_mem_fembTopology {k : ℕ} {V : manSite.FEmb k}
    {R : Sieve V} (covers : R ∈ FEmb.grothendieckTopology manSite k V) :
    ∀ a : manSite.reduction.obj V.obj.obj.left, ∃ (W : manSite.FEmb k) (χ : W ⟶ V),
      R χ ∧ (StructuredManifoldSite.IsOpenEmbedding χ.hom.hom.left ∧
          StructuredManifoldSite.IsOpenEmbedding χ.hom.hom.right) ∧
        a ∈ Set.range (manSite.reduction.map χ.hom.hom.left) := by
  induction covers with
  | of V P P_cov =>
    intro a
    obtain ⟨all_open, reach⟩ := (mem_precoverage_iff manSite k V P).1 P_cov
    obtain ⟨W, χ, χ_mem, c, rfl⟩ := reach a
    obtain ⟨U, r, r_open, hit⟩ :=
      StructuredManifoldSite.Overlap.exists_refinement_of_isOpenEmbedding_total χ
        (all_open χ χ_mem) c
    refine ⟨U, r ≫ χ, ?_, r_open, hit⟩
    exact (Sieve.generate P).downward_closed (Sieve.le_generate P W χ χ_mem) r
  | top V =>
    intro a
    refine ⟨V, 𝟙 V, trivial, ⟨?_, ?_⟩, a, rfl⟩
    · exact @isOpenEmbedding_of_isIso manSite V.obj.obj.left _ (𝟙 _) inferInstance
    · exact @isOpenEmbedding_of_isIso manSite V.obj.obj.right _ (𝟙 _) inferInstance
  | pullback V R' _ W m ih =>
    intro c
    obtain ⟨U, χ, χ_mem, ⟨upper_open, lower_open⟩, e, e_eq⟩ :=
      ih (manSite.reduction.map m.hom.hom.left c)
    -- shrink the family around `c` until `m` maps it into the image of `χ`
    obtain ⟨E, B, q, i, j, q_subm, B_cart, i_open, j_open, square, i_range, j_range, hit⟩ :=
      StructuredManifoldSite.Overlap.exists_small_family (x := c)
        (p := manSite.reduction.map W.obj.obj.hom)
        W.obj.property.1
        (upper_open.2.1.isOpen_range.preimage
          (manSite.reduction.map m.hom.hom.left).contMDiff.continuous)
        ⟨e, e_eq⟩
        (lower_open.2.1.isOpen_range.preimage
          (manSite.reduction.map m.hom.hom.right).contMDiff.continuous)
        ⟨manSite.reduction.map U.obj.obj.hom e, by
          have m_sq := DFunLike.congr_fun
            (congrArg manSite.reduction.map (Arrow.w m.hom.hom)) c
          have χ_sq := DFunLike.congr_fun
            (congrArg manSite.reduction.map (Arrow.w χ.hom.hom)) e
          exact (χ_sq.symm.trans
            ((congrArg (manSite.reduction.map V.obj.obj.hom) e_eq).trans m_sq) :)⟩
    let N : manSite.FEmb k := ⟨⟨Arrow.mk q, q_subm, B_cart⟩⟩
    let g : N ⟶ W :=
      StructuredManifoldSite.Overlap.homOfOpenEmbeddings i j i_open j_open square
    -- `g ≫ m` then lifts through `χ` on both levels
    obtain ⟨upper, upper_eq⟩ :=
      exists_factor upper_open.2 (manSite.reduction.map (g ≫ m).hom.hom.left)
        fun s => i_range ⟨s, rfl⟩
    obtain ⟨lower, lower_eq⟩ :=
      exists_factor lower_open.2 (manSite.reduction.map (g ≫ m).hom.hom.right)
        fun s => j_range ⟨s, rfl⟩
    have lift_sq : upper ≫ manSite.reduction.map U.obj.obj.hom =
        manSite.reduction.map N.obj.obj.hom ≫ lower := by
      refine ContMDiffMap.ext fun s => lower_open.2.1.injective ?_
      have χ_sq := DFunLike.congr_fun
        (congrArg manSite.reduction.map (Arrow.w χ.hom.hom)) (upper s)
      have gm_sq := DFunLike.congr_fun
        (congrArg manSite.reduction.map (Arrow.w (g ≫ m).hom.hom)) s
      exact (χ_sq.symm.trans
        ((congrArg (manSite.reduction.map V.obj.obj.hom)
          (DFunLike.congr_fun upper_eq s)).trans
          (gm_sq.trans
            (congrArg (fun l => l (manSite.reduction.map N.obj.obj.hom s)) lower_eq).symm)) :)
    let lift : N.obj ⟶ U.obj := ObjectProperty.homMk (Arrow.homMk upper lower lift_sq)
    have lift_eq : lift ≫ χ.hom = (g ≫ m).hom := by
      apply ObjectProperty.hom_ext
      exact Arrow.hom_ext _ _ upper_eq lower_eq
    have upper_mono : Mono χ.hom.hom.left := mono_of_isOpenEmbedding upper_open
    have lift_open : manSite.openEmbeddingSquare lift.hom := by
      refine openEmbeddingSquare_of_comp lift.hom χ.hom.hom ?_
      have arrows_eq : lift.hom ≫ χ.hom.hom = (g ≫ m).hom.hom :=
        congrArg InducedCategory.Hom.hom lift_eq
      rw [arrows_eq]
      exact (g ≫ m).property
    let lifted : N ⟶ U := ⟨lift, lift_open⟩
    have lifted_eq : lifted ≫ χ = g ≫ m := InducedWideCategory.Hom.ext lift_eq
    have member : R' (lifted ≫ χ) := R'.downward_closed χ_mem lifted
    rw [lifted_eq] at member
    refine ⟨N, g, ?_, ⟨?_, ?_⟩, hit⟩
    · exact member
    · exact (isOpenEmbedding_manSite_iff_small _).2 i_open
    · exact (isOpenEmbedding_manSite_iff_small _).2 j_open
  | transitive V R' P _ _ on_first on_second =>
    intro a
    obtain ⟨W, χ, χ_mem, ⟨χ_upper, χ_lower⟩, c, rfl⟩ := on_first a
    obtain ⟨U, γ, γ_mem, ⟨γ_upper, γ_lower⟩, e, rfl⟩ := on_second χ_mem c
    refine ⟨U, γ ≫ χ, γ_mem, ⟨?_, ?_⟩, e, rfl⟩
    · exact isOpenEmbedding_comp (S := manSite) γ_upper χ_upper
    · exact isOpenEmbedding_comp (S := manSite) γ_lower χ_lower

/-- A sieve on a family of manifolds covers precisely when every point of the total space is hit
by a member that is an open embedding of total spaces. The maps of bases are not restricted, and
their images may leave out part of the base. -/
theorem mem_fembTopology_iff {k : ℕ} (V : manSite.FEmb k) (R : Sieve V) :
    R ∈ FEmb.grothendieckTopology manSite k V ↔
      ∀ a : manSite.reduction.obj V.obj.obj.left, ∃ (W : manSite.FEmb k) (χ : W ⟶ V),
        R χ ∧ StructuredManifoldSite.IsOpenEmbedding χ.hom.hom.left ∧
          a ∈ Set.range (manSite.reduction.map χ.hom.hom.left) := by
  refine ⟨fun covers a => ?_, fun reach => ?_⟩
  · obtain ⟨W, χ, χ_mem, ⟨upper_open, -⟩, hit⟩ :=
      exists_openEmbeddings_of_mem_fembTopology covers a
    exact ⟨W, χ, χ_mem, upper_open, hit⟩
  · -- it is enough to keep the members that are open embeddings on bases as well
    let P : Presieve V := fun W χ =>
      R χ ∧ StructuredManifoldSite.IsOpenEmbedding χ.hom.hom.left ∧
        StructuredManifoldSite.IsOpenEmbedding χ.hom.hom.right
    have P_cov : P ∈ FEmb.precoverage manSite k V := by
      refine (mem_precoverage_iff manSite k V P).2 ⟨fun _ _ kept => kept.2.1, fun a => ?_⟩
      obtain ⟨W, χ, χ_mem, upper_open, c, rfl⟩ := reach a
      obtain ⟨U, r, r_open, hit⟩ :=
        StructuredManifoldSite.Overlap.exists_refinement_of_isOpenEmbedding_total χ
          upper_open c
      exact ⟨U, r ≫ χ, ⟨R.downward_closed χ_mem r, r_open⟩, hit⟩
    have below : Sieve.generate P ≤ R :=
      (Sieve.generate_le_iff _ _).2 fun _ _ kept => kept.1
    exact GrothendieckTopology.superset_covering _ below
      (Precoverage.generate_mem_toGrothendieck P_cov)

/-- Not every bundle map between families underlies a morphism of `FEmb_d`. -/
theorem exists_bundle_map_not_femb_hom : ∃ (T : StructuredManifoldSite) (k : ℕ)
    (V W : T.FEmb k) (β : V.obj ⟶ W.obj), ∀ χ : V ⟶ W, χ.hom ≠ β :=
  ⟨manSite, 0, ⟨twoPointsOverPoint⟩, ⟨pointOverPoint⟩,
    foldPoints, fun χ _ => isEmpty_femb_hom_twoPoints_point.false χ⟩

end

end StructuredManifoldSite.SiteSanity
