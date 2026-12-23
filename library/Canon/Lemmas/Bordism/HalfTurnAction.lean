import Canon.Lemmas.Bordism.StandardSurfaceObj
import Canon.Lemmas.FiniteGauge.FieldTheory
import Canon.Lemmas.FiniteGauge.SurfaceStateSpace
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Topology.TorusChain.RowAxisTurn

/-!
# The half turn of a chain of tori acts non-trivially in a field theory

In the untwisted gauge theory with two group elements the half turn of a chain of at least two
tori moves the state that tests the holonomy along the longitude of the first torus; the half turns about the horizontal axes act differently.
-/

open Set Real Topology Filter StandardSurface LagrangianTorusModel
open AlgebraicTopology BordismB FiniteGauge FiniteGauge.StateSpace₃ CategoryTheory
open groupCohomology (isMulCocycle₃_one)
open StandardSurface.TorusChain.Atlas StandardSurface.TorusChain.Smooth
open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface.HalfTurnAction

open AlgebraicTopology.TorusCup (cover segLoop cover_zero cover_one_zero base)

/-- A map of the circle `ℝ / ℤ` of degree one that is `0` on the first and last third. -/
def squeeze (t : UnitAddCircle) : UnitAddCircle :=
  AddCircle.liftIco 1 0 (fun s : ℝ => ((max 0 (min 1 (3 * s - 1)) : ℝ) : UnitAddCircle)) t

/-- `squeeze` is continuous. -/
theorem continuous_squeeze : Continuous squeeze := by
  refine AddCircle.liftIco_zero_continuous ?_ ?_
  · norm_num
    exact (AddCircle.coe_period 1).symm
  · exact ((AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop)).continuousOn

/-- The value of `squeeze` on the class of a number in the unit interval. -/
theorem squeeze_coe {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    squeeze (s : UnitAddCircle) = ((max 0 (min 1 (3 * s - 1)) : ℝ) : UnitAddCircle) := by
  rcases hs.2.lt_or_eq with h | rfl
  · exact AddCircle.liftIco_coe_apply ⟨hs.1, by simpa using h⟩
  · rw [AddCircle.coe_period, ← QuotientAddGroup.mk_zero, squeeze,
      AddCircle.liftIco_coe_apply ⟨le_rfl, by norm_num⟩]
    norm_num
    exact (AddCircle.coe_period 1).symm

/-- Near `0` the map `squeeze` vanishes. -/
theorem squeeze_eq_zero {s : ℝ} (hs : |s| ≤ 1 / 3) : squeeze (s : UnitAddCircle) = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rcases le_or_gt 0 s with h | h
  · rw [squeeze_coe ⟨h, by linarith⟩,
      max_eq_left (le_trans (min_le_right _ _) (by linarith))]
    exact QuotientAddGroup.mk_zero _
  · rw [← AddCircle.coe_add_period (1 : ℝ) s, squeeze_coe ⟨by linarith, by linarith⟩,
      min_eq_left (by linarith), max_eq_right zero_le_one]
    exact AddCircle.coe_period 1

/-- The winding coordinate of the first torus, on the pieces. -/
def windPiece {g : ℕ} (a : ChainPiece g) : UnitAddCircle :=
  if a.1.1.val = 0 then squeeze (toY2 a.1.2).1 else 0

/-- On a neck the winding coordinate vanishes. -/
theorem windPiece_eq_of_neck {g : ℕ} {a b : ChainPiece g} (h : Neck g a b) :
    windPiece a = windPiece b := by
  obtain ⟨h1, -, h3, -⟩ := h
  have hb : windPiece b = 0 := if_neg (by omega)
  rw [hb, windPiece]
  split_ifs with ha
  · have e := toY2_exp (Complex.arg (a.1.2.1 : ℂ), Complex.arg (a.1.2.2 : ℂ))
    rw [Circle.exp_arg, Circle.exp_arg, Prod.mk.eta] at e
    rw [e]
    simp only [proj, turn, pt_zero]
    refine squeeze_eq_zero ?_
    have h4 : |Complex.arg (a.1.2.1 : ℂ)| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]
      simp only [distSqOne] at h3
      nlinarith [sq_nonneg (Complex.arg (a.1.2.2 : ℂ))]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_le_iff₀ (by positivity)]
    linarith [pi_gt_three]
  · rfl

/-- The winding coordinate of the first torus of the chain. -/
def wind (g : ℕ) : C(ChainSpace g, UnitAddCircle) where
  toFun := Quot.lift windPiece fun _ _ h => windPiece_eq_of_neck h
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    have h : Continuous fun q : Fin (chainLength g) × (Circle × Circle) =>
        if q.1.val = 0 then squeeze (toY2 q.2).1 else (0 : UnitAddCircle) := by
      refine continuous_prod_of_discrete_left.2 fun k => ?_
      by_cases hk : k.val = 0
      · refine (continuous_squeeze.comp (continuous_fst.comp toY2.continuous)).congr fun p => ?_
        simp [hk]
      · refine (continuous_const (y := (0 : UnitAddCircle))).congr fun p => ?_
        simp [hk]
    exact h.comp continuous_subtype_val

/-- The map to the torus `ℝ² / ℤ²` made of the winding coordinate and `0`. -/
def windTorus (g : ℕ) : C(ChainSpace g, Manifold.FlatTorus 2) :=
  Manifold.FlatTorus.ofProd.comp ((wind g).prodMk (ContinuousMap.const _ 0))

/-- The first piece of a chain of tori. -/
def first (g : ℕ) : Fin (chainLength (g + 1)) := ⟨0, by simp [chainLength]⟩

/-- Turns with second angle `π` avoid the discs. -/
theorem longitude_mem {g : ℕ} (k : Fin (chainLength (g + 1))) (z : Circle) :
    (z, Circle.exp π) ∈ chainRegion (g + 1) k := by
  have h : (1 : ℝ) / 16 < π ^ 2 := by nlinarith [two_le_pi]
  have e : Complex.arg (Circle.exp π : ℂ) = π := Circle.arg_exp (by linarith [pi_pos]) le_rfl
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · simp only [distSqOne, e]
    nlinarith [sq_nonneg (Complex.arg (z : ℂ))]
  · simp only [distSqNegOne, e]
    nlinarith [sq_nonneg (Complex.arg (-(z : ℂ)))]

/-- A loop of angles in the region of piece `k`, as a loop of the surface. -/
def pieceLoop {g : ℕ} (k : Fin (chainLength g)) {p : Circle × Circle} (c : Path p p)
    (hc : ∀ t, c t ∈ chainRegion g k) :
    Path (Quot.mk (Neck g) (⟨(k, c 0), hc 0⟩ : ChainPiece g) : (bordismObj g).carrier)
      (Quot.mk (Neck g) ⟨(k, c 0), hc 0⟩) where
  toFun t := Quot.mk (Neck g) ⟨(k, c t), hc t⟩
  continuous_toFun := continuous_quot_mk.comp
    (Continuous.subtype_mk (continuous_const.prodMk c.continuous) _)
  source' := rfl
  target' := congrArg (Quot.mk _) (Subtype.ext (by simp))

/-- The point with angles `(θ, π)` of piece `k`. -/
def longitudePoint {g : ℕ} (k : Fin (chainLength (g + 1))) (θ : ℝ) : ChainSpace (g + 1) :=
  Quot.mk _ ⟨(k, (Circle.exp θ, Circle.exp π)), longitude_mem _ _⟩

/-- The longitude of piece `k`, as a loop. -/
def longitudePath {g : ℕ} (k : Fin (chainLength (g + 1))) :
    Path (longitudePoint k 0) (longitudePoint k 0) where
  toFun t := longitudePoint k (2 * π * (t : ℝ))
  continuous_toFun := continuous_quot_mk.comp
    (Continuous.subtype_mk (continuous_const.prodMk
      ((Circle.exp.continuous.comp (by fun_prop)).prodMk continuous_const)) _)
  source' := by simp
  target' := by
    refine congrArg (Quot.mk _) (Subtype.ext ?_)
    simp

/-- The longitude of piece `k` begun at the opposite point. -/
def shiftedLongitude {g : ℕ} (k : Fin (chainLength (g + 1))) :
    Path (longitudePoint k π) (longitudePoint k π) where
  toFun t := longitudePoint k (π + 2 * π * (t : ℝ))
  continuous_toFun := continuous_quot_mk.comp
    (Continuous.subtype_mk (continuous_const.prodMk
      ((Circle.exp.continuous.comp (by fun_prop)).prodMk continuous_const)) _)
  source' := by simp
  target' := by
    refine congrArg (Quot.mk _) (Subtype.ext ?_)
    simp

/-- Loops with the same points have the same holonomy. -/
theorem toFun_congr {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]
    (τ : PathTransport X G) {a a' : X} (p : Path a a) (q : Path a' a') (h : ∀ t, p t = q t) :
    τ.toFun p = τ.toFun q := by
  obtain rfl : a = a' := p.source.symm.trans ((h 0).trans q.source)
  rw [Path.ext (funext h)]

/-- The two beginnings of a longitude have conjugate holonomies. -/
theorem exists_toFun_longitude {G : Type*} [Group G] {g : ℕ} (k : Fin (chainLength (g + 1)))
    (τ : PathTransport (ChainSpace (g + 1)) G) :
    ∃ a b, τ.toFun (longitudePath k) = a * b ∧ τ.toFun (shiftedLongitude k) = b * a := by
  let δ : Path (longitudePoint k 0) (longitudePoint k π) :=
    { toFun := fun t => longitudePoint k (π * (t : ℝ))
      continuous_toFun := continuous_quot_mk.comp
        (Continuous.subtype_mk (continuous_const.prodMk
          ((Circle.exp.continuous.comp (by fun_prop)).prodMk continuous_const)) _)
      source' := by simp
      target' := by simp }
  let δ' : Path (longitudePoint k π) (longitudePoint k 0) :=
    { toFun := fun t => longitudePoint k (π + π * (t : ℝ))
      continuous_toFun := continuous_quot_mk.comp
        (Continuous.subtype_mk (continuous_const.prodMk
          ((Circle.exp.continuous.comp (by fun_prop)).prodMk continuous_const)) _)
      source' := by simp
      target' := by
        refine congrArg (Quot.mk _) (Subtype.ext ?_)
        simp [← two_mul] }
  have hp : ∀ {θ θ' : ℝ}, Circle.exp θ = Circle.exp θ' →
      longitudePoint k θ = longitudePoint k θ' := fun h =>
    congrArg (Quot.mk _) (Subtype.ext (by simp only [h]))
  refine ⟨τ.toFun δ, τ.toFun δ', ?_, ?_⟩
  · rw [← τ.map_trans]
    refine congrArg τ.toFun (Path.ext (funext fun t => ?_))
    rw [Path.trans_apply]
    split_ifs
    · exact hp (congrArg Circle.exp (by ring))
    · exact hp (congrArg Circle.exp (by ring))
  · rw [← τ.map_trans]
    refine congrArg τ.toFun (Path.ext (funext fun t => ?_))
    rw [Path.trans_apply]
    split_ifs
    · exact hp (congrArg Circle.exp (by ring))
    · refine hp ((Circle.periodic_exp _).symm.trans (congrArg Circle.exp (by ring))).symm

/-- The winding coordinate on the longitude of the first torus. -/
theorem windTorus_longitudePath (g : ℕ) (t : unitInterval) :
    windTorus (g + 1) (longitudePath (first g) t) =
      Manifold.FlatTorus.ofProd (cover (max 0 (min 1 (3 * (t : ℝ) - 1)), 0)) := by
  change Manifold.FlatTorus.ofProd (squeeze (toY2 _).1, 0) = _
  have hturn : (turn (2 * π * (t : ℝ), π)) 0 = (t : ℝ) := by
    simp only [turn, pt_zero]
    field_simp
  have hY := toY2_exp (2 * π * (t : ℝ), π)
  rw [hY]
  simp only [proj, hturn, squeeze_coe t.2, cover, ContinuousMap.coe_mk, QuotientAddGroup.mk_zero]

/-- Off the first torus the winding coordinate is `0`. -/
theorem windTorus_longitudePath_of_ne {g : ℕ} {k : Fin (chainLength (g + 1))} (hk : k.val ≠ 0)
    (t : unitInterval) :
    windTorus (g + 1) (longitudePath k t) = Manifold.FlatTorus.ofProd base := by
  change Manifold.FlatTorus.ofProd (windPiece (g := g + 1)
    ⟨(k, (Circle.exp (2 * π * (t : ℝ)), Circle.exp π)), longitude_mem _ _⟩,
    (0 : UnitAddCircle)) = _
  rw [windPiece, if_neg hk]
  rfl

/-- A bundle whose holonomy is `x` along the longitude of the first torus and `1` along the
other longitudes. -/
theorem exists_transport {G : Type} [Group G] (x : G) (g : ℕ) :
    ∃ τ : PathTransport (ChainSpace (g + 1)) G,
      τ.toFun (longitudePath (first g)) = x ∧
        ∀ k : Fin (chainLength (g + 1)), k.val ≠ 0 → τ.toFun (longitudePath k) = 1 := by
  obtain ⟨τ₀, hτ₀, -⟩ := exists_pathTransport_flatTorus x
  refine ⟨τ₀.comap (windTorus (g + 1)), ?_, fun k hk => ?_⟩
  · let line : Path ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
      { toFun := fun t => (1 - (t : ℝ)) • ((0 : ℝ), (0 : ℝ)) + (t : ℝ) • ((1 : ℝ), (0 : ℝ))
        source' := by simp
        target' := by simp }
    let bent : Path ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
      { toFun := fun t => (max 0 (min 1 (3 * (t : ℝ) - 1)), 0)
        source' := by norm_num
        target' := by norm_num }
    have hb : windTorus (g + 1) (longitudePoint (first g) 0) = Manifold.FlatTorus.ofProd base := by
      rw [← (longitudePath (first g)).source, windTorus_longitudePath]
      norm_num [cover, base]
    have hh := ((SimplyConnectedSpace.paths_homotopic bent line).map
      (Manifold.FlatTorus.ofProd.comp cover)).pathCast
        (x₂ := Manifold.FlatTorus.ofProd base) (x₃ := Manifold.FlatTorus.ofProd base)
        (congrArg Manifold.FlatTorus.ofProd cover_zero.symm)
        (congrArg Manifold.FlatTorus.ofProd cover_one_zero.symm)
    have h1 := τ₀.map_homotopic hh
    have h2 : τ₀.toFun ((line.map (Manifold.FlatTorus.ofProd.comp cover).continuous).cast
        (congrArg Manifold.FlatTorus.ofProd cover_zero.symm)
        (congrArg Manifold.FlatTorus.ofProd cover_one_zero.symm)) = x := hτ₀
    change τ₀.toFun ((longitudePath (first g)).map (windTorus (g + 1)).continuous) = x
    rw [← h2, ← h1]
    exact toFun_congr τ₀ _ _ fun t => windTorus_longitudePath g t
  · change τ₀.toFun ((longitudePath k).map (windTorus (g + 1)).continuous) = 1
    rw [toFun_congr τ₀ _ (Path.refl (Manifold.FlatTorus.ofProd base))
      fun t => windTorus_longitudePath_of_ne hk t]
    exact τ₀.map_refl _

/-- In the untwisted theory an orientation-preserving diffeomorphism takes the state of a loop
test to the state of the test of a loop with the same values as its image. -/
theorem exists_loopTest {G : Type} [Group G] [Finite G] {S : BordismB.ClosedOrientedManifold 2}
    (f : G → ℂ) (hf : ∀ a b, f (a * b) = f (b * a))
    (h : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier)
    (hh : S.orientation.Preserves S.orientation h) {a b : S.carrier} (γ : Path a a) (γ' : Path b b)
    (hγ : ∀ τ : PathTransport S.carrier G,
      f (τ.toFun (γ.map h.continuous)) = f (τ.toFun γ')) :
    ∃ φ φ' : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S,
      (∀ τ y, Manifold.IsFundamentalCycle S.orientation y → φ τ y = f (τ.toFun γ)) ∧
      (∀ τ y, Manifold.IsFundamentalCycle S.orientation y → φ' τ y = f (τ.toFun γ')) ∧
      (dwTQFT (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one).inducedMap h hh φ = φ' := by
  have hg : ∀ {c : S.carrier} (δ : Path c c) (τ : PathTransport S.carrier G) (u : S.carrier → G),
      f ((τ.gauge u).toFun δ) = f (τ.toFun δ) := fun δ τ u => by
    rw [PathTransport.gauge_toFun, hf, ← mul_assoc, mul_inv_cancel, one_mul]
  obtain ⟨φ, hφ⟩ := exists_apply_eq_of_one (G := G) (S := S) (fun τ => f (τ.toFun γ)) (hg γ)
  obtain ⟨φ', hφ'⟩ := exists_apply_eq_of_one (G := G) (S := S) (fun τ => f (τ.toFun γ')) (hg γ')
  refine ⟨φ, φ', hφ, hφ', ?_⟩
  have e : (dwTQFT (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one).inducedMap h hh =
      (StateSpace₃.map (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one h hh).toLinearMap := by
    change amplitude (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one (BordismB.ofDiffeo _ _) = _
    exact amplitude_ofDiffeo _ _
  rw [e]
  refine StateSpace₃.ext fun τ y => ?_
  refine (StateSpace₃.map_apply h hh φ τ y).trans ?_
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · rw [hφ _ _ (hy.push_diffeomorph h.symm (preserves_symm _ hh)), hφ' _ _ hy]
    exact hγ τ
  · rw [StateSpace₃.apply_of_not_isFundamentalCycle φ' τ hy,
      StateSpace₃.apply_of_not_isFundamentalCycle]
    intro h2
    refine hy ?_
    have h3 := h2.push_diffeomorph h hh
    rw [← singularChainPush_comp, show (ContinuousMap.mk h h.continuous).comp
      ⟨h.symm, h.symm.continuous⟩ = ContinuousMap.id _ from
        ContinuousMap.ext h.apply_symm_apply, singularChainPush_id] at h3
    exact h3

/-- The half turn takes the test of a longitude to that of the longitude opposite to it. -/
theorem exists_loopTest_halfTurn {G : Type} [Group G] [Finite G] (f : G → ℂ)
    (hf : ∀ a b, f (a * b) = f (b * a)) {g : ℕ} {k k' : Fin (chainLength (g + 1))}
    (hk : k.val + k'.val = g) :
    ∃ φ φ' : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one (bordismObj (g + 1)),
      (∀ τ y, Manifold.IsFundamentalCycle (bordismObj (g + 1)).orientation y →
        φ τ y = f (τ.toFun (longitudePath k))) ∧
      (∀ τ y, Manifold.IsFundamentalCycle (bordismObj (g + 1)).orientation y →
        φ' τ y = f (τ.toFun (longitudePath k'))) ∧
      (dwTQFT (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one).inducedMap
        (halfTurn (g + 1)) (preserves_halfTurn (g + 1)) φ = φ' := by
  obtain rfl : k' = k.rev := Fin.ext (by
    have := Fin.val_rev k
    have : chainLength (g + 1) = g + 1 := rfl
    omega)
  refine exists_loopTest (S := (bordismObj (g + 1))) f hf _ _ (longitudePath k)
    (longitudePath k.rev) fun τ => ?_
  obtain ⟨a, b, hab, hba⟩ := exists_toFun_longitude k.rev τ
  rw [hab, hf, ← hba]
  exact congrArg f (toFun_congr τ _ _ fun t => congrArg (Quot.mk _) (Subtype.ext
    (Prod.ext rfl (Prod.ext (Circle.exp_add _ _).symm rfl))))

/-- For at least two tori the states of the tests of the first and the last longitude differ,
and the half turn exchanges them. -/
theorem exists_exchange (g : ℕ) :
    ∃ φ φ' : StateSpace₃ (fun _ _ _ : Multiplicative (ZMod 2) => (1 : Circle)) isMulCocycle₃_one
        (bordismObj (g + 2)),
      (dwTQFT (fun _ _ _ : Multiplicative (ZMod 2) => (1 : Circle)) isMulCocycle₃_one).inducedMap
        (halfTurn (g + 2)) (preserves_halfTurn (g + 2)) φ = φ' ∧ φ ≠ φ' ∧
      (∀ τ y, Manifold.IsFundamentalCycle (bordismObj (g + 2)).orientation y →
        φ τ y = if τ.toFun (longitudePath (first (g + 1))) = Multiplicative.ofAdd 1 then 1
          else 0) ∧
      (∀ τ y, Manifold.IsFundamentalCycle (bordismObj (g + 2)).orientation y →
        φ' τ y = if τ.toFun (longitudePath (g := g + 1) (Fin.last (g + 1))) =
          Multiplicative.ofAdd 1 then 1 else 0) := by
  classical
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hx : (1 : Multiplicative (ZMod 2)) ≠ x := by decide
  obtain ⟨φ, φ', hφ, hφ', h⟩ := exists_loopTest_halfTurn (fun a => if a = x then 1 else 0)
    (fun a b => by rw [mul_comm]) (g := g + 1) (k := first (g + 1))
    (k' := Fin.last (g + 1)) (by simp [first])
  refine ⟨φ, φ', h, fun he => ?_, hφ, hφ'⟩
  obtain ⟨τ, hτ, hτ'⟩ := exists_transport x (g + 1)
  obtain ⟨y, hy⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace
    (bordismObj (g + 2)).orientation (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have h1 := hφ τ y hy
  rw [he, hφ' τ y hy, hτ, if_pos rfl] at h1
  have h2 : τ.toFun (longitudePath (g := g + 1) (Fin.last (g + 1))) = 1 :=
    hτ' _ (Nat.succ_ne_zero g)
  exact zero_ne_one ((if_neg fun e => hx (h2.symm.trans e)).symm.trans h1)

/-- For at least two tori some theory has a half turn that moves a state. -/
theorem exists_inducedMap_ne (g : ℕ) :
    ∃ F : TQFT 2 (ModuleCat.{0} ℂ),
      F.inducedMap (halfTurn (g + 2)) (preserves_halfTurn (g + 2)) ≠ LinearMap.id := by
  obtain ⟨φ, φ', h, hne, -⟩ := exists_exchange g
  exact ⟨dwTQFT _ isMulCocycle₃_one, fun H => hne ((DFunLike.congr_fun H φ).symm.trans h)⟩

/-- The holonomy along a loop run backwards is inverse. -/
theorem toFun_symm {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]
    (τ : PathTransport X G) {a : X} (γ : Path a a) : τ.toFun γ.symm = (τ.toFun γ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← τ.map_trans, τ.map_homotopic ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩, τ.map_refl]

/-- The half turn about the axis of the row, as a diffeomorphism of the object. -/
def rowAxisTurn (g : ℕ) : (bordismObj g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (bordismObj g).carrier :=
  TorusChain.RowAxisTurn.axisDiffeo g

/-- It preserves the orientation of the object. -/
theorem preserves_rowAxisTurn (g : ℕ) :
    (bordismObj g).orientation.Preserves (bordismObj g).orientation (rowAxisTurn g) :=
  TorusChain.RowAxisTurn.preservesAt_axisMap

/-- With three group elements the half turns about the horizontal axes do not take the test of
the longitude of one torus to itself. -/
theorem inducedMap_horizontal_ne
    {φ φ' : StateSpace₃ (fun _ _ _ : Multiplicative (ZMod 3) => (1 : Circle)) isMulCocycle₃_one
      (bordismObj 1)}
    (hφ : ∀ τ y, Manifold.IsFundamentalCycle (bordismObj 1).orientation y →
      φ τ y = if τ.toFun (longitudePath (first 0)) = Multiplicative.ofAdd 1 then 1 else 0)
    (hφ' : ∀ τ y, Manifold.IsFundamentalCycle (bordismObj 1).orientation y →
      φ' τ y = if τ.toFun (longitudePath (first 0)) = Multiplicative.ofAdd 1 then 1 else 0) :
    (dwTQFT (fun _ _ _ : Multiplicative (ZMod 3) => (1 : Circle)) isMulCocycle₃_one).inducedMap
        (rowAxisTurn 1) (preserves_rowAxisTurn 1) φ ≠ φ' ∧
      (dwTQFT (fun _ _ _ : Multiplicative (ZMod 3) => (1 : Circle)) isMulCocycle₃_one).inducedMap
        ((halfTurn 1).trans (rowAxisTurn 1))
        (preserves_trans (preserves_halfTurn 1)
          (preserves_rowAxisTurn 1)) φ ≠ φ' := by
  classical
  let G := Multiplicative (ZMod 3)
  let x : G := Multiplicative.ofAdd 1
  let f : G → ℂ := fun a => if a = x then 1 else 0
  obtain ⟨τ, hτ, -⟩ := exists_transport x 0
  obtain ⟨y, hy⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace
    (bordismObj 1).orientation (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have hs : τ.toFun (shiftedLongitude (first 0)) = x := by
    obtain ⟨a, b, hab, hba⟩ := exists_toFun_longitude (first 0) τ
    exact hba.trans ((mul_comm b a).trans (hab.symm.trans hτ))
  have hne : f x ≠ f x⁻¹ := by
    have : x⁻¹ ≠ x := by decide
    simp [f, this]
  -- the image of the test under a map reversing the longitude takes the value of the inverse
  have key : ∀ (d : (bordismObj 1).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (bordismObj 1).carrier)
      (hd : (bordismObj 1).orientation.Preserves (bordismObj 1).orientation d),
      τ.toFun ((longitudePath (first 0)).map d.continuous) = x⁻¹ →
      (dwTQFT (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one).inducedMap d hd φ ≠ φ' := by
    intro d hd hτd H
    have e : (dwTQFT (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one).inducedMap d hd =
        (StateSpace₃.map (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one d hd).toLinearMap := by
      change amplitude (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one
        (BordismB.ofDiffeo _ _) = _
      exact amplitude_ofDiffeo _ _
    rw [e] at H
    have h1 := congrArg (fun ψ => ψ.1 τ y) H
    have h2 := ((hφ _ _ (hy.push_diffeomorph d.symm (preserves_symm _ hd))).symm.trans
      ((StateSpace₃.map_apply d hd φ τ y).symm.trans h1)).trans (hφ' _ _ hy)
    exact hne ((congrArg f hτ).symm.trans (h2.symm.trans (congrArg f hτd)))
  refine ⟨key _ _ ?_, key _ _ ?_⟩
  · rw [← hτ, ← toFun_symm]
    refine toFun_congr τ _ _ fun t => congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl
      (Prod.ext ?_ ?_)))
    · change (Circle.exp (2 * π * (t : ℝ)))⁻¹ = Circle.exp (2 * π * (1 - (t : ℝ)))
      rw [← Circle.exp_neg, ← Circle.periodic_exp]
      congr 1
      ring
    · change (Circle.exp π)⁻¹ = Circle.exp π
      rw [← Circle.exp_neg, ← Circle.periodic_exp]
      congr 1
      ring
  · rw [← hs, ← toFun_symm]
    refine toFun_congr τ _ _ fun t => congrArg (Quot.mk _) (Subtype.ext (Prod.ext
      (Subsingleton.elim (α := Fin 1) _ _) (Prod.ext ?_ ?_)))
    · change (Circle.exp π * Circle.exp (2 * π * (t : ℝ)))⁻¹ =
        Circle.exp (π + 2 * π * (1 - (t : ℝ)))
      rw [← Circle.exp_add, ← Circle.exp_neg, ← Circle.periodic_exp,
        ← Circle.periodic_exp (-(π + 2 * π * (t : ℝ)) + 2 * π)]
      congr 1
      ring
    · change (Circle.exp π)⁻¹ = Circle.exp π
      rw [← Circle.exp_neg, ← Circle.periodic_exp]
      congr 1
      ring

end StandardSurface.HalfTurnAction
