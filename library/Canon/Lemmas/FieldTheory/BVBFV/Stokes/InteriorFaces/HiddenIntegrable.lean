/-
Integrability over the fibre of a collapse in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceIntegrable
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphPointFactors
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Limit

/-!
# Integrability over the fibre of a collapse in the interior

The limit of the internal product of a cluster collapsing at a given interior point is integrable
over the relative positions.  The bound on the faces of clusters in the interior holds for all
points of collapse near the given one with the same forms, as velocities that respect the scales
near one of them do so near the other, and is averaged over these points.

## Main results

* `BVBFV.IsPairTame.translate`: moving a pair away from the boundary.
* `BVBFV.exists_padded_bound`: forms of higher degree with given values.
* `BVBFV.integrableOn_hiddenFace`: **the integrability.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The largest coordinate is at most the norm. -/
theorem coordinateNorm_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) :
    coordinateNorm v ≤ ‖v‖ :=
  coordinateNorm_le fun i => by simpa using PiLp.norm_apply_le v i

/-- A velocity respecting the scales of a pair respects those of a translate of the pair at height
at least `h`. -/
theorem IsPairTame.translate {n : ℕ} {C h : ℝ} (hh : 0 < h)
    {a b a' b' : EuclideanSpace ℝ (Fin (n + 1))} (ha : h ≤ a' 0) (hd : b' - a' = b - a)
    {v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hv : IsPairTame C a b v) (hv2 : ‖v.2‖ ≤ C) :
    IsPairTame (C * (1 + 4 / h)) a' b' v := by
  obtain ⟨h1, σ, lam, hlam, hlamσ, -, -, h4, h5⟩ := hv
  have hC : 0 ≤ C := (norm_nonneg _).trans h1
  have hCK : C ≤ C * (1 + 4 / h) :=
    le_mul_of_one_le_right hC (le_add_of_nonneg_right (by positivity))
  have hfar : ∀ d, h / 2 ≤ d → 2 * C ≤ C * (1 + 4 / h) * d := fun d hd => by
    have h2 : C * (1 + 4 / h) * (h / 2) = C * (h / 2) + 2 * C := by field_simp; ring
    have h3 : C * (1 + 4 / h) * (h / 2) ≤ C * (1 + 4 / h) * d :=
      mul_le_mul_of_nonneg_left hd (hC.trans hCK)
    have : 0 ≤ C * (h / 2) := by positivity
    linarith
  have hσ : lam * min σ (h / 2) ≤ C :=
    (mul_le_mul_of_nonneg_left (min_le_left σ (h / 2)) hlam).trans hlamσ
  refine ⟨h1.trans hCK, min σ (h / 2), lam, hlam, hσ.trans hCK,
    fun he => absurd he (by have := min_le_right σ (h / 2); linarith), fun _ => ?_,
    fun he => hd ▸ h4 (hd ▸ he.trans (min_le_left _ _)), fun he => ?_⟩
  · refine ⟨?_, ?_⟩
    · refine (((abs_apply_le_coordinateNorm _ _).trans (coordinateNorm_le_norm _)).trans h1).trans ?_
      linarith [hfar (a' 0) (by linarith)]
    · linarith [hfar (a' 0) (by linarith)]
  · rw [hd] at he ⊢
    rcases min_lt_iff.1 he with he | he
    · have hd0 : 0 ≤ coordinateNorm (b - a) := norm_nonneg _
      obtain ⟨h6, h7⟩ := h5 he
      exact ⟨h6.trans (mul_le_mul_of_nonneg_right hCK hd0),
        ((mul_le_mul_of_nonneg_left (min_le_left σ (h / 2)) hlam).trans h7).trans
          (mul_le_mul_of_nonneg_right hCK hd0)⟩
    · refine ⟨?_, by linarith [hfar _ he.le]⟩
      refine (coordinateNorm_le_norm _).trans ((norm_sub_le _ _).trans ?_)
      linarith [hfar _ he.le]

/-- **Forms of higher degree with given values**: a product of forms bounded on a bounded set of
vectors gives, on frames on which some functionals vanish preceded by vectors dual to them, the
values of one form bounded on the same vectors. -/
theorem exists_padded_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : ℕ}
    (β : Fin c → W →L[ℝ] ℝ) (x : Fin c → W) (hx : ∀ a b, β a (x b) = if a = b then 1 else 0)
    {J : Type*} (L : List J) (deg : J → ℕ) (C R : ℝ) (N : ℕ) :
    ∃ K : ℝ, ∀ (S : Set W) (A : ∀ i, W [⋀^Fin (deg i)]→L[ℝ] ℝ), (∀ y ∈ S, ‖y‖ ≤ C) →
      (∀ i ∈ L, ∀ u, (∀ k, u k ∈ S) → |A i u| ≤ R) →
      ∃ Ω : W [⋀^Fin (c + N)]→ₗ[ℝ] ℝ, (∀ u, (∀ k, u k ∈ S) → |Ω u| ≤ K) ∧
        ∀ f : Fin N → W, (∀ a k, β a (f k) = 0) →
          Ω (Fin.append x f) = wedgeValue (L.map fun i => (⟨deg i, A i⟩ : HomForm W)) f := by
  classical
  let det : (Fin c → ℝ) [⋀^Fin c]→L[ℝ] ℝ :=
    { (Matrix.detRowAlternating : (Fin c → ℝ) [⋀^Fin c]→ₗ[ℝ] ℝ) with
      cont := Continuous.matrix_det continuous_id }
  let Φ : W [⋀^Fin c]→L[ℝ] ℝ := det.compContinuousLinearMap (ContinuousLinearMap.pi β)
  have hΦx : Φ x = 1 := by
    have h : (ContinuousLinearMap.pi β : W →L[ℝ] Fin c → ℝ) ∘ x =
        (1 : Matrix (Fin c) (Fin c) ℝ) := by
      funext b
      funext a
      simp [hx, Matrix.one_apply, eq_comm]
    show Matrix.det ((ContinuousLinearMap.pi β : W →L[ℝ] Fin c → ℝ) ∘ x) = 1
    rw [h]
    exact Matrix.det_one
  obtain ⟨K, -, hK⟩ := exists_wedgeValue_bound (V := W) (none :: L.map some)
    (fun i : Option J => i.elim c deg) (max (max R 0) (‖Φ‖ * max C 0 ^ c))
    ((le_max_right R 0).trans (le_max_left _ _)) (c + N)
  refine ⟨K, fun S A hC hA => ?_⟩
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue
    ((⟨c, Φ⟩ : HomForm W) :: L.map fun i => ⟨deg i, A i⟩) (c + N)
  refine ⟨Ω, fun u hu => ?_, fun f hf => ?_⟩
  · rw [hΩ]
    let A' : ∀ i : Option J, W [⋀^Fin (i.elim c deg)]→L[ℝ] ℝ := fun i => match i with
      | none => Φ
      | some i => A i
    have h := hK S A' (fun i hi w hw => ?_) u hu
    · simpa [List.map_map, Function.comp_def, A'] using h
    rcases i with _ | i
    · refine le_trans ?_ (le_max_right _ _)
      refine (Φ.le_opNorm w).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (Finset.prod_le_prod (fun k _ => norm_nonneg _) fun k _ =>
        (hC _ (hw k)).trans (le_max_left C 0)).trans_eq (by simp)
    · exact ((hA i (by simpa using hi) w hw).trans (le_max_left _ _)).trans (le_max_left _ _)
  rw [hΩ]
  set l := L.map fun i => (⟨deg i, A i⟩ : HomForm W)
  by_cases hN : degreeSum l = N
  · have hkill : ∀ k (z : Fin c → W) (a : Fin c), z a = f k → Φ z = 0 := fun k z a hz => by
      show det (ContinuousLinearMap.pi β ∘ z) = 0
      exact det.map_coord_zero a (funext fun b => by simp [hz, hf])
    rw [wedgeValue_cons_wedgeForm _ l (M := 0 + N) (by omega) (by simp)]
    refine (wedgeAt_append_frame (p := c) (q := 0) Φ (wedgeForm (0 + N) l) x f hkill).trans ?_
    rw [Manifold.WedgeAlgebra.wedgeAt_comm]
    refine (congrArg (_ • ·) (Manifold.LocalCohomology.wedgeAt_degree_zero _ _ _)).trans ?_
    simp only [Nat.mul_zero, pow_zero, one_smul, frameContraction_apply, wedgeForm_apply]
    rw [show ((x ∘ ⇑(finCongr _)) ∘ ⇑(finCongr _)) = x from funext fun k => by simp, hΦx, mul_one]
    rw [wedgeValue_congr_cast l (Nat.zero_add N) f]
    congr 1
    funext k
    exact Fin.addCases (fun b => b.elim0) (fun b => by
      simp
      exact (congrArg _ (Fin.ext (by simp))).trans (Fin.append_right ![] f b)) k
  · rw [wedgeValue_of_degreeSum_ne hN, wedgeValue_of_degreeSum_ne
      (show degreeSum ((⟨c, Φ⟩ : HomForm W) :: l) ≠ c + N by simp only [degreeSum]; omega)]

/-- Products pulled back by two maps agree on vectors with the same images. -/
theorem wedgeValue_map_comp_congr {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : List (HomForm V)) (A : W →L[ℝ] V) (B : U →L[ℝ] V) {N : ℕ} (w : Fin N → W)
    (w' : Fin N → U) (h : A ∘ w = B ∘ w') :
    wedgeValue (L.map (·.comp A)) w = wedgeValue (L.map (·.comp B)) w' := by
  rw [wedgeValue_map_comp, wedgeValue_map_comp, h]

section Hidden

variable {n j : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {τ'' : Fin (j + 2) → V.Monomial}
  {Q : HalfEdge V G τ'' ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G τ'' ([] : List (G.variables ι).Point))}

/-- The differential of a relative position is the relative position on the slice at zero. -/
theorem interiorRelativeDeriv_eq (v : Fin (j + 2)) (h : ConfigurationVector n j 1) :
    interiorRelativeDeriv v h = interiorRelative 0 h v := by
  have h0 : interiorRelative (n := n) (j := j) 0 0 v = 0 := by
    refine Fin.cases ?_ (fun v => Fin.cases ?_ (fun v => ?_) v) v
    · simp [interiorRelative]
    · ext a
      refine Fin.cases ?_ (fun a => ?_) a <;> simp [interiorRelative]
    · simp [interiorRelative]
  have := interiorRelative_add 0 0 h v
  rw [zero_add, h0, zero_add] at this
  exact this.symm

/-- **The limit of the internal product of a cluster is integrable over the relative positions**
at every interior point, on vectors of the standard basis. -/
theorem integrableOn_hiddenFace (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hQ : IsJoining V G τ'' ([] : List (G.variables ι).Point) Q) {p : P.M}
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) (ε : ℝ) {q : ℕ} (i : Fin q → Fin (n + 1)) :
    IntegrableOn (fun u => limUnder (𝓝[>] 0) fun t => hiddenFaceIntegrand V G τ'' Q p ε
      (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) t u)
      (interiorDomain ε) := by
  classical
  -- the cluster as a configuration
  let σ : Fin (j + 2) ⊕ Fin 0 ≃ Fin (j + 2) := Equiv.sumEmpty (Fin (j + 2)) (Fin 0)
  let x₀ : Fin (j + 2) → P.M := fun _ => p
  let y₀ : Fin (boundaryCount G ([] : List (G.variables ι).Point)) → P.N := fun b => b.elim0
  let X := ConfigurationVector n (0 + 1) (boundaryCount G ([] : List (G.variables ι).Point))
  let bs := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let base : EuclideanSpace ℝ (Fin (n + 1)) → X := fun w => (fun _ => w, 0)
  let E := extChartAt (𝓡∂ (n + 1)) p
  let b₀ : X := base (E p)
  let Cfg := ConfigurationVector n (j + 2) (boundaryCount G ([] : List (G.variables ι).Point))
  let S : List (PointFactor n (j + 2) (boundaryCount G ([] : List (G.variables ι).Point)) P.M P.N) :=
    (innerFactorSlots σ (τ := τ'') Q).map (slotPointFactor (innerTarget σ (τ := τ'') Q))
  let fv : Fin (q + (j * (n + 1) + 1 * n)) → X × ConfigurationVector n j 1 :=
    Fin.append (fun a => (base (bs (i a)), 0)) fun a => (0, interiorFrame n j a)
  let fm : ℝ → Fin (q + (j * (n + 1) + 1 * n)) → Cfg :=
    fun t l => interiorModelMap σ t ((fv l).1, interiorSlice 0 (fv l).2)
  have hS : ∀ f ∈ S, f.IsRegular := by
    intro f hf
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hf
    rcases s with (v | b) | h
    · exact V.isSmooth (τ'' v)
    · exact b.elim0
    · simp only [innerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_right, List.mem_filter, Bool.and_eq_true] at hs
      obtain ⟨h', hh⟩ := Option.isSome_iff_exists.1 hs.2.1
      show (insertionPointFactor h (innerTarget σ (τ := τ'') Q h)).IsRegular
      rw [show innerTarget σ (τ := τ'') Q h = Sum.inl h' by simp [innerTarget, hh]]
      exact (hQ h h' hh).2.vertex_ne
  have hbase : (x₀, y₀) ∈ interiorLocus P σ := fun _ => rfl
  have hE0 : 0 < E p 0 := by
    have h := hp
    rwa [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace] at h
  have hzero : ∀ u, interiorBlowup σ ((0 : ℝ), b₀, interiorSlice ε u) =
      ((fun _ => E p, 0) : Cfg) := by
    intro u
    refine Prod.ext (funext fun v => ?_) (funext fun b => b.elim0)
    obtain ⟨v | v, rfl⟩ := σ.surjective v
    · simp [interiorBlowup, interiorModelMap_fst_inl, b₀, base]
    · exact v.elim0
  set R := interiorBlowupRegion σ P x₀ y₀ p
  have hR : ∀ u ∈ interiorDomain (n := n) (j := j) ε, ((0 : ℝ), b₀, interiorSlice ε u) ∈ R := by
    intro u hu
    refine ⟨le_rfl, ?_, ⟨⟨⟨fun v => ?_, fun b => b.elim0⟩, fun b => b.elim0, fun a b _ =>
      (Fin.eq_zero a).trans (Fin.eq_zero b).symm, fun b => b.elim0⟩, fun _ => hE0⟩, ?_,
      fun h => absurd h (lt_irrefl _)⟩
    · show Function.Injective (Fin.cons 0 (interiorSlice ε u) : Fin (j + 2) → _)
      rw [show (Fin.cons 0 (interiorSlice ε u) : Fin (j + 2) → _) = interiorRelative ε u from
        funext fun v => by
          obtain rfl | ⟨v, rfl⟩ := v.eq_zero_or_eq_succ <;> simp [interiorSlice, interiorRelative]]
      exact hu
    · obtain rfl : v = 0 := Fin.eq_zero v
      exact mem_extChartAt_target p
    · rw [hzero]
      exact ⟨fun v => mem_extChartAt_target p, fun b => b.elim0⟩
  -- the limit
  obtain ⟨g, hg, hlim⟩ := exists_wedgeValue_limit (P := P) (x₀ := x₀) (y₀ := y₀) (G := G) (S := S)
    (R := R) (Bl := interiorBlowup σ) (Z := ConfigurationVector n j 1)
    (X := InteriorModel n j 0 (boundaryCount G ([] : List (G.variables ι).Point)))
    (ι := fun u => (b₀, interiorSlice ε u))
    (frame := fun l => ((0 : ℝ), ((fv l).1, interiorSlice 0 (fv l).2)))
    (continuous_const.prodMk (continuous_pi fun v => by
      refine ((interiorRelativeDeriv v.succ).continuous.const_add
        (interiorRelative ε 0 v.succ)).congr fun u => ?_
      show _ = interiorRelative ε u v.succ
      simpa using (interiorRelative_add ε 0 u v.succ).symm))
    (fun f hf => exists_interiorExtension heta hbase rfl (hS f hf))
    fun u hu => eventually_mem_interiorBlowupRegion hbase rfl hu
  -- it is the limit of the internal products
  have heq : ∀ u ∈ interiorDomain (n := n) (j := j) ε,
      (limUnder (𝓝[>] 0) fun t => hiddenFaceIntegrand V G τ'' Q p ε (fun a => bs (i a)) t u) =
        g u := by
    intro u hu
    refine ((hlim u (hR u hu)).congr' ?_).limUnder_eq
    filter_upwards [eventually_mem_interiorBlowupRegion hbase rfl (hR u hu), self_mem_nhdsWithin,
      eventually_mfderiv_interiorPoints hp ε u] with t hmem ht hderiv
    set v₁ := interiorBlowup σ (t, b₀, interiorSlice ε u)
    have hv₁ : v₁ ∈ straightRegion P x₀ y₀ := hmem.2.2.2.1
    have hpts : straightBulk P x₀ v₁ = interiorPoints p ε t (0, u) := funext fun v => by
      show E.symm (v₁.1 v) = _
      obtain ⟨v | v, rfl⟩ := σ.surjective v
      · simp only [v₁, interiorBlowup, interiorModelMap_fst_inl, interiorModelBulk_interiorSlice]
        show E.symm (E p + t • interiorRelative ε u v) =
          E.symm (E p + 0 + t • interiorRelative ε u v)
        rw [add_zero]
      · exact v.elim0
    have hf : ∀ f : PointFactor n (j + 2) (boundaryCount G ([] : List (G.variables ι).Point)) P.M P.N,
        straightValue P x₀ y₀ G v₁ f = (f.value G (interiorPoints p ε t (0, u))
          (fun b => b.elim0)).compContinuousLinearMap (straightTangent P x₀ y₀ v₁) := fun f => by
      rw [← straightValue_eq hincl hv₁ f, hpts,
        show straightBoundary P y₀ v₁ = (fun b => b.elim0) from funext fun b => b.elim0]
      rfl
    rw [show hiddenFaceIntegrand V G τ'' Q p ε (fun a => bs (i a)) t u = _ from
      hiddenFaceIntegrand_eq σ (τ := τ'') (Q := Q) p ε (fun a => bs (i a)) t u]
    have hframe : straightTangent P x₀ y₀ v₁ ∘
        (fderiv ℝ (interiorBlowup σ) (t, b₀, interiorSlice ε u) ∘
          fun l => ((0 : ℝ), ((fv l).1, interiorSlice 0 (fv l).2))) =
        interiorPointsDeriv p ε t u ∘
          Fin.append (fun a => (bs (i a), 0)) fun a => (0, interiorFrame n j a) := by
      funext l
      simp only [Function.comp_apply, fderiv_interiorBlowup_zero]
      refine Prod.ext (funext fun v => ?_) (funext fun b => b.elim0)
      have hd := DFunLike.congr_fun (hderiv v)
        (Fin.append (fun a => (bs (i a), (0 : ConfigurationVector n j 1)))
          (fun a => ((0 : EuclideanSpace ℝ (Fin (n + 1))), interiorFrame n j a)) l)
      refine Eq.trans ?_ hd.symm
      show _ = tangentCoordChange (𝓡∂ (n + 1)) p _ _ _
      rw [← hpts]
      obtain ⟨v | v, rfl⟩ := σ.surjective v
      swap
      · exact v.elim0
      show tangentCoordChange (𝓡∂ (n + 1)) p _ _
        ((interiorModelMap σ t ((fv l).1, interiorSlice 0 (fv l).2)).1 (σ (Sum.inl v))) = _
      congr 1
      rw [interiorModelMap_fst_inl, interiorModelBulk_interiorSlice]
      refine Fin.addCases (fun a => ?_) (fun a => ?_) l <;>
        simp [fv, base, interiorPointDeriv, interiorRelativeDeriv_eq, σ]
    calc wedgeValue _ _
        = wedgeValue ((S.map (PointFactor.hom G (interiorPoints p ε t (0, u)) fun b => b.elim0)).map
            (·.comp (straightTangent P x₀ y₀ v₁)))
            (fderiv ℝ (interiorBlowup σ) (t, b₀, interiorSlice ε u) ∘
              fun l => ((0 : ℝ), ((fv l).1, interiorSlice 0 (fv l).2))) := by
          refine congrArg (fun L => wedgeValue L _) (Eq.trans ?_ List.map_map.symm)
          exact List.map_congr_left fun f _ => Sigma.ext rfl (heq_of_eq (hf f))
      _ = _ := by
          refine (wedgeValue_map_comp_congr _ _ _ _ _ hframe).trans
            (congrArg (fun L => wedgeValue L _) ?_)
          refine (List.map_map.trans List.map_map).trans (List.map_congr_left fun s _ => ?_)
          show (PointFactor.hom G _ _ (slotPointFactor _ s)).comp _ = _
          exact congrArg (fun F : HomForm Cfg => F.comp (interiorPointsDeriv p ε t u))
            (hom_slotPointFactor _ _ _ s)
  have hmeas : MeasurableSet (interiorDomain (n := n) (j := j) ε) :=
    (isOpen_interiorSliceDomain ε).measurableSet
  refine IntegrableOn.congr_fun ?_ (fun u hu => (heq u hu).symm) hmeas
  have hgmeas := (hg.mono hR).aestronglyMeasurable (μ := volume) hmeas
  -- repeated base vectors give zero
  by_cases hi : Function.Injective i
  swap
  · obtain ⟨a, a', haa, hne⟩ := Function.not_injective_iff.1 hi
    refine (integrableOn_zero (α := ConfigurationVector n j 1)).congr_fun (fun u hu => ?_) hmeas
    refine (tendsto_nhds_unique (hlim u (hR u hu)) (tendsto_const_nhds.congr fun t => ?_)).symm
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue (S.map fun f => (⟨f.degree,
      straightValue P x₀ y₀ G (interiorBlowup σ (t, b₀, interiorSlice ε u)) f⟩ : HomForm Cfg))
      (q + (j * (n + 1) + 1 * n))
    rw [← hΩ]
    exact (Ω.map_eq_zero_of_eq _ (i := Fin.castAdd _ a) (j := Fin.castAdd _ a')
      (by simp [fv, haa]) (fun h => hne (Fin.castAdd_injective _ _ h))).symm
  -- the frame completed to a basis
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := 0 + 1)
    (m := boundaryCount G ([] : List (G.variables ι).Point))
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := j) (m := 1)
  let c := Fintype.card {a // a ∉ Set.range i}
  let eq : Fin c ⊕ Fin q ≃ Fin (n + 1) :=
    ((Equiv.sumCongr (Fintype.equivFin {a // a ∉ Set.range i}).symm
      (Equiv.ofInjective i hi)).trans (Equiv.sumComm _ _)).trans (Equiv.sumCompl _)
  have heql : ∀ a, i a = eq (Sum.inr a) := fun a => by simp [eq]
  let Φb : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] X :=
    { toFun := base
      map_add' := fun w w' => Prod.ext rfl (funext fun d => d.elim0)
      map_smul' := fun r w => Prod.ext rfl (funext fun d => d.elim0)
      invFun := fun b => b.1 0
      left_inv := fun w => rfl
      right_inv := fun b => Prod.ext (funext fun v => by rw [Fin.eq_zero v])
        (funext fun b => b.elim0) }
  let e : Basis (Fin (c + (q + (j * (n + 1) + 1 * n)))) ℝ (X × ConfigurationVector n j 1) :=
    ((bs.map Φb).prod (coordinateBasis n j 1)).reindex
      ((((Equiv.sumCongr eq.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)).trans
        (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)).trans finSumFinEquiv)
  have he : ∀ l, e l = Fin.append (fun a => (base (bs (eq (Sum.inl a))), 0)) fv l := by
    intro l
    refine Fin.addCases (fun a => ?_) (fun l => Fin.addCases (fun a => ?_) (fun a => ?_) l) l
    · simp [e, Basis.prod_apply, Φb]
    · simp [e, Basis.prod_apply, Φb, fv, heql]
    · simp [e, Basis.prod_apply, fv, coordinateBasis_eq_interiorFrame]
  -- the bound near the point
  obtain ⟨C, gb, hgb, hbound⟩ := exists_interiorFace_bound (straightCentre P x₀ y₀) σ ε e
  set h := E p 0 / 4 with hh
  have hhpos : 0 < h := by positivity
  set C' := max C 0 * (1 + 4 / h)
  have hC' : C ≤ C' := (le_max_left C 0).trans
    (le_mul_of_one_le_right (le_max_right C 0) (le_add_of_nonneg_right (by positivity)))
  obtain ⟨K₁, hK₁, hKreg, hKap, hKnhds⟩ := exists_compact_straightRegion
    (P := P) (x₀ := x₀) (y₀ := y₀) (K₀ := {((fun _ => E p, 0) : Cfg)}) isCompact_singleton
    (by rintro _ rfl; exact ⟨fun _ => mem_extChartAt_target p, fun b => b.elim0⟩)
    (by rintro _ rfl (a | a) (b | b) hne
        · exact absurd rfl hne
        all_goals first | exact a.elim0 | exact b.elim0)
  obtain ⟨R₀, hR₀, hR₀S⟩ := exists_straightValue_uniform_bound (G := G) hK₁ hKreg hKap heta C' S hS
  let β : Fin c → Cfg →L[ℝ] ℝ := fun a =>
    (EuclideanSpace.proj (eq (Sum.inl a))).comp (configurationPosition (Sum.inl (σ (Sum.inl 0))))
  let xp : Fin c → Cfg := fun a => (fun _ => bs (eq (Sum.inl a)), 0)
  obtain ⟨K, hK⟩ := exists_padded_bound β xp (fun a b => by
      show bs (eq (Sum.inl b)) (eq (Sum.inl a)) = _
      simp [bs, PiLp.single_apply, eq.injective.eq_iff])
    S (fun f => f.degree) C' R₀ (q + (j * (n + 1) + 1 * n))
  set B : Set X := Metric.closedBall b₀ h
  have hpos : ∀ (u : ConfigurationVector n j 1) (t : ℝ) (b : X) v,
      configurationPosition (Sum.inl v) (interiorModelMap σ t (b, interiorSlice ε u) : Cfg) =
        b.1 0 + t • interiorRelative ε u v := fun u t b v => by
    obtain ⟨v | v, rfl⟩ := σ.surjective v
    · rw [configurationPosition_inl, interiorModelMap_fst_inl, interiorModelBulk_interiorSlice]
      rfl
    · exact v.elim0
  have key : ∀ u ∈ interiorDomain (n := n) (j := j) ε, ∀ b ∈ B, |g u| ≤ K * gb (b, u) := by
    intro u hu b hb
    have hbh : E p 0 - h ≤ b.1 0 0 := by
      have h1 : ‖(b - b₀).1 0‖ ≤ h := ((norm_le_pi_norm _ 0).trans (norm_fst_le _)).trans
        (mem_closedBall_iff_norm.1 hb)
      have h2 := (abs_apply_le_coordinateNorm _ 0).trans
        ((coordinateNorm_le_norm ((b - b₀).1 0)).trans h1)
      have h3 : ((b - b₀).1 0) 0 = b.1 0 0 - E p 0 := rfl
      rw [h3, abs_le] at h2
      linarith [h2.1]
    have hbpos : 0 < b.1 0 0 := by linarith
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v : Fin (j + 2),
        0 < (b.1 0 + t • interiorRelative ε u v) 0 ∧
          h ≤ (E p + t • interiorRelative ε u v) 0 := by
      refine eventually_all.2 fun v => (Eventually.and ?_ ?_).filter_mono nhdsWithin_le_nhds
      · exact ((by fun_prop : Continuous fun t : ℝ => (b.1 0 + t • interiorRelative ε u v) 0)
          |>.tendsto' 0 (b.1 0 0) (by simp)).eventually (eventually_gt_nhds hbpos)
      · exact ((by fun_prop : Continuous fun t : ℝ => (E p + t • interiorRelative ε u v) 0)
          |>.tendsto' 0 (E p 0) (by simp)).eventually (eventually_ge_nhds (by linarith))
    let z : ℝ → Cfg := fun t => interiorBlowup σ (t, b₀, interiorSlice ε u)
    have hex : ∀ t, ∃ A : Cfg [⋀^Fin (c + (q + (j * (n + 1) + 1 * n)))]→ₗ[ℝ] ℝ,
        z t ∈ K₁ ∩ straightInterior P x₀ y₀ →
          (∀ x, (∀ k, IsClusterTame (straightCentre P x₀ y₀) C' (z t) (x k)) → |A x| ≤ K) ∧
          ∀ f, (∀ a k, β a (f k) = 0) → A (Fin.append xp f) = wedgeValue (S.map fun f =>
            (⟨f.degree, straightValue P x₀ y₀ G (z t) f⟩ : HomForm Cfg)) f := fun t => by
      by_cases hmem : z t ∈ K₁ ∩ straightInterior P x₀ y₀
      · obtain ⟨A, hA⟩ := hK {y | IsClusterTame (straightCentre P x₀ y₀) C' (z t) y}
          (fun f => straightValue P x₀ y₀ G (z t) f) (fun y hy => hy.1)
          fun f hf w hw => hR₀S f hf _ hmem w hw
        exact ⟨A, fun _ => hA⟩
      · exact ⟨0, fun h => absurd h hmem⟩
    choose A hA using hex
    have hevI : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ straightInterior P x₀ y₀ := by
      filter_upwards [eventually_mem_interiorBlowupRegion hbase rfl (hR u hu),
        self_mem_nhdsWithin] with t h1 h2 using h1.2.2.2.2 h2
    have hevK : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ K₁ ∩ straightInterior P x₀ y₀ :=
      (eventually_mem_of_compact (γ := z)
        ((contDiff_interiorBlowup (r := 1) σ).continuous.comp
          (continuous_id.prodMk continuous_const))
        (by rw [show z 0 = _ from hzero u]; exact hKnhds _ rfl) hevI).and hevI
    refine hbound b u hbpos ?_ (fun p hp q hq => absurd ?_ hq) A K (g u) ?_ ?_
    · obtain ⟨t, ht, ht0⟩ := (hsmall.and self_mem_nhdsWithin).exists
      refine ⟨t, ht0, fun v => ?_, fun a a' _ hne he => ?_⟩
      · have := hpos u t b v
        rw [configurationPosition_inl] at this
        rw [this]
        exact (ht v).1
      · rcases a with a | a
        swap
        · exact a.elim0
        rcases a' with a' | a'
        swap
        · exact a'.elim0
        rw [hpos, hpos] at he
        exact hne (congrArg _ (hu (smul_right_injective _ (ne_of_gt ht0) (add_left_cancel he))))
    · rcases q with q | q
      · exact ⟨q, rfl⟩
      · exact q.elim0
    · filter_upwards [hsmall, hevK] with t ht h1 x hx
      refine (hA t h1).1 x fun k => ⟨(hx k).1.trans hC', fun a a' hc hne => ?_⟩
      rcases a with a | a
      swap
      · exact a.elim0
      rcases a' with a' | a'
      swap
      · exact a'.elim0
      have hpair := ((hx k).2 _ _ hc hne).mono (le_max_left C 0)
        (by rw [hpos]; exact (ht a).1.le)
      refine hpair.translate hhpos ?_ ?_ ?_
      · show h ≤ configurationPosition _ (interiorModelMap σ t (b₀, interiorSlice ε u)) 0
        rw [hpos u t b₀]; exact (ht a).2
      · show configurationPosition _ (interiorModelMap σ t (b₀, interiorSlice ε u)) -
            configurationPosition _ (interiorModelMap σ t (b₀, interiorSlice ε u)) = _
        rw [hpos, hpos, hpos, hpos]
        abel
      · rw [configurationPosition_inl]
        exact (((norm_le_pi_norm _ a').trans (norm_fst_le _)).trans (hx k).1).trans (le_max_left C 0)
    · refine (hlim u (hR u hu)).congr' (hevK.mono fun t ht => ?_)
      show _ = A t fun l => interiorModelMap σ t ((e l).1, interiorSlice 0 (e l).2)
      have hfm : (fun l => fderiv ℝ (interiorBlowup σ) (t, b₀, interiorSlice ε u)
          ((0 : ℝ), ((fv l).1, interiorSlice 0 (fv l).2))) = fm t :=
        funext fun l => fderiv_interiorBlowup_zero t _ _
      have hz : (fun l => interiorModelMap σ t ((e l).1, interiorSlice 0 (e l).2)) =
          Fin.append xp (fm t) := funext fun l => by
        rw [he]
        refine Fin.addCases (fun a => ?_) (fun a => ?_) l
        · refine Prod.ext (funext fun v => ?_) (funext fun d => d.elim0)
          obtain ⟨v | v, rfl⟩ := σ.surjective v
          · simp [xp, interiorModelMap_fst_inl, interiorModelBulk_interiorSlice, base,
              ← interiorRelativeDeriv_eq]
          · exact v.elim0
        · simp [fm]
      have hkill : ∀ a k, β a (fm t k) = 0 := fun a k => by
        show ((interiorModelMap σ t ((fv k).1, interiorSlice 0 (fv k).2)).1 (σ (Sum.inl 0)))
          (eq (Sum.inl a)) = 0
        rw [interiorModelMap_fst_inl, interiorModelBulk_interiorSlice]
        refine Fin.addCases (fun d => ?_) (fun d => ?_) k
        · simp [fv, base, bs, heql, interiorRelative, eq.injective.ne]
        · simp [fv, interiorRelative]
      rw [hz, (hA t ht).2 _ hkill, ← hfm]
      rfl
  -- averaged over the points near it
  have hint : IntegrableOn gb (B ×ˢ univ) (volume.prod volume) :=
    hgb B Metric.isBounded_closedBall
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hint
  have hvol : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume b₀ hhpos).ne'
      (isCompact_closedBall b₀ h).measure_lt_top.ne
  refine Integrable.mono' (((hint.integral_prod_right.mono_measure Measure.restrict_le_self).const_mul
    (K / volume.real B))) hgmeas ?_
  filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae hint.prod_left_ae] with u hu hsec
  rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hvol, mul_comm, ← integral_const_mul,
    ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const (isCompact_closedBall b₀ h).measure_lt_top.ne)
    (hsec.const_mul K) measurableSet_closedBall fun b hb => key u hu b hb

end Hidden

end BVBFV
