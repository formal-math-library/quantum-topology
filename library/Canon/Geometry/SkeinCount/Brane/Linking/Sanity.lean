/-
Tests for linking numbers with branes.
-/
import Canon.Geometry.SkeinCount.Brane.Linking
import Canon.Geometry.SkeinCount.Curve.Sanity
import Canon.Lemmas.SkeinCount.Compatible
import Canon.Lemmas.SkeinCount.Linking.Exists
import Canon.Lemmas.SkeinCount.Linking.Finite
import Canon.Lemmas.SkeinCount.Linking.MovedDisc
import Canon.Lemmas.SkeinCount.Linking.Radial
import Canon.Lemmas.SkeinCount.Linking.TurningFilm
import Canon.Lemmas.SkeinCount.ParallelDisc

/-!
# Tests for linking numbers

The boundary of a transverse curve has exactly one intersection number with a film, and the curve
meets the chain in finitely many interior points.  With radial branes the linking numbers are those
of `NodalMap.linkingNumber`.

The example is the flat brane `ℝ³ ⊆ ℂ³` with the four-space `{x₁ = y₂, x₂ = y₁}` twice in its chain.
It comes back to `ℝ³` in the third axis, which bounds the half-plane `{x₁ ≤ 0, x₂ = 0}` and runs
downwards.  A disc whose boundary, a unit circle, moves through the axis keeps its linking number
`-1`, while its points on the chain add up to `1` before and to `-1` after.
-/

namespace SkeinsOnBranes.LinkingSanity

open Set Module
open Canon.Models.CayleyDisc (Surface mem_boundary_iff)
open scoped Manifold ContDiff

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- **The number `∂u · σ`** of a transverse curve exists and is unique. -/
theorem existsUnique_boundaryNumber [T2Space M] [IM.Boundaryless] {B : BraneFamily σ IM M}
    (φ : B.Film) {s : ℝ} {u : NodalMap E X} (hu : B.IsTransverse s u) :
    ∃! N, φ.IsBoundaryNumber s u N :=
  let ⟨N, hN⟩ := BraneFamily.Film.exists_isBoundaryNumber hu
  ⟨N, hN, fun _ h => h.unique hN⟩

/-- **The number `u_{Jν} · C`** counts finitely many points: so many are there on the chain, for a
curve that is holomorphic along its boundary. -/
theorem finite_hits {B : BraneFamily σ IM M} {s : ℝ} {u : NodalMap E X} (hu : B.IsTransverse s u)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hJt : (σ s).IsTamed J)
    (hJc : B.IsCompatible s J) (hhol : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _)) :
    {x : u.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧
      u.toFun x.1 = B.chainMap s x.2}.Finite :=
  hu.finite_hits hJt hJc hhol

omit [T2Space X] in
/-- **Radial branes**: transversality and the linking numbers are those of `NodalMap`. -/
theorem radial (B : RadialBraneFamily σ IM M) (s : ℝ) (u : NodalMap E X) :
    (B.toBraneFamily.IsTransverse s u ↔ u.IsTransverse B.toBraneFamily s) ∧
      B.film.linkingNumber s u = u.linkingNumber B s :=
  ⟨B.isTransverse_iff s u, B.linkingNumber_film s u⟩

omit [T2Space X] in
/-- **The parts of the chain**: what is connected with a component of `L` belongs to it. -/
theorem chainComponent_eq {B : BraneFamily σ IM M} (φ : B.Film) (m : M ⊕ M) {w : B.Chain}
    (h : w ∈ connectedComponent (B.boundaryParam m)) :
    φ.chainComponent w = (Sum.elim id id m : M) :=
  (φ.chainComponent.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent h
    mem_connectedComponent).trans (φ.chainComponent_boundaryParam m)

end General

/-- **Several components.**  On two parallel copies of `ℝ³` the disc on one of them is linked with
this copy only. -/
theorem linkingNumber_parallel (b c : Bool) :
    Flat.parallel.film.linkingNumber 0 (Disc.parallelCurve b) (Flat.copy c) =
      if b = c then -1 else 0 := by
  classical
  rw [RadialBraneFamily.linkingNumber_film, Disc.linkingNumber_parallel, Finsupp.single_apply]
  exact if_congr Flat.copy_injective.eq_iff rfl rfl

/-- **The discs transverse to the flat brane.**  The boundary is on `ℝ³` and spans positive areas if
`a` and `b` vanish at one and `a` decreases there.  If `j` is not zero, its tangent is somewhere a
multiple of the field.  The interior misses `ℝ³` and is transverse to the chain if `b` does not
vanish at zero and `a` has no zero. -/
theorem isTransverse_spunDisc_iff (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (j : Fin 3) :
    Flat.brane.toBraneFamily.IsTransverse 0 (CurveSanity.spunDisc a b ha hb j) ↔
      j = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧ deriv a 1 < 0 ∧ b 0 ≠ 0 ∧ ∀ r ∈ Ico (0 : ℝ) 1, a r ≠ 0 :=
  (radial _ _ _).1.trans (CurveSanity.isTransverse_spunDisc_iff a b ha hb j)

/-- **The curve `γ`** in which the four-space meets `ℝ³` is the third axis. -/
theorem crossing_axis (s : ℝ) :
    Prod.snd '' Flat.crossed.crossing s = {x : EuclideanSpace ℝ (Fin 3) | x 0 = 0 ∧ x 1 = 0} := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨v, -, hv⟩ := Flat.mem_crossing.1 hq
    rw [(Flat.eq_crossingPoint hv).2]
    simp [Flat.filmLinear_apply]
  · rintro ⟨h0, h1⟩
    have h := Flat.crossing_crossingPoint ⟨EuclideanSpace.single 1 (-x 2), by simp⟩ (by simp)
    refine ⟨(Sum.inr (Flat.crossingPoint (-x 2)), x), Flat.mem_crossing.2 ⟨_, rfl, ?_⟩, rfl⟩
    refine Eq.trans (by simpa using h) (congrArg Flat.real (PiLp.ext fun k => ?_))
    rw [Flat.filmMap, Flat.filmLinear_apply]
    fin_cases k <;> simp [h0, h1]

/-- **A film** for this brane is the half-plane `{x₁ ≤ 0, x₂ = 0}`, twice. -/
theorem exists_film : ∃ φ : Flat.crossed.Film, (∀ q, φ.weight q = 2) ∧
    ∀ s, range (φ.toFun s) = {x : EuclideanSpace ℝ (Fin 3) | x 0 ≤ 0 ∧ x 1 = 0} := by
  refine ⟨Flat.film, fun _ => rfl, fun s => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨q, rfl⟩
    have h : (Flat.film.toFun s q : Fin 3 → ℝ) = ![-q.1 0, 0, -q.1 1] := Flat.filmLinear_apply q.1
    exact ⟨(congrFun h 0).trans_le (neg_nonpos.2 q.2), congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨WithLp.toLp 2 ![-x 0, -x 2], by simpa using h0⟩, PiLp.ext fun k => ?_⟩
    refine (congrFun (Flat.filmLinear_apply _) k).trans ?_
    fin_cases k <;> simp [h1]

/-- **The weights of a film** are those of the chain along `γ`: here both are two. -/
theorem weight_film (φ : Flat.crossed.Film) {b : φ.carrier}
    (hb : b ∈ (𝓡∂ 2).boundary φ.carrier) : φ.weight b = 2 := by
  obtain ⟨e, he⟩ := φ.exists_boundary_equiv 0
  obtain ⟨v, hv, -⟩ := Flat.mem_crossing.1 (e ⟨b, hb⟩).2
  refine (he ⟨b, hb⟩).2.1.symm.trans ?_
  rw [hv]
  rfl

/-- A frame of the half-plane whose second vector points inwards is positive if its first vector,
along the boundary, points forwards. -/
theorem orientation_eq_halfPlaneFrame
    {c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2))}
    (h0 : c (Fin.cast finrank_euclideanSpace_fin.symm 0) 0 = 0)
    (h1 : 0 < c (Fin.cast finrank_euclideanSpace_fin.symm 1) 0) :
    c.orientation = halfPlaneFrame.orientation ↔
      0 < c (Fin.cast finrank_euclideanSpace_fin.symm 0) 1 := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
    ← Matrix.det_reindex_self (finCongr finrank_euclideanSpace_fin), Matrix.det_fin_two]
  simp [halfPlaneFrame, Basis.toMatrix_apply, h0, mul_pos_iff_of_pos_right h1]

/-- **The boundary of a film is `γ`.**  Here every film is bounded by the third axis, and this runs
downwards with the film on its left. -/
theorem boundary_film (φ : Flat.crossed.Film) (s : ℝ) :
    φ.toFun s '' (𝓡∂ 2).boundary φ.carrier = {x | x 0 = 0 ∧ x 1 = 0} ∧
      ∀ b ∈ (𝓡∂ 2).boundary φ.carrier,
        ∀ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
          c.orientation = φ.orientation.toFun b →
          c (Fin.cast finrank_euclideanSpace_fin.symm 0) 0 = 0 →
          0 < c (Fin.cast finrank_euclideanSpace_fin.symm 1) 0 →
          (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡∂ 2) (𝓡 3) (φ.toFun s) b
            (c (Fin.cast finrank_euclideanSpace_fin.symm 0))) 2 < 0 := by
  obtain ⟨e, he⟩ := φ.exists_boundary_equiv s
  refine ⟨?_, fun b hb c hc h0 h1 => ?_⟩
  · rw [← crossing_axis s]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨_, (e ⟨b, hb⟩).2, (he ⟨b, hb⟩).1⟩
    · rintro _ ⟨q, hq, rfl⟩
      have h := (he (e.symm ⟨q, hq⟩)).1
      rw [e.apply_symm_apply] at h
      exact ⟨_, (e.symm ⟨q, hq⟩).2, h.symm⟩
  · obtain ⟨v, hv, -⟩ := Flat.mem_crossing.1 (e ⟨b, hb⟩).2
    have hB : Flat.crossed.IsBoundedAt s φ.orientation (φ.toFun s) b (Sum.inr v) :=
      hv ▸ (he ⟨b, hb⟩).2.2.2
    classical
    obtain ⟨h, f, u, hf, hu, hy, hd⟩ := hB
    set y : EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡∂ 2) (𝓡 3) (φ.toFun s) b (EuclideanSpace.single 1 (1 : ℝ)) with hy0
    have h2 := (Manifold.orientation_eq_euclidean_iff f (φ.toFun s b)).1 hf
    have h3 := (Manifold.orientation_eq_euclidean_iff u 0).1 hu
    rw [← Matrix.det_transpose] at h2 h3
    let ε : ℝ := if φ.orientation.toFun b = halfPlaneFrame.orientation then 1 else -1
    have h4 := (Flat.mfderiv_crossed s v _).symm.trans (hy.trans
      ((congrArg (ε • ·) (Flat.mfderiv_real _ y)).trans (map_smul Flat.real ε y).symm))
    have h5 (k : Fin 3) := Complex.ext_iff.1 (congrFun h4 k)
    have h6 := h5 0
    have h7 := h5 1
    have h8 := h5 2
    simp [Flat.real_apply] at h6 h7 h8
    have h9 : ε * y 2 < 0 := by
      refine Flat.neg_of_dual (inv_pos.2 v.2) ?_ (fun i j => ?_) h2 h3
      · funext a
        fin_cases a
        exacts [h7.2.resolve_left v.2.ne', h6.2, h8.1, h8.2]
      · have h10 (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
            x 0 * u 1 + x 1 * (r * u 0) + x 2 * u 3 =
              Flat.form ![Flat.real x, ![⟨r * u 0, u 1⟩, ⟨u 1, r * u 0⟩, ⟨u 2, u 3⟩]] := by
          simp [Flat.form_apply, Fin.sum_univ_three, Flat.real_apply]
        exact (h10 _ _ _).trans ((congrArg₂ (fun a b => Flat.form ![a, b]) (Flat.mfderiv_real _ _)
          (Flat.mfderiv_crossed s v _)).symm.trans ((hd (i.cast finrank_euclideanSpace_fin.symm)
            (j.cast finrank_euclideanSpace_fin.symm)).trans (if_congr (by simp) rfl rfl)))
    let r := c (Fin.cast finrank_euclideanSpace_fin.symm 0) 1
    have h11 : c (Fin.cast finrank_euclideanSpace_fin.symm 0) = r • EuclideanSpace.single 1 1 :=
      PiLp.ext fun k => by
        fin_cases k
        · exact h0.trans (by simp)
        · simp [r]
    have h12 : (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡∂ 2) (𝓡 3) (φ.toFun s) b
        (c (Fin.cast finrank_euclideanSpace_fin.symm 0))) = r • y := by
      rw [h11]
      exact map_smul (mfderiv (𝓡∂ 2) (𝓡 3) (φ.toFun s) b) r (EuclideanSpace.single 1 (1 : ℝ))
    refine (congrFun (congrArg WithLp.ofLp h12) 2).trans_lt ?_
    have h13 : 0 < ε * r := by
      have h14 := orientation_eq_halfPlaneFrame h0 h1
      rw [hc] at h14
      by_cases h15 : φ.orientation.toFun b = halfPlaneFrame.orientation
      · simpa only [ε, if_pos h15, one_mul] using h14.1 h15
      · have h16 : r ≠ 0 := fun h => c.ne_zero _ (by rw [h11, h, zero_smul])
        simpa only [ε, if_neg h15, neg_one_mul, neg_pos] using
          lt_of_le_of_ne (not_lt.1 fun h => h15 (h14.2 h)) h16
    have h17 : ε * ε = 1 := by
      simp only [ε]
      split_ifs <;> norm_num
    have h18 : r * y 2 = ε * r * (ε * y 2) := by linear_combination -(r * y 2) * h17
    exact h18.trans_lt (mul_neg_of_pos_of_neg h13 h9)

/-- **The disc** has the unit circle about `(p, 0, 0)` as its boundary and is holomorphic along it,
for multiplication by `i`, with which the brane is compatible.  It is transverse to the brane unless
the circle meets `γ`. -/
theorem isTransverse_disc (s : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    (Disc.moved p).toFun '' (𝓡∂ 2).boundary Surface =
        Flat.real '' {x | (x 0 - p) ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} ∧
      (Disc.moved p).IsHolomorphicOn Flat.complexStructure ((𝓡∂ 2).boundary _) ∧
      Flat.crossed.IsCompatible s Flat.complexStructure ∧
      (Flat.crossed.IsTransverse s (Disc.moved p) ↔ p ≠ 1) := by
  have hd (z : Surface) (k : Fin 2) :
      (Disc.moved p).partialDeriv z k = Disc.curve.partialDeriv z k :=
    DFunLike.congr_fun (Disc.mfderiv_movedMap p z) _
  have himage : (Disc.moved p).toFun '' (𝓡∂ 2).boundary Surface =
      Flat.real '' {x | (x 0 - p) ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨_, ?_, (Disc.movedMap_boundary p hz).symm⟩
      simpa using Disc.sq_add_sq hz
    · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      have hn : ‖(⟨x 0 - p, x 1⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, h1, Real.sqrt_one]
      have hz := (mem_boundary_iff ⟨_, by simp [hn]⟩).2 hn
      refine ⟨_, hz, (Disc.movedMap_boundary p hz).trans
        (congrArg Flat.real (PiLp.ext fun k => ?_))⟩
      fin_cases k
      exacts [sub_add_cancel _ _, rfl, h2.symm]
  refine ⟨himage, fun z hz => (hd z 0).trans ((Disc.isHolomorphicAlongBoundary z hz).trans
    (congrArg (Flat.complexStructure _) (hd z 1).symm)), ⟨Flat.isTamed,
      (Flat.crossed.startsAlongCovectors s).startsAlongRays (Flat.crossed.isLagrangian s)
        Flat.symplectic_dual⟩, fun h h1 => ?_, Disc.isTransverse_moved s hp⟩
  obtain ⟨z, hz, h2⟩ := himage.superset ⟨0, by simp [h1], rfl⟩
  obtain ⟨⟨w, m⟩, hw, hm⟩ := (crossing_axis s).superset
    (show (0 : EuclideanSpace ℝ (Fin 3)) ∈ _ from ⟨rfl, rfl⟩)
  exact ((h.2.1 z hz).2 m ((congrArg Flat.real hm).trans h2.symm)).2 w hw

/-- **The linking number stays** while the boundary of the disc moves through `γ`.  The boundary
meets the film before this, but not after. -/
theorem linkingNumber_disc (s : ℝ) {p : ℝ} (hp : 0 ≤ p) (h1 : p ≠ 1) (k : ConnectedComponents _) :
    Flat.film.linkingNumber s (Disc.moved p) k = -1 ∧
      ∀ N, Flat.film.IsBoundaryNumber s (Disc.moved p) N → N k = if p < 1 then -2 else 0 := by
  refine ⟨?_, fun N hN => ?_⟩
  · rw [Disc.linkingNumber_moved s hp h1, Subsingleton.elim k, Finsupp.single_eq_same]
  · rw [hN.unique (Disc.isBoundaryNumber_moved s hp h1), Flat.curveNumber_circle hp]
    rcases h1.lt_or_gt with h | h
    · rw [if_pos h.le, if_pos h, Subsingleton.elim k, Finsupp.single_eq_same]
    · rw [if_neg h.not_ge, if_neg h.not_gt, Finsupp.zero_apply]

/-- **Zeros of the field.**  The chain of the points `e^{iθ} y`, which turns `ℝ³` about the zero of
the field `ξ(y) = y`, comes back to `ℝ³` over this zero only.  So there is no curve `γ`. -/
theorem exists_film_turning : ∃ φ : Flat.turning.Film, IsEmpty φ.carrier :=
  ⟨Flat.turningFilm, inferInstanceAs (IsEmpty Empty)⟩

end SkeinsOnBranes.LinkingSanity
