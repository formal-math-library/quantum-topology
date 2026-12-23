/-
Positive frames of the double of a world sheet at its fold.
-/
import Canon.DefectTQFT.FRS.GluingCobordism
import Canon.Lemmas.DefectTQFT.FRS.Filling.Manifold
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryRate

/-!
# The orientation of a double at its fold

The two sheets of the double of a world sheet `X` meet along the boundary of `X`, and there the
projection to `X` is no local diffeomorphism.  The orientation of the double is that of `X` when an
inward vector takes the place of the upward vertical direction.

## Main results

* `DefectTQFT.FRS.Double.exists_carriesOrientation_fold`: the orientation at the fold.
* `DefectTQFT.FRS.Double.exists_isPositiveFrame_fold`: the frame of a vertical vector and a vector
  of the boundary.
-/

open CategoryTheory MonoidalCategory Set Filter Manifold Module
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- A linear isomorphism with positive determinant may follow a map that carries orientations. -/
theorem carriesOrientation_comp_of_det_pos {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {o : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {o' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {L L' : E →L[ℝ] E'}
    (h : CarriesOrientation o o' L) (R : E' ≃ₗ[ℝ] E') (hR : 0 < LinearMap.det (R : E' →ₗ[ℝ] E'))
    (hL : ∀ v, L' v = R (L v)) : CarriesOrientation o o' L' := by
  obtain ⟨A, hA, hAo⟩ := h
  refine ⟨A.trans R, fun v => ((congrArg R (hA v)).trans (hL v).symm), ?_⟩
  show _root_.Orientation.congr (A.trans R) o = o'
  rw [_root_.Orientation.congr_trans_apply, show _root_.Orientation.congr A o = o' from hAo,
    _root_.Orientation.congr_apply]
  exact (Orientation.reindex_finCongr_self _ _).trans
    ((_root_.Orientation.map_eq_iff_det_pos _ R (Fintype.card_fin _)).2 hR)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} (D : Double X)

/-- **The orientation of the double at the fold**: an inward vector `n` of the surface, put in the
place of the upward vertical direction, makes the projection preserve orientation. -/
theorem Double.exists_carriesOrientation_fold {s : D.surface.surface.carrier}
    (hs : (D.incl s).2 = 0) :
    ∃ (n : EuclideanSpace ℝ (Fin 2)) (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      0 < n 0 ∧ (∀ u : TangentSpace (𝓡 2) s,
        tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) s u) 0 = 0 ∧
        Q u = tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) s u) +
          rateAlong (fun z => (D.incl z).2) s u • n) ∧
      CarriesOrientation (E := EuclideanSpace ℝ (Fin 2)) (E' := EuclideanSpace ℝ (Fin 2))
        (D.surface.surface.orientation.toFun s) (X.orientation.toFun (D.incl s).1) Q := by
  obtain ⟨c, hc, -, hcbij, hc0, -, hrate⟩ := exists_regionCollar
    D.isBoundaryDefining.contMDiff D.isBoundaryDefining.nonneg D.isBoundaryDefining.eq_zero_iff
    D.isBoundaryDefining.mfderiv_ne_zero D.contMDiff_incl D.injective_incl
    D.injective_mfderiv_incl D.isDoubling.incl_level
  set J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)
  have hb : (D.incl s).1 ∈ (𝓡∂ 2).boundary X.carrier := (D.isBoundaryDefining.eq_zero_iff _).1 (by
    rw [← D.isDoubling.incl_level s, hs]
    exact zero_pow two_ne_zero)
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) J c (halfLineMk 0, s)
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) s
  let τ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun z => (D.incl z).2) s
  let dη : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) D.height (D.incl s).1
  let di : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := mfderiv (𝓡 2) J D.incl s
  have hds := (D.contMDiff_incl.mdifferentiableAt (by simp) (x := s)).hasMFDerivAt
  have hfst : HasMFDerivAt J (𝓡∂ 2) (Prod.fst : X.carrier × ℝ → X.carrier) (D.incl s)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :=
    hasMFDerivAt_fst (D.incl s)
  have hsnd : HasMFDerivAt J 𝓘(ℝ, ℝ) (Prod.snd : X.carrier × ℝ → ℝ) (D.incl s)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :=
    hasMFDerivAt_snd (D.incl s)
  have hdi : ∀ u, di u = (P u, τ u) := fun u =>
    Prod.ext (congrArg (fun T => T u) (hfst.comp s hds).mfderiv).symm
      (congrArg (fun T => T u) (hsnd.comp s hds).mfderiv).symm
  have hL0 : ∀ u, L (0, u) = (P u, τ u) := fun u => by
    refine Eq.trans ?_ (hdi u)
    refine (mfderiv_prod_eq_add_apply (p := (halfLineMk 0, s))
      (v := ((0, u) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))
      (hc.mdifferentiableAt (by simp))).trans ?_
    rw [show (fun z => c (halfLineMk 0, z)) = D.incl from funext hc0]
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  have hFd : HasMFDerivAt J 𝓘(ℝ, ℝ) (regionFun D.height) (D.incl s)
      (dη.comp (ContinuousLinearMap.fst ℝ _ ℝ)) := by
    have h1 := (D.isBoundaryDefining.contMDiff.mdifferentiableAt (by simp)
      (x := (D.incl s).1)).hasMFDerivAt.comp (D.incl s) hfst
    refine (h1.sub (hsnd.mul hsnd)).congr_mfderiv ?_ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)
    · refine ContinuousLinearMap.ext fun v => ?_
      show dη v.1 - ((D.incl s).2 • v.2 + (D.incl s).2 • v.2) = dη v.1
      rw [hs]
      simp
    · show D.height q.1 - q.2 ^ 2 = D.height q.1 - q.2 * q.2
      rw [pow_two]
  have hPη : ∀ u, dη (P u) = 0 := fun u => by
    have h1 := (hFd.comp s hds).mfderiv
    rw [show regionFun D.height ∘ D.incl = fun _ => (0 : ℝ) from funext fun z => by
      simp [regionFun, D.isDoubling.incl_level z], mfderiv_const] at h1
    have h2 : (0 : ℝ) = dη (di u).1 := congrArg (fun T => T u) h1
    rw [h2, hdi]
  set n : EuclideanSpace ℝ (Fin 2) := (L (EuclideanSpace.single 0 1, 0)).1 with hn
  have hnη : 0 < dη n := by
    have h1 : HasMFDerivAt J 𝓘(ℝ, ℝ) (regionFun D.height) (c (halfLineMk 0, s)) _ :=
      (hc0 s).symm ▸ hFd
    have h2 := hrate s
    unfold halfLineRate at h2
    rw [(h1.comp _ (hc.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at h2
    exact h2
  have hpos : ∀ v : EuclideanSpace ℝ (Fin 2), 0 < v 0 → 0 < dη v :=
    HalfSpace.mfderiv_pos_of_coord_pos D.isBoundaryDefining.contMDiff
      D.isBoundaryDefining.nonneg (fun y hy => (D.isBoundaryDefining.eq_zero_iff y).2 hy) hb
      (D.isBoundaryDefining.mfderiv_ne_zero _ hb)
  have hP0 : ∀ u, (P u) 0 = 0 := fun u => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hpos (-P u) (by simpa using h)
      rw [map_neg, hPη, neg_zero] at h1
      exact lt_irrefl _ h1
    · exact (hpos _ h).ne' (hPη u)
  have hn0 : 0 < n 0 := by
    by_contra hcon
    have he : 0 < dη (EuclideanSpace.single 0 1) := hpos _ (by simp)
    have h1 : 0 < dη (-n + (dη n / dη (EuclideanSpace.single 0 1)) • EuclideanSpace.single 0 1) :=
      hpos _ (by
        have := div_pos hnη he
        simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_apply,
          if_true, smul_eq_mul, mul_one]
        linarith)
    rw [map_add, map_neg, map_smul, smul_eq_mul, div_mul_cancel₀ _ he.ne', neg_add_cancel] at h1
    exact lt_irrefl _ h1
  let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := P + τ.smulRight n
  have hQ : ∀ u, Q u = P u + τ u • n := fun u => rfl
  let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (dη n)⁻¹ • dη.toLinearMap
  have hℓ : ∀ u, ℓ u = (dη n)⁻¹ * dη u := fun u => rfl
  have hℓQ : ∀ u, ℓ (Q u) = τ u := fun u => by
    rw [hℓ, hQ, map_add, hPη, zero_add, map_smul, smul_eq_mul]
    field_simp
  have hbij : Function.Bijective Q := by
    have hinj : Function.Injective Q := (injective_iff_map_eq_zero Q).2 fun u hu => by
      have h1 : τ u = 0 := by rw [← hℓQ, hu, map_zero]
      have h2 : P u = 0 := by rw [hQ, h1, zero_smul, add_zero] at hu; exact hu
      exact D.injective_mfderiv_incl s ((hdi u).trans ((Prod.ext h2 h1 :
        ((P u, τ u) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0).trans (map_zero di).symm))
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := Q.toLinearMap)).1 hinj⟩
  refine ⟨n, Q, hn0, fun u => ⟨hP0 u, rfl⟩,
    (carriesOrientation_or_neg _ _ hbij).resolve_right fun hneg => ?_⟩
  let R : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    LinearEquiv.transvection (f := LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) (v := (n, 0)) rfl
  have hR : ∀ x, R x = (x.1 + x.2 • n, x.2) := fun x => by
    refine (LinearEquiv.transvection.apply _ x).trans ?_
    exact Prod.ext rfl (by simp)
  let L' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × ℝ := LinearMap.toContinuousLinearMap (R.toLinearMap ∘ₗ L.toLinearMap)
  have h1 : CarriesOrientation (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
      (E' := EuclideanSpace ℝ (Fin 2) × ℝ) _
      ((-(X.orientation.prod realLine)).toFun (c (halfLineMk 0, s))) L :=
    D.isDoubling.preservesAt_neg_collar_all hc hcbij hc0 hrate (halfLineMk 0, s)
  rw [hc0] at h1
  have h2 := carriesOrientation_comp_of_det_pos h1 R (by
    rw [← LinearEquiv.coe_det, show LinearEquiv.det R = 1 from LinearEquiv.transvection.det_eq_one _]
    simp) (L' := L') fun v => rfl
  have h3 := carriesOrientation_collar (L := L') hneg ℓ (fun u => by
    rw [hℓQ]
    exact (congrArg R (hL0 u)).trans (hR _)) (e := EuclideanSpace.single 0 1) rfl (Or.inl ⟨by
      have h4 : L' (EuclideanSpace.single 0 1, 0) =
          (n + (L (EuclideanSpace.single 0 1, 0)).2 • n, (L (EuclideanSpace.single 0 1, 0)).2) := hR _
      rw [h4, map_add, map_smul, show ℓ n = 1 from inv_mul_cancel₀ hnη.ne']
      simp, rfl⟩)
  have h4 := Eq.mp (congrArg (fun o => CarriesOrientation _ o L') (_root_.Orientation.prod_neg_neg
    (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) from X.orientation.toFun (D.incl s).1)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)) h3
  exact h4.not_neg h2

/-- A pair of vectors with positive image is a positive frame. -/
theorem isPositiveFrame_of_carriesOrientation {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) 1 Y]
    {oS : Manifold.Orientation (𝓡 2) S} {oY : Manifold.Orientation (𝓡∂ 2) Y} {s : S} {y : Y}
    {Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : CarriesOrientation (E := EuclideanSpace ℝ (Fin 2)) (E' := EuclideanSpace ℝ (Fin 2))
      (oS.toFun s) (oY.toFun y) Q) {a b : TangentSpace (𝓡 2) s} {a' b' : TangentSpace (𝓡∂ 2) y}
    (ha : Q a = a') (hb : Q b = b') (hp : IsPositivePair oY y a' b') :
    IsPositiveFrame oS s ![a, b] := by
  obtain ⟨A, hA, hAo⟩ : ∃ A : TangentSpace (𝓡 2) s ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) y,
      (∀ v, A v = Q v) ∧ _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) y)
        (finCongr (rfl : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = _))
        (_root_.Orientation.map _ A (oS.toFun s)) = oY.toFun y := h
  obtain ⟨β, hβ, hβo⟩ := hp
  refine ⟨finrank_euclideanSpace_fin, β.map A.symm, fun i => ?_, ?_⟩
  · rw [Module.Basis.map_apply, hβ]
    generalize Fin.cast _ i = l
    fin_cases l
    · exact (congrArg A.symm (ha.symm.trans (hA a).symm)).trans (A.symm_apply_apply a)
    · exact (congrArg A.symm (hb.symm.trans (hA b).symm)).trans (A.symm_apply_apply b)
  · rw [Module.Basis.orientation_map, hβo,
      ← (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo]
    rw [← _root_.Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _

/-- **Frames at the fold**: a vector `g` of the boundary lifts to a horizontal vector `w` of the
double, and a vertical vector followed by `w` is a positive frame if it points upwards exactly when
`g` is positive for the boundary orientation. -/
theorem Double.exists_isPositiveFrame_fold {s : D.surface.surface.carrier} {x : X.carrier}
    (hs : D.incl s = (x, 0)) {a : TangentSpace (𝓡 2) s}
    (ha : mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) s a = 0)
    {g : TangentSpace (𝓡∂ 2) x} (hg : g ≠ 0) (hg0 : tangentCoord g 0 = 0)
    (hpos : IsBoundaryPositive X.orientation x g → 0 < rateAlong (fun z => (D.incl z).2) s a)
    (hneg : ¬ IsBoundaryPositive X.orientation x g →
      rateAlong (fun z => (D.incl z).2) s a < 0) :
    ∃ w : TangentSpace (𝓡 2) s,
      mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D.incl s w = (g, (0 : ℝ)) ∧
      IsPositiveFrame D.surface.surface.orientation s ![a, w] := by
  obtain rfl : (D.incl s).1 = x := congrArg Prod.fst hs
  obtain ⟨n, Q, hn, hQ, hor⟩ := D.exists_carriesOrientation_fold (congrArg Prod.snd hs)
  obtain ⟨w, hw⟩ : ∃ w : TangentSpace (𝓡 2) s, Q w = g := by
    obtain ⟨A, hA, -⟩ := id hor
    exact ⟨A.symm g, (hA _).symm.trans (A.apply_symm_apply _)⟩
  have hw0 : rateAlong (fun z => (D.incl z).2) s w = 0 := by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) ((hQ w).2.symm.trans hw)
    simp only [PiLp.add_apply, PiLp.smul_apply, (hQ w).1, zero_add, smul_eq_mul] at h1
    exact (mul_eq_zero.1 (h1.trans hg0)).resolve_right hn.ne'
  have hwg : (tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) s w)) = g := by
    rw [(hQ w).2, hw0, zero_smul, add_zero] at hw
    exact hw
  have hds := (D.contMDiff_incl.mdifferentiableAt (by simp) (x := s)).hasMFDerivAt
  refine ⟨w, Prod.ext ((congrArg (fun T => T w)
    ((hasMFDerivAt_fst (D.incl s)).comp s hds).mfderiv).symm.trans hwg) ((congrArg (fun T => T w)
      ((hasMFDerivAt_snd (D.incl s)).comp s hds).mfderiv).symm.trans hw0), ?_⟩
  set r := rateAlong (fun z => (D.incl z).2) s a
  have haQ : Q a = r • n := by
    rw [(hQ a).2, ha]
    exact zero_add _
  refine isPositiveFrame_of_carriesOrientation hor haQ hw ?_
  by_cases hb : IsBoundaryPositive X.orientation (D.incl s).1 g
  · exact hb.2 _ (mul_pos (hpos hb) hn)
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (D.incl s).1
  have harea : ∀ u : TangentSpace (𝓡∂ 2) (D.incl s).1,
      area (tangentCoord u) (tangentCoord g) = tangentCoord u 0 * tangentCoord g 1 := fun u => by
    rw [area, hg0, mul_zero, sub_zero]
  obtain ⟨n', hn', hnot⟩ : ∃ n' : TangentSpace (𝓡∂ 2) (D.incl s).1, 0 < tangentCoord n' 0 ∧
      ¬ IsPositivePair X.orientation (D.incl s).1 n' g := by
    by_contra! hall
    exact hb ⟨hg0, hall⟩
  rw [hσ, harea] at hnot
  refine (hσ _ _).2 (lt_of_lt_of_eq ?_ (congrArg (fun z => σ * z)
    (harea (show TangentSpace (𝓡∂ 2) (D.incl s).1 from r • n)).symm))
  show 0 < σ * (r * n 0 * tangentCoord g 1)
  have h1 : tangentCoord g 1 ≠ 0 := fun h => hg (show tangentCoord g = 0 from by
    ext i
    fin_cases i
    · exact hg0
    · exact h)
  have hσ0 : σ ≠ 0 := fun h => by
    subst h
    obtain ⟨u, hu, -⟩ := exists_isPositivePair X.orientation (D.incl s).1 hg
    exact absurd ((hσ _ _).1 hu) (by simp)
  have h2 : σ * tangentCoord g 1 < 0 := lt_of_le_of_ne (by
    by_contra h
    exact hnot (by nlinarith [mul_pos hn' (not_le.1 h)])) (mul_ne_zero hσ0 h1)
  nlinarith [mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (hneg hb) hn) h2]

end DefectTQFT.FRS

end
