/-
Collars along the straight faces of smooth domains.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.SignedFrames
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Other.Proofs.TQFT.Extended.Cylinder

/-!
# Collars of straight faces

Near a face on which the first coordinate `t` of a smooth domain vanishes, and near which the
domain is a product `[0, c) × Q`, the map `(r, x) ↦ (σ r, x)` is a collar as soon as `σ` carries
`[0, ∞)` diffeomorphically onto `[0, c)`.  The profiles used agree near `0` with the profile
`r / (1 + 2 r)` of the collars of a cylinder.

## Main definitions

* `Bridge.Bord2.IsCollarProfile c σ`: `σ` carries `[0, ∞)` onto `[0, c)` and is the standard
  profile near `0`.

## Main results

* `Bridge.Bord2.exists_isCollarProfile`, `Bridge.Bord2.isLocalDiffeomorph_collar`,
  `Bridge.Bord2.preservesAt_collar`.
-/

open Set Filter Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB

/-- `σ` carries `[0, ∞)` diffeomorphically and increasingly onto `[0, c)`, and agrees with
`r ↦ r / (1 + 2 r)` near `0`. -/
structure IsCollarProfile (c : ℝ) (σ : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ σ (Ioi (-(1 / 2)))
  deriv_pos : ∀ r, 0 ≤ r → 0 < deriv σ r
  exists_inverse : ∃ τ : ℝ → ℝ, ContDiffOn ℝ ∞ τ (Iio c) ∧ (∀ t ∈ Ico 0 c, 0 ≤ τ t) ∧
    (∀ r, 0 ≤ r → τ (σ r) = r) ∧ ∀ t ∈ Ico 0 c, σ (τ t) = t
  mem : ∀ r, 0 ≤ r → σ r ∈ Ico 0 c
  exists_eq : ∃ η > 0, ∀ r, 0 ≤ r → r < η → σ r = collarProfile r

/-- A collar profile vanishes at `0`. -/
theorem IsCollarProfile.apply_zero {c : ℝ} {σ : ℝ → ℝ} (hσ : IsCollarProfile c σ) : σ 0 = 0 := by
  obtain ⟨η, hη, h⟩ := hσ.exists_eq
  rw [h 0 le_rfl hη, collarProfile_zero]

/-- The derivative of the collar profile right of `-1/2`. -/
theorem hasDerivAt_collarProfile {r : ℝ} (hr : -(1 / 2) < r) :
    HasDerivAt collarProfile (1 / (1 + 2 * r) ^ 2) r := by
  have h1 : (1 + 2 * r) ≠ 0 := by linarith
  have h := (hasDerivAt_id' r).fun_div (((hasDerivAt_id' r).const_mul 2).const_add 1) h1
  exact h.congr_deriv (by ring)

/-- There are collar profiles onto `[0, c)` for arbitrarily small `c`. -/
theorem exists_isCollarProfile {δ : ℝ} (hδ : 0 < δ) :
    ∃ c σ, 0 < c ∧ c ≤ δ ∧ IsCollarProfile c σ := by
  obtain ⟨κ, hκ, hd, hid, hlt⟩ := Manifold.exists_contDiff_squeeze hδ
  have hmono := strictMono_of_deriv_pos hd
  have h0 : κ 0 = 0 := hid 0 (by positivity)
  have hrange : Iio (κ (1 / 2)) ⊆ range κ := fun s hs => by
    set a := min s (δ / 4)
    have ha : κ a = a := hid a (min_le_right _ _)
    exact intermediate_value_univ a (1 / 2) hκ.continuous
      ⟨ha.le.trans (min_le_left _ _), le_of_lt hs⟩
  have hinv : ∀ t ∈ Iio (κ (1 / 2)), Function.invFun κ t < 1 / 2 := fun t ht => by
    rw [← hmono.lt_iff_lt, MonotoneInterpolation.apply_invFun (hrange ht)]
    exact ht
  refine ⟨κ (1 / 2), κ ∘ collarProfile, by rw [← h0]; exact hmono (by norm_num),
    (hlt _).le, ?_⟩
  refine ⟨hκ.comp_contDiffOn contDiffOn_collarProfile, fun r hr => ?_,
    ⟨collarProfileInv ∘ Function.invFun κ,
      contDiffOn_collarProfileInv.comp
        ((MonotoneInterpolation.contDiffOn_invFun hκ hd).mono hrange) hinv,
      fun t ht => collarProfileInv_nonneg ?_ (hinv t ht.2), fun r hr => ?_, fun t ht => ?_⟩,
    fun r hr => ⟨?_, hmono (collarProfile_lt_half hr)⟩, δ / 4, by positivity, fun r hr hr' => ?_⟩
  · have hp := hasDerivAt_collarProfile (show -(1 / 2) < r by linarith)
    rw [((MonotoneInterpolation.hasDerivAt_of_contDiff hκ _).comp r hp).deriv]
    exact mul_pos (hd _) (by positivity)
  · rw [← hmono.le_iff_le, h0, MonotoneInterpolation.apply_invFun (hrange ht.2)]
    exact ht.1
  · simp only [Function.comp_apply, MonotoneInterpolation.invFun_apply hd]
    exact collarProfileInv_collarProfile (by linarith)
  · simp only [Function.comp_apply]
    rw [collarProfile_collarProfileInv (hinv t ht.2),
      MonotoneInterpolation.apply_invFun (hrange ht.2)]
  · exact h0 ▸ hmono.monotone (collarProfile_nonneg hr)
  · refine hid _ (le_trans ?_ hr'.le)
    exact div_le_self hr (by linarith)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {K : Type} [TopologicalSpace K] [ChartedSpace H K]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Q : Type} [TopologicalSpace Q] [ChartedSpace H' Q]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Near a straight face with product neighbourhood `[0, c) × Q` a collar profile gives a collar:
an injective local diffeomorphism onto that neighbourhood. -/
theorem isLocalDiffeomorph_collar {ιK : K → W} (hK : IsSmoothDomain I ιK) {j : Q → V}
    (hQ : IsSmoothDomain J j) (L : ℝ × V ≃ₜ W) (hL : ContDiff ℝ ∞ L)
    (hL' : ContDiff ℝ ∞ L.symm) {c : ℝ} {σ : ℝ → ℝ} (hσ : IsCollarProfile c σ)
    {β : EuclideanHalfSpace 1 × Q → K}
    (hβ : ∀ p, ιK (β p) = L (σ (halfLineCoord p.1), j p.2))
    (hK' : ∀ k, (L.symm (ιK k)).1 < c →
      0 ≤ (L.symm (ιK k)).1 ∧ (L.symm (ιK k)).2 ∈ range j) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ β ∧ Function.Injective β ∧
      range β = {k | (L.symm (ιK k)).1 < c} := by
  obtain ⟨τ, hτs, hτ0, hl, hr⟩ := hσ.exists_inverse
  have hinj : Function.Injective β := fun p q h => by
    have h' : (σ (halfLineCoord p.1), j p.2) = (σ (halfLineCoord q.1), j q.2) :=
      L.injective (by rw [← hβ, ← hβ, h])
    refine Prod.ext (halfLine_ext ?_) (hQ.injective (congrArg Prod.snd h'))
    rw [← hl _ (halfLineCoord_nonneg p.1), ← hl _ (halfLineCoord_nonneg q.1)]
    exact congrArg τ (congrArg Prod.fst h')
  have hrange : range β = {k | (L.symm (ιK k)).1 < c} := by
    ext k
    refine ⟨?_, fun hk => ?_⟩
    · rintro ⟨p, rfl⟩
      show (L.symm (ιK (β p))).1 < c
      rw [hβ, L.symm_apply_apply]
      exact (hσ.mem _ (halfLineCoord_nonneg p.1)).2
    · obtain ⟨h0, x, hx⟩ := hK' k hk
      refine ⟨(halfLineMk (τ (L.symm (ιK k)).1), x), hK.injective ?_⟩
      rw [hβ, halfLineCoord_mk_of_nonneg (hτ0 _ ⟨h0, hk⟩), hr _ ⟨h0, hk⟩, hx]
      exact L.apply_symm_apply _
  refine ⟨fun p => ?_, hinj, hrange⟩
  have hne : Nonempty (EuclideanHalfSpace 1 × Q) := ⟨p⟩
  set γ := Function.invFun β with hγdef
  have hγ : ∀ k, (L.symm (ιK k)).1 < c →
      β (γ k) = k ∧ halfLineCoord (γ k).1 = τ (L.symm (ιK k)).1 ∧
        j (γ k).2 = (L.symm (ιK k)).2 := fun k hk => by
    have hk' : β (γ k) = k := Function.invFun_eq (hrange.ge hk : k ∈ range β)
    have h : (σ (halfLineCoord (γ k).1), j (γ k).2) = L.symm (ιK k) := by
      rw [← L.symm_apply_apply (σ (halfLineCoord (γ k).1), j (γ k).2), ← hβ, hk']
    exact ⟨hk', by rw [← h]; exact (hl _ (halfLineCoord_nonneg _)).symm, congrArg Prod.snd h⟩
  have hopen : IsOpen {k | (L.symm (ιK k)).1 < c} :=
    isOpen_lt (continuous_fst.comp (L.symm.continuous.comp hK.contMDiff.continuous))
      continuous_const
  have hcoord : ContMDiff I 𝓘(ℝ, ℝ × V) ∞ (fun k => L.symm (ιK k)) :=
    hL'.contMDiff.comp hK.contMDiff
  refine hK.isLocalDiffeomorphAt (S := univ) (U := {k | (L.symm (ιK k)).1 < c}) (γ := γ)
    isOpen_univ hopen (fun q _ => hrange.le ⟨q, rfl⟩) (fun _ _ => mem_univ _)
    (fun q _ => Function.leftInverse_invFun hinj q) (fun k hk => (hγ k hk).1) ?_ ?_ (mem_univ p)
  · have h1 : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ × V) ∞
        (fun q : EuclideanHalfSpace 1 × Q => (σ (halfLineCoord q.1), j q.2)) := by
      refine ContMDiff.prodMk_space ?_ (hQ.contMDiff.comp contMDiff_snd)
      exact hσ.contDiffOn.contMDiffOn.comp_contMDiff
        (contMDiff_halfLineCoord.comp contMDiff_fst) fun q =>
          show -(1 / 2 : ℝ) < halfLineCoord q.1 by linarith [halfLineCoord_nonneg q.1]
    exact ((hL.contMDiff.comp h1).congr fun q => hβ q).contMDiffOn
  · refine ContMDiffOn.prodMk (f := fun k => (γ k).1) (g := fun k => (γ k).2) ?_ ?_
    · refine contMDiffOn_iff_halfLineCoord_comp.2 ?_
      refine (hτs.contMDiffOn.comp (
        ((contMDiff_prod_module_iff _).1 hcoord).1.contMDiffOn) fun k hk => hk).congr
          fun k hk => (hγ k hk).2.1
    · refine hQ.contMDiffOn_of_comp hopen ?_
      exact ((contDiff_snd.contMDiff.comp hcoord).contMDiffOn).congr fun k hk => (hγ k hk).2.2

omit [TopologicalSpace K] [TopologicalSpace Q] [NormedSpace ℝ W] [NormedSpace ℝ V] in
/-- The bottom of a collar of a straight face is the face. -/
theorem image_collar_bottom {ιK : K → W} (hinj : Function.Injective ιK) {j : Q → V}
    (L : ℝ × V ≃ₜ W) {c : ℝ} (hc : 0 < c) {σ : ℝ → ℝ} (hσ : IsCollarProfile c σ)
    {β : EuclideanHalfSpace 1 × Q → K}
    (hβ : ∀ p, ιK (β p) = L (σ (halfLineCoord p.1), j p.2))
    (hK' : ∀ k, (L.symm (ιK k)).1 < c →
      0 ≤ (L.symm (ιK k)).1 ∧ (L.symm (ιK k)).2 ∈ range j) :
    β '' {p | p.1.1 0 = 0} = {k | (L.symm (ιK k)).1 = 0} := by
  ext k
  constructor
  · rintro ⟨p, hp, rfl⟩
    show (L.symm (ιK (β p))).1 = 0
    rw [hβ, L.symm_apply_apply, show halfLineCoord p.1 = 0 from hp]
    exact hσ.apply_zero
  · intro hk
    obtain ⟨-, x, hx⟩ := hK' k (lt_of_eq_of_lt hk hc)
    refine ⟨(halfLineMk 0, x), halfLineCoord_mk_of_nonneg le_rfl, hinj ?_⟩
    rw [hβ, halfLineCoord_mk_of_nonneg le_rfl, hσ.apply_zero, ← (show _ = _ from hk), hx]
    exact L.apply_symm_apply _

/-- The bottom of a collar lies in the boundary. -/
theorem mem_boundary_collar [IsManifold I ∞ K] [IsManifold J ∞ Q]
    {β : EuclideanHalfSpace 1 × Q → K} (hβ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ β)
    {p : EuclideanHalfSpace 1 × Q} (hp : p.1.1 0 = 0) : β p ∈ I.boundary K := by
  have h : p ∈ ((𝓡∂ 1).prod J).boundary (EuclideanHalfSpace 1 × Q) := by
    rw [ModelWithCorners.boundary_prod]
    exact Or.inr ⟨(mem_boundary_euclideanHalfSpace_iff _).2 hp, mem_univ _⟩
  rwa [← hβ.preimage_boundary (by simp)] at h

variable [FiniteDimensional ℝ E'] [IsManifold J 1 Q] {d : ℕ}

/-- A collar of a straight face preserves orientations at a point when the line of the collar
followed by a frame of the face has the sign with which that frame is positive. -/
theorem preservesAt_collar {P : SignedSubmanifold ℤˣ (d + 1) W}
    {o : Manifold.Orientation J Q} (L : ℝ × V ≃ₜ W) (hL : ContDiff ℝ ∞ L) {c : ℝ} {σ : ℝ → ℝ}
    (hσ : IsCollarProfile c σ) {j : Q → V} (hj : ContMDiff J 𝓘(ℝ, V) ∞ j)
    {g : EuclideanHalfSpace 1 × Q → P.Space}
    (hg : ∀ p, P.incl (g p) = L (σ (halfLineCoord p.1), j p.2)) (p : EuclideanHalfSpace 1 × Q)
    (hd : finrank ℝ E' = d) (b : Fin d → E') {s : ℤˣ}
    (hb : IsPositiveFrame (SignedSubmanifold.orientationOfSign (o.toFun p.2) s)
      fun i => b (Fin.cast hd i))
    (hsign : P.HasSign (L (σ (halfLineCoord p.1), j p.2))
      (fun i => fderiv ℝ L (σ (halfLineCoord p.1), j p.2)
        (cylinderFrame (fun i => mfderiv J 𝓘(ℝ, V) j p.2 (b i)) i)) s) :
    (halfLine.prod o).PreservesAt (Manifold.Orientation.ofOther P.orientation) g p := by
  set r := halfLineCoord p.1
  have hr : 0 ≤ r := halfLineCoord_nonneg p.1
  have hd' : finrank ℝ (EuclideanSpace ℝ (Fin 1) × E') = d + 1 := by
    rw [finrank_prod, finrank_euclideanSpace_fin, hd, add_comm]
  have hσd : HasDerivAt σ (deriv σ r) r :=
    ((hσ.contDiffOn.differentiableOn (by simp)).differentiableAt
      (Ioi_mem_nhds (by linarith))).hasDerivAt
  have hinner : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ × V)
      (fun q : EuclideanHalfSpace 1 × Q => (σ (halfLineCoord q.1), j q.2)) p
      ((((ContinuousLinearMap.toSpanSingleton ℝ (deriv σ r)).comp
          (EuclideanSpace.proj (0 : Fin 1))).comp (ContinuousLinearMap.fst ℝ _ E')).prod
        ((mfderiv J 𝓘(ℝ, V) j p.2).comp (ContinuousLinearMap.snd ℝ _ E'))) := by
    have h1 : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ)
        (fun q : EuclideanHalfSpace 1 × Q => σ (halfLineCoord q.1)) p
        (((ContinuousLinearMap.toSpanSingleton ℝ (deriv σ r)).comp
          (EuclideanSpace.proj (0 : Fin 1))).comp (ContinuousLinearMap.fst ℝ _ E')) :=
      (hσd.hasFDerivAt.hasMFDerivAt.comp p.1 (hasMFDerivAt_halfLineCoord p.1)).comp p
        (hasMFDerivAt_fst p)
    have h2 : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, V)
        (fun q : EuclideanHalfSpace 1 × Q => j q.2) p
        ((mfderiv J 𝓘(ℝ, V) j p.2).comp (ContinuousLinearMap.snd ℝ _ E')) :=
      ((hj p.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p (hasMFDerivAt_snd p)
    have h := h1.prodMk h2
    rw [← modelWithCornersSelf_prod] at h
    exact h
  have hfun : (P.incl ∘ g) = L ∘ fun q : EuclideanHalfSpace 1 × Q =>
      (σ (halfLineCoord q.1), j q.2) := funext hg
  have hcomp := ((hL.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.comp p hinner)
  set e : EuclideanSpace ℝ (Fin 1) := (deriv σ r)⁻¹ • EuclideanSpace.single 0 1 with he
  set b' : Fin (d + 1) → EuclideanSpace ℝ (Fin 1) × E' :=
    Fin.cons (e, 0) fun i => (0, b i) with hb'
  refine SignedSubmanifold.preservesAt_of_hasSign ?_ hd' b' (s := s) ?_ ?_
  · refine (P.contMDiffAt_of_incl ?_).mdifferentiableAt (by simp)
    rw [hfun]
    refine hL.contMDiff.contMDiffAt.comp p ?_
    refine ContMDiffAt.prodMk_space ?_ ((hj _).comp p contMDiffAt_snd)
    exact ((hσ.contDiffOn.contDiffAt (Ioi_mem_nhds (show -(1 / 2) < r by linarith))).contMDiffAt
      (x := r)).comp p (contMDiff_halfLineCoord.contMDiffAt.comp p contMDiffAt_fst)
  · have hframe : (fun i => b' (Fin.cast hd' i)) =
        prodFrame (fun _ => e) (fun i => b (Fin.cast hd i)) := by
      funext i
      obtain ⟨k, rfl⟩ := (prodFrameEquiv (EuclideanSpace ℝ (Fin 1)) E').surjective i
      rw [prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
      rcases k with k | k
      · have hk : (k : ℕ) = 0 := by
          have := Nat.lt_of_lt_of_eq k.isLt (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
          omega
        rw [show Fin.cast hd' (prodFrameEquiv _ _ (Sum.inl k)) = 0 from
          Fin.ext (by simp [prodFrameEquiv, hk])]
        rfl
      · rw [show Fin.cast hd' (prodFrameEquiv _ _ (Sum.inr k)) = (Fin.cast hd k).succ from
          Fin.ext (by simp [prodFrameEquiv, add_comm])]
        rfl
    rw [hframe]
    have hhalf : IsPositiveFrame (halfLine.toFun p.1) fun _ => e := by
      refine (Basis.isPositiveFrame_orientation _).2 ?_
      have hee : (fun _ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) => e) = fun i =>
          (deriv σ r)⁻¹ • ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)) i := by
        funext i
        rw [Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
          Subsingleton.elim ((finCongr _).symm i) 0]
      rw [hee]
      refine lt_of_lt_of_eq ?_ (AlternatingMap.map_smul_univ _ _ _).symm
      exact smul_pos (Finset.prod_pos fun _ _ => inv_pos.2 (hσ.deriv_pos r hr))
        (lt_of_lt_of_eq one_pos (Basis.det_self _).symm)
    have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 1) p.1) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
    have : FiniteDimensional ℝ (TangentSpace J p.2) := inferInstanceAs (FiniteDimensional ℝ E')
    have hprod : (halfLine.prod o).toFun p =
        prodOrientation (halfLine.toFun p.1) (o.toFun p.2) :=
      (Canon.prodOrientation_eq_prod _ _).symm
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [SignedSubmanifold.orientationOfSign, if_pos rfl] at hb ⊢
      rw [hprod]
      exact (isPositiveFrame_prodOrientation_iff _ _ _ _).2 (Or.inl ⟨hhalf, hb⟩)
    · rw [SignedSubmanifold.orientationOfSign, if_neg (by decide)] at hb ⊢
      rw [hprod]
      exact (congrArg (fun o' => IsPositiveFrame o' (prodFrame (fun _ => e)
          fun i => b (Fin.cast hd i))) (prodOrientation_neg_right _ _)).mp
        ((isPositiveFrame_prodOrientation_iff _ _ _ _).2 (Or.inl ⟨hhalf, hb⟩))
  · rw [hg p]
    convert hsign using 1
    funext i
    rw [differential, hfun, hcomp.mfderiv]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [b', e, cylinderFrame, Fin.cons_zero]
      refine congrArg (fderiv ℝ L _) (Prod.ext ?_ ?_)
      · show ((deriv σ r)⁻¹ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 • deriv σ r = 1
        simp [(hσ.deriv_pos r hr).ne']
      · exact map_zero (mfderiv J 𝓘(ℝ, V) j p.2)
    · simp only [b', cylinderFrame, Fin.cons_succ]
      refine congrArg (fderiv ℝ L _) (Prod.ext ?_ rfl)
      show (0 : EuclideanSpace ℝ (Fin 1)) 0 • deriv σ r = 0
      simp

end Bridge.Bord2
