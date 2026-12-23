/-
The colour cover of an orientable manifold is orientable.
-/
import Canon.Lemmas.Manifold3.ColourCover.Cover
import Canon.Bridge.Proofs.Manifold3.ColourCover.SphereClass

/-!
# The colour cover of an orientable manifold is orientable

Over the interior of the manifold the cover is four sheets, one for each pair of signs.  The charts
of the cover that read an oriented chart of the manifold, on each sheet, with the class of the
product of the two signs form an oriented atlas: in a half-space chart over an octant chart the
sheets are the four octants, each the reflection of the first in the signs of its sheet.

## Main results

* `Manifold3.ColourPattern.isOrientableManifold_cover`.
-/

noncomputable section

open Filter Set Topology Metric TopManifold Canon

namespace Manifold3.ColourPattern


/-- Changing the last two coordinates by the signs of a copy. -/
private def signLin (c : Bool → Bool) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv <| LinearEquiv.ofInvolutive
    { toFun := fun z => !₂[z 0, sgn (c true) * z 1, sgn (c false) * z 2]
      map_add' := fun z w => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a z => by ext i; fin_cases i <;> simp [mul_left_comm] }
    fun z => by ext i; fin_cases i <;> simp [← mul_assoc]

private theorem signLin_apply (c : Bool → Bool) (z : EuclideanSpace ℝ (Fin 3)) :
    signLin c z = !₂[z 0, sgn (c true) * z 1, sgn (c false) * z 2] := rfl

/-- Folding space into the octant. -/
private def quad (z : EuclideanSpace ℝ (Fin 3)) : EuclideanQuadrant 3 :=
  ⟨!₂[|z 1|, |z 2|, |z 0|], fun i => by fin_cases i <;> exact abs_nonneg _⟩

private theorem continuous_quad : Continuous quad := by
  unfold quad
  fun_prop

private theorem quad_signLin (c : Bool → Bool) (z : EuclideanSpace ℝ (Fin 3)) :
    quad (signLin c z) = quad z := by
  apply EuclideanQuadrant.ext
  ext i
  fin_cases i <;> simp [quad, signLin_apply, abs_mul]

private theorem fold_eq_quad (z : EuclideanHalfSpace 3) : fold z = quad z.1 := by
  apply EuclideanQuadrant.ext
  ext i
  fin_cases i <;> simp [quad, fold, abs_of_nonneg z.2]

/-- The open upper half of space. -/
private def openHalfVal :
    OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanSpace ℝ (Fin 3)) where
  toFun := Subtype.val
  invFun v := ⟨!₂[max (v 0) 0, v 1, v 2], by simp⟩
  source := {z | 0 < z.1 0}
  target := {v | 0 < v 0}
  map_source' _ h := h
  map_target' v (h : 0 < v 0) := by simpa using h
  left_inv' z (h : 0 < z.1 0) := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [h.le]
  right_inv' v (h : 0 < v 0) := by
    ext i
    fin_cases i <;> simp [h.le]
  open_source := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    refine (Continuous.subtype_mk ?_ _).continuousOn
    fun_prop

private theorem openHalfVal_symm {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < v 0) :
    (openHalfVal.symm v).1 = v :=
  openHalfVal.right_inv' hv

variable {N : Type} [TopologicalSpace N] {P : ColourPattern N}

/-- An interior point lies in no disc. -/
private theorem notMem_colourSet {x : N} (hx : x ∈ manifoldInterior 3 N) (b : Bool) :
    x ∉ P.colourSet b := fun h =>
  let ⟨e, he⟩ := hx
  notMem_boundary_of_mem_source e he (P.colourSet_subset b h)

/-- Over an interior point the signs are determined. -/
private theorem signs_unique {x y : N} {c d : Bool → Bool} (hx : x ∈ manifoldInterior 3 N)
    (h : Cover.mk P x c = Cover.mk P y d) : c = d :=
  funext fun b => (P.mk_eq_mk_iff.1 h).2 b (notMem_colourSet hx b)

/-- The folding map is injective near a point over the interior. -/
private theorem exists_injOn_base {q : P.Cover} (hq : P.base q ∈ manifoldInterior 3 N) :
    ∃ S : Set P.Cover, IsOpen S ∧ q ∈ S ∧ InjOn P.base S := by
  obtain ⟨x, c, rfl⟩ := P.exists_mk q
  rw [base_mk] at hq
  refine ⟨(fun y => Cover.mk P y c) '' manifoldInterior 3 N, ?_, mem_image_of_mem _ hq, ?_⟩
  · refine (isQuotientMap_quot_mk (r := P.glueSetoid.r)).isOpen_preimage.1 ?_
    have hpre : Quot.mk P.glueSetoid.r ⁻¹' ((fun y => Cover.mk P y c) '' manifoldInterior 3 N) =
        manifoldInterior 3 N ×ˢ {c} := by
      ext ⟨y, d⟩
      constructor
      · rintro ⟨z, hz, hzy⟩
        have hzy' : Cover.mk P z c = Cover.mk P y d := hzy
        exact ⟨(P.mk_eq_mk_iff.1 hzy').1 ▸ hz, (signs_unique hz hzy').symm⟩
      · rintro ⟨hy, rfl⟩
        exact ⟨y, hy, rfl⟩
    exact (congrArg IsOpen hpre).mpr (isOpen_manifoldInterior.prod (isOpen_discrete _))
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
    simp only [base_mk] at h
    rw [h]

/-- Every open set of the cover has a point over the interior. -/
private theorem exists_base_mem_interior {O : Set P.Cover} (hO : IsOpen O) {q : P.Cover}
    (hq : q ∈ O) : ∃ q' ∈ O, P.base q' ∈ manifoldInterior 3 N := by
  obtain ⟨φ, hφ, hx⟩ := P.exists_isColourChart (P.base q)
  set Φ := liftChart hφ
  have hs : q ∈ Φ.source := hx
  let z := Φ q
  let γ : ℝ → EuclideanHalfSpace 3 := fun t =>
    ⟨!₂[z.1 0 + |t|, z.1 1 + t, z.1 2 + t], by simpa using add_nonneg z.2 (abs_nonneg t)⟩
  have hγc : Continuous γ := by fun_prop
  have hγ0 : γ 0 = z := Subtype.ext <| by ext i; fin_cases i <;> simp [γ]
  have hne : ∀ a : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t ≠ 0 := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using by simpa using ht.ne'
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      have hc : Continuous fun t : ℝ => a + t := by fun_prop
      exact (hc.tendsto 0).eventually_ne (by simpa using ha)
  have hW : Φ.target ∩ Φ.symm ⁻¹' O ∈ 𝓝 (γ 0) := by
    rw [hγ0]
    exact (Φ.isOpen_inter_preimage_symm hO).mem_nhds
      ⟨Φ.map_source hs, by rwa [mem_preimage, Φ.left_inv hs]⟩
  obtain ⟨t, ⟨htarget, htO⟩, ht : 0 < t, h1, h2⟩ :=
    (((hγc.tendsto 0).eventually hW).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
      |>.and ((Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ht).and
        ((hne (z.1 1)).and (hne (z.1 2))))).exists
  refine ⟨Φ.symm (γ t), htO, ?_⟩
  have hbase : P.base (Φ.symm (γ t)) = φ.symm (fold (γ t)) := rfl
  rw [hbase]
  refine exists_chart_of_coord_ne_zero φ (φ.map_target htarget) fun i => ?_
  rw [φ.right_inv htarget]
  fin_cases i
  · simpa [fold, γ] using h1
  · simpa [fold, γ] using h2
  · simpa [fold, γ] using
      (add_pos_of_nonneg_of_pos z.2 (abs_pos.2 ht.ne')).ne'

variable (P) in
/-- A chart of the cover that reads, on each sheet over the interior, the oriented charts of the
manifold with the class of the signs of the sheet. -/
private def IsSignedChart (A : Set (OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))))
    (e : OpenPartialHomeomorph P.Cover (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ z ∈ e.target, ∀ x c, e.symm z = Cover.mk P x c → x ∈ manifoldInterior 3 N →
    ∀ a ∈ A, x ∈ a.source →
      HasLocalClass (fun w => a (P.base (e.symm w))) z (linearSphereClass (signLin c))

variable {A : Set (OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)))}
  {e e' : OpenPartialHomeomorph P.Cover (EuclideanSpace ℝ (Fin 3))}

/-- Changes of signed charts preserve orientation. -/
private theorem isOrientationPreservingAt_change
    (hcov : ∀ x ∈ manifoldInterior 3 N, ∃ a ∈ A, x ∈ a.source)
    (he : IsSignedChart P A e) (he' : IsSignedChart P A e') {q : P.Cover} (hq : q ∈ e.source)
    (hq' : q ∈ e'.source) : Canon.IsOrientationPreservingAt (e' ∘ e.symm) (e q) := by
  set T := e.symm.trans e'
  have hp : e q ∈ T.source := ⟨e.map_source hq, by simpa [e.left_inv hq] using hq'⟩
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 (T.open_source.mem_nhds hp)
  obtain ⟨_, ⟨p, hpB, rfl⟩, hint⟩ := exists_base_mem_interior
    (e.symm.isOpen_image_of_subset_source isOpen_ball fun w hw => (hsub hw).1)
    (mem_image_of_mem e.symm (mem_ball_self hR))
  obtain ⟨hpt : p ∈ e.target, hps : e.symm p ∈ e'.source⟩ := hsub hpB
  obtain ⟨x, c, hxc⟩ := P.exists_mk (e.symm p)
  rw [← hxc, base_mk] at hint
  obtain ⟨a, ha, hxa⟩ := hcov x hint
  have hTp : e'.symm (T p) = Cover.mk P x c := by
    show e'.symm (e' (e.symm p)) = _
    rw [e'.left_inv hps, hxc]
  have hH : HasLocalClass (fun w => a (P.base (e.symm w))) p (linearSphereClass (signLin c)) :=
    he p hpt x c hxc.symm hint a ha hxa
  have hH' : HasLocalClass (fun w => a (P.base (e'.symm w))) (T p)
      (linearSphereClass (signLin c)) :=
    he' _ (e'.map_source hps) x c hTp hint a ha hxa
  obtain ⟨G, hG⟩ := exists_hasLocalClass (f := T) (p := p) T.continuousOn T.injOn
    (T.open_source.mem_nhds ⟨hpt, hps⟩)
  obtain ⟨S, hS, hqS, hSi⟩ := exists_injOn_base (P := P) (q := Cover.mk P x c)
    (by simpa using hint)
  have hca : Continuous P.base := P.continuous_base
  have hnear : e'.target ∩ e'.symm ⁻¹' (S ∩ P.base ⁻¹' a.source) ∈ 𝓝 (T p) :=
    (e'.isOpen_inter_preimage_symm (hS.inter (a.open_source.preimage hca))).mem_nhds
      ⟨e'.map_source hps, by simpa [hTp] using And.intro hqS hxa⟩
  have hcomp : HasLocalClass ((fun w => a (P.base (e'.symm w))) ∘ T) p
      (sphereClassComp (linearSphereClass (signLin c)) G) := by
    refine hH'.comp hG (T.continuousAt ⟨hpt, hps⟩) ?_ ?_
    · filter_upwards [hnear] with w hw
      exact ContinuousAt.comp (g := a) (f := fun v => P.base (e'.symm v)) (a.continuousAt hw.2.2)
        (ContinuousAt.comp (g := P.base) hca.continuousAt (e'.continuousAt_symm hw.1))
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, self_mem_nhdsWithin] with w hw hne h
      have h0 := mem_of_mem_nhds hnear
      exact hne (e'.symm.injOn hw.1 h0.1 (hSi hw.2.1 h0.2.1 (a.injOn hw.2.2 h0.2.2 h)))
  have heq : ((fun w => a (P.base (e'.symm w))) ∘ T) =ᶠ[𝓝 p]
      fun w => a (P.base (e.symm w)) := by
    filter_upwards [T.open_source.mem_nhds ⟨hpt, hps⟩] with w hw
    show a (P.base (e'.symm (e' (e.symm w)))) = _
    rw [e'.left_inv (show e.symm w ∈ e'.source from hw.2)]
  have hS2 := sphereClassComp_linearSphereClass_self (signLin c)
  have hGid : G.Homotopic (sphereToPunctured 3) := by
    refine (sphereClassComp_left_homotopic G).symm.trans
      ((sphereClassComp_homotopic hS2.symm (.refl G)).trans ?_)
    rw [sphereClassComp_assoc]
    exact (sphereClassComp_homotopic (.refl _) ((hcomp.congr heq).homotopic hH)).trans hS2
  exact (hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball _ R).isPreconnected
    (T.continuousOn.mono hsub) (T.injOn.mono hsub) hpB (mem_ball_self hR)).1
      (hG.of_homotopic hGid)

/-- The open octant of positive coordinates. -/
private def posOctant : Set (EuclideanSpace ℝ (Fin 3)) := {v | ∀ i, 0 < v i}

private theorem isOpen_posOctant : IsOpen posOctant := by
  simp only [posOctant, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (PiLp.continuous_apply 2 _ i)

private theorem convex_posOctant : Convex ℝ posOctant := by
  simp only [posOctant, ofPred_forall]
  exact convex_iInter fun i =>
    convex_halfSpace_gt (f := fun v : EuclideanSpace ℝ (Fin 3) => v i)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0

/-- Every point of the cover with a chart to space lies in a signed chart. -/
private theorem exists_isSignedChart
    (hcov : ∀ x ∈ manifoldInterior 3 N, ∃ a ∈ A, x ∈ a.source)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ a.source ∩ a'.source,
      Canon.IsOrientationPreservingAt (a' ∘ a.symm) (a x))
    {q : P.Cover} (hq : q ∈ manifoldInterior 3 P.Cover) :
    ∃ e, IsSignedChart P A e ∧ q ∈ e.source := by
  obtain ⟨φ, hφ, hx⟩ := P.exists_isColourChart (P.base q)
  set Φ := liftChart hφ
  have hs : q ∈ Φ.source := hx
  set z₀ : EuclideanSpace ℝ (Fin 3) := (Φ q).1 with hz₀
  have hz00 : 0 < z₀ 0 := by
    obtain ⟨e, he⟩ := hq
    exact lt_of_le_of_ne (Φ q).2 fun h => notMem_boundary_of_mem_source e he ⟨Φ, hs, h.symm⟩
  have hT : {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} ∩ quad ⁻¹' φ.target ∈ 𝓝 z₀ := by
    refine ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (φ.open_target.preimage continuous_quad)).mem_nhds ⟨hz00, ?_⟩
    rw [mem_preimage, hz₀, ← fold_eq_quad]
    exact Φ.map_source hs
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 hT
  -- the chart
  let e₀ := ((Φ.trans openHalfVal).symm.restrOpen (ball z₀ r) isOpen_ball).symm
  have ht₀ : e₀.target = ball z₀ r := by
    refine Set.ext fun v => ⟨fun h => h.2, fun hv => ⟨?_, hv⟩⟩
    refine ⟨(hsub hv).1, ?_⟩
    show fold (openHalfVal.symm v) ∈ φ.target
    rw [fold_eq_quad, openHalfVal_symm (hsub hv).1]
    exact (hsub hv).2
  have he₀q : q ∈ e₀.source := by
    have h1 : q ∈ (Φ.trans openHalfVal).source := ⟨hs, hz00⟩
    have h2 : (Φ.trans openHalfVal) q ∈ ball z₀ r := mem_ball_self hr
    simp only [e₀, OpenPartialHomeomorph.symm_source]
    exact ⟨h1, h2⟩
  have hbase : ∀ v ∈ ball z₀ r, P.base (e₀.symm v) = φ.symm (quad v) := fun v hv => by
    show φ.symm (fold (openHalfVal.symm v)) = _
    rw [fold_eq_quad, openHalfVal_symm (hsub hv).1]
  -- the first octant
  set W := quad ⁻¹' φ.target ∩ posOctant
  set w₀ : EuclideanSpace ℝ (Fin 3) := !₂[z₀ 0, |z₀ 1|, |z₀ 2|]
  set W₀ := ball w₀ r ∩ posOctant
  have hdist : ∀ v, ∀ c : Bool → Bool, (∀ b, 0 ≤ sgn (c b) * v (halfCoord b)) →
      dist (signLin c v) w₀ ≤ dist v z₀ := fun v c hc => by
    have key : ∀ b, |sgn (c b) * v (halfCoord b) - (|z₀ (halfCoord b)|)| ≤
        |v (halfCoord b) - z₀ (halfCoord b)| := fun b => by
      rw [← abs_of_nonneg (hc b), abs_mul, abs_sgn, one_mul]
      exact abs_abs_sub_abs_le_abs_sub _ _
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    simp only [Real.dist_eq, sq_abs]
    rw [sq_le_sq]
    fin_cases i
    · simp [w₀, signLin_apply]
    · simpa [w₀, signLin_apply, halfCoord] using key true
    · simpa [w₀, signLin_apply, halfCoord] using key false
  have hW₀ : W₀ ⊆ W := by
    rintro w ⟨hw, hwp⟩
    refine ⟨?_, hwp⟩
    let d : Bool → Bool := fun b => decide (z₀ (halfCoord b) < 0)
    have hd : signLin d w₀ = z₀ := by
      have key : ∀ b, sgn (d b) * |z₀ (halfCoord b)| = z₀ (halfCoord b) := fun b => by
        by_cases h : z₀ (halfCoord b) < 0
        · simp [d, h, sgn, abs_of_neg h]
        · simp [d, h, sgn, abs_of_nonneg (not_lt.1 h)]
      ext i
      fin_cases i
      · simp [w₀, signLin_apply]
      · simpa [w₀, signLin_apply, halfCoord] using key true
      · simpa [w₀, signLin_apply, halfCoord] using key false
    have hv : signLin d w ∈ ball z₀ r := by
      rw [mem_ball, ← hd, EuclideanSpace.dist_eq]
      rw [mem_ball, EuclideanSpace.dist_eq] at hw
      refine lt_of_eq_of_lt ?_ hw
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
      fin_cases i <;> simp [signLin_apply, Real.dist_eq, sq_abs, ← mul_sub, abs_mul]
    rw [mem_preimage, ← quad_signLin d]
    exact (hsub hv).2
  set ψ : EuclideanSpace ℝ (Fin 3) → N := fun w => φ.symm (quad w)
  have hψc : ContinuousOn ψ W :=
    φ.continuousOn_symm.comp continuous_quad.continuousOn fun w hw => hw.1
  have hψi : InjOn ψ W := fun u hu w hw h => by
    have h' := congrArg Subtype.val (φ.symm.injOn hu.1 hw.1 h)
    ext i
    fin_cases i
    · simpa [quad, abs_of_pos (hu.2 0), abs_of_pos (hw.2 0)] using congrArg (· 2) h'
    · simpa [quad, abs_of_pos (hu.2 1), abs_of_pos (hw.2 1)] using congrArg (· 0) h'
    · simpa [quad, abs_of_pos (hu.2 2), abs_of_pos (hw.2 2)] using congrArg (· 1) h'
  have hWo : IsOpen W := (φ.open_target.preimage continuous_quad).inter isOpen_posOctant
  have hψint : ∀ w ∈ W, ψ w ∈ manifoldInterior 3 N := fun w hw => by
    refine exists_chart_of_coord_ne_zero φ (φ.map_target hw.1) fun i => ?_
    rw [φ.right_inv hw.1]
    fin_cases i <;> simp [quad, (hw.2 _).ne']
  -- a point of the first octant and its class
  have hW₀o : IsOpen W₀ := isOpen_ball.inter isOpen_posOctant
  obtain ⟨w₁, hw₁⟩ : W₀.Nonempty := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => w₀ + t • !₂[1, 1, 1]
    have hγc : Continuous γ := by fun_prop
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ ball w₀ r :=
      (hγc.tendsto' 0 w₀ (by simp [γ])).mono_left nhdsWithin_le_nhds
        |>.eventually (ball_mem_nhds w₀ hr)
    obtain ⟨t, htB, ht⟩ := (hev.and self_mem_nhdsWithin).exists
    have ht' : 0 < t := ht
    refine ⟨γ t, htB, fun i => ?_⟩
    fin_cases i <;> simp [γ, w₀] <;>
      linarith [abs_nonneg (z₀ 1), abs_nonneg (z₀ 2)]
  obtain ⟨a₁, ha₁, hwa₁⟩ := hcov _ (hψint w₁ (hW₀ hw₁))
  obtain ⟨V, hVW, hV, hw₁V, hVc, hVi, -, F, hF⟩ :=
    exists_hasLocalClass_chart hWo hψc hψi (hW₀ hw₁) hwa₁
  have hconst : ∀ w ∈ W₀, ∀ a ∈ A, ψ w ∈ a.source → HasLocalClass (a ∘ ψ) w F := by
    let Q : EuclideanSpace ℝ (Fin 3) → SphereToPuncturedMap 3 → Prop := fun w G =>
      ∀ a ∈ A, ψ w ∈ a.source → HasLocalClass (a ∘ ψ) w G
    have hQ : ∀ w ∈ W, ∀ a ∈ A, ψ w ∈ a.source → ∀ G,
        (Q w G ↔ HasLocalClass (a ∘ ψ) w G) := fun w hw a ha hwa G =>
      ⟨fun h => h a ha hwa, fun h a' ha' hwa' =>
        hasLocalClass_chart_change hA (hψc.continuousAt (hWo.mem_nhds hw)) ha ha' hwa hwa' h⟩
    have hpre : IsPreconnected W₀ := ((convex_ball w₀ r).inter convex_posOctant).isPreconnected
    intro w hw
    refine (hpre.induction₂ (fun u v => ∀ G, Q u G ↔ Q v G) (fun u hu => ?_)
      (fun _ _ _ _ _ _ h h' G => (h G).trans (h' G)) (fun _ _ _ _ h G => (h G).symm)
      hw₁ hw F).1 ((hQ w₁ (hW₀ hw₁) a₁ ha₁ hwa₁ F).2 hF)
    obtain ⟨a, ha, hua⟩ := hcov _ (hψint u (hW₀ hu))
    obtain ⟨U, hUW, hU, huU, hUc, hUi, hUs, -⟩ :=
      exists_hasLocalClass_chart hWo hψc hψi (hW₀ hu) hua
    obtain ⟨s, hs', hsU⟩ := Metric.nhds_basis_ball.mem_iff.1 (hU.mem_nhds huU)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hs')] with v hv G
    rw [hQ u (hW₀ hu) a ha hua, hQ v (hUW (hsU hv)) a ha (hUs v (hsU hv))]
    exact hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball u s).isPreconnected
      (hUc.mono hsU) (hUi.mono hsU) (mem_ball_self hs') hv
  obtain ⟨L, hFL, hLS⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      F.Homotopic (linearSphereClass L) ∧ ∀ c, (L.symm.trans (signLin c)).trans L = signLin c := by
    rcases hF.sphereToPunctured_or_coordReflection (by norm_num) hV hVc hVi hw₁V with h | h
    · exact ⟨ContinuousLinearEquiv.refl ℝ _,
        h.trans ((linearSphereClass_homotopic_iff _).2 (by simp [ContinuousLinearMap.det])).symm,
        fun c => by ext v; rfl⟩
    · refine ⟨coordReflection 3, h, fun c => ?_⟩
      refine ContinuousLinearEquiv.ext (funext fun v => ?_)
      obtain ⟨u, rfl⟩ := (coordReflection 3).surjective v
      simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
      ext i
      fin_cases i <;> simp [coordReflection_apply, signLin_apply]
  refine ⟨e₀.transHomeomorph L.toHomeomorph, ?_, by simpa using he₀q⟩
  intro z hz x c hzc hx' a ha hxa
  set v := L.symm z
  have hv : v ∈ ball z₀ r := ht₀ ▸ hz
  have hzc' : e₀.symm v = Cover.mk P x c := hzc
  have hxv : x = ψ v := by
    have := congrArg P.base hzc'
    rw [hbase v hv, base_mk] at this
    exact this.symm
  have hvne : ∀ i, v i ≠ 0 := fun i => by
    obtain ⟨d, hd⟩ := hx'
    rw [hxv] at hd
    have h := fun j => exists_coord_eq_zero_of_not_interior φ d (φ.map_target (hsub hv).2) hd j
    rw [φ.right_inv (hsub hv).2] at h
    fin_cases i
    · simpa [quad] using h 2
    · simpa [quad] using h 0
    · simpa [quad] using h 1
  have hc : ∀ b, 0 < sgn (c b) * v (halfCoord b) := by
    have hcv : signs (openHalfVal.symm v) = c :=
      (signs_unique hx' (hzc'.symm)).symm
    intro b
    have h0 := sgn_signs_mul_nonneg (openHalfVal.symm v) b
    rw [hcv, openHalfVal_symm (hsub hv).1] at h0
    refine lt_of_le_of_ne h0 (Ne.symm (mul_ne_zero ?_ (hvne _)))
    exact abs_ne_zero.1 (by simp)
  have hvW : signLin c v ∈ W₀ := by
    refine ⟨lt_of_le_of_lt (hdist v c fun b => (hc b).le) hv, fun i => ?_⟩
    fin_cases i
    · simpa [signLin_apply] using (hsub hv).1
    · simpa [signLin_apply, halfCoord] using hc true
    · simpa [signLin_apply, halfCoord] using hc false
  have hψS : ψ (signLin c v) = ψ v := by simp only [ψ, quad_signLin]
  have hcls : HasLocalClass (a ∘ ψ) (signLin c v) F :=
    hconst _ hvW a ha (by rw [hψS, ← hxv]; exact hxa)
  obtain ⟨U, hUW, hU, hvU, hUc, hUi, -⟩ :=
    exists_hasLocalClass_chart hWo hψc hψi (hW₀ hvW) (show ψ (signLin c v) ∈ a.source by
      rw [hψS, ← hxv]; exact hxa)
  -- the first octant read through the signs and the correction
  set K := L.symm.trans (signLin c)
  have hK : K z = signLin c v := rfl
  have hcomp : HasLocalClass ((a ∘ ψ) ∘ K) z
      (sphereClassComp F (linearSphereClass K)) := by
    refine HasLocalClass.comp (hK ▸ hcls) (hasLocalClass_linear K z) K.continuous.continuousAt
      ?_ ?_
    · rw [hK]
      exact (hU.eventually_mem hvU).mono fun y hy => hUc.continuousAt (hU.mem_nhds hy)
    · rw [hK]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hvU), self_mem_nhdsWithin]
        with y hy hne h using hne (hUi hy hvU h)
  refine (hcomp.of_homotopic ?_).congr ?_
  · refine (sphereClassComp_homotopic hFL (.refl _)).trans
      ((sphereClassComp_linearSphereClass L K).trans ?_)
    rw [hLS c]
  · filter_upwards [((isOpen_ball (x := z₀) (ε := r)).preimage L.symm.continuous).mem_nhds
      (show z ∈ L.symm ⁻¹' ball z₀ r from hv)] with w hw
    show a (ψ (signLin c (L.symm w))) = a (P.base (e₀.symm (L.symm w)))
    rw [hbase _ hw]
    simp only [ψ, quad_signLin]

variable (P)

/-- The colour cover of a manifold is second countable. -/
private theorem secondCountableTopology_cover [SecondCountableTopology N] :
    SecondCountableTopology P.Cover := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  choose φ hφ hx using fun x : N => P.exists_isColourChart x
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => (φ x).source)
    fun x => (φ x).open_source
  have : Countable T := hT.to_subtype
  have : ∀ i : T, SecondCountableTopology (liftChart (hφ i)).source :=
    fun i => (liftChart (hφ i)).toHomeomorphSourceTarget.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : T => (liftChart (hφ i)).source) (fun i => (liftChart (hφ i)).open_source)
    (eq_univ_of_forall fun q => ?_)
  obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (hTu.symm.subset (mem_iUnion.2 ⟨P.base q, hx _⟩))
  exact mem_iUnion.2 ⟨⟨i, hi⟩, hqi⟩

/-- **The colour cover of an orientable manifold is orientable.** -/
theorem isOrientableManifold_cover (hN : IsOrientableManifold 3 N) :
    IsOrientableManifold 3 P.Cover := by
  obtain ⟨hM, A, hcov, hA⟩ := hN
  have := hM.t2Space
  have := hM.secondCountable
  exact ⟨⟨inferInstance, P.secondCountableTopology_cover, P.exists_halfSpace_chart_cover⟩,
    {e | IsSignedChart P A e},
    fun q hq => exists_isSignedChart hcov hA hq,
    fun e he e' he' q hq => isOrientationPreservingAt_change hcov he he' hq.1 hq.2⟩

end Manifold3.ColourPattern

end
