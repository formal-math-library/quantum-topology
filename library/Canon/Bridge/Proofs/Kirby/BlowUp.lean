import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Kirby.Moves
import Canon.Lemmas.Kirby.FlatDisc
import Canon.Lemmas.Kirby.SplitUnknotSphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DiscBlowDown

/-!
# The first Kirby move in the two parts of the library

A component of framing `±1` that bounds a disc missing the others is brought into space by a
rotation of the sphere and from there to the horizontal unit circle by the disc theorem; so an
insertion of a split unknot is a blow-up of framed links of period one. Conversely the horizontal
unit circle, run through as the boundary of the flat disc, is a split unknot, and the blow-up is
an insertion between framed links of space.

## Main results

* `Kirby.IsBlowUp.isBlowUp_ofPeriodOne`, `Kirby.IsStabilization.isKirbyEquivalent`: towards
  framed links of period one.
* `Kirby.eqvGen_isMove_of_isBlowUp`: from them, by links of space.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Metric Real

namespace Canon.SpatialFramedLink

/-- Some components of a framed link, with their framings, form a framed link, in which they keep
their framing numbers. -/
theorem exists_embedding_components (F : SpatialFramedLink) {p : ℕ}
    (f : Fin p ↪ Fin F.numComponents) :
    ∃ (A : SpatialFramedLink) (a : Fin p ≃ Fin A.numComponents), ∀ i,
      A.curve (a i) = F.curve (f i) ∧ A.framing (a i) = F.framing (f i) ∧
        A.framingNumber (a i) = F.framingNumber (f i) := by
  refine ⟨⟨{ numComponents := p
             curve := fun i => F.curve (f i)
             smooth := fun i => F.smooth (f i)
             periodic := fun i => F.periodic (f i)
             deriv_ne_zero := fun i => F.deriv_ne_zero (f i)
             eq_imp := fun i j s t h => ?_ },
      fun i => F.framing (f i), fun i => F.isFraming (f i)⟩, Equiv.refl _,
    fun i => ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨hij, hk⟩ := F.eq_imp (f i) (f j) s t h
  exact ⟨f.injective hij, hk⟩

/-- A component of a framed link can be run through by any embedded parametrisation of its set of
points, up to unoriented isotopy and with the framing numbers kept. -/
theorem exists_isIsotopicUnoriented_curve (F : SpatialFramedLink) (k : Fin F.numComponents)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hs : ContDiff ℝ ∞ γ) (hp : Periodic γ 1)
    (hd : ∀ t, deriv γ t ≠ 0) (hi : ∀ s t, γ s = γ t → ∃ j : ℤ, t = s + j)
    (hr : range γ = range (F.curve k)) :
    ∃ (G : SpatialFramedLink) (e : Fin F.numComponents ≃ Fin G.numComponents),
      F.IsIsotopicUnoriented G ∧ G.curve (e k) = γ ∧ (∀ i, i ≠ k → G.curve (e i) = F.curve i) ∧
        ∀ i, G.framingNumber (e i) = F.framingNumber i := by
  obtain ⟨b, g, hg⟩ := exists_circleReparam (F.smooth k) hs (F.periodic k) hp (F.deriv_ne_zero k)
    hd (fun s t h => (F.eq_imp k k s t h).2) hi hr.symm.subset
  have hmem : ∀ t i u, i ≠ k → γ t ≠ F.curve i u := fun t i u hik h => by
    obtain ⟨s, hs'⟩ : γ t ∈ range (F.curve k) := hr ▸ mem_range_self t
    exact hik (F.eq_imp i k u s (h.symm.trans hs'.symm)).1
  let c : Fin F.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i => if i = k then γ else F.curve i
  let M : Link :=
    { numComponents := F.numComponents
      curve := c
      smooth := fun i => by
        by_cases h : i = k
        · simpa [c, h] using hs
        · simpa [c, h] using F.smooth i
      periodic := fun i => by
        by_cases h : i = k
        · simpa [c, h] using hp
        · simpa [c, h] using F.periodic i
      deriv_ne_zero := fun i t => by
        by_cases h : i = k
        · simpa [c, h] using hd t
        · simpa [c, h] using F.deriv_ne_zero i t
      eq_imp := fun i j s t hst => by
        by_cases h : i = k <;> by_cases h' : j = k <;> simp [c, h, h'] at hst
        · subst h h'
          exact ⟨rfl, hi s t hst⟩
        · exact absurd hst (hmem s j t h')
        · exact absurd hst.symm (hmem t i s h)
        · exact F.eq_imp i j s t hst }
  obtain ⟨v, hv, hn⟩ := exists_framingNumber_eq_apply M fun i => F.framingNumber i
  let r : Fin F.numComponents → Bool := fun i => decide (i = k) && b
  refine ⟨⟨M, v, hv⟩, Equiv.refl _, ⟨r, Equiv.refl _, ?_⟩, if_pos rfl, fun i hik => if_neg hik,
    hn⟩
  refine isIsotopicVia_of_framingNumber_eq (F := F.reverseComponents r) (G := ⟨M, v, hv⟩)
    (Equiv.refl _)
    AmbientIsotopy.refl
    (fun i : Fin F.numComponents => if i = k then g else CircleReparam.id) ?_ ?_
  · show ∀ (i : Fin F.numComponents) (t : ℝ), (if r i then F.curve i (-t) else F.curve i t) =
      c i ((if i = k then g else CircleReparam.id).toFun t)
    intro i t
    by_cases h : i = k
    · subst h
      have := hg t
      cases b <;> simpa [c, r] using this
    · simp [c, r, h, CircleReparam.id]
  · intro i
    exact (hn i).trans (F.framingNumber_reverseComponents r i).symm

end Canon.SpatialFramedLink

namespace Kirby

variable {m n : ℕ}

/-- The components other than the inserted one, and that one, number the components of the new
link. -/
theorem exists_optionEquiv_of_range_eq {k : Fin n} {ι : Fin m ↪ Fin n} (hι : range ι = {k}ᶜ) :
    ∃ e : Option (Fin m) ≃ Fin n, e none = k ∧ ∀ i, e (some i) = ι i := by
  have hne : ∀ i, ι i ≠ k := fun i => by
    have := mem_range_self (f := ι) i
    rwa [hι] at this
  refine ⟨Equiv.ofBijective (fun o => o.elim k ι) ⟨?_, fun x => ?_⟩, rfl, fun i => rfl⟩
  · intro o o' h
    cases o <;> cases o' <;> simp at h
    · rfl
    · exact absurd h.symm (hne _)
    · exact absurd h (hne _)
    · rw [h]
  · rcases eq_or_ne x k with rfl | hx
    · exact ⟨none, rfl⟩
    · obtain ⟨i, rfl⟩ : x ∈ range ι := hι ▸ hx
      exact ⟨some i, rfl⟩

section ToPeriodOne

variable {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F G : Canon.SpatialFramedLink} {a : Fin m ≃ Fin F.numComponents}
  {b : Fin n ≃ Fin G.numComponents}

/-- The insertion of a split unknot with framing `±1` is a blow-up of the framed links of period
one that represent the two links. -/
theorem IsBlowUp.isBlowUp_ofPeriodOne (h : IsBlowUp L L')
    (hL : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere)
    (hL' : L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne G b).toSphere) : F.IsBlowUp G := by
  obtain ⟨k, ι, hι, hsub, hfr, hk, d, hd, hinj, himm, hb, hmiss⟩ := h
  obtain ⟨K, R, hK, hiso⟩ := L'.toLink.exists_rotate_eq_toSphere
  -- the disc, rotated with the link, is a disc in space
  obtain ⟨D, hD, hDinj, hDimm, hDb, hDmiss⟩ : IsSplitUnknot K k := by
    refine (isSplitUnknot_toSphere_iff K k).1 ?_
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      Manifold.fact_finrank_euclideanSpace_succ 3
    have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv R) :=
      (Manifold.contMDiff_sphereEquiv (n := 3) R).of_le le_top
    refine ⟨Manifold.sphereEquiv R ∘ d, hs.comp hd,
      (Manifold.sphereEquiv R).injective.comp_injOn hinj, fun w hw => ?_, fun t => ?_, ?_⟩
    · rw [mfderiv_comp w (hs.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))]
      exact (Knot.Link.injective_mfderiv_sphereEquiv (n := 3) R (d w)).comp (himm w hw)
    · rw [← hK, Function.comp_apply, hb t]
      rfl
    · rintro j hj t ⟨w, hw, hwt⟩
      rw [← hK] at hwt
      exact hmiss j hj t ⟨w, hw, (Manifold.sphereEquiv R).injective hwt⟩
  obtain ⟨G', e, he⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne ⟨K, L'.framing⟩
  have heK : ∀ i t, K i t = G'.curve (e i) ((2 * π)⁻¹ * t) := fun i t => by
    rw [← show (Knot.IntFramedLink.ofPeriodOne G' e).toLink = K from congrArg (·.toLink) he]
    rfl
  have hef : ∀ i, G'.framingNumber (e i) = L'.framing i := fun i =>
    congrFun (congrArg (·.framing) he) i
  -- the new link is represented by `G'`
  have hG : G.IsIsotopicUnoriented G' := by
    refine (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere b e).2
      (hL'.symm.trans ?_)
    rw [he]
    exact Knot.IntFramedLink.isotopicB_of_toLink (hiso.trans (Knot.Link.IsotopicB.of_eq hK))
      fun _ => rfl
  -- the old link is represented by the other components of `G'`
  obtain ⟨A, a', ha'⟩ := G'.exists_embedding_components (ι.trans e.toEmbedding)
  have hA : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a').toSphere := by
    refine Knot.IntFramedLink.isotopicB_of_toLink ?_ fun i => ?_
    · refine (Knot.Link.IsotopicB.of_eq hsub.symm).trans ((hiso.sublink ι).trans
        (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => ?_)))
      rw [hK]
      show Knot.stereoInv (K (ι i) t) = Knot.stereoInv (A.curve (a' i) ((2 * π)⁻¹ * t))
      rw [heK, (ha' i).1]
      rfl
    · show A.framingNumber (a' i) = L.framing i
      rw [(ha' i).2.2, ← hfr i]
      exact hef (ι i)
  have hF : F.IsIsotopicUnoriented A :=
    (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere a a').2 (hL.symm.trans hA)
  obtain ⟨ec, hec, hec'⟩ := exists_optionEquiv_of_range_eq hι
  let ε : Option (Fin A.numComponents) ≃ Fin G'.numComponents :=
    ((Equiv.optionCongr a'.symm).trans ec).trans e
  have hεn : ε none = e k := congrArg e hec
  have hεs : ∀ i, ε (some (a' i)) = e (ι i) := fun i => congrArg e
    ((congrArg (fun j => ec (some j)) (a'.symm_apply_apply i)).trans (hec' i))
  obtain ⟨A₀, B₀, h₁, h₂, h₃⟩ :=
    Canon.SpatialFramedLink.isBlowUp_of_disc (A := A) (B := G') ε
      (fun j => by
        obtain ⟨i, rfl⟩ := a'.surjective j
        rw [hεs]
        exact ⟨(ha' i).1.symm, (ha' i).2.1.symm⟩)
      (contMDiff_iff_contDiff.1 hD)
      (fun z hz => by
        rw [← mfderiv_eq_fderiv]
        exact hDimm z (mem_closedBall_zero_iff.2 hz))
      hDinj
      (by
        rw [hεn]
        ext x
        constructor
        · rintro ⟨t, rfl⟩
          refine ⟨Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I), ?_, ?_⟩
          · exact mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _)
          · rw [hDb, heK, inv_mul_cancel_left₀ (by positivity)]
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).1 (mem_sphere_zero_iff_norm.1 hz)
          exact ⟨_, ((hDb θ).trans (heK k θ)).symm⟩)
      (fun z hz j t => by
        obtain ⟨i, rfl⟩ := a'.surjective j
        intro h
        have hne : ι i ≠ k := fun h' => by
          have := mem_range_self (f := ι) i
          rw [hι] at this
          exact this h'
        refine hDmiss (ι i) hne (2 * π * t) ⟨z, mem_closedBall_zero_iff.2 hz, ?_⟩
        rw [← h, (ha' i).1, heK, inv_mul_cancel_left₀ (by positivity)]
        rfl)
      (by rw [hεn, hef]; exact hk)
  exact ⟨A₀, B₀, hF.trans h₁, h₂, h₃.trans hG.symm⟩

/-- The first Kirby move keeps the Kirby class of the framed links of period one that represent
the links. -/
theorem IsStabilization.isKirbyEquivalent (h : IsStabilization L L')
    (hL : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere)
    (hL' : L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne G b).toSphere) :
    F.IsKirbyEquivalent G :=
  .rel _ _ (.inr (h.elim (fun h => .inl (h.isBlowUp_ofPeriodOne hL hL'))
    fun h => .inr (.inl (h.isBlowUp_ofPeriodOne hL' hL))))

end ToPeriodOne

/-- A blow-up of framed links of period one is made of isotopies in space and one insertion of a
split unknot between links of space. -/
theorem eqvGen_isMove_of_isBlowUp {F G : Canon.SpatialFramedLink} (h : F.IsBlowUp G)
    (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents) :
    Relation.EqvGen (fun x y : Σ k, Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k =>
        x.2.IsotopicB y.2 ∨ IsMove x.2.toSphere y.2.toSphere)
      ⟨m, Knot.IntFramedLink.ofPeriodOne F a⟩ ⟨n, Knot.IntFramedLink.ofPeriodOne G b⟩ := by
  obtain ⟨A, B, hA, ⟨e, hrange, hf, hkeep⟩, hB⟩ := h
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[cos (2 * π * t), sin (2 * π * t), 0]
  have hγ : ∀ θ, γ ((2 * π)⁻¹ * θ) = !₂[cos θ, sin θ, 0] := fun θ => by
    simp only [γ, mul_inv_cancel_left₀ (by positivity : (2 * π) ≠ 0)]
  have hs : ContDiff ℝ ∞ γ := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [γ] <;> fun_prop
  have hp : Periodic γ 1 := fun t => by
    simp only [γ, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  have hd : ∀ t, deriv γ t ≠ 0 := fun t h0 => by
    have hc : ∀ i, HasDerivAt (fun u => γ u i) 0 t := fun i => by
      have h1 := (hs.differentiable (by simp) t).hasDerivAt
      rw [h0] at h1
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        t h1
    have h2 : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have e0 : -sin (2 * π * t) * (2 * π) = 0 := h2.cos.unique (by simpa [γ] using hc 0)
    have e1 : cos (2 * π * t) * (2 * π) = 0 := h2.sin.unique (by simpa [γ] using hc 1)
    have hπ : (2 * π) ≠ 0 := by positivity
    have := sin_sq_add_cos_sq (2 * π * t)
    simp only [mul_eq_zero, neg_eq_zero, hπ, or_false] at e0 e1
    simp [e0, e1] at this
  have hi : ∀ s t, γ s = γ t → ∃ j : ℤ, t = s + j := fun s t hst => by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hst
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hst
    simp [γ] at h0 h1
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj h0.symm h1.symm)
    exact ⟨j, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linear_combination hj)⟩
  have hr : range γ = range (B.curve (e none)) := by
    rw [hrange]
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      simp [Canon.horizontalUnitCircle, γ, cos_sq_add_sin_sq]
    · rintro ⟨h1, h2⟩
      obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff ⟨p 0, p 1⟩).1
        (by rw [Complex.norm_def, Complex.normSq_mk]; simpa [← sq] using h1)
      refine ⟨(2 * π)⁻¹ * θ, ?_⟩
      rw [hγ]
      have hre := congrArg Complex.re hθ
      have him := congrArg Complex.im hθ
      rw [Complex.exp_ofReal_mul_I_re] at hre
      rw [Complex.exp_ofReal_mul_I_im] at him
      ext i
      fin_cases i <;> simp [hre, him, h2]
  obtain ⟨B', eB, hBB', hcirc, hrest, hnum⟩ :=
    B.exists_isIsotopicUnoriented_curve (e none) hs hp hd hi hr
  have hmid : IsBlowUp (Knot.IntFramedLink.ofPeriodOne A (Equiv.refl _))
      (Knot.IntFramedLink.ofPeriodOne B' (Equiv.refl _)) := by
    have hcurve : ∀ i, B'.curve (eB (e (some i))) = A.curve i := fun i =>
      (hrest _ fun h => Option.some_ne_none i (e.injective h)).trans (hkeep i).1
    refine ⟨eB (e none), (Embedding.some.trans e.toEmbedding).trans eB.toEmbedding, ?_,
      Knot.Link.ext fun i t => congrFun (hcurve i) _, fun i => ?_, ?_, flatDisc 0,
      contMDiff_flatDisc 0, (flatDisc_injective 0).injOn,
      fun w _ => mfderiv_flatDisc_injective 0 w, fun t => ?_, fun j hj t => ?_⟩
    · ext x
      obtain ⟨y, rfl⟩ := (e.trans eB).surjective x
      cases y <;> simp
    · show B'.framingNumber (eB (e (some i))) = A.framingNumber i
      rw [hnum]
      have hp : B.pushOff (e (some i)) = A.pushOff i := by
        funext ε t
        rw [Canon.SpatialFramedLink.pushOff, Canon.SpatialFramedLink.pushOff, (hkeep i).1,
          (hkeep i).2.1]
      rw [Canon.SpatialFramedLink.framingNumber, Canon.SpatialFramedLink.framingNumber,
        (hkeep i).1, hp]
    · show B'.framingNumber (eB (e none)) = 1 ∨ B'.framingNumber (eB (e none)) = -1
      rwa [hnum]
    · show _ = B'.curve (eB (e none)) _
      rw [hcirc, hγ, flatDisc_exp, Knot.xyCircle, zero_add]
    · rintro ⟨w, hw, hwt⟩
      obtain ⟨y, rfl⟩ := (e.trans eB).surjective j
      cases y with
      | none => exact hj rfl
      | some i =>
        have h2 : flatDisc 0 w = A.curve i ((2 * π)⁻¹ * t) := hwt.trans (congrFun (hcurve i) _)
        have h3 := (hkeep i).2.2 ((2 * π)⁻¹ * t)
        rw [← h2, flatDisc_apply, zero_add, EuclideanSpace.norm_eq, Fin.sum_univ_three] at h3
        have h4 : √(w.re ^ 2 + w.im ^ 2) ≤ 1 := by
          rw [mem_closedBall_zero_iff, Complex.norm_def, Complex.normSq_apply] at hw
          simpa [← sq] using hw
        simp [sq_abs] at h3
        linarith
  refine .trans _ ⟨_, Knot.IntFramedLink.ofPeriodOne A (Equiv.refl _)⟩ _
    (.rel _ _ (.inl (Knot.IntFramedLink.isotopicB_of_isIsotopicUnoriented hA _ _)))
    (.trans _ ⟨_, Knot.IntFramedLink.ofPeriodOne B' (Equiv.refl _)⟩ _
      (.rel _ _ (.inr (.inl (.inl ((isBlowUp_toSphere_iff _ _).2 hmid)))))
      (.rel _ _ (.inl (Knot.IntFramedLink.isotopicB_of_isIsotopicUnoriented
        (hBB'.symm.trans hB) _ _))))

end Kirby
