/-
Reversed strands of the cables of a tube with turned discs.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.PlacedDots
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Turned

/-!
# Flips of the cables of a turned tube

In a model tube of a winding link the vector `I` of the discs is vertical.  When the discs of a
component are turned about a parallel by an angle between `0` and `π`, it is joined to the vertical
vector by segments transverse to the parallels.  So the isomorphism that reverses strands of a cable
of the turned tube keeps the dots on the strands.

## Main results

* `StatementNotions.segment_ne_of_turned`, `StatementNotions.LikePair.IsTurned.segment_ne`: the segments
  are transverse.
* `StatementNotions.exists_cableFlip`: the isomorphism, the dots and the saddles.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Module
open Lasagna

noncomputable section

namespace StatementNotions

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- The coordinates of a tube of space are smooth, with injective derivative. -/
theorem contDiff_tube {L : Knot.Link (𝓡 3) E3 m} (T : Knot.Tube L) (i : Fin m) :
    ContDiff ℝ ∞ (T i) := by
  have h := T.contMDiff i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiff

/-- The derivative of the coordinates of a tube of space is injective. -/
theorem injective_fderiv_tube {L : Knot.Link (𝓡 3) E3 m} (T : Knot.Tube L) (i : Fin m)
    (p : ℝ × ℂ) : Injective (fderiv ℝ (T i) p) := by
  have h := T.mfderiv_injective i p
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] at h
  exact h

/-- **The vector `I` of the discs of a model tube** is vertical and points upwards. -/
theorem exists_fderiv_modelTube {W : CableBraid.Winding m} {ε : ℝ} (hε : ε ≠ 0)
    {L : Knot.Link (𝓡 3) E3 m} {T : Knot.Tube L} (hT : ∀ i p, T i p = W.tubePoint ε i p)
    (i : Fin m) (p : ℝ × ℂ) : ∃ κ > (0 : ℝ), fderiv ℝ (T i) p (0, Complex.I) =
      κ • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3) := by
  obtain ⟨t, z⟩ := p
  have hγ : HasDerivAt (fun y : ℝ => ((t, z + y * Complex.I) : ℝ × ℂ)) (0, Complex.I) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add z
  have h₁ : HasDerivAt (fun y : ℝ => T i (t, z + y * Complex.I))
      (fderiv ℝ (T i) (t, z) (0, Complex.I)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ hγ
    simpa using ((contDiff_tube T i).differentiable (by simp) (t, z)).hasFDerivAt
  have e : (fun y : ℝ => T i (t, z + y * Complex.I)) = fun y : ℝ =>
      W.tubePoint ε i (t, ⟨z.re, 0⟩) +
        (ε * Real.arctan ((z.im + y) / ε)) • EuclideanSpace.single 2 1 := by
    funext y
    rw [hT]
    ext j
    fin_cases j <;>
      simp [CableBraid.Winding.tubePoint, CableBraid.Winding.tubeOffset, Braid.ClosedBraid.cyl]
  have h₂ : HasDerivAt (fun y : ℝ => ε * Real.arctan ((z.im + y) / ε))
      (1 / (1 + (z.im / ε) ^ 2)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_add z.im).div_const ε).arctan.const_mul ε
    refine h.congr_deriv ?_
    simp
    field_simp
  refine ⟨1 / (1 + (z.im / ε) ^ 2), by positivity, h₁.unique ?_⟩
  rw [e]
  exact (h₂.smul_const _).const_add _

/-- **Turned discs.**  In a tube whose discs are turned by an angle between `0` and `π` in one solid
torus of a model tube, segments transverse to the parallels join the vector `I` of the discs to the
vertical vector. -/
theorem segment_ne_of_turned {W : CableBraid.Winding m} {ε : ℝ} (hε : ε ≠ 0)
    {L L' : Knot.Link (𝓡 3) E3 m} {T₀ : Knot.Tube L} (hT₀ : ∀ i p, T₀ i p = W.tubePoint ε i p)
    {T : Knot.Tube L'} {j : Fin m} {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hsin : ∀ t, 0 < Real.sin (β t)) {c₀ : ℂ}
    (hj : ∀ t z, ‖z‖ ≤ 1 →
      T j (t, z) = T₀ j (t, c₀ + Complex.exp (β t * Complex.I) * (z - c₀)))
    (hi : ∀ i ≠ j, ∀ p, T i p = T₀ i p) (i : Fin m) (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    (1 - s) • fderiv ℝ (T i) (t, z) (0, Complex.I) +
      s • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3) ≠ c • fderiv ℝ (T i) (t, z) (1, 0) := by
  -- the turn
  obtain ⟨G, u, hu, hG, hGI, hG1, he⟩ : ∃ (G : ℝ × ℂ → ℝ × ℂ) (u : ℂ), u ∈ Complex.slitPlane ∧
      DifferentiableAt ℝ G (t, z) ∧ fderiv ℝ G (t, z) (0, Complex.I) = (0, u * Complex.I) ∧
      (fderiv ℝ G (t, z) (1, 0)).1 = 1 ∧ T i =ᶠ[𝓝 (t, z)] T₀ i ∘ G := by
    rcases eq_or_ne i j with rfl | hij
    · let G : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, c₀ + Complex.exp (β p.1 * Complex.I) * (p.2 - c₀))
      have hG : DifferentiableAt ℝ G (t, z) := by
        refine ContDiff.differentiable (n := ∞) ?_ (by simp) _
        exact contDiff_fst.prodMk (contDiff_const.add (((Complex.ofRealCLM.contDiff.comp
          (hβ.comp contDiff_fst)).mul contDiff_const).cexp.mul (contDiff_snd.sub contDiff_const)))
      refine ⟨G, Complex.exp (β t * Complex.I), Complex.mem_slitPlane_iff.2 (.inr ?_), hG, ?_, ?_,
        ?_⟩
      · rw [Complex.exp_ofReal_mul_I_im]
        exact (hsin t).ne'
      · have hγ : HasDerivAt (fun y : ℝ => ((t, z + y * Complex.I) : ℝ × ℂ)) (0, Complex.I) 0 := by
          refine (hasDerivAt_const _ _).prodMk ?_
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add z
        have h₁ : HasDerivAt (fun y : ℝ => G (t, z + y * Complex.I))
            (fderiv ℝ G (t, z) (0, Complex.I)) 0 :=
          HasFDerivAt.comp_hasDerivAt (l := G) (0 : ℝ) (by simpa using hG.hasFDerivAt) hγ
        refine h₁.unique ((hasDerivAt_const _ _).prodMk ?_)
        simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add
          z).sub_const c₀).const_mul (Complex.exp (β t * Complex.I)) |>.const_add c₀
      · have h : (ContinuousLinearMap.fst ℝ ℝ ℂ).comp (fderiv ℝ G (t, z)) =
            ContinuousLinearMap.fst ℝ ℝ ℂ :=
          HasFDerivAt.unique (f := fun p : ℝ × ℂ => p.1) hG.hasFDerivAt.fst hasFDerivAt_fst
        exact congr($h (1, 0))
      · have hn : ∀ᶠ p : ℝ × ℂ in 𝓝 (t, z), ‖p.2‖ < 1 :=
          (continuous_snd.norm.tendsto _).eventually (Iio_mem_nhds hz)
        exact hn.mono fun p hp => hj p.1 p.2 hp.le
    · exact ⟨id, 1, by simp, differentiableAt_id, by simp, by simp,
        .of_eq (funext fun p => hi i hij p)⟩
  have hL : fderiv ℝ (T i) (t, z) = (fderiv ℝ (T₀ i) (G (t, z))).comp (fderiv ℝ G (t, z)) := by
    rw [he.fderiv_eq]
    exact fderiv_comp _ ((contDiff_tube T₀ i).differentiable (by simp) _) hG
  obtain ⟨κ, hκ, hI⟩ := exists_fderiv_modelTube hε hT₀ i (G (t, z))
  intro h
  have hv : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3) =
      fderiv ℝ (T₀ i) (G (t, z)) (κ⁻¹ • (0, Complex.I)) := by
    rw [map_smul, hI, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
  rw [hL, hv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hGI, ← map_smul,
    ← map_smul, ← map_smul, ← map_add] at h
  have h' := injective_fderiv_tube T₀ i _ h
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg Prod.snd h'
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, hG1, smul_eq_mul, mul_zero,
    mul_one, zero_add] at h1 h2
  subst h1
  have h3 : ((1 - s : ℝ) : ℂ) * u + ((s * κ⁻¹ : ℝ) : ℂ) = 0 := by
    refine mul_right_cancel₀ Complex.I_ne_zero ?_
    rw [zero_mul]
    simpa [add_mul, mul_assoc] using h2
  have hr := congrArg Complex.re h3
  have him := congrArg Complex.im h3
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, add_zero] at hr him
  have hsκ : 0 ≤ s * κ⁻¹ := mul_nonneg hs.1 (inv_pos.2 hκ).le
  rcases hs.2.eq_or_lt with rfl | hs1
  · simp [hκ.ne'] at hr
  · have hu1 : u.im = 0 := (mul_eq_zero.1 him).resolve_left (by linarith)
    rcases Complex.mem_slitPlane_iff.1 hu with h0 | h0
    · nlinarith [mul_pos (sub_pos.2 hs1) h0]
    · exact h0 hu1

/-- **Turned cables.**  At the strands of the cables of the tube of a crossed pair of parallels,
transverse segments join the vector `I` of the discs to the vertical vector. -/
theorem LikePair.IsTurned.segment_ne {W : CableBraid.Winding m} {ε b d B : ℝ} (hε : ε ≠ 0)
    (hB : |B| < Real.pi / 4) {L L' : Knot.Link (𝓡 3) E3 m} {T₀ : Knot.Tube L}
    (hT₀ : ∀ i p, T₀ i p = W.tubePoint ε i p) {T : Knot.Tube L'} {j : Fin m}
    (hT : IsTurned W ε j b d B T) {l : (Fin m → ℕ) × (Fin m → ℕ)} (a : Strand l) (t : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    (1 - s) • fderiv ℝ (T a.1) (t, a.point) (0, Complex.I) +
      s • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3) ≠
        c • fderiv ℝ (T a.1) (t, a.point) (1, 0) := by
  refine segment_ne_of_turned hε hT₀ (β := turn b d B)
    (contDiff_const.add (contDiff_const.mul (contDiff_tilt b d))) (fun θ => ?_) (c₀ := 7 / 12)
    (fun θ z hz => (hT.self θ z hz).trans (hT₀ _ _).symm)
    (fun i hi p => (hT.other i hi p).trans (hT₀ _ _).symm) a.1 t a.norm_point_lt hs c
  rw [turn, add_comm, Real.sin_add_pi_div_two]
  have h : |B * tilt b d θ| < Real.pi / 2 := by
    rw [abs_mul]
    nlinarith [abs_tilt_le b d θ, abs_nonneg B, abs_nonneg (tilt b d θ)]
  exact Real.cos_pos_of_mem_Ioo (abs_lt.1 h)

/-- **Transverse framings.**  If segments transverse to the parallels join the vector `I` of the
discs of a tube of space to the vertical vector, they join the framing of a link made of parallels
to that of a vertical mirror. -/
theorem framing_segment_ne {M : Knot.Link (𝓡 3) E3 m} {T : Knot.Tube M} {σ : Type} {cmp : σ → Fin m}
    {place : σ → ℂ} {dir : σ → ℝ} {K K₁ : SphereLink}
    (hK : Shape.IsPlaced T.toSphere K cmp place dir) {n : ℕ} {X : Knot.Link (𝓡 3) E3 n}
    (hK₁ : IsVerticalMirror K₁ X)
    (hT : ∀ b t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
      (1 - s) • fderiv ℝ (T (cmp b)) (t, place b) (0, Complex.I) +
        s • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3) ≠
          c • fderiv ℝ (T (cmp b)) (t, place b) (1, 0))
    {v v' u : TangentBundle (𝓡 3) (sphere (0 : E4) 1)} (hv : v ∈ K.framing) (hv' : v' ∈ K₁.framing)
    (hu : u ∈ K.tangents) (h : v.proj = u.proj) (h' : v'.proj = u.proj) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    (1 - s) • sphereVec v + s • sphereVec v' ≠ c • sphereVec u := by
  rw [hK.framing_eq] at hv
  rw [hK.tangents_eq] at hu
  rw [hK₁.2] at hv'
  obtain ⟨b, t, rfl⟩ := hv
  obtain ⟨b', t', a, -, rfl⟩ := hu
  obtain ⟨i, w, rfl⟩ := hv'
  obtain ⟨e₁, e₂, l, hl⟩ := T.toSphere.injective h
  obtain rfl := hK.place_injective _ _ e₁ e₂
  have ht : t = dir b * t' + l * (2 * Real.pi) := by linarith
  rw [ht, (T.toSphere.periodic_parallelField (place b) Complex.I (cmp b)).int_mul l]
  have hx : X.mirror i w = T (cmp b) (dir b * t', place b) := Knot.stereoInv_injective h'
  -- the three vectors
  have hd : DifferentiableAt ℝ (T (cmp b)) (dir b * t', place b) :=
    (contDiff_tube T (cmp b)).differentiable (by simp) _
  have h₁ : sphereVec (T.toSphere.parallelField (place b) Complex.I (cmp b) (dir b * t')) =
      fderiv ℝ (fun y : E3 => (Knot.stereoInv y : E4)) (T (cmp b) (dir b * t', place b))
        (fderiv ℝ (T (cmp b)) (dir b * t', place b) (0, Complex.I)) := by
    rw [← sphereVec_spaceVec]
    refine congrArg sphereVec ((tangentMap_comp_at _
      (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _)
      ((T.contMDiff (cmp b)).mdifferentiable (by simp) _)).trans ?_)
    have hm : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T (cmp b)) (dir b * t', place b)
        (0, Complex.I) = fderiv ℝ (T (cmp b)) (dir b * t', place b) (0, Complex.I) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      rfl
    exact congrArg (spaceVec _) hm
  have h₂ : sphereVec (⟨T.toSphere (cmp b) (dir b * t', place b), a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s => T.toSphere (cmp b) (dir b * s, place b)) t' (1 : ℝ)⟩ :
        TangentBundle (𝓡 3) (sphere (0 : E4) 1)) =
      (a * dir b) • fderiv ℝ (fun y : E3 => (Knot.stereoInv y : E4))
        (T (cmp b) (dir b * t', place b))
          (fderiv ℝ (T (cmp b)) (dir b * t', place b) (1, 0)) := by
    have hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3)
        (fun s => T.toSphere (cmp b) (dir b * s, place b)) t' :=
      (Knot.Tube.contMDiff_comp_curve (c₁ := fun s => dir b * s) (T.toSphere.contMDiff _)
        (contDiff_const.mul contDiff_id) contDiff_const).mdifferentiable (by simp) _
    refine (GlTwo.mfderiv_coe_apply_mfderiv hf a).trans ?_
    have hline : HasDerivAt (fun s : ℝ => ((dir b * s, place b) : ℝ × ℂ)) (dir b • (1, 0)) t' := by
      have h := ((hasDerivAt_id t').const_mul (dir b)).prodMk (hasDerivAt_const t' (place b))
      simpa using h
    have hc := HasFDerivAt.comp_hasDerivAt t'
      ((Knot.contDiff_coe_stereoInv.differentiable (by simp) _).hasFDerivAt)
      (hd.hasFDerivAt.comp_hasDerivAt t' hline)
    rw [map_smul, map_smul] at hc
    rw [mul_smul]
    exact congrArg (a • ·) hc.deriv
  have h₃ : sphereVec (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
      ⟨X.mirror i w, (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3)⟩) =
      fderiv ℝ (fun y : E3 => (Knot.stereoInv y : E4)) (T (cmp b) (dir b * t', place b))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :=
    (sphereVec_spaceVec _ _).trans (by rw [hx])
  rw [h₁, h₂, h₃, smul_smul]
  intro h
  refine hT b (dir b * t') s hs (c * (a * dir b)) (Knot.fderiv_coe_stereoInv_injective
    (T (cmp b) (dir b * t', place b)) ?_)
  rw [map_add, map_smul, map_smul, map_smul]
  exact h

/-- **Reversed strands of a turned cable.**  Let the cable of a tube of space be a mirror of a drawn
link, and let transverse segments join the vector `I` of the discs to the vertical vector.  There is
an isomorphism to the homology of the cable with some strands reversed that keeps the dots on the
strands, up to signs, and carries the kernel of one shell into the image of another if the flips of
the Khovanov homologies do. -/
theorem exists_cableFlip {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2} (hA : A.IsKhRTwo)
    (so : StateOrders) {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x)
    {M : Knot.Link (𝓡 3) E3 m} {T : Knot.Tube M} {l : (Fin m → ℕ) × (Fin m → ℕ)}
    (hT : ∀ (b : Strand l) (t : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
      (1 - s) • fderiv ℝ (T b.1) (t, b.point) (0, Complex.I) +
        s • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3) ≠
          c • fderiv ℝ (T b.1) (t, b.point) (1, 0))
    {X : DrawnRecord} {a : Fin X.frame.n → Bool} {K' : SphereLink} {dir : Strand l → ℝ}
    (hK : IsFramedMirror (cable T.toSphere l) X.link)
    (hK' : IsFramedMirror K' (X.flipRecord a).link)
    (hP : Shape.IsPlaced T.toSphere K' (fun b : Strand l => b.1) Strand.point dir) :
    ∃ Θ : (⨁ p, A.space (cable T.toSphere l) p) ≃ₗ[k] ⨁ p, A.space K' p,
      (∀ (b : Strand l) (u s : ℝ) (C : Diagram (fun _ : Unit => K') K')
        (F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K'),
        s ∈ Ioo (0 : ℝ) 1 → (∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p) →
        C.surface.carrier = K'.cone s → C.IsDottedOn F →
        (∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (T.toSphere b.1 (u, b.point) : E4)) →
        ∃ σ : k, σ ≠ 0 ∧ ∀ v, Θ (A.strandDot T.toSphere b x v) = σ • A.dotMap F x (Θ v)) ∧
      ∀ (Y Z : DrawnRecord) (J W : SphereLink) (S₁ : Knot.LinkCobordism X.link Y.link)
        (S₂ : Knot.LinkCobordism Z.link (X.flipRecord a).link)
        (E₁ : Diagram (fun _ : Unit => cable T.toSphere l) J) (E₂ : Diagram (fun _ : Unit => W) K'),
        IsFramedMirror J Y.link → IsFramedMirror W Z.link → E₁.IsShellOf S₁ → E₂.IsShellOf S₂ →
        (∀ r r' (hr : X.flipShift a + r = r') (x : khTotal so X.diagram r'),
          (DrawnRecord.khMap so X Y S₁ r').hom x = 0 → ∃ n : ℤ, n ≠ 0 ∧ ∃ z,
            (DrawnRecord.khMap so Z (X.flipRecord a) S₂ r).hom z =
              n • (X.flipIso a so r r' hr).inv.hom x) →
        ∀ v, A.totalMap E₁ v = 0 → Θ v ∈ LinearMap.range (A.totalMap E₂) := by
  obtain ⟨Θ, hΘ, hex⟩ := hA.exists_framedFlips so
  refine ⟨Θ X a _ K' hK hK', fun b u s C F hs hb hc hF h0 => ?_,
    fun Y Z J W S₁ S₂ E₁ E₂ hJ hW hE₁ hE₂ H v hv =>
      hex X Y Z a _ K' J W hK hK' hJ hW S₁ S₂ E₁ E₂ hE₁ hE₂ H v hv⟩
  obtain ⟨K₁, hK₁⟩ := exists_verticalMirror X
  obtain ⟨K₁', hK₁'⟩ := exists_verticalMirror (X.flipRecord a)
  have hP₀ := Shape.isPlaced_cable T.toSphere l
  have hq : T.toSphere b.1 (u, b.point) ∈ (cable T.toSphere l).carrier :=
    hP₀.carrier_eq ▸ ⟨b, u, rfl⟩
  obtain ⟨C₀, F₀, hb₀, hc₀, hF₀, h₀⟩ := exists_dottedCylinder _ hq
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨σ, hσ, h⟩ := flip_dotMap_of_turned hA hx hΘ hK hK' hK₁ hK₁'
    (fun v hv v' hv' u hu h h' s hs c => framing_segment_ne hP₀ hK₁ hT hv hv' hu h h' hs c)
    (fun v hv v' hv' u hu h h' s hs c => framing_segment_ne hP hK₁' hT hv hv' hu h h' hs c)
    hq h2 hs hb₀ hb hc₀ hc hF₀ hF ⟨3 / 4, by norm_num, h₀⟩ h0
  refine ⟨σ, by rcases hσ with rfl | rfl <;> simp, fun v => ?_⟩
  rw [strandDot_eq_dotMap A (hA.ignoresFraming _) b h2 hb₀ hc₀ hF₀ ⟨3 / 4, by norm_num, u, h₀⟩ x]
  exact h v

end StatementNotions

end
