/-
Turns read through the automorphism of the triangle that permutes the three corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Flip
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnUnit
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.ModelSign

/-!
# The signs of the turns are one

The automorphism carries a turn to a turn with the limits permuted.  So if the orientations read
through its square differ from the given ones by a sign that does not change when the first or the
middle end is shifted, the two turns have the sign one.

## Main results

* `FarFloer.Signs.IsTurnPhase.rotate`: the turn read through the automorphism.
* `FarFloer.Signs.phasePotential_rotate`, `FarFloer.Signs.changeBorder_rotate`: it commutes with
  the automorphism.
* `FarFloer.Signs.rotatePotential_three`, `FarFloer.Signs.rotate_border_three`: the cube of the
  automorphism changes nothing.
* `FarFloer.Signs.turnSign_eq_one`: the signs of the two turns.
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter SingularInstanton FloerAnalysis.Orientation Complex
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis (cornerCoord cornerDeriv planeMul planeMul_apply)
open FarFloer.ContactIndependence (triangleStrip cornerPoint scaleBy)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {φ : ℝ × ℝ → ℝ} {l m r : ℤ × ℤ}

/-- A whole number is a turn. -/
theorem isTurnPhase_const (n : ℤ) : IsTurnPhase (fun _ => (n : ℝ)) (0, n) (0, n) (0, n) := by
  refine ⟨contDiffOn_const, fun _ _ _ => ⟨n, rfl⟩, ?_, ?_, ?_⟩ <;>
    exact (EndLimit.const (n : ℝ) _).congr_limit fun s _ => by simp

/-- A turn read through the automorphism, with the limits permuted. -/
theorem IsTurnPhase.rotate (h : IsTurnPhase φ l m r) :
    IsTurnPhase (fun p => φ (cornerCoord p)) (-r.1, r.1 + r.2) l (-m.1, m.1 + m.2) := by
  refine ⟨h.contDiffOn.comp FloerAnalysis.contDiffOn_cornerCoord mapsTo_cornerCoord,
    fun p hp he => h.edge _ (mapsTo_cornerCoord hp) ?_, ?_, ?_, ?_⟩
  · exact FloerAnalysis.re_cornerMap_eq_zero_or_one (c := 0)
      (z := equivRealProdCLM.symm p) (by simpa [equivRealProdCLM_symm_apply] using he)
  · obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_left
    refine (h.right.comp_near (η := -1) (σ := -1) he (v := (1, 0))
      (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
      (Φ := cornerCoord) fun p hp ht => by
        obtain ⟨hpt, e⟩ := hΦ p hp (by simpa using ht)
        exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩).congr_limit fun s _ => ?_
    simp
    ring
  · obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_corner
    refine (h.left.comp_near (η := 1) (σ := -1) he (v := (0, Real.log 2 / Real.pi))
      (fun s hs => by simpa using hs) (T₀ := T) (Φ := cornerCoord ∘ cornerPoint) fun q hq ht => by
        obtain ⟨hpt, e⟩ := hΦ q hq (by simpa using ht)
        exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩).congr_limit fun s _ => ?_
    simp
  · obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_right
    refine ((h.corner.comp_near (η := -1) (σ := 1) he (v := (1, -(Real.log 2 / Real.pi)))
      (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
      (Φ := fun p => -p + ((1 : ℝ), -(Real.log 2 / Real.pi)) + e p) fun p hp ht => by
        obtain ⟨-, hs, -, -⟩ := hΦ p hp (by simpa using ht)
        exact ⟨by simp, hs⟩).congr (T₀ := T) fun p hp ht => ?_).congr_limit fun s _ => ?_
    · simp only [Function.comp_apply]
      rw [(hΦ p hp (by simpa using ht)).2.2.2]
    · simp
      ring

/-- The rate of a turn read through the automorphism. -/
theorem phaseRate_comp_cornerCoord (hφ : ContDiffOn ℝ ∞ φ triangleStrip) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) : phaseRate (fun q => φ (cornerCoord q)) p =
      conj (cornerDeriv 0 (equivRealProdCLM.symm p)) * phaseRate φ (cornerCoord p) := by
  have hin : ({0}ᶜ : Set (ℝ × ℝ)) ∈ 𝓝[strip] p :=
    nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hp.2)
  have hd : HasFDerivWithinAt (fun q => φ (cornerCoord q))
      ((fderivWithin ℝ φ strip (cornerCoord p)).comp
        (planeMul (cornerDeriv 0 (equivRealProdCLM.symm p)))) strip p :=
    (hasFDerivWithinAt_inter' hin).1
      (((differentiableWithinAt_of_contDiffOn hφ (mapsTo_cornerCoord hp)).hasFDerivWithinAt).comp p
        ((hasFDerivWithinAt_cornerCoord hp).mono inter_subset_left)
        fun x hx => (mapsTo_cornerCoord ⟨hx.1, hx.2⟩).1)
  set D := fderivWithin ℝ φ strip (cornerCoord p)
  have e : ∀ x y : ℝ, D (x, y) = x * D (1, 0) + y * D (0, 1) := fun x y => by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  simp only [phaseRate, hd.fderivWithin (FloerAnalysis.TR.uniqueDiffOn_strip p hp.1),
    ContinuousLinearMap.comp_apply]
  refine Complex.ext ?_ ?_ <;> simp [planeMul_apply] <;> rw [e]
  ring

/-- **Turning and the automorphism commute.** -/
theorem phasePotential_rotate (hφ : ContDiffOn ℝ ∞ φ triangleStrip) (k : ℤ)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    EqOn (phasePotential (fun q => φ (cornerCoord q)) k (rotatePotential S))
      (rotatePotential (phasePotential φ k S)) triangleStrip := fun p hp => by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [phasePotential_eq (φ := fun q => φ (cornerCoord q))
      (hφ.comp FloerAnalysis.contDiffOn_cornerCoord mapsTo_cornerCoord) k hp,
    rotatePotential, rotatePotential, phasePotential_eq hφ k (mapsTo_cornerCoord hp),
    phaseRate_comp_cornerCoord hφ hp]
  simp only [add_apply, ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, smul_add, mul_smul,
    show ∀ j, (phaseField (fun q => φ (cornerCoord q)) j p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      phaseField φ j (cornerCoord p) from fun j => rfl, phaseField_smul_complex]

/-- A turned border read through the automorphism. -/
theorem changeBorder_rotate (φ : ℝ × ℝ → ℝ) (k : ℤ) {f : StripBorder d}
    (hQ : ∀ i, (fun u => f.Q u i) ∈ ContactIndependence.triangleForms d) :
    changeBorder (phaseField (fun q => φ (cornerCoord q)) k)
        (phaseField (fun q => φ (cornerCoord q)) (-k))
        (f.transport (rotateChange d).out (rotateChange d).back) =
      (changeBorder (phaseField φ k) (phaseField φ (-k)) f).transport (rotateChange d).out
        (rotateChange d).back := by
  obtain ⟨n, n', ψ, Q, M⟩ := f
  refine congrArg₂ (fun a b => (⟨n, n', a, b, M⟩ : StripBorder d)) (funext fun j => funext fun p =>
    ?_) (funext fun u => funext fun i => ?_)
  · show phaseField φ (-k) (cornerCoord p) (rotateTarget d (ψ j) p) =
      rotateTarget d (fieldMul (phaseField φ (-k)) (ψ j)) p
    by_cases hp : p ∈ triangleStrip
    · rw [rotateTarget_apply _ hp, rotateTarget_apply _ hp, phaseField_smul_complex, fieldMul_apply]
    · rw [(rotate_of_notMem _ hp).2, (rotate_of_notMem _ hp).2, map_zero]
  · obtain ⟨x, ℓ, hx, hl⟩ := hQ i
    have hl' : ∀ w, Q w i = ℓ (w x) := congrFun hl
    show Q (rotateSection d (rotateSection d (fieldMul _ u))) i =
      Q (fieldMul (phaseField φ k) (rotateSection d (rotateSection d u))) i
    rw [hl', hl']
    simp [rotateSection_apply _ hx, rotateSection_apply _ (mapsTo_cornerCoord hx), phaseField,
      cornerCoord_iterate_three hx]

/-- The automorphism applied three times changes no potential on the triangle. -/
theorem rotatePotential_three (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    EqOn (rotatePotential (rotatePotential (rotatePotential S))) S triangleStrip := fun p hp => by
  simp only [rotatePotential, ← ContinuousLinearMap.comp_assoc, scaleBy_mulI_comp, ← map_mul,
    cornerCoord_iterate_three hp]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [← mul_assoc, cornerDeriv_mul_three hp, scaleBy_mulI_apply]

/-- The automorphism applied three times changes no admitted border. -/
theorem rotate_border_three {f : StripBorder d}
    (hψ : ∀ j, f.ψ j ∈ ContactIndependence.triangleTargets d)
    (hQ : ∀ i, (fun u => f.Q u i) ∈ ContactIndependence.triangleForms d) :
    ((f.transport (rotateChange d).out (rotateChange d).back).transport (rotateChange d).out
      (rotateChange d).back).transport (rotateChange d).out (rotateChange d).back = f := by
  obtain ⟨n, n', ψ, Q, M⟩ := f
  refine congrArg₂ (fun a b => (⟨n, n', a, b, M⟩ : StripBorder d)) (funext fun j => ?_)
    (funext fun u => funext fun i => ?_)
  · exact rotateTarget_three (hψ j).1
  · obtain ⟨x, ℓ, hx, hl⟩ := hQ i
    have hl' : ∀ w, Q w i = ℓ (w x) := congrFun hl
    show Q (rotateSection d (rotateSection d (rotateSection d (rotateSection d
      (rotateSection d (rotateSection d u)))))) i = Q u i
    rw [hl', hl']
    simp [rotateSection_apply, hx, mapsTo_cornerCoord hx,
      mapsTo_cornerCoord (mapsTo_cornerCoord hx), cornerCoord_iterate_three hx]

/-- A shift of the opposite vector. -/
theorem neg_shiftEnd (k : ℤ) (a : Fin d → ℝ) : -shiftEnd k a = shiftEnd (-k) (-a) := by
  funext i
  simp only [shiftEnd, Pi.neg_apply]
  split <;> push_cast <;> ring

/-- The square of the automorphism on a turn. -/
theorem IsTurnPhase.rotate_two (h : IsTurnPhase φ l m r) :
    IsTurnPhase (fun p => φ (cornerCoord (cornerCoord p))) m
      (-r.1, r.1 + r.2) (-l.1, l.1 + l.2) := by
  convert h.rotate.rotate using 2 <;> simp
  
variable {a b c : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}

/-- A border read through the square of the automorphism frames the rotated potential. -/
theorem isTriangleFraming_rotate_two (hS : IsTrianglePotential a b c S)
    (hf : IsTriangleFraming f S) :
    IsTriangleFraming ((f.transport (rotateChange d).out (rotateChange d).back).transport
      (rotateChange d).out (rotateChange d).back) (rotatePotential (rotatePotential S)) :=
  (rotateChange d).isFraming (rotateChange_intertwines hS.rotate.isTriangleField)
    ((rotateChange d).isFraming (rotateChange_intertwines hS.isTriangleField) hf)

/-- The ends of a potential read through the square of the automorphism. -/
theorem IsTrianglePotential.rotate_two (hS : IsTrianglePotential a b c S) :
    IsTrianglePotential b (-c) (-a) (rotatePotential (rotatePotential S)) := by
  simpa using hS.rotate.rotate

/-- Turning and the square of the automorphism commute. -/
theorem phasePotential_rotate_two (hφ : ContDiffOn ℝ ∞ φ triangleStrip) (k : ℤ)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    EqOn (rotatePotential (rotatePotential (phasePotential φ k S)))
      (phasePotential (fun q => φ (cornerCoord (cornerCoord q))) k
        (rotatePotential (rotatePotential S))) triangleStrip := fun p hp => by
  rw [phasePotential_rotate (φ := fun q => φ (cornerCoord q))
    (hφ.comp FloerAnalysis.contDiffOn_cornerCoord mapsTo_cornerCoord) k (rotatePotential S) hp]
  exact congrArg (ContinuousLinearMap.comp _)
    (phasePotential_rotate hφ k S (mapsTo_cornerCoord hp)).symm

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- **The two turns have the sign one.**  It is enough that the orientations read through the
square of the automorphism are the given ones times a sign that a shift of the first end and a
shift of the middle end do not change. -/
theorem turnSign_eq_one (hsgn : IsTriangleModelSigns sgn)
    {ρ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℤ}
    (hρ : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S →
        sgn b (-c) (-a) (rotatePotential (rotatePotential S))
          ((f.transport (rotateChange d).out (rotateChange d).back).transport (rotateChange d).out
            (rotateChange d).back) = ρ a b c * sgn a b c S f)
    (hfirst : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      ρ (shiftEnd 1 a) b c = ρ a b c)
    (hmiddle : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      ρ a (shiftEnd 1 b) c = ρ a b c)
    {ηs ηm ηn : ℤ} (hs : IsTurnSign sgn sidePhase 1 0 1 ηs)
    (hm : IsTurnSign sgn middlePhase 0 1 1 ηm)
    (hn : IsTurnSign sgn (fun p => -middlePhase p) 0 (-1) (-1) ηn) :
    ηs = 1 ∧ ηm = 1 := by
  have hval : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → ρ a b c = 1 ∨ ρ a b c = -1 := by
    intro a b c ha hb hc
    obtain ⟨R, S, hS, -⟩ := exists_static_trianglePotential a b c
    obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
    have e := hρ a b c ha hb hc S f hS hf
    rcases (hsgn b (-c) (-a) hb (isGeneric_neg hc) (isGeneric_neg ha)).eq_one_or _ _ hS.rotate_two
      (isTriangleFraming_rotate_two hS hf) with h | h <;>
    rcases (hsgn a b c ha hb hc).eq_one_or _ _ hS hf with h' | h' <;> rw [h, h'] at e <;> omega
  have hstep : ∀ {φ : ℝ × ℝ → ℝ} {l m r : ℤ × ℤ} {η η' : ℤ}, IsTurnPhase φ l m r →
      IsTurnSign sgn φ l.1 m.1 r.1 η →
      IsTurnSign sgn (fun q => φ (cornerCoord (cornerCoord q))) m.1 (-r.1) (-l.1) η' →
      ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
        ρ (shiftEnd l.1 a) (shiftEnd m.1 b) (shiftEnd r.1 c) * η = η' * ρ a b c := by
    intro φ l m r η η' hφ h h' a b c ha hb hc
    obtain ⟨R, S, hS, -⟩ := exists_static_trianglePotential a b c
    obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
    have hP := hφ.isTrianglePotential (k := 1) hS
    simp only [one_mul] at hP
    have hF : IsTriangleFraming (changeBorder (phaseField φ 1) (phaseField φ (-1)) f)
        (phasePotential φ 1 S) := (hφ.change 1).isFraming (hφ.intertwines hS ha hb hc) hf
    have hS₂ := hS.rotate_two
    have hf₂ := isTriangleFraming_rotate_two hS hf
    have hP₂ := hP.rotate_two
    have e := hρ _ _ _ (ha.shiftEnd _) (hb.shiftEnd _) (hc.shiftEnd _) _ _ hP hF
    have eb : ((changeBorder (phaseField φ 1) (phaseField φ (-1)) f).transport (rotateChange d).out
          (rotateChange d).back).transport (rotateChange d).out (rotateChange d).back =
        changeBorder (phaseField (fun q => φ (cornerCoord (cornerCoord q))) 1)
          (phaseField (fun q => φ (cornerCoord (cornerCoord q))) (-1))
          ((f.transport (rotateChange d).out (rotateChange d).back).transport (rotateChange d).out
            (rotateChange d).back) := by
      rw [← changeBorder_rotate φ 1 hf.2.1,
        ← changeBorder_rotate (fun q => φ (cornerCoord q)) 1
          ((rotateChange d).isFraming (rotateChange_intertwines hS.isTriangleField) hf).2.1]
    rw [h a b c ha hb hc S f hS hf, eb,
      ← (hsgn _ _ _ (hb.shiftEnd _) (isGeneric_neg (hc.shiftEnd _))
        (isGeneric_neg (ha.shiftEnd _))).congr (hb.shiftEnd _) (isGeneric_neg (hc.shiftEnd _))
          (isGeneric_neg (ha.shiftEnd _)) hP₂
          (fun p hp => (phasePotential_rotate_two hφ.contDiffOn 1 S hp).symm)
          (eb ▸ isTriangleFraming_rotate_two hP hF)] at e
    simp only [neg_shiftEnd] at e
    rw [h' _ _ _ hb (isGeneric_neg hc) (isGeneric_neg ha) _ _ hS₂ hf₂,
      hρ a b c ha hb hc S f hS hf] at e
    rcases (hsgn a b c ha hb hc).eq_one_or _ _ hS hf with h₀ | h₀ <;> rw [h₀] at e <;> linarith
  have hms := hm.neg hn isTurnPhase_middlePhase rfl rfl rfl hsgn
  rw [hms] at hn
  have hside₂ : IsTurnSign sgn (fun q => sidePhase (cornerCoord (cornerCoord q))) 0 (-1) (-1) ηm :=
    hn.of_limits (l := (0, 0)) (m := (-1, 1)) (r := (-1, 1))
      (by simpa using isTurnPhase_middlePhase.combination isTurnPhase_middlePhase (-1) 0)
      (by simpa using isTurnPhase_sidePhase.rotate_two) rfl rfl rfl hsgn
  have hneg : IsTurnPhase (fun p => -middlePhase p) (0, 0) (-1, 1) (-1, 1) := by
    simpa using isTurnPhase_middlePhase.combination isTurnPhase_middlePhase (-1) 0
  have hsum := (hs.add hn isTurnPhase_sidePhase hneg rfl rfl rfl rfl rfl rfl hsgn).add_int (-1)
  have hmiddle₂ : IsTurnSign sgn (fun q => middlePhase (cornerCoord (cornerCoord q)))
      1 (-1) 0 (ηm * ηs) := by
    refine IsTurnSign.of_limits (l := (1, -1)) (m := (-1, 0)) (r := (0, 0)) (by simpa using hsum) ?_
      (by simpa using isTurnPhase_middlePhase.rotate_two) rfl rfl rfl hsgn
    have h₀ := isTurnPhase_sidePhase.combination hneg 1 1
    have h₁ := h₀.combination (isTurnPhase_const (-1)) 1 1
    simpa [sub_eq_add_neg] using h₁
  have hshift : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      ρ a b (shiftEnd 1 c) = ηs * ρ a b c ∧ ρ a b (shiftEnd 1 c) * ηs = ηm * ρ a b c := by
    intro a b c ha hb hc
    have e₁ := hstep isTurnPhase_sidePhase hs (by simpa using hside₂) a b c ha hb hc
    have e₂ := hstep isTurnPhase_middlePhase hm (by simpa using hmiddle₂) a b c ha hb hc
    simp only [shiftEnd_zero] at e₁ e₂
    rw [hfirst a b _ ha hb (hc.shiftEnd 1)] at e₁
    rw [hmiddle a b _ ha hb (hc.shiftEnd 1)] at e₂
    refine ⟨mul_right_cancel₀ (b := ηm) ?_ (by rw [e₂]; ring), e₁⟩
    rcases hm.eq_one_or isTurnPhase_middlePhase rfl rfl rfl hsgn with h | h <;> omega
  have hthree : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      ρ a b c * ρ b (-c) (-a) * ρ (-c) a (-b) = 1 := by
    intro a b c ha hb hc
    obtain ⟨R, S, hS, -⟩ := exists_static_trianglePotential a b c
    obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
    have hf₂ := isTriangleFraming_rotate_two hS hf
    have hf₄ := isTriangleFraming_rotate_two hS.rotate_two hf₂
    have e₁ := hρ a b c ha hb hc S f hS hf
    have e₂ := hρ _ _ _ hb (isGeneric_neg hc) (isGeneric_neg ha) _ _ hS.rotate_two hf₂
    simp only [neg_neg] at e₂
    have hS₄ : IsTrianglePotential (-c) a (-b)
        (rotatePotential (rotatePotential (rotatePotential (rotatePotential S)))) := by
      simpa using hS.rotate_two.rotate_two
    have e₃ := hρ _ _ _ (isGeneric_neg hc) ha (isGeneric_neg hb) _ _ hS₄ hf₄
    simp only [neg_neg] at e₃
    have h3 := (rotateChange d).isFraming (rotateChange_intertwines hS.rotate_two.isTriangleField)
      hf₂
    rw [e₂, e₁, rotate_border_three h3.1 h3.2.1, rotate_border_three hf.1 hf.2.1,
      (hsgn a b c ha hb hc).congr ha hb hc hS (S' := rotatePotential (rotatePotential
        (rotatePotential (rotatePotential (rotatePotential (rotatePotential S))))))
        ((rotatePotential_three _).trans (rotatePotential_three S)) hf] at e₃
    rcases (hsgn a b c ha hb hc).eq_one_or _ _ hS hf with h₀ | h₀ <;> rw [h₀] at e₃ <;> linarith
  obtain ⟨R, S, hS, -⟩ :=
    exists_static_trianglePotential (fun _ : Fin d => Real.pi / 2) (fun _ => Real.pi / 2)
      fun _ => Real.pi / 2
  have ho := isGeneric_halfPi (d := d)
  generalize (fun _ : Fin d => Real.pi / 2) = o at ho
  have hno := isGeneric_neg ho
  obtain ⟨e₁, e₂⟩ := hshift o o o ho ho ho
  have p₀ := hthree o o o ho ho ho
  have p₁ := hthree o o (shiftEnd 1 o) ho ho (ho.shiftEnd 1)
  have k₁ : ρ o (-shiftEnd 1 o) (-o) = ρ o (-o) (-o) := by
    rw [neg_shiftEnd]
    have := hmiddle o _ (-o) ho (hno.shiftEnd (-1)) hno
    rwa [shiftEnd_add, add_neg_cancel, shiftEnd_zero, eq_comm] at this
  have k₂ : ρ (-shiftEnd 1 o) o (-o) = ρ (-o) o (-o) := by
    rw [neg_shiftEnd]
    have := hfirst _ o (-o) (hno.shiftEnd (-1)) ho hno
    rwa [shiftEnd_add, add_neg_cancel, shiftEnd_zero, eq_comm] at this
  rw [k₁, k₂] at p₁
  rcases hval o o o ho ho ho with v | v <;> rcases hval o (-o) (-o) ho hno hno with w | w <;>
    rcases hval (-o) o (-o) hno ho hno with u | u <;>
    rcases hs.eq_one_or isTurnPhase_sidePhase rfl rfl rfl hsgn with rfl | rfl <;>
    rw [v, w, u] at p₀ <;> rw [e₁, v, w, u] at p₁ <;> rw [e₁, v] at e₂ <;> omega

end FarFloer.Signs
