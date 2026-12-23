/-
The controlled ball around two rigid discs spliced with one evaluation each.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitSetting
import Canon.Lemmas.FloerApplications.Signs.SplicedSign

/-!
# The ball of two evaluated discs

Two consecutive discs of one path are pieces in joined chart families, each normalised by the
value of a form at an interior point.  For long necks the two moved evaluations complete the
linearised equation near the spliced section to a bijection with bounded inverse, and their
border has there the product of the signs of the two discs.

## Main definitions

* `FarFloer.Signs.IsEvalPair`: two evaluated pieces.

## Main results

* `FarFloer.Signs.gluedBorder_evalBorder_evalBorder`: the glued border.
* `FarFloer.Signs.norm_le_of_mem_controlledBall`: the bound of the inverse.
* `FarFloer.Signs.IsEvalPair.exists_ball`: the ball.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation
open FloerAnalysis.Orientation (fieldOperator glueJoining gluedBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- Two evaluations glued are the two moved evaluations. -/
theorem gluedBorder_evalBorder_evalBorder (p₁ p₂ : ℝ × ℝ) (ℓ₁ ℓ₂ : (Fin d → ℂ) →L[ℝ] ℝ) (T : ℝ) :
    gluedBorder (evalBorder p₁ ℓ₁) (evalBorder p₂ ℓ₂) T =
      evalPair (p₁.1, p₁.2 - T) ℓ₁ (p₂.1, p₂.2 + T) ℓ₂ := by
  show (⟨0, 2, _, fun u => Fin.append (fun _ : Fin 1 => ℓ₁ (stripShift T u p₁))
    (fun _ : Fin 1 => ℓ₂ (stripShift (-T) u p₂)), _⟩ : StripBorder d) =
      ⟨0, 2, Fin.elim0, fun u => ![ℓ₁ (u (p₁.1, p₁.2 - T)), ℓ₂ (u (p₂.1, p₂.2 + T))], 0⟩
  refine border_ext (funext fun u => funext fun i => ?_)
  fin_cases i <;> simp [Fin.append, Fin.addCases, stripShift]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj}

/-- At an inner point of a controlled ball a vector is at most twice the bound times its image
and functional. -/
theorem norm_le_of_mem_controlledBall {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)}
    {ℓc : TR.StripSections d p →L[ℝ] G} {ξ₀ η : TR.StripSections d p} {δ m M : ℝ}
    (hb : GLUA.IsControlledBall hW.jets c ℓc ξ₀ δ m M) (hη : η ∈ ball ξ₀ δ)
    (w : TR.StripSections d p) :
    ‖w‖ ≤ 2 * M * (‖c.deriv hW.jets (hb.inBall η (ball_subset_closedBall hη)) w‖ + ‖ℓc w‖) := by
  have hl : HasDerivAt (fun t : ℝ => η + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add η
  have hd : HasDerivAt (fun t : ℝ => c.op hW.jets (η + t • w))
      (c.deriv hW.jets (hb.inBall η (ball_subset_closedBall hη)) w) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := c.op hW.jets) (f := fun t : ℝ => η + t • w) (0 : ℝ)
      (by simpa using hb.hasFDerivAt η (ball_subset_closedBall hη)) hl
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖w‖ ≤ 2 * M * (‖slope (fun t : ℝ => c.op hW.jets (η + t • w)) 0 t‖ + ‖ℓc w‖) := by
    filter_upwards [nhdsWithin_le_nhds (hl.continuousAt.eventually_mem
      (isOpen_ball.mem_nhds (show η + (0 : ℝ) • w ∈ ball ξ₀ δ by simpa using hη))),
      self_mem_nhdsWithin] with t ht (htp : 0 < t)
    have h := hb.norm_sub_le _ (ball_subset_closedBall ht) η (ball_subset_closedBall hη)
    rw [add_sub_cancel_left, map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos htp] at h
    rw [slope_def_module, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos htp,
      zero_smul, add_zero]
    refine le_of_mul_le_mul_left (h.trans_eq ?_) htp
    field_simp
  have hs : Tendsto (slope (fun t : ℝ => c.op hW.jets (η + t • w)) 0) (𝓝[>] 0)
      (𝓝 (c.deriv hW.jets (hb.inBall η (ball_subset_closedBall hη)) w)) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hs.norm.add tendsto_const_nhds).const_mul _) hev

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Two consecutive discs of the path `J` as pieces in joined chart families, each normalised by
the value of a form at an interior point. -/
structure IsEvalPair (Tα Tβ : Set X) (x y z : X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W₁ W₂ : Set ((ℝ × ℝ) × X)) (ρ R R' r : ℝ)
    (P₁ P₂ : GLUA.Piece hW) (u₁ u₂ : C(closedBall (0 : ℂ) 1, X)) (p₁ p₂ : ℝ × ℝ)
    (ℓ₁ ℓ₂ : (Fin d → ℂ) →L[ℝ] ℝ) : Prop where
  /-- The chart families are joined. -/
  chart : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R
  /-- The radius of the pieces is inside that of the families. -/
  radius : r < ρ
  /-- The first section is small. -/
  small₁ : ∀ q ∈ HeegaardFloer.strip, ‖CR.rep P₁.sol q‖ ≤ ρ / 4
  /-- The second section is small. -/
  small₂ : ∀ q ∈ HeegaardFloer.strip, ‖CR.rep P₂.sol q‖ ≤ ρ / 4
  /-- The pieces are joined. -/
  joined : GLUA.IsJoined P₁ P₂ R'
  /-- The coefficients of the first piece. -/
  coeff₁ : IsFamilyCoefficients P₁.coeff Φ₁ (fun _ => J) r
  /-- The coefficients of the second piece. -/
  coeff₂ : IsFamilyCoefficients P₂.coeff Φ₂ (fun _ => J) r
  /-- The first section decays. -/
  decay₁ : IsDecayingSection ρ (CR.rep P₁.sol)
  /-- The second section decays. -/
  decay₂ : IsDecayingSection ρ (CR.rep P₂.sol)
  /-- The first disc is a disc from `x` to `y`. -/
  disk₁ : IsWhitneyDisk Tα Tβ x y u₁
  /-- The second disc is a disc from `y` to `z`. -/
  disk₂ : IsWhitneyDisk Tα Tβ y z u₂
  /-- The first piece is the first disc. -/
  map₁ : ∀ q ∈ HeegaardFloer.strip, stripForm u₁ q = Φ₁ (q, CR.rep P₁.sol q)
  /-- The second piece is the second disc. -/
  map₂ : ∀ q ∈ HeegaardFloer.strip, stripForm u₂ q = Φ₂ (q, CR.rep P₂.sol q)
  /-- The first point is interior. -/
  point₁ : p₁ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  /-- The second point is interior. -/
  point₂ : p₂ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  /-- The functional of the first piece is the first value. -/
  functional₁ : ∃ e : (Fin P₁.rank → ℝ) → ℝ, Function.Bijective e ∧ ∀ w,
    e (P₁.functional w) = ℓ₁ (CR.rep w p₁) ∧ ‖P₁.functional w‖ ≤ |ℓ₁ (CR.rep w p₁)|
  /-- The functional of the second piece is the second value. -/
  functional₂ : ∃ e : (Fin P₂.rank → ℝ) → ℝ, Function.Bijective e ∧ ∀ w,
    e (P₂.functional w) = ℓ₂ (CR.rep w p₂) ∧ ‖P₂.functional w‖ ≤ |ℓ₂ (CR.rep w p₂)|

namespace IsEvalPair

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {a a' a'' : ↥(Tα ∩ Tβ)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' r S : ℝ}
  {P₁ P₂ : GLUA.Piece hW} {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)} {p₁ p₂ : ℝ × ℝ}
  {ℓ₁ ℓ₂ : (Fin d → ℂ) →L[ℝ] ℝ}
  {F : Orientation.FramedTori (d := d) Tα Tβ} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {φ₁ : WhitneyClass Tα Tβ (a : X) a'}
  {φ₂ : WhitneyClass Tα Tβ (a' : X) a''} {χ : WhitneyClass Tα Tβ (a : X) a''}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The first point lies in the strip. -/
theorem point₁_mem (h : IsEvalPair Tα Tβ a a' a'' J Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R' r P₁ P₂ u₁ u₂
    p₁ p₂ ℓ₁ ℓ₂) (T : ℝ) : ((p₁.1, p₁.2 + T) : ℝ × ℝ) ∈ HeegaardFloer.strip :=
  ⟨Ioo_subset_Icc_self h.point₁.1, mem_univ _⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The second point lies in the strip. -/
theorem point₂_mem (h : IsEvalPair Tα Tβ a a' a'' J Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R' r P₁ P₂ u₁ u₂
    p₁ p₂ ℓ₁ ℓ₂) (T : ℝ) : ((p₂.1, p₂.2 + T) : ℝ × ℝ) ∈ HeegaardFloer.strip :=
  ⟨Ioo_subset_Icc_self h.point₂.1, mem_univ _⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The spliced functional is the pair of the moved values. -/
theorem norm_splicedFunctional_le
    (h : IsEvalPair Tα Tβ a a' a'' J Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R' r P₁ P₂ u₁ u₂ p₁ p₂ ℓ₁ ℓ₂) :
    ∃ e : (Fin P₁.rank → ℝ) × (Fin P₂.rank → ℝ) → Fin 2 → ℝ, Function.Bijective e ∧ ∀ T w,
      e (GLUA.splicedFunctional P₁ P₂ T w) =
        ![ℓ₁ (CR.rep w (p₁.1, p₁.2 - T)), ℓ₂ (CR.rep w (p₂.1, p₂.2 + T))] ∧
      ‖GLUA.splicedFunctional P₁ P₂ T w‖ ≤
        |ℓ₁ (CR.rep w (p₁.1, p₁.2 - T))| + |ℓ₂ (CR.rep w (p₂.1, p₂.2 + T))| := by
  obtain ⟨e₁, he₁, hl₁⟩ := h.functional₁
  obtain ⟨e₂, he₂, hl₂⟩ := h.functional₂
  have hp₁ : p₁ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self h.point₁.1, mem_univ _⟩
  have hp₂ : p₂ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self h.point₂.1, mem_univ _⟩
  refine ⟨fun z => ![e₁ z.1, e₂ z.2], ⟨fun z z' hz => ?_, fun z => ?_⟩, fun T w => ?_⟩
  · have h0 := congrFun hz 0
    have h1 := congrFun hz 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext (he₁.1 h0) (he₂.1 h1)
  · obtain ⟨z₁, hz₁⟩ := he₁.2 (z 0)
    obtain ⟨z₂, hz₂⟩ := he₂.2 (z 1)
    exact ⟨(z₁, z₂), funext fun i => by fin_cases i <;> simp [hz₁, hz₂]⟩
  obtain ⟨ev₁, hn₁⟩ := hl₁ (hW.shift (-T) w)
  obtain ⟨ev₂, hn₂⟩ := hl₂ (hW.shift T w)
  rw [rep_shift hW _ _ hp₁, ← sub_eq_add_neg] at ev₁ hn₁
  rw [rep_shift hW _ _ hp₂] at ev₂ hn₂
  refine ⟨funext fun i => by fin_cases i <;> [exact ev₁; exact ev₂], norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · exact hn₁.trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact hn₂.trans (le_add_of_nonneg_left (abs_nonneg _))

/-- **The ball.**  For long necks the two moved evaluations complete the linearised equation at
the decaying sections near the spliced one to a bijection with bounded inverse, and their border
has the product of the signs of the discs. -/
theorem exists_ball
    (h : IsEvalPair Tα Tβ a a' a'' J Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R' r P₁ P₂ u₁ u₂ p₁ p₂ ℓ₁ ℓ₂)
    (hI : Orientation.complexPath d X ∈ 𝒥) (hJ : J ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥)
    (hS : IsOrbitSetting p F J S χ) (hφ₁ : Quot.mk _ ⟨u₁, h.disk₁⟩ = φ₁)
    (hφ₂ : Quot.mk _ ⟨u₂, h.disk₂⟩ = φ₂) (hχ : juxtapose φ₁ φ₂ = χ) {s₁ s₂ : ℤ}
    (hs₁ : Orientation.familySign o φ₁ (memberRep Φ₁ (fun _ => J) (CR.rep P₁.sol)) (fun _ => J)
      (evalBorder p₁ ℓ₁) = s₁)
    (hs₂ : Orientation.familySign o φ₂ (memberRep Φ₂ (fun _ => J) (CR.rep P₂.sol)) (fun _ => J)
      (evalBorder p₂ ℓ₂) = s₂) :
    ∃ δ > 0, ∃ m > 0, ∃ M, ∃ C, 0 ≤ C ∧ ∀ᶠ T in atTop,
      GLUA.IsControlledBall hW.jets
        (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
        (GLUA.splicedFunctional P₁ P₂ T) (GLUA.splicedSection P₁ P₂ T) δ m M ∧
      IsFamilyCoefficients (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
        (GLUB.glueTime T Φ₁ Φ₂) (fun _ => J) r ∧
      ∀ ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ, IsDecayingSection ρ (CR.rep ζ) →
        (Function.Bijective fun w : TR.StripSections d p =>
          (fderiv ℝ (equation (p := p) (GLUB.glueTime T Φ₁ Φ₂) fun _ => J) ζ w,
            ![ℓ₁ (CR.rep w (p₁.1, p₁.2 - T)), ℓ₂ (CR.rep w (p₂.1, p₂.2 + T))])) ∧
        (∀ w, fderiv ℝ (equation (p := p) (GLUB.glueTime T Φ₁ Φ₂) fun _ => J) ζ w = 0 →
          ‖w‖ ≤ C * (|ℓ₁ (CR.rep w (p₁.1, p₁.2 - T))| + |ℓ₂ (CR.rep w (p₂.1, p₂.2 + T))|)) ∧
        (evalPair (p₁.1, p₁.2 - T) ℓ₁ (p₂.1, p₂.2 + T) ℓ₂).IsFraming
          ((Transverse.chartRep (GLUB.glueTime T Φ₁ Φ₂) J (CR.rep ζ)).operator J)
          (stripSections d) (stripTargets d) (stripForms d) ∧
        o.sign χ J (Transverse.chartRep (GLUB.glueTime T Φ₁ Φ₂) J (CR.rep ζ))
          (evalPair (p₁.1, p₁.2 - T) ℓ₁ (p₂.1, p₂.2 + T) ℓ₂) = s₁ * s₂ := by
  have hL := hS.straight
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have hF := hS.extendsLocally
  have hp₁ : p₁ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self h.point₁.1, mem_univ _⟩
  have hp₂ : p₂ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self h.point₂.1, mem_univ _⟩
  obtain ⟨e₁, he₁, hl₁⟩ := h.functional₁
  obtain ⟨e₂, he₂, hl₂⟩ := h.functional₂
  obtain ⟨e, he, hel⟩ := h.norm_splicedFunctional_le
  have hr := h.radius
  have hglue : ∀ T, glueJoining (fun _ => J) (fun _ => J) T = fun _ => J := fun T => by
    funext t
    simp [glueJoining]
  have hco : ∀ {T}, R < T → IsFamilyCoefficients
      (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
      (GLUB.glueTime T Φ₁ Φ₂) (fun _ => J) r := fun {T} hT =>
    isFamilyCoefficients_splice (K := fun _ => J) (τ := 0) h.chart hT hr h.coeff₁ h.coeff₂
      (fun _ _ => rfl) fun _ _ => rfl
  have hbij : ∀ {T δ m M : ℝ} {ζ : TR.StripSections d p}, R < T →
      GLUA.IsControlledBall hW.jets
        (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
        (GLUA.splicedFunctional P₁ P₂ T) (GLUA.splicedSection P₁ P₂ T) δ m M →
      ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ →
      Function.Bijective fun w : TR.StripSections d p =>
        (fderiv ℝ (equation (p := p) (GLUB.glueTime T Φ₁ Φ₂) fun _ => J) ζ w,
          ![ℓ₁ (CR.rep w (p₁.1, p₁.2 - T)), ℓ₂ (CR.rep w (p₂.1, p₂.2 + T))]) :=
    fun {T δ m M ζ} hT hb hζ => by
      have key := (Function.bijective_id.prodMap he).comp
        (bijective_fderiv_equation_of_mem_ball (hco hT) hb hζ)
      convert key using 2 with w
      exact Prod.ext rfl (hel T w).1.symm
  have hframe : ∀ {T δ m M : ℝ} {ζ : TR.StripSections d p}, R < T →
      GLUA.IsControlledBall hW.jets
        (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
        (GLUA.splicedFunctional P₁ P₂ T) (GLUA.splicedSection P₁ P₂ T) δ m M →
      ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ → IsDecayingSection ρ (CR.rep ζ) →
      (evalPair (p₁.1, p₁.2 - T) ℓ₁ (p₂.1, p₂.2 + T) ℓ₂).IsFraming
        ((Transverse.chartRep (GLUB.glueTime T Φ₁ Φ₂) J (CR.rep ζ)).operator J)
        (stripSections d) (stripTargets d) (stripForms d) := fun {T δ m M ζ} hT hb hζ hd => by
    have hD := h.chart.isDiscChart_glue hT
    obtain ⟨v, hv, hvf⟩ :=
      GLUB.exists_whitneyDisk_of_isBallSection hD a.2 a''.2 hd.isBallSection
    refine (isFraming_evalPair_iff (q₁ := (p₁.1, p₁.2 - T)) (q₂ := (p₂.1, p₂.2 + T))
      hp hp' hF hL.toIsTamedJoining (hL.isOver hD hd hv hvf)
      ⟨hp₁.1, mem_univ _⟩ ⟨hp₂.1, mem_univ _⟩).2 ?_
    have hb' := hbij hT hb hζ
    rw [hL.fderiv_eq hp hp' hD hv hd hvf] at hb'
    exact hb'
  obtain ⟨δ, hδ, m, hm, M, hball⟩ := exists_familySign_splicedSection (o := o) (P₁ := P₁)
    (P₂ := P₂) (b₁ := evalBorder p₁ ℓ₁) (b₂ := evalBorder p₂ ℓ₂) hI hF hp' hL hL rfl h.chart
    h.joined h.decay₁ h.decay₂ ⟨u₁, h.disk₁⟩ ⟨u₂, h.disk₂⟩ h.map₁ h.map₂ hφ₁ hφ₂ rfl rfl
    (fun ξ ξ' hξ => funext fun _ => congrArg ℓ₁ (hξ hp₁))
    (fun ξ ξ' hξ => funext fun _ => congrArg ℓ₂ (hξ hp₂))
    (fun hb' hζ hd => isFraming_eval_of_mem_ball hF hL hp hp' h.chart.fst h.coeff₁ hb' hp₁ he₁
      (fun w => (hl₁ w).1) hζ hd)
    (fun hb' hζ hd => isFraming_eval_of_mem_ball hF hL hp hp' h.chart.snd h.coeff₂ hb' hp₂ he₂
      (fun w => (hl₂ w).1) hζ hd)
    (fun {T} _ _ _ _ hTR _ hb' hζ hd => by
      rw [gluedBorder_evalBorder_evalBorder, hglue,
        Orientation.fieldOperator_familyLead_const]
      exact hframe hTR hb' hζ hd)
  refine ⟨δ, hδ, m, hm, M, 2 * |M|, by positivity, ?_⟩
  filter_upwards [hball, eventually_gt_atTop R] with T ⟨hb, hsgn⟩ hT
  refine ⟨hb, hco hT, fun ζ hζ hd => ⟨hbij hT hb hζ, fun w hw => ?_, hframe hT hb hζ hd, ?_⟩⟩
  · let E : TR.StripSections d p →
        Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
      equation (GLUB.glueTime T Φ₁ Φ₂) fun _ => J
    have hD : HasFDerivAt E
        ((GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T).deriv hW.jets
          (hb.inBall ζ (ball_subset_closedBall hζ))) ζ := by
      refine (hb.hasFDerivAt ζ (ball_subset_closedBall hζ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hζ] with η hη
      exact ((hco hT).op_eq_equation (hb.inBall η (ball_subset_closedBall hη))).symm
    change fderiv ℝ E ζ w = 0 at hw
    rw [hD.fderiv] at hw
    refine (norm_le_of_mem_controlledBall hb hζ w).trans ?_
    rw [hw, norm_zero, zero_add]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self M) (by norm_num)) (hel T w).2
      (norm_nonneg _) (by positivity)
  · have hD := h.chart.isDiscChart_glue hT
    obtain ⟨v, hv, hvf⟩ :=
      GLUB.exists_whitneyDisk_of_isBallSection hD a.2 a''.2 hd.isBallSection
    have hover : (memberRep (GLUB.glueTime T Φ₁ Φ₂) (fun _ => J) (CR.rep ζ)).IsOver χ := by
      rw [← hχ, ← hφ₁, ← hφ₂, ← h.chart.mk_eq_juxtapose hT a.2 a'.2 a''.2
        h.decay₁.isBallSection h.decay₂.isBallSection hd.isBallSection (u := ⟨u₁, h.disk₁⟩)
        (v := ⟨u₂, h.disk₂⟩) (w := ⟨v, hv⟩) h.map₁ h.map₂ hvf]
      exact hL.isOver hD hd hv hvf
    have hsgn' := hsgn ζ hζ hd
    rw [hglue, gluedBorder_evalBorder_evalBorder, hχ, hs₁, hs₂,
      Orientation.familySign_const hI hF (hL.tamed 0) hJ hs hover (hframe hT hb hζ hd)] at hsgn'
    exact hsgn'

end IsEvalPair

end FarFloer.Signs

end
