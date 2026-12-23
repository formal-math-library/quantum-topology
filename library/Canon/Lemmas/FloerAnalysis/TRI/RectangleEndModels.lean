/-
The plumbed families over rectangles of large and of small height, with their corners.
-/
import Canon.Lemmas.FloerAnalysis.TRI.EnergyBound
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChart
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFamily

/-!
# The models at the two ends of the height

For two families of each pair of triangles the plumbed families `rectangleFamily` (large height)
and `flippedFamily` (small height) are smooth in the height and the point, their values are those
of the triangle families, and near the four vertices they are the paths of the vertices, in the
coordinates of `rectangleAbscissa` with the translation `0` at the third vertex for large and
`cosh (π h) / sinh (π h)` for small height.

## Main results

* `FloerAnalysis.contMDiffOn_rectangleFamily`, `FloerAnalysis.contMDiffOn_flippedFamily`.
* `FloerAnalysis.rectangleFamily_induction`, `FloerAnalysis.flippedFamily_induction`.
* `FloerAnalysis.exists_radius_rectangleFamily`, `FloerAnalysis.exists_radius_flippedFamily`.
-/

open Complex Set Metric Function HeegaardFloer SymmetricProductSpace
open scoped Real Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The dual modulus is smooth on the positive reals. -/
theorem contDiffOn_dualModulus : ContDiffOn ℝ ∞ dualModulus (Ioi 0) := by
  intro R hR
  have ht : ContDiffAt ℝ ∞ (fun R : ℝ => Real.tanh (π * R)) R := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).contDiffAt.div
      (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).contDiffAt (Real.cosh_pos _).ne'
  exact ((ht.log (tanh_pos_of_pos (mul_pos Real.pi_pos hR)).ne').neg.div_const _).contDiffWithinAt

/-- Moved down by half its height a point of the rectangle is a point of the symmetric model. -/
theorem stripShift_neg_half_notMem {p : ℝ × ℂ} (hp : p ∈ rectangleDomain) :
    stripShift (-(p.1 / 2)) p.2 ∈ closedBall (0 : ℂ) 1 ∧
      stripShift (-(p.1 / 2)) p.2 ∉ rectangleVertices (p.1 / 2) ∧
      stripShift (p.1 / 2) (stripShift (-(p.1 / 2)) p.2) = p.2 ∧
      stripShift (-(p.1 / 2)) (stripShift (-(p.1 / 2)) p.2) = stripShift (-p.1) p.2 := by
  obtain ⟨-, hz, hv⟩ := hp
  have hzc := mem_closedBall_zero_iff.1 hz
  have hback : stripShift (p.1 / 2) (stripShift (-(p.1 / 2)) p.2) = p.2 := by
    rw [stripShift_add _ _ hzc, add_neg_cancel, stripShift_zero]
  refine ⟨mem_closedBall_zero_iff.2 (norm_stripShift_le _ hzc), fun hm => hv ?_, hback, ?_⟩
  · rw [rectangleCorners, coe_heightPoint_zero, heightPoint_eq_stripShift]
    rcases hm with e | e | e | e
    · exact Or.inl (by rw [← hback, e, stripShift_neg_I])
    · refine Or.inr (Or.inl ?_)
      rw [← hback, e, stripShift_add _ _ (by simp), add_neg_cancel, stripShift_zero]
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [← hback, e, stripShift_add _ _ (by simp), add_halves]
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [mem_singleton_iff] at e ⊢
      rw [← hback, e, stripShift_I]
  · rw [stripShift_add _ _ hzc]
    ring_nf

section Values

variable {α : Type*} {T : ℝ} {F₁ F₂ F₃ F₄ : ℂ → α} {p : α → Prop} {q : ℝ × ℂ}

/-- For `h / 2 > T` the values of the first model are values of the two families. -/
theorem rectangleFamily_induction (hT : T < q.1 / 2) (h₁ : ∀ ζ ∈ puncturedTriangle, p (F₁ ζ))
    (h₂ : ∀ ζ ∈ puncturedTriangle, p (F₂ ζ)) (hq : q ∈ rectangleDomain) :
    p (rectangleFamily (q.1 / 2) F₁ F₂ q.2) := by
  obtain ⟨hz, hv, -, -⟩ := stripShift_neg_half_notMem hq
  exact plumb_induction hT h₁ h₂ (mem_plumbDomain_of_notMem_rectangleVertices T _ hz hv)

/-- The flipped point of a point of the rectangle is in the plumbing of the second pair. -/
theorem flipped_mem_plumbDomain (T : ℝ) (hq : q ∈ rectangleDomain) :
    stripShift (dualModulus (q.1 / 2)) (I * q.2) ∈ plumbDomain T (dualModulus (q.1 / 2))
      puncturedTriangle ((fun ζ => -I * ζ) ⁻¹' puncturedTriangle) := by
  obtain ⟨hz, hv, hback, -⟩ := stripShift_neg_half_notMem hq
  have h := flip_mem_plumbDomain T (half_pos hq.1) hz hv
  rwa [rectangleFlip, hback] at h

/-- For small heights the values of the second model are values of the two families. -/
theorem flippedFamily_induction (hT : T < dualModulus (q.1 / 2))
    (h₃ : ∀ ζ ∈ puncturedTriangle, p (F₃ ζ)) (h₄ : ∀ ζ ∈ puncturedTriangle, p (F₄ ζ))
    (hq : q ∈ rectangleDomain) : p (flippedFamily q.1 F₃ F₄ q.2) :=
  plumb_induction (F₂ := fun ζ => F₄ (-I * ζ)) (D₂ := (fun ζ => -I * ζ) ⁻¹' puncturedTriangle) hT h₃
    (fun _ hζ => h₄ _ hζ) (flipped_mem_plumbDomain T hq)

end Values

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jce Jae Jac Jbe : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : ℝ} {F₁ F₂ F₃ F₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Two families that meet at a vertex act plumbably on the tangent bundle. -/
theorem IsPlumbable.tangentAction {D₁ D₂ : Set ℂ} {G₁ G₂ : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (h : IsPlumbable T D₁ D₂ G₁ G₂ Jac) :
    IsPlumbable T D₁ D₂
      (fun ζ (v : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) =>
        (⟨v.1, G₁ ζ v.1 v.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      (fun ζ v => ⟨v.1, G₂ ζ v.1 v.2⟩) fun r v => ⟨v.1, Jac r v.1 v.2⟩ where
  left ζ hζ hh := by funext v; simp only [h.left ζ hζ hh]
  right ζ hζ hh := by funext v; simp only [h.right ζ hζ hh]

/-- The families of the first pair are plumbable. -/
theorem isPlumbable_firstPair (h₁ : IsTriangleFamily a b c B V g Jab Jbc Jac T F₁)
    (h₂ : IsTriangleFamily a c e B V g Jac Jce Jae T F₂) :
    IsPlumbable T puncturedTriangle puncturedTriangle F₁ F₂ Jac where
  left := h₁.2.2.2.2
  right := h₂.2.2.1

/-- The families of the second pair are plumbable, the upper turned. -/
theorem isPlumbable_secondPair (h₃ : IsTriangleFamily b c e B V g Jbc Jce Jbe T F₃)
    (h₄ : IsTriangleFamily a b e B V g Jab Jbe Jae T F₄) :
    IsPlumbable T puncturedTriangle ((fun ζ => -I * ζ) ⁻¹' puncturedTriangle) F₃
      (fun ζ => F₄ (-I * ζ)) Jbe :=
  isPlumbable_turned h₃.2.2.2.2 h₄.2.2.2.1

/-- The first model is smooth in the height and the point. -/
theorem contMDiffOn_rectangleFamily (h₁ : IsTriangleFamily a b c B V g Jab Jbc Jac T F₁)
    (h₂ : IsTriangleFamily a c e B V g Jac Jce Jae T F₂) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun q : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨q.2.1, rectangleFamily (q.1.1 / 2) F₁ F₂ q.1.2 q.2.1 q.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      ((rectangleDomain ∩ {q | T < q.1 / 2}) ×ˢ univ) := by
  have hφ : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => stripShift (-(q.1 / 2)) q.2)
      (rectangleDomain ∩ {q | T < q.1 / 2}) :=
    ContDiffOn.comp (g := fun r : ℝ × ℂ => stripShift r.1 r.2)
      (f := fun q : ℝ × ℂ => (-(q.1 / 2), q.2)) contDiffOn_stripShift_prod
      ((contDiff_fst.div_const 2).neg.prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨mem_univ _, hq.1.2.1⟩
  refine (contMDiffOn_plumb (isPlumbable_firstPair h₁ h₂).tangentAction
    (ρ := fun q : ℝ × ℂ => q.1 / 2) (contDiff_fst.div_const 2).contDiffOn hφ (fun q hq => hq.2)
    (fun q hq => mem_plumbDomain_of_notMem_rectangleVertices T _
      (stripShift_neg_half_notMem hq.1).1 (stripShift_neg_half_notMem hq.1).2.1)
    h₁.1 h₂.1).congr fun q _ => ?_
  exact congrFun (apply_plumb
    (fun (L : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) v =>
      (⟨v.1, L v.1 v.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
    (q.1.1 / 2) F₁ F₂ (stripShift (-(q.1.1 / 2)) q.1.2)) q.2

/-- The second model is smooth in the height and the point. -/
theorem contMDiffOn_flippedFamily (h₃ : IsTriangleFamily b c e B V g Jbc Jce Jbe T F₃)
    (h₄ : IsTriangleFamily a b e B V g Jab Jbe Jae T F₄) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun q : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨q.2.1, flippedFamily q.1.1 F₃ F₄ q.1.2 q.2.1 q.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      ((rectangleDomain ∩ {q | T < dualModulus (q.1 / 2)}) ×ˢ univ) := by
  have hρ : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => dualModulus (q.1 / 2))
      (rectangleDomain ∩ {q | T < dualModulus (q.1 / 2)}) :=
    ContDiffOn.comp (g := dualModulus) (f := fun q : ℝ × ℂ => q.1 / 2) contDiffOn_dualModulus
      (contDiff_fst.div_const 2).contDiffOn fun q hq => half_pos hq.1.1
  have hφ : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => stripShift (dualModulus (q.1 / 2)) (I * q.2))
      (rectangleDomain ∩ {q | T < dualModulus (q.1 / 2)}) :=
    ContDiffOn.comp (g := fun r : ℝ × ℂ => stripShift r.1 r.2)
      (f := fun q : ℝ × ℂ => (dualModulus (q.1 / 2), I * q.2)) contDiffOn_stripShift_prod
      (hρ.prodMk (contDiff_const.mul contDiff_snd).contDiffOn)
      fun q hq => ⟨mem_univ _, mem_closedBall_zero_iff.2 (by
        rw [norm_mul, norm_I, one_mul]; exact mem_closedBall_zero_iff.1 hq.1.2.1)⟩
  have hturn : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun q : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨q.2.1, F₄ (-I * q.1) q.2.1 q.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      (((fun ζ => -I * ζ) ⁻¹' puncturedTriangle) ×ˢ univ) :=
    h₄.1.comp (((contDiff_const.mul contDiff_id).contMDiff.prodMap contMDiff_id).contMDiffOn
      (f := Prod.map (fun ζ : ℂ => -I * ζ) id)) fun q hq => ⟨hq.1, mem_univ _⟩
  refine (contMDiffOn_plumb (isPlumbable_secondPair h₃ h₄).tangentAction hρ hφ
    (fun q hq => hq.2) (fun q hq => flipped_mem_plumbDomain T hq.1) h₃.1 hturn).congr
      fun q _ => ?_
  exact congrFun (apply_plumb
    (fun (L : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) v =>
      (⟨v.1, L v.1 v.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
    (dualModulus (q.1.1 / 2)) F₃ (fun ζ => F₄ (-I * ζ))
    (stripShift (dualModulus (q.1.1 / 2)) (I * q.1.2))) q.2

/-- A point of a rectangle is none of the vertices `-i`, `-1`, `i` of a triangle. -/
theorem mem_puncturedTriangle_of_rectangleDomain {h : ℝ} {z : ℂ}
    (hq : (h, z) ∈ rectangleDomain) : z ∈ puncturedTriangle := by
  obtain ⟨-, hz, hv⟩ := hq
  rw [rectangleCorners, coe_heightPoint_zero] at hv
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hv
  exact ⟨hz, by simp [hv.1, hv.2.1, hv.2.2.2]⟩

/-- The point in the coordinate of the upper triangle at the third vertex. -/
theorem stripShift_neg_mem_puncturedTriangle {h : ℝ} {z : ℂ}
    (hq : (h, z) ∈ rectangleDomain) : stripShift (-h) z ∈ puncturedTriangle := by
  obtain ⟨-, hz, hv⟩ := hq
  have hzc := mem_closedBall_zero_iff.1 hz
  rw [rectangleCorners, heightPoint_eq_stripShift h] at hv
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hv
  have hback : stripShift h (stripShift (-h) z) = z := by
    rw [stripShift_add _ _ hzc, add_neg_cancel, stripShift_zero]
  refine ⟨mem_closedBall_zero_iff.2 (norm_stripShift_le _ hzc), ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨fun e => hv.1 (by rw [← hback, e, stripShift_neg_I]),
    fun e => hv.2.2.1 (by rw [← hback, e]), fun e => hv.2.2.2 (by rw [← hback, e, stripShift_I])⟩

/-- **The corners of the first model**, uniformly on compact intervals of large heights. -/
theorem exists_radius_rectangleFamily (h₁ : IsTriangleFamily a b c B V g Jab Jbc Jac T F₁)
    (h₂ : IsTriangleFamily a c e B V g Jac Jce Jae T F₂) (hT : 1 ≤ T) {δ : ℝ → ℝ} {lo hi : ℝ}
    (hlo : T < lo / 2) (hδ : ∀ h ∈ Icc lo hi, δ h = 0) :
    ∃ ε > 0, ∀ h ∈ Icc lo hi, ∀ (k : Fin 4) (z : ℂ), (h, z) ∈ rectangleDomain →
      ‖z - rectangleCorner h k‖ < ε → rectangleFamily (h / 2) F₁ F₂ z =
        ![Jab, Jbc, Jce, Jae] k (rectangleAbscissa δ h k z) := by
  set η := min (1 / 7) (Real.exp (-(π * (T + hi))))
  set η₀ := min (1 / 7) (Real.exp (-(π * T)))
  have hη : 0 < η := lt_min (by norm_num) (Real.exp_pos _)
  have hη₀ : 0 < η₀ := lt_min (by norm_num) (Real.exp_pos _)
  obtain ⟨e2, he2, h2⟩ := exists_radius_turned_stripShift (isCompact_Icc (a := lo) (b := hi))
    (σ := fun h => -h) continuousOn_id.neg (fun h _ => norm_rectangleCorner_le h 2)
    (fun h _ => stripShift_neg_rectangleCorner h) hη₀
  refine ⟨min (min η η₀) e2, lt_min (lt_min hη hη₀) he2, fun h hh k z hq hd => ?_⟩
  have hR : T < h / 2 := hlo.trans_le (by linarith [hh.1])
  obtain ⟨hz', hv', hback, hback2⟩ := stripShift_neg_half_notMem hq
  have hzn := mem_closedBall_zero_iff.1 hq.2.1
  have hz'n := mem_closedBall_zero_iff.1 hz'
  have hpl := isPlumbable_firstPair h₁ h₂
  have hdom := mem_plumbDomain_of_notMem_rectangleVertices T (h / 2) hz' hv'
  have hsmall : ∀ {r K : ℝ}, r < min (1 / 7) (Real.exp (-(π * K))) →
      r < 1 ∧ r < Real.exp (-(π * K)) ∧ r ≤ 1 / 7 := fun {r K} hr =>
    ⟨(hr.trans_le (min_le_left _ _)).trans (by norm_num), hr.trans_le (min_le_right _ _),
      (hr.trans_le (min_le_left _ _)).le⟩
  fin_cases k
  · have hw : ‖z + I‖ < η₀ := by
      simpa [rectangleCorner] using hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hend : z ∈ incomingEnd T :=
      mem_incomingEnd_of_norm_lt (hsmall hw).1 (hsmall hw).2.1
    show plumb (h / 2) F₁ F₂ _ = Jab (stripCoordinate z)
    rw [plumb_eq_of_incoming hR (by linarith) hpl h₁.2.2.1 hdom, stripCoordinate_stripShift _ hzn]
    rw [incoming_stripShift_iff _ _ hzn, show T + h / 2 + -(h / 2) = T by ring]
    exact hend
  · have hw : ‖z + 1‖ < η₀ := by
      simpa [rectangleCorner] using hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hend : I * z ∈ incomingEnd T := by
      have e1 : ‖I * z + I‖ = ‖z + 1‖ := by rw [← mul_add_one, norm_mul, norm_I, one_mul]
      exact mem_incomingEnd_of_norm_lt (e1.trans_lt (hsmall hw).1) (e1.trans_lt (hsmall hw).2.1)
    show plumb (h / 2) F₁ F₂ _ = Jbc (stripCoordinate (I * z))
    have hb := incoming_of_norm_stripShift_add_one hT hR.le hz'n
      (by rw [hback]; exact (hsmall hw).2.2)
    rw [plumb_eq_left hR hpl hdom hb, hback]
    exact h₁.2.2.2.1 z (mem_puncturedTriangle_of_rectangleDomain hq) hend
  · have hw : ‖I * stripShift (-h) z + I‖ < η₀ :=
      h2 h hh z hzn (hd.trans_le (min_le_right _ _))
    show plumb (h / 2) F₁ F₂ _ = Jce (vertexCoordinate (δ h) (I * stripShift (-h) z))
    have ha := outgoing_of_norm_stripShift_add_one hT hR.le hz'n (by
      rw [hback2]
      have e : ‖I * stripShift (-h) z + I‖ = ‖stripShift (-h) z + 1‖ := by
        rw [← mul_add_one, norm_mul, norm_I, one_mul]
      exact e ▸ (hsmall hw).2.2)
    rw [plumb_eq_right hR hpl hdom ha, hback2, hδ h hh, vertexCoordinate_zero]
    exact h₂.2.2.2.1 _ (stripShift_neg_mem_puncturedTriangle hq)
      (mem_incomingEnd_of_norm_lt (hsmall hw).1 (hsmall hw).2.1)
  · have hw : ‖z - I‖ < η := by
      simpa [rectangleCorner] using hd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hend : z ∈ outgoingEnd (T + hi) :=
      mem_outgoingEnd_of_norm_lt (hsmall hw).1 (hsmall hw).2.1
    show plumb (h / 2) F₁ F₂ _ = Jae (stripCoordinate z)
    rw [plumb_eq_of_outgoing hR (by linarith) hpl h₂.2.2.2.2 hdom,
      stripCoordinate_stripShift _ hzn]
    rw [outgoing_stripShift_iff _ _ hzn]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)) (norm_nonneg _)) hend
    linarith [hh.2]

/-- **The corners of the second model**, uniformly on compact intervals of small heights. -/
theorem exists_radius_flippedFamily (h₃ : IsTriangleFamily b c e B V g Jbc Jce Jbe T F₃)
    (h₄ : IsTriangleFamily a b e B V g Jab Jbe Jae T F₄) (hT : 1 ≤ T) {δ : ℝ → ℝ} {lo hi : ℝ}
    (hlo : 0 < lo) (hdual : ∀ h ∈ Icc lo hi, T < dualModulus (h / 2))
    (hδ : ∀ h ∈ Icc lo hi, δ h = Real.cosh (π * h) / Real.sinh (π * h)) :
    ∃ ε > 0, ∀ h ∈ Icc lo hi, ∀ (k : Fin 4) (z : ℂ), (h, z) ∈ rectangleDomain →
      ‖z - rectangleCorner h k‖ < ε → flippedFamily h F₃ F₄ z =
        ![Jab, Jbc, Jce, Jae] k (rectangleAbscissa δ h k z) := by
  have hcont : ContinuousOn (fun h : ℝ => dualModulus (h / 2)) (Icc lo hi) :=
    contDiffOn_dualModulus.continuousOn.comp (continuous_id.div_const 2).continuousOn
      fun h hh => half_pos (hlo.trans_le hh.1)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_bound_of_continuousOn hcont
  set η₁ := min (1 / 7) (Real.exp (-(π * (T + 2 * M))))
  set η₀ := min (1 / 7) (Real.exp (-(π * T)))
  have hη₁ : 0 < η₁ := lt_min (by norm_num) (Real.exp_pos _)
  have hη₀ : 0 < η₀ := lt_min (by norm_num) (Real.exp_pos _)
  have hu : ContinuousOn (fun p : ℝ × ℂ => I * stripShift (2 * dualModulus (p.1 / 2)) (I * p.2))
      (Icc lo hi ×ˢ closedBall 0 1) :=
    continuousOn_const.mul (ContinuousOn.comp (g := fun r : ℝ × ℂ => stripShift r.1 r.2)
      (f := fun p : ℝ × ℂ => (2 * dualModulus (p.1 / 2), I * p.2))
      contDiffOn_stripShift_prod.continuousOn
      ((continuousOn_const.mul (hcont.comp continuousOn_fst fun p hp => hp.1)).prodMk
        (continuousOn_const.mul continuousOn_snd))
      fun p hp => ⟨mem_univ _, mem_closedBall_zero_iff.2 (by
        rw [norm_mul, norm_I, one_mul]; exact mem_closedBall_zero_iff.1 hp.2)⟩)
  have hvert : ∀ h ∈ Icc lo hi,
      I * stripShift (2 * dualModulus (h / 2)) (I * rectangleCorner h 2) = -I := by
    intro h hh
    have e := stripShift_rectangleFlip_vertex (half_pos (hlo.trans_le hh.1))
    rw [stripShift_rectangleFlip _ _ (norm_stripShift_le _ (by simp)),
      stripShift_add _ _ (by simp : ‖(-1 : ℂ)‖ ≤ 1), add_halves,
      ← heightPoint_eq_stripShift] at e
    show I * stripShift (2 * dualModulus (h / 2)) (I * (heightPoint h : ℂ)) = -I
    rw [e, mul_neg_one]
  obtain ⟨e2, he2, h2⟩ := exists_radius_of_eq isCompact_Icc hu
    (fun h _ => norm_rectangleCorner_le h 2) (c := -I) hvert hη₀
  refine ⟨min (min η₁ η₀) e2, lt_min (lt_min hη₁ hη₀) he2, fun h hh k z hq hd => ?_⟩
  have hh0 : 0 < h := hlo.trans_le hh.1
  have hR := hdual h hh
  obtain ⟨hz', hv', hback, hback2⟩ := stripShift_neg_half_notMem hq
  have hzn := mem_closedBall_zero_iff.1 hq.2.1
  have hz'n := mem_closedBall_zero_iff.1 hz'
  have hpl := isPlumbable_secondPair h₃ h₄
  have hdom := flip_mem_plumbDomain T (half_pos hh0) hz' hv'
  have hw0 : rectangleFlip (h / 2) (dualModulus (h / 2)) (stripShift (-(h / 2)) z) =
      stripShift (dualModulus (h / 2)) (I * z) := by rw [rectangleFlip, hback]
  have hsmall : ∀ {r K : ℝ}, r < min (1 / 7) (Real.exp (-(π * K))) →
      r < 1 ∧ r < Real.exp (-(π * K)) ∧ r ≤ 1 / 7 := fun {r K} hr =>
    ⟨(hr.trans_le (min_le_left _ _)).trans (by norm_num), hr.trans_le (min_le_right _ _),
      (hr.trans_le (min_le_left _ _)).le⟩
  have hupper : ‖z + I‖ ≤ 1 / 7 ∨ ‖z - I‖ ≤ 1 / 7 → flippedFamily h F₃ F₄ z = F₄ z := by
    intro hn
    have ha := outgoing_rectangleFlip_of_near hT hR.le hz'n
      (R := h / 2) (R' := dualModulus (h / 2)) (by rwa [hback])
    have := plumb_flip_eq_upper hR hpl hz'n hdom ha
    rwa [hw0, hback] at this
  fin_cases k
  · have hw : ‖z + I‖ < η₀ := by
      simpa [rectangleCorner] using hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    show flippedFamily h F₃ F₄ z = Jab (stripCoordinate z)
    rw [hupper (Or.inl (hsmall hw).2.2)]
    exact h₄.2.2.1 z (mem_puncturedTriangle_of_rectangleDomain hq)
      (mem_incomingEnd_of_norm_lt (hsmall hw).1 (hsmall hw).2.1)
  · have hw : ‖z + 1‖ < η₁ := by
      simpa [rectangleCorner] using hd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hend : I * z ∈ incomingEnd (T + 2 * M) := by
      have e1 : ‖I * z + I‖ = ‖z + 1‖ := by rw [← mul_add_one, norm_mul, norm_I, one_mul]
      exact mem_incomingEnd_of_norm_lt (e1.trans_lt (hsmall hw).1) (e1.trans_lt (hsmall hw).2.1)
    have := plumb_flip_eq_of_incoming hR (by linarith) hpl h₃.2.2.1 hz'n hdom (by
      rw [hback]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)) (norm_nonneg _)) hend
      linarith [(le_abs_self (dualModulus (h / 2))).trans (hM h hh)])
    rw [hw0, hback] at this
    exact this
  · have hw : ‖I * stripShift (2 * dualModulus (h / 2)) (I * z) - -I‖ < η₀ :=
      h2 h hh z hzn (hd.trans_le (min_le_right _ _))
    rw [sub_neg_eq_add] at hw
    show flippedFamily h F₃ F₄ z = Jce (vertexCoordinate (δ h) (I * stripShift (-h) z))
    have hflip : stripShift (dualModulus (h / 2))
        (rectangleFlip (h / 2) (dualModulus (h / 2)) (stripShift (-(h / 2)) z)) =
          stripShift (2 * dualModulus (h / 2)) (I * z) := by
      rw [stripShift_rectangleFlip _ _ hz'n, hback]
    have hb := incoming_of_norm_stripShift_add_one hT hR.le
      (mem_closedBall_zero_iff.1 hdom.1) (by
        have e : ‖I * stripShift (2 * dualModulus (h / 2)) (I * z) + I‖ =
            ‖stripShift (2 * dualModulus (h / 2)) (I * z) + 1‖ := by
          rw [← mul_add_one, norm_mul, norm_I, one_mul]
        rw [hflip, ← e]
        exact (hsmall hw).2.2)
    have hval := plumb_eq_left hR hpl hdom hb
    have hmem := hdom.2.1 hb
    rw [hflip] at hval hmem
    rw [hw0] at hval
    refine hval.trans ((h₃.2.2.2.1 _ hmem
      (mem_incomingEnd_of_norm_lt (hsmall hw).1 (hsmall hw).2.1)).trans ?_)
    have hne : stripShift (-(h / 2)) z ≠ stripShift (h / 2) (-1) := fun e =>
      hv' (Or.inr (Or.inr (Or.inl e)))
    have key := halfPlanePoint_corner_coordinates (half_pos hh0) hz'n hne
    rw [hflip, hback2, show 2 * π * (h / 2) = π * h by ring] at key
    have hs : 0 < Real.sinh (π * h) := Real.sinh_pos_iff.2 (mul_pos Real.pi_pos hh0)
    refine congrArg Jce (vertexCoordinate_eq_of_halfPlanePoint hs
      (w := I * stripShift (-h) z) ?_)
    rw [key, hδ h hh, mul_div_cancel₀ _ hs.ne']
  · have hw : ‖z - I‖ < η₀ := by
      simpa [rectangleCorner] using hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    show flippedFamily h F₃ F₄ z = Jae (stripCoordinate z)
    rw [hupper (Or.inr (hsmall hw).2.2)]
    exact h₄.2.2.2.2 z (mem_puncturedTriangle_of_rectangleDomain hq)
      (mem_outgoingEnd_of_norm_lt (hsmall hw).1 (hsmall hw).2.1)

end FloerAnalysis
