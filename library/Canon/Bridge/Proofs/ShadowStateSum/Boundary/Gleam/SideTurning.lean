/-
The turns of the pair of a triangle along a side.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.Rotation

/-!
# Turning along a side

The two points of a triangle in the plane at one end of a side go to those at the other end.  The
angle of a normal coordinate turns by the rotation of the edge, the constant between the
logarithms of the edge and of the triangle, and the difference of the two corners.

## Main definitions

* `Canon.ShadowRow.cornerPhase`: the arguments of a coordinate at the two plane points of a corner.

## Main results

* `Canon.ShadowRow.IsSetting.two_pi_mul_sideTurns`: the turns along a side.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Topology
open HandleCalculus HandleCalculus.LineField
open scoped Real

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The imaginary parts of `L` added up over the plane points of the circle of `t` at `v`. -/
def cornerPhase (K : SimplicialComplex ℝ E) (X : Set E) (g : E → (Fin 4 → ℝ) → E) (t : Finset E)
    (v : E) (L : E → ℂ) : ℝ :=
  ∑ᶠ a ∈ levelFibre K X t ∩ (chartHalf g v true ∩ chartHalf g v false), (L a).im

variable {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E} {κ κ' κu : Fin 3}
  {A A' Au : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {σ σ' : ℝ} {u v w : E} {p : Fin 3 → E} {x : E}

variable (h : IsSetting oW X T K g) (hp : (restrict K X).IsOrderedFace p)

include h hp

/-- Plane points of the circle at the middle of a side: they are copies of those of the fibre of
the triangle. -/
theorem IsSetting.bijOn_fibrePoint_middle {e : Finset E} (he : e ∈ (restrict K X).faces)
    (het : e ⊆ Finset.univ.image p) (hv : v ∈ X) :
    BijOn (fibrePoint K (Finset.univ.image p))
      (levelFibre K X e ∩ levelPiece K X (Finset.univ.image p) ∩
        (chartHalf g v true ∩ chartHalf g v false))
      (levelFibre K X (Finset.univ.image p) ∩ (chartHalf g v true ∩ chartHalf g v false)) := by
  set t := Finset.univ.image p
  set Q := chartHalf g v true ∩ chartHalf g v false
  have hQ : fullSet K Q = Q := by
    rw [show Q = g v '' {q | q ∈ Icc (-1) 1 ∧ q 3 = 0} from
      chartHalf_inter (h.isPositiveCube v hv).1.1]
    exact h.fullSet_meet hv
  have ht : t ∈ (restrict K X).faces := hp.2
  have hne := K.nonempty_of_mem_faces ht.1
  have himg := levelFibre_inter_levelPiece hQ he ht het h.card_le
  set pp := piecePoint K t fun a => if a ∈ e then (e.card : ℝ)⁻¹ else 0
  have hpp : ∀ z ∈ levelFibre K X t, fibrePoint K t (pp z) = z := fun z hz =>
    ((bijOn_piecePoint ht.2 hne h.card_le).2.2 _ (fun a _ => by split_ifs <;> positivity) (by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 het, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 (K.nonempty_of_mem_faces he.1).card_pos.ne')])
      z hz).2.2
  rw [himg]
  refine ⟨?_, ?_, fun z hz => ⟨pp z, mem_image_of_mem _ hz, hpp z hz.1⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    rwa [hpp z hz.1]
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e'
    rw [hpp z hz.1, hpp z' hz'.1] at e'
    rw [e']

variable (hu : u ∈ range p) (hAu : IsCornerFrame X (g u) κu Au p)

include hu hAu

/-- A logarithm of the ratio of two normal coordinates of a triangle is the same at a point of
its piece and at the point of the fibre under it. -/
theorem IsSetting.log_fibrePoint (hv : v ∈ range p) (hA : IsCornerFrame X (g v) κ A p)
    {L : E → ℂ} (hL : ContinuousOn L (openStarDiff K (Finset.univ.image p)))
    (hLe : ∀ x ∈ openStarDiff K (Finset.univ.image p),
      Complex.exp (L x) = cornerNormal A (g v) x / cornerNormal Au (g u) x)
    (hx : x ∈ levelPiece K X (Finset.univ.image p)) :
    L (fibrePoint K (Finset.univ.image p) x) = L x := by
  set t := Finset.univ.image p
  set Ω := openStarDiff K t
  have ht : t ∈ (restrict K X).faces := hp.2
  set z := fibrePoint K t x
  have hzΩ : z ∈ Ω := levelPiece_subset_openStarDiff h.fullSet_eq ht
    (fibrePoint_spec ht.2 (K.nonempty_of_mem_faces ht.1) hx).1.1
  obtain ⟨r, hr, htr, hxr⟩ := levelPiece_subset_openStarDiff h.fullSet_eq ht hx
  obtain ⟨a, ha, ha0⟩ := h.exists_affine_cornerNormal hA hp hv hr htr.subset
  obtain ⟨b, hb, hb0⟩ := h.exists_affine_cornerNormal hAu hp hu hr htr.subset
  have hzr : z ∈ convexHull ℝ (r : Set E) := by
    have hne := K.nonempty_of_mem_faces ht.1
    have hδ : ∑ a ∈ t, (meanWeight K t x - bary K a x) = 0 := by
      rw [Finset.sum_sub_distrib, sum_bary_eq hne, Finset.sum_const, nsmul_eq_mul, sub_self]
    refine (bary_add_sum hr (openFace_subset_convexHull r hxr) htr.subset hδ fun a ha => ?_).1
    have h8 := hx.2.1 a ha
    have hm : 1 / 8 ≤ meanWeight K t x := by
      rw [meanWeight, le_div_iff₀ (Nat.cast_pos.2 hne.card_pos)]
      simpa [mul_comm] using Finset.card_nsmul_le_sum t (fun u => bary K u x) (1 / 8) hx.2.1
    linarith
  have hseg : segment ℝ z x ⊆ Ω := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨c, hc, rfl⟩
    rcases hc.1.eq_or_lt with rfl | hc0
    · simpa using hzΩ
    · exact ⟨r, hr, htr, lineMap_mem_openFace hzr hxr ⟨hc0, hc.2⟩⟩
  have hconst : ∀ y ∈ segment ℝ z x,
      cornerNormal A (g v) y = cornerNormal A (g v) x ∧
        cornerNormal Au (g u) y = cornerNormal Au (g u) x := by
    intro y hy
    have hxr' := openFace_subset_convexHull r hxr
    have hyr := (convex_convexHull ℝ _).segment_subset hzr hxr' hy
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨c, -, rfl⟩ := hy
    rw [ha hyr, ha hxr', hb hyr, hb hxr', AffineMap.apply_lineMap, AffineMap.apply_lineMap,
      ← ha hzr, ← ha hxr', ← hb hzr, ← hb hxr', h.cornerNormal_fibrePoint hA hp hv hx,
      h.cornerNormal_fibrePoint hAu hp hu hx, AffineMap.lineMap_same_apply,
      AffineMap.lineMap_same_apply]
    exact ⟨rfl, rfl⟩
  have key := Complex.log_sub_log_eq_of_isPreconnected (convex_segment z x).isPreconnected
    (hL.mono hseg) (continuousOn_const (c := L x))
    (fun y hy => by
      rw [hLe y (hseg hy), hLe x (hseg (right_mem_segment ℝ z x)), (hconst y hy).1,
        (hconst y hy).2])
    (left_mem_segment ℝ z x) (right_mem_segment ℝ z x)
  linear_combination -key

variable (hv : v ∈ range p) (hw : w ∈ range p)
  (hA : IsCornerFrame X (g v) κ A p) (hA' : IsCornerFrame X (g w) κ' A' p) (hσ' : σ' ≠ 0)

include hv hw hA hA' hσ'

/-- **The turns along a side.** -/
theorem IsSetting.two_pi_mul_sideTurns [FiniteDimensional ℝ E] {ν : E → Circle}
    (hν : ∀ z ∈ levelFibre K X (Finset.univ.image p),
      (ν z : ℂ) = cornerNormal Au (g u) z / (‖cornerNormal Au (g u) z‖ : ℝ))
    {Ψ : ℝ → E → E} (hΨ : IsEdgeIsotopy K X (chartHalf g) v w Ψ) {Λ Lv Lw lv lw : E → ℂ}
    (hLv : ContinuousOn Lv (openStarDiff K (Finset.univ.image p)))
    (hLve : ∀ x ∈ openStarDiff K (Finset.univ.image p),
      Complex.exp (Lv x) = cornerNormal A (g v) x / cornerNormal Au (g u) x)
    (hLw : ContinuousOn Lw (openStarDiff K (Finset.univ.image p)))
    (hLwe : ∀ x ∈ openStarDiff K (Finset.univ.image p),
      Complex.exp (Lw x) = cornerNormal A' (g w) x / cornerNormal Au (g u) x)
    (hlw : ContinuousOn lw (openStarDiff K (Finset.univ.image p)))
    (hlwe : ∀ x ∈ openStarDiff K (Finset.univ.image p),
      Complex.exp (lw x) = sideCoord κ' σ' (cornerCoord A' (g w) x) / cornerNormal A' (g w) x)
    (hlvr : ∀ x ∈ openStarDiff K (Finset.univ.image p),
      cornerCoord A (g v) x 3 = 0 → (lv x).im = 0)
    (hlwr : ∀ x ∈ openStarDiff K (Finset.univ.image p),
      cornerCoord A' (g w) x 3 = 0 → (lw x).im = 0)
    {c : ℂ} (hc : ∀ x ∈ openStarDiff K (Finset.univ.image p),
      Lw x - Lv x + lw x - lv x - Λ x = c)
    {ρ : ℝ} (hρ : ∀ P ∈ planePair K X (chartHalf g) v w (Finset.univ.image p),
      edgeRotation A' (g w) κ' σ' Ψ Λ P = ρ) :
    2 * π * sideTurns K X (chartHalf g) ν Ψ v w (Finset.univ.image p) =
      2 * (ρ + c.im) + cornerPhase K X g (Finset.univ.image p) v Lv -
        cornerPhase K X g (Finset.univ.image p) w Lw := by
  set t := Finset.univ.image p
  set Ω := openStarDiff K t
  set zu := cornerNormal Au (g u)
  have ht : t ∈ (restrict K X).faces := hp.2
  have ht3 : t.card = 3 := by simp [t, Finset.card_image_of_injective _ hp.1]
  have hvt : v ∈ t := by simpa [t] using hv
  have hwt : w ∈ t := by simpa [t] using hw
  have hvX := mem_of_mem_range hp hv
  have hwX := mem_of_mem_range hp hw
  have het : ({v, w} : Finset E) ⊆ t :=
    Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hwt)
  have he : ({v, w} : Finset E) ∈ (restrict K X).faces :=
    (restrict K X).down_closed ht het (Finset.insert_nonempty _ _)
  have hne := K.nonempty_of_mem_faces ht.1
  have hpieceΩ : ∀ x ∈ levelPiece K X t, x ∈ Ω := fun x hx =>
    levelPiece_subset_openStarDiff h.fullSet_eq ht hx
  have hzu : ∀ x ∈ Ω, zu x ≠ 0 := fun x hx => (h.openStarDiff_spec hAu hp hu hx).2
  have hmid : ∀ {y : E} {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ}, y ∈ range p →
      IsCornerFrame X (g y) κ A p → ∀ x ∈ levelPiece K X t,
      x ∈ chartHalf g y true ∩ chartHalf g y false → cornerCoord A (g y) x 3 = 0 :=
    fun {y} _ _ hy hA x hx hm => (h.mem_middle_iff (mem_of_mem_range hp hy) hA.frame
      (h.openStarDiff_subset_image (mem_of_mem_range hp hy) (by simpa [t] using hy)
        (hpieceΩ x hx))).1 hm
  -- the two pairs
  have hbv := h.bijOn_fibrePoint_middle hp he het hvX
  have hbw := h.bijOn_fibrePoint_middle hp he het hwX
  obtain ⟨a, b, hab, habne, -, -⟩ := h.exists_planePoints hA hp hv ht3
  obtain ⟨a', b', hab', habne', -, -⟩ := h.exists_planePoints hA' hp hw ht3
  rw [inter_assoc] at hab hab'
  obtain ⟨P, hP, hPa⟩ := hbv.surjOn (show a ∈ _ by rw [hab]; exact mem_insert a _)
  obtain ⟨Q, hQ, hQb⟩ := hbv.surjOn (show b ∈ _ by rw [hab]; exact mem_insert_of_mem a rfl)
  have hPQ : P ≠ Q := fun e => habne (by rw [← hPa, ← hQb, e])
  have hpair : planePair K X (chartHalf g) v w t = {P, Q} := by
    refine Subset.antisymm (fun y hy => ?_) (insert_subset hP (singleton_subset_iff.2 hQ))
    rcases hab.subset (hbv.mapsTo hy) with e | e
    · exact .inl (hbv.injOn hy hP (e.trans hPa.symm))
    · exact .inr (hbv.injOn hy hQ (e.trans hQb.symm))
  obtain ⟨swap, hswap⟩ := hΨ.halves
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hend : ∀ y ∈ planePair K X (chartHalf g) v w t, Ψ 1 y ∈ levelFibre K X {v, w} ∩
      levelPiece K X t ∩ (chartHalf g w true ∩ chartHalf g w false) := fun y hy => by
    have ht' := (hswap true).subset ⟨y, ⟨hy.1.1, hy.2.1⟩, rfl⟩
    have hf' := (hswap false).subset ⟨y, ⟨hy.1.1, hy.2.2⟩, rfl⟩
    refine ⟨⟨ht'.1, hΨ.keeps t ⟨ht, hvt, ht3⟩ hwt 1 h1 hy.1⟩, ?_⟩
    cases swap
    exacts [⟨ht'.2, hf'.2⟩, ⟨hf'.2, ht'.2⟩]
  set P' := fibrePoint K t (Ψ 1 P)
  set Q' := fibrePoint K t (Ψ 1 Q)
  have hPm : P ∈ planePair K X (chartHalf g) v w t := hP
  have hQm : Q ∈ planePair K X (chartHalf g) v w t := hQ
  have hPQ' : P' ≠ Q' := fun e => hPQ ((hΨ.bijOn 1 h1).injOn hP.1.1 hQ.1.1
    (hbw.injOn (hend P hPm) (hend Q hQm) e))
  have hfib : levelFibre K X t ∩ (chartHalf g w true ∩ chartHalf g w false) = {P', Q'} := by
    refine (Subset.antisymm (insert_subset (hbw.mapsTo (hend P hPm))
      (singleton_subset_iff.2 (hbw.mapsTo (hend Q hQm)))) fun y hy => ?_).symm
    have hP' := hab'.subset (hbw.mapsTo (hend P hPm))
    have hQ' := hab'.subset (hbw.mapsTo (hend Q hQm))
    rcases hab'.subset hy with rfl | rfl <;> rcases hP' with e | e <;> rcases hQ' with e' | e'
    all_goals first
      | exact absurd (e.trans e'.symm) hPQ'
      | exact .inl e.symm
      | exact .inr e'.symm
  -- the turn of one point
  let γ : E → unitInterval → E := fun y τ => Ψ τ y
  have hγ : ∀ y ∈ planePair K X (chartHalf g) v w t, Continuous (γ y) ∧
      ∀ τ, γ y τ ∈ levelPiece K X t := fun y hy =>
    ⟨hΨ.continuousOn.comp_continuous (f := fun τ : unitInterval => ((τ : ℝ), y)) (by fun_prop)
      fun τ => ⟨τ.2, hy.1.1⟩, fun τ => hΨ.keeps t ⟨ht, hvt, ht3⟩ hwt τ τ.2 hy.1⟩
  let ω : E → unitInterval → ℂ := fun y τ => ν (fibrePoint K t (γ y τ))
  have hone : ∀ y ∈ planePair K X (chartHalf g) v w t,
      Continuous (ω y) ∧ (Complex.logChange (ω y)).im =
        ρ + c.im + (Lv (fibrePoint K t y)).im - (Lw (fibrePoint K t (Ψ 1 y))).im := by
    intro y hy
    obtain ⟨hc', hmem⟩ := hγ y hy
    have hS : Continuous fun τ => signedSide A' (g w) κ' σ' (γ y τ) :=
      ((h.continuousOn_signedSide hwX A' κ' σ').mono fun x hx =>
        h.openStarDiff_subset_image hwX hwt hx).comp_continuous hc' fun τ => hpieceΩ _ (hmem τ)
    have hne' : ∀ x ∈ Ω, signedSide A' (g w) κ' σ' x ≠ 0 := fun x hx => by
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 hσ') fun e => Complex.exp_ne_zero (lw x) ?_
      rw [hlwe x hx, e, zero_div]
    obtain ⟨ℓ, hℓ, hℓe⟩ := Complex.exists_continuous_log_of_ne_zero hS
      fun τ => hne' _ (hpieceΩ _ (hmem τ))
    let θ : unitInterval → ℂ := fun τ =>
      ℓ τ - Complex.log σ' - lw (γ y τ) - Lw (γ y τ)
    have hθe : ∀ τ, Complex.exp (θ τ) = zu (γ y τ) := fun τ => by
      have hx := hpieceΩ _ (hmem τ)
      have := (h.openStarDiff_spec hA' hp hw hx).2
      have := hzu _ hx
      have hsc := right_ne_zero_of_mul (hne' _ hx)
      simp only [θ]
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub,
        Complex.exp_log (Complex.ofReal_ne_zero.2 hσ'), hℓe, hlwe _ hx, hLwe _ hx]
      simp only [signedSide]
      have := Complex.ofReal_ne_zero.2 hσ'
      field_simp
    have hθc : Continuous θ := ((hℓ.sub continuous_const).sub (hlw.comp_continuous hc'
      fun τ => hpieceΩ _ (hmem τ))).sub (hLw.comp_continuous hc' fun τ => hpieceΩ _ (hmem τ))
    have hωe : ∀ τ, Complex.exp ((θ τ).im * Complex.I) = ω y τ := fun τ => by
      have hz := (fibrePoint_spec ht.2 hne (hmem τ)).1
      simp only [ω]
      rw [hν _ hz, show zu (fibrePoint K t (γ y τ)) = zu (γ y τ) from
        h.cornerNormal_fibrePoint hAu hp hu (hmem τ)]
      show _ = zu (γ y τ) / (‖zu (γ y τ)‖ : ℝ)
      rw [← hθe τ, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
      congr 1
      apply Complex.ext <;> simp
    have hθI : Continuous fun τ => ((θ τ).im : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hθc)).mul continuous_const
    refine ⟨(show ω y = fun τ => Complex.exp ((θ τ).im * Complex.I) from
      funext fun τ => (hωe τ).symm) ▸ hθI.cexp, ?_⟩
    rw [Complex.logChange_eq hθI hωe]
    have hρy := hρ y hy
    simp only [edgeRotation] at hρy
    rw [Complex.logChange_eq hℓ hℓe, Complex.sub_im] at hρy
    have hc0 := congrArg Complex.im (hc y (hpieceΩ y hy.1.2))
    simp only [Complex.sub_im, Complex.add_im] at hc0
    have r1 := hlwr _ (hpieceΩ _ (hend y hy).1.2) (hmid hw hA' _ (hend y hy).1.2 (hend y hy).2)
    have r0 := hlvr _ (hpieceΩ y hy.1.2) (hmid hv hA y hy.1.2 hy.2)
    rw [h.log_fibrePoint hp hu hAu hv hA hLv hLve hy.1.2,
      h.log_fibrePoint hp hu hAu hw hA' hLw hLwe (hend y hy).1.2]
    have e0 : γ y 0 = y := by simp [γ, hΨ.zero y hy.1.1]
    have e1 : γ y 1 = Ψ 1 y := by simp [γ]
    simp [θ, e0, e1]
    linarith
  -- both points
  have hprod : (fun τ : unitInterval => (pairAngle K X (chartHalf g) ν Ψ v w t τ : ℂ)) =
      fun τ => ω P τ * ω Q τ := funext fun τ => by
    rw [pairAngle, hpair, finprod_mem_pair hPQ, Circle.coe_mul]
  have h0 : ∀ y τ, ω y τ ≠ 0 := fun y τ => Circle.coe_ne_zero _
  rw [sideTurns, hprod, Complex.logChange_mul (hone P hPm).1 (h0 P) (hone Q hQm).1 (h0 Q),
    Complex.add_im, (hone P hPm).2, (hone Q hQm).2, cornerPhase, cornerPhase, hfib, hab,
    finsum_mem_pair hPQ', finsum_mem_pair habne, hPa, hQb]
  field_simp
  ring

end Canon.ShadowRow

end
