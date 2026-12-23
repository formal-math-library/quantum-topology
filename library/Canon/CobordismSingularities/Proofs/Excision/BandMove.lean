import Canon.CobordismSingularities.Proofs.Excision.ConfigMoved
import Canon.CobordismSingularities.Proofs.Excision.ConfigStrata
import Canon.CobordismSingularities.Proofs.Excision.LinkVectors
import Canon.CobordismSingularities.Proofs.Excision.Product

/-!
# Moves of the times keep the band

Let a move of the times depend near the heights only on the time, the parameter and a feature
which within the band sees only the point of the collar.  It then takes the points over one point
of the collar to those over one point of the collar.  Its derivative kills the vectors of the link
and takes one value on a vector at all these points, so it moves the frame of the collar factor
and keeps the vectors of the link: the band of a moved configuration is the fixed one.

## Main definitions

* `CobordismSingularities.Excision.IsBandFeature n k Φ`: the features.

## Main results

* `CobordismSingularities.Excision.isBandFeature_configFeature`: adapted coordinates are such.
* `CobordismSingularities.Excision.IsConfig.foldConfig_mem`: folded points are points.
* `CobordismSingularities.Excision.IsBand.moveWeighted`: the moved family has the band.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.Generic (Move)
open CobordismSingularities.Generic (IsFeatureMove)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Excision

variable {n k N m l : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {E : Type}

/-- A feature of positions which, where the top radial is at most one, sees only the point of the
collar: the absolute top radial and the body coordinates of the deepest stratum. -/
def IsBandFeature (n k : ℕ) {E : Type} (Φ : (Fin N → ℝ) → E) : Prop :=
  ∀ y y' : ℕ → ℝ,
    (∀ p ∈ collarCoords k, fold 1 (coordPart n y) p = fold 1 (coordPart n y') p) →
      |coordPart n y 0| ≤ 1 → Φ (fun q ↦ y q) = Φ (fun q ↦ y' q)

/-- The adapted coordinates form a feature of the band once its collar reaches one at the
deepest stratum. -/
theorem isBandFeature_configFeature {M : ℕ} {d e : ℕ → ℝ} (he : 1 ≤ e (k + 1)) :
    IsBandFeature n k (configFeature (k + 1) d e n M) := fun y y' h hr ↦ by
  have h0 := h 0 (mem_insert 0 _)
  simp only [fold, zero_lt_one, if_true] at h0
  refine Generic.evenCoords_eq_of_collar (i := k + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    (zero_lt_one.trans_le he) (fun p hp ↦ ?_) ?_ ?_ ?_
  · have hpk : k + 1 ≤ (p : ℕ) := by rcases hp with ⟨_, h'⟩ | ⟨h', -⟩ <;> omega
    have := h p (mem_insert_of_mem _ (Or.inr ⟨hpk, (hp.resolve_left fun h' ↦ by omega).2⟩))
    simpa [fold, coordPart, show ¬ (p : ℕ) < 1 by omega] using this
  all_goals simp only [Nat.sub_self, HigherBord.extendZero, Generic.squareFin]
  all_goals by_cases hM : 0 < M
  all_goals simp only [hM, dite_true, dite_false, Nat.succ_pos', if_true, Fin.val_natAdd]
  · exact le_trans ((sq_le_one_iff_abs_le_one (coordPart n y 0)).2 hr) he
  · exact zero_le_one.trans he
  · exact le_trans ((sq_le_one_iff_abs_le_one (coordPart n y' 0)).2 (h0 ▸ hr)) he
  · exact zero_le_one.trans he
  · rw [show (y (n + 2 + 0) : ℝ) ^ 2 = y' (n + 2 + 0) ^ 2 from (sq_eq_sq_iff_abs_eq_abs _ _).2 h0]

/-- Adding a lifted vector to a point adds the vector to its coordinates. -/
theorem coordPart_add_smul (y : ℕ → ℝ) (τ : ℝ) (v : Ambient n) (p : ℕ) :
    coordPart n (y + τ • (liftVector v).1) p = coordPart n y p + τ * v.1 p := by
  simp [coordPart, liftVector]

/-- On the collar coordinates all folds of a point of the strata of codimension at most `k`
agree. -/
theorem fold_eq_fold_one {c : ℕ} (hc : 1 ≤ c) (hc' : c ≤ k + 1) {p : ℕ} (hp : p ∈ collarCoords k)
    (x : ℕ → ℝ) : fold c x p = fold 1 x p := by
  rcases mem_insert_iff.1 hp with rfl | hp'
  · simp [fold, show 0 < c by omega]
  · have h : k + 1 ≤ p := by rcases hp' with h | ⟨h, -⟩ <;> omega
    simp [fold, show ¬ p < c by omega, show ¬ p < 1 by omega]

/-- Two points lie over one point of the collar exactly when they have the same folded collar
coordinates, time and parameter. -/
theorem collarPoint_eq_iff {p q : Point n l} :
    collarPoint k q = collarPoint k p ↔
      (∀ r ∈ collarCoords k, fold 1 (coordPart n q.1.1) r = fold 1 (coordPart n p.1.1) r) ∧
        q.1.2 = p.1.2 ∧ q.2 = p.2 := by
  refine ⟨fun e ↦ ⟨fun r hr ↦ ?_, (congrArg (fun w : Point n l ↦ w.1.2) e :),
    (congrArg Prod.snd e :)⟩, fun ⟨h, ht, hs⟩ ↦ Prod.ext (Prod.ext (indicator_congr h) ht) hs⟩
  have := congrArg (fun w : Point n l ↦ w.1.1 r) e
  simpa [collarPoint, indicator_of_mem hr] using this

/-- Within `[-1, 1]` a line can be followed to one side. -/
theorem exists_oneSided {r v : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 1) : ∃ S : Set ℝ,
    UniqueDiffWithinAt ℝ S 0 ∧ (0 : ℝ) ∈ S ∧ ∀ᶠ τ in 𝓝[S] 0, |r + τ * v| ≤ 1 := by
  have hc : Continuous fun τ : ℝ ↦ r + τ * v := by fun_prop
  have hlow : ∀ᶠ τ in 𝓝 (0 : ℝ), -1 < r + τ * v :=
    continuousAt_const.eventually_lt hc.continuousAt (by simpa using (by linarith : -1 < r))
  rcases le_or_gt v 0 with hv | hv
  · refine ⟨Ici 0, uniqueDiffOn_Ici 0 0 self_mem_Ici, self_mem_Ici, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hlow, self_mem_nhdsWithin] with τ h hτ
    exact abs_le.2 ⟨h.le, by linarith [mul_nonpos_of_nonneg_of_nonpos (mem_Ici.1 hτ) hv]⟩
  · refine ⟨Iic 0, uniqueDiffOn_Iic 0 0 self_mem_Iic, self_mem_Iic, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hlow, self_mem_nhdsWithin] with τ h hτ
    exact abs_le.2 ⟨h.le, by linarith [mul_nonpos_of_nonpos_of_nonneg (mem_Iic.1 hτ) hv.le]⟩

/-- The folded copy of a point of a configuration is a point. -/
theorem IsConfig.foldConfig_mem {X : SingularityShape n k}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a} (hσ : IsConfig σ)
    (q : σ.family.total) :
    ((foldConfig n (k - codim (value σ q)) q.1.1.1, q.1.1.2), q.1.2) ∈ σ.family.total := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
  have hst := (hσ β).standIn q hβ
  have e : ∀ r, r < n + 2 → foldConfig n (k - codim (value σ q)) q.1.1.1 r = q.1.1.1 r :=
    fun r hr ↦ if_pos hr
  refine σ.family.mem_total_of_mem_part ((hσ β).invariant q hβ _
    ⟨(e 0 (by omega)).trans hst.tag, ?_,
      fun r hr hr' ↦ (e r hr').trans (hst.rest r hr hr')⟩ ?_).1
  · refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) hst.sphere
    by_cases hr : r + 1 < n + 2
    · rw [e _ hr]
    · simp only [foldConfig, if_neg hr, fold, coordPart]
      rw [show n + 2 + (r + 1 - (n + 2)) = r + 1 by omega]
      split <;> simp [sq_abs]
  · show fold _ (coordPart n (foldConfig n _ _)) = fold _ _
    rw [coordPart_foldConfig, fold_fold le_rfl]

section Move

variable {θ : BordismFamily n m K a.len} {F : Move n N (TopologicalSimplex a.len)}
  {Φ : (Fin N → ℝ) → E} {R : ℝ} {G : (Fin n → ℝ) × TopologicalSimplex a.len → E → Fin n → ℝ}

/-- Within the band the change of the times is decided by the time and the point of the
collar. -/
theorem change_eq_of_collar
    (hG : ∀ x s, ‖x.1‖ ≤ R + 1 → F.change (x, s) = (0, G (x.2, s) (Φ x.1)))
    (hΦ : IsBandFeature n k Φ) {y y' : ℕ → ℝ} (t : Fin n → ℝ) (s : TopologicalSimplex a.len)
    (hy : ‖(projLinear n N ((y, t) : Ambient n)).1‖ ≤ R + 1)
    (hy' : ‖(projLinear n N ((y', t) : Ambient n)).1‖ ≤ R + 1)
    (h : ∀ p ∈ collarCoords k, fold 1 (coordPart n y) p = fold 1 (coordPart n y') p)
    (hr : |coordPart n y 0| ≤ 1) :
    F.change (projLinear n N (y, t), s) = F.change (projLinear n N (y', t), s) := by
  rw [hG _ _ hy, hG _ _ hy']
  have e : Φ (projLinear n N ((y, t) : Ambient n)).1 =
      Φ (projLinear n N ((y', t) : Ambient n)).1 := hΦ y y' h hr
  rw [e]
  rfl

/-- **The derivative within the band.** At two points over one point of the collar vectors with
one time component and one component in the collar have equal derivatives. -/
theorem fibreDeriv_eq_of_collar
    (hG : ∀ x s, ‖x.1‖ ≤ R + 1 → F.change (x, s) = (0, G (x.2, s) (Φ x.1)))
    (hΦ : IsBandFeature n k Φ) {y y' : ℕ → ℝ} (t : Fin n → ℝ) (s : TopologicalSimplex a.len)
    (hy : ‖(projLinear n N ((y, t) : Ambient n)).1‖ ≤ R)
    (hy' : ‖(projLinear n N ((y', t) : Ambient n)).1‖ ≤ R)
    (heq : ∀ p ∈ collarCoords k, coordPart n y p = coordPart n y' p)
    (hr₀ : 0 ≤ coordPart n y 0) (hr : coordPart n y 0 ≤ 1) (v v' : Ambient n) (ht : v.2 = v'.2)
    (hv : ∀ p ∈ collarCoords k, v.1 p = v'.1 p) :
    fibreDeriv F.change (projLinear n N (y, t), s) (projLinear n N (liftVector v)) =
      fibreDeriv F.change (projLinear n N (y', t), s) (projLinear n N (liftVector v')) := by
  have hlin : ∀ (z : ℕ → ℝ) (u : Ambient n) (τ : ℝ),
      projLinear n N ((z, t) : Ambient n) + τ • projLinear n N (liftVector u) =
        projLinear n N ((z + τ • (liftVector u).1, t + τ • u.2) : Ambient n) := fun z u τ ↦ by
    rw [← map_smul, ← map_add]
    rfl
  have hder : ∀ (z : ℕ → ℝ) (u : Ambient n) (S : Set ℝ),
      HasDerivWithinAt (fun τ : ℝ ↦ F.change
          (projLinear n N ((z, t) : Ambient n) + τ • projLinear n N (liftVector u), s))
        (fibreDeriv F.change (projLinear n N (z, t), s) (projLinear n N (liftVector u))) S 0 := by
    intro z u S
    have hd := ((F.isSmoothAlongFibres.1 (projLinear n N (z, t), s) trivial).differentiableAt
      (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦
        projLinear n N ((z, t) : Ambient n) + τ • projLinear n N (liftVector u))
        (projLinear n N (liftVector u)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (projLinear n N (liftVector u))).const_add
        (projLinear n N ((z, t) : Ambient n))
    exact (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).hasDerivWithinAt
  obtain ⟨S, hS, h0S, hev⟩ := exists_oneSided (v := v.1 0) hr₀ hr
  have hnorm : ∀ (z : ℕ → ℝ) (u : Ambient n), ‖(projLinear n N ((z, t) : Ambient n)).1‖ ≤ R →
      ∀ᶠ τ in 𝓝 (0 : ℝ), ‖(projLinear n N
        ((z + τ • (liftVector u).1, t + τ • u.2) : Ambient n)).1‖ ≤ R + 1 := fun z u hz ↦ by
    have hc : Continuous fun τ : ℝ ↦
        ‖(projLinear n N ((z, t) : Ambient n) + τ • projLinear n N (liftVector u)).1‖ := by
      fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (show _ < R + 1 by simpa using hz.trans_lt (lt_add_one R))] with τ hτ
    rw [hlin] at hτ
    exact hτ.le
  have hall : ∀ᶠ τ in 𝓝[S] 0,
      F.change (projLinear n N ((y, t) : Ambient n) + τ • projLinear n N (liftVector v), s) =
        F.change
          (projLinear n N ((y', t) : Ambient n) + τ • projLinear n N (liftVector v'), s) := by
    filter_upwards [hev, nhdsWithin_le_nhds (hnorm y v hy),
      nhdsWithin_le_nhds (hnorm y' v' hy')] with τ hτ h₁ h₂
    rw [hlin, hlin]
    rw [← ht] at h₂ ⊢
    refine change_eq_of_collar hG hΦ (t + τ • v.2) s h₁ h₂ (fun p hp ↦ ?_) ?_
    · simp only [fold, coordPart_add_smul, heq p hp, hv p hp]
    · rwa [coordPart_add_smul]
  exact ((((hder y v S).congr_of_eventuallyEq (hall.mono fun _ e ↦ e.symm)
    (hall.self_of_nhdsWithin h0S).symm).derivWithin hS).symm.trans
      ((hder y' v' S).derivWithin hS) :)

/-- At a point over one point of the collar with another, the derivative of the move keeps the
vectors of the link and is that at the other point on the collar. -/
theorem movedVector_add_of_collar
    (hG : ∀ x s, ‖x.1‖ ≤ R + 1 → F.change (x, s) = (0, G (x.2, s) (Φ x.1)))
    (hΦ : IsBandFeature n k Φ) {y y' : ℕ → ℝ} (t : Fin n → ℝ) (s : TopologicalSimplex a.len)
    (hy : ‖(projLinear n N ((y, t) : Ambient n)).1‖ ≤ R)
    (hy' : ‖(projLinear n N ((y', t) : Ambient n)).1‖ ≤ R)
    (heq : ∀ p ∈ collarCoords k, coordPart n y p = coordPart n y' p)
    (hr₀ : 0 ≤ coordPart n y 0) (hr : coordPart n y 0 ≤ 1) {u : ℕ → ℝ}
    (hu : ∀ p ∈ collarCoords k, u p = 0) (C : Ambient n) :
    movedVector F ((y, t), s) ((u, (0 : Fin n → ℝ)) + C) =
      (u, (0 : Fin n → ℝ)) + movedVector F ((y', t), s) C := by
  refine Prod.ext rfl ?_
  show (0 : Fin n → ℝ) + C.2 + (fibreDeriv F.change (projLinear n N (y, t), s)
      (projLinear n N (liftVector ((u, (0 : Fin n → ℝ)) + C)))).2 =
    0 + (C.2 + (fibreDeriv F.change (projLinear n N (y', t), s)
      (projLinear n N (liftVector C))).2)
  rw [fibreDeriv_eq_of_collar hG hΦ t s hy hy' heq hr₀ hr ((u, (0 : Fin n → ℝ)) + C) C
    (zero_add _) fun p hp ↦ by simp [hu p hp], zero_add, zero_add]

/-- Within the band a feature move takes points over one point of the collar, and no others, to
points over one point of the collar. -/
theorem collarPoint_apply_eq_iff (hF : IsFeatureMove Φ θ F)
    (hG : ∀ x s, ‖x.1‖ ≤ R + 1 → F.change (x, s) = (0, G (x.2, s) (Φ x.1)))
    (hΦ : IsBandFeature n k Φ) {p q : Point n a.len} (hp : ‖(projLinear n N p.1).1‖ ≤ R + 1)
    (hq : ‖(projLinear n N q.1).1‖ ≤ R + 1) (hr : |coordPart n p.1.1 0| ≤ 1) :
    collarPoint k (F.apply q) = collarPoint k (F.apply p) ↔
      collarPoint k q = collarPoint k p := by
  rw [collarPoint_eq_iff, collarPoint_eq_iff, apply_eq hF, apply_eq hF]
  simp only [timeChange, ← projLinear_point]
  obtain ⟨⟨y, t⟩, s⟩ := p
  obtain ⟨⟨y', t'⟩, s'⟩ := q
  have key : ∀ τ r, (∀ c ∈ collarCoords k, fold 1 (coordPart n y') c = fold 1 (coordPart n y) c) →
      F.change (projLinear n N ((y, τ) : Ambient n), r) =
        F.change (projLinear n N ((y', τ) : Ambient n), r) :=
    fun τ r he ↦ change_eq_of_collar hG hΦ τ r hp hq (fun c hc ↦ (he c hc).symm) hr
  refine and_congr_right fun he ↦ ⟨?_, ?_⟩
  · rintro ⟨ht, rfl : s' = s⟩
    refine ⟨?_, rfl⟩
    simp only [← key t' s' he] at ht
    refine (congrArg Prod.snd (F.injective s' (a₁ := projLinear n N ((y, t') : Ambient n))
      (a₂ := projLinear n N ((y, t) : Ambient n)) (Prod.ext ?_ ht)) :)
    simp only [Prod.fst_add, hF.change_fst, add_zero]
    rfl
  · rintro ⟨rfl : t' = t, rfl : s' = s⟩
    exact ⟨by simp only [key t' s' he], rfl⟩

end Move

variable {X : SingularityShape n (k + 1)}
  {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
  {F : Move n N (TopologicalSimplex a.len)} {Φ : (Fin N → ℝ) → E}

/-- **The band is kept.** A configuration with the band moved by the times through a feature of
the band has the band. -/
theorem IsBand.moveWeighted (hσ : IsBand σ) (hc : IsConfig (forgetBand σ)) (h : F.Fits σ.1)
    (hF : IsFeatureMove Φ σ.1 F) (hΦ : IsBandFeature n k Φ) :
    IsBand (Excision.moveWeighted σ h) := by
  obtain ⟨R, G, hR, hG⟩ := hF.factor
  let old : h.moveFamily.total → σ.family.total := h.oldPoint
  have hold : ∀ p, F.apply (old p).1 = p.1 := fun p ↦ F.homeo.apply_symm_apply p.1
  have hbound : ∀ p : Point n a.len, p ∈ σ.family.total → ‖(projLinear n N p.1).1‖ ≤ R :=
    fun p hp ↦ hR _ p.2 (by rwa [inclPoint_projLinear (h.chart.zero p hp)])
  have hbound' : ∀ p : σ.family.total, ‖(projLinear n N p.1.1).1‖ ≤ R + 1 := fun p ↦
    (hbound _ p.2).trans (le_add_of_nonneg_right zero_le_one)
  have hy : ∀ p, p.1.1.1 = (old p).1.1.1 := fun p ↦ by
    rw [← hold p, apply_eq hF]
  have hcod : ∀ p, codim (value (Excision.moveWeighted σ h) p).1 = codim (value σ (old p)).1 :=
    fun _ ↦ rfl
  have hcol : ∀ p q, |coordPart n (old p).1.1.1 0| ≤ 1 →
      (collarPoint k q.1 = collarPoint k p.1 ↔
        collarPoint k (old q).1 = collarPoint k (old p).1) := fun p q hr ↦ by
    rw [← collarPoint_apply_eq_iff hF hG hΦ (hbound' _) (hbound' _) hr, hold, hold]
  have hpart : ∀ β (p : h.moveFamily.total),
      p.1 ∈ h.moveFamily.part β ↔ (old p).1 ∈ σ.family.part β := fun β p ↦ by
    refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun hp ↦ ⟨_, hp, hold p⟩⟩
    obtain rfl : (old p).1 = q := F.homeo.injective ((hold p).trans hqp.symm)
    exact hq
  have hmove : ∀ q : σ.family.total, ∃ p : h.moveFamily.total, old p = q := fun q ↦
    ⟨⟨_, (h.total_moveFamily).symm ▸ mem_image_of_mem F.apply q.2⟩,
      Subtype.ext (F.homeo.injective (hold _))⟩
  have hfold : ∀ q : σ.family.total,
      ‖(projLinear n N ((foldConfig n (k + 1 - codim (value σ q).1) q.1.1.1, q.1.1.2) :
        Ambient n)).1‖ ≤ R := fun q ↦
    hbound ((foldConfig n (k + 1 - codim (value σ q).1) q.1.1.1, q.1.1.2), q.1.2)
      (hc.foldConfig_mem q)
  refine ⟨fun p hp hr ↦ ?_, fun p q hp hq hr e β hβ ↦ ?_, fun p q hp hr e x hx ↦ ?_,
    fun p hp ↦ hσ.off (old p) ?_⟩
  · rw [hcod] at hp
    rw [hy p] at hr
    obtain ⟨x, f, hf, hall, hex⟩ := hσ.product (old p) hp hr
    let qp : Point n a.len :=
      ((foldConfig n (k + 1 - codim (value σ (old p)).1) (old p).1.1.1, (old p).1.1.2),
        (old p).1.2)
    let L := movedMap F qp
    have hf' : IsCollarFrame k fun d ↦ L (f d) := fun d ↦
      ⟨(hf d).1, fun hd ↦ by
        show L (f d) = 0
        rw [(hf d).2 hd, map_zero]⟩
    -- the frames of the old and the new points over the collar point
    have hvec : ∀ q : σ.family.total, collarPoint k q.1 = collarPoint k (old p).1 →
        codim (value σ q).1 ≤ k → ∀ (u : ℕ → ℝ) (C : Ambient n),
          movedVector F ((foldConfig n (k + 1 - codim (value σ q).1) q.1.1.1, q.1.1.2), q.1.2)
            ((linkEmb (k + 1) k u, (0 : Fin n → ℝ)) + C) =
            (linkEmb (k + 1) k u, (0 : Fin n → ℝ)) + L C := fun q e hq u C ↦ by
      obtain ⟨he, ht, hs⟩ := collarPoint_eq_iff.1 e
      rw [ht, hs]
      have hcoord : ∀ r ∈ collarCoords k,
          coordPart n (foldConfig n (k + 1 - codim (value σ q).1) q.1.1.1) r =
            fold 1 (coordPart n (old p).1.1.1) r := fun r hr ↦ by
        rw [coordPart_foldConfig, fold_eq_fold_one (by omega) (by omega) hr, he r hr]
      have h0 := hcoord 0 (mem_insert 0 _)
      rw [show fold 1 (coordPart n (old p).1.1.1) 0 = |coordPart n (old p).1.1.1 0| by
        simp [fold]] at h0
      exact movedVector_add_of_collar hG hΦ (old p).1.1.2 (old p).1.2 (u := linkEmb (k + 1) k u)
        (hfold q) (hfold (old p))
        (fun r hr ↦ by
          rw [hcoord r hr, coordPart_foldConfig]
          exact (fold_eq_fold_one (by omega) (by omega) hr _).symm)
        (h0 ▸ abs_nonneg _) (h0.le.trans hr) (fun r hr ↦ linkEmb_apply_of_mem_collarCoords u hr) C
    have hcomb : ∀ (b : ℝ) (w : EuclideanSpace ℝ (Fin (n - (k + 1)))),
        L ((if h : n - (k + 1) < n then b • f ⟨n - (k + 1), h⟩ else 0) +
            ∑ r, w r • f (r.castLE (Nat.sub_le _ _))) =
          (if h : n - (k + 1) < n then b • L (f ⟨n - (k + 1), h⟩) else 0) +
            ∑ r, w r • L (f (r.castLE (Nat.sub_le _ _))) := fun b w ↦ by
      rw [map_add, map_sum, apply_dite L]
      simp only [map_smul, map_zero]
    refine ⟨x, fun d ↦ L (f d), hf', fun q e hq ↦ ?_, fun z hz ↦ ?_⟩
    · have e₀ := (hcol p q hr).1 e
      rw [hcod] at hq
      obtain ⟨⟨w, hw, j, zE, hE, h₁, h₂, h₃⟩, hband⟩ := hall (old q) e₀ hq
      obtain rfl := hw
      refine ⟨⟨_, rfl, j, zE, hE, ?_, h₂, fun d ↦ ?_⟩, by rw [hy p]; exact hband⟩
      · refine Prod.ext (Prod.ext ?_ (congrArg (fun w : Point n a.len ↦ w.1.2) e :))
          (congrArg (fun w : Point n a.len ↦ w.2) e :)
        refine Eq.trans ?_ ((congrArg (fun w : Point n a.len ↦ w.1.1) h₁).trans ?_)
        · show foldedCoord q.1.1.1 _ = _
          rw [hy q]
          rfl
        · show _ + (collarPoint k (old p).1).1.1 = _ + (collarPoint k p.1).1.1
          simp only [collarPoint, hy p]
      · split_ifs with hd
        · obtain ⟨zE', hE', hxE, hsnd, b, w, hlink, he⟩ := (dif_pos hd).mp (h₃ d)
          refine ⟨zE', hE', hxE, hsnd, b, w, hlink, ?_⟩
          show movedVector F _ ((value σ (old q)).1.2 d) = _
          rw [show (value σ (old q)).1.2 d = _ from he, ← hcomb]
          exact hvec (old q) e₀ hq _ _
        · show movedVector F _ ((value σ (old q)).1.2 d) = 0
          rw [show (value σ (old q)).1.2 d = 0 from (dif_neg hd).mp (h₃ d)]
          exact map_zero (movedMap F _)
    · obtain ⟨w, rfl, j, zE, hE, h₁, h₂, h₃⟩ := hz
      -- the vectors before the move
      have hvecs : ∀ d : Fin n, ∃ e : Ambient n,
          (if hd : (d : ℕ) < n - (j : ℕ) then IsLinkVector x j zE.1.1 f ⟨d, hd⟩ e else e = 0) ∧
          ∀ q : σ.family.total, collarPoint k q.1 = collarPoint k (old p).1 →
            codim (value σ q).1 ≤ k → movedVector F ((foldConfig n
              (k + 1 - codim (value σ q).1) q.1.1.1, q.1.1.2), q.1.2) e = z.2.2 d := by
        intro d
        by_cases hd : (d : ℕ) < n - (j : ℕ)
        · obtain ⟨zE', hE', hxE, hsnd, b, v, hlink, he⟩ := (dif_pos hd).mp (h₃ d)
          refine ⟨_, (dif_pos hd).mpr ⟨zE', hE', hxE, hsnd, b, v, hlink, rfl⟩, fun q e hq ↦ ?_⟩
          rw [he, ← hcomb]
          exact hvec q e hq _ _
        · refine ⟨0, (dif_neg hd).mpr rfl, fun q _ _ ↦ ?_⟩
          rw [(dif_neg hd).mp (h₃ d)]
          exact map_zero (movedMap F _)
      choose e₀ he₀ hmv using hvecs
      obtain ⟨q₀, hq₀, hq₀z⟩ := hex
        (((linkEmb (k + 1) k zE.1.1.1 + (collarPoint k (old p).1).1.1, (old p).1.1.2),
          (old p).1.2), (z.2.1, e₀))
        ⟨_, rfl, j, zE, hE, rfl, h₂, he₀⟩
      obtain ⟨q, rfl⟩ := hmove q₀
      have hv : (value σ (old q)).1 = (z.2.1, e₀) := congrArg Prod.snd hq₀z
      have hq : codim (value σ (old q)).1 ≤ k := by
        rw [hv]
        show (z.2.1.ofTopology.1 : ℕ) ≤ k
        rw [h₂]
        exact Nat.lt_succ_iff.1 j.isLt
      have e := (hcol p q hr).2 hq₀
      refine ⟨q, e, Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_⟩
      · refine Eq.trans ?_ ((congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.1)
          hq₀z).trans ?_)
        · show foldedCoord q.1.1.1 _ = _
          rw [hy q]
          rfl
        · rw [h₁]
          show _ + (collarPoint k (old p).1).1.1 = _ + (collarPoint k p.1).1.1
          simp only [collarPoint, hy p]
      · show q.1.1.2 = _
        rw [h₁]
        exact (congrArg (fun w : Point n a.len ↦ w.1.2) e :)
      · show q.1.2 = _
        rw [h₁]
        exact (congrArg (fun w : Point n a.len ↦ w.2) e :)
      · refine Prod.ext (congrArg Prod.fst hv :) (funext fun d ↦ ?_)
        show movedVector F _ ((value σ (old q)).1.2 d) = _
        rw [show (value σ (old q)).1.2 d = e₀ d by rw [hv]]
        exact hmv d (old q) hq₀ hq
  · rw [hcod] at hp hq
    rw [hy p] at hr
    exact (hpart β q).2 (hσ.part (old p) (old q) hp hq hr
      ((hcol p q hr).1 e) β ((hpart β p).1 hβ))
  · rw [hcod] at hp
    rw [hy p] at hr
    exact hσ.wall (old p) (old q) hp hr
      ((hcol p q (by rw [hr, abs_zero]; exact zero_le_one)).1 e) x hx
  · rw [hcod, hy p] at hp
    exact hp

end CobordismSingularities.Excision
