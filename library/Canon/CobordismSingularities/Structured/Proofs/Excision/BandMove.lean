import Canon.CobordismSingularities.Proofs.Excision.BandMove
import Canon.CobordismSingularities.Structured.Proofs.Excision.AllowedClasses
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigMoved

/-!
# Moves of the times keep the band of structured configurations

A move by a feature of the band takes the points over one point of the collar to those over one
point of the collar and has one derivative at all of them, which fixes the offsets of the walls.
Near the wall a feature of configurations sees only the point below, so the class recorded there
moves with that point.  So the band of a moved configuration is the fixed one.

## Main results

* `CobordismSingularities.Structured.Excision.IsBand.moveBand`: the moved family has the band.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.Generic (Move)
open CobordismSingularities.Generic (IsFeatureMove)
open CobordismSingularities.Excision (coordPart fold foldConfig movedMap collarCoords
  collarPoint collarPoint_eq_iff collarPoint_apply_eq_iff fold_eq_fold_one restrictCoords
  IsBandFeature IsConfigFeature apply_eq exists_bound coordPart_foldConfig timeChange
  movedVector_add_of_collar)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k m N : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {E : Type}

/-- The folded copy of a point of a configuration is a point. -/
theorem IsConfig.foldConfig_mem {Y : ConfigShape n k}
    {τ : StructuredFamily (fieldStructure (configType Y)) m K a} (hkn : k ≤ n) (hτ : IsConfig τ)
    (q : τ.family.total) :
    ((foldConfig n (k - codim (value τ q)) q.1.1.1, q.1.1.2), q.1.2) ∈ τ.family.total := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
  exact τ.family.mem_total_of_mem_part ((hτ β).exists_foldConfig hkn hβ).choose

/-- A moved class has the moved representatives. -/
theorem exists_of_mapClass_eq {Y : ConfigShape n k} {j : Fin (k + 1)}
    {T : Ambient n →ₗ[ℝ] Ambient n} {y : StratumValue Y j} {r : StratumRep Y j}
    (h : mapClass T y = Quotient.mk _ r) : ∃ r₀, y = Quotient.mk _ r₀ ∧ r₀.mapVec T = r := by
  obtain ⟨r₀, h₁, h₂⟩ := exists_mapValueVec_eq (v := (⟨j, y⟩ : ConfigValue Y))
    (show mapValueVec T ⟨j, y⟩ = mkValue j r from Sigma.ext rfl (heq_of_eq h))
  exact ⟨r₀, eq_of_heq (Sigma.ext_iff.1 h₁).2, h₂⟩

variable {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
  {F : Move n N (TopologicalSimplex a.len)} {Φ : (Fin N → ℝ) → E}

/-- The folded copy of a point of a family with a band. -/
def foldPt (σ : StructuredFamily (fieldStructure (bandType X)) m K a) (q : σ.family.total) :
    Point n a.len :=
  ((foldConfig n (k + 1 - codim (value σ q).1) q.1.1.1, q.1.1.2), q.1.2)

/-- The folded copy depends continuously on the point. -/
theorem continuous_foldPt : Continuous (foldPt σ) := by
  have hdep : Continuous fun z : ℕ × (ℕ → ℝ) ↦ foldConfig n z.1 z.2 :=
    continuous_prod_of_discrete_left.2 continuous_foldConfig
  have hvalue := (σ.str : TangentField (bandType X) σ.family.total).continuous_value
  have hc : Continuous fun q : σ.family.total ↦ k + 1 - codim (value σ q).1 :=
    (continuous_of_discreteTopology (f := fun c : ℕ ↦ k + 1 - c)).comp
      (continuous_codim.comp (continuous_fst.comp hvalue))
  have hy : Continuous fun q : σ.family.total ↦ q.1.1.1 := by fun_prop
  exact (((hdep.comp (hc.prodMk hy))).prodMk (by fun_prop)).prodMk (by fun_prop)

/-- Folded copies over one point of the collar have its collar coordinates. -/
theorem coordPart_foldPt (hc : IsConfig (forgetBand σ)) {P q : σ.family.total}
    (e : collarPoint k q.1 = collarPoint k P.1) {r : ℕ} (hr : r ∈ collarCoords k) :
    coordPart n (foldPt σ q).1.1 r = fold 1 (coordPart n P.1.1.1) r := by
  obtain ⟨he, -, -⟩ := collarPoint_eq_iff.1 e
  show coordPart n (foldConfig n _ q.1.1.1) r = _
  rw [coordPart_foldConfig]
  by_cases hqk : codim (value σ q).1 ≤ k
  · rw [fold_eq_fold_one (by omega) (by omega) hr, he r hr]
  · have htop : k + 1 - codim (value σ q).1 = 0 := by
      have := codim_le (value σ q).1
      omega
    rw [htop, ← he r hr]
    rcases mem_insert_iff.1 hr with rfl | hr'
    · simp [fold, coordPart_zero_of_lt hc (p := q) (not_le.1 hqk)]
    · have : k + 1 ≤ r := by rcases hr' with h' | ⟨h', -⟩ <;> omega
      simp [fold, show ¬ r < 1 by omega]

/-- **One derivative over a point of the collar.** At the folded copies over one point of the
collar the move has one derivative, which fixes the vectors away from the collar. -/
theorem movedMap_foldPt (hkn : k + 1 ≤ n) (hc : IsConfig (forgetBand σ)) (h : F.Fits σ.1)
    (hF : IsFeatureMove Φ σ.1 F) (hΦ : IsBandFeature n k Φ) {P q : σ.family.total}
    (hr : |coordPart n P.1.1.1 0| ≤ 1)
    (e : collarPoint k q.1 = collarPoint k P.1) :
    movedMap F (foldPt σ q) = movedMap F (foldPt σ P) ∧
      ∀ u : ℕ → ℝ, (∀ r ∈ collarCoords k, u r = 0) →
        movedMap F (foldPt σ P) (u, 0) = (u, 0) := by
  obtain ⟨R, G, hR, hG⟩ := hF.factor
  have hbound : ∀ q : σ.family.total, ‖(projLinear n N (foldPt σ q).1).1‖ ≤ R := fun q ↦ by
    have hm : foldPt σ q ∈ σ.family.total := hc.foldConfig_mem hkn q
    exact hR _ (foldPt σ q).2 (by rwa [inclPoint_projLinear (h.chart.zero _ hm)])
  have hkey : ∀ q : σ.family.total, collarPoint k q.1 = collarPoint k P.1 →
      ∀ u : ℕ → ℝ, (∀ r ∈ collarCoords k, u r = 0) → ∀ C : Ambient n,
        movedMap F (foldPt σ q) ((u, (0 : Fin n → ℝ)) + C) =
          (u, (0 : Fin n → ℝ)) + movedMap F (foldPt σ P) C := fun q e u hu C ↦ by
    obtain ⟨-, ht, hs⟩ := collarPoint_eq_iff.1 e
    have h0 : coordPart n (foldPt σ q).1.1 0 = |coordPart n P.1.1.1 0| :=
      (coordPart_foldPt hc e (mem_insert 0 _)).trans (by simp [fold])
    have hpt : foldPt σ q = (((foldPt σ q).1.1, P.1.1.2), P.1.2) :=
      Prod.ext (Prod.ext rfl ht) hs
    rw [hpt]
    refine movedVector_add_of_collar hG hΦ P.1.1.2 P.1.2 (y' := (foldPt σ P).1.1) ?_
      (hbound P) (fun r hr ↦ ?_) (h0 ▸ abs_nonneg _) (h0.le.trans hr) hu C
    · have := hbound q
      rwa [hpt] at this
    · rw [coordPart_foldPt hc e hr, coordPart_foldPt hc rfl hr]
  refine ⟨LinearMap.ext fun C ↦ ?_, fun u hu ↦ ?_⟩
  · simpa [show ((0 : ℕ → ℝ), (0 : Fin n → ℝ)) = (0 : Ambient n) from rfl] using
      hkey q e 0 (fun _ _ ↦ rfl) C
  · simpa using hkey P rfl u hu 0

/-- The derivative at a copy fixes the offsets of the walls of the collar. -/
theorem movedMap_foldPt_offset (hkn : k + 1 ≤ n) (hc : IsConfig (forgetBand σ)) (h : F.Fits σ.1)
    (hF : IsFeatureMove Φ σ.1 F) (hΦ : IsBandFeature n k Φ) {P : σ.family.total}
    (hr : |coordPart n P.1.1.1 0| ≤ 1) {β : StratumRep X (Fin.last k).succ}
    (hβ : IsWalls (Fin.last k) β) (j : ℕ) :
    ∀ w ∈ β.walls j, movedMap F (foldPt σ P) (w.2.2, 0) = (w.2.2, 0) := fun w hw ↦
  (movedMap_foldPt hkn hc h hF hΦ (q := P) hr rfl).2 _ fun r hr ↦
    (hβ.support j w hw r (notMem_range_linkCoord_of_collar hr)).2

/-- The recorded class at a moved point. -/
theorem get_moveBand (h : F.Fits σ.1) (p : h.moveFamily.total) :
    (value (moveBand σ h) p).2.2.get =
      (value σ (h.oldPoint p)).2.2.get.map (mapClass (movedMap F (foldPt σ (h.oldPoint p)))) :=
  rfl

/-- The walls recorded at a moved point are recorded at the point. -/
theorem exists_of_get_moveBand (h : F.Fits σ.1) {p : h.moveFamily.total}
    {r : StratumRep X (Fin.last k).succ}
    (hr : (value (moveBand σ h) p).2.2.get = some (Quotient.mk _ r)) :
    ∃ r₀, (value σ (h.oldPoint p)).2.2.get = some (Quotient.mk _ r₀) ∧ r.frame = r₀.frame ∧
      r.walls = r₀.walls := by
  rw [get_moveBand] at hr
  obtain ⟨y, hy, hyr⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨r₀, rfl, rfl⟩ := exists_of_mapClass_eq hyr
  exact ⟨r₀, hy, rfl, rfl⟩

/-- Old points over one point of the collar are the moved ones over one. -/
theorem collarPoint_oldPoint_iff (h : F.Fits σ.1) (hF : IsFeatureMove Φ σ.1 F)
    (hΦ : IsBandFeature n k Φ) (p q : h.moveFamily.total)
    (hr : |coordPart n (h.oldPoint p).1.1.1 0| ≤ 1) :
    collarPoint k q.1 = collarPoint k p.1 ↔
      collarPoint k (h.oldPoint q).1 = collarPoint k (h.oldPoint p).1 := by
  obtain ⟨R, G, hR, hG⟩ := hF.factor
  have hbound : ∀ p : σ.family.total, ‖(projLinear n N p.1.1).1‖ ≤ R + 1 := fun p ↦
    (hR _ p.1.2 (by rw [inclPoint_projLinear (h.chart.zero p.1 p.2)]; exact p.2)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hold : ∀ p, F.apply (h.oldPoint p).1 = p.1 := fun p ↦ F.homeo.apply_symm_apply p.1
  rw [← collarPoint_apply_eq_iff hF hG hΦ (hbound _) (hbound _) hr, hold, hold]

/-- **Products are kept.** Over a moved point of the collar the points are those of the product
of the moved representative. -/
theorem IsBand.product_moveBand (hkn : k + 1 ≤ n) (hσ : IsBand σ) (hc : IsConfig (forgetBand σ))
    (h : F.Fits σ.1) (hF : IsFeatureMove Φ σ.1 F) (hΦ : IsBandFeature n k Φ)
    (p : h.moveFamily.total) (hp : codim (value σ (h.oldPoint p)).1 ≤ k)
    (hr : |coordPart n p.1.1.1 0| ≤ 1) :
    ∃ β : StratumRep X (Fin.last k).succ, IsCollarRep β ∧ IsWalls (Fin.last k) β ∧
      (∀ q : h.moveFamily.total, collarPoint k q.1 = collarPoint k p.1 →
        codim (value (Excision.moveBand σ h) q).1 ≤ k →
        foldedPoint q.1 (value (Excision.moveBand σ h) q).1 ∈
            productSet (Fin.last k) {(collarPoint k p.1, β)} ∧
          (|coordPart n p.1.1.1 0| < 1 →
            (value (Excision.moveBand σ h) q).2.2.get = some (Quotient.mk _ β))) ∧
      ∀ z ∈ productSet (Fin.last k) {(collarPoint k p.1, β)}, ∃ q : h.moveFamily.total,
        collarPoint k q.1 = collarPoint k p.1 ∧
          foldedPoint q.1 (value (Excision.moveBand σ h) q).1 = z := by
  have hy : ∀ p, p.1.1.1 = (h.oldPoint p).1.1.1 := fun p ↦ by
    rw [← show F.apply (h.oldPoint p).1 = p.1 from F.homeo.apply_symm_apply p.1, apply_eq hF]
  have hmove : ∀ q : σ.family.total, ∃ p : h.moveFamily.total, h.oldPoint p = q := fun q ↦
    ⟨⟨_, (h.total_moveFamily).symm ▸ mem_image_of_mem F.apply q.2⟩,
      Subtype.ext (F.homeo.symm_apply_apply q.1)⟩
  rw [hy p] at hr
  have hcol := fun q ↦ collarPoint_oldPoint_iff h hF hΦ p q hr
  obtain ⟨β, ⟨hli, hsupp, hreg⟩, hw, hall, hex⟩ := hσ.collared.product (h.oldPoint p) hp hr
  let T := movedMap F (foldPt σ (h.oldPoint p))
  have hoff := movedMap_foldPt_offset hkn hc h hF hΦ hr hw
  have hT : ∀ q, collarPoint k (h.oldPoint q).1 = collarPoint k (h.oldPoint p).1 →
      movedMap F (foldPt σ (h.oldPoint q)) = T :=
    fun q e ↦ (movedMap_foldPt hkn hc h hF hΦ hr e).1
  refine ⟨β.mapVec T, ⟨hli.map' T (LinearMap.ker_eq_bot.2 (movedMap_injective hF _)),
    fun d ↦ ⟨(hsupp d).1, fun hd ↦ ?_⟩, hreg⟩, hw.congr rfl rfl, fun q e hq ↦ ?_,
      fun z hz ↦ ?_⟩
  · show T (β.vec d) = 0
    rw [(hsupp d).2 hd, map_zero]
  · have e₀ := (hcol q).1 e
    change codim (value σ (h.oldPoint q)).1 ≤ k at hq
    obtain ⟨⟨_, rfl, j, e', rE, hE, pt, r', hrep, h₁, h₂⟩, hband⟩ := hall (h.oldPoint q) e₀ hq
    refine ⟨⟨_, rfl, j, e', rE, hE, pt, r'.mapVec T,
      hrep.mapVec (hoff j), ?_, ?_⟩, fun hr' ↦ ?_⟩
    · refine Prod.ext (Prod.ext ?_ (congrArg (fun w : Point n a.len ↦ w.1.2) e :))
        (congrArg (fun w : Point n a.len ↦ w.2) e :)
      refine Eq.trans ?_ ((congrArg (fun w : Point n a.len ↦ w.1.1) h₁).trans ?_)
      · show foldedCoord q.1.1.1 _ = _
        rw [hy q]
        rfl
      · show _ + (collarPoint k (h.oldPoint p).1).1.1 = _ + (collarPoint k p.1).1.1
        simp only [collarPoint, hy p]
    · show mapValueVec (movedMap F (foldPt σ (h.oldPoint q))) (value σ (h.oldPoint q)).1 = _
      rw [hT q e₀, show (value σ (h.oldPoint q)).1 = _ from h₂]
      rfl
    · rw [hy p] at hr'
      rw [get_moveBand, hT q e₀, hband hr']
      rfl
  · obtain ⟨_, rfl, j, e', rE, hE, pt, r', hrep, h₁, h₂⟩ := hz
    obtain ⟨r₀, hrep₀, rfl⟩ := hrep.exists_of_mapVec (hoff j)
    obtain ⟨q₀, hq₀, hq₀z⟩ := hex
      (((pt + (collarPoint k (h.oldPoint p).1).1.1, (h.oldPoint p).1.1.2), (h.oldPoint p).1.2),
        mkValue (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le)) r₀)
      ⟨_, rfl, j, e', rE, hE, pt, r₀, hrep₀, rfl, rfl⟩
    obtain ⟨q, rfl⟩ := hmove q₀
    have hv : (value σ (h.oldPoint q)).1 = _ := congrArg Prod.snd hq₀z
    have e := (hcol q).2 hq₀
    refine ⟨q, e, Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_⟩
    · refine Eq.trans ?_ ((congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.1)
        hq₀z).trans ?_)
      · show foldedCoord q.1.1.1 _ = _
        rw [hy q]
        rfl
      · rw [h₁]
        show _ + (collarPoint k (h.oldPoint p).1).1.1 = _ + (collarPoint k p.1).1.1
        simp only [collarPoint, hy p]
    · show q.1.1.2 = _
      rw [h₁]
      exact (congrArg (fun w : Point n a.len ↦ w.1.2) e :)
    · show q.1.2 = _
      rw [h₁]
      exact (congrArg (fun w : Point n a.len ↦ w.2) e :)
    · show mapValueVec (movedMap F (foldPt σ (h.oldPoint q))) (value σ (h.oldPoint q)).1 = _
      rw [hT q hq₀, hv, h₂]
      rfl

/-- **Near the wall.** Where the top radial is within the width of the feature, a moved point
over a moved point of the wall comes from one over a point of the wall, with one derivative at
the folded copies, which fixes the radial vector. -/
theorem oldPoint_wallPoint (hkn : k + 1 ≤ n) (hc : IsConfig (forgetBand σ)) (h : F.Fits σ.1)
    (hF : IsFeatureMove Φ σ.1 F) {c : ℝ}
    (hcol : ∀ y y' : ℕ → ℝ,
      (∀ r ∈ stratumCoords (k + 1) (k + 1), coordPart n y r = coordPart n y' r) →
        |coordPart n y 0| < c → |coordPart n y' 0| < c → Φ (fun q ↦ y q) = Φ (fun q ↦ y' q))
    {p q : h.moveFamily.total} (hr : |coordPart n p.1.1.1 0| < c)
    (e : collarPoint k q.1 = wallPoint k p.1) :
    collarPoint k (h.oldPoint q).1 = wallPoint k (h.oldPoint p).1 ∧
      movedMap F (foldPt σ (h.oldPoint q)) = movedMap F (foldPt σ (h.oldPoint p)) ∧
      movedMap F (foldPt σ (h.oldPoint p)) (Pi.single (radialCoord (k + 1) k) 1, 0) =
        (Pi.single (radialCoord (k + 1) k) 1, 0) := by
  have hrad : radialCoord (k + 1) (Fin.last k : ℕ) = 0 := Nat.sub_self _
  have hlast : ((Fin.last k : Fin (k + 1)) : ℕ) + 1 = k + 1 := rfl
  have hold : ∀ p, F.apply (h.oldPoint p).1 = p.1 := fun p ↦ F.homeo.apply_symm_apply p.1
  have hy : ∀ p, p.1.1.1 = (h.oldPoint p).1.1.1 := fun p ↦ by
    rw [← hold p, apply_eq hF]
  have hge : ∀ r ∈ stratumCoords (k + 1) (k + 1), k + 1 ≤ r := fun r hr ↦ by
    rcases hr with h' | ⟨h', -⟩ <;> omega
  set P := h.oldPoint p with hP
  set Q := h.oldPoint q with hQ
  obtain ⟨R, hbd, hR⟩ := exists_bound hF h.chart
  have ey := congrArg (fun w : Point n a.len ↦ w.1.1) e
  simp only [wallPoint, collarPoint, hy p, hy q, ← hP, ← hQ] at ey
  have hQ0 : coordPart n Q.1.1.1 0 = 0 := by
    simpa [collarCoords, fold] using congrFun ey 0
  have hrel : ∀ r ∈ stratumCoords (k + 1) (k + 1),
      coordPart n P.1.1.1 r = coordPart n Q.1.1.1 r := fun r hr ↦ by
    have hmem : r ∈ collarCoords k := mem_insert_of_mem _ hr
    have := hge r hr
    simpa [indicator_of_mem hmem, fold, Function.update_of_ne (show r ≠ 0 by omega),
      show ¬ r < 1 by omega] using (congrFun ey r).symm
  rw [hy p, ← hP] at hr
  have hc0 : |coordPart n Q.1.1.1 0| < c := by
    rw [hQ0, abs_zero]
    exact (abs_nonneg _).trans_lt hr
  have hs : Q.1.2 = P.1.2 := by
    have hs := congrArg Prod.snd e
    rw [← hold p, ← hold q, apply_eq hF, apply_eq hF] at hs
    exact hs
  have hchange : timeChange F ((P.1.1.1, Q.1.1.2), P.1.2) = timeChange F Q.1 := by
    show (F.change ((restrictCoords N P.1.1.1, Q.1.1.2), P.1.2)).2 = _
    rw [← hs]
    exact congrArg Prod.snd (hR _ _ Q.1.1.2 Q.1.2 (hbd _ P.1.1.2 P.1.2 P.2)
      (hbd _ Q.1.1.2 Q.1.2 Q.2) (hcol _ _ hrel hr hc0))
  have ht : Q.1.1.2 = P.1.1.2 := by
    have he : F.apply ((P.1.1.1, Q.1.1.2), P.1.2) = F.apply P.1 := by
      have et := congrArg (fun w : Point n a.len ↦ w.1.2) e
      simp only [wallPoint, collarPoint, ← hold p, ← hold q, ← hP, ← hQ, apply_eq hF] at et
      rw [apply_eq hF, apply_eq hF P.1]
      simp only [hchange, et]
    exact (congrArg (fun w : Point n a.len ↦ w.1.2) (F.homeo.injective
      (a₁ := ((P.1.1.1, Q.1.1.2), P.1.2)) (a₂ := P.1) he) :)
  have hfold : ∀ (S : σ.family.total) (r : ℕ), k + 1 ≤ r →
      coordPart n (foldPt σ S).1.1 r = coordPart n S.1.1.1 r := fun S r hr ↦ by
    show coordPart n (foldConfig n _ S.1.1.1) r = _
    rw [coordPart_foldConfig, fold, if_neg (by omega)]
  have habs : ∀ S : σ.family.total,
      |coordPart n (foldPt σ S).1.1 0| = |coordPart n S.1.1.1 0| := fun S ↦ by
    show |coordPart n (foldConfig n _ S.1.1.1) 0| = _
    rw [coordPart_foldConfig, fold]
    split_ifs <;> simp
  have hbdf : ∀ S : σ.family.total, ‖restrictCoords N (foldPt σ S).1.1‖ < R := fun S ↦
    hbd (foldPt σ S).1.1 (foldPt σ S).1.2 (foldPt σ S).2 (hc.foldConfig_mem hkn S)
  have hcol' : ∀ y y' : ℕ → ℝ,
      (∀ r ∈ stratumCoords (k + 1) (((Fin.last k : Fin (k + 1)) : ℕ) + 1),
        coordPart n y r = coordPart n y' r) →
        |coordPart n y (radialCoord (k + 1) (Fin.last k : ℕ))| < c →
        |coordPart n y' (radialCoord (k + 1) (Fin.last k : ℕ))| < c →
          Φ (fun q ↦ y q) = Φ (fun q ↦ y' q) := by
    rw [hrad, hlast]
    exact hcol
  refine ⟨?_, ((movedMap_eq_of_collar (Fin.last k) hR hcol' (p := foldPt σ P) (q := foldPt σ Q)
    ht hs (hbdf P) (hbdf Q) (fun r hr ↦ ?_) ?_ ?_).2).symm,
    movedMap_eq_self_of_collar (Fin.last k) hR hcol' (hbdf P) ?_
      fun r hr ↦ Pi.single_eq_of_ne ?_ _⟩
  · exact Prod.ext (Prod.ext ey ht) hs
  · rw [hfold P r (hge r hr), hfold Q r (hge r hr)]
    exact hrel r hr
  · rwa [hrad, habs]
  · rwa [hrad, habs]
  · rwa [hrad, habs]
  · rintro rfl
    exact CobordismSingularities.Excision.radialCoord_notMem (Fin.last k) hr

/-- Near the wall moved points record the class of the moved point of the deepest stratum. -/
theorem IsBand.wall_moveBand (hkn : k + 1 ≤ n) (hσ : IsBand σ) (hc : IsConfig (forgetBand σ))
    (h : F.Fits σ.1) (hF : IsFeatureMove Φ σ.1 F) (hΦc : IsConfigFeature n (k + 1) Φ)
    {q₀ : (Fin n → ℝ) × TopologicalSimplex a.len} (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ p q : h.moveFamily.total, timeParam p.1 ∈ O →
      codim (value (Excision.moveBand σ h) p).1 ≤ k → |coordPart n p.1.1.1 0| < c →
        collarPoint k q.1 = wallPoint k p.1 → ∀ x : StratumRep X (Fin.last k).succ,
          (value (Excision.moveBand σ h) q).1 = mkValue (Fin.last k).succ x →
            (value (Excision.moveBand σ h) p).2.2.get =
              some (Quotient.mk _ (x.addRadial (k + 1))) := by
  obtain ⟨O, T, hO, hqO, hT, hTbox, htime⟩ := exists_timeWindow (σ := forgetBand σ) hF hq₀
  obtain ⟨c₁, hc₁, hwall⟩ := exists_width_of_isCompact hT (P := fun t c ↦
      ∀ p q : σ.family.total, timeParam p.1 = t → codim (value σ p).1 ≤ k →
        |coordPart n p.1.1.1 0| < c → collarPoint k q.1 = wallPoint k p.1 →
          ∀ r : StratumRep X (Fin.last k).succ, (value σ q).1 = mkValue (Fin.last k).succ r →
            (value σ p).2.2.get = some (Quotient.mk _ (r.addRadial (k + 1))))
    (fun t c c' hcc h p q hpt hp hr ↦ h p q hpt hp (hr.trans_le hcc))
    fun t ht ↦ by
      obtain ⟨O, hO, htO, c, hc', h'⟩ := hσ.collared.wall t (hTbox ht)
      exact ⟨O, hO, htO, c, hc', fun t' ht' p q hpt ↦ h' p q (hpt ▸ ht')⟩
  obtain ⟨c₂, hc₂, hcol⟩ := hΦc.eq_of_collar (Fin.last k)
  rw [show radialCoord (k + 1) (Fin.last k : ℕ) = 0 from Nat.sub_self _] at hcol
  refine ⟨O, hO, hqO, min c₁ c₂, lt_min hc₁ hc₂, fun p q hpO hp hr e x hx ↦ ?_⟩
  have hold : F.apply (h.oldPoint p).1 = p.1 := F.homeo.apply_symm_apply p.1
  have hy : p.1.1.1 = (h.oldPoint p).1.1.1 := by rw [← hold, apply_eq hF]
  have hpT : timeParam (h.oldPoint p).1 ∈ T := htime _ (by
    rw [← hold, apply_eq hF] at hpO
    exact hpO)
  obtain ⟨e₀, hmap, hrad⟩ :=
    oldPoint_wallPoint hkn hc h hF hcol (hr.trans_le (min_le_right _ _)) e
  change mapValueVec (movedMap F (foldPt σ (h.oldPoint q))) (value σ (h.oldPoint q)).1 = _ at hx
  obtain ⟨x₀, hx₀, rfl⟩ := exists_mapValueVec_eq hx
  rw [hy] at hr
  rw [get_moveBand, hwall _ hpT (h.oldPoint p) (h.oldPoint q) rfl hp
    (hr.trans_le (min_le_left _ _)) e₀ x₀ hx₀, hmap]
  exact congrArg (fun y ↦ some (Quotient.mk _ y)) (addRadial_mapVec _ x₀ hrad).symm

/-- The recorded classes of a moved band are continuous. -/
theorem IsBand.continuous_class_moveBand (hσ : IsBand σ) (h : F.Fits σ.1) :
    Continuous fun p : {p // (value (Excision.moveBand σ h) p).2.2.get ≠ none} ↦
      (value (Excision.moveBand σ h) p.1).2.2.get.get (Option.ne_none_iff_isSome.1 p.2) := by
  have hne : ∀ p : {p // (value (Excision.moveBand σ h) p).2.2.get ≠ none},
      (value σ (h.oldPoint p.1)).2.2.get ≠ none := fun p h' ↦
      p.2 ((get_moveBand h p.1).trans (by rw [h']; rfl))
  have ho : Continuous h.oldPoint :=
    (F.homeo.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hclass : Continuous fun p : {p // (value (Excision.moveBand σ h) p).2.2.get ≠ none} ↦
      (value σ (h.oldPoint p.1)).2.2.get.get (Option.ne_none_iff_isSome.1 (hne p)) :=
    hσ.collared.continuous_class.comp ((ho.comp continuous_subtype_val).subtype_mk hne)
  refine ((continuous_mapClass_movedMap F (Fin.last k).succ).comp
    (hclass.prodMk (continuous_foldPt.comp (ho.comp continuous_subtype_val)))).congr fun p ↦ ?_
  symm
  exact Option.get_map

/-- **The band is kept.** A configuration with a band moved by the times through a feature of
configurations and of the band has the band. -/
theorem IsBand.moveBand (hkn : k + 1 ≤ n) (hσ : IsBand σ) (hc : IsConfig (forgetBand σ))
    (h : F.Fits σ.1) (hF : IsFeatureMove Φ σ.1 F) (hΦ : IsBandFeature n k Φ)
    (hΦc : IsConfigFeature n (k + 1) Φ) : IsBand (Excision.moveBand σ h) := by
  have hold : ∀ p, F.apply (h.oldPoint p).1 = p.1 := fun p ↦ F.homeo.apply_symm_apply p.1
  have hy : ∀ p, p.1.1.1 = (h.oldPoint p).1.1.1 := fun p ↦ by
    rw [← hold p, apply_eq hF]
  have hpart : ∀ β (p : h.moveFamily.total),
      p.1 ∈ h.moveFamily.part β ↔ (h.oldPoint p).1 ∈ σ.family.part β := fun β p ↦ by
    refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun hp ↦ ⟨_, hp, hold p⟩⟩
    obtain rfl : (h.oldPoint p).1 = q := F.homeo.injective ((hold p).trans hqp.symm)
    exact hq
  refine ⟨⟨fun p hp hr ↦ hσ.product_moveBand hkn hc h hF hΦ p hp hr,
    fun p q hp hq hr e β hβ ↦ ?_, fun q₀ hq₀ ↦ hσ.wall_moveBand hkn hc h hF hΦc hq₀,
    fun p hp ↦ ?_, hσ.continuous_class_moveBand h, fun j ↦ ?_, fun i' q₀ hq₀ ↦ ?_⟩, fun p ↦ ?_⟩
  · rw [hy p] at hr
    exact (hpart β q).2 (hσ.collared.part (h.oldPoint p) (h.oldPoint q) hp hq hr
      ((collarPoint_oldPoint_iff h hF hΦ p q hr).1 e) β ((hpart β p).1 hβ))
  · refine (get_moveBand h p).trans ?_
    rw [show (value σ (h.oldPoint p)).2.2.get = none from
      hσ.collared.off (h.oldPoint p) (by rw [← hy p]; exact hp)]
    rfl
  · refine (hσ.collared.regular_walls j).comap F.homeo.symm.continuous ?_
    rintro ⟨⟨⟨q, f⟩, x⟩, o⟩ ⟨hq, r, hr, hf, hw⟩
    dsimp only at hq hr hf hw ⊢
    obtain ⟨r₀, hr₀, hf₀, hw₀⟩ := exists_of_get_moveBand h hr
    exact ⟨(h.oldPoint ⟨q, hq⟩).2, r₀, hr₀, hf₀.symm.trans hf, hw₀ ▸ hw⟩
  · obtain ⟨O, T, hO, hqO, hT, hTbox, htime⟩ :=
      exists_timeWindow (σ := forgetBand σ) hF hq₀
    obtain ⟨c, hc', htr⟩ := exists_width_of_isCompact hT (P := fun t c ↦ ∀ q : σ.family.total,
        timeParam q.1 = t → ∀ r, (value σ q).2.2.get = some (Quotient.mk _ r) →
          IsTranslated (Fin.last k) i' c r)
      (fun q c c' hcc h p hpq r hr j hj e U pt V hw he b d hb hbc ↦
        h p hpq r hr j hj e U pt V hw he b d hb (hbc.trans_le hcc))
      fun t ht ↦ by
        obtain ⟨O, hO, htO, c, hc', h'⟩ := hσ.collared.translated i' t (hTbox ht)
        exact ⟨O, hO, htO, c, hc', fun t' ht' q hq r hr ↦ h' q (hq ▸ ht') r hr⟩
    refine ⟨O, hO, hqO, c, hc', fun p hpO r hr ↦ ?_⟩
    obtain ⟨r₀, hr₀, -, hw₀⟩ := exists_of_get_moveBand h hr
    have hpT : timeParam (h.oldPoint p).1 ∈ T := htime _ (by
      rw [← hold p, apply_eq hF] at hpO
      exact hpO)
    unfold IsTranslated
    rw [hw₀]
    exact htr _ hpT (h.oldPoint p) rfl r₀ hr₀
  · show (value σ (h.oldPoint p)).2.1 = _
    rw [hσ.weight (h.oldPoint p), hy p]
    rfl

end CobordismSingularities.Structured.Excision
