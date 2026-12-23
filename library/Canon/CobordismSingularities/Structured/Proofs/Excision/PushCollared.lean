import Canon.CobordismSingularities.Proofs.Excision.BandPush
import Canon.CobordismSingularities.Structured.Proofs.Excision.Band
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigPush

/-!
# Moving the top radial of recorded products

An odd move of the top radial coordinate takes the product over a point of the collar to the
product over the moved point, with the vectors of the recorded representative stretched by the
speed and with the same walls.  So moved families keep recorded products, where the radials with
products and with records come from such radials.

## Main definitions

* `CobordismSingularities.Structured.Excision.pushHomeo h`: the move of points.

## Main results

* `CobordismSingularities.Structured.Excision.IsCollared.push`: moved products.
-/

open Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (coordPart fold RadialMove pushPoint pushVector collarCoords
  collarPoint collarPoint_pushPoint)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k l : ℕ}

/-- A move of the top radial coordinate as a homeomorphism of points. -/
def pushHomeo (h : RadialMove (TopologicalSimplex l)) : Point n l ≃ₜ Point n l :=
  (h.move (n := n) (⟨n + 2, Nat.lt_succ_self _⟩ : Fin (n + 3))).homeo

/-- The homeomorphism is the move of points. -/
theorem pushHomeo_apply (h : RadialMove (TopologicalSimplex l)) (p : Point n l) :
    pushHomeo h p = pushPoint h p :=
  h.apply_move _ p

/-- The collar below a point has the absolute top radial. -/
theorem collarPoint_apply_zero (p : Point n l) :
    (collarPoint k p).1.1 0 = |coordPart n p.1.1 0| := by
  simp [collarPoint, collarCoords, fold]

/-- Points over one point of the collar have it after a move, and conversely. -/
theorem collarPoint_pushPoint_eq_iff (h : RadialMove (TopologicalSimplex l)) (p q : Point n l) :
    collarPoint k (pushPoint h q) = collarPoint k (pushPoint h p) ↔
      collarPoint k q = collarPoint k p := by
  rw [collarPoint_pushPoint, collarPoint_pushPoint]
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · have et : q.1.2 = p.1.2 := (congrArg (fun w : Point n l ↦ w.1.2) e :)
    have es : q.2 = p.2 := (congrArg Prod.snd e :)
    have e₁ := congrArg (fun w : Point n l ↦ w.1.1) e
    simp only at e₁
    refine Prod.ext (Prod.ext (funext fun r ↦ ?_) et) es
    by_cases hr : r = 0
    · subst hr
      have e₀ := congrFun e₁ 0
      simp only [Function.update_self, es] at e₀
      exact (h.strictMono_toFun _).injective e₀
    · simpa [hr] using congrFun e₁ r
  · have et : q.1.2 = p.1.2 := (congrArg (fun w : Point n l ↦ w.1.2) e :)
    have es : q.2 = p.2 := (congrArg Prod.snd e :)
    rw [e, et, es]

variable {X : ConfigShape n (k + 1)}

/-- Folding a moved point of codimension at most `k` moves the folded point. -/
theorem foldedPoint_pushPoint (h : RadialMove (TopologicalSimplex l)) (p : Point n l)
    {v : ConfigValue X} (hv : codim v ≤ k) (t : ℝ) :
    foldedPoint (pushPoint h p) (pushValue t v) =
      (((Function.update (foldedPoint p v).1.1.1 0 (h.toFun p.2 ((foldedPoint p v).1.1.1 0)),
        p.1.2), p.2), pushValue t v) := by
  refine Prod.ext (Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl) rfl
  show foldedCoord (pushPoint h p).1.1 (pushValue t v) q =
    Function.update (foldedCoord p.1.1 v) 0 (h.toFun p.2 (foldedCoord p.1.1 v 0)) q
  by_cases hq : q = 0
  · subst hq
    have hpos : 0 < k + 1 - codim v := by omega
    simp [foldedCoord, fold, coordPart, pushPoint, codim_pushValue, hpos, h.toFun_abs]
  · simp [foldedCoord, fold, coordPart, pushPoint, codim_pushValue, hq]

/-- Points of a product over a point of the collar have its top radial and its parameter. -/
theorem coord_zero_of_mem_productSet {w : Point n l × StratumRep X (Fin.last k).succ}
    (hw : OffsetsVanish w.2) {z : Point n l × ConfigValue X}
    (hz : z ∈ productSet (Fin.last k) {w}) : z.1.1.1 0 = w.1.1.1 0 ∧ z.1.2 = w.1.2 := by
  obtain ⟨_, rfl, j, e, r, -, pt, r', hover, h₁, -⟩ := hz
  have hpt : pt 0 = 0 := (hw _ _ hover.offset).1
  exact ⟨by simp [h₁, hpt], by rw [h₁]⟩

/-- A stretched representative of the collar is one. -/
theorem IsCollarRep.pushRep {β : StratumRep X (Fin.last k).succ} (h : IsCollarRep β) {t : ℝ}
    (ht : t ≠ 0) : IsCollarRep (Excision.pushRep t β) := by
  refine ⟨h.1.map' (pushVectorₗ t) (LinearMap.ker_eq_bot.2 (injective_pushVectorₗ ht)),
    fun q ↦ ⟨fun p hp ↦ ?_, fun hq ↦ ?_⟩, h.2.2⟩
  · have hp0 : p ≠ 0 := fun h ↦ hp (h ▸ Set.mem_insert 0 _)
    simp [Excision.pushRep, pushVector, hp0, (h.2.1 q).1 p hp]
  · show pushVectorₗ t (β.vec q) = 0
    rw [(h.2.1 q).2 hq, map_zero]

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ τ : StructuredFamily (fieldStructure (configType X)) m K a} {D E D' E' : Set ℝ}
  {δ : σ.family.total → Option (StratumValue X (Fin.last k).succ)}
  {δ' : τ.family.total → Option (StratumValue X (Fin.last k).succ)}

/-- **Moved products.** A family moved in the top radial, the recorded classes stretched by the
speed, keeps recorded products, where radials with products and with records come from such. -/
theorem IsCollared.push (hσ : IsCollared σ D E δ)
    (h : RadialMove (TopologicalSimplex a.len))
    (hbox : τ.family.intervals.box ⊆ σ.family.intervals.box)
    (hpart : ∀ β, τ.family.part β = pushPoint h '' σ.family.part β)
    (hvalue : ∀ (p : σ.family.total) (hp : pushPoint h p.1 ∈ τ.family.total),
      value τ ⟨_, hp⟩ = pushValue (h.speed p.1.2 (coordPart n p.1.1.1 0)) (value σ p))
    (hD : ∀ s r, 0 ≤ r → h.toFun s r ∈ D' → r ∈ D) (hE : ∀ s r, 0 ≤ r → h.toFun s r ∈ E' → r ∈ E)
    (h0 : E' ∈ 𝓝 (0 : ℝ))
    (hrec : ∀ (p : σ.family.total) (hp : pushPoint h p.1 ∈ τ.family.total),
      h.toFun p.1.2 |coordPart n p.1.1.1 0| ∈ E' → δ' ⟨_, hp⟩ =
        (δ p).map (pushStratum (h.speed p.1.2 (coordPart n p.1.1.1 0))))
    (hoff : ∀ (p : σ.family.total) (hp : pushPoint h p.1 ∈ τ.family.total),
      h.toFun p.1.2 |coordPart n p.1.1.1 0| ∉ E' → δ' ⟨_, hp⟩ = none) :
    IsCollared τ D' E' δ' := by
  -- every point is a moved point
  have hfwd : ∀ p : σ.family.total, pushPoint h p.1 ∈ τ.family.total := fun p ↦
    let ⟨β, hβ⟩ := mem_iUnion.1 p.2
    τ.family.mem_total_of_mem_part ((hpart β).symm ▸ mem_image_of_mem _ hβ)
  have hback : ∀ q : τ.family.total, ∃ p : σ.family.total, q = ⟨pushPoint h p.1, hfwd p⟩ := by
    intro q
    obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
    obtain ⟨p, hp, e⟩ := (hpart β).subset hβ
    exact ⟨⟨p, σ.family.mem_total_of_mem_part hp⟩, Subtype.ext e.symm⟩
  have hcodim : ∀ p : σ.family.total, codim (value τ ⟨_, hfwd p⟩) = codim (value σ p) := fun p ↦ by
    rw [hvalue p (hfwd p)]
    exact codim_pushValue _ _
  have habs : ∀ p : Point n a.len,
      |coordPart n (pushPoint h p).1.1 0| = h.toFun p.2 |coordPart n p.1.1 0| := fun p ↦ by
    rw [h.toFun_abs]
    simp [coordPart, pushPoint]
  have hpre : ∀ q : τ.family.total, ((pushHomeo h).symm q.1 : Point n a.len) ∈ σ.family.total :=
    fun q ↦ by
      obtain ⟨p, rfl⟩ := hback q
      show (pushHomeo h).symm (pushPoint h p.1) ∈ σ.family.total
      rw [← pushHomeo_apply, Homeomorph.symm_apply_apply]
      exact p.2
  let π : τ.family.total → σ.family.total := fun q ↦ ⟨_, hpre q⟩
  have hπ : ∀ p : σ.family.total, π ⟨_, hfwd p⟩ = p := fun p ↦ Subtype.ext (by
    show (pushHomeo h).symm (pushPoint h p.1) = p.1
    rw [← pushHomeo_apply, Homeomorph.symm_apply_apply])
  -- a recorded class comes from one
  have hrep : ∀ p : σ.family.total, ∀ r, δ' ⟨_, hfwd p⟩ = some (Quotient.mk _ r) →
      ∃ r₀ : StratumRep X (Fin.last k).succ, δ p = some (Quotient.mk _ r₀) ∧
        r₀.frame = r.frame ∧ r₀.walls = r.walls ∧
        δ' ⟨_, hfwd p⟩ = (δ p).map (pushStratum (h.speed p.1.2 (coordPart n p.1.1.1 0))) := by
    intro p r hr
    have hE' : h.toFun p.1.2 |coordPart n p.1.1.1 0| ∈ E' := by
      by_contra hn
      simp [hoff p (hfwd p) hn] at hr
    have e := hrec p (hfwd p) hE'
    rw [hr] at e
    obtain ⟨c, hc, hcr⟩ := Option.map_eq_some_iff.1 e.symm
    refine ⟨pushRep (h.speed p.1.2 (coordPart n p.1.1.1 0))⁻¹ r, ?_, rfl, rfl,
      hrec p (hfwd p) hE'⟩
    rw [hc]
    refine congrArg some ?_
    rw [← pushStratum_mk, ← hcr, pushStratum_pushStratum, inv_mul_cancel₀, pushStratum_one]
    exact (h.speed_pos _ _).ne'
  refine ⟨fun p' hp' hr ↦ ?_, fun p' q' hp' hq' hr e β hβ ↦ ?_, fun q₀ hq₀ ↦ ?_,
    fun p' hp' ↦ ?_, ?_, fun j ↦ ?_, fun i' q₀ hq₀ ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := hback p'
    rw [hcodim] at hp'
    rw [habs] at hr
    obtain ⟨β, hβ, hw, hall, hex⟩ := hσ.product p hp' (hD _ _ (abs_nonneg _) hr)
    let t : ℝ := h.speed p.1.2 (coordPart n p.1.1.1 0)
    have ht : t ≠ 0 := (h.speed_pos _ _).ne'
    have hsame : ∀ q : σ.family.total, collarPoint k q.1 = collarPoint k p.1 →
        h.speed q.1.2 (coordPart n q.1.1.1 0) = t := fun q e ↦ by
      have e₀ : |coordPart n q.1.1.1 0| = |coordPart n p.1.1.1 0| := by
        rw [← collarPoint_apply_zero (k := k), ← collarPoint_apply_zero (k := k), e]
      rw [← h.speed_abs, e₀, h.speed_abs,
        show q.1.2 = p.1.2 from (congrArg Prod.snd e :)]
    refine ⟨pushRep t β, hβ.pushRep ht, hw.pushRep t, fun q' e hq' ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := hback q'
      have e' := (collarPoint_pushPoint_eq_iff h p.1 q.1).1 e
      rw [hcodim] at hq'
      obtain ⟨hmem, hq⟩ := hall q e' hq'
      refine ⟨?_, fun hE' ↦ ?_⟩
      · rw [hvalue q (hfwd q), foldedPoint_pushPoint h q.1 hq', hsame q e']
        have hpush := push_mem_productSet (fun r s ↦ h.toFun s r) (fun r s ↦ h.speed s r)
          (W' := {(collarPoint k (pushPoint h p.1), pushRep t β)}) (fun w hw' ↦ by
            obtain rfl := hw'
            refine ⟨hw.offsetsVanish, Set.mem_singleton_iff.2 (Prod.ext ?_ ?_)⟩
            · exact (collarPoint_pushPoint h p.1).symm
            · show pushRep (h.speed p.1.2 _) β = _
              rw [collarPoint_apply_zero, h.speed_abs]) hmem
        obtain ⟨hz0, hz2⟩ := coord_zero_of_mem_productSet hw.offsetsVanish hmem
        have ht' : h.speed (foldedPoint q.1 (value σ q)).1.2
            ((foldedPoint q.1 (value σ q)).1.1.1 0) = t := by
          rw [hz0, hz2]
          show h.speed p.1.2 ((collarPoint k p.1).1.1 0) = t
          rw [collarPoint_apply_zero, h.speed_abs]
        simp only [ht'] at hpush
        exact hpush
      · rw [habs] at hE'
        have hEq : h.toFun q.1.2 |coordPart n q.1.1.1 0| ∈ E' := by
          rw [← collarPoint_apply_zero (k := k), e', collarPoint_apply_zero,
            show q.1.2 = p.1.2 from (congrArg Prod.snd e' :)]
          exact hE'
        rw [hrec q (hfwd q) hEq, hq (hE _ _ (abs_nonneg _) hE'), hsame q e']
        rfl
    · obtain ⟨hz0, hz2⟩ := coord_zero_of_mem_productSet (hw.pushRep t).offsetsVanish hz
      have hpull := push_mem_productSet
        (fun _ _ ↦ (collarPoint k p.1).1.1 0) (fun _ _ ↦ t⁻¹)
        (W' := {(collarPoint k p.1, β)}) (fun w hw' ↦ by
          obtain rfl := hw'
          refine ⟨(hw.pushRep t).offsetsVanish, Set.mem_singleton_iff.2 (Prod.ext ?_ ?_)⟩
          · show ((Function.update (collarPoint k (pushPoint h p.1)).1.1 0 _, _), _) = _
            rw [collarPoint_pushPoint]
            simp only [Function.update_idem, Function.update_eq_self]
            rfl
          · show pushRep t⁻¹ (pushRep t β) = β
            rw [pushRep_pushRep, inv_mul_cancel₀ ht, pushRep_one]) hz
      obtain ⟨q, hq, hqz⟩ := hex _ hpull
      have hle : codim (value σ q) ≤ k := by
        have := codim_le_of_mem_productSet hpull
        rw [← hqz] at this
        exact this
      refine ⟨⟨_, hfwd q⟩, (collarPoint_pushPoint_eq_iff h p.1 q.1).2 hq, ?_⟩
      rw [hvalue q (hfwd q), hsame q hq, foldedPoint_pushPoint h q.1 hle]
      have e₁ := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.1) hqz
      have e₂ := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.2) hqz
      have e₃ : q.1.2 = z.1.2 := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.2) hqz
      have e₄ : value σ q = pushValue t⁻¹ z.2 := congrArg Prod.snd hqz
      simp only at e₁ e₂
      refine Prod.ext (Prod.ext (Prod.ext ?_ e₂) e₃) ?_
      · show Function.update _ 0 _ = z.1.1.1
        rw [e₁]
        simp only [Function.update_self, Function.update_idem]
        refine Function.update_eq_iff.2 ⟨?_, fun _ _ ↦ rfl⟩
        rw [hz0, collarPoint_pushPoint, e₃, hz2]
        simp only [Function.update_self]
        rfl
      · show pushValue t (value σ q) = z.2
        rw [e₄, pushValue_pushValue, mul_inv_cancel₀ ht, pushValue_one]
  · obtain ⟨p, rfl⟩ := hback p'
    obtain ⟨q, rfl⟩ := hback q'
    rw [hcodim] at hp' hq'
    rw [habs] at hr
    rw [hpart] at hβ ⊢
    obtain ⟨p₀, hp₀, e₀⟩ := hβ
    obtain rfl : p₀ = p.1 := (pushHomeo h).injective (by rwa [pushHomeo_apply, pushHomeo_apply])
    exact ⟨q.1, hσ.part p q hp' hq' (hD _ _ (abs_nonneg _) hr)
      ((collarPoint_pushPoint_eq_iff h p.1 q.1).1 e) β hp₀, rfl⟩
  · obtain ⟨O, hO, hq₀O, c, hc, hwall⟩ := hσ.wall q₀ (hbox hq₀)
    obtain ⟨ε₀, hε₀, hev⟩ := h.exists_fixed q₀.2
    obtain ⟨ρ, hρ, hρE⟩ := Metric.mem_nhds_iff.1 h0
    let ε := min ε₀ ρ
    have hε : 0 < ε := lt_min hε₀ hρ
    obtain ⟨U, hU, hUo, hq₀U⟩ := mem_nhds_iff.1 hev
    refine ⟨O ∩ Prod.snd ⁻¹' U, hO.inter (hUo.preimage continuous_snd), ⟨hq₀O, hq₀U⟩, min c ε,
      lt_min hc hε, fun p' q' hpO hp' hr e r hx ↦ ?_⟩
    obtain ⟨p, rfl⟩ := hback p'
    obtain ⟨q, rfl⟩ := hback q'
    rw [hcodim] at hp'
    -- near the wall the move does nothing
    have hfix : ∀ r, |r| ≤ ε → h.shift (r, p.1.2) = 0 := fun r hr ↦
      hU hpO.2 r (hr.trans (min_le_left _ _))
    have hfixed : ∀ z : Point n a.len, z.2 = p.1.2 →
        |coordPart n (pushPoint h z).1.1 0| < ε → pushPoint h z = z ∧
          h.speed z.2 (coordPart n z.1.1 0) = 1 ∧ |coordPart n z.1.1 0| < ε := by
      intro z hz hlt
      have e₀ : h.toFun p.1.2 |coordPart n (pushPoint h z).1.1 0| =
          |coordPart n (pushPoint h z).1.1 0| := by
        simp [RadialMove.toFun, hfix _ (by rw [abs_abs]; exact hlt.le)]
      have e₁ : |coordPart n z.1.1 0| = |coordPart n (pushPoint h z).1.1 0| :=
        (h.strictMono_toFun p.1.2).injective (by rw [e₀, habs z, hz])
      have hlt' : |coordPart n z.1.1 0| < ε := e₁ ▸ hlt
      refine ⟨Prod.ext (Prod.ext ?_ rfl) rfl, ?_, hlt'⟩
      · refine Function.update_eq_self_iff.2 ?_
        show h.toFun z.2 (coordPart n z.1.1 0) = _
        rw [hz, RadialMove.toFun, hfix _ hlt'.le, add_zero]
        rfl
      · rw [hz]
        exact h.speed_eq_one_of_fixed _ hfix hlt'
    obtain ⟨hp₁, hp₂, hp₃⟩ := hfixed p.1 rfl (hr.trans_le (min_le_right _ _))
    have hq' : q.1.2 = p.1.2 := (congrArg Prod.snd e :)
    obtain ⟨hq₁, hq₂, -⟩ := hfixed q.1 hq' (by
      have h0 := congrFun (congrArg (fun w : Point n a.len ↦ w.1.1) e) 0
      simp only [collarPoint_apply_zero] at h0
      rw [h0]
      simpa [wallPoint] using hε)
    rw [hvalue q (hfwd q), hq₂] at hx
    replace hx : value σ q = mkValue (Fin.last k).succ r := (pushValue_one _).symm.trans hx
    simp only [hp₁, hq₁] at hpO hr e
    have hr0 : h.toFun p.1.2 |coordPart n p.1.1.1 0| ∈ E' := by
      rw [← habs, hp₁]
      exact hρE (by simpa [Real.norm_eq_abs] using hp₃.trans_le (min_le_right ε₀ ρ))
    rw [hrec p (hfwd p) hr0, hwall p q hpO.1 hp' (hr.trans_le (min_le_left _ _)) e r hx, hp₂]
    exact congrArg some (pushStratum_one _)
  · obtain ⟨p, rfl⟩ := hback p'
    rw [hcodim, habs] at hp'
    by_cases hE' : h.toFun p.1.2 |coordPart n p.1.1.1 0| ∈ E'
    · rw [hrec p (hfwd p) hE', hσ.off p (Or.inl (hp'.resolve_right (not_not.2 hE')))]
      rfl
    · exact hoff p (hfwd p) hE'
  · have hne : ∀ q : {q // δ' q ≠ none}, δ (π q.1) ≠ none ∧ δ' q.1 = (δ (π q.1)).map
        (pushStratum (h.speed (π q.1).1.2 (coordPart n (π q.1).1.1.1 0))) := by
      rintro ⟨q, hq⟩
      obtain ⟨p, rfl⟩ := hback q
      simp only [hπ]
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hq
      obtain ⟨r, rfl⟩ := Quotient.exists_rep c
      obtain ⟨r₀, hr₀, -, -, e⟩ := hrep p r hc
      exact ⟨by simp [hr₀], e⟩
    have hπc : Continuous π :=
      ((pushHomeo h).symm.continuous.comp continuous_subtype_val).subtype_mk _
    let Φ : {q // δ' q ≠ none} → {p // δ p ≠ none} := fun q ↦ ⟨π q.1, (hne q).1⟩
    have hΦ : Continuous Φ := (hπc.comp continuous_subtype_val).subtype_mk _
    have hs : Continuous fun q : {q // δ' q ≠ none} ↦
        h.speed (π q.1).1.2 (coordPart n (π q.1).1.1.1 0) :=
      h.continuous_speed.comp ((((continuous_apply _).comp continuous_fst).comp
        (continuous_fst.comp
          (continuous_subtype_val.comp (hπc.comp continuous_subtype_val)))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp (hπc.comp continuous_subtype_val))))
    refine ((continuous_pushStratum _).comp
      (hs.prodMk (hσ.continuous_class.comp hΦ))).congr fun q ↦ ?_
    apply Option.some_injective
    simp only [Function.comp_apply, Option.some_get]
    rw [(hne q).2]
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hne q).1
    simp [Φ, hc]
  · refine (hσ.regular_walls j).comap (pushHomeo h).symm.continuous fun w hw ↦ ?_
    obtain ⟨hmem, r, hr, hf, hwall⟩ := hw
    obtain ⟨p, e⟩ := hback ⟨_, hmem⟩
    rw [e] at hr
    obtain ⟨r₀, hr₀, hf₀, hw₀, -⟩ := hrep p r hr
    have e₁ : (pushHomeo h).symm w.1.1.1 = p.1 := by
      rw [show w.1.1.1 = pushPoint h p.1 from congrArg Subtype.val e, ← pushHomeo_apply,
        Homeomorph.symm_apply_apply]
    refine ⟨e₁.symm ▸ p.2, r₀, ?_, hf₀.trans hf, hw₀ ▸ hwall⟩
    exact (congrArg δ (Subtype.ext e₁)).trans hr₀
  · obtain ⟨O, hO, hq₀O, c, hc, htr⟩ := hσ.translated i' q₀ (hbox hq₀)
    refine ⟨O, hO, hq₀O, c, hc, fun p' hpO r hr ↦ ?_⟩
    obtain ⟨p, rfl⟩ := hback p'
    obtain ⟨r₀, hr₀, -, hw₀, -⟩ := hrep p r hr
    have := htr p hpO r₀ hr₀
    unfold IsTranslated at this ⊢
    rw [← hw₀]
    exact this

end CobordismSingularities.Structured.Excision
