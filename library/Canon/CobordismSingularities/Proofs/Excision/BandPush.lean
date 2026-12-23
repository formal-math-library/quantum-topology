import Canon.CobordismSingularities.Proofs.Excision.Band
import Canon.CobordismSingularities.Proofs.Excision.ConfigPush

/-!
# Moving configurations with a band away from the wall

A move of the top radial which does not bring points nearer to the wall moves a family with
weights: the new weight of a label is the old one, cut down to the height of the band at the new
radial.  The fixed band is kept.

## Main definitions

* `CobordismSingularities.Excision.pushBand x h`: the moved family with weights.

## Main results

* `CobordismSingularities.Excision.pullField_pushBand`: naturality.
* `CobordismSingularities.Excision.IsBand.pushBand`: the band is kept.
* `CobordismSingularities.Excision.IsBand.pushBand_eq_self`: no shift does nothing.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismLow.DimensionOne (pullField pullPoint)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k m : ℕ} {X : SingularityShape n (k + 1)} {K : Fin n → ℕ} {a b : SimplexCategory}

variable (x : StructuredFamily (fieldStructure (bandType X)) m K a)
  (h : RadialMove (TopologicalSimplex a.len))

/-- A family with weights moved in the top radial, the weights cut down to the band's height. -/
def pushBand : StructuredFamily (fieldStructure (bandType X)) m K a :=
  ⟨(pushField (forgetBand x) h).family, ({
    value := fun p ↦ (value (pushField (forgetBand x) h) p, fun lab ↦
      min ((value x ((fits_move (forgetBand x) h).oldPoint p)).2 lab)
        (max (1 - |p.1.1.1 (n + 2)|) 0))
    continuous_value := by
      let o : (pushField (forgetBand x) h).family.total → x.family.total :=
        fun p ↦ (fits_move (forgetBand x) h).oldPoint p
      have ho : Continuous o :=
        ((h.move (pushCoord (forgetBand x))).homeo.symm.continuous.comp
          continuous_subtype_val).subtype_mk _
      refine ((pushField (forgetBand x) h).str : TangentField (configType X) _).continuous_value
        |>.prodMk (continuous_pi fun lab ↦ ?_)
      have hv := ((x.str : TangentField (bandType X) x.family.total).continuous_value.comp ho).snd
      have hr : Continuous fun p : (pushField (forgetBand x) h).family.total ↦
          p.1.1.1 (n + 2) :=
        (continuous_apply (n + 2)).comp
          (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
      exact ((continuous_apply lab).comp hv).min ((continuous_const.sub hr.abs).max
        continuous_const)
    isAdmissible := fun _ ↦ ⟨trivial, trivial⟩ } :
    TangentField (bandType X) (pushField (forgetBand x) h).family.total)⟩

/-- The parts are the moved parts. -/
theorem part_pushBand (β : Fin m) :
    (pushBand x h).family.part β = pushPoint h '' x.family.part β :=
  part_pushField (forgetBand x) h β

/-- The points are the moved points. -/
theorem total_pushBand : (pushBand x h).family.total = pushPoint h '' x.family.total :=
  total_pushField (forgetBand x) h

/-- The value at a moved point. -/
theorem value_pushBand (p : x.family.total) (hp : pushPoint h p.1 ∈ (pushBand x h).family.total) :
    value (pushBand x h) ⟨pushPoint h p.1, hp⟩ =
      (pushValue (h.speed p.1.2 (p.1.1.1 (n + 2))) (value x p).1, fun lab ↦
        min ((value x p).2 lab) (max (1 - |h.toFun p.1.2 (p.1.1.1 (n + 2))|) 0)) := by
  have e := value_pushField (forgetBand x) h p hp
  have hq : (fits_move (forgetBand x) h).oldPoint ⟨pushPoint h p.1, hp⟩ = p :=
    Subtype.ext ((h.move (pushCoord (forgetBand x))).homeo.symm_apply_eq.2
      (apply_move_pushCoord (forgetBand x) h p.1).symm)
  refine Prod.ext e (funext fun lab ↦ ?_)
  have hr : (pushPoint h p.1).1.1 (n + 2) = h.toFun p.1.2 (p.1.1.1 (n + 2)) :=
    Function.update_self _ _ _
  refine (congrArg (fun q : x.family.total ↦
    min ((value x q).2 lab) (max (1 - |(pushPoint h p.1).1.1 (n + 2)|) 0)) hq).trans ?_
  exact congrArg (fun r : ℝ ↦ min ((value x p).2 lab) (max (1 - |r|) 0)) hr

/-- **Moves commute with pullbacks.** -/
theorem pullField_pushBand (u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)) :
    pullField u (pushBand x h) = pushBand (pullField u x) (h.pull u) := by
  have hc := pullField_pushField (forgetBand x) h u
  refine StructuredFamily.eq_of_value_eq (congrArg Sigma.fst hc :) fun p hp hp' ↦ ?_
  obtain ⟨q, hq, rfl⟩ := (total_pushBand (pullField u x) (h.pull u)).subset hp'
  exact ((value_pushBand x h (pullPoint u x.1 ⟨q, hq⟩)
    (pullPoint u (pushBand x h).1 ⟨_, hp⟩).2).trans
    (value_pushBand (pullField u x) (h.pull u) ⟨q, hq⟩ hp').symm :)

/-- The collar point of a moved point. -/
theorem collarPoint_pushPoint {l : ℕ} (g : RadialMove (TopologicalSimplex l)) (p : Point n l) :
    collarPoint k (pushPoint g p) =
      ((Function.update (collarPoint k p).1.1 0 (g.toFun p.2 ((collarPoint k p).1.1 0)), p.1.2),
        p.2) := by
  refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
  have h0 : (0 : ℕ) ∈ collarCoords k := mem_insert _ _
  by_cases hq : q = 0
  · subst hq
    simp [collarPoint, fold, coordPart, pushPoint, indicator_of_mem h0, g.toFun_abs]
  · by_cases hm : q ∈ collarCoords k
    · simp [collarPoint, fold, coordPart, pushPoint, indicator_of_mem hm, hq]
    · simp [collarPoint, pushPoint, indicator_of_notMem hm, hq]

/-- A moved point has the collar point of another only if the points have one collar point. -/
theorem collarPoint_eq_of_pushPoint {l : ℕ} {g : RadialMove (TopologicalSimplex l)}
    {p q : Point n l} (e : collarPoint k (pushPoint g q) = collarPoint k (pushPoint g p)) :
    collarPoint k q = collarPoint k p := by
  rw [collarPoint_pushPoint, collarPoint_pushPoint] at e
  simp only [Prod.ext_iff] at e
  obtain ⟨⟨he, ht⟩, hs⟩ := e
  refine Prod.ext (Prod.ext (funext fun r ↦ ?_) ht) hs
  have hr := congrFun he r
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Function.update_self] at hr
    rw [hs] at hr
    exact (g.strictMono_toFun _).injective hr
  · simpa [hr0] using hr

/-- Points over one point of the collar have one time and parameter. -/
theorem timeParam_eq_of_collarPoint_eq {l : ℕ} {p q : Point n l}
    (e : collarPoint k q = collarPoint k p) : q.1.2 = p.1.2 ∧ q.2 = p.2 := by
  simp only [collarPoint, Prod.ext_iff] at e
  exact ⟨e.1.2, e.2⟩

/-- A link vector changes with the top radial components of the frame. -/
theorem IsLinkVector.pushVector {lab : X.Label (Fin.last k).succ} {j : Fin (k + 1)}
    {xE : HigherBord.TotalInf n 0} {f : Fin n → Ambient n} {d : Fin (n - (j : ℕ))}
    {e : Ambient n} (he : IsLinkVector lab j xE f d e) (c : ℝ) :
    IsLinkVector lab j xE (fun q ↦ Excision.pushVector c (f q)) d (Excision.pushVector c e) := by
  obtain ⟨zE, hE, h₁, h₂, r, w, h₃, rfl⟩ := he
  refine ⟨zE, hE, h₁, h₂, r, w, h₃, ?_⟩
  let L : Ambient n →ₗ[ℝ] Ambient n :=
    { toFun := Excision.pushVector c
      map_add' := fun u v ↦ Prod.ext (funext fun q ↦ by
        by_cases hq : q = 0
        · subst hq; simp [Excision.pushVector, mul_add]
        · simp [Excision.pushVector, hq]) rfl
      map_smul' := fun u v ↦ Prod.ext (funext fun q ↦ by
        by_cases hq : q = 0
        · subst hq; simp [Excision.pushVector, mul_left_comm]
        · simp [Excision.pushVector, hq]) rfl }
  have h0 : linkEmb (k + 1) k zE.1.2.1 0 = 0 :=
    linkEmb_eq_zero (fun q ↦ by simp only [linkCoord]; split_ifs <;> omega) _
  have hlink : L (linkEmb (k + 1) k zE.1.2.1, 0) = (linkEmb (k + 1) k zE.1.2.1, 0) :=
    Prod.ext (funext fun q ↦ by
      by_cases hq : q = 0
      · subst hq; simp [L, Excision.pushVector, h0]
      · simp [L, Excision.pushVector, hq]) rfl
  show L _ = _
  rw [map_add, map_add, map_sum, hlink]
  refine congrArg _ (congrArg₂ _ ?_ (Finset.sum_congr rfl fun q _ ↦ L.map_smul _ _))
  split_ifs with hq
  exacts [L.map_smul _ _, map_zero L]

/-- **Products commute with changes of the top radial.** -/
theorem update_mem_productSet {l : ℕ} {lab : X.Label (Fin.last k).succ} {w : Point n l}
    {f : Fin n → Ambient n} {z : Point n l × ConfigValue X}
    (hz : z ∈ productSet lab {(w, f)}) (r c : ℝ) :
    ((((Function.update z.1.1.1 0 r, z.1.1.2), z.1.2), pushValue c z.2) :
      Point n l × ConfigValue X) ∈ productSet lab
        {(((Function.update w.1.1 0 r, w.1.2), w.2), fun q ↦ pushVector c (f q))} := by
  obtain ⟨_, rfl, j, zE, hE, h₁, h₂, h₃⟩ := hz
  have h0 : linkEmb (k + 1) k zE.1.1.1 0 = 0 :=
    linkEmb_eq_zero (fun q ↦ by simp only [linkCoord]; split_ifs <;> omega) _
  refine ⟨_, rfl, j, zE, hE, ?_, h₂, fun d ↦ ?_⟩
  · rw [h₁]
    refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
    by_cases hq : q = 0
    · subst hq; simp [h0]
    · simp [hq]
  · split_ifs with hd
    · exact ((dif_pos hd).mp (h₃ d)).pushVector c
    · show pushVector c (z.2.2 d) = 0
      rw [(dif_neg hd).mp (h₃ d)]
      simp [pushVector]

/-- A weight of a banded family is not negative. -/
theorem IsBand.weight_nonneg {x : StructuredFamily (fieldStructure (bandType X)) m K a}
    (hx : IsBand x) (p : x.family.total) (lab : X.Label (Fin.last k).succ) :
    0 ≤ (value x p).2 lab := by
  by_cases hc : k < codim (value x p).1 ∨ 1 ≤ |coordPart n p.1.1.1 0|
  · rw [hx.off p hc]
    exact le_rfl
  · rw [not_or, not_lt, not_le] at hc
    obtain ⟨lab', f, -, hall, -⟩ := hx.product p hc.1 hc.2.le
    rw [(hall p rfl hc.1).2]
    exact indicator_nonneg (fun _ _ ↦ le_max_right _ _) _

/-- The height of the band at a moved point is at most that at the point. -/
theorem abs_le_abs_toFun {l : ℕ} {g : RadialMove (TopologicalSimplex l)}
    (hg : ∀ s r, 0 ≤ r → r ≤ g.toFun s r) (s : TopologicalSimplex l) (r : ℝ) :
    |r| ≤ |g.toFun s r| :=
  (hg s _ (abs_nonneg r)).trans_eq (g.toFun_abs s r)

variable {x h}

/-- **The band is kept.** A family with the fixed band has it after a move which does not bring
points nearer to the wall. -/
theorem IsBand.pushBand (hx : IsBand x) (hh : ∀ s r, 0 ≤ r → r ≤ h.toFun s r) :
    IsBand (Excision.pushBand x h) := by
  have hr : ∀ q : x.family.total, coordPart n (pushPoint h q.1).1.1 0 =
      h.toFun q.1.2 (q.1.1.1 (n + 2)) := fun q ↦ by simp [coordPart, pushPoint]
  have hpt : ∀ p' : (Excision.pushBand x h).family.total, ∃ q : x.family.total,
      p'.1 = pushPoint h q.1 ∧ value (Excision.pushBand x h) p' =
        (pushValue (h.speed q.1.2 (q.1.1.1 (n + 2))) (value x q).1, fun lab ↦
          min ((value x q).2 lab) (max (1 - |h.toFun q.1.2 (q.1.1.1 (n + 2))|) 0)) := by
    rintro ⟨p', hp'⟩
    obtain ⟨q, hq, rfl⟩ := (total_pushBand x h).subset hp'
    exact ⟨⟨q, hq⟩, rfl, value_pushBand x h ⟨q, hq⟩ hp'⟩
  refine ⟨fun p' hc hr' ↦ ?_, fun p' q' hc hc' hr' e β hβ ↦ ?_, fun p' q' hc hr' e lab hlab ↦ ?_,
    fun p' hp' ↦ ?_⟩
  · obtain ⟨p, hp, hv⟩ := hpt p'
    rw [hv] at hc
    rw [hp, hr] at hr'
    obtain ⟨lab, f, hf, hall, hex⟩ := hx.product p hc
      ((abs_le_abs_toFun hh p.1.2 _).trans hr')
    let r₀ : ℝ := (collarPoint k p.1).1.1 0
    let c := h.speed p.1.2 r₀
    have hr₀ : r₀ = |p.1.1.1 (n + 2)| := by
      simp [r₀, collarPoint, fold, coordPart, collarCoords]
    refine ⟨lab, fun q ↦ pushVector c (f q), fun q ↦ ⟨fun t ht ↦ ?_, fun hq ↦ ?_⟩,
      fun q' e hc' ↦ ?_, fun z' hz' ↦ ?_⟩
    · have ht0 : t ≠ 0 := fun e ↦ ht (e ▸ mem_insert _ _)
      simpa [pushVector, ht0] using (hf q).1 t ht
    · show pushVector c (f q) = 0
      rw [(hf q).2 hq]
      simp [pushVector]
    · obtain ⟨q, hq, hvq⟩ := hpt q'
      rw [hvq] at hc' ⊢
      rw [hp, hq] at e
      have e₀ := collarPoint_eq_of_pushPoint e
      obtain ⟨hprod, hw⟩ := hall q e₀ hc'
      have hs : q.1.2 = p.1.2 := (timeParam_eq_of_collarPoint_eq e₀).2
      have hq0 : foldedCoord q.1.1.1 (value x q).1 0 = r₀ := by
        have e₁ := congrArg (fun z : Point n a.len ↦ z.1.1 0) e₀
        rw [← show (collarPoint k q.1).1.1 0 = r₀ from e₁]
        simp only [collarPoint,
          indicator_of_mem (show (0 : ℕ) ∈ collarCoords k from mem_insert _ _)]
        show fold _ _ 0 = fold _ _ 0
        rw [fold, fold, if_pos (by have : codim (value x q).1 ≤ k := hc'; omega),
          if_pos one_pos]
      refine ⟨?_, ?_⟩
      · have hu := update_mem_productSet hprod (h.toFun p.1.2 r₀) c
        rw [hq, hp, collarPoint_pushPoint]
        refine Set.mem_of_eq_of_mem ((pushEntry_foldedCoord h q.1 _).symm.trans ?_) hu
        simp only [pushEntry, foldedPoint, hq0, hs, c]
      · funext l
        show min ((value x q).2 l) _ = _
        rw [hw, hp, hr]
        have habs : |h.toFun q.1.2 (q.1.1.1 (n + 2))| = |h.toFun p.1.2 (p.1.1.1 (n + 2))| := by
          rw [← h.toFun_abs, ← h.toFun_abs, hs]
          refine congrArg _ ?_
          have e₁ := congrArg (fun z : Point n a.len ↦ z.1.1 0) e₀
          simpa [collarPoint, fold, coordPart, collarCoords] using e₁
        rw [habs]
        by_cases hl : l = lab
        · subst hl
          rw [bandWeight, bandWeight, indicator_of_mem (mem_singleton _),
            indicator_of_mem (mem_singleton _)]
          refine min_eq_right (max_le_max ?_ le_rfl)
          have := abs_le_abs_toFun hh p.1.2 (p.1.1.1 (n + 2))
          simp only [coordPart, Nat.add_zero]
          linarith
        · rw [bandWeight, bandWeight, indicator_of_notMem (mt mem_singleton_iff.1 hl),
            indicator_of_notMem (mt mem_singleton_iff.1 hl)]
          exact min_eq_left (le_max_right _ _)
    · rw [hp, collarPoint_pushPoint] at hz'
      have hu := update_mem_productSet hz' r₀ c⁻¹
      have hw : ((((Function.update (Function.update (collarPoint k p.1).1.1 0
          (h.toFun p.1.2 r₀)) 0 r₀, p.1.1.2), p.1.2) : Point n a.len),
            fun q ↦ pushVector c⁻¹ (pushVector c (f q))) = (collarPoint k p.1, f) := by
        refine Prod.ext (by simp [r₀, collarPoint])
          (funext fun q ↦ Prod.ext (funext fun t ↦ ?_) rfl)
        have hc0 : c ≠ 0 := (h.speed_pos _ _).ne'
        by_cases ht : t = 0
        · subst ht; simp [pushVector, hc0]
        · simp [pushVector, ht]
      rw [hw] at hu
      obtain ⟨q, hqc, hqz⟩ := hex _ hu
      have hmem : pushPoint h q.1 ∈ (Excision.pushBand x h).family.total :=
        (total_pushBand x h).symm ▸ mem_image_of_mem _ q.2
      refine ⟨⟨_, hmem⟩, ?_, ?_⟩
      · show collarPoint k (pushPoint h q.1) = _
        rw [hp, collarPoint_pushPoint, collarPoint_pushPoint, hqc]
        simp [show q.1.2 = p.1.2 from (timeParam_eq_of_collarPoint_eq hqc).2,
          show q.1.1.2 = p.1.1.2 from (timeParam_eq_of_collarPoint_eq hqc).1]
      · rw [value_pushBand x h q hmem, foldedPoint]
        refine (pushEntry_foldedCoord h q.1 (value x q).1).symm.trans ?_
        rw [show ((((foldedCoord q.1.1.1 (value x q).1, q.1.1.2), q.1.2), (value x q).1) :
          Point n a.len × ConfigValue X) = _ from hqz]
        obtain ⟨_, rfl, j, zE, -, h₁, -⟩ := hz'
        have h0 : linkEmb (k + 1) k zE.1.1.1 0 = 0 :=
          linkEmb_eq_zero (fun q ↦ by simp only [linkCoord]; split_ifs <;> omega) _
        simp only [pushEntry, Function.update_self, Function.update_idem, pushValue_pushValue]
        have hz0 : z'.1.1.1 0 = h.toFun p.1.2 r₀ := by simp [h₁, h0, r₀]
        have hs : z'.1.2 = p.1.2 := by simp [h₁]
        rw [hs, show h.speed p.1.2 r₀ * c⁻¹ = 1 from mul_inv_cancel₀ (h.speed_pos _ _).ne',
          pushValue_one, ← hz0, Function.update_eq_self, ← hs]
  · obtain ⟨p, hp, hv⟩ := hpt p'
    obtain ⟨q, hq, hvq⟩ := hpt q'
    rw [hv] at hc
    rw [hvq] at hc'
    rw [hp, hr] at hr'
    rw [hp, hq] at e
    rw [part_pushBand, hp] at hβ
    rw [part_pushBand, hq]
    obtain ⟨p₀, hp₀, he⟩ := hβ
    have hinj : p₀ = p.1 := (h.move (n := n) (pushCoord (forgetBand x))).homeo.injective
      ((apply_move_pushCoord (forgetBand x) h p₀).trans
        (he.trans (apply_move_pushCoord (forgetBand x) h p.1).symm))
    rw [hinj] at hp₀
    exact ⟨q.1, hx.part p q hc hc' ((abs_le_abs_toFun hh p.1.2 _).trans hr')
      (collarPoint_eq_of_pushPoint e) β hp₀, rfl⟩
  · obtain ⟨p, hp, hv⟩ := hpt p'
    obtain ⟨q, hq, hvq⟩ := hpt q'
    rw [hv] at hc ⊢
    rw [hvq] at hlab
    rw [hp, hr] at hr'
    rw [hp, hq] at e
    have h0 : p.1.1.1 (n + 2) = 0 :=
      (h.strictMono_toFun p.1.2).injective (hr'.trans (h.toFun_zero _).symm)
    refine lt_min (hx.wall p q hc (by simpa [coordPart] using h0)
      (collarPoint_eq_of_pushPoint e) lab hlab) ?_
    simp [hr']
  · obtain ⟨p, hp, hv⟩ := hpt p'
    rw [hv] at hp' ⊢
    rw [hp, hr] at hp'
    funext lab
    show min ((value x p).2 lab) _ = 0
    rcases hp' with hc | hr'
    · rw [hx.off p (Or.inl hc)]
      exact min_eq_left (le_max_right _ _)
    · rw [max_eq_right (by linarith)]
      exact min_eq_right (hx.weight_nonneg p lab)

/-- Without a shift a family with the fixed band is unchanged. -/
theorem IsBand.pushBand_eq_self (hx : IsBand x) (h₀ : ∀ q, h.shift q = 0) :
    Excision.pushBand x h = x := by
  have hf := pushField_eq_self (forgetBand x) h h₀
  refine StructuredFamily.eq_of_value_eq (congrArg Sigma.fst hf :) fun p hp hp' ↦ ?_
  have hfix : pushPoint h p = p := by simp [pushPoint, RadialMove.toFun, h₀]
  have hp'' : pushPoint h p ∈ (Excision.pushBand x h).family.total := hfix.symm ▸ hp
  refine Eq.trans ((congrArg (value (Excision.pushBand x h))
    (Subtype.ext hfix.symm : (⟨p, hp⟩ : (Excision.pushBand x h).family.total) = ⟨_, hp''⟩)).trans
    (value_pushBand x h ⟨p, hp'⟩ hp'')) ?_
  have hspeed : h.speed p.2 (p.1.1 (n + 2)) = 1 :=
    h.speed_eq_one_of_fixed _ (δ := |p.1.1 (n + 2)| + 1) (fun r _ ↦ h₀ _) (lt_add_one _)
  have hg : h.toFun p.2 (p.1.1 (n + 2)) = p.1.1 (n + 2) := by simp [RadialMove.toFun, h₀]
  rw [hspeed]
  refine Prod.ext (pushValue_one _) (funext fun lab ↦ ?_)
  show min _ (max (1 - |h.toFun p.2 (p.1.1 (n + 2))|) 0) = _
  rw [hg]
  refine min_eq_left ?_
  by_cases hc : k < codim (value x ⟨p, hp'⟩).1 ∨ 1 ≤ |coordPart n p.1.1 0|
  · rw [hx.off ⟨p, hp'⟩ hc]
    exact le_max_right _ _
  · rw [not_or, not_lt, not_le] at hc
    obtain ⟨lab', f, -, hall, -⟩ := hx.product ⟨p, hp'⟩ hc.1 hc.2.le
    rw [(hall ⟨p, hp'⟩ rfl hc.1).2]
    exact indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ le_max_right _ _

end CobordismSingularities.Excision
