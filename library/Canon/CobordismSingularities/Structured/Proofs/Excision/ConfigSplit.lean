import Canon.CobordismSingularities.Proofs.Excision.ConfigSplit
import Canon.CobordismSingularities.Structured.Proofs.Excision.Config

/-!
# The linkage of structured configurations and their splittings

In a configuration of structured strata the copies of one point of a stratum are linked with each
other, and a point on the wall of codimension `i` is linked with the point of the stratum `i` below
it.  The linkage is
closed and joins no two parts.  So a locally constant colouring which gives linked points one
colour splits a configuration into configurations: near a wall the colour is constant along the
radial segments, hence that of the stratum.

## Main definitions

* `CobordismSingularities.Structured.Excision.coneLinkage X`: the linkage.

## Main results

* `CobordismSingularities.Structured.Excision.isClosed_coneLinkage`.
* `CobordismSingularities.Structured.Excision.IsConfig.mem_part_of_linked`: parts are unions of
  linkage classes.
* `CobordismSingularities.Structured.Excision.IsConfig.of_selection`, `IsConfig.splitField`:
  saturated colour classes are configurations.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision (coordPart fold liftVector IsStandIn Linkage IsLinkedConst
  pointValue radialCoord_notMem)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} (X : ConfigShape n k)

/-- The linkage of configurations: the first point has codimension `j ≤ i`, the second `i`, the
first lies on the wall of codimension `i` if `j < i`, and both agree, up to signs of radial
coordinates, in the coordinates of the stratum `i`. -/
def coneLinkage : Linkage (configType X) :=
  {w | ∃ j i : Fin (k + 1), j ≤ i ∧ w.1.1.1 0 = (j : ℕ) ∧ w.2.1.1 0 = (i : ℕ) ∧
    (j < i → coordPart n w.1.1.1 (k - i) = 0) ∧
    ∀ q ∈ stratumCoords k i,
      fold (k - i) (coordPart n w.1.1.1) q = fold (k - i) (coordPart n w.2.1.1) q}

/-- The linkage of configurations is closed. -/
theorem isClosed_coneLinkage : IsClosed (coneLinkage X) := by
  have hfold : ∀ c q, Continuous fun y : ℕ → ℝ ↦ fold c (coordPart n y) q := fun c q ↦ by
    by_cases h : q < c
    · simp only [fold, coordPart, if_pos h]
      exact (continuous_apply _).abs
    · simp only [fold, coordPart, if_neg h]
      exact continuous_apply _
  have h₁ : Continuous fun w : (Ambient n × (configType X).Value) ×
      (Ambient n × (configType X).Value) ↦ w.1.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have h₂ : Continuous fun w : (Ambient n × (configType X).Value) ×
      (Ambient n × (configType X).Value) ↦ w.2.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  simp only [coneLinkage, ofPred_exists]
  refine isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun i ↦ ?_
  by_cases hji : j ≤ i
  · simp only [hji, true_and, ofPred_and, ofPred_forall]
    refine (isClosed_eq ((continuous_apply 0).comp h₁) continuous_const).inter
      ((isClosed_eq ((continuous_apply 0).comp h₂) continuous_const).inter
        ((isClosed_iInter fun _ ↦ isClosed_eq ((continuous_apply _).comp h₁) continuous_const).inter
          (isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦
            isClosed_eq ((hfold _ q).comp h₁) ((hfold _ q).comp h₂))))
  · simp [hji]

variable {X}

/-- The offset of a wall vanishes at the coordinates of the stratum below and at its radial
coordinate. -/
theorem IsWalls.offset_eq_zero_below {i : Fin k} {β : StratumRep X i.succ} (h : IsWalls i β)
    {j : ℕ} {e pt : ℕ → ℝ} (hpt : ((e, 0), (pt, 0)) ∈ β.walls j) {q : ℕ}
    (hq : q ∈ stratumCoords k ((i : ℕ) + 1) ∨ q = radialCoord k i) : pt q = 0 := by
  refine (h.support j _ hpt q ?_).1
  rintro ⟨p, rfl⟩
  rcases hq with hq | hq
  · exact linkCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _) p hq
  · exact linkCoord_ne_radialCoord i.isLt p hq

variable {m m' : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}

/-- A point of a configuration has the tag of its codimension. -/
theorem IsConfigPart.tag {β : Fin m} (hσ : IsConfigPart σ β) {p : σ.family.total}
    (hp : p.1 ∈ σ.family.part β) {j : ℕ} (hj : p.1.1.1 0 = j) : codim (value σ p) = j := by
  have h := (hσ.standIn p hp).tag
  rw [hj] at h
  exact_mod_cast h.symm

/-- **The point of the stratum below.** Under a point of a part on the wall of the stratum
`i + 1` lies a point of the part on that stratum with the same coordinates there, and the link over
a frame of its value has points. -/
theorem IsConfigPart.exists_below {β : Fin m} (hσ : IsConfigPart σ β) {p : σ.family.total}
    (hp : p.1 ∈ σ.family.part β) {i : Fin k} (hle : codim (value σ p) ≤ i)
    (h0 : coordPart n p.1.1.1 (radialCoord k i) = 0) :
    ∃ (p' : σ.family.total) (R : StratumRep X i.succ), p'.1 ∈ σ.family.part β ∧
      value σ p' = mkValue i.succ R ∧ (∃ j, (X.link i R.frame j).Nonempty) ∧
        p'.1.2 = p.1.2 ∧ p'.1.1.2 = p.1.1.2 ∧
          ∀ r ∈ stratumCoords k ((i : ℕ) + 1), fold (k - ((i : ℕ) + 1)) (coordPart n p'.1.1.1) r =
            fold (k - ((i : ℕ) + 1)) (coordPart n p.1.1.1) r := by
  have hr : radialCoord k i < k - codim (value σ p) := by
    have := i.isLt
    simp only [radialCoord]
    omega
  obtain ⟨O, -, hO, c, hc, hiff⟩ := hσ.collar i (timeParam p.1)
    ((σ.family.isBordismFamily β).mem_box _ hp)
  obtain ⟨w, ⟨zS, ⟨p', hp', rfl⟩, R, hR, r, -, rfl⟩, j', e, rE, hE, pt, r', hover, h₁, -⟩ :=
    (hiff (((foldedCoord p.1.1.1 (value σ p), p.1.1.2), p.1.2), value σ p) hO hle (by
      show fold (k - codim (value σ p)) _ _ < c
      rw [fold, if_pos hr, h0]
      simpa using hc)).1 ⟨p.1, hp, rfl⟩
  let p'' : σ.family.total := ⟨p', σ.family.mem_total_of_mem_part hp'⟩
  change (((foldedCoord p.1.1.1 (value σ p), p.1.1.2), p.1.2) : Point n a.len) =
    ((pt + (_ + foldedCoord p'.1.1 (value σ p'')), p'.1.2), p'.2) at h₁
  change value σ p'' = mkValue i.succ R at hR
  have hc' : codim (value σ p'') = (i : ℕ) + 1 := by
    rw [hR]
    rfl
  refine ⟨p'', R, hp', hR, ⟨j', _, hE⟩, (congrArg Prod.snd h₁).symm,
    (congrArg (fun z : Point n a.len ↦ z.1.2) h₁).symm, fun q hq ↦ ?_⟩
  have hne : q ≠ radialCoord k i := fun e ↦ radialCoord_notMem i (e ▸ hq)
  have e := congrFun (congrArg (fun z : Point n a.len ↦ z.1.1) h₁) q
  simp only [foldedCoord, hc', Pi.add_apply,
    (hσ.walls p'' hp' i R hR).1.offset_eq_zero_below hover.offset (Or.inl hq),
    Pi.single_eq_of_ne hne, zero_add] at e
  rw [← e]
  rcases hq with hq | ⟨hq, -⟩
  · have : q < k - codim (value σ p) := by omega
    simp [fold, hq, this]
  · have h₃ : ¬q < k - codim (value σ p) := by omega
    have h₄ : ¬q < k - ((i : ℕ) + 1) := by omega
    simp [fold, h₃, h₄]

/-- **A point on a wall lies over one of the stratum.** A point of a part which is linked with a
point has that point in its part, and either is a copy of it, with its value, or lies on the wall
over it. -/
theorem IsConfig.mem_part_of_linked (hσ : IsConfig σ) {p q : σ.family.total}
    (hs : p.1.2 = q.1.2) (ht : p.1.1.2 = q.1.1.2)
    (hR : (pointValue σ p, pointValue σ q) ∈ coneLinkage X) {β : Fin m}
    (hp : p.1 ∈ σ.family.part β) : q.1 ∈ σ.family.part β := by
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
  obtain ⟨j, i, hji, hpj, hqi, hwall, hcoord⟩ := hR
  change p.1.1.1 0 = ((j : ℕ) : ℝ) at hpj
  change q.1.1.1 0 = ((i : ℕ) : ℝ) at hqi
  have hcq := (hσ γ).tag hγ hqi
  have hsq := (hσ γ).standIn q hγ
  have hcp := (hσ β).tag hp hpj
  -- the point of the part over which the first point lies
  obtain ⟨p', hp', hcp', hs', ht', hfold⟩ : ∃ p' : σ.family.total, p'.1 ∈ σ.family.part β ∧
      codim (value σ p') = i ∧ p'.1.2 = p.1.2 ∧ p'.1.1.2 = p.1.1.2 ∧
        ∀ r ∈ stratumCoords k i, fold (k - i) (coordPart n p'.1.1.1) r =
          fold (k - i) (coordPart n p.1.1.1) r := by
    rcases hji.eq_or_lt with rfl | hlt
    · exact ⟨p, hp, hcp, rfl, rfl, fun _ _ ↦ rfl⟩
    obtain ⟨i', rfl⟩ : ∃ i' : Fin k, i = i'.succ :=
      ⟨i.pred (Fin.ne_zero_of_lt hlt), (Fin.succ_pred _ _).symm⟩
    have hji' : codim (value σ p) ≤ i' := by
      have := Fin.lt_def.1 hlt
      simp only [Fin.val_succ] at this
      omega
    obtain ⟨p', R, hp', hR, -, hs', ht', hfold⟩ := (hσ β).exists_below hp hji' (hwall hlt)
    refine ⟨p', hp', ?_, hs', ht', by rwa [Fin.val_succ]⟩
    rw [hR, Fin.val_succ]
    rfl
  -- its copy at the second point
  obtain ⟨hmem, -⟩ := (hσ β).invariant p' hp' q.1.1.1 (by rwa [hcp', ← hcq]) (by
    funext r
    by_cases hr : r ∈ stratumCoords k i
    · simp only [foldedCoord, hcp']
      exact ((hfold r hr).trans (hcoord r hr)).symm
    · have h₁ := (hσ β).support p' hp' r (by rwa [hcp'])
      have h₂ := (hσ γ).support q hγ r (by rwa [hcq])
      simp only [foldedCoord, hcp', fold, h₁, h₂])
  have e : ((q.1.1.1, p'.1.1.2), p'.1.2) = q.1 :=
    Prod.ext (Prod.ext rfl (ht'.trans ht)) (hs'.trans hs)
  rwa [e] at hmem

/-- Being in one part respects the linkage. -/
theorem IsConfig.isLinkedConst_part (hσ : IsConfig σ) :
    IsLinkedConst (coneLinkage X) σ (Tower.labelAt σ.family) := fun p _ hs ht hR ↦
  (Tower.labelAt_eq (hσ.mem_part_of_linked hs ht hR (Tower.mem_part_labelAt σ.family p))).symm

/-- **The colour along a cone.** Near the wall of a stratum a locally constant colouring which
respects the linkage gives a point the colour of the point of the stratum below it. -/
theorem IsConfigPart.colour_eq_of_cone (hk : k ≤ n) {β : Fin m} (hσ : IsConfigPart σ β)
    {ι : Type*}
    {χ : σ.family.total → ι} (hχ : IsLocallyConstant χ)
    (hlink : IsLinkedConst (coneLinkage X) σ χ) {i : Fin k}
    {O : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)} {c : ℝ}
    (hiff : ∀ z : Point n a.len × ConfigValue X, timeParam z.1 ∈ O → codim z.2 ≤ i →
      z.1.1.1 (radialCoord k i) < c → (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β)))
    {z : Point n a.len × ConfigValue X} (hO : timeParam z.1 ∈ O)
    (hc : z.1.1.1 (radialCoord k i) < c) {p pS : σ.family.total}
    (hp : p.1 ∈ σ.family.part β) (hpS : pS.1 ∈ σ.family.part β)
    (hz : z = (((foldedCoord p.1.1.1 (value σ p), p.1.1.2), p.1.2), value σ p))
    (hcone : z ∈ coneSet i
      {(((foldedCoord pS.1.1.1 (value σ pS), pS.1.1.2), pS.1.2), value σ pS)}) :
    χ p = χ pS := by
  obtain ⟨w, ⟨zS, rfl, R, hR, r, hr, rfl⟩, j, e₀, rE, hE, pt, r', hover, h₁, h₂⟩ := hcone
  subst hz
  simp only at h₁ h₂ hR hO hc
  have hiS : codim (value σ pS) = (i : ℕ) + 1 := by
    rw [hR]
    rfl
  have hj : codim (value σ p) = j := by
    rw [h₂]
    rfl
  have hji := j.isLt
  have hik := i.isLt
  have ht₁ : p.1.1.2 = pS.1.1.2 := (congrArg (fun q : Point n a.len ↦ q.1.2) h₁ :)
  have hs₁ : p.1.2 = pS.1.2 := (congrArg Prod.snd h₁ :)
  have hrk : radialCoord k i < k - j := by simp only [radialCoord]; omega
  let pos := n + 2 + radialCoord k i
  have hsupp : foldedCoord pS.1.1.1 (value σ pS) (radialCoord k i) = 0 := by
    have h := hσ.support pS hpS (radialCoord k i) (by rw [hiS]; exact radialCoord_notMem i)
    simp only [foldedCoord, fold, h, abs_zero, ite_self]
  have hpt0 : pt (radialCoord k i) = 0 :=
    (hσ.walls pS hpS i R hR).1.offset_eq_zero_below hover.offset (Or.inr rfl)
  have hp1 : foldedCoord p.1.1.1 (value σ p) = pt + (Pi.single (radialCoord k i) r +
      foldedCoord pS.1.1.1 (value σ pS)) :=
    congrArg (fun q : Point n a.len ↦ q.1.1) h₁
  have hra : r = |p.1.1.1 pos| := by
    have e := congrFun hp1 (radialCoord k i)
    simp only [Pi.add_apply, hpt0, hsupp, zero_add, Pi.single_eq_same, add_zero] at e
    rw [← e]
    simp [foldedCoord, hj, fold, hrk, coordPart, pos]
  let y : unitInterval → ℕ → ℝ := fun t ↦ Function.update p.1.1.1 pos (t * p.1.1.1 pos)
  have hfold : ∀ t, foldedCoord (y t) (value σ p) = pt + (Pi.single (radialCoord k i) (t * r) +
      foldedCoord pS.1.1.1 (value σ pS)) := fun t ↦ by
    funext q
    by_cases hq : q = radialCoord k i
    · subst hq
      simp only [Pi.add_apply, hpt0, hsupp, zero_add, Pi.single_eq_same, add_zero]
      simp [foldedCoord, hj, fold, hrk, coordPart, y, pos, hra, abs_mul, abs_of_nonneg t.2.1]
    · have e := congrFun hp1 q
      have hne : n + 2 + q ≠ pos := by simp only [pos]; omega
      simp only [Pi.add_apply, Pi.single_eq_of_ne hq] at e ⊢
      rw [← e]
      simp only [foldedCoord, fold, coordPart, y, Function.update_of_ne hne]
  have hr_eq : foldedCoord p.1.1.1 (value σ p) (radialCoord k i) = r := by
    rw [hp1]
    simp [hpt0, hsupp, zero_add]
  -- the radial segment lies in the part, with one value
  have hseg : ∀ t, ∃ h : ((y t, p.1.1.2), p.1.2) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = value σ p := fun t ↦ by
    let zt : Point n a.len × ConfigValue X :=
      (((foldedCoord (y t) (value σ p), p.1.1.2), p.1.2), value σ p)
    obtain ⟨q, hq, hzq⟩ : zt ∈ strata σ β := by
      refine (hiff zt hO ((hj.trans_le (Nat.le_of_lt_succ hji))) ?_).2
        ⟨_, ⟨_, ⟨pS.1, hpS, rfl⟩, R, hR, t * r, mul_nonneg t.2.1 hr, rfl⟩, j, e₀, rE, hE, pt, r',
          hover, Prod.ext (Prod.ext (hfold t) ht₁) hs₁, h₂⟩
      show foldedCoord (y t) (value σ p) (radialCoord k i) < c
      rw [hfold t]
      simp only [Pi.add_apply, hpt0, hsupp, zero_add, Pi.single_eq_same, add_zero]
      exact lt_of_le_of_lt (mul_le_of_le_one_left hr t.2.2) (by rwa [← hr_eq])
    have hv : value σ p = value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩ := congrArg Prod.snd hzq
    have hstand : IsStandIn n (codim (value σ p)) (y t) := by
      have h := hσ.standIn p hp
      have e : ∀ s, s < n + 2 → y t s = p.1.1.1 s := fun s hs ↦
        Function.update_of_ne (by simp only [pos]; omega) _ _
      have hjn : codim (value σ p) ≤ n := by omega
      refine ⟨(e 0 (by omega)).trans h.tag, ?_, fun s hs hs' ↦ (e s hs').trans (h.rest s hs hs')⟩
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [e (s + 1) (by
        have := Finset.mem_range.1 hs
        omega)]]
      exact h.sphere
    obtain ⟨h', hv'⟩ := hσ.invariant ⟨q, σ.family.mem_total_of_mem_part hq⟩ hq (y t)
      (by rwa [← hv]) (by
        rw [← hv]
        have e : foldedCoord (y t) (value σ p) =
            foldedCoord q.1.1 (value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩) :=
          congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.1) hzq
        rwa [← hv] at e)
    have et : q.1.2 = p.1.1.2 :=
      (congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.2) hzq).symm
    have es : q.2 = p.1.2 := (congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.2) hzq).symm
    have e : ((y t, q.1.2), q.2) = ((y t, p.1.1.2), p.1.2) := by rw [et, es]
    refine ⟨e ▸ h', ?_⟩
    rw [hv]
    refine (congrArg (value σ) (Subtype.ext ?_)).trans hv'
    exact e.symm
  choose hyp hyv using hseg
  let g : unitInterval → σ.family.total := fun t ↦ ⟨_, σ.family.mem_total_of_mem_part (hyp t)⟩
  have hy : Continuous y :=
    continuous_const.update pos (continuous_subtype_val.mul continuous_const)
  have hg : Continuous g :=
    (((hy.prodMk continuous_const).prodMk continuous_const)).subtype_mk _
  have h10 := (hχ.comp_continuous hg).apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ (1 : unitInterval)) (mem_univ (0 : unitInterval))
  have hg1 : g 1 = p := Subtype.ext (Prod.ext (Prod.ext (by simp [g, y]) rfl) rfl)
  change χ (g 1) = χ (g 0) at h10
  rw [hg1] at h10
  refine h10.trans (hlink (g 0) pS hs₁ ht₁
    ⟨j.castLE (Nat.succ_le_succ i.isLt.le), i.succ, Fin.le_def.2 (by simp), ?_, ?_, ?_, ?_⟩)
  · show y 0 0 = _
    rw [show y 0 0 = p.1.1.1 0 from Function.update_of_ne (by simp only [pos]; omega) _ _,
      (hσ.standIn p hp).tag, hj]
    simp
  · show pS.1.1.1 0 = _
    rw [(hσ.standIn pS hpS).tag, hiS]
    simp
  · intro _
    show y 0 (n + 2 + (k - _)) = 0
    simp [y, pos, radialCoord]
  · intro q hq
    rw [Fin.val_succ] at hq ⊢
    show fold _ (coordPart n (y 0)) q = _
    have hne : q ≠ radialCoord k i := fun e ↦ radialCoord_notMem i (e ▸ hq)
    have e := congrFun (hfold 0) q
    simp only [Pi.add_apply,
      (hσ.walls pS hpS i R hR).1.offset_eq_zero_below hover.offset (Or.inl hq),
      Pi.single_eq_of_ne hne, zero_add, foldedCoord, hj, hiS] at e
    refine Eq.trans ?_ e
    rcases hq with hq | ⟨hq, -⟩
    · have : q < k - j := by omega
      simp [fold, hq, this, coordPart]
    · have h₃ : ¬q < k - j := by omega
      have h₄ : ¬q < k - ((i : ℕ) + 1) := by omega
      simp [fold, h₃, h₄, coordPart]

/-- **Saturated selections are configurations.** A family over the parameters of a configuration,
with its box, whose parts are selected by locally constant properties which respect the linkage,
with the values of the configuration, is a configuration. -/
theorem IsConfig.of_selection (hk : k ≤ n) {K' : Fin n → ℕ} (hσ : IsConfig σ)
    (τ : StructuredFamily (fieldStructure (configType X)) m' K' a)
    (hI : τ.family.intervals.box ⊆ σ.family.intervals.box)
    (χ : Fin m' → σ.family.total → Prop) (hχ : ∀ γ, IsLocallyConstant (χ γ))
    (hlink : ∀ γ, IsLinkedConst (coneLinkage X) σ (χ γ))
    (hpart : ∀ γ p, p ∈ τ.family.part γ ↔
      timeParam p ∈ τ.family.intervals.box ∧ ∃ h : p ∈ σ.family.total, χ γ ⟨p, h⟩)
    (hvalue : ∀ (p : τ.family.total) (h : p.1 ∈ σ.family.total),
      value τ p = value σ ⟨p.1, h⟩) : IsConfig τ := by
  intro γ
  have hbase : ∀ p : τ.family.total, p.1 ∈ τ.family.part γ →
      timeParam p.1 ∈ τ.family.intervals.box ∧ ∃ h : p.1 ∈ σ.family.total, χ γ ⟨p.1, h⟩ ∧
        value τ p = value σ ⟨p.1, h⟩ ∧ ∃ β, p.1 ∈ σ.family.part β := fun p hp ↦
    let ⟨hb, h, hχp⟩ := (hpart γ p.1).1 hp
    ⟨hb, h, hχp, hvalue p h, mem_iUnion.1 h⟩
  refine
    { standIn := fun p hp ↦ ?_
      invariant := fun p hp y hy hfold ↦ ?_
      support := fun p hp ↦ ?_
      frame := fun p hp hpos ↦ ?_
      walls := fun p hp i r hr ↦ ?_
      regular_walls := fun i j ↦ ?_
      translated := fun i i' q₀ hq₀ ↦ ?_
      collar := fun i q₀ hq₀ ↦ ?_ }
  · obtain ⟨-, h, -, hv, β, hβ⟩ := hbase p hp
    rw [hv]
    exact (hσ β).standIn ⟨_, h⟩ hβ
  · obtain ⟨hb, h, hχp, hv, β, hβ⟩ := hbase p hp
    rw [hv] at hy hfold ⊢
    obtain ⟨h', hv'⟩ := (hσ β).invariant ⟨_, h⟩ hβ y hy hfold
    let q : σ.family.total := ⟨_, σ.family.mem_total_of_mem_part h'⟩
    have hlt : codim (value σ ⟨p.1, h⟩) < k + 1 := Fin.isLt _
    have hq : χ γ q = χ γ ⟨p.1, h⟩ := hlink γ q ⟨p.1, h⟩ rfl rfl
      ⟨⟨_, hlt⟩, ⟨_, hlt⟩, le_rfl, hy.tag, ((hσ β).standIn ⟨_, h⟩ hβ).tag,
        fun hlt' ↦ absurd hlt' (lt_irrefl _), fun r _ ↦ congrFun hfold r⟩
    have hp' : ((y, p.1.1.2), p.1.2) ∈ τ.family.part γ :=
      (hpart γ _).2 ⟨hb, σ.family.mem_total_of_mem_part h', by rwa [hq]⟩
    exact ⟨hp', (hvalue ⟨_, τ.family.mem_total_of_mem_part hp'⟩ _).trans hv'⟩
  · obtain ⟨-, h, -, hv, β, hβ⟩ := hbase p hp
    rw [hv]
    exact (hσ β).support ⟨_, h⟩ hβ
  · obtain ⟨hb, h, hχp, hv, β, hβ⟩ := hbase p hp
    rw [hv] at hpos ⊢
    have hev : ∀ᶠ q in 𝓝 p.1, q ∈ τ.family.total ↔ q ∈ σ.family.total := by
      obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 ((hχ γ).isOpen_fiber (χ γ ⟨p.1, h⟩))
      have hpU : p.1 ∈ U := by
        have : (⟨p.1, h⟩ : σ.family.total) ∈ Subtype.val ⁻¹' U := by
          rw [hUe]
          exact rfl
        exact this
      filter_upwards [hU.mem_nhds hpU,
        (τ.family.intervals.isOpen_box.preimage continuous_timeParam).mem_nhds hb] with q hq hqb
      refine ⟨fun hqt ↦ ?_, fun hqs ↦ τ.family.mem_total_of_mem_part
        ((hpart γ q).2 ⟨hqb, hqs, ?_⟩)⟩
      · obtain ⟨δ, hδ⟩ := mem_iUnion.1 hqt
        exact ((hpart δ q).1 hδ).2.1
      · have : (⟨q, hqs⟩ : σ.family.total) ∈ Subtype.val ⁻¹' U := hq
        rw [hUe] at this
        have e : χ γ ⟨q, hqs⟩ = χ γ ⟨p.1, h⟩ := this
        rwa [e]
    rw [show verticalTangent τ.family.total p.1 = verticalTangent σ.family.total p.1 from
      verticalTangent_eq_of_eventually (c := id) hev]
    exact (hσ β).frame ⟨_, h⟩ hβ hpos
  · obtain ⟨-, h, -, hv, β, hβ⟩ := hbase p hp
    exact (hσ β).walls ⟨_, h⟩ hβ i r (hv ▸ hr)
  · -- a graph for each part; near each point only one part is there
    classical
    choose g hg hgeq using fun β ↦ ((hσ β).regular_walls i j).1
    let G : (Point n a.len × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n) → (ℕ → ℝ) × (ℕ → ℝ) :=
      fun x ↦ if h : ∃ β, x.1.1 ∈ σ.family.part β then g h.choose x else 0
    have hG : ∀ x β, x.1.1 ∈ σ.family.part β → G x = g β x := fun x β hβ ↦ by
      have h : ∃ β, x.1.1 ∈ σ.family.part β := ⟨β, hβ⟩
      simp only [G, dif_pos h]
      congr
      by_contra hne
      exact Set.disjoint_left.1 (σ.family.disjoint hne) h.choose_spec hβ
    have hlift : ∀ w ∈ wallGraph τ γ i j, ∀ β, w.1.1.1 ∈ σ.family.part β →
        w ∈ wallGraph σ β i j := fun w ⟨hp, r, hr, hf, hw⟩ β hβ ↦
      ⟨hβ, r, (hvalue ⟨_, τ.family.mem_total_of_mem_part hp⟩
        (σ.family.mem_total_of_mem_part hβ)).symm.trans hr, hf, hw⟩
    refine ⟨⟨G, ?_, fun w hw ↦ ?_⟩, fun w₀ hw₀ ↦ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨β, hβ⟩ := mem_iUnion.1 ((hpart γ _).1 hw.1).2.1
      have hev : ∀ᶠ x in 𝓝[Prod.fst '' wallGraph τ γ i j] w.1,
          x ∈ Prod.fst '' wallGraph σ β i j ∧ x.1.1 ∈ σ.family.part β := by
        have hmem : ∀ᶠ x in 𝓝 w.1, x.1.1 ∈ σ.family.total → x.1.1 ∈ σ.family.part β := by
          filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.eventually
            ((σ.family.isOpenPullback_part β) _ hβ).2] with x hx ht
          simp only [Canon.TopologicalSimplex.map_id, Function.comp_apply] at hx
          exact hx.2 ht
        filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxd
        obtain ⟨w', hw', rfl⟩ := hxd
        have hxβ := hx ((hpart γ _).1 hw'.1).2.1
        exact ⟨⟨_, hlift w' hw' β hxβ, rfl⟩, hxβ⟩
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_
        (hev.mono fun x hx ↦ hG x β hx.2) (hG w.1 β hβ)
      refine ((hg β) w.1 ⟨_, hlift w hw β hβ, rfl⟩).tendsto.comp ?_
      exact tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
        hev.mono fun x hx ↦ hx.1⟩
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 ((hpart γ _).1 hw.1).2.1
      rw [hG w.1 β hβ]
      exact hgeq β _ (hlift w hw β hβ)
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 ((hpart γ _).1 hw₀.1).2.1
      obtain ⟨U, hU, hw₀U, r, r', Ψ, hΨ, hrep⟩ :=
        ((hσ β).regular_walls i j).2 _ (hlift w₀ hw₀ β hβ)
      obtain ⟨O, hO, hOopen, hw₀O⟩ := mem_nhds_iff.1 ((σ.family.isOpenPullback_part β) _ hβ).2
      refine ⟨U ∩ O, hU.inter hOopen, ⟨hw₀U, hw₀O⟩, r, r', Ψ,
        ⟨fun x hx ↦ hΨ.1 _ hx.1, fun q ↦ (hΨ.2 q).mono fun x hx ↦ ⟨hx.1.1, hx.2⟩⟩,
        fun w hw hwU h0 ↦ ?_⟩
      have hmem := hO hwU.2
      simp only [mem_ofPred_eq, Canon.TopologicalSimplex.map_id] at hmem
      exact hrep _ (hlift w hw β (hmem.2 ((hpart γ _).1 hw.1).2.1)) hwU.1 h0
  · have htr := fun β ↦ (hσ β).translated i i' q₀ (hI hq₀)
    choose O hO hmem ε hε htr using htr
    refine ⟨⋂ β, O β, isOpen_iInter_of_finite hO, mem_iInter.2 hmem,
      Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 ε),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec one_pos hε, fun p hp hpO r hr ↦ ?_⟩
    obtain ⟨-, h, -, hv, β, hβ⟩ := hbase p hp
    intro j hj e U pt V hw he d b hd hdc
    exact htr β ⟨_, h⟩ hβ (mem_iInter.1 hpO β) r (hv ▸ hr) j hj e U pt V hw he d b hd
      (hdc.trans_le (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 ε)
        (Finset.mem_univ (some β))))
  · have hcol := fun β ↦ (hσ β).collar i q₀ (hI hq₀)
    choose O hO hmem ε hε hiff using hcol
    refine ⟨⋂ β, O β, isOpen_iInter_of_finite hO, mem_iInter.2 hmem,
      Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 ε),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec one_pos hε, fun z hzO hzi hzc ↦ ?_⟩
    have hc : ∀ β, z.1.1.1 (radialCoord k i) < ε β := fun β ↦ hzc.trans_le
      (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 ε) (Finset.mem_univ (some β)))
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hb, h, hχp, hv, β, hβ⟩ := hbase ⟨p, τ.family.mem_total_of_mem_part hp⟩ hp
      simp only [hv] at hzO hzi hc ⊢
      obtain ⟨w, ⟨zS, ⟨pS, hpS, rfl⟩, hw⟩, hrest⟩ :=
        (hiff β _ (mem_iInter.1 hzO β) hzi (hc β)).1 ⟨p, hβ, rfl⟩
      have e := (hσ β).colour_eq_of_cone hk (hχ γ) (hlink γ) (hiff β) (mem_iInter.1 hzO β) (hc β)
        (p := ⟨p, h⟩) (pS := ⟨pS, σ.family.mem_total_of_mem_part hpS⟩) hβ hpS rfl
        ⟨w, ⟨_, rfl, hw⟩, hrest⟩
      have hkeep := And.intro hw hrest
      obtain ⟨⟨R, hR, r, hr, rfl⟩, j, e₀, rE, -, pt, r', -, h₁, -⟩ := hkeep
      have h₁' : ((p.1.2, p.2) : (Fin n → ℝ) × _) = (pS.1.2, pS.2) :=
        Prod.ext (congrArg (fun q : Point n a.len ↦ q.1.2) h₁ :) (congrArg Prod.snd h₁ :)
      have hpS' : pS ∈ τ.family.part γ := (hpart γ _).2
        ⟨(show timeParam pS = timeParam p from h₁'.symm) ▸ hb,
          σ.family.mem_total_of_mem_part hpS, by rwa [← e]⟩
      refine ⟨_, ⟨_, ⟨pS, hpS', ?_⟩, R, hR, r, hr, rfl⟩, hrest⟩
      rw [hvalue ⟨pS, τ.family.mem_total_of_mem_part hpS'⟩ (σ.family.mem_total_of_mem_part hpS)]
    · rintro ⟨w, ⟨zS, ⟨pS, hpS, rfl⟩, hw⟩, hrest⟩
      obtain ⟨hb, h, hχp, hv, β, hβ⟩ := hbase ⟨pS, τ.family.mem_total_of_mem_part hpS⟩ hpS
      simp only [hv] at hw
      obtain ⟨p, hp, rfl⟩ := (hiff β z (mem_iInter.1 hzO β) hzi (hc β)).2
        ⟨w, ⟨_, ⟨pS, hβ, rfl⟩, hw⟩, hrest⟩
      have hpσ := σ.family.mem_total_of_mem_part hp
      have e := (hσ β).colour_eq_of_cone hk (hχ γ) (hlink γ) (hiff β) (mem_iInter.1 hzO β) (hc β)
        (p := ⟨p, hpσ⟩) (pS := ⟨pS, h⟩) hp hβ rfl ⟨w, ⟨_, rfl, hw⟩, hrest⟩
      have hkeep := And.intro hw hrest
      obtain ⟨⟨R, hR, r, hr, rfl⟩, j, e₀, rE, -, pt, r', -, h₁, -⟩ := hkeep
      have h₁' : ((p.1.2, p.2) : (Fin n → ℝ) × _) = (pS.1.2, pS.2) :=
        Prod.ext (congrArg (fun q : Point n a.len ↦ q.1.2) h₁ :) (congrArg Prod.snd h₁ :)
      have hp' : p ∈ τ.family.part γ := (hpart γ _).2
        ⟨(show timeParam p = timeParam pS from h₁') ▸ hb, hpσ, by rwa [e]⟩
      exact ⟨p, hp', by rw [hvalue ⟨p, τ.family.mem_total_of_mem_part hp'⟩ hpσ]⟩

/-- **Splitting configurations.** A configuration split by a locally constant colouring which
respects the linkage is a configuration. -/
theorem IsConfig.splitField (hk : k ≤ n) (hσ : IsConfig σ) {N : ℕ} {c : σ.family.total → Fin N}
    (hc : IsLocallyConstant c) (hlink : IsLinkedConst (coneLinkage X) σ c) :
    IsConfig (Tower.splitField σ c hc) := by
  refine hσ.of_selection hk _ (fun _ h ↦ h) (fun t p ↦ c p = t) (fun t ↦ hc.comp (· = t))
    (fun t p q hs ht hR ↦ by simp only [hlink p q hs ht hR]) (fun t p ↦ ?_)
    fun p _ ↦ (Tower.isPiece_splitField σ c hc).value_eq p.1 p.2
  refine ⟨fun h ↦ ⟨((Tower.splitField σ c hc).family.isBordismFamily t).mem_box p h,
    (Tower.mem_part_splitField σ c hc).1 h⟩, fun h ↦ (Tower.mem_part_splitField σ c hc).2 h.2⟩

end CobordismSingularities.Structured.Excision
