import Canon.CobordismLow.DimensionTwo.Proofs.Small.Split
import Canon.CobordismSingularities.Proofs.Excision.Config
import Canon.CobordismSingularities.Proofs.Excision.Linked

/-!
# The linkage of configurations and their splittings

In a configuration the copies of one point of a stratum are linked with each other, and a point on
the wall of codimension `i` is linked with the point of the stratum `i` below it.  The linkage is
closed and joins no two parts.  So a locally constant colouring which gives linked points one
colour splits a configuration into configurations: near a wall the colour is constant along the
radial segments, hence that of the stratum.

## Main definitions

* `CobordismSingularities.Excision.coneLinkage X`: the linkage.

## Main results

* `CobordismSingularities.Excision.isClosed_coneLinkage`.
* `CobordismSingularities.Excision.IsConfig.mem_part_of_linked`: parts are unions of linkage
  classes.
* `CobordismSingularities.Excision.IsConfig.of_selection`, `IsConfig.splitField`: saturated
  colour classes are configurations.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} (X : SingularityShape n k)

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

/-- A coordinate with radial position is no body coordinate of the link and no coordinate of the
stratum below it. -/
theorem linkEmb_radialCoord (i : Fin k) (v : ℕ → ℝ) :
    linkEmb k i v (radialCoord k i) = 0 := by
  refine Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ ?_
  have := i.isLt
  simp only [linkCoord, radialCoord] at hp
  split_ifs at hp <;> omega

/-- The radial coordinate of codimension `i + 1` is not a coordinate of its stratum. -/
theorem radialCoord_notMem (i : Fin k) : radialCoord k i ∉ stratumCoords k ((i : ℕ) + 1) := by
  have := i.isLt
  rintro (h | ⟨h, -⟩) <;> simp only [radialCoord] at h <;> omega

/-- A link puts nothing into the coordinates of the stratum below it. -/
theorem linkEmb_eq_zero (i : Fin k) (v : ℕ → ℝ) {q : ℕ}
    (hq : q ∈ stratumCoords k ((i : ℕ) + 1)) : linkEmb k i v q = 0 := by
  refine Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ ?_
  have := i.isLt
  rcases hq with h | ⟨h, hdvd⟩
  · simp only [linkCoord] at hp
    split_ifs at hp <;> omega
  · simp only [linkCoord] at hp
    split_ifs at hp with hpi
    · omega
    subst hp
    rw [show k + linkBody i (p - i) - k + 1 = linkBody i (p - i) + 1 by omega] at hdvd
    simp only [linkBody] at hdvd
    split_ifs at hdvd with hd
    · obtain ⟨a, ha⟩ := hd
      have hpos : 0 < 2 ^ (i : ℕ) := Nat.two_pow_pos _
      have ha₁ : 1 ≤ a := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by simp [h0] at ha
      rw [ha, Nat.mul_div_cancel_left _ hpos] at hdvd
      have h1 : 1 ≤ 2 ^ (i : ℕ) * (2 * a - 1) :=
        Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      rw [Nat.sub_add_cancel h1, pow_succ] at hdvd
      have := Nat.dvd_of_mul_dvd_mul_left hpos hdvd
      omega
    · exact hd ((pow_dvd_pow 2 (Nat.le_succ _)).trans hdvd)

variable {m m' : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}

/-- A point of a configuration has the tag of its codimension. -/
theorem IsConfigPart.tag {β : Fin m} (hσ : IsConfigPart σ β) {p : σ.family.total}
    (hp : p.1 ∈ σ.family.part β) {j : ℕ} (hj : p.1.1.1 0 = j) : codim (value σ p) = j := by
  have h := (hσ.standIn p hp).tag
  rw [hj] at h
  exact_mod_cast h.symm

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
    have hji' : (j : ℕ) ≤ i' := by
      have := Fin.lt_def.1 hlt
      simp only [Fin.val_succ] at this
      omega
    have hr : radialCoord k i' < k - j := by
      have := i'.isLt
      simp only [radialCoord]
      omega
    have h0 : coordPart n p.1.1.1 (radialCoord k i') = 0 := hwall hlt
    obtain ⟨O, -, hO, c, hc, hiff⟩ := (hσ β).collar i' (timeParam p.1)
      ((σ.family.isBordismFamily β).mem_box _ hp)
    obtain ⟨zS, ⟨p', hp', rfl⟩, x, hx, j', zE, hE, r, -, h₁, -, -⟩ :=
      (hiff (((foldedCoord p.1.1.1 (value σ p), p.1.1.2), p.1.2), value σ p) hO
        (hcp.trans_le hji') (by
          show fold (k - codim (value σ p)) _ _ < c
          rw [hcp, fold, if_pos hr, h0]
          simpa using hc)).1 ⟨p.1, hp, rfl⟩
    let p'' : σ.family.total := ⟨p', σ.family.mem_total_of_mem_part hp'⟩
    change (((foldedCoord p.1.1.1 (value σ p), p.1.1.2), p.1.2) : Point n a.len) =
      ((_ + foldedCoord p'.1.1 (value σ p''), p'.1.2), p'.2) at h₁
    have hc' : codim (value σ p'') = (i' : ℕ) + 1 := by
      change ((value σ p'').1.ofTopology.1 : ℕ) = _
      rw [show (value σ p'').1.ofTopology = ⟨i'.succ, x⟩ from hx]
      simp
    refine ⟨p'', hp', hc'.trans (Fin.val_succ i').symm, (congrArg Prod.snd h₁).symm,
      (congrArg (fun z : Point n a.len ↦ z.1.2) h₁).symm, fun q hq ↦ ?_⟩
    rw [Fin.val_succ] at hq ⊢
    have hne : q ≠ radialCoord k i' := fun e ↦ radialCoord_notMem i' (e ▸ hq)
    have e := congrFun (congrArg (fun z : Point n a.len ↦ z.1.1) h₁) q
    simp only [foldedCoord, hcp, hc', Pi.add_apply, linkEmb_eq_zero i' _ hq,
      Pi.single_eq_of_ne hne, zero_add] at e
    rw [← e]
    rcases hq with hq | ⟨hq, -⟩
    · have : q < k - j := by omega
      simp [fold, hq, this]
    · have h₃ : ¬q < k - j := by omega
      have h₄ : ¬q < k - ((i' : ℕ) + 1) := by omega
      simp [fold, h₃, h₄]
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
  obtain ⟨zS, rfl, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩ := hcone
  subst hz
  simp only at h₁ h₂ h₃ hO hc
  have hiS : codim (value σ pS) = (i : ℕ) + 1 := by
    change ((value σ pS).1.ofTopology.1 : ℕ) = _
    rw [show (value σ pS).1.ofTopology = ⟨i.succ, x⟩ from hx]
    simp
  have hj : codim (value σ p) = j := by
    change ((value σ p).1.ofTopology.1 : ℕ) = _
    rw [h₂]
    simp
  have hji := j.isLt
  have hik := i.isLt
  have ht₁ : p.1.1.2 = pS.1.1.2 := (congrArg (fun q : Point n a.len ↦ q.1.2) h₁ :)
  have hs₁ : p.1.2 = pS.1.2 := (congrArg Prod.snd h₁ :)
  have hrk : radialCoord k i < k - j := by simp only [radialCoord]; omega
  let pos := n + 2 + radialCoord k i
  have hsupp : foldedCoord pS.1.1.1 (value σ pS) (radialCoord k i) = 0 := by
    have h := hσ.support pS hpS (radialCoord k i) (by rw [hiS]; exact radialCoord_notMem i)
    simp only [foldedCoord, fold, h, abs_zero, ite_self]
  have hp1 : foldedCoord p.1.1.1 (value σ p) = Pi.single (radialCoord k i) r +
      linkEmb k i zE.1.1.1 + foldedCoord pS.1.1.1 (value σ pS) :=
    congrArg (fun q : Point n a.len ↦ q.1.1) h₁
  have hra : r = |p.1.1.1 pos| := by
    have e := congrFun hp1 (radialCoord k i)
    simp only [Pi.add_apply, linkEmb_radialCoord, hsupp, Pi.single_eq_same, add_zero] at e
    rw [← e]
    simp [foldedCoord, hj, fold, hrk, coordPart, pos]
  let y : unitInterval → ℕ → ℝ := fun t ↦ Function.update p.1.1.1 pos (t * p.1.1.1 pos)
  have hfold : ∀ t, foldedCoord (y t) (value σ p) = Pi.single (radialCoord k i) (t * r) +
      linkEmb k i zE.1.1.1 + foldedCoord pS.1.1.1 (value σ pS) := fun t ↦ by
    funext q
    by_cases hq : q = radialCoord k i
    · subst hq
      simp only [Pi.add_apply, linkEmb_radialCoord, hsupp, Pi.single_eq_same, add_zero]
      simp [foldedCoord, hj, fold, hrk, coordPart, y, pos, hra, abs_mul, abs_of_nonneg t.2.1]
    · have e := congrFun hp1 q
      have hne : n + 2 + q ≠ pos := by simp only [pos]; omega
      simp only [Pi.add_apply, Pi.single_eq_of_ne hq] at e ⊢
      rw [← e]
      simp only [foldedCoord, fold, coordPart, y, Function.update_of_ne hne]
  have hr_eq : foldedCoord p.1.1.1 (value σ p) (radialCoord k i) = r := by
    rw [hp1]
    simp [linkEmb_radialCoord, hsupp]
  -- the radial segment lies in the part, with one value
  have hseg : ∀ t, ∃ h : ((y t, p.1.1.2), p.1.2) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = value σ p := fun t ↦ by
    let zt : Point n a.len × ConfigValue X :=
      (((foldedCoord (y t) (value σ p), p.1.1.2), p.1.2), value σ p)
    obtain ⟨q, hq, hzq⟩ : zt ∈ strata σ β := by
      refine (hiff zt hO ((hj.trans_le (Nat.le_of_lt_succ hji))) ?_).2
        ⟨_, ⟨pS.1, hpS, rfl⟩, x, hx, j, zE, hE, t * r, mul_nonneg t.2.1 hr,
          Prod.ext (Prod.ext (hfold t) ht₁) hs₁, h₂, h₃⟩
      show foldedCoord (y t) (value σ p) (radialCoord k i) < c
      rw [hfold t]
      simp only [Pi.add_apply, linkEmb_radialCoord, hsupp, Pi.single_eq_same, add_zero]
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
    simp only [Pi.add_apply, linkEmb_eq_zero i _ hq, Pi.single_eq_of_ne hne, zero_add,
      foldedCoord, hj, hiS] at e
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
  refine ⟨⟨fun p hp ↦ ?_, fun p hp y hy hfold ↦ ?_, fun p hp ↦ ?_⟩, fun p hp hpos ↦ ?_,
    fun i q₀ hq₀ ↦ ?_⟩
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
      obtain ⟨zS, ⟨pS, hpS, rfl⟩, hrest⟩ :=
        (hiff β _ (mem_iInter.1 hzO β) hzi (hc β)).1 ⟨p, hβ, rfl⟩
      have e := (hσ β).colour_eq_of_cone hk (hχ γ) (hlink γ) (hiff β) (mem_iInter.1 hzO β) (hc β)
        (p := ⟨p, h⟩) (pS := ⟨pS, σ.family.mem_total_of_mem_part hpS⟩) hβ hpS rfl ⟨_, rfl, hrest⟩
      have hkeep := hrest
      obtain ⟨x, -, j, zE, -, r, -, h₁, -⟩ := hkeep
      have h₁' : ((p.1.2, p.2) : (Fin n → ℝ) × _) = (pS.1.2, pS.2) :=
        Prod.ext (congrArg (fun q : Point n a.len ↦ q.1.2) h₁ :) (congrArg Prod.snd h₁ :)
      have hpS' : pS ∈ τ.family.part γ := (hpart γ _).2
        ⟨(show timeParam pS = timeParam p from h₁'.symm) ▸ hb,
          σ.family.mem_total_of_mem_part hpS, by rwa [← e]⟩
      refine ⟨_, ⟨pS, hpS', ?_⟩, hrest⟩
      rw [hvalue ⟨pS, τ.family.mem_total_of_mem_part hpS'⟩ (σ.family.mem_total_of_mem_part hpS)]
    · rintro ⟨zS, ⟨pS, hpS, rfl⟩, hrest⟩
      obtain ⟨hb, h, hχp, hv, β, hβ⟩ := hbase ⟨pS, τ.family.mem_total_of_mem_part hpS⟩ hpS
      simp only [hv] at hrest
      obtain ⟨p, hp, rfl⟩ := (hiff β z (mem_iInter.1 hzO β) hzi (hc β)).2
        ⟨_, ⟨pS, hβ, rfl⟩, hrest⟩
      have hpσ := σ.family.mem_total_of_mem_part hp
      have e := (hσ β).colour_eq_of_cone hk (hχ γ) (hlink γ) (hiff β) (mem_iInter.1 hzO β) (hc β)
        (p := ⟨p, hpσ⟩) (pS := ⟨pS, h⟩) hp hβ rfl ⟨_, rfl, hrest⟩
      have hkeep := hrest
      obtain ⟨x, -, j, zE, -, r, -, h₁, -⟩ := hkeep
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

end CobordismSingularities.Excision
