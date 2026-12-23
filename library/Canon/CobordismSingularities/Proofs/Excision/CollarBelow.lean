import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Collar
import Canon.CobordismSingularities.Proofs.Excision.Band
import Canon.CobordismSingularities.Proofs.Excision.LinkVectors
import Canon.CobordismSingularities.Proofs.Excision.TopWidth
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentCone

/-!
# The deepest stratum below the points of a collar

Within the top collar of a configuration a point lies over a point of the deepest stratum with the
same body coordinates, which depends continuously on it.  The points over one point of the collar
are exactly the product of the link at the label below with one frame, and lie in one part.  So
the label below gives continuous weights wherever such points exist.

## Main definitions

* `CobordismSingularities.Excision.belowPoint k p`: the point of the deepest stratum below.
* `CobordismSingularities.Excision.belowWeight σ`: `max (1 - |r|) 0` at the label below.

## Main results

* `CobordismSingularities.Excision.IsConfigPart.exists_belowPoint`: the point below.
* `CobordismSingularities.Excision.IsConfig.exists_collarProduct`: the product over a point of
  the collar.
* `CobordismSingularities.Excision.continuous_belowWeight`: the weights are continuous.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.Generic (atParam)
open CobordismSingularities.Generic (InLevel)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

/-- The standard stand-in of the deepest stratum, with zero coordinates. -/
def deepStandIn (k : ℕ) (q : ℕ) : ℝ :=
  if q = 0 then ((k + 1 : ℕ) : ℝ) else if q = 1 then 1 else 0

/-- The point of the deepest stratum below a point: a standard stand-in and the body coordinates
of that stratum, at the same time and parameter. -/
def belowPoint {n l : ℕ} (k : ℕ) (p : Point n l) : Point n l :=
  ((belowCoord n k (deepStandIn k) p.1.1, p.1.2), p.2)

/-- The point below depends continuously on the point. -/
theorem continuous_belowPoint {n l : ℕ} (k : ℕ) : Continuous (belowPoint (n := n) (l := l) k) :=
  (((continuous_belowCoord _).comp (continuous_fst.comp continuous_fst)).prodMk
    (continuous_snd.comp continuous_fst)).prodMk continuous_snd

/-- The stand-in of the point below. -/
theorem isStandIn_belowCoord {n k : ℕ} (hk : k + 1 ≤ n) (y : ℕ → ℝ) :
    IsStandIn n (k + 1) (belowCoord n k (deepStandIn k) y) := by
  have e : ∀ q, q < n + 2 → belowCoord n k (deepStandIn k) y q = deepStandIn k q := fun q hq ↦
    if_pos hq
  refine ⟨(e 0 (by omega)).trans (if_pos rfl), ?_, fun q h₁ h₂ ↦ (e q h₂).trans ?_⟩
  · rw [Finset.sum_eq_single 0 (fun q hq hne ↦ ?_)
      fun h ↦ absurd (Finset.mem_range.2 (by omega)) h]
    · rw [e 1 (by omega)]
      simp [deepStandIn]
    · rw [e (q + 1) (by rw [Finset.mem_range] at hq; omega)]
      simp [deepStandIn, hne]
  · simp [deepStandIn, show q ≠ 0 by omega, show q ≠ 1 by omega]

/-- The coordinates of the double of the point below. -/
theorem coordPart_belowCoord {n k : ℕ} (z y : ℕ → ℝ) (r : ℕ) :
    coordPart n (belowCoord n k z y) r =
      if InLevel (k + 1) (k + 1) r then coordPart n y r else 0 := by
  unfold coordPart belowCoord
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

variable {n k m : ℕ} {X : SingularityShape n (k + 1)} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}

/-- The coordinates of the collar of the deepest stratum are not changed by folding beyond the
radial one. -/
theorem collarPoint_eq (p : Point n a.len) :
    collarPoint k p = ((Pi.single 0 |coordPart n p.1.1 0| +
      coordPart n (belowPoint k p).1.1, p.1.2), p.2) := by
  refine Prod.ext (Prod.ext (funext fun r ↦ ?_) rfl) rfl
  show (collarCoords k).indicator (fold 1 (coordPart n p.1.1)) r =
    (Pi.single 0 |coordPart n p.1.1 0| : ℕ → ℝ) r +
      coordPart n (belowCoord n k (deepStandIn k) p.1.1) r
  rw [coordPart_belowCoord]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [if_neg fun h ↦ by rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> omega, Pi.single_eq_same, add_zero,
      Set.indicator_of_mem (show (0 : ℕ) ∈ collarCoords k from Or.inl rfl)]
    rfl
  · rw [Pi.single_eq_of_ne (by omega), zero_add]
    by_cases h : InLevel (k + 1) (k + 1) r
    · rw [if_pos h, Set.indicator_of_mem (show r ∈ collarCoords k from
        Or.inr (mem_stratumCoords_iff_inLevel.2 h))]
      exact if_neg (by omega)
    · rw [if_neg h, Set.indicator_of_notMem]
      rintro (h' | h')
      · omega
      · exact h (mem_stratumCoords_iff_inLevel.1 h')

/-- Points over one point of the collar have one point below and equal top radials. -/
theorem belowPoint_eq_of_collarPoint_eq {p q : Point n a.len}
    (h : collarPoint k q = collarPoint k p) :
    belowPoint k q = belowPoint k p ∧ |coordPart n q.1.1 0| = |coordPart n p.1.1 0| := by
  have hc : ∀ r ∈ collarCoords k, fold 1 (coordPart n q.1.1) r = fold 1 (coordPart n p.1.1) r :=
    fun r hr ↦ by
      have e := congrFun (congrArg (fun z : Point n a.len ↦ z.1.1) h) r
      simpa only [collarPoint, Set.indicator_of_mem hr] using e
  refine ⟨Prod.ext (Prod.ext (funext fun r ↦ ?_) (congrArg (fun z : Point n a.len ↦ z.1.2) h :))
    (congrArg (fun z : Point n a.len ↦ z.2) h :), hc 0 (Or.inl rfl)⟩
  show belowCoord n k (deepStandIn k) q.1.1 r = belowCoord n k (deepStandIn k) p.1.1 r
  unfold belowCoord
  split_ifs with h₁ h₂
  · rfl
  · have hk : ¬ r - (n + 2) < 1 := by rcases h₂ with ⟨_, h₃⟩ | ⟨h₃, -⟩ <;> omega
    have e := hc (r - (n + 2)) (Or.inr (mem_stratumCoords_iff_inLevel.2 h₂))
    simp only [fold, if_neg hk, coordPart, show n + 2 + (r - (n + 2)) = r by omega] at e
    exact e
  · rfl

/-- **The point below.** Within a top collar the point below is in the part, of the deepest
stratum, and the point lies on the cone on the link at its label, at the radius of its radial. -/
theorem IsConfigPart.exists_belowPoint {β : Fin m} (hσ : IsConfigPart σ β) (hk : k + 1 ≤ n)
    {p : σ.family.total} (hp : p.1 ∈ σ.family.part β) (hi : codim (value σ p) ≤ k) {c : ℝ}
    (hc : ∀ z : Point n a.len × ConfigValue X, timeParam z.1 = timeParam p.1 →
      codim z.2 ≤ k → z.1.1.1 (radialCoord (k + 1) k) < c →
        (z ∈ strata σ β ↔ z ∈ coneSet (Fin.last k) (strata σ β)))
    (hr : |coordPart n p.1.1.1 0| < c) :
    ∃ h : belowPoint k p.1 ∈ σ.family.part β, ∃ x : X.Label (Fin.last k).succ,
      (value σ ⟨_, σ.family.mem_total_of_mem_part h⟩).1.ofTopology = ⟨(Fin.last k).succ, x⟩ ∧
      foldedPoint p.1 (value σ p) ∈ coneSet (Fin.last k)
        {(((coordPart n (belowPoint k p.1).1.1, p.1.1.2), p.1.2),
          value σ ⟨_, σ.family.mem_total_of_mem_part h⟩)} := by
  have hr0 : radialCoord (k + 1) k = 0 := Nat.sub_self _
  have hlt : 0 < k + 1 - codim (value σ p) := by omega
  have hx0 : foldedCoord p.1.1.1 (value σ p) 0 = |coordPart n p.1.1.1 0| := if_pos hlt
  obtain ⟨zS, hS, x, hx, j, zE, hE, r, hr₀, h₁, h₂, h₃⟩ :=
    (hc (foldedPoint p.1 (value σ p)) rfl hi
      (show foldedCoord p.1.1.1 (value σ p) (radialCoord (k + 1) k) < c by
        rw [hr0, hx0]; exact hr)).1 ⟨p.1, hp, rfl⟩
  obtain ⟨q, hq, rfl⟩ := hS
  let q' : σ.family.total := ⟨q, σ.family.mem_total_of_mem_part hq⟩
  have hcod : codim (value σ q') = k + 1 := by
    show (((value σ q').1.ofTopology.1 : Fin (k + 2)) : ℕ) = k + 1
    rw [show (value σ q').1.ofTopology = _ from hx]
    simp
  simp only [foldedPoint, Prod.ext_iff] at h₁
  have hcoord : coordPart n (belowPoint k p.1).1.1 = foldedCoord q.1.1 (value σ q') := by
    funext r'
    show coordPart n (belowCoord n k (deepStandIn k) p.1.1.1) r' = _
    rw [coordPart_belowCoord]
    have hfold : foldedCoord q.1.1 (value σ q') r' = coordPart n q.1.1 r' := by
      simp [foldedCoord, fold, hcod]
    split_ifs with hlev
    · have hmem : r' ∈ stratumCoords (k + 1) (k + 1) := mem_stratumCoords_iff_inLevel.2 hlev
      have hge : k + 1 ≤ r' := by rcases hlev with ⟨h, h'⟩ | ⟨h, -⟩ <;> omega
      have hne : r' ≠ radialCoord (k + 1) (Fin.last k : ℕ) :=
        fun e ↦ radialCoord_notMem (Fin.last k) (e ▸ hmem)
      have e := congrFun h₁.1.1 r'
      have hl : linkEmb (k + 1) (Fin.last k : ℕ) zE.1.1.1 r' = 0 :=
        linkEmb_apply_of_mem_collarCoords _ (Or.inr hmem)
      simp only [Pi.add_apply, Pi.single_eq_of_ne hne, hl, zero_add, foldedCoord, fold,
        show ¬ r' < k + 1 - codim (value σ p) by omega, if_false] at e
      rw [hfold, e]
      simp [q', hcod]
    · rw [hfold]
      exact (hσ.support q' hq r' fun h ↦ hlev (mem_stratumCoords_iff_inLevel.1 (by
        rwa [hcod] at h))).symm
  obtain ⟨hmem, hval⟩ := hσ.invariant q' hq (belowPoint k p.1).1.1
    (by rw [hcod]; exact isStandIn_belowCoord hk _)
    (Eq.trans (funext fun _ ↦ by simp [foldedCoord, fold, hcod]) hcoord)
  have hpt : (((belowPoint k p.1).1.1, q.1.2), q.2) = belowPoint k p.1 :=
    Prod.ext (Prod.ext rfl h₁.1.2.symm) h₁.2.symm
  have hv : value σ ⟨_, σ.family.mem_total_of_mem_part (hpt ▸ hmem)⟩ = value σ q' :=
    (congrArg (value σ) (Subtype.ext hpt.symm)).trans hval
  refine ⟨hpt ▸ hmem, x, by rw [hv]; exact hx, _, rfl, x, by rw [hv]; exact hx, j, zE, hE, r,
    hr₀, ?_, h₂, fun d ↦ by rw [hv]; exact h₃ d⟩
  show _ = ((Pi.single _ r + linkEmb (k + 1) k zE.1.1.1 + coordPart n (belowPoint k p.1).1.1,
    p.1.1.2), p.1.2)
  rw [hcoord]
  exact Prod.ext (Prod.ext h₁.1.1 rfl) rfl

/-- The products over one point of the collar with the collar frame are the cones over the point
of the deepest stratum with its radius. -/
theorem mem_productSet_singleton_iff (hk : k + 1 ≤ n) {x : X.Label (Fin.last k).succ}
    {u : ℕ → ℝ} (hu : ∀ r ∉ stratumCoords (k + 1) (k + 1), u r = 0) {t : Fin n → ℝ}
    {s : Canon.TopologicalSimplex a.len} {v : ConfigValue X}
    (hv : v.1.ofTopology = ⟨(Fin.last k).succ, x⟩) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (z : Point n a.len × ConfigValue X) :
    z ∈ productSet x {(((Pi.single 0 ρ + u, t), s), Collar.coneFrame k v.2)} ↔
      z ∈ coneSet (Fin.last k) {(((u, t), s), v)} ∧ z.1.1.1 0 = ρ := by
  have hr0 : radialCoord (k + 1) k = 0 := Nat.sub_self _
  have hlink : ∀ y : ℕ → ℝ, linkEmb (k + 1) k y 0 = 0 :=
    fun y ↦ linkEmb_apply_of_mem_collarCoords y (Or.inl rfl)
  have hu0 : u 0 = 0 := hu 0 (by rintro (h | ⟨h, -⟩) <;> omega)
  constructor
  · rintro ⟨w, rfl, j, zE, hE, h₁, h₂, h₃⟩
    have e0 : z.1.1.1 0 = ρ := by
      rw [congrArg (fun p : Point n a.len ↦ p.1.1 0) h₁]
      simp [hlink, hu0]
    refine ⟨⟨_, rfl, x, hv, j, zE, hE, ρ, hρ, ?_, h₂, fun d ↦ ?_⟩, e0⟩
    · rw [h₁]
      simp only [Fin.val_last, hr0]
      exact Prod.ext (Prod.ext (by funext r; simp only [Pi.add_apply]; ring) rfl) rfl
    · have h := h₃ d
      split_ifs at h ⊢ with hd
      · exact (Collar.isConeVector_last_iff hk v.2 _ _).2 h
      · exact h
  · rintro ⟨⟨zS, rfl, x', hx', j, zE, hE, r, -, h₁, h₂, h₃⟩, e0⟩
    obtain rfl : x = x' := eq_of_heq (Sigma.ext_iff.1 (hv.symm.trans hx')).2
    have er : r = ρ := by
      rw [← e0, congrArg (fun p : Point n a.len ↦ p.1.1 0) h₁]
      simp [hr0, hlink, hu0]
    subst er
    refine ⟨_, rfl, j, zE, hE, ?_, h₂, fun d ↦ ?_⟩
    · rw [h₁]
      simp only [Fin.val_last, hr0]
      exact Prod.ext (Prod.ext (by funext r; simp only [Pi.add_apply]; ring) rfl) rfl
    · have h := h₃ d
      split_ifs at h ⊢ with hd
      · exact (Collar.isConeVector_last_iff hk v.2 _ _).1 h
      · exact h

/-- A vertical vector vanishes in a coordinate which vanishes at all nearby points. -/
theorem coord_eq_zero_of_mem_verticalTangent {l : ℕ} {M : Set (Point n l)} {p : Point n l}
    {r : ℕ} (hM : ∀ᶠ q in 𝓝 p, q ∈ M → q.1.1 r = 0) (hr : p.1.1 r = 0)
    {e : Ambient n} (he : e ∈ verticalTangent M p) : e.1 r = 0 := by
  let L : Ambient n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) r).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))
  have hL : verticalTangent M p ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.span_le.2 fun v hv ↦ ?_
    obtain ⟨α, F, hF, c, d, hd, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    have := hF
    have hnear : ∀ᶠ a in F, (p.1 + d a, p.2) ∈ M → L (p.1 + d a) = 0 := by
      have ht : Tendsto (fun a ↦ (p.1 + d a, p.2)) F (𝓝 p) := by
        have := (tendsto_const_nhds (x := p.1)).add hd
        rw [add_zero] at this
        exact this.prodMk_nhds tendsto_const_nhds
      exact ht.eventually hM
    refine LinearMap.mem_ker.2 (tendsto_nhds_unique ((L.continuous.tendsto v).comp hlim)
      (tendsto_const_nhds.congr' ?_))
    filter_upwards [hnear, hmem] with a h₁ h₂
    have : L (d a) = 0 := by
      have := h₁ h₂
      rw [map_add] at this
      have e : L p.1 = 0 := hr
      rwa [e, zero_add] at this
    simp [this]
  exact hL he

/-- The first vectors of the frame over the deepest stratum use only its coordinates and the
others are those of a collar frame. -/
theorem IsConfigPart.isCollarFrame {β : Fin m} (hσ : IsConfigPart σ β) (hk : k + 1 ≤ n)
    {q : σ.family.total} (hq : q.1 ∈ σ.family.part β) (hcod : codim (value σ q) = k + 1)
    (hall : IsConfig σ) : IsCollarFrame k (Collar.coneFrame k (value σ q).2) := by
  intro i
  unfold Collar.coneFrame
  refine ⟨fun p hp ↦ ?_, fun h ↦ by rw [if_neg (by omega), if_neg (by omega)]⟩
  split_ifs with h₁ h₂
  · have hp' : p ∉ stratumCoords (k + 1) (k + 1) := fun h ↦ hp (Or.inr h)
    obtain ⟨-, hd⟩ := hσ.frame q hq (by rw [hcod, Nat.sub_self]; intro _ h; omega)
    have hev : ∀ᶠ z in 𝓝 q.1, z ∈ σ.family.total → z.1.1 (n + 2 + p) = 0 := by
      obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1
        ((isOpen_discrete {v : WithDiscreteTopology (Σ j, X.Label j) |
          (v.ofTopology.1 : ℕ) = k + 1}).preimage (continuous_fst.comp
            (σ.str : TangentField (configType X) σ.family.total).continuous_value) :)
      filter_upwards [hO.mem_nhds (show q.1 ∈ O by
        have h : q ∈ Subtype.val ⁻¹' O := by rw [hOeq]; exact hcod
        exact h)] with z hzO hz
      have hz' : (⟨z, hz⟩ : σ.family.total) ∈ Subtype.val ⁻¹' O := hzO
      rw [hOeq] at hz'
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 hz
      exact (hall γ).support ⟨z, hz⟩ hγ p (by rw [show codim (value σ ⟨z, hz⟩) = k + 1 from hz']
                                              exact hp')
    have h := coord_eq_zero_of_mem_verticalTangent hev
      (hσ.support q hq p (hcod.symm ▸ hp')) (hd i).1
    simpa [liftVector, show ¬ n + 2 + p < n + 2 by omega] using h
  · exact Pi.single_eq_of_ne (fun h ↦ hp (Or.inl h)) _
  · rfl

/-- **The product over a point of the collar.** Within a top collar of one width over the box
the points over the collar point of a point are exactly one product with the link at the label
below and the collar frame there, lie in the part of the point, and have one label below. -/
theorem IsConfig.exists_collarProduct (hσ : IsConfig σ) (hk : k + 1 ≤ n) {c : ℝ}
    (hc : ∀ (β : Fin m) (z : Point n a.len × ConfigValue X),
      timeParam z.1 ∈ σ.family.intervals.box → codim z.2 ≤ k →
        z.1.1.1 (radialCoord (k + 1) k) < c →
          (z ∈ strata σ β ↔ z ∈ coneSet (Fin.last k) (strata σ β)))
    (p : σ.family.total) (hp : codim (value σ p) ≤ k) (hr : |coordPart n p.1.1.1 0| < c) :
    ∃ (h : belowPoint k p.1 ∈ σ.family.total) (x : X.Label (Fin.last k).succ),
      (value σ ⟨_, h⟩).1.ofTopology = ⟨(Fin.last k).succ, x⟩ ∧
      IsCollarFrame k (Collar.coneFrame k (value σ ⟨_, h⟩).2) ∧
      (∀ q : σ.family.total, collarPoint k q.1 = collarPoint k p.1 → codim (value σ q) ≤ k →
        foldedPoint q.1 (value σ q) ∈
          productSet x {(collarPoint k p.1, Collar.coneFrame k (value σ ⟨_, h⟩).2)} ∧
        ∀ β, p.1 ∈ σ.family.part β → q.1 ∈ σ.family.part β) ∧
      (∀ z ∈ productSet x {(collarPoint k p.1, Collar.coneFrame k (value σ ⟨_, h⟩).2)},
        ∃ q : σ.family.total, collarPoint k q.1 = collarPoint k p.1 ∧
          foldedPoint q.1 (value σ q) = z) ∧
      ∀ q : σ.family.total, collarPoint k q.1 = collarPoint k p.1 → ∀ y,
        (value σ q).1.ofTopology = ⟨(Fin.last k).succ, y⟩ → y = x := by
  have hc' : ∀ (β : Fin m) (p : σ.family.total), p.1 ∈ σ.family.part β →
      ∀ z : Point n a.len × ConfigValue X, timeParam z.1 = timeParam p.1 → codim z.2 ≤ k →
        z.1.1.1 (radialCoord (k + 1) k) < c →
          (z ∈ strata σ β ↔ z ∈ coneSet (Fin.last k) (strata σ β)) :=
    fun β p hp z hz hzi hzc ↦ hc β z (hz.symm ▸ (σ.family.isBordismFamily β).mem_box _ hp) hzi hzc
  have hr0 : radialCoord (k + 1) k = 0 := Nat.sub_self _
  have hsupp : ∀ p : Point n a.len, ∀ r ∉ stratumCoords (k + 1) (k + 1),
      coordPart n (belowPoint k p).1.1 r = 0 := fun p r hr ↦ by
    show coordPart n (belowCoord n k _ p.1.1) r = 0
    rw [coordPart_belowCoord, if_neg fun h ↦ hr (mem_stratumCoords_iff_inLevel.2 h)]
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨hT, x, hx, -⟩ := (hσ β).exists_belowPoint hk hβ hp (hc' β p hβ) hr
  let T : σ.family.total := ⟨_, σ.family.mem_total_of_mem_part hT⟩
  have hcod : codim (value σ T) = k + 1 := by
    show (((value σ T).1.ofTopology.1 : Fin (k + 2)) : ℕ) = k + 1
    rw [hx]
    simp
  have hTfold : foldedCoord T.1.1.1 (value σ T) = coordPart n T.1.1.1 :=
    funext fun _ ↦ by simp [foldedCoord, fold, hcod]
  refine ⟨σ.family.mem_total_of_mem_part hT, x, hx, (hσ β).isCollarFrame hk (q := T) hT hcod hσ,
    fun q e hq ↦ ?_, fun z hz ↦ ?_, fun q e y hy ↦ ?_⟩
  · obtain ⟨eb, er⟩ := belowPoint_eq_of_collarPoint_eq e
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
    obtain ⟨h', x', hx', hcone⟩ :=
      (hσ γ).exists_belowPoint hk hγ hq (hc' γ q hγ) (er.trans_lt hr)
    have eT : (⟨_, σ.family.mem_total_of_mem_part h'⟩ : σ.family.total) = T := Subtype.ext eb
    rw [eT] at hx' hcone
    obtain rfl : x = x' := eq_of_heq (Sigma.ext_iff.1 (hx.symm.trans hx')).2
    refine ⟨?_, fun β' hβ' ↦ ?_⟩
    · rw [← e, collarPoint_eq, mem_productSet_singleton_iff hk (hsupp q.1) hx (abs_nonneg _)]
      exact ⟨hcone, if_pos (show 0 < k + 1 - codim (value σ q) by omega)⟩
    · obtain ⟨hT', -⟩ := (hσ β').exists_belowPoint hk hβ' hp (hc' β' p hβ') hr
      obtain ⟨zS, rfl, hrest⟩ := hcone
      have hzS : ((((coordPart n (belowPoint k q.1).1.1, q.1.1.2), q.1.2) : Point n a.len),
          value σ T) ∈ strata σ β' := by
        refine ⟨T.1, hT', ?_⟩
        rw [show (((foldedCoord T.1.1.1 (value σ T), T.1.1.2), T.1.2) : Point n a.len) =
          ((coordPart n T.1.1.1, T.1.1.2), T.1.2) by rw [hTfold]]
        exact congrArg (fun P : Point n a.len ↦ (((coordPart n P.1.1, P.1.2), P.2), value σ T)) eb
      obtain ⟨q', hq', hqe⟩ := (hc' β' p hβ' (foldedPoint q.1 (value σ q))
        (Prod.ext (congrArg (fun P : Point n a.len ↦ P.1.2) e :)
          (congrArg (fun P : Point n a.len ↦ P.2) e :)) hq
        (by
          show foldedCoord q.1.1.1 (value σ q) (radialCoord (k + 1) k) < c
          rw [hr0]
          exact ((if_pos (by omega)).trans er).trans_lt hr)).2 ⟨_, hzS, hrest⟩
      have hv' : value σ ⟨q', σ.family.mem_total_of_mem_part hq'⟩ = value σ q :=
        (congrArg Prod.snd hqe :).symm
      obtain ⟨hmem, -⟩ := (hσ β').invariant ⟨q', σ.family.mem_total_of_mem_part hq'⟩ hq' q.1.1.1
        (by rw [hv']; exact (hσ γ).standIn q hγ)
        (by rw [hv']; exact ((congrArg (fun z ↦ z.1.1.1) hqe :).trans (by rw [hv'])))
      have hpt : ((q.1.1.1, q'.1.2), q'.2) = q.1 :=
        Prod.ext (Prod.ext rfl (congrArg (fun z ↦ z.1.1.2) hqe :).symm)
          (congrArg (fun z ↦ z.1.2) hqe :).symm
      exact hpt ▸ hmem
  · have hcodz := codim_le_of_mem_productSet hz
    have hz' := hz
    rw [collarPoint_eq, mem_productSet_singleton_iff hk (hsupp p.1) hx (abs_nonneg _)] at hz'
    obtain ⟨⟨zS, rfl, hrest⟩, hz0⟩ := hz'
    have hzS : ((((coordPart n (belowPoint k p.1).1.1, p.1.1.2), p.1.2) : Point n a.len),
        value σ T) ∈ strata σ β :=
      ⟨T.1, hT, Prod.ext (Prod.ext (Prod.ext hTfold.symm rfl) rfl) rfl⟩
    have ht : timeParam z.1 = timeParam p.1 := by
      obtain ⟨_, _, _, _, _, _, _, h₁, _⟩ := hrest
      rw [h₁]
      rfl
    have hzmem : z ∈ strata σ β := (hc' β p hβ z ht hcodz
      (by rw [hr0, hz0]; exact hr)).2 ⟨_, hzS, hrest⟩
    obtain ⟨q, hq, rfl⟩ := hzmem
    refine ⟨⟨q, σ.family.mem_total_of_mem_part hq⟩, ?_, rfl⟩
    obtain ⟨w, hw, j, zE, -, h₁', -, -⟩ := hz
    obtain rfl := hw
    refine Prod.ext (Prod.ext (funext fun r ↦ ?_)
      (congrArg (fun P : Point n a.len ↦ P.1.2) h₁' :))
      (congrArg (fun P : Point n a.len ↦ P.2) h₁' :)
    by_cases hr : r ∈ collarCoords k
    · have e := congrFun (congrArg (fun P : Point n a.len ↦ P.1.1) h₁') r
      simp only [Pi.add_apply, linkEmb_apply_of_mem_collarCoords _ hr, zero_add] at e
      rw [← e]
      show (collarCoords k).indicator (fold 1 (coordPart n q.1.1)) r = foldedCoord q.1.1 _ r
      have hq' : codim (value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩) ≤ k := hcodz
      rw [Set.indicator_of_mem hr]
      rcases hr with rfl | hr
      · simp [foldedCoord, fold,
          show 0 < k + 1 - codim (value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩) by omega]
      · have : k + 1 ≤ r := by rcases hr with h | ⟨h, -⟩ <;> omega
        simp [foldedCoord, fold, show ¬ r < 1 by omega,
          show ¬ r < k + 1 - codim (value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩) by omega]
    · show (collarCoords k).indicator _ r = (collarCoords k).indicator _ r
      rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr]
  · obtain ⟨eb, -⟩ := belowPoint_eq_of_collarPoint_eq e
    have e' : value σ T = value σ q := by
      refine value_eq_of_coord_eq hσ hcod ?_ (Prod.ext
        (congrArg (fun P : Point n a.len ↦ P.1.2) e :).symm
        (congrArg (fun P : Point n a.len ↦ P.2) e :).symm) fun r hr ↦ ?_
      · show (((value σ q).1.ofTopology.1 : Fin (k + 2)) : ℕ) = k + 1
        rw [hy]
        simp
      · show coordPart n (belowPoint k p.1).1.1 r = _
        rw [← eb]
        show coordPart n (belowCoord n k _ q.1.1.1) r = _
        rw [coordPart_belowCoord, if_pos hr]
    rw [e'] at hx
    exact eq_of_heq (Sigma.ext_iff.1 (hy.symm.trans hx)).2

open Classical in
/-- The weights read off the point below: `max (1 - |r|) 0` at its label. -/
def belowWeight (σ : StructuredFamily (fieldStructure (configType X)) m K a) (p : σ.family.total) :
    BandWeight X := fun x ↦
  if codim (value σ p) ≤ k ∧ ∃ h : belowPoint k p.1 ∈ σ.family.total,
      (value σ ⟨_, h⟩).1.ofTopology = ⟨(Fin.last k).succ, x⟩
  then max (1 - |coordPart n p.1.1.1 0|) 0 else 0

/-- The weights over a point below with a label. -/
theorem belowWeight_eq {p : σ.family.total} (hp : codim (value σ p) ≤ k)
    {h : belowPoint k p.1 ∈ σ.family.total} {x : X.Label (Fin.last k).succ}
    (hx : (value σ ⟨_, h⟩).1.ofTopology = ⟨(Fin.last k).succ, x⟩) :
    belowWeight σ p = bandWeight x |coordPart n p.1.1.1 0| := by
  funext y
  unfold belowWeight bandWeight
  by_cases hy : y = x
  · subst hy
    rw [if_pos ⟨hp, h, hx⟩, Set.indicator_of_mem (Set.mem_singleton _)]
  · rw [if_neg, Set.indicator_of_notMem (by simpa using hy)]
    rintro ⟨-, h', hy'⟩
    exact hy (eq_of_heq (Sigma.ext_iff.1 (hy'.symm.trans hx)).2)

/-- The weights vanish on the deepest stratum and from radial one on. -/
theorem belowWeight_eq_zero {p : σ.family.total}
    (hp : k < codim (value σ p) ∨ 1 ≤ |coordPart n p.1.1.1 0|) : belowWeight σ p = 0 := by
  funext y
  rcases hp with hp | hp
  · exact if_neg fun h ↦ absurd h.1 (not_le.2 hp)
  · unfold belowWeight
    rw [max_eq_right (by linarith)]
    exact ite_self 0

/-- **The weights vary continuously.** -/
theorem continuous_belowWeight
    (hnear : ∀ p : σ.family.total, codim (value σ p) ≤ k → |coordPart n p.1.1.1 0| ≤ 1 →
      ∀ᶠ p' in 𝓝 p, ∃ (h : belowPoint k p'.1 ∈ σ.family.total) (x : _),
        (value σ ⟨_, h⟩).1.ofTopology = (⟨(Fin.last k).succ, x⟩ : Σ j, X.Label j)) :
    Continuous (belowWeight σ) := by
  have hr : Continuous fun p : σ.family.total ↦ |coordPart n p.1.1.1 0| :=
    ((continuous_apply (n + 2 + 0)).comp
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).abs
  have hlab : Continuous fun p : σ.family.total ↦ (value σ p).1 :=
    continuous_fst.comp (σ.str : TangentField (configType X) σ.family.total).continuous_value
  refine continuous_pi fun y ↦ continuous_iff_continuousAt.2 fun p ↦ ?_
  have hcl : ∀ P : WithDiscreteTopology (Σ j, X.Label j) → Prop, P (value σ p).1 →
      ∀ᶠ p' in 𝓝 p, P (value σ p').1 := fun P hP ↦
    ((isOpen_discrete {v | P v}).preimage hlab).mem_nhds hP
  by_cases hp : codim (value σ p) ≤ k
  swap
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcl (fun v ↦ ¬ (v.ofTopology.1 : ℕ) ≤ k) hp] with p' hp'
    exact if_neg fun h ↦ hp' h.1
  have hple : ∀ᶠ p' in 𝓝 p, codim (value σ p') ≤ k := hcl (fun v ↦ (v.ofTopology.1 : ℕ) ≤ k) hp
  by_cases h1 : 1 < |coordPart n p.1.1.1 0|
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hr.continuousAt.eventually_const_lt h1] with p' hp'
    unfold belowWeight
    rw [max_eq_right (by linarith)]
    exact ite_self 0
  obtain ⟨h₀, x, hx⟩ := (hnear p hp (not_lt.1 h1)).self_of_nhds
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 ((isOpen_discrete
    {v : WithDiscreteTopology (Σ j, X.Label j) | v.ofTopology = ⟨(Fin.last k).succ, x⟩}).preimage
      hlab)
  have hmemO : belowPoint k p.1 ∈ O := by
    have h : (⟨_, h₀⟩ : σ.family.total) ∈ Subtype.val ⁻¹' O := by rw [hOeq]; exact hx
    exact h
  refine (show ContinuousAt (fun p' : σ.family.total ↦
      bandWeight x |coordPart n p'.1.1.1 0| y) p from ?_).congr_of_eventuallyEq ?_
  · by_cases hy : y = x
    · subst hy
      simp only [bandWeight, Set.indicator_of_mem (Set.mem_singleton _)]
      exact ((continuous_const.sub hr).max continuous_const).continuousAt
    · simp only [bandWeight, Set.indicator_of_notMem (show y ∉ ({x} : Set _) by simpa using hy)]
      exact continuousAt_const
  · filter_upwards [hple, hnear p hp (not_lt.1 h1),
      (((continuous_belowPoint k).comp continuous_subtype_val).continuousAt (x := p)).eventually_mem
        (hO.mem_nhds hmemO)] with p' hp' ⟨h', x', hx'⟩ hO'
    have e : (⟨_, h'⟩ : σ.family.total) ∈ {q : σ.family.total |
        (value σ q).1.ofTopology = ⟨(Fin.last k).succ, x⟩} := by
      have : (⟨_, h'⟩ : σ.family.total) ∈ Subtype.val ⁻¹' O := hO'
      rw [hOeq] at this
      exact this
    exact congrFun (belowWeight_eq hp' e) y

/-- The weights of a pullback along a map of parameters are those at the points below. -/
theorem belowWeight_pullField {b : SimplexCategory}
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len))
    (p : (DimensionOne.pullField u σ).family.total) :
    belowWeight (DimensionOne.pullField u σ) p =
      belowWeight σ (DimensionOne.pullPoint u σ.1 p) := by
  funext x
  let B : Point n a.len := ((((belowPoint k p.1).1.1), p.1.1.2), u p.1.2)
  have hiff : (∃ h : belowPoint k p.1 ∈ (DimensionOne.pullField u σ).family.total,
      (value (DimensionOne.pullField u σ) ⟨_, h⟩).1.ofTopology = ⟨(Fin.last k).succ, x⟩) ↔
      ∃ h : B ∈ σ.family.total, (value σ ⟨B, h⟩).1.ofTopology = ⟨(Fin.last k).succ, x⟩ := by
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨(DimensionOne.pullPoint u σ.1 ⟨_, h⟩).2, hx⟩
    · rintro ⟨h, hx⟩
      obtain ⟨β, hβ⟩ := mem_iUnion.1 h
      exact ⟨mem_iUnion.2 ⟨β, hβ⟩, hx⟩
  unfold belowWeight
  by_cases hc : codim (value σ (DimensionOne.pullPoint u σ.1 p)) ≤ k ∧ ∃ h : B ∈ σ.family.total,
      (value σ ⟨B, h⟩).1.ofTopology = ⟨(Fin.last k).succ, x⟩
  · exact (if_pos ⟨hc.1, hiff.2 hc.2⟩).trans (if_pos hc).symm
  · exact (if_neg fun h ↦ hc ⟨h.1, hiff.1 h.2⟩).trans (if_neg hc).symm

end CobordismSingularities.Excision
