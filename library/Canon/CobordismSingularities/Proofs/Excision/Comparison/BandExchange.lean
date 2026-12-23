import Canon.CobordismSingularities.Proofs.Excision.Comparison.Members
import Canon.CobordismSingularities.Proofs.Excision.ConfigSplit
import Canon.CobordismSingularities.Proofs.Excision.Product.ColourSplit
import Canon.CobordismSingularities.Proofs.Excision.Product.NormalUnique
import Canon.CobordismSingularities.Proofs.Excision.Slices

/-!
# Exchanges in the bands of configurations

The coordinates of a configuration split, for the stratum of codimension `i + 1`, into those which
this stratum uses, with the times, and the rest.  Over a time and parameter with an exact collar a
point of the band lies over its slice, the point of the stratum with the same coordinates of the
first kind over the standard stand-in, and the cone over any point of this stratum with the same
label is in the part.  So exchanging the coordinates of the first kind between such points stays
in the part, and exchanging all coordinates beyond the stand-in between points of one codimension
keeps the value.

## Main definitions

* `CobordismSingularities.Excision.exchangeCoord n s y y'`: the coordinates in `s` of `y'`.
* `CobordismSingularities.Excision.bandSlice n k j y`: the slice of a point of a band.
* `CobordismSingularities.Excision.IsConeFrame i x j xE frame u`: vectors over a cone.
* `CobordismSingularities.Excision.coordColour n N s`: the colours of the coordinates in `s`.

## Main results

* `CobordismSingularities.Excision.IsConfigMember.exists_cone_of_band`: points of bands have slices.
* `CobordismSingularities.Excision.IsConfigMember.mem_part_of_cone`: cones are in the part.
* `CobordismSingularities.Excision.IsConfigMember.exists_exchange_cone`, `exchange_tag`:
  exchanged points.
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n k m : ℕ}

/-! ### Coordinates -/

open scoped Classical in
/-- The sequence `y` with the coordinates in `s`, counted beyond the stand-in, of `y'`. -/
def exchangeCoord (n : ℕ) (s : Set ℕ) (y y' : ℕ → ℝ) : ℕ → ℝ :=
  fun q ↦ if n + 2 ≤ q ∧ q - (n + 2) ∈ s then y' q else y q

/-- The slice of a point of the band of the stratum of codimension `j`: its coordinates used by
this stratum, over the standard stand-in. -/
def bandSlice (n k j : ℕ) (y : ℕ → ℝ) : ℕ → ℝ :=
  placeCoord n j ((stratumCoords k j).indicator (coordPart n y))

/-- An exchange keeps the first coordinates. -/
theorem exchangeCoord_of_lt {s : Set ℕ} {y y' : ℕ → ℝ} {q : ℕ} (hq : q < n + 2) :
    exchangeCoord n s y y' q = y q :=
  if_neg fun h ↦ absurd h.1 (not_le.2 hq)

/-- The exchanged coordinates. -/
theorem coordPart_exchange_of_mem {s : Set ℕ} (y y' : ℕ → ℝ) {p : ℕ} (hp : p ∈ s) :
    coordPart n (exchangeCoord n s y y') p = coordPart n y' p := by
  simp [coordPart, exchangeCoord, hp]

/-- The kept coordinates. -/
theorem coordPart_exchange_of_notMem {s : Set ℕ} (y y' : ℕ → ℝ) {p : ℕ} (hp : p ∉ s) :
    coordPart n (exchangeCoord n s y y') p = coordPart n y p := by
  simp [coordPart, exchangeCoord, hp]

/-- An exchange keeps stand-ins. -/
theorem IsStandIn.exchange {j : ℕ} {y : ℕ → ℝ} (h : IsStandIn n j y) (hj : j ≤ n) (s : Set ℕ)
    (y' : ℕ → ℝ) : IsStandIn n j (exchangeCoord n s y y') where
  tag := (exchangeCoord_of_lt (by omega)).trans h.tag
  sphere := by
    refine Eq.trans (Finset.sum_congr rfl fun q hq ↦ ?_) h.sphere
    have := Finset.mem_range.1 hq
    rw [exchangeCoord_of_lt (by omega)]
  rest q h₁ h₂ := (exchangeCoord_of_lt h₂).trans (h.rest q h₁ h₂)

/-- An exchange with a point of a band is one with its slice. -/
theorem exchangeCoord_bandSlice (j : ℕ) (y y' : ℕ → ℝ) :
    exchangeCoord n (stratumCoords k j) y (bandSlice n k j y') =
      exchangeCoord n (stratumCoords k j) y y' := by
  funext q
  by_cases hq : n + 2 ≤ q ∧ q - (n + 2) ∈ stratumCoords k j
  · simp [exchangeCoord, hq, bandSlice, placeCoord, not_lt.2 hq.1, coordPart,
      show n + 2 + (q - (n + 2)) = q by omega]
  · simp [exchangeCoord, hq]

/-- The coordinates of a slice used by the stratum. -/
theorem coordPart_bandSlice_of_mem {j : ℕ} (y : ℕ → ℝ) {p : ℕ} (hp : p ∈ stratumCoords k j) :
    coordPart n (bandSlice n k j y) p = coordPart n y p := by
  rw [bandSlice, coordPart_placeCoord, indicator_of_mem hp]

/-- The coordinates folded for two codimensions agree where the deeper stratum lives. -/
theorem fold_eq_fold {i j : ℕ} (hj : j ≤ i) {x x' : ℕ → ℝ} {p : ℕ}
    (hp : p ∈ stratumCoords k i) (h : x p = x' p) : fold (k - j) x p = fold (k - i) x' p := by
  rcases hp with hp | ⟨hp, -⟩
  · simp [fold, hp, show p < k - j by omega, h]
  · simp [fold, show ¬ p < k - j by omega, show ¬ p < k - i by omega, h]

/-! ### Points of bands -/

variable {X : SingularityShape n k} {K : Fin n → ℕ} {μ μ' : ConfigMember X m K} {β : Fin m}
  {i : Fin k}

/-- The vectors at a point over the cone on a link: the first ones with the radial, link and
stratum components, the others zero. -/
def IsConeFrame (i : Fin k) (x : X.Label i.succ) (j : Fin ((i : ℕ) + 1))
    (xE : HigherBord.TotalInf n 0) (frame u : Fin n → Ambient n) : Prop :=
  ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then IsConeVector X i x j xE frame ⟨d, hd⟩ (u d)
    else u d = 0

/-- Cone vectors exist over every frame if they do over one. -/
theorem IsConeFrame.exists_over {x : X.Label i.succ} {j : Fin ((i : ℕ) + 1)}
    {xE : HigherBord.TotalInf n 0} {frame u : Fin n → Ambient n}
    (h : IsConeFrame i x j xE frame u) (frame' : Fin n → Ambient n) :
    ∃ u', IsConeFrame i x j xE frame' u' := by
  have key : ∀ d : Fin n, ∃ u' : Ambient n, if hd : (d : ℕ) < n - (j : ℕ) then
      IsConeVector X i x j xE frame' ⟨d, hd⟩ u' else u' = 0 := fun d ↦ by
    have hd' := h d
    split_ifs with hd
    · rw [dif_pos hd] at hd'
      obtain ⟨zE, hE, hx, hd₁, b, w, hb, -⟩ := hd'
      exact ⟨_, zE, hE, hx, hd₁, b, w, hb, rfl⟩
    · exact ⟨0, rfl⟩
  choose u' hu' using key
  exact ⟨u', hu'⟩

/-- Off the coordinates of the stratum of a point its folded coordinates vanish. -/
theorem IsConfigMember.foldedCoord_eq_zero (h : IsConfigMember μ) {e : Ambient n}
    (he : e ∈ μ.base.part β) {v : ConfigValue X} (hv : μ.value e = some v) {j p : ℕ}
    (hj : codim v = j) (hp : p ∉ stratumCoords k j) : foldedCoord e.1 v p = 0 := by
  subst hj
  simp [foldedCoord, fold, h.support β e he v hv p hp]

/-- **The cone over a point of the stratum is in the part.** Over a time with an exact collar, a
point with a stand-in whose folded coordinates and vectors are over the cone on the link of a
point of the stratum of codimension `i + 1` is in the part with this value. -/
theorem IsConfigMember.mem_part_of_cone (h : IsConfigMember μ) {e' : Ambient n} {c : ℝ}
    (hc : IsCollarAt μ β i e'.2 c) (he' : e' ∈ μ.base.part β) {v' : ConfigValue X}
    (hv' : μ.value e' = some v') {x : X.Label i.succ} (hx : v'.1.ofTopology = ⟨i.succ, x⟩)
    {j : Fin ((i : ℕ) + 1)} {zE : _} (hE : zE ∈ X.link i x j) {a : ℝ} (ha : 0 ≤ a)
    {v : ConfigValue X}
    (hl : v.1.ofTopology = ⟨j.castLE (Nat.succ_le_succ i.isLt.le), zE.2.proj.ofTopology⟩)
    (hu : IsConeFrame i x j zE.1.1 v'.2 v.2) {y : ℕ → ℝ} (hy : IsStandIn n (codim v) y)
    (hfold : foldedCoord y v =
      Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + foldedCoord e'.1 v')
    (hlt : |coordPart n y (radialCoord k i)| < c) :
    (y, e'.2) ∈ μ.base.part β ∧ μ.value (y, e'.2) = some v := by
  have hjv : codim v = j := by rw [codim, hl]; rfl
  have hk := i.isLt
  have hji := j.isLt
  have hr : foldedCoord y v (radialCoord k i) = |coordPart n y (radialCoord k i)| := by
    simp [foldedCoord, fold, hjv, radialCoord, show k - ((i : ℕ) + 1) < k - (j : ℕ) by omega]
  obtain ⟨e₀, he₀, v₀, hv₀, hz⟩ := (hc ((foldedCoord y v, e'.2), v) rfl (by simp [hjv]; omega)
    (hr.trans_lt hlt)).2 ⟨_, ⟨e', he', v', hv', rfl⟩, x, hx, j, zE, hE, a, ha,
      Prod.ext hfold rfl, hl, hu⟩
  obtain rfl : v = v₀ := congrArg Prod.snd hz
  have hf : foldedCoord y v = foldedCoord e₀.1 v := congrArg (fun z ↦ z.1.1) hz
  rw [show e'.2 = e₀.2 from congrArg (fun z ↦ z.1.2) hz]
  exact h.invariant β e₀ he₀ v hv₀ y hy hf

/-- **A point of a band has a slice.** Over a time with an exact collar of codimension `i + 1`, the
slice of a point of the band is in the part, has a label of this codimension, and the point is
over the cone on its link. -/
theorem IsConfigMember.exists_cone_of_band (h : IsConfigMember μ) (hi : (i : ℕ) < n)
    {e : Ambient n} {c : ℝ} (hc : IsCollarAt μ β i e.2 c) (he : e ∈ μ.base.part β)
    {v : ConfigValue X} (hv : μ.value e = some v) (hle : codim v ≤ i)
    (hlt : |coordPart n e.1 (radialCoord k i)| < c) :
    ∃ (vS : ConfigValue X) (x : X.Label i.succ), vS.1.ofTopology = ⟨i.succ, x⟩ ∧
      (bandSlice n k ((i : ℕ) + 1) e.1, e.2) ∈ μ.base.part β ∧
      μ.value (bandSlice n k ((i : ℕ) + 1) e.1, e.2) = some vS ∧
      ∃ j : Fin ((i : ℕ) + 1), ∃ zE ∈ X.link i x j, ∃ a : ℝ, 0 ≤ a ∧
        v.1.ofTopology = ⟨j.castLE (Nat.succ_le_succ i.isLt.le), zE.2.proj.ofTopology⟩ ∧
        IsConeFrame i x j zE.1.1 vS.2 v.2 ∧
        foldedCoord e.1 v = Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 +
          foldedCoord (bandSlice n k ((i : ℕ) + 1) e.1) vS := by
  have hk := i.isLt
  have hr : foldedCoord e.1 v (radialCoord k i) = |coordPart n e.1 (radialCoord k i)| := by
    simp [foldedCoord, fold, radialCoord, show k - ((i : ℕ) + 1) < k - codim v by omega]
  obtain ⟨zS, ⟨e₀, he₀, v₀, hv₀, rfl⟩, x, hx, j, zE, hE, a, ha, h₁, h₂, h₃⟩ :=
    (hc ((foldedCoord e.1 v, e.2), v) rfl hle (hr.trans_lt hlt)).1 ⟨e, he, v, hv, rfl⟩
  dsimp only at hx h₁ h₂ h₃
  obtain ⟨hf, ht⟩ := Prod.ext_iff.1 h₁
  dsimp only at hf ht
  have hc₀ : codim v₀ = (i : ℕ) + 1 := by rw [codim, hx]; simp
  have hjv : codim v = j := by rw [codim, h₂]; rfl
  have hji := j.isLt
  have hfS : foldedCoord (bandSlice n k ((i : ℕ) + 1) e.1) v₀ = foldedCoord e₀.1 v₀ := by
    funext p
    by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
    · have hne : p ≠ radialCoord k i := fun hpr ↦ radialCoord_notMem i (hpr ▸ hp)
      have e₁ := congrFun hf p
      simp only [Pi.add_apply, linkEmb_eq_zero i _ hp, Pi.single_eq_of_ne hne, zero_add] at e₁
      rw [← e₁]
      simp only [foldedCoord, hc₀, hjv]
      exact (fold_eq_fold (x := coordPart n e.1) (i := (i : ℕ) + 1) (j := (j : ℕ)) (by omega) hp
        (coordPart_bandSlice_of_mem e.1 hp).symm).symm
    · rw [h.foldedCoord_eq_zero he₀ hv₀ hc₀ hp]
      simp [foldedCoord, fold, bandSlice, coordPart_placeCoord, hp]
  obtain ⟨hm, hvm⟩ := h.invariant β e₀ he₀ v₀ hv₀ (bandSlice n k ((i : ℕ) + 1) e.1)
    (by rw [hc₀]; exact isStandIn_placeCoord (by omega) _) hfS
  rw [← ht] at hm hvm
  exact ⟨v₀, x, hx, hm, hvm, j, zE, hE, a, ha, h₂, h₃, hf.trans (by rw [hfS])⟩

/-! ### Exchanges -/

/-- **Exchanged coordinates of one codimension keep the value.** When all the coordinates of the
stratum of a point are exchanged into a stand-in of the same codimension, the new point is in the
part with the value of the point. -/
theorem IsConfigMember.exchange_tag (h : IsConfigMember μ') {e' : Ambient n}
    (he' : e' ∈ μ'.base.part β) {v' : ConfigValue X} (hv' : μ'.value e' = some v')
    (hn : codim v' ≤ n) {y : ℕ → ℝ} (hy : IsStandIn n (codim v') y) {s : Set ℕ}
    (hy0 : ∀ p ∉ s, coordPart n y p = 0) (hs : stratumCoords k (codim v') ⊆ s) :
    (exchangeCoord n s y e'.1, e'.2) ∈ μ'.base.part β ∧
      μ'.value (exchangeCoord n s y e'.1, e'.2) = some v' := by
  refine h.invariant β e' he' v' hv' _ (hy.exchange hn s _) ?_
  unfold foldedCoord
  refine congrArg (fold _) (funext fun p ↦ ?_)
  by_cases hp : p ∈ s
  · exact coordPart_exchange_of_mem _ _ hp
  · rw [coordPart_exchange_of_notMem _ _ hp, hy0 p hp,
      h.support β e' he' v' hv' p fun hp' ↦ hp (hs hp')]

/-- **A cone point moved over another point of the stratum.** Let `e` be over the cone on the link
of a point `eS` of the stratum of codimension `i + 1` and `e'` any point of this stratum with the
same label, over a time with an exact collar.  With the coordinates of this stratum and the time
of `e'`, the point `e` is over the same point of the cone on the link of `e'`, and it is in the
part with its label and any vectors over that cone. -/
theorem IsConfigMember.exists_exchange_cone (h : IsConfigMember μ) (h' : IsConfigMember μ')
    (hi : (i : ℕ) < n) {e eS e' : Ambient n} (he : e ∈ μ.base.part β) {v : ConfigValue X}
    (hv : μ.value e = some v) (heS : eS ∈ μ.base.part β) {vS : ConfigValue X}
    (hvS : μ.value eS = some vS) {x : X.Label i.succ} (hxS : vS.1.ofTopology = ⟨i.succ, x⟩)
    {j : Fin ((i : ℕ) + 1)} {zE : _} (hE : zE ∈ X.link i x j) {a : ℝ} (ha : 0 ≤ a)
    (hl : v.1.ofTopology = ⟨j.castLE (Nat.succ_le_succ i.isLt.le), zE.2.proj.ofTopology⟩)
    (hu : IsConeFrame i x j zE.1.1 vS.2 v.2)
    (hfold : foldedCoord e.1 v =
      Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + foldedCoord eS.1 vS)
    (he' : e' ∈ μ'.base.part β) {v' : ConfigValue X} (hv' : μ'.value e' = some v')
    (hx : v'.1.ofTopology = ⟨i.succ, x⟩) {c : ℝ} (hc : IsCollarAt μ' β i e'.2 c)
    (hlt : |coordPart n e.1 (radialCoord k i)| < c) :
    (∃ u, IsConeFrame i x j zE.1.1 v'.2 u) ∧ ∀ u, IsConeFrame i x j zE.1.1 v'.2 u →
      foldedCoord (exchangeCoord n (stratumCoords k ((i : ℕ) + 1)) e.1 e'.1) (v.1, u) =
        Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + foldedCoord e'.1 v' ∧
      (exchangeCoord n (stratumCoords k ((i : ℕ) + 1)) e.1 e'.1, e'.2) ∈ μ'.base.part β ∧
      μ'.value (exchangeCoord n (stratumCoords k ((i : ℕ) + 1)) e.1 e'.1, e'.2) =
        some (v.1, u) := by
  refine ⟨hu.exists_over v'.2, fun u hu' ↦ ?_⟩
  have hji := j.isLt
  have hjv : codim v = j := by rw [codim, hl]; rfl
  have hcv : codim ((v.1, u) : ConfigValue X) = j := hjv
  have hcS : codim vS = (i : ℕ) + 1 := by rw [codim, hxS]; simp
  have hc' : codim v' = (i : ℕ) + 1 := by rw [codim, hx]; simp
  have hf : foldedCoord (exchangeCoord n (stratumCoords k ((i : ℕ) + 1)) e.1 e'.1) (v.1, u) =
      Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + foldedCoord e'.1 v' := by
    funext p
    by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
    · have hne : p ≠ radialCoord k i := fun hpr ↦ radialCoord_notMem i (hpr ▸ hp)
      simp only [Pi.add_apply, linkEmb_eq_zero i _ hp, Pi.single_eq_of_ne hne, zero_add,
        foldedCoord, hcv, hc']
      exact fold_eq_fold (by omega) hp (coordPart_exchange_of_mem _ _ hp)
    · have e₁ := congrFun hfold p
      simp only [Pi.add_apply, h.foldedCoord_eq_zero heS hvS hcS hp, add_zero] at e₁
      simp only [Pi.add_apply, h'.foldedCoord_eq_zero he' hv' hc' hp, add_zero, ← e₁]
      simp only [foldedCoord, hcv, hjv, fold, coordPart_exchange_of_notMem _ _ hp]
  refine ⟨hf, h'.mem_part_of_cone (v := (v.1, u)) hc he' hv' hx hE ha hl hu'
    ((h.standIn β e he v hv).exchange (by omega) _ _) hf ?_⟩
  rwa [coordPart_exchange_of_notMem _ _ (radialCoord_notMem i)]

/-! ### Colours -/

variable {N : ℕ}

open scoped Classical in
/-- The colours of the coordinates: those in `s`, counted beyond the stand-in, are true. -/
def coordColour (n N : ℕ) (s : Set ℕ) (q : Fin N) : Bool :=
  decide (n + 2 ≤ (q : ℕ) ∧ (q : ℕ) - (n + 2) ∈ s)

open Product in
/-- Exchanging the component of one colour, with times coloured true. -/
theorem inclLinear_exchange_true (s : Set ℕ) (w w' : (Fin N → ℝ) × (Fin n → ℝ)) :
    inclLinear n N (exchange (colourIncl (coordColour n N s) fun _ ↦ true)
        (colourProj (coordColour n N s) fun _ ↦ true) true w w') =
      (exchangeCoord n s (inclLinear n N w).1 (inclLinear n N w').1, w'.2) := by
  rw [exchange, colourIncl_apply, colourProj_apply]
  refine Prod.ext (funext fun q ↦ ?_) (funext fun d ↦ ?_)
  · by_cases hq : q < N
    · by_cases hs : n + 2 ≤ q ∧ q - (n + 2) ∈ s <;>
        simp [inclLinear, hq, coordColour, exchangeCoord, hs]
    · simp [inclLinear, hq, exchangeCoord]
  · simp [inclLinear]

/-- A slice of a point of `ℝ^N × ℝ^n` lies in it. -/
theorem inclLinear_projLinear_bandSlice (hN : n + 2 ≤ N) (j : ℕ)
    (w : (Fin N → ℝ) × (Fin n → ℝ)) :
    inclLinear n N (projLinear n N (bandSlice n k j (inclLinear n N w).1, w.2)) =
      (bandSlice n k j (inclLinear n N w).1, w.2) := by
  refine Prod.ext (funext fun q ↦ ?_) (by simp [inclLinear, projLinear])
  by_cases hq : q < N
  · simp [inclLinear, projLinear, hq]
  · have : ¬ q < n + 2 := by omega
    simp [inclLinear, projLinear, hq, bandSlice, placeCoord, this, coordPart, indicator,
      show ¬ n + 2 + (q - (n + 2)) < N by omega]

end CobordismSingularities.Excision
