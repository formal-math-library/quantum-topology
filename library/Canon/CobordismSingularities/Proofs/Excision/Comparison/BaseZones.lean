import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedPoints
import Canon.CobordismSingularities.Proofs.Generic.StrataPieces

/-!
# The zones of the stand-ins and supports, and the symmetries, of configurations

The members of a family of configurations, in coordinates, form a family in which the coordinates
beyond the stand-ins may be exchanged between points with one tag, and near the tag `c` the
coordinates of the stratum of codimension `c` as well; changing the sign of a radial coordinate
keeps it.  These are zones and symmetries of smoothings by an operator in the parameter.

## Main definitions

* `CobordismSingularities.Excision.tagDist c q`: twice the distance of the tag from `c`.
* `CobordismSingularities.Excision.coordFlip n N p`: the sign change of the coordinate `p`.

## Main results

* `CobordismSingularities.Excision.isProductZone_head`: the zone of the stand-ins.
* `CobordismSingularities.Excision.isProductZone_support`: the zones of the supports.
* `CobordismSingularities.Excision.isSupportZoneProduct_of_tagDist`: what consumers of them need.
* `CobordismSingularities.Excision.isSymmetry_coordFlip`: the sign changes are symmetries.
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Excision

open CobordismSingularities.Generic (signFlip)
open Product (exchange colourIncl colourProj dotForm IsProductZone IsSymmetry IsZoneProduct
  IsEquivariant)

variable {n k m l N : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ}

/-- Twice the distance of the tag of a point from `c`. -/
def tagDist (c : ℕ) (q : Coords n N × (Fin l → ℝ)) : ℝ :=
  2 * |coordTag q - c|

/-- The tag is continuous. -/
theorem continuous_coordTag : Continuous (coordTag : Coords n N × (Fin l → ℝ) → ℝ) :=
  (continuous_apply 0).comp
    (continuous_fst.comp ((inclLinear n N).continuous.comp continuous_fst))

/-- The distance of the tag is continuous. -/
theorem continuous_tagDist (c : ℕ) :
    Continuous (tagDist c : Coords n N × (Fin l → ℝ) → ℝ) :=
  continuous_const.mul (continuous_coordTag.sub continuous_const).abs

/-- Changing the sign of the coordinate `p`. -/
def coordFlip (n N : ℕ) (p : Fin N) : Coords n N ≃L[ℝ] Coords n N :=
  LinearEquiv.toContinuousLinearEquiv
    { (signFlip n (Function.update (1 : Fin N → ℝ) p (-1))).toLinearMap with
      invFun := signFlip n (Function.update (1 : Fin N → ℝ) p (-1))
      left_inv := fun w ↦ Prod.ext (funext fun q ↦ by
        rcases eq_or_ne q p with rfl | hq <;> simp [*]) rfl
      right_inv := fun w ↦ Prod.ext (funext fun q ↦ by
        rcases eq_or_ne q p with rfl | hq <;> simp [*]) rfl }

/-- The changed coordinates. -/
theorem coordFlip_apply (p : Fin N) (w : Coords n N) :
    coordFlip n N p w = (Function.update w.1 p (-w.1 p), w.2) := by
  refine Prod.ext (funext fun q ↦ ?_) rfl
  show Function.update (1 : Fin N → ℝ) p (-1) q * w.1 q = _
  rcases eq_or_ne q p with rfl | hq <;> simp [*]

/-- Changing twice changes nothing. -/
theorem coordFlip_coordFlip (p : Fin N) (w : Coords n N) :
    coordFlip n N p (coordFlip n N p w) = w := by
  simp [coordFlip_apply]

variable {v : ExtSimplex l → ConfigMember X m K} (hv : IsConfigFamily v)
  {S : Set (Coords n N × (Fin l → ℝ))} (hS : IsMemberSet S v)

include hv hS

/-- A point of the family is in a part of its member, with a value whose codimension is its tag. -/
theorem exists_member_value {q : Coords n N × (Fin l → ℝ)} (hq : q ∈ S) :
    ∃ β, ∃ u : ConfigValue X,
      inclLinear n N q.1 ∈ (v ((ExtSimplex.chart l).symm q.2)).base.part β ∧
      (v ((ExtSimplex.chart l).symm q.2)).value (inclLinear n N q.1) = some u ∧
      coordTag q = codim u := by
  obtain ⟨β, hβ⟩ := (hS q).1 hq
  obtain ⟨w, -, hw⟩ := hv.fieldFamily.exists_value
  have h := (hw ⟨(inclLinear n N q.1, (ExtSimplex.chart l).symm q.2), mem_iUnion.2 ⟨β, hβ⟩⟩).1
  exact ⟨β, _, hβ, h, ((hv.member _).standIn β _ hβ _ h).tag⟩

/-- Nearby points of the family have the same tag. -/
theorem eventually_coordTag_eq {p : Coords n N × (Fin l → ℝ)} (hp : p ∈ S) :
    ∀ᶠ q in 𝓝 p, q ∈ S → coordTag q = coordTag p := by
  filter_upwards [continuous_coordTag.continuousAt.eventually
    (Metric.ball_mem_nhds (coordTag p) one_pos)] with q hq hqS
  obtain ⟨-, u, -, -, hu⟩ := exists_member_value hv hS hp
  obtain ⟨-, u', -, -, hu'⟩ := exists_member_value hv hS hqS
  rw [Real.dist_eq, hu, hu', abs_lt] at hq
  have h₁ : (codim u' : ℝ) < codim u + 1 := by linarith
  have h₂ : (codim u : ℝ) < codim u' + 1 := by linarith
  have e₁ : codim u' < codim u + 1 := by exact_mod_cast h₁
  have e₂ : codim u < codim u' + 1 := by exact_mod_cast h₂
  rw [hu, hu', show codim u' = codim u by omega]

/-- **Exchanging stand-ins.** A point whose coordinates in a set with those of its stratum and
time are exchanged into a point with the same tag stays in the family, with that tag. -/
theorem exchange_mem_of_coordTag (hk : k ≤ n) {s : Set ℕ}
    {p p' : Coords n N × (Fin l → ℝ)} (hp : p ∈ S) (hp' : p' ∈ S)
    (htag : coordTag p = coordTag p') (hs : ∀ c : ℕ, coordTag p = c → stratumCoords k c ⊆ s) :
    (exchange (colourIncl (coordColour n N s) fun _ ↦ true)
        (colourProj (coordColour n N s) fun _ ↦ true) true p.1 p'.1, p'.2) ∈ S ∧
      coordTag (exchange (colourIncl (coordColour n N s) fun _ ↦ true)
        (colourProj (coordColour n N s) fun _ ↦ true) true p.1 p'.1, p'.2) = coordTag p := by
  obtain ⟨β, u, hu, huv, hut⟩ := exists_member_value hv hS hp
  obtain ⟨β', u', hu', huv', hut'⟩ := exists_member_value hv hS hp'
  have hc : codim u = codim u' := Nat.cast_injective (R := ℝ) (hut.symm.trans (htag.trans hut'))
  have hn : codim u' ≤ n := (Nat.lt_succ_iff.1 u'.1.ofTopology.1.isLt).trans hk
  have hsu : stratumCoords k (codim u) ⊆ s := hs _ hut
  obtain ⟨hmem, -⟩ := (hv.member _).exchange_tag hu' huv' hn
    (hc ▸ (hv.member _).standIn β _ hu u huv) (s := s)
    (fun q hq ↦ (hv.member _).support β _ hu u huv q fun h ↦ hq (hsu h))
    (hc ▸ hsu)
  refine ⟨(hS _).2 ⟨β', ?_⟩, ?_⟩
  · rw [inclLinear_exchange_true, show p'.1.2 = (inclLinear n N p'.1).2 from by simp [inclLinear]]
    exact hmem
  · show (inclLinear n N _).1 0 = (inclLinear n N p.1).1 0
    rw [inclLinear_exchange_true]
    simp [exchangeCoord]

omit hv hS in
/-- The times are in the first colour. -/
theorem snd_colourIncl_false (s : Set ℕ) (y : Product.ColourPiece (coordColour n N s)
    (fun _ : Fin n ↦ true) false) :
    ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)
      (colourIncl (coordColour n N s) (fun _ ↦ true) false y) = 0 := by
  funext d
  simp [Product.colourIncl_apply]

variable {B : Set (Coords n N × (Fin l → ℝ))} (hB : IsOpen B)

include hB

/-- **The zone of the stand-ins**: everywhere, with the tag as label. -/
theorem isProductZone_head (hk : k ≤ n) :
    IsProductZone (dotForm (Fin N) (Fin n)) (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ))
      S B (colourIncl (coordColour n N univ) fun _ ↦ true)
      (colourProj (coordColour n N univ) fun _ ↦ true) (fun _ ↦ 0) coordTag where
  isSplitting := Product.isSplitting_colour
  form := ⟨_, Product.dotForm_eq_sum⟩
  time := snd_colourIncl_false univ
  continuousOn := continuousOn_const
  exchangeable :=
    { isOpen := by simpa using hB
      eventually_eq := fun p hp ↦ eventually_coordTag_eq hv hS hp.1
      exchange_mem := fun p hp p' hp' he _ ↦
        exchange_mem_of_coordTag hv hS hk hp.1 hp'.1 he fun _ _ ↦ subset_univ _ }

/-- **The zone of a support**: near the tag `c`, the coordinates of the stratum of codimension
`c`. -/
theorem isProductZone_support (hk : k ≤ n) (c : ℕ) :
    IsProductZone (dotForm (Fin N) (Fin n)) (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ))
      S B (colourIncl (coordColour n N (stratumCoords k c)) fun _ ↦ true)
      (colourProj (coordColour n N (stratumCoords k c)) fun _ ↦ true) (tagDist c) coordTag where
  isSplitting := Product.isSplitting_colour
  form := ⟨_, Product.dotForm_eq_sum⟩
  time := snd_colourIncl_false _
  continuousOn := (continuous_tagDist c).continuousOn
  exchangeable :=
    { isOpen := hB.inter (isOpen_lt (continuous_tagDist c) continuous_const)
      eventually_eq := fun p hp ↦ eventually_coordTag_eq hv hS hp.1
      exchange_mem := fun p hp p' hp' he _ ↦
        exchange_mem_of_coordTag hv hS hk hp.1 hp'.1 he fun c' hc' ↦ by
          have h : tagDist c p < 1 := hp.2.2
          rw [tagDist, hc'] at h
          have h' : |(c' : ℝ) - c| < 1 := by linarith [abs_nonneg ((c' : ℝ) - c)]
          rw [abs_lt] at h'
          have e₁ : c' < c + 1 := by exact_mod_cast (show (c' : ℝ) < c + 1 by linarith)
          have e₂ : c < c' + 1 := by exact_mod_cast (show (c : ℝ) < c' + 1 by linarith)
          rw [show c' = c by omega] }

omit hB

/-- **The sign changes are symmetries**: a radial coordinate may change its sign. -/
theorem isSymmetry_coordFlip (hk : k ≤ n) {p : Fin N} (h₁ : n + 2 ≤ (p : ℕ))
    (h₂ : (p : ℕ) < n + 2 + k) :
    IsSymmetry (dotForm (Fin N) (Fin n)) (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)) S
      (coordFlip n N p) := by
  have hnorm : ∀ x, ‖coordFlip n N p x‖ ≤ ‖x‖ := fun x ↦ by
    rw [coordFlip_apply]
    refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun q ↦ ?_,
      norm_snd_le x⟩
    refine le_trans (le_of_eq ?_) ((norm_le_pi_norm x.1 q).trans (norm_fst_le x))
    rcases eq_or_ne q p with rfl | hq <;> simp [*]
  have hflip : ∀ (e : Coords n N) (s : Fin l → ℝ), (e, s) ∈ S → (coordFlip n N p e, s) ∈ S := by
    intro e s he
    obtain ⟨β, u, hu, huv, -⟩ := exists_member_value hv hS he
    obtain ⟨r, hr⟩ : ∃ r, n + 2 + r = (p : ℕ) := ⟨p - (n + 2), by omega⟩
    have hincl : inclLinear n N (coordFlip n N p e) =
        (Function.update (inclLinear n N e).1 (n + 2 + r) (-(inclLinear n N e).1 (n + 2 + r)),
          (inclLinear n N e).2) := by
      rw [coordFlip_apply, hr]
      refine Prod.ext (funext fun q ↦ ?_) (by simp [inclLinear])
      by_cases hq : q < N
      · by_cases hqp : q = p
        · subst hqp; simp [inclLinear]
        · simp [inclLinear, hq, hqp, Fin.ext_iff]
      · have hqp : q ≠ (p : ℕ) := by omega
        simp [inclLinear, hq, hqp]
    refine (hS _).2 ⟨β, ?_⟩
    rw [hincl]
    have hst := (hv.member _).standIn β _ hu u huv
    by_cases hrk : r < k - codim u
    · refine ((hv.member _).invariant β _ hu u huv _ ⟨?_, ?_, fun q hq hq' ↦ ?_⟩ ?_).1
      · rw [Function.update_of_ne (by omega)]
        exact hst.tag
      · refine (Finset.sum_congr rfl fun q hq ↦ ?_).trans hst.sphere
        have h₁ := Finset.mem_range.1 hq
        have h₃ : codim u ≤ k := Nat.lt_succ_iff.1 u.1.ofTopology.1.isLt
        rw [Function.update_of_ne (by omega)]
      · rw [Function.update_of_ne (by omega)]
        exact hst.rest q hq hq'
      · funext q
        simp only [foldedCoord, fold, coordPart]
        rcases eq_or_ne q r with rfl | hq
        · simp [hrk]
        · simp [hq]
    · have h0 : coordPart n (inclLinear n N e).1 r = 0 :=
        (hv.member _).support β _ hu u huv r fun h ↦ h.elim hrk (fun h ↦ by omega)
      have h0' : (inclLinear n N e).1 (n + 2 + r) = 0 := h0
      rw [h0', neg_zero, show Function.update (inclLinear n N e).1 (n + 2 + r) 0 =
        (inclLinear n N e).1 from Function.update_eq_self_iff.2 h0'.symm]
      exact hu
  refine ⟨fun x ↦ rfl, fun x y ↦ ?_, ?_, ?_, fun e s ↦ ⟨fun h ↦ ?_, hflip e s⟩⟩
  · simp only [Product.dotForm_apply, coordFlip_apply]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases eq_or_ne q p with rfl | hq <;> simp [*]
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      (hnorm x).trans (le_of_eq (one_mul _).symm)
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      (hnorm x).trans (le_of_eq (one_mul _).symm)
  · simpa [coordFlip_coordFlip] using hflip _ _ h

omit hv hS

/-- Smoothings keeping the zones of the supports keep what consumers need. -/
theorem isSupportZoneProduct_of_tagDist {g : Coords n N × (Fin l → ℝ) → Coords n N}
    {Z : Set (Coords n N × ((Fin l → ℝ) × I))}
    {P : Coords n N × ((Fin l → ℝ) × I) → Coords n N →L[ℝ] Coords n N}
    (h : ∀ c : Fin (k + 1), IsZoneProduct S g Z P
      (colourIncl (coordColour n N (stratumCoords k c)) fun _ ↦ true)
      (colourProj (coordColour n N (stratumCoords k c)) fun _ ↦ true) (tagDist (c : ℕ)) coordTag) :
    IsSupportZoneProduct k S g Z P := fun c hc ↦
  ⟨tagDist c, ℝ, coordTag, fun p _ hp ↦ by simp [tagDist, hp],
    h ⟨c, Nat.lt_succ_of_le hc⟩⟩

/-- Smoothings following the sign changes are equivariant as consumers need. -/
theorem isSignEquivariant_of_coordFlip {g : Coords n N × (Fin l → ℝ) → Coords n N}
    {Z : Set (Coords n N × ((Fin l → ℝ) × I))}
    {P : Coords n N × ((Fin l → ℝ) × I) → Coords n N →L[ℝ] Coords n N}
    (h : ∀ p : {p : Fin N // n + 2 ≤ (p : ℕ) ∧ (p : ℕ) < n + 2 + k},
      IsEquivariant g Z P (coordFlip n N p.1)) :
    IsSignEquivariant k g Z P :=
  fun p h₁ h₂ ↦ ⟨coordFlip n N p, coordFlip_apply p, h ⟨p, h₁, h₂⟩⟩

end CobordismSingularities.Excision
