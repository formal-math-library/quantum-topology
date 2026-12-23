import Canon.CobordismSingularities.Datum
import Canon.Lemmas.CobordismSingularities.ConeChange
import Canon.Lemmas.CobordismSingularities.PlaneTuple
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Bordisms whose time grows with a radial coordinate

Let a time of a bordism with singularities be least near the singular strata of one codimension, and
regular elsewhere.  If some vector increases the radial coordinate and does not decrease the time,
then the bordism can be cut down to its points with radial coordinates less than `1` and times close
to the least one: two bordisms with the same such points are joined by a path.

## Main definitions

* `CobordismSingularities.SingularityShape.Tuple.HasRadialTime i e`: the conditions on the time in
  the direction `e` and the radial coordinate of codimension `i + 1`.

## Main results

* `CobordismSingularities.SingularityShape.Tuple.HasRadialTime.π₀_mk_eq`: the path.
-/

open CategoryTheory Simplicial Opposite Bundle Function HigherBord HigherCat
open scoped ContDiff

noncomputable section

namespace CobordismSingularities

variable {n k m : ℕ}

/-- The time of the bordism `p` in the direction `e` is at least `1 / 2` and regular where it is
greater, and near `1 / 2` it grows with the radial coordinate of codimension `i + 1`, the greatest
codimension with strata that are not empty. -/
structure SingularityShape.Tuple.HasRadialTime {X : SingularityShape n k} {K : Fin n → ℕ}
    (p : X.Tuple m K 0) (i : Fin k) (e : Fin n) : Prop where
  /-- The intervals in the direction `e` lie between `0` and `1`. -/
  span (s : ExtSimplex 0) : (p.1.1 e).a 0 s = 0 ∧ (p.1.1 e).b (Fin.last (K e)) s = 1
  /-- No interval in the direction `e` contains `1 / 2`. -/
  outer (a : Fin (K e + 1)) (s : ExtSimplex 0) : (p.1.1 e).b a s < 1 / 2 ∨ 1 / 2 < (p.1.1 e).a a s
  /-- The strata of greater codimension are empty. -/
  top (j : Fin (k + 1)) (hj : i.succ < j) (β : Fin m) : p.1.2 j β = ∅
  /-- The bordism is a product with cones where a radial coordinate is less than a constant. -/
  cones (a : Fin k) (j : Fin ((a : ℕ) + 1)) : ∃ ε > 0, ∀ β,
    ∀ z : X.Graph (j.castLE (Nat.succ_le_succ a.isLt.le)) 0, z.1.1.1 (radialCoord k a) < ε →
      (z ∈ p.1.2 (j.castLE (Nat.succ_le_succ a.isLt.le)) β ↔
        z ∈ X.coneGraph a j (p.1.2 a.succ β))
  /-- There are no points over the intervals in the directions before `e`. -/
  lower (d : Fin n) (hd : d < e) (a : Fin (K d + 1)) (j : Fin (k + 1)) (β : Fin m) (z : X.Graph j 0)
    (hz : z ∈ p.1.2 j β) :
    z.1.1.2.1 d < (p.1.1 d).a a z.1.1.2.2 ∨ (p.1.1 d).b a z.1.1.2.2 < z.1.1.2.1 d
  /-- The time is at least `1 / 2`. -/
  half_le (j : Fin (k + 1)) (β : Fin m) (z : X.Graph j 0) (hz : z ∈ p.1.2 j β) :
    1 / 2 ≤ z.1.1.2.1 e
  /-- Near its least value the time does not decrease along a vector that increases the radial
  coordinate, from radial coordinate `1 / 2` on. -/
  near : ∃ δ > 0, ∀ j β, ∀ z ∈ p.1.2 j β, z.1.1.2.1 e < 1 / 2 + δ →
    1 / 2 < z.1.1.1 (radialCoord k i) → ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (r : ℝ) (w : Fin n → ℝ),
      ∃ z' : X.Graph j 0, z' ∈ p.1.2 j β ∧ z'.1.1 = z.1.1 ∧ z'.1.2.1 (radialCoord k i) = r ∧
        z'.1.2.2 e = τ * r ∧ ∀ d > e, z'.1.2.2 d = w d
  /-- The time and the later times are independent elsewhere. -/
  regular (j : Fin (k + 1)) (β : Fin m) (z : X.Graph j 0) (hz : z ∈ p.1.2 j β)
    (h : 1 / 2 < z.1.1.2.1 e) (w : Fin n → ℝ) :
    ∃ z' : X.Graph j 0, z' ∈ p.1.2 j β ∧ z'.1.1 = z.1.1 ∧ ∀ d ≥ e, z'.1.2.2 d = w d

namespace SingularityShape.Tuple.HasRadialTime

variable {X : SingularityShape n k} {K : Fin n → ℕ} {p : X.Tuple m K 0} {i : Fin k} {e : Fin n}

/-- The radial coordinates are not negative. -/
theorem radialCoord_nonneg (h : p.HasRadialTime i e) {j : Fin (k + 1)} {β : Fin m}
    {z : X.Graph j 0} (hz : z ∈ p.1.2 j β) : 0 ≤ z.1.1.1 (radialCoord k i) := by
  rcases lt_trichotomy j i.succ with hj | rfl | hj
  · obtain ⟨r, σ, -, hσ⟩ := p.2.strata j
    obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
    rw [hG] at hz
    obtain ⟨q, rfl⟩ := hz
    show 0 ≤ extendZero r q.1.1.1 (radialCoord k i)
    unfold extendZero
    split
    · exact q.2.2 ⟨_, ‹_›⟩ (by
        have := i.isLt
        have : (j : ℕ) < i + 1 := hj
        show k - ((i : ℕ) + 1) < k - (j : ℕ)
        omega)
    · exact le_rfl
  · refine (p.2.cones.1 i.succ β z hz _ ?_).1.ge
    have := i.isLt
    simp only [stratumCoords, radialCoord, Fin.val_succ]
    rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact absurd h.1 (by omega)
  · exact absurd hz (h.top j hj β ▸ Set.notMem_empty z)

/-- **The path.**  The bordisms whose times have been changed in the proportions of a parameter form
a bordism over the interval, when the times are stretched enough. -/
theorem exists_isTuple_coneChange (h : p.HasRadialTime i e) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀,
    X.IsTuple (p.spatial fun _ : Fin 2 => (0 : Fin 1)).1.1 fun j β =>
      {z | z.1.1.2 ∈ boxFamily (p.spatial fun _ : Fin 2 => (0 : Fin 1)).1.1 ∧
        planeGraph (radialCoord k i) e (fun q => coneChange C (coneWeight q.2.2) (q.1, q.2.1)) z ∈
          (p.spatial fun _ : Fin 2 => (0 : Fin 1)).1.2 j β} := by
  obtain ⟨δ, hδ, hnear⟩ := h.near
  refine ⟨1 / (2 * δ), by positivity, fun C hC => ?_⟩
  have hC₀ : 0 ≤ C := le_trans (by positivity) hC
  have hδC : 1 / 2 ≤ δ * (1 + C) := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * δ)).1 hC
    linarith
  set P := p.spatial fun _ : Fin 2 => (0 : Fin 1)
  set g := fun q : ℝ × ℝ × (Fin 2 → ℝ) => coneChange C (coneWeight q.2.2) (q.1, q.2.1)
  have hI : ∀ s, (P.1.1 e).a 0 s = 0 ∧ (P.1.1 e).b (Fin.last _) s = 1 := fun s => h.span _
  refine P.isTuple_planeGraph (isPlaneChange_coneChange hC₀ hI) (fun j β z hz => h.half_le j β _ hz)
    (fun j hj β => ?_) (fun a j => ?_) fun d hd a j β z hbox hz ha hb w => ?_
  · exact Set.eq_empty_of_forall_notMem fun z hz => by
      have hz' : GraphInf.map _ z ∈ p.1.2 j β := hz
      exact absurd hz' (h.top j hj β ▸ Set.notMem_empty _)
  · obtain ⟨ε, hε, hcone⟩ := h.cones a j
    exact ⟨ε, hε, fun β z hz => (hcone β (GraphInf.map _ z) hz).trans
      (Set.ext_iff.1 (X.coneGraph_preimage _ a j (p.1.2 a.succ β)) z).symm⟩
  set y := GraphInf.map (fun _ : Fin 2 => (0 : Fin 1)) (planeGraph (radialCoord k i) e g z)
  have hyp : y ∈ p.1.2 j β := hz
  rcases hd.lt_or_eq with hd | rfl
  · have ht : y.1.1.2.1 d = z.1.1.2.1 d := update_of_ne hd.ne _ _
    rcases h.lower d hd a j β y hyp with h' | h'
    · exact absurd (ha.trans_eq ht.symm) (not_le.2 h')
    · exact absurd (ht.trans_le hb) (not_le.2 h')
  set x := z.1.1.1 (radialCoord k i)
  set W := coneWeight z.1.1.2.2.1
  have hold : y.1.1.2.1 d = (coneChange C W (x, z.1.1.2.1 d)).2 := update_self _ _ _
  have hW₀ : ∀ i, 0 ≤ W i := coneWeight_nonneg _
  have hle : W 1 * outerRise x ≤ z.1.1.2.1 d - 1 / 2 :=
    le_of_half_le_coneChange hC₀ (hW₀ 0) (hold ▸ h.half_le j β y hyp)
  have ht : 1 / 2 < z.1.1.2.1 d := by
    rcases h.outer a (ExtSimplex.map (fun _ => 0) z.1.1.2.2) with h' | h'
    · have := mul_nonneg (hW₀ 1) (outerRise_nonneg x)
      exact absurd hb (not_le.2 (h'.trans_le (by linarith)))
    · exact h'.trans_le ha
  have hlift : ∀ z₁ ∈ p.1.2 j β, z₁.1.1 = y.1.1 → ∃ z' : X.Graph j 1,
      planeGraph (radialCoord k i) d g z' ∈ P.1.2 j β ∧ z'.1.1 = z.1.1 ∧
        z'.1.2.2 d = (1 + W 0 * C) * z₁.1.2.2 d +
          W 1 * (deriv outerRise x * z₁.1.2.1 (radialCoord k i)) ∧
        ∀ d' ≠ d, z'.1.2.2 d' = z₁.1.2.2 d' := by
    intro z₁ hz₁ h₁
    obtain ⟨z', hz', h'⟩ := exists_planeGraph_coneChange (z := z) (c := radialCoord k i) (e := d)
      (z₁ := (((planeGraph (radialCoord k i) d g z).1.1, z₁.1.2), z₁.2)) hC₀
      contDiff_coneWeight (fun s => coneWeight_nonneg s 0) rfl
    refine ⟨z', ?_, h'⟩
    have h₂ : GraphInf.map (fun _ : Fin 2 => (0 : Fin 1)) (planeGraph (radialCoord k i) d g z') =
        z₁ := by
      rw [hz']
      exact Prod.ext (Prod.ext h₁.symm rfl) rfl
    show GraphInf.map (fun _ => 0) (planeGraph (radialCoord k i) d g z') ∈ p.1.2 j β
    rwa [h₂]
  have hpos : 0 < 1 + W 0 * C := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hW₀ 0) hC₀)
  have hyx : y.1.1.1 (radialCoord k i) = x := update_self _ _ _
  by_cases hW₁ : W 1 ≠ 0 ∧ 1 / 2 < x
  · have hlt : y.1.1.2.1 d < 1 / 2 + δ := by
      rw [hold]
      exact coneChange_lt hC₀ (coneWeight_zero_eq_one hW₁.1) (hW₀ 1) hδC
        ((hbox d).2.trans_eq (hI _).2)
    obtain ⟨τ, hτ, hv⟩ := hnear j β y hyp hlt (hyx.symm ▸ hW₁.2)
    have hD : 0 < (1 + W 0 * C) * τ + W 1 * deriv outerRise x :=
      add_pos_of_nonneg_of_pos (mul_nonneg hpos.le hτ)
        (mul_pos ((hW₀ 1).lt_of_ne' hW₁.1) (deriv_outerRise_pos hW₁.2))
    obtain ⟨z₁, hz₁, h₁, hr, hτr, hw⟩ :=
      hv (w d / ((1 + W 0 * C) * τ + W 1 * deriv outerRise x)) w
    obtain ⟨z', hz', h₂, h₃, h₄⟩ := hlift z₁ hz₁ h₁
    refine ⟨z', hz', h₂, fun d' hd' => ?_⟩
    rcases hd'.lt_or_eq with hd' | rfl
    · rw [h₄ d' hd'.ne', hw d' hd']
    · rw [h₃, hτr, hr]
      field_simp
  · have h₀ : W 1 * outerRise x = 0 ∧ W 1 * deriv outerRise x = 0 := by
      by_cases h₁ : W 1 = 0
      · simp [h₁]
      have h₂ : outerRise x = 0 := outerRise_eq_zero (abs_le.2
        ⟨by linarith [hyx ▸ h.radialCoord_nonneg hyp], not_lt.1 fun h₃ => hW₁ ⟨h₁, h₃⟩⟩)
      have h₃ : IsLocalMin outerRise x :=
        Filter.Eventually.of_forall fun y => h₂.trans_le (outerRise_nonneg y)
      rw [h₂, h₃.deriv_eq_zero, mul_zero]
      exact ⟨rfl, rfl⟩
    obtain ⟨z₁, hz₁, h₁, hw⟩ := h.regular j β y hyp (by
      rw [hold, coneChange, h₀.1, sub_zero]
      exact lt_add_of_pos_right _ (div_pos (by linarith) hpos)) (update w d (w d / (1 + W 0 * C)))
    obtain ⟨z', hz', h₂, h₃, h₄⟩ := hlift z₁ hz₁ h₁
    refine ⟨z', hz', h₂, fun d' hd' => ?_⟩
    rcases hd'.lt_or_eq with hd' | rfl
    · rw [h₄ d' hd'.ne', hw d' hd'.le, update_of_ne hd'.ne']
    · rw [h₃, hw d le_rfl, update_self, ← mul_assoc, h₀.2, zero_mul, add_zero,
        mul_div_cancel₀ _ hpos.ne']

end SingularityShape.Tuple.HasRadialTime

/-- A bordism whose time grows with a radial coordinate is joined to the bordism at the end of the
path, when the times are stretched enough. -/
theorem SingularityShape.Tuple.HasRadialTime.exists_π₀_mk_eq {X : SingularityDatum n k}
    {K : (Fin n → SimplexCategory)ᵒᵖ} {p : X.toShape.Tuple m (fun d => (K.unop d).len) 0}
    {i : Fin k} {e : Fin n} (h : p.HasRadialTime i e) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀,
      ∃ q : X.toShape.Tuple m (fun d => (K.unop d).len) 0, q.1.1 = p.1.1 ∧
        (∀ j β, q.1.2 j β = {z | z.1.1.2 ∈ boxFamily p.1.1 ∧ planeGraph (radialCoord k i) e
          (fun q => coneChange C 1 (q.1, q.2.1)) z ∈ p.1.2 j β}) ∧
        SSet.π₀.mk (X := (X.bord.obj m).obj K) p = SSet.π₀.mk (X := (X.bord.obj m).obj K) q := by
  obtain ⟨C₀, hC₀, hT⟩ := h.exists_isTuple_coneChange
  refine ⟨C₀, hC₀, fun C hC => ?_⟩
  set P := p.spatial fun _ : Fin 2 => (0 : Fin 1)
  let T : X.toShape.Tuple m (fun d => (K.unop d).len) 1 :=
    ⟨(P.1.1, fun j β => {z | z.1.1.2 ∈ boxFamily P.1.1 ∧ planeGraph (radialCoord k i) e
      (fun q => coneChange C (coneWeight q.2.2) (q.1, q.2.1)) z ∈ P.1.2 j β}), hT C hC⟩
  have hI : ∀ i : Fin 2, (T.spatial fun _ : Fin 1 => i).1.1 = p.1.1 := fun i => funext fun d =>
    (IntSimplex.spatial_comp _ _ _).symm.trans ((congrArg (p.1.1 d).spatial
      (funext fun x => Fin.ext (by omega))).trans (IntSimplex.spatial_id (p.1.1 d)))
  have hG : ∀ (a : Fin 2) j β, (T.spatial fun _ : Fin 1 => a).1.2 j β =
      {z | z.1.1.2 ∈ boxFamily p.1.1 ∧ planeGraph (radialCoord k i) e
        (fun q => coneChange C (fun _ => ((a : ℕ) : ℝ)) (q.1, q.2.1)) z ∈ p.1.2 j β} := by
    intro a j β
    ext z
    rw [Set.mem_ofPred_eq, ← map_planeGraph_coneChange (hC₀.trans hC), ← hI a]
    rfl
  have h₁ : (fun _ : Fin 2 => (((1 : Fin 2) : ℕ) : ℝ)) = 1 := funext fun _ => by simp
  refine ⟨T.spatial fun _ : Fin 1 => 1, hI 1, fun j β => (hG 1 j β).trans (by rw [h₁]), ?_⟩
  have h₀ : T.spatial (fun _ : Fin 1 => 0) = p := by
    refine Subtype.ext (Prod.ext (hI 0) (funext fun j => funext fun β => (hG 0 j β).trans ?_))
    ext z
    rw [Set.mem_ofPred_eq, planeGraph_id (fun q => by simp [coneChange])]
    exact and_iff_right_of_imp fun hz => p.subset_box j β hz
  have hδ : ∀ a : Fin 2, T.spatial (SimplexCategory.δ a).toOrderHom =
      T.spatial fun _ : Fin 1 => a.succAbove 0 := fun a =>
    congrArg T.spatial (funext fun x => congrArg a.succAbove (Subsingleton.elim (α := Fin 1) x 0))
  exact SSet.π₀.sound (SSet.Edge.mk (X := (X.bord.obj m).obj K) T ((hδ 1).trans h₀) (hδ 0))

/-- **Two bordisms whose times grow with a radial coordinate** are joined by a path if they have the
same points with times close to `1 / 2` and radial coordinates less than `1`. -/
theorem SingularityShape.Tuple.HasRadialTime.π₀_mk_eq {X : SingularityDatum n k}
    {K : (Fin n → SimplexCategory)ᵒᵖ} {p q : X.toShape.Tuple m (fun d => (K.unop d).len) 0}
    {i : Fin k} {e : Fin n} (hp : p.HasRadialTime i e) (hq : q.HasRadialTime i e)
    (h : p.1.1 = q.1.1) (hpq : ∃ δ > 0, ∀ j β, ∀ z : X.toShape.Graph j 0,
      z.1.1.2.1 e < 1 / 2 + δ → z.1.1.1 (radialCoord k i) < 1 →
        (z ∈ p.1.2 j β ↔ z ∈ q.1.2 j β)) :
    SSet.π₀.mk (X := (X.bord.obj m).obj K) p = SSet.π₀.mk (X := (X.bord.obj m).obj K) q := by
  obtain ⟨δ, hδ, hpq⟩ := hpq
  obtain ⟨C₁, hC₁, h₁⟩ := hp.exists_π₀_mk_eq
  obtain ⟨C₂, -, h₂⟩ := hq.exists_π₀_mk_eq
  set C := max (max C₁ C₂) (1 / (2 * δ))
  have hC₀ : 0 ≤ C := hC₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨p', hpI, hpG, hp'⟩ := h₁ C ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨q', hqI, hqG, hq'⟩ := h₂ C ((le_max_right _ _).trans (le_max_left _ _))
  refine hp'.trans (Eq.trans (congrArg _ ?_) hq'.symm)
  refine Subtype.ext (Prod.ext (hpI.trans (h.trans hqI.symm)) (funext fun j => funext fun β => ?_))
  rw [hpG, hqG, ← h]
  refine Set.ext fun z => and_congr_right fun hbox => ?_
  set y := planeGraph (radialCoord k i) e (fun q => coneChange C 1 (q.1, q.2.1)) z
  have hyx : y.1.1.1 (radialCoord k i) = z.1.1.1 (radialCoord k i) := update_self _ _ _
  have hyt : y.1.1.2.1 e =
    (coneChange C 1 (z.1.1.1 (radialCoord k i), z.1.1.2.1 e)).2 := update_self _ _ _
  have ht : z.1.1.2.1 e < 1 := (hbox e).2.trans_eq (hp.span _).2
  by_cases hx : z.1.1.1 (radialCoord k i) < 1
  · refine hpq j β y (hyt.trans_lt (coneChange_lt hC₀ rfl zero_le_one ?_ ht)) (hyx.trans_lt hx)
    have := (div_le_iff₀ (by positivity : 0 < 2 * δ)).1 (le_max_right (max C₁ C₂) (1 / (2 * δ)))
    linarith
  · have hy : ¬1 / 2 ≤ y.1.1.2.1 e := fun h' => by
      have h₁ := le_of_half_le_coneChange (w := 1) hC₀ zero_le_one (hyt ▸ h')
      have h₂ := one_le_outerRise (not_lt.1 hx)
      rw [Pi.one_apply, one_mul] at h₁
      linarith
    exact iff_of_false (fun hz => hy (hp.half_le j β y hz)) fun hz => hy (hq.half_le j β y hz)

end CobordismSingularities
