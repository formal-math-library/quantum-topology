import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassDoubles
import Canon.CobordismSingularities.Structured.Proofs.Collar.Offsets
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Blending lifts of offsets

Offsets given on a closed set of parameters which offsets on all parameters continue near a smaller
set keep their lifts there: the lifts are blended by a function of the parameter.

## Main results

* `CobordismSingularities.Collar.IsOffsetData.blend`: the blended lifts.
* `CobordismSingularities.Collar.mem_doubleOn_of_mem_pointLink`: points with links are points of
  the doubles.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape)
open CobordismSingularities.StrataSmoothing (standardCoords)
open HigherBord (extendZero)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-- A map continuous on the traces on a set of two closed sets is continuous on the set they
cover. -/
theorem continuousOn_of_closed_two {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s A B : Set α} (hA : IsClosed A) (hB : IsClosed B) (hs : s ⊆ A ∪ B)
    (h₁ : ContinuousOn f (s ∩ A)) (h₂ : ContinuousOn f (s ∩ B)) : ContinuousOn f s := by
  intro x hx
  have hAB : ∀ {C : Set α}, IsClosed C → ContinuousOn f (s ∩ C) →
      ContinuousWithinAt f (s ∩ C) x := fun {C} hC h ↦ by
    by_cases hxC : x ∈ C
    · exact h x ⟨hx, hxC⟩
    · exact continuousWithinAt_of_notMem_closure fun hcl ↦
        hxC (hC.closure_subset (closure_mono inter_subset_right hcl))
  exact ((hAB hA h₁).union (hAB hB h₂)).mono fun y hy ↦
    (hs hy).imp (fun h ↦ ⟨hy, h⟩) fun h ↦ ⟨hy, h⟩

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}

/-- A point with a link over it is a point of a double. -/
theorem mem_doubleOn_of_mem_pointLink (hk : k ≤ n) (hσ : IsClassConfig σ) {x : Point n a.len}
    {Q : Set (Canon.TopologicalSimplex a.len)} (hx : x.2 ∈ Q) {M : ℕ} {j : Fin (k + 1)}
    {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) : x ∈ doubleOn σ Q := by
  obtain ⟨b, ⟨β, z, hz, hc, hz₁, -⟩, -⟩ := he
  refine ⟨hx, β, ?_⟩
  have hmem := ((hσ β).exists_place_of_mem_liftStrata hk hz hc).1
  rw [hz₁] at hmem
  refine (hσ β).mem_classDouble_of_fold hk hmem rfl rfl ?_
  funext q
  show fold (k + 1 - k) x.1.1 q = fold (k + 1 - k) (fold 1 x.1.1) q
  simp only [fold, Nat.add_sub_cancel_left]
  split_ifs <;> simp

variable {M N r : ℕ} {hM : k ≤ M} {hr : k ≤ r} {Q Q' : Set (Canon.TopologicalSimplex a.len)}
  {ι₀ ι₁ : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ)}
  {h₀ h₁ :
    Fin (k + 1) → Point n a.len × (Fin r → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}

/-- The lifts blended by a function of the parameter. -/
def blendLift (θ : C(Canon.TopologicalSimplex a.len, ℝ))
    (h₀ h₁ :
      Fin (k + 1) → Point n a.len × (Fin r → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ))
    (j : Fin (k + 1)) (y : Point n a.len × (Fin r → ℝ)) :
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) :=
  θ y.1.2 • h₀ j y + (1 - θ y.1.2) • h₁ j y

/-- Where the function vanishes the blended lifts are the second ones. -/
theorem blendLift_of_eq_zero {θ : C(Canon.TopologicalSimplex a.len, ℝ)} {j : Fin (k + 1)}
    {y : Point n a.len × (Fin r → ℝ)} (hy : θ y.1.2 = 0) :
    blendLift θ h₀ h₁ j y = h₁ j y := by
  simp [blendLift, hy]

/-- **Blending.** Lifts of offsets on all parameters and lifts on a closed set `Q` of offsets
which agree with them near the support of `θ` blend to lifts on all parameters. -/
theorem IsOffsetData.blend (hk : k ≤ n) (hσ : IsClassConfig σ)
    (H₀ : IsOffsetData σ Q ι₀ h₀ hM hr) (H₁ : IsOffsetData σ univ ι₁ h₁ hM hr)
    (hQ' : IsClosed Q') (hint : Q' ⊆ interior Q) (θ : C(Canon.TopologicalSimplex a.len, ℝ))
    (hθ : ∀ s, θ s ≠ 0 → s ∈ Q')
    (hag : ∀ j, ∀ x : Point n a.len, x.2 ∈ Q' → ∀ e ∈ pointLink σ j M x,
      ι₁ j x e = ι₀ j x e) :
    IsOffsetData σ univ ι₁ (blendLift θ h₀ h₁) hM hr := by
  have hQQ : ∀ {s}, s ∈ Q' → s ∈ Q := fun hs ↦ interior_subset (hint hs)
  have hdbl : ∀ {x : Point n a.len} {s : Set (Canon.TopologicalSimplex a.len)},
      x ∈ doubleOn σ univ → x.2 ∈ s → x ∈ doubleOn σ s := fun hx hs ↦ ⟨hs, hx.2⟩
  have himg : ∀ {j} {y : Point n a.len × (Fin r → ℝ)}, y.1.2 ∈ Q' →
      (y ∈ offsetImages σ univ ι₁ j ↔ y ∈ offsetImages σ Q ι₀ j) := fun {j y} hy ↦ by
    constructor
    · rintro ⟨hd, e, he, h⟩
      exact ⟨hdbl hd (hQQ hy), e, he, h.trans (hag j _ hy e he)⟩
    · rintro ⟨hd, e, he, h⟩
      exact ⟨⟨trivial, hd.2⟩, e, he, h.trans (hag j _ hy e he).symm⟩
  -- one clause for the lifts: it holds where `θ` is not zero by the first, elsewhere by the second
  have hsplit : ∀ {j} {x : Point n a.len} {e : Fin M → ℝ}, x.2 ∈ Q' → e ∈ pointLink σ j M x →
      x ∈ doubleOn σ Q ∧ ι₁ j x e = ι₀ j x e := fun hx he ↦
    ⟨mem_doubleOn_of_mem_pointLink hk hσ (hQQ hx) he, hag _ _ hx _ he⟩
  refine ⟨H₁.links, H₁.base, H₁.smooth, H₁.injOn, H₁.immersive, H₁.fold, fun j y hy v ↦ ?_,
    fun j x hx e he ↦ ⟨(H₁.support j x hx e he).1, fun v ↦ ?_⟩,
    fun i j hij x hx e he ↦ ⟨(H₁.flip i j hij x hx e he).1, fun v ↦ ?_⟩, H₁.sign, ?_, H₁.family,
    fun j y hy v hv ↦ ?_, fun j ↦ ?_, fun q₀ hq₀ hq₀Q ↦ ?_⟩
  · by_cases h0 : θ y.1.2 = 0
    · rw [blendLift_of_eq_zero h0, blendLift_of_eq_zero (y := (foldOne y.1, y.2)) h0]
      exact H₁.lift_fold j y hy v
    · simp only [blendLift, add_apply, smul_apply,
        ← H₀.lift_fold j y ((himg (hθ _ h0)).1 hy) v, ← H₁.lift_fold j y hy v]
      rfl
  · by_cases h0 : θ x.2 = 0
    · rw [blendLift_of_eq_zero (y := (x, _)) h0]
      exact (H₁.support j x hx e he).2 v
    · obtain ⟨hxQ, heq⟩ := hsplit (hθ _ h0) he
      simp only [blendLift, add_apply, smul_apply,
        map_add, map_smul, (H₁.support j x hx e he).2 v]
      rw [heq, (H₀.support j x hxQ e he).2 v]
  · by_cases h0 : θ x.2 = 0
    · rw [blendLift_of_eq_zero (y := (x, _)) h0, blendLift_of_eq_zero (y := (x, _)) h0]
      exact (H₁.flip i j hij x hx e he).2 v
    · obtain ⟨hxQ, heq⟩ := hsplit (hθ _ h0) he
      simp only [blendLift, add_apply, smul_apply,
        map_add, map_smul, (H₁.flip i j hij x hx e he).2 v]
      rw [heq, (H₀.flip i j hij x hxQ e he).2 v]
  · -- the width
    obtain ⟨ε₀, hε₀, hpos₀, hb₀⟩ := H₀.bands
    obtain ⟨ε₁, hε₁, hpos₁, hb₁⟩ := H₁.bands
    obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_continuous_zero_one_of_isClosed
      isOpen_interior.isClosed_compl hQ'
      (disjoint_left.2 fun s hs hs' ↦ hs (hint hs'))
    let g : Point n a.len → ℝ := fun x ↦ χ x.2 * min (ε₀ x) 1 + (1 - χ x.2)
    have hgQ : ∀ x ∈ doubleOn σ univ, x.2 ∈ Q → 0 < g x := fun x hx hxQ ↦ by
      have hp := lt_min (hpos₀ x (hdbl hx hxQ)) one_pos
      rcases eq_or_lt_of_le (hχI x.2).1 with h | h
      · simp [g, ← h]
      · exact add_pos_of_pos_of_nonneg (mul_pos h hp) (sub_nonneg.2 (hχI x.2).2)
    have hgout : ∀ x : Point n a.len, x.2 ∉ Q → g x = 1 := fun x hx ↦ by
      simp [g, show χ x.2 = 0 from hχ0 fun hi ↦ hx (interior_subset hi)]
    have hgle : ∀ x ∈ doubleOn σ univ, x.2 ∈ Q' → g x ≤ ε₀ x := fun x _ hx ↦ by
      simp [g, show χ x.2 = 1 from hχ1 hx]
    have hgc : ContinuousOn g (doubleOn σ univ) := by
      intro x hx
      have hsnd : ContinuousWithinAt (fun x : Point n a.len ↦ χ x.2) (doubleOn σ univ) x :=
        (χ.continuous.comp continuous_snd).continuousWithinAt
      by_cases hxi : x.2 ∈ interior Q
      · have hε : ContinuousWithinAt ε₀ (doubleOn σ univ) x :=
          (hε₀ x (hdbl hx (interior_subset hxi))).mono_of_mem_nhdsWithin <| by
            filter_upwards [inter_mem_nhdsWithin _
              ((isOpen_interior.preimage continuous_snd).mem_nhds hxi)] with y hy
            exact hdbl hy.1 (interior_subset hy.2)
        exact (hsnd.mul (hε.min continuousWithinAt_const)).add (continuousWithinAt_const.sub hsnd)
      · have hx0 : χ x.2 = 0 := hχ0 hxi
        have hgx : g x = 1 := by simp [g, hx0]
        refine Metric.continuousWithinAt_iff'.2 fun δ hδ ↦ ?_
        filter_upwards [Metric.continuousWithinAt_iff'.1 hsnd δ hδ, self_mem_nhdsWithin]
          with y hy hyd
        rw [Real.dist_eq, hx0, sub_zero, abs_of_nonneg (hχI y.2).1] at hy
        rw [Real.dist_eq, hgx, show g y - 1 = χ y.2 * (min (ε₀ y) 1 - 1) by simp only [g]; ring,
          abs_mul, abs_of_nonneg (hχI y.2).1]
        by_cases hyQ : y.2 ∈ Q
        · refine (mul_le_of_le_one_right (hχI y.2).1 ?_).trans_lt hy
          rw [abs_le]
          have h₁ := lt_min (hpos₀ y (hdbl hyd hyQ)) one_pos
          have h₂ := min_le_right (ε₀ y) 1
          constructor <;> linarith
        · rw [show χ y.2 = 0 from hχ0 fun hi ↦ hyQ (interior_subset hi), zero_mul]
          exact hδ
    have hg : ∀ x ∈ doubleOn σ univ, 0 < g x := fun x hx ↦ by
      by_cases hxQ : x.2 ∈ Q
      · exact hgQ x hx hxQ
      · rw [hgout x hxQ]
        exact one_pos
    refine ⟨fun x ↦ min (ε₁ x) (g x), hε₁.inf hgc, fun x hx ↦ lt_min (hpos₁ x hx) (hg x hx),
      fun i j hij x hx e he ↦ ?_⟩
    obtain ⟨hout, hin⟩ := hb₁ i j hij x hx e he
    refine ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hcon
      rw [not_le] at hcon
      have hcon₁ : |(linkStrataCoords hM).radial i e| < ε₁ x :=
        lt_of_not_ge fun h ↦ (hout h).not_gt (hcon.trans_le (min_le_left _ _))
      obtain ⟨-, -, hslide, -⟩ := hin hcon₁
      obtain ⟨-, hs, -⟩ := hslide _ hcon₁
      have h := congrArg ((linkStrataCoords hr).radial i) hs
      rw [StrataSmoothing.StrataCoords.radial_slide, if_pos rfl,
        show (linkStrataCoords hM).slide i ((linkStrataCoords hM).radial i e) e = e by
          simp [StrataSmoothing.StrataCoords.slide]] at h
      rw [h] at hcon
      exact hge.not_gt hcon
    · obtain ⟨hproj, hprojι, hslide, hv⟩ := hin (hlt.trans_le (min_le_left _ _))
      refine ⟨hproj, hprojι, fun c hc ↦ ?_, fun v ↦ ?_⟩
      · obtain ⟨hmem, hs, hh⟩ := hslide c (hc.trans_le (min_le_left _ _))
        refine ⟨hmem, hs, ?_⟩
        by_cases h0 : θ x.2 = 0
        · rw [blendLift_of_eq_zero (y := (x, _)) h0, blendLift_of_eq_zero (y := (x, _)) h0]
          exact hh
        · obtain ⟨hxQ, heq⟩ := hsplit (hθ _ h0) he
          have hle := hgle x hx (hθ _ h0)
          obtain ⟨-, -, hslide₀, -⟩ := (hb₀ i j hij x hxQ e he).2
            (hlt.trans_le ((min_le_right _ _).trans hle))
          have h₀' := (hslide₀ c (hc.trans_le ((min_le_right _ _).trans hle))).2.2
          rw [← heq] at h₀'
          simp only [blendLift, hh, h₀']
      · by_cases h0 : θ x.2 = 0
        · rw [blendLift_of_eq_zero (y := (x, _)) h0, blendLift_of_eq_zero (y := (x, _)) h0]
          exact hv v
        · obtain ⟨hxQ, heq⟩ := hsplit (hθ _ h0) he
          obtain ⟨hproj₀, hprojι₀, -, hv₀⟩ := (hb₀ i j hij x hxQ e he).2
            (hlt.trans_le ((min_le_right _ _).trans (hgle x hx (hθ _ h0))))
          obtain ⟨hr₀, hp₀⟩ := hv₀ v
          rw [← heq] at hr₀ hp₀
          simp only [blendLift, add_apply, smul_apply,
            map_add, map_smul, hr₀, hp₀, (hv v).1, (hv v).2]
          simp
  · by_cases h0 : θ y.1.2 = 0
    · rw [blendLift_of_eq_zero h0]
      exact H₁.lift j y hy v hv
    · have hy₀ := (himg (hθ _ h0)).1 hy
      have hQ₀ : y.1.2 ∈ Q := hQQ (hθ _ h0)
      have hfib : fibre (doubleOn σ Q) y.1.2 = fibre (doubleOn σ univ) y.1.2 :=
        Set.ext fun _ ↦ ⟨fun h ↦ ⟨trivial, h.2⟩, fun h ↦ ⟨hQ₀, h.2⟩⟩
      have hover : overTangent (offsetImages σ Q ι₀ j) y =
          overTangent (offsetImages σ univ ι₁ j) y := by
        rw [overTangent, overTangent,
          show fibreOver (offsetImages σ Q ι₀ j) y.1.2 = fibreOver (offsetImages σ univ ι₁ j) y.1.2
            from Set.ext fun z ↦ (himg (y := ((z.1, y.1.2), z.2)) (hθ _ h0)).symm]
      have hl₀ := H₀.lift j y hy₀ v (by rwa [verticalTangent, hfib])
      rw [hover] at hl₀
      have h := Submodule.add_mem _ (Submodule.smul_mem _ (θ y.1.2) hl₀)
        (Submodule.smul_mem _ (1 - θ y.1.2) (H₁.lift j y hy v hv))
      convert h using 1
      ext <;> simp [blendLift, sub_mul]
  · -- continuity on the two closed pieces
    refine continuousOn_of_closed_two (A := {y | y.1.2 ∈ Q'}) (B := {y | θ y.1.2 = 0})
      (hQ'.preimage (continuous_snd.comp continuous_fst))
      (isClosed_eq (θ.continuous.comp (continuous_snd.comp continuous_fst)) continuous_const)
      (fun y _ ↦ (em (θ y.1.2 = 0)).elim Or.inr fun h ↦ Or.inl (hθ _ h)) ?_ ?_
    · have hc : Continuous fun y : Point n a.len × (Fin r → ℝ) ↦ θ y.1.2 := by fun_prop
      exact (hc.continuousOn.smul ((H₀.continuous_lift j).mono fun y hy ↦
        (himg hy.2).1 hy.1)).add ((continuous_const.sub hc).continuousOn.smul
          ((H₁.continuous_lift j).mono inter_subset_left))
    · exact ((H₁.continuous_lift j).mono inter_subset_left).congr fun y hy ↦
        blendLift_of_eq_zero hy.2
  · obtain ⟨O₁, hO₁, hq₁, c₁, hc₁, hray₁⟩ := H₁.ray q₀ hq₀ hq₀Q
    by_cases hqQ : q₀.2 ∈ Q'
    · obtain ⟨O₀, hO₀, hq₂, c₀, hc₀, hray₀⟩ := H₀.ray q₀ hq₀ (hQQ hqQ)
      refine ⟨O₁ ∩ O₀, hO₁.inter hO₀, ⟨hq₁, hq₂⟩, min c₁ c₀, lt_min hc₁ hc₀, fun x hx hxO hxc ↦ ?_⟩
      intro x₀ j e he
      obtain ⟨hι, hh, hv⟩ := hray₁ x hx hxO.1 (hxc.trans_le (min_le_left _ _)) j e he
      refine ⟨hι, ?_, fun v hv₂ hv₁ ↦ ?_⟩
      · by_cases h0 : θ x.2 = 0
        · rw [blendLift_of_eq_zero (y := (x, _)) h0, blendLift_of_eq_zero (y := (x₀, _)) h0]
          exact hh
        · have hxQ := hθ _ h0
          obtain ⟨hι₀, hh₀, -⟩ :=
            hray₀ x (hdbl hx (hQQ hxQ)) hxO.2 (hxc.trans_le (min_le_right _ _)) j e he
          have heq : ι₁ j x e = ι₀ j x e :=
            hι.trans ((hsplit (x := x₀) hxQ he).2.trans hι₀.symm)
          simp only [blendLift, hh]
          rw [show h₀ j (x, ι₁ j x e) = h₀ j (x₀, ι₁ j x e) by rw [heq]; exact hh₀]
      · by_cases h0 : θ x.2 = 0
        · rw [blendLift_of_eq_zero (y := (x, _)) h0]
          exact hv v hv₂ hv₁
        · have hxQ := hθ _ h0
          obtain ⟨hι₀, -, hv₀⟩ :=
            hray₀ x (hdbl hx (hQQ hxQ)) hxO.2 (hxc.trans_le (min_le_right _ _)) j e he
          have heq : ι₁ j x e = ι₀ j x e :=
            hι.trans ((hsplit (x := x₀) hxQ he).2.trans hι₀.symm)
          simp [blendLift, hv v hv₂ hv₁, show h₀ j (x, ι₁ j x e) v = 0 by
            rw [heq]; exact hv₀ v hv₂ hv₁]
    · refine ⟨O₁ ∩ Prod.snd ⁻¹' Q'ᶜ, hO₁.inter (hQ'.isOpen_compl.preimage continuous_snd),
        ⟨hq₁, hqQ⟩, c₁, hc₁, fun x hx hxO hxc ↦ ?_⟩
      intro x₀ j e he
      obtain ⟨hι, hh, hv⟩ := hray₁ x hx hxO.1 hxc j e he
      have h0 : θ x.2 = 0 := by_contra fun h ↦ hxO.2 (hθ _ h)
      rw [blendLift_of_eq_zero (y := (x, _)) h0, blendLift_of_eq_zero (y := (x₀, _)) h0]
      exact ⟨hι, hh, hv⟩

end CobordismSingularities.Collar
