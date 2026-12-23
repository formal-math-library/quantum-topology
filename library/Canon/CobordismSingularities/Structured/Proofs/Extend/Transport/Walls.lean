import Canon.CobordismSingularities.Structured.Proofs.Extend.SmoothFamilies
import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport.Bands

/-!
# The moved identifications of the walls

The identifications of the walls from the codimension at which the strata move on, composed with
the maps of vectors, are again identifications: along the link a smooth family followed by a map
smooth near its compact image.

## Main results

* `CobordismSingularities.Extend.IsTransport.isWallMap_transportWalls`: the moved identifications.
* `CobordismSingularities.Extend.transportWalls_eq`: they are graphs.
-/

open Bundle HigherBord Set Function
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {i i' : Fin k} {w w₀ : ℝ}
  {p : X.toStructured.Tuple m K l}
  {f : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → FamilyVector n l}

/-- Below the codimension at which the strata move the new identifications are products. -/
theorem transportWalls_of_lt (hi : i' < i) (j : Fin ((i' : ℕ) + 1)) (β : Fin m) :
    transportWalls X i p f i' j β = X.productWalls (transportStrata X i p f) i' j β :=
  if_pos hi

/-- The identifications into the strata which do not move are unchanged. -/
theorem transportWalls_of_gt (hi : i ≤ i') {j : Fin ((i' : ℕ) + 1)} (hj : (i : ℕ) < j)
    (β : Fin m) : transportWalls X i p f i' j β = p.walls i' j β :=
  (if_neg (not_lt.2 hi)).trans (dif_neg (not_le.2 hj))

/-- The moved identification of a wall. -/
theorem transportWalls_eq (hi : i ≤ i') {j : Fin ((i' : ℕ) + 1)} (hj : (j : ℕ) ≤ i) (β : Fin m) :
    transportWalls X i p f i' j β =
      (fun q => (q, ((f ⟨j, Nat.lt_succ_of_le hj⟩ β (wallImage p i' j β q)).1.1,
        (f ⟨j, Nat.lt_succ_of_le hj⟩ β (wallImage p i' j β q)).2.1))) ''
          wallSource p i' j β := by
  rw [transportWalls, if_neg (not_lt.2 hi), dif_pos hj, walls_eq, image_image]
  rfl

/-- **The moved identifications are identifications.** -/
theorem IsTransport.isWallMap_transportWalls (h : IsTransport X i w w₀ p f) (hk : k ≤ n)
    (hX : ∀ i x, X.IsLink i x) (hi : i ≤ i') {j : Fin ((i' : ℕ) + 1)} (hj : (j : ℕ) ≤ i)
    (β : Fin m) :
    IsWallMap k i' (wallSource p i' j β) (transportWalls X i p f i' j β) := by
  let J : Fin ((i : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let D := wallSource p i' j β
  let Y := wallImage p i' j β
  have hreg := isRegularLink_toStructured hk hX i' j
  have hY : MapsTo Y D (Prod.fst '' p.strata (J.castLE (Nat.succ_le_succ i.isLt.le)) β) :=
    fun q hq => wallImage_mem_image hreg hq
  have hia : (i : ℕ) < (i' : ℕ) + 1 := Nat.lt_succ_of_le hi
  refine ⟨fun q => ((f J β (Y q)).1.1, (f J β (Y q)).2.1), transportWalls_eq hi hj β, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · have hw := continuousOn_wallFun (p := p) (i := i') (j := j) (β := β)
    have hYc : ContinuousOn Y D :=
      (hw.fst.prodMk continuous_fst.fst.snd.continuousOn).prodMk
        (hw.snd.prodMk continuous_fst.snd.snd.continuousOn)
    have hc := h.continuousOn_apply.comp hYc hY
    exact hc.fst.fst.prodMk hc.snd.fst
  · intro q hq q' hq' he
    refine injOn_wallImage hq hq' (h.injOn_apply (hY hq) (hY hq') ?_)
    obtain ⟨t1, t2⟩ := h.apply_times (hY hq)
    obtain ⟨t1', t2'⟩ := h.apply_times (hY hq')
    exact Prod.ext
      (Prod.ext (congrArg (fun x => x.1.1) he :)
        (t1.trans ((congrArg (fun x => x.2.1) he :).trans t1'.symm)))
      (Prod.ext (congrArg (fun x => x.1.2) he :)
        (t2.trans ((congrArg (fun x => x.2.2) he :).trans t2'.symm)))
  · intro q hq
    obtain ⟨p1, p2, p3, p4⟩ := wallFun_proj hq
    obtain ⟨r1, r2⟩ := h.apply_radial (hY hq) hi
    obtain ⟨s1, s2⟩ := h.indicator_apply (hY hq) hia
    exact ⟨s1.trans p1, s2.trans p2, r1.trans p3, r2.trans p4⟩
  · intro q hq q' hq' h1 h2
    show (f J β (Y q)).1.1 = (f J β (Y q')).1.1
    refine congrArg Prod.fst (h.apply_fst_eq (hY hq) (hY hq') ?_)
    exact Prod.ext (wallFun_fst_eq hq hq' h1 h2) (congrArg Prod.snd h1 :)
  · intro s e
    by_cases hne : ∃ q₀ ∈ D, q₀.1.1 = s ∧ q₀.2.1 = e
    · obtain ⟨q₀, hq₀, rfl, rfl⟩ := hne
      obtain ⟨L₀, hL₀⟩ := (p.2.2.2.1 i' j β).choose_spec.2.2.2.2.2.1 q₀.1.1 q₀.2.1
      obtain ⟨L₁, hL₁⟩ := h.exists_linear (j := J) (β := β) (Y q₀).1
      refine ⟨L₁ ∘ₗ L₀.prod ((LinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ)).comp
        (LinearMap.fst ℝ ((ℕ → ℝ) × (Fin n → ℝ)) (ℕ → ℝ))), fun q hq h1 h2 => ?_⟩
      refine (hL₁ _ (hY hq) ?_).trans (congrArg L₁ ?_)
      · exact Prod.ext (wallFun_fst_eq hq hq₀ h1 h2) (congrArg Prod.snd h1 :)
      · exact Prod.ext (hL₀ q hq h1 h2) rfl
    · exact ⟨0, fun q hq h1 h2 => absurd ⟨q, hq, h1, h2⟩ hne⟩
  · intro q₀ hq₀
    obtain ⟨U, hU, hqU, a, a', Ψ, hΨ, hrep⟩ :=
      (p.2.2.2.1 i' j β).choose_spec.2.2.2.2.2.2 q₀ hq₀
    obtain ⟨zS₀, hS₀, e1, hv₀⟩ := mem_wallSource_iff.1 hq₀
    obtain ⟨U₁, hU₁, hqU₁, hlab⟩ := (isBundleStratum_iff.1 (p.2.1 i'.succ)).exists_isOpen_label hS₀
    obtain ⟨r, R, O, F, hO, hF, hf⟩ := h.exists_formula (j := J) (β := β)
    let L : (Fin a' → ℝ) →L[ℝ] (Fin r → ℝ) := ContinuousLinearMap.pi fun c : Fin r =>
      if hc : (c : ℕ) < a' then ContinuousLinearMap.proj ⟨c, hc⟩ else 0
    have hL : ∀ (y : Fin a' → ℝ) (c : Fin r), L y c = extendZero a' y c := fun y c => by
      by_cases hc : (c : ℕ) < a' <;> simp [L, extendZero, hc]
    let t : TotalInf n l → (Fin n → ℝ) × (Fin (l + 1) → ℝ) := fun s => (s.2.1, s.2.2.1)
    have ht : Continuous t :=
      continuous_snd.fst.prodMk (continuous_subtype_val.comp continuous_snd.snd)
    let E : Set (Fin a → ℝ) := (fun v c => v (c : ℕ)) ''
      (Prod.fst '' {u | (zS₀.2.proj, u) ∈ X.toStructured.linkVectors i' j})
    have hE : IsCompact E := (hreg.isCompact_points _).image
      (continuous_pi fun c => continuous_apply _)
    have hx : ∀ q ∈ D, q.1.1 ∈ U → q.1.2 = 0 → ∃ e u : Fin a → ℝ,
        q.2 = (extendZero a e, extendZero a u) ∧
        wallFun p i' j β q = (extendZero a' (Ψ q.1.1 e), extendZero a' (fderiv ℝ (Ψ q.1.1) e u)) ∧
        (vecRestrict r (Y q)).1.toAmbient = (L (Ψ q.1.1 e), t q.1.1) ∧
        (vecRestrict r (Y q)).2 = (L (fderiv ℝ (Ψ q.1.1) e u), 0) := by
      intro q hq hqs h0
      obtain ⟨e, u, he, hval⟩ := hrep q hq hqs h0
      change wallFun p i' j β q = _ at hval
      refine ⟨e, u, he, hval, Prod.ext (funext fun c => ?_) rfl,
        Prod.ext (funext fun c => ?_) (congrArg Prod.snd h0 :)⟩
      · show (wallFun p i' j β q).1 c = L _ c
        rw [hL, hval]
      · show (wallFun p i' j β q).2 c = L _ c
        rw [hL, hval]
    have hEO : ∀ e ∈ E, (L (Ψ q₀.1.1 e), t q₀.1.1) ∈ O := by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hq : ((q₀.1.1, 0), (v.1, 0)) ∈ D := by
        refine mem_wallSource_iff.2
          ⟨_, exists_zero_vector (p.2.1 i'.succ) β hS₀, ?_, hreg.zero_mem hv⟩
        rw [e1]
      obtain ⟨e, u, he, -, h1, -⟩ := hx _ hq hqU rfl
      have := (hf _ (hY hq)).1
      rw [h1] at this
      convert this using 4
      funext c
      rw [show v.1 = extendZero a e from congrArg Prod.fst he]
      exact dif_pos c.isLt
    obtain ⟨U', N, Φ, hU', hqU', hU'U, -, hEN, hΦ, hΦF⟩ := exists_isSmoothFamily_comp hU hqU
      (hΨ.comp_left L) ht.continuousOn hO hF hE hEO
    refine ⟨U' ∩ U₁, hU'.inter hU₁, ⟨hqU', (congrArg Prod.fst e1).symm ▸ hqU₁⟩, a, R, Φ,
      hΦ.mono inter_subset_left, fun q hq hqs h0 => ?_⟩
    obtain ⟨e, u, he, -, h1, h2⟩ := hx q hq (hU'U hqs.1) h0
    obtain ⟨zS, hS, e1', hv⟩ := mem_wallSource_iff.1 hq
    have hlab' : zS.2.proj = zS₀.2.proj := hlab zS hS ((congrArg Prod.fst e1').symm ▸ hqs.2)
    have heE : e ∈ E := by
      refine ⟨_, ⟨q.2, hlab' ▸ hv, rfl⟩, funext fun c => ?_⟩
      rw [show q.2.1 = extendZero a e from congrArg Prod.fst he]
      exact dif_pos c.isLt
    obtain ⟨-, hF1, hF2⟩ := hΦF q.1.1 hqs.1 e (hEN heE)
    refine ⟨e, u, he, ?_⟩
    show ((f J β (Y q)).1.1, (f J β (Y q)).2.1) = _
    rw [hF1, hF2 u, (hf _ (hY hq)).2.2]
    refine Prod.ext (congrArg (fun x => extendZero R (F x)) h1) (congrArg (extendZero R) ?_)
    show (moveVec F _ _).1 = _
    rw [moveVec_apply, h1, h2]
    have hd : DifferentiableAt ℝ (Ψ q.1.1) e :=
      (hΨ.1 _ (hU'U hqs.1)).differentiable (by simp) e
    rw [show fderiv ℝ (fun e => L (Ψ q.1.1 e)) e = L.comp (fderiv ℝ (Ψ q.1.1) e) from
      (L.hasFDerivAt.comp e hd.hasFDerivAt).fderiv]
    rfl

end CobordismSingularities.Extend
