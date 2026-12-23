import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Cross
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.LinkMaps
import Canon.CobordismSingularities.Structured.Proofs.Extend.SmoothFamilies
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedWalls

/-!
# The new identifications are smooth families along the links

Along a link of codimension at least `i + 1` the vectors of the link go by a smooth family to the
new ones, injective on the link; near each parameter it has a smooth family of left inverses, so
the old identifications read through them are smooth families in the new vectors.

## Main results

* `CobordismSingularities.Extend.IsReidentification.exists_linkFamily`: the smooth family.
* `CobordismSingularities.Extend.IsReidentification.exists_smooth_pullback`: the new
  identifications are smooth families.
-/

open Bundle Function HigherBord Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}
  {p : X.toStructured.Tuple m K l} {W w : ℝ} {β : Fin m} {i : Fin k}
  {κ : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → PointVector}

/-- Near a point of a stratum there is one label, and its zero vector has it. -/
theorem exists_wall_label {I : Fin k} {J : Fin ((I : ℕ) + 1)} {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p I J β) :
    ∃ (x : (X.toStructured.bundle I.succ).Base) (U : Set (TotalInf n l)), IsOpen U ∧ q.1.1 ∈ U ∧
      (∀ q' ∈ wallSource p I J β, q'.1.1 ∈ U → (x, q'.2) ∈ X.toStructured.linkVectors I J) ∧
      ∀ e, (x, e) ∈ X.toStructured.linkVectors I J → ((q.1.1, 0), e) ∈ wallSource p I J β := by
  obtain ⟨zS, hS, e1, -⟩ := mem_wallSource_iff.1 hq
  obtain ⟨U, hU, hzU, hlab⟩ := (isBundleStratum_iff.1 (p.2.1 I.succ)).exists_isOpen_label hS
  refine ⟨zS.2.proj, U, hU, (congrArg Prod.fst e1) ▸ hzU, fun q' hq' hU' => ?_, fun e he =>
    mem_wallSource_iff.2 ⟨_, exists_zero_vector (p.2.1 I.succ) β hS, by rw [e1], he⟩⟩
  obtain ⟨zS', hS', e1', hv⟩ := mem_wallSource_iff.1 hq'
  rw [← hlab zS' hS' ((congrArg Prod.fst e1').symm ▸ hU')]
  exact hv

namespace IsReidentification

variable {I : Fin k} {j : Fin ((i : ℕ) + 1)}

/-- **The new vectors along a link of codimension `I + 1 ≥ i + 1` form a smooth family** of maps of
the points of the link with the derivatives on its vectors. -/
theorem exists_linkFamily (h : IsReidentification X i W w p κ) (hkn : k ≤ n)
    (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat W p) (hi : i ≤ I)
    {q₀ : FamilyVector n l × PointVector}
    (hq₀ : q₀ ∈ wallSource p I (j.castLE (Nat.succ_le_succ hi)) β) :
    ∃ (x : (X.toStructured.bundle I.succ).Base) (U : Set (TotalInf n l)) (R R' : ℕ)
      (Ψ : TotalInf n l → (Fin R → ℝ) → (Fin R' → ℝ))
      (T : TotalInf n l → (Fin R → ℝ) → (Fin R → ℝ)),
      IsOpen U ∧ q₀.1.1 ∈ U ∧ IsSmoothFamily U Ψ ∧ IsSmoothFamily U T ∧
      (∀ q, (x, q) ∈ X.toStructured.linkVectors I (j.castLE (Nat.succ_le_succ hi)) →
        ∀ c, R ≤ c → q.1 c = 0 ∧ q.2 c = 0) ∧
      (∀ e, (x, e) ∈ X.toStructured.linkVectors I (j.castLE (Nat.succ_le_succ hi)) →
        ((q₀.1.1, 0), e) ∈ wallSource p I (j.castLE (Nat.succ_le_succ hi)) β) ∧
      ∀ q ∈ wallSource p I (j.castLE (Nat.succ_le_succ hi)) β, q.1.1 ∈ U → q.1.2 = 0 →
        ∀ q' ∈ wallSource p I (j.castLE (Nat.succ_le_succ hi)) β,
          reVector i W p κ (j.castLE (Nat.succ_le_succ i.isLt.le)) β
              (wallImage p I (j.castLE (Nat.succ_le_succ hi)) β q) =
            wallImage p I (j.castLE (Nat.succ_le_succ hi)) β q' →
          (x, q.2) ∈ X.toStructured.linkVectors I (j.castLE (Nat.succ_le_succ hi)) ∧
            q'.1 = q.1 ∧ ∃ e u : Fin R → ℝ, q.2 = (extendZero R e, extendZero R u) ∧
              wallFun p I (j.castLE (Nat.succ_le_succ hi)) β q =
                (extendZero R' (Ψ q.1.1 e), extendZero R' (fderiv ℝ (Ψ q.1.1) e u)) ∧
              q'.2 = (extendZero R (T q.1.1 e), extendZero R (fderiv ℝ (T q.1.1) e u)) := by
  set jI := j.castLE (Nat.succ_le_succ hi)
  set c₀ := radialCoord k i with hc₀
  obtain ⟨x, U₂, hU₂, hqU₂, hlab, hzero⟩ := exists_wall_label hq₀
  obtain ⟨U₀, hU₀, hqU₀, r, r', Ψ₀, hΨ₀, hr₀⟩ :=
    (p.2.2.2.1 I jI β).choose_spec.2.2.2.2.2.2 q₀ hq₀
  obtain ⟨U₁, hU₁, hqU₁, r₁, r₁', Φ₀, hΦ₀, hr₁⟩ := h.smooth I hi j β q₀ hq₀
  have hreg := isRegularLink_toStructured hkn hX I jI
  obtain ⟨R₀, hR₀⟩ := hreg.bound x
  obtain ⟨R, hrR, hr₁R, hR₀R⟩ : ∃ R, r ≤ R ∧ r₁ ≤ R ∧ R₀ ≤ R :=
    ⟨max r (max r₁ R₀), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨R', hr'R, hcR⟩ : ∃ R', r' ≤ R' ∧ c₀ < R' :=
    ⟨max r' (c₀ + 1), le_max_left _ _, Nat.lt_of_succ_le (le_max_right _ _)⟩
  obtain ⟨Ψ, hΨ, hΨpad⟩ := exists_family_ge hΨ₀ hrR hr'R
  obtain ⟨Φ, hΦ, hΦpad⟩ := exists_family_ge hΦ₀ hr₁R le_rfl
  obtain ⟨L, hL⟩ := exists_replaceMap (show (i : ℕ) ≤ I from hi) R r₁'
  obtain ⟨W₁, hW₁, hedge⟩ := h.reVector_eq_self hflat
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((W - t) / (W - W₁))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hχ1 : ∀ t ≤ W₁, χ t = 1 ∧ deriv χ t = 0 := fun t ht => by
    have h1 : χ t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 hW₁)).2 (by linarith))
    exact ⟨h1, IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s =>
      (Real.smoothTransition.le_one _).trans_eq h1.symm)⟩
  have hχ0 : ∀ t, W ≤ t → χ t = 0 ∧ deriv χ t = 0 := fun t ht => by
    have h0 : χ t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hW₁).le)
    exact ⟨h0, IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s =>
      h0.trans_le (Real.smoothTransition.nonneg _))⟩
  set c : Fin R' := ⟨c₀, hcR⟩
  obtain ⟨hT, hdT⟩ := isSmoothFamily_cutoffShift (hΨ.mono (inter_subset_left (t := U₁ ∩ U₂)))
    (hΦ.mono (inter_subset_right.trans inter_subset_left)) hχ c L
  refine ⟨x, U₀ ∩ (U₁ ∩ U₂), R, R', Ψ, _, hU₀.inter (hU₁.inter hU₂), ⟨hqU₀, hqU₁, hqU₂⟩,
    hΨ.mono inter_subset_left, hT,
    fun q hq a ha => hR₀ q hq a (hR₀R.trans ha), hzero, fun q hq hqU h0 q' hq' him => ?_⟩
  obtain ⟨q'', hq'', h1, h2, hband⟩ := h.exists_reVector_bandVector hkn hX hflat hi j hq
  have h00 := hband 0 0 le_rfl h.pos
  rw [bandVector_zero hq, bandVector_zero hq'', him] at h00
  obtain rfl : q' = q'' := injOn_wallImage hq' hq'' h00
  have hqx := hlab q hq hqU.2.2
  have hq'R : ∀ a, R ≤ a → q'.2.1 a = 0 ∧ q'.2.2 a = 0 := fun a ha =>
    hR₀ _ (hlab q' hq' (h1 ▸ hqU.2.2)) a (hR₀R.trans ha)
  refine ⟨hqx, h1, ?_⟩
  obtain ⟨e₀, u₀, he₀, hval₀⟩ := hr₀ q hq hqU.1 h0
  obtain ⟨e, u, he, hval⟩ := hΨpad _ hqU.1 e₀ u₀
  change q.2 = _ at he₀
  change wallFun p I jI β q = _ at hval₀
  rw [he] at he₀
  rw [hval] at hval₀
  refine ⟨e, u, he₀, hval₀, ?_⟩
  set t := (wallImage p I jI β q).1.1 c₀ with ht
  have hcc : Ψ q.1.1 e c = t := by
    rw [ht, show (wallImage p I jI β q).1.1 = extendZero R' (Ψ q.1.1 e) from
      congrArg Prod.fst hval₀]
    simp [extendZero, c, hcR]
  -- where the vector moves
  have hsame : W₁ ≤ t → q' = q := fun ht' => by
    refine injOn_wallImage hq' hq (him.symm.trans (hedge _ β _ ?_ ht'))
    exact ((wallImage_image hreg).le ⟨q, hq, rfl⟩).1
  obtain ⟨hdw, hdv⟩ : (fun a : Fin R => q'.2.1 a) =
        e + χ (Ψ q.1.1 e c) • L (Φ q.1.1 e, e) ∧
      (fun a : Fin R => q'.2.2 a) = u + χ (Ψ q.1.1 e c) • L (fderiv ℝ (Φ q.1.1) e u, u) +
        (deriv χ (Ψ q.1.1 e c) * fderiv ℝ (Ψ q.1.1) e u c) • L (Φ q.1.1 e, e) := by
    rw [hcc]
    rcases le_or_gt W t with hW | hW
    · obtain ⟨hc0, hd0⟩ := hχ0 t hW
      rw [hsame (hW₁.le.trans hW), he₀, hc0, hd0]
      constructor <;> funext a <;> simp [extendZero]
    obtain ⟨e₁, u₁, he₁, hκ⟩ := hr₁ q hq hqU.2.1 h0 hW
    obtain ⟨e₂, u₂, he₂, hκ₂⟩ := hΦpad _ hqU.2.1 e₁ u₁
    rw [hκ₂] at hκ
    rw [he₂, he₀] at he₁
    obtain rfl : e = e₂ := extendZero_injective R (congrArg Prod.fst he₁ :)
    obtain rfl : u = u₂ := extendZero_injective R (congrArg Prod.snd he₁ :)
    rw [if_pos hW] at h2
    rw [he₀, hκ] at h2
    obtain ⟨hn1, hn2⟩ := hL e u (Φ q.1.1 e) (fderiv ℝ (Φ q.1.1) e u)
    rw [← h2] at hn1 hn2
    rcases le_or_gt t W₁ with hlo | hlo
    · obtain ⟨hc1, hd1⟩ := hχ1 t hlo
      rw [hn1, hn2, hc1, hd1]
      simp
    · rw [hsame hlo.le, he₀] at hn1 hn2
      have hz : ∀ v : Fin R → ℝ, (fun a : Fin R => extendZero R v a) = v :=
        fun v => funext fun a => by simp [extendZero]
      rw [hz, left_eq_add] at hn1 hn2
      rw [hsame hlo.le, he₀, hn1, hn2]
      simp [hz]
  rw [hdT _ hqU, ← hdv, ← hdw]
  exact Prod.ext (extendZero_restrict fun a ha => (hq'R a ha).1).symm
    (extendZero_restrict fun a ha => (hq'R a ha).2).symm

/-- **The old identifications read in the new vectors are smooth families.** -/
theorem exists_smooth_pullback (h : IsReidentification X i W w p κ) (hkn : k ≤ n)
    (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat W p) (I : Fin k) (J : Fin ((I : ℕ) + 1))
    (β : Fin m) {q₁ : FamilyVector n l × PointVector}
    (hq₁ : q₁.1 ∈ Prod.fst '' p.strata I.succ β)
    (hq₁' : (reVector i W p κ I.succ β q₁.1, q₁.2) ∈ wallSource p I J β) :
    ∃ U : Set (TotalInf n l), IsOpen U ∧ q₁.1.1 ∈ U ∧
      ∃ (r r' : ℕ) (Ψ : TotalInf n l → (Fin r → ℝ) → (Fin r' → ℝ)),
        IsSmoothFamily U Ψ ∧ ∀ q ∈ wallSource p I J β, q.1.1 ∈ U → q.1.2 = 0 →
          ∀ q' ∈ wallSource p I J β,
            reVector i W p κ (J.castLE (Nat.succ_le_succ I.isLt.le)) β (wallImage p I J β q) =
              wallImage p I J β q' →
            ∃ e u : Fin r → ℝ, q'.2 = (extendZero r e, extendZero r u) ∧
              wallFun p I J β q =
                (extendZero r' (Ψ q.1.1 e), extendZero r' (fderiv ℝ (Ψ q.1.1) e u)) := by
  have hB := h.isBandAut hkn hX hflat
  replace hq₁' := (h.reVector_mem_wallSource_iff hflat hB.aut hq₁).1 hq₁'
  by_cases hJI : (J : ℕ) ≤ i ∧ i ≤ I
  swap
  · -- the vector of the link is kept
    obtain ⟨U, hU, hqU, r, r', Ψ, hΨ, hr⟩ :=
      (p.2.2.2.1 I J β).choose_spec.2.2.2.2.2.2 _ hq₁'
    refine ⟨U, hU, hqU, r, r', Ψ, hΨ, fun q hq hqU h0 q' hq' him => ?_⟩
    obtain ⟨e, u, he, hval⟩ := hr q hq hqU h0
    refine ⟨e, u, Eq.trans ?_ he, hval⟩
    rcases lt_or_ge (i : ℕ) J with hJ | hJ
    · rw [reVector_of_lt (j := J.castLE (Nat.succ_le_succ I.isLt.le)) hJ] at him
      rw [injOn_wallImage hq' hq him.symm]
    · obtain ⟨h1, h2⟩ := h.reVector_bandVector_of_lt hkn hX hflat hB.aut
        (lt_of_not_ge fun hI => hJI ⟨hJ, hI⟩) J hq le_rfl h.pos 0
      rw [bandVector_zero hq, bandVector_zero h1, him] at h2
      rw [injOn_wallImage hq' h1 h2]
  obtain ⟨hJ, hI⟩ := hJI
  obtain ⟨j, rfl⟩ : ∃ j : Fin ((i : ℕ) + 1), J = j.castLE (Nat.succ_le_succ hI) :=
    ⟨⟨J, Nat.lt_succ_of_le hJ⟩, rfl⟩
  set jI := j.castLE (Nat.succ_le_succ hI)
  obtain ⟨x, U, R, R', Ψ, T, hU, hqU, hΨ, hT, hR, hzero, hfam⟩ :=
    h.exists_linkFamily hkn hX hflat hI (q₀ := q₁) hq₁'
  obtain ⟨d, S, C, hS, hC, hCS, hCiff⟩ := exists_fibre_submanifold
    (SingularityShape.isLinkFibre_toStructured hX I) (I.isLt.trans_le hkn) jI x hR
  have hreg := isRegularLink_toStructured hkn hX I jI
  have hV : ∀ {q}, q ∈ wallSource p I jI β →
      wallImage p I jI β q ∈
        Prod.fst '' p.strata (jI.castLE (Nat.succ_le_succ I.isLt.le)) β := fun hq =>
    ((wallImage_image hreg).le ⟨_, hq, rfl⟩).1
  -- one member is injective
  have hinj : ∀ {e u e' u' : Fin R → ℝ},
      (x, (extendZero R e, extendZero R u)) ∈ X.toStructured.linkVectors I jI →
      (x, (extendZero R e', extendZero R u')) ∈ X.toStructured.linkVectors I jI →
      T q₁.1.1 e = T q₁.1.1 e' → fderiv ℝ (T q₁.1.1) e u = fderiv ℝ (T q₁.1.1) e' u' →
      e = e' ∧ u = u' := by
    intro e u e' u' he he' hTe hTu
    obtain ⟨a, ha, -, haM⟩ := hB.mapsTo I jI β _ (hzero _ he)
    obtain ⟨a', ha', -, haM'⟩ := hB.mapsTo I jI β _ (hzero _ he')
    have hm := haM 0 0 le_rfl h.pos
    have hm' := haM' 0 0 le_rfl h.pos
    rw [bandVector_zero (hzero _ he), bandVector_zero ha] at hm
    rw [bandVector_zero (hzero _ he'), bandVector_zero ha'] at hm'
    obtain ⟨-, hb, e₁, u₁, hq1, -, hv1⟩ := hfam _ (hzero _ he) hqU rfl a ha hm
    obtain ⟨-, hb', e₂, u₂, hq2, -, hv2⟩ := hfam _ (hzero _ he') hqU rfl a' ha' hm'
    obtain rfl : e = e₁ := extendZero_injective R (congrArg Prod.fst hq1 :)
    obtain rfl : u = u₁ := extendZero_injective R (congrArg Prod.snd hq1 :)
    obtain rfl : e' = e₂ := extendZero_injective R (congrArg Prod.fst hq2 :)
    obtain rfl : u' = u₂ := extendZero_injective R (congrArg Prod.snd hq2 :)
    have haa : a = a' := Prod.ext (hb.trans hb'.symm) (by rw [hv1, hv2, hTe, hTu])
    have heq := injOn_wallImage (hzero _ he) (hzero _ he')
      ((hB.aut _ β).bijOn.injOn (hV (hzero _ he)) (hV (hzero _ he'))
        (hm.trans ((congrArg _ haa).trans hm'.symm)))
    exact ⟨extendZero_injective R (congrArg (fun z => z.2.1) heq :),
      extendZero_injective R (congrArg (fun z => z.2.2) heq :)⟩
  have hvec : ∀ {e : Fin R → ℝ}, e ∈ C →
      (x, (extendZero R e, extendZero R 0)) ∈ X.toStructured.linkVectors I jI := fun he =>
    (hCiff _ 0).2 ⟨he, Submodule.zero_mem _⟩
  obtain ⟨U', N, Θ, hU', hqU', hUU, -, hCN, hΘ, hΘT⟩ :=
    exists_isSmoothFamily_leftInverse hS hU hqU hT hC hCS
      (fun e he e' he' hTe => (hinj (hvec he) (hvec he') hTe (by simp)).1)
      (fun e he u hu u' hu' hd =>
        (hinj ((hCiff e u).2 ⟨he, hu⟩) ((hCiff e u').2 ⟨he, hu'⟩) rfl hd).2)
  refine ⟨U', hU', hqU', R, R', fun s e => Ψ s (Θ s e), (hΨ.mono hUU).comp hΘ,
    fun q hq hqU h0 q' hq' him => ?_⟩
  obtain ⟨hqx, -, e, u, he, hval, hv⟩ := hfam q hq (hUU hqU) h0 q' hq' him
  rw [he] at hqx
  obtain ⟨heC, hu⟩ := (hCiff e u).1 hqx
  obtain ⟨hΘe, hΘu⟩ := hΘT q.1.1 hqU e ⟨hCS heC, hCN heC⟩
  refine ⟨_, _, hv, hval.trans ?_⟩
  have hd : HasFDerivAt (fun e => Ψ q.1.1 (Θ q.1.1 e))
      ((fderiv ℝ (Ψ q.1.1) (Θ q.1.1 (T q.1.1 e))).comp (fderiv ℝ (Θ q.1.1) (T q.1.1 e)))
      (T q.1.1 e) :=
    (((hΨ.1 _ (hUU hqU)).differentiable (by simp) _).hasFDerivAt).comp _
      (((hΘ.1 _ hqU).differentiable (by simp) _).hasFDerivAt)
  beta_reduce
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, hΘu u hu, hΘe]

end IsReidentification

end CobordismSingularities.Extend
