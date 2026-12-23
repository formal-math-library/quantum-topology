import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingData
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingGlue
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingOrthant

/-!
# The offsets of an identification as smooth families of maps

An identification gives on the points and the tangent vectors of the links offsets and vectors
which are, near every point of the double next to the wall, a smooth family of maps on the orthant
and its derivative.  Continued across the corners and glued they are one smooth family which
commutes with the reflections and does not see the sign of the radial coordinate of the wall.

## Main results

* `IsIdentificationOn.exists_offsetMap`.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismSingularities.Excision (fold fold_fold)
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData IsLinkFamily)
open CobordismSingularities.StrataSmoothing (padTo padTo_apply radialIndex exists_radialCoord_eq
  radialCoord_lt)
open HigherBord (extendZero extendZero_injective)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m M r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  {Q : Set (Canon.TopologicalSimplex a.len)}

/-- The walls over a point are those over its folded point. -/
theorem pointWalls_foldOne (x : Point n a.len) (u : X.Frame (Fin.last k).succ) :
    pointWalls ω (foldOne x) u = pointWalls ω x u := by
  rw [pointWalls, pointWalls]
  simp [foldOne, fold_fold le_rfl]

/-- Such maps form a convex set. -/
theorem convex_isPointOffset {j : Fin (k + 1)} {hM : k ≤ M} {hr : k ≤ r} {x : Point n a.len} :
    Convex ℝ {g | IsPointOffset σ ω j hM hr x g} := by
  rintro g ⟨hg, hgf, hgr⟩ g' ⟨hg', hgf', hgr'⟩ s t - - hst
  refine ⟨(hg.const_smul s).add (hg'.const_smul t), fun i hji e ↦ ?_, fun v u hl e U o ho ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hgf i hji, hgf' i hji, map_add, map_smul]
  · obtain ⟨h₁, h₂⟩ := hgr v u hl e U o ho
    obtain ⟨h₁', h₂'⟩ := hgr' v u hl e U o ho
    refine ⟨by simp only [Pi.add_apply, Pi.smul_apply, h₁, h₁', ← add_smul, hst, one_smul], ?_⟩
    have hd := hg.differentiable (by simp) e
    have hd' := hg'.differentiable (by simp) e
    rw [fderiv_add (hd.const_smul s) (hd'.const_smul t), fderiv_const_smul hd,
      fderiv_const_smul hd']
    simp only [add_apply, smul_apply, h₂, h₂',
      ← add_smul, hst, one_smul]

/-- Near a frame without points of a stratum of the link there is none. -/
theorem eventually_link_eq_empty (hF : IsLinkFamily X) {u₀ : X.Frame (Fin.last k).succ}
    {j : Fin (k + 1)} (h : ∀ e r, (e, r) ∉ X.link (Fin.last k) u₀ j) :
    ∀ᶠ u in 𝓝 u₀, ∀ e r, (e, r) ∉ X.link (Fin.last k) u j := by
  obtain ⟨O, hO, hu₀, C, hC, hpts⟩ := hF.compact (Fin.last k) u₀
  obtain ⟨V, W, hV, -, hu, hCW, hVW⟩ := generalized_tube_lemma isCompact_singleton hC
    (hF.isClosed (Fin.last k) j).isOpen_compl (s := {u₀}) fun z hz ⟨r, hr⟩ ↦
      h z.2 r (mem_singleton_iff.1 hz.1 ▸ hr)
  filter_upwards [hO.mem_nhds hu₀, hV.mem_nhds (hu rfl)] with u huO huV e r her
  exact hVW (mk_mem_prod huV (hCW (hpts u huO j (e, r) her))) ⟨r, her⟩

/-- The coordinates of the link as a linear map. -/
def linkReadMap (k r r₁ : ℕ) : (Fin r₁ → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun p ↦
    if h : linkCoord (k + 1) k p < r₁ then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r₁ ↦ ℝ) ⟨_, h⟩
    else 0

/-- The coordinates read by the linear map. -/
theorem linkReadMap_apply {k r r₁ : ℕ} (y : Fin r₁ → ℝ) :
    linkReadMap k r r₁ y = linkRead k r (extendZero r₁ y) := by
  funext p
  simp only [linkReadMap, linkRead, linkBack, Function.comp_apply, ContinuousLinearMap.pi_apply,
    extendZero]
  split_ifs <;> rfl

variable (hk : k < n) (hX : IsLinkData X) (hσ : IsClassConfig σ)
  (hω : IsIdentificationOn σ ω Q) {hM : k ≤ M} {hr : k ≤ r}
  (hlinks : ∀ x ∈ doubleOn σ Q, ∀ b ∈ pointClasses σ x, ∀ j, ∀ e ∈ linkDoubleSet X j b,
    ∀ q, M ≤ q → e q = 0)
include hk hX hσ hω hlinks

/-- The continuation of a map with the offsets on the orthant has the offsets everywhere. -/
theorem IsIdentificationOn.isPointOffset_cornerExtend {x : Point n a.len}
    {v : Excision.ConfigValue (pointShape n k)} {u : X.Frame (Fin.last k).succ}
    (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q) {c : ℝ} (hc : 0 < c) (hs : HasSlides ω x u c)
    {j : Fin (k + 1)} {Φ : (Fin M → ℝ) → (Fin r → ℝ)} (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ)
    (hread : ∀ (e U : Fin M → ℝ) o,
      ((extendZero M e, (extendZero M U, (0 : Fin n → ℝ))), o) ∈ pointWalls ω x u j →
        Φ e = linkRead k r o.1 ∧ fderiv ℝ Φ e U = linkRead k r o.2) :
    IsPointOffset σ ω j hM hr x (cornerExtend c (k - (j : ℕ)) Φ) := by
  classical
  have hx : x ∈ doubleOn σ Q := hl.mem_doubleOn hk hσ hQ
  have hu := hl.pointClasses_eq hk hσ
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cornerExtend c (k - (j : ℕ)) Φ) :=
    ((IsSmoothFamily.of_contDiff (U := (univ : Set (Point n a.len))) hΦ).cornerExtend c _).1 x
      trivial
  refine ⟨hsm, fun i hji e ↦ ?_, ?_⟩
  · have hi : radialCoord k i < k - (j : ℕ) := radialCoord_lt hji
    rw [linkStrataCoords_flip, linkStrataCoords_flip,
      cornerExtend_update hi (show radialCoord k i < r by omega)]
    rfl
  -- the frames over one point differ by rotations
  suffices key : ∀ (e U : Fin M → ℝ) o,
      ((extendZero M e, (extendZero M U, (0 : Fin n → ℝ))), o) ∈ pointWalls ω x u j →
        cornerExtend c (k - (j : ℕ)) Φ e = linkRead k r o.1 ∧
          fderiv ℝ (cornerExtend c (k - (j : ℕ)) Φ) e U = linkRead k r o.2 by
    intro v' u' hl' e U o ho
    obtain ⟨g, -, rfl⟩ := hl.exists_smul_eq hk hσ hl'
    obtain ⟨β, hβ⟩ := hl.exists_mem_movedLift
    have hsmul : pointWalls ω x (g • u) = Structured.Excision.rotWalls g (pointWalls ω x u) :=
      hω.smul β k _ hβ hQ g
    rw [hsmul] at ho
    change ((extendZero M e, (extendZero M U, Structured.Excision.rotBox g⁻¹ (0 : Fin n → ℝ))), o) ∈
      pointWalls ω x u j at ho
    have h0 : Structured.Excision.rotBox g⁻¹ (0 : Fin n → ℝ) = 0 := by
      funext d
      simp only [Structured.Excision.rotBox]
      split_ifs <;> simp [Canon.frameSMul]
    rw [h0] at ho
    exact key e U o ho
  -- on the orthant of a link the continuation is the map
  have hpoint : ∀ (e U : Fin M → ℝ) o,
      ((extendZero M e, (extendZero M U, (0 : Fin n → ℝ))), o) ∈ pointWalls ω x u j →
        cornerExtend c (k - (j : ℕ)) Φ e = linkRead k r o.1 := by
    intro e U o ho
    obtain ⟨rep, hrep, -⟩ := ((hω.isWalls_pointWalls hl hQ).domain j _ _).1 ⟨_, ho⟩
    obtain ⟨⟨rep', hrep'⟩, hmove⟩ := hω.shrink_pointWall hl hQ hX hc hs hrep
    obtain ⟨hsmall, hdiff⟩ := hmove _ _ ho
    have heq : extendZero M (shrinkVector c (k - (j : ℕ)) e) = fun q ↦
        if q < k - (j : ℕ) then cornerShrink c (extendZero M e q) else extendZero M e q := by
      funext q
      by_cases hq : q < M
      · simp [extendZero, shrinkVector, hq]
      · have : ¬ q < k - (j : ℕ) := by omega
        simp [extendZero, hq, this]
    obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ hrep' (Submodule.zero_mem _)
    have hd := hdiff _ _ hw
    rw [← heq] at hw
    have hzero : ((0 : Ambient n)) = (extendZero M (0 : Fin M → ℝ), (0 : Fin n → ℝ)) :=
      Prod.ext (funext fun q ↦ by simp [extendZero]) rfl
    have hΦe := (hread (shrinkVector c (k - (j : ℕ)) e) 0 _ (hzero ▸ hw)).1
    funext p
    have hΦp : Φ (shrinkVector c (k - (j : ℕ)) e) p = linkBack k (linkEmb (k + 1) k pt) p :=
      congrFun hΦe p
    have hdp := hd p
    show _ = linkBack k o.1 p
    by_cases hp : (p : ℕ) < k - (j : ℕ)
    · rw [if_pos hp] at hdp
      by_cases hlt : extendZero M e p < c / 2
      · have he := hsmall _ hp (hlt.trans (half_lt_self hc))
        rw [cornerExtend_apply_of_small hp (by rw [hΦp]; linarith), he]
      · have hnn : 0 ≤ extendZero M e p := hX.nonneg hrep hp
        rw [cornerShrink_of_le hc (by rw [abs_of_nonneg hnn]; linarith), abs_of_nonneg hnn] at hdp
        rw [cornerExtend_apply_of_large hc hp (by rw [abs_of_nonneg hnn]; linarith), if_pos hnn,
          hΦp]
        linarith
    · rw [if_neg hp] at hdp
      rw [cornerExtend_apply_of_le (not_lt.1 hp), hΦp]
      linarith
  intro e U o ho
  refine ⟨hpoint e U o ho, ?_⟩
  obtain ⟨rep, hrep, hspan⟩ := ((hω.isWalls_pointWalls hl hQ).domain j _ _).1 ⟨_, ho⟩
  obtain ⟨U', hU', hUU', -⟩ := (mem_span_vec_iff hu (hlinks x hx) hX hrep).1 hspan
  obtain rfl : U = U' := extendZero_injective M hUU'
  rw [← (hread e U o ho).2]
  set T := pointLink σ j M x
  have hself : ∀ {y : Fin M → ℝ}, (∀ q : Fin M, (q : ℕ) < k - (j : ℕ) → 0 ≤ y q) →
      fold (k - j) (extendZero M y) = extendZero M y := fun {y} hy ↦ funext fun q ↦ by
    simp only [fold, extendZero]
    split_ifs with h₁ h₂
    exacts [abs_of_nonneg (hy ⟨q, h₂⟩ h₁), abs_zero, rfl, rfl]
  have hpos : ∀ q : Fin M, (q : ℕ) < k - (j : ℕ) → 0 ≤ e q := fun q hq ↦ by
    simpa [extendZero] using hX.nonneg hrep hq
  have heT : e ∈ T := (mem_pointLink_iff hu).2 ⟨rep, by rw [hself hpos]; exact hrep⟩
  have hO := mem_span_tangentConeAt_orthant (d := k - (j : ℕ)) hpos
    (fun y hy s hsd ↦ mem_pointLink_of_fold_eq hu hy (funext fun q ↦ by
      by_cases hq : q < M
      · simp only [fold, extendZero, dif_pos hq]
        by_cases hqs : (⟨q, hq⟩ : Fin M) ∈ s
        · have hqd : q < k - (j : ℕ) := hsd _ hqs
          simp [hqs, hqd]
        · simp [hqs]
      · simp [fold, extendZero, hq]))
    (fun q hq h0 ↦ ?_) hU'
  · refine fderiv_eq_of_eventuallyEq (hsm.differentiable (by simp) e)
      (hΦ.differentiable (by simp) e) ((hpoint e U o ho).trans (hread e U o ho).1.symm)
      (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ ?_) hO
    obtain ⟨rep', hrep'⟩ := (mem_pointLink_iff hu).1 hy.1
    rw [hself hy.2] at hrep'
    obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ hrep' (Submodule.zero_mem _)
    have hzero : ((0 : Ambient n)) = (extendZero M (0 : Fin M → ℝ), (0 : Fin n → ℝ)) :=
      Prod.ext (funext fun q ↦ by simp [extendZero]) rfl
    rw [hpoint y 0 _ (hzero ▸ hw), (hread y 0 _ (hzero ▸ hw)).1]
  · obtain ⟨i, hji, hi⟩ := exists_radialCoord_eq (j := j) hq
    have hei : extendZero M e (radialCoord k i) = 0 := by
      rw [hi]; simpa [extendZero] using h0
    have hsl := (hs.1 i j hji _ rep hrep (by rw [hei]; exact hc)).slide
    filter_upwards [Ioo_mem_nhdsGT hc] with t ht
    have hupd : extendZero M (Function.update e q t) =
        Function.update (extendZero M e) (radialCoord k i) t := funext fun p ↦ by
      by_cases hp : p = radialCoord k i
      · subst hp
        rw [Function.update_self, hi]
        simp [extendZero]
      · rw [Function.update_of_ne hp]
        unfold extendZero
        split_ifs with hpM
        · exact Function.update_of_ne (fun h ↦ hp (hi ▸ congrArg Fin.val h)) _ _
        · rfl
    obtain ⟨rep', hrep'⟩ := hsl t ht.1.le ht.2
    refine (mem_pointLink_iff hu).2 ⟨rep', ?_⟩
    rw [hself fun p hp ↦ ?_, hupd]
    · exact hrep'
    · by_cases hpq : p = q
      · subst hpq
        simpa using ht.1.le
      · simpa [hpq] using hpos p hp

/-- **The offsets are one smooth family of maps.** -/
theorem IsIdentificationOn.exists_offsetMap (hF : IsLinkFamily X) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcol : ∀ x v u, IsLiftOver σ x v u → x.2 ∈ Q → ∀ (i : Fin k) (j : Fin (k + 1)),
      j ≤ i.castSucc → ∀ e rep, (e, rep) ∈ X.link (Fin.last k) u j →
        e (radialCoord k i) < c₀ → InCollar u i j c₀ e)
    (j : Fin (k + 1)) :
    ∃ ι : Point n a.len → (Fin M → ℝ) → (Fin r → ℝ), IsSmoothFamily (doubleOn σ Q) ι ∧
      ∀ x ∈ doubleOn σ Q, ι x = ι (foldOne x) ∧ IsPointOffset σ ω j hM hr x (ι x) := by
  classical
  obtain ⟨Ψ, hΨ, hΨP⟩ : ∃ Ψ, IsSmoothFamily (doubleOn σ Q) Ψ ∧
      ∀ x ∈ doubleOn σ Q, IsPointOffset σ ω j hM hr x (Ψ x) := by
    refine IsSmoothFamily.exists_of_local _ (fun x _ ↦ convex_isPointOffset) fun x₀ hx₀ ↦ ?_
    obtain ⟨v₀, u₀, hl₀⟩ := exists_isLiftOver hσ hx₀
    by_cases hne : ∃ e rep, (e, rep) ∈ X.link (Fin.last k) u₀ j
    · -- near a point with points in the link
      obtain ⟨e₀, rep₀, he₀⟩ := hne
      obtain ⟨pt₀, V₀, hw₀⟩ := hω.exists_pointWall hl₀ hx₀.1 he₀ (Submodule.zero_mem _)
      obtain ⟨β₀, hβ₀⟩ := hl₀.exists_mem_identifiedReps (ω := ω)
      obtain ⟨U, hU, hmemU, r₀, r₁, Θ, hΘ, hrep⟩ := (hω.regular j).2
        (((((collarMove k (fold 1 x₀.1.1), x₀.1.2), x₀.2), u₀), (e₀, (0 : Ambient n))),
          (linkEmb (k + 1) k pt₀, linkEmb (k + 1) k V₀))
        ⟨β₀, k, _, hβ₀, hx₀.1, rfl, rfl, hw₀⟩
      obtain ⟨β, hβ⟩ := hx₀.2
      obtain ⟨O, hO, hx₀O, cT, hcT, hT⟩ := hω.exists_translatedWidth
        (((hσ β).isBordismFamilyOfDim_classDouble hk.le).mem_box x₀ hβ)
      let z : Point n a.len → Point n a.len := fun x ↦
        ((collarMove k (fold 1 x.1.1), x.1.2), x.2)
      have hz : Continuous z := by
        refine (((continuous_push (wallCoord_injective k)).comp (continuous_pi fun p ↦ ?_)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd
        exact (continuous_apply (bulkCoord k p)).comp
          ((continuous_fst.comp continuous_fst).comp (continuous_foldOne (n := n)))
      let Φ : Point n a.len → (Fin M → ℝ) → (Fin r → ℝ) := fun x e ↦
        linkReadMap k r r₁ (Θ (z x) (padTo M r₀ e))
      let O' : Set (Point n a.len) := z ⁻¹' U ∩ timeParam ⁻¹' O
      have hΦ : IsSmoothFamily O' Φ :=
        ((hΘ.comp_param (g := z) hz.continuousOn fun x hx ↦ hx.1).comp
          (IsSmoothFamily.of_contDiff (padTo M r₀).contDiff)).comp_left _
      refine ⟨O', (hU.preimage hz).inter (hO.preimage continuous_timeParam), ⟨hmemU, hx₀O⟩,
        fun x ↦ cornerExtend (min c₀ cT) (k - (j : ℕ)) (Φ x),
        (hΦ.cornerExtend _ _).mono inter_subset_left, fun x ⟨⟨hxU, hxO⟩, hx⟩ ↦ ?_⟩
      obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hx
      have hs : HasSlides ω x u (min c₀ cT) :=
        ⟨fun i j' hji e rep he hec ↦
          have h := hcol x v u hl hx.1 i j' hji e rep he (hec.trans_le (min_le_left _ _))
          ⟨fun t ht htc ↦ h.slide t ht (htc.trans_le (min_le_left _ _)), h.corner⟩,
          fun i j' hji e U' pt V hw h0 t b ht htc ↦
            hT x v u hl hx.1 hxO i j' hji e U' pt V hw h0 t b ht (htc.trans_le (min_le_right _ _))⟩
      refine hω.isPointOffset_cornerExtend hk hX hσ hlinks hl hx.1 (lt_min hc₀ hcT) hs
        (hΦ.1 x ⟨hxU, hxO⟩) fun e U' o ho ↦ ?_
      obtain ⟨β', hβ'⟩ := hl.exists_mem_identifiedReps (ω := ω)
      obtain ⟨e', u', he', hu', ho'⟩ := hrep
        (((z x, u), (extendZero M e, (extendZero M U', (0 : Fin n → ℝ)))), o)
        ⟨β', k, _, hβ', hx.1, rfl, rfl, ho⟩ hxU rfl
      obtain rfl : e' = padTo M r₀ e := funext fun q ↦ by
        rw [padTo_apply, show extendZero M e = extendZero r₀ e' from he']
        simp [extendZero]
      obtain rfl : u' = padTo M r₀ U' := funext fun q ↦ by
        rw [padTo_apply, show extendZero M U' = extendZero r₀ u' from hu']
        simp [extendZero]
      simp only [Prod.ext_iff] at ho'
      rw [ho'.1, ho'.2]
      refine ⟨linkReadMap_apply _, ?_⟩
      have hd : HasFDerivAt (Φ x) ((linkReadMap k r r₁).comp
          ((fderiv ℝ (Θ (z x)) (padTo M r₀ e)).comp (padTo M r₀))) e :=
        (linkReadMap k r r₁).hasFDerivAt.comp e
          (((hΘ.1 _ hxU).differentiable (by simp) _).hasFDerivAt.comp e
            (padTo M r₀).hasFDerivAt)
      rw [hd.fderiv, ← linkReadMap_apply]
      rfl
    · -- near a point with none
      push Not at hne
      obtain ⟨W, hW, hWO, hu₀⟩ := mem_nhds_iff.1 (eventually_link_eq_empty hF hne)
      have hev := hl₀.eventually hk hσ (Q := Q)
        (W := (univ : Set (Excision.ConfigValue (pointShape n k))) ×ˢ W)
        (prod_mem_nhds univ_mem (hWO.mem_nhds hu₀))
      obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.1 hev
      refine ⟨O, hO, hxO, fun _ _ ↦ 0, IsSmoothFamily.of_contDiff contDiff_const,
        fun x ⟨hxO, hx⟩ ↦
          ⟨contDiff_const, fun i _ e ↦ (map_zero _).symm, fun v u hl e U o ho ↦ ?_⟩⟩
      obtain ⟨v', u', hl', -, hu'⟩ := hOsub ⟨hxO, hx⟩
      obtain ⟨g, -, rfl⟩ := hl'.exists_smul_eq hk hσ hl
      obtain ⟨rep, hrep, -⟩ := ((hω.isWalls_pointWalls hl hx.1).domain j _ _).1 ⟨_, ho⟩
      have hmem := X.mem_link_smul _ (g • u') j g⁻¹ _ rep hrep
      exact (hW (show g⁻¹ • (g • u') ∈ W by rwa [inv_smul_smul]) _ _ hmem).elim
  have hfold : MapsTo foldOne (doubleOn σ Q) (doubleOn σ Q) := fun x hx ↦ by
    obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hx
    exact (isLiftOver_foldOne.2 hl).mem_doubleOn hk hσ hx.1
  refine ⟨fun x ↦ Ψ (foldOne x), hΨ.comp_param continuous_foldOne.continuousOn hfold,
    fun x hx ↦ ⟨by simp only [foldOne_foldOne], ?_⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := hΨP _ (hfold hx)
  refine ⟨h₁, h₂, fun v u hl e U o ho ↦ h₃ v u (isLiftOver_foldOne.2 hl) e U o ?_⟩
  rwa [pointWalls_foldOne]

end CobordismSingularities.Collar
