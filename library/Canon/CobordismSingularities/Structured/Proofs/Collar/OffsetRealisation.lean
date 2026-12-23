import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetBands
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetRegular

/-!
# Offsets give identifications

Offsets of the doubles of the links with lifts, over all parameters, give an identification: its
walls are those read from the points next to the deepest stratum, and over the double of each
part their offsets are the images of the offsets, which form families of compact manifolds, with
the combinations of the frames and the vectors of the walls as tangent pairs.

## Main results

* `CobordismSingularities.Collar.IsFamilyOver.restrict`: families over an open piece.
* `CobordismSingularities.Collar.IsOffsetData.offsetPairs_eq`: the offsets are the images.
* `CobordismSingularities.Collar.IsOffsetData.isIdentification`: offsets give identifications.
-/

open Set Filter Canon Canon.Bordism
open CobordismSingularities.Excision (placePoint fold)
open CobordismSingularities.Structured.Excision (ConfigShape IsLinkData boxComb boxCombₗ)
open CobordismSingularities.StrataSmoothing (radialIndex exists_radialCoord_eq radialCoord_lt)
open HigherBord (extendZero extendZero_injective)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-- **A family over an open piece.** A family of manifolds over a family restricts to the part
over a subset that is open in it. -/
theorem IsFamilyOver.restrict {n l d e r : ℕ} {M M' : Set (Point n l)}
    {R : Set (Point n l × (Fin r → ℝ))} (h : IsFamilyOver d e M R) (hsub : M' ⊆ M)
    (hopen : ∀ x ∈ M', ∀ᶠ y in 𝓝 x, y ∈ M → y ∈ M') :
    IsFamilyOver d e M' (R ∩ Prod.fst ⁻¹' M') where
  mem _ hx := hx.2
  chart := by
    obtain ⟨N, hN, hfam⟩ := h.chart
    refine ⟨N, fun w hw ↦ hN w (hsub hw), IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_⟩
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 (hopen _ hq.2)
    refine ⟨totalChart N R, (fun q ↦ inclPoint N (q.1.1, q.2)) ⁻¹' O, hfam, hq.1,
      hOo.preimage ((continuous_inclPoint N).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)), hqO, fun q' hq' ↦
      ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', hO _ hq' (h.mem _ h')⟩⟩⟩
  lift x hx v hv := by
    obtain ⟨y, hy, hyv⟩ := h.lift x hx.1 v
      (Submodule.span_mono (tangentConeAt_mono
        (show fibre M' x.1.2 ⊆ fibre M x.1.2 from fun _ he ↦ hsub he)) hv)
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hopen _ hx.2)
    have hnhds : (fun b : Ambient n × (Fin r → ℝ) ↦ ((b.1, x.1.2) : Point n l)) ⁻¹' O ∈
        𝓝 (x.1.1, x.2) :=
      (hOo.preimage (by fun_prop)).mem_nhds hxO
    refine ⟨y, Submodule.span_mono ?_ hy, hyv⟩
    rw [← tangentConeAt_inter_nhds (s := fibreOver R x.1.2) hnhds]
    exact tangentConeAt_mono fun b hb ↦ ⟨hb.1, hO _ hb.2 (h.mem _ hb.1)⟩
  isClosed x hx hxM := ⟨h.isClosed x (closure_mono inter_subset_left hx) (hsub hxM), hxM⟩
  bounded := h.bounded.subset (image_mono inter_subset_left)

/-- A change of sign of a folded coordinate is not seen. -/
theorem fold_update_neg {c R : ℕ} (y : Fin R → ℝ) {p : Fin R} (hp : (p : ℕ) < c) :
    fold c (extendZero R (Function.update y p (-y p))) = fold c (extendZero R y) := by
  rw [fold_extendZero, fold_extendZero]
  congr 1
  funext q
  by_cases hq : q = p
  · subst hq
    simp [hp]
  · simp [hq]

variable {n k m M N r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ)}
  {h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
  {hM : k ≤ M} {hr : k ≤ r}

/-- The double of a part is open in the doubles. -/
theorem eventually_mem_classDouble {β : Fin m} {x : Point n a.len}
    (hx : x ∈ classDouble σ β k) :
    ∀ᶠ y in 𝓝 x, y ∈ doubleOn σ univ → y ∈ classDouble σ β k := by
  filter_upwards [(Excision.continuous_placePoint k).continuousAt.eventually
    ((σ.family.isOpenPullback_part β) _ hx).2] with y hy hyd
  simp only [Canon.TopologicalSimplex.map_id] at hy
  obtain ⟨-, β', hβ'⟩ := hyd
  exact hy.2 (σ.family.mem_total_of_mem_part hβ')

namespace IsOffsetData

variable (hι : IsOffsetData σ univ ι h hM hr)
include hι

section Signs

variable {x : Point n a.len} {u : X.Frame (Fin.last k).succ} (hx : x ∈ doubleOn σ univ)
  (hu : pointClasses σ x = {Quotient.mk _ u}) {j : Fin (k + 1)} {e : Fin M → ℝ}
  (he : e ∈ pointLink σ j M x)

include hx hu he

/-- A vector with the folded offset of a point of the double is an offset. -/
theorem exists_eq_of_fold_eq {y : Fin r → ℝ}
    (hy : Excision.fold (k - (j : ℕ)) (extendZero r y) =
      Excision.fold (k - (j : ℕ)) (extendZero r (ι j x e))) :
    ∃ e' ∈ pointLink σ j M x, ι j x e' = y := by
  refine induction_sign (P := fun y ↦ ∃ e' ∈ pointLink σ j M x, ι j x e' = y) ?_
    ⟨e, he, rfl⟩ hy
  rintro _ ⟨e', he', rfl⟩ p hp
  obtain ⟨i, hji, hi⟩ := exists_radialCoord_eq hp
  refine ⟨_, flip_mem_pointLink hu hM hji he', ((hι.flip i j hji x hx e' he').1).trans ?_⟩
  rw [linkStrataCoords_flip, show radialIndex hr i = p from Fin.ext hi]

/-- Every point of the double has one in the orthant with the same folded offset. -/
theorem exists_nonneg :
    ∃ e₀ ∈ pointLink σ j M x, (∀ i : Fin k, j ≤ i.castSucc →
        0 ≤ (linkStrataCoords hM).radial i e₀) ∧
      extendZero r (ι j x e₀) = Excision.fold (k - (j : ℕ)) (extendZero r (ι j x e)) := by
  let e₀ : Fin M → ℝ := fun p ↦ if (p : ℕ) < k - j then |e p| else e p
  have hfold : Excision.fold (k - (j : ℕ)) (extendZero M e₀) =
      Excision.fold (k - (j : ℕ)) (extendZero M e) := by
    rw [fold_extendZero, fold_extendZero]
    congr 1
    funext p
    simp only [e₀]
    split_ifs <;> simp
  obtain ⟨he₀, hι₀⟩ := induction_sign (P := fun y ↦ y ∈ pointLink σ j M x ∧
      Excision.fold (k - (j : ℕ)) (extendZero r (ι j x y)) =
        Excision.fold (k - (j : ℕ)) (extendZero r (ι j x e)))
    (fun y ⟨hy, hyι⟩ p hp ↦ by
      obtain ⟨i, hji, hi⟩ := exists_radialCoord_eq hp
      obtain rfl : radialIndex hM i = p := Fin.ext hi
      rw [← linkStrataCoords_flip hM i y]
      refine ⟨flip_mem_pointLink hu hM hji hy, ?_⟩
      rw [(hι.flip i j hji x hx y hy).1, linkStrataCoords_flip,
        fold_update_neg (p := radialIndex hr i) _ (radialCoord_lt hji), hyι])
    ⟨he, rfl⟩ hfold
  have hpos : ∀ i : Fin k, j ≤ i.castSucc → 0 ≤ (linkStrataCoords hM).radial i e₀ := by
    intro i hji
    rw [StrataSmoothing.standardCoords_radial]
    simp only [e₀]
    rw [if_pos (show ((radialIndex hM i : Fin M) : ℕ) < k - j from radialCoord_lt hji)]
    exact abs_nonneg _
  refine ⟨e₀, he₀, hpos, ?_⟩
  rw [← hι₀]
  funext p
  simp only [Excision.fold]
  split_ifs with hp
  · obtain ⟨i, hji, rfl⟩ := exists_radialCoord_eq hp
    rw [StrataSmoothing.extendZero_radialCoord hr]
    have := hι.sign i j hji x hx e₀ he₀ (hpos i hji)
    rw [StrataSmoothing.standardCoords_radial] at this
    exact (abs_of_nonneg this).symm
  · rfl

end Signs

variable (hk : k < n) (hX : IsLinkData X) (hσ : IsClassConfig σ)
include hk hX hσ

/-- **The offsets are the images** over the double of a part. -/
theorem offsetPairs_eq (β : Fin m) (j : Fin (k + 1)) :
    offsetPairs σ (offsetWalls σ ι h) β j r =
      offsetImages σ univ ι j ∩ Prod.fst ⁻¹' classDouble σ β k := by
  ext ⟨p, y⟩
  have hmove : k + 1 - k = 1 := by omega
  constructor
  · rintro ⟨hp, z, hz, hz₁, e', hw⟩
    obtain ⟨hzm, hzw⟩ := mem_identifiedReps_iff.1 hz
    obtain ⟨x, v, hS, hc, hx⟩ := (hσ β).exists_lift_of_movedLift hk hzm
    obtain ⟨v', u', hS', hc'⟩ := (hσ β).exists_mem_liftStrata hp
    rw [hmove] at hS'
    obtain rfl : x = foldOne p := hσ.fst_eq_of_move_eq hk hS hS' (hx.symm.trans hz₁)
    rw [hzw, hx] at hw
    dsimp only at hS hw
    rw [mem_offsetWalls_iff hk hX hσ hι hS hc] at hw
    obtain ⟨_, e₀, U, ⟨rep, hrep, hspan⟩, -, hU, hval⟩ := hw
    obtain ⟨he₀, -⟩ := wall_data hk hX hσ hι hS hc hrep hspan hU
    obtain ⟨hx₀, -, hu₀⟩ := point_mem hk hσ hS hc
    have hpt : Excision.fold (k - (j : ℕ)) (extendZero r y) = extendZero r (ι j (foldOne p) e₀) :=
      linkEmb_injective k.le_succ (congrArg Prod.fst hval :)
    obtain ⟨e, he, rfl⟩ := exists_eq_of_fold_eq hι hx₀ hu₀ he₀ (y := y) (by
      show Excision.fold (k - (j : ℕ)) (extendZero r y) =
        Excision.fold (k - (j : ℕ)) (extendZero r (ι j (foldOne p) e₀))
      rw [← hpt]
      funext q
      simp only [Excision.fold]
      split_ifs <;> simp)
    have hu : pointClasses σ p = pointClasses σ (foldOne p) := by
      rw [hu₀, hσ.pointClasses_eq hk hS hc]
    have hmem : e ∈ pointLink σ j M p := by
      obtain ⟨b, hb, he⟩ := he
      exact ⟨b, hu ▸ hb, he⟩
    have hpd : p ∈ doubleOn σ univ := ⟨trivial, β, hp⟩
    exact ⟨⟨hpd, e, hmem, (hι.fold j p hpd e hmem).symm⟩, hp⟩
  · rintro ⟨⟨hpd, e, he, hy⟩, hp⟩
    obtain rfl : y = ι j p e := hy
    obtain ⟨v, u, hS, hc⟩ := (hσ β).exists_mem_liftStrata hp
    rw [hmove] at hS
    change (foldOne p, (v, u)) ∈ liftStrata σ β at hS
    obtain ⟨hx, -, hu⟩ := point_mem hk hσ hS hc
    have he' : e ∈ pointLink σ j M (foldOne p) := by
      obtain ⟨b, hb, he⟩ := he
      exact ⟨b, by rwa [hu, ← hσ.pointClasses_eq hk hS hc], he⟩
    obtain ⟨e₀, he₀, hpos, hval⟩ := exists_nonneg hι hx hu he'
    obtain ⟨rep, hrep⟩ := exists_link_of_nonneg hu hM he₀ hpos
    refine ⟨hp, _, mem_image_of_mem _ (⟨_, hS, hc, rfl, rfl⟩ :
      (((collarMove k (foldOne p).1.1, (foldOne p).1.2), (foldOne p).2),
        (moveFrame k v.2, u)) ∈ movedLift σ β k), rfl, extendZero M e₀, ?_⟩
    show _ ∈ offsetWalls σ ι h _ u j
    rw [mem_offsetWalls_iff hk hX hσ hι hS hc]
    refine ⟨j.isLt, e₀, 0, ⟨rep, hrep, Submodule.zero_mem _⟩, rfl,
      (StrataSmoothing.extendZero_zero_vector M).symm, Prod.ext ?_ ?_⟩
    · show linkEmb (k + 1) k (Excision.fold (k - (j : ℕ)) (extendZero r (ι j p e))) =
        linkLift k r (ι j (foldOne p) e₀)
      rw [linkLift_apply, hval, hι.fold j p hpd e he]
    · show (0 : ℕ → ℝ) = linkLift k r (fderiv ℝ (ι j (foldOne p)) e₀ 0 + h j (_, _)
        (projLinear n N (boxCombₗ (k + 1) v.2 0)))
      simp only [map_zero, add_zero]

/-- Over the double of a part the images form a family. -/
theorem isFamilyOver_offsetPairs (β : Fin m) (j : Fin (k + 1)) :
    IsFamilyOver (n - k) (k - j) (classDouble σ β k)
      (offsetPairs σ (offsetWalls σ ι h) β j r) := by
  rw [offsetPairs_eq hι hk hX hσ]
  exact (isFamilyOverOn_univ_iff.1 (hι.family j)).restrict (fun x hx ↦ ⟨trivial, β, hx⟩)
    fun x hx ↦ eventually_mem_classDouble hx

/-- The combinations of a frame with the vectors of the walls are tangent pairs. -/
theorem mem_overTangent_offsetPairs {β : Fin m} {j : Fin (k + 1)}
    {x : Point n a.len × (Fin r → ℝ)}
    {v : Excision.ConfigValue (pointShape n k)} {u : X.Frame (Fin.last k).succ}
    (hS : (x.1, (v, u)) ∈ liftStrata σ β) (hc : Excision.codim v = k) {e V : ℕ → ℝ}
    {W : Ambient n}
    (hw : ((e, W), (linkEmb (k + 1) k (extendZero r x.2), V)) ∈
      offsetWalls σ ι h ((collarMove k x.1.1.1, x.1.1.2), x.1.2) u j) :
    (boxComb (k + 1) v.2 W.2, fun q : Fin r ↦ linkBack k V q) ∈
      overTangent (offsetPairs σ (offsetWalls σ ι h) β j r) x := by
  obtain ⟨hx, -, -⟩ := point_mem hk hσ hS hc
  rw [mem_offsetWalls_iff hk hX hσ hι hS hc] at hw
  obtain ⟨_, e₀, U, ⟨rep, hrep, hspan⟩, -, hU, hval⟩ := hw
  obtain ⟨he₀, hUt, -⟩ := wall_data hk hX hσ hι hS hc hrep hspan hU
  have hpt : x.2 = ι j x.1 e₀ := linkLift_injective k r (congrArg Prod.fst hval :)
  have hV : V = linkLift k r (fderiv ℝ (ι j x.1) e₀ U + h j (x.1, ι j x.1 e₀)
    (projLinear n N (boxComb (k + 1) v.2 W.2))) := congrArg Prod.snd hval
  have hback : ∀ D : Fin r → ℝ, (fun q : Fin r ↦ linkBack k (linkLift k r D) q) = D :=
    fun D ↦ funext fun q ↦ by
      show linkEmb (k + 1) k (extendZero r D) (linkCoord (k + 1) k q) = _
      rw [linkEmb_apply_linkCoord k.le_succ]
      simp [extendZero]
  rw [hV, hback, offsetPairs_eq hι hk hX hσ]
  set R := offsetImages σ univ ι j
  have hxR : x ∈ R := ⟨hx, e₀, he₀, hpt⟩
  have hbox : boxComb (k + 1) v.2 W.2 ∈ verticalTangent (doubleOn σ univ) x.1 := by
    refine Submodule.span_mono (tangentConeAt_mono fun y hy ↦
      (⟨trivial, β, hy⟩ : (y, x.1.2) ∈ doubleOn σ univ)) ?_
    refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_
    unfold Structured.Excision.boxFrame
    split_ifs
    · exact (((hσ β).frame_mem_liftStrata hk.le hS hc).2 _).1
    · exact (((hσ β).frame_mem_liftStrata hk.le hS hc).2 _).1
    · exact Submodule.zero_mem _
  have hlift := hι.lift j x hxR _ hbox
  have hd := ((hι.smooth j).1 x.1 hx).differentiable (by simp) e₀
  have hvert : ((0 : Ambient n), fderiv ℝ (ι j x.1) e₀ U) ∈ overTangent R x := by
    let T : Set (Fin r → ℝ) := {y | (x.1.1, y) ∈ fibreOver R x.1.2}
    have h₁ : fderiv ℝ (ι j x.1) e₀ U ∈
        Submodule.span ℝ (tangentConeAt ℝ T (ι j x.1 e₀)) := by
      have hle : Submodule.span ℝ (tangentConeAt ℝ (pointLink σ j M x.1) e₀) ≤
          (Submodule.span ℝ (tangentConeAt ℝ T (ι j x.1 e₀))).comap
            (fderiv ℝ (ι j x.1) e₀).toLinearMap := by
        refine Submodule.span_le.2 fun w hw ↦ Submodule.subset_span (tangentConeAt_mono ?_
          ((hd.hasFDerivAt.hasFDerivWithinAt).mapsTo_tangent_cone hw))
        rintro _ ⟨e', he', rfl⟩
        exact ⟨hx, e', he', rfl⟩
      exact hle hUt
    have hle : Submodule.span ℝ (tangentConeAt ℝ T (ι j x.1 e₀)) ≤
        (overTangent R x).comap (LinearMap.inr ℝ (Ambient n) (Fin r → ℝ)) := by
      refine Submodule.span_le.2 fun w hw ↦ Submodule.subset_span ?_
      have := mapsTo_tangentConeAt_add
        (ContinuousLinearMap.inr ℝ (Ambient n) (Fin r → ℝ))
        ((x.1.1, 0) : Ambient n × (Fin r → ℝ)) (T := fibreOver R x.1.2)
        (fun y hy ↦ by simpa [T] using hy) (ι j x.1 e₀) hw
      simpa [← hpt] using this
    exact hle h₁
  have hsum : (boxComb (k + 1) v.2 W.2, fderiv ℝ (ι j x.1) e₀ U +
      h j (x.1, ι j x.1 e₀) (projLinear n N (boxComb (k + 1) v.2 W.2))) ∈ overTangent R x := by
    rw [← hpt]
    simpa using Submodule.add_mem _ hvert hlift
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (eventually_mem_classDouble
    ((hσ β).mem_classDouble_of_mem_liftStrata hk.le hS hc).1)
  have hnhds : (fun b : Ambient n × (Fin r → ℝ) ↦ ((b.1, x.1.2) : Point n a.len)) ⁻¹' O ∈
      𝓝 (x.1.1, x.2) :=
    (hOo.preimage (by fun_prop)).mem_nhds hxO
  refine Submodule.span_mono ?_ hsum
  rw [← tangentConeAt_inter_nhds (s := fibreOver R x.1.2) hnhds]
  exact tangentConeAt_mono fun b hb ↦ ⟨hb.1, hO _ hb.2 hb.1.1⟩

/-- **Offsets give identifications.** -/
theorem isIdentification [T2Space (X.Frame (Fin.last k).succ)]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
      (X.Frame (Fin.last k).succ)] (hB : HasBandedLinks X) :
    IsIdentification σ (offsetWalls σ ι h) where
  smul β c z hz g := by
    obtain ⟨x, v, hS, hc, hx⟩ := (hσ β).exists_lift_of_movedLift hk hz
    rw [hx]
    exact offsetWalls_smul hk hX hσ hι hS hc g
  walls β c z hz := by
    obtain ⟨hzm, hzw⟩ := mem_identifiedReps_iff.1 hz
    obtain ⟨x, v, hS, hc, hx⟩ := (hσ β).exists_lift_of_movedLift hk hzm
    rw [hx] at hzw
    exact isWalls_offsetWalls hk hX hσ hι hS hc rfl hzw
  support β c z hz j w hw p hp := by
    obtain ⟨hzm, hzw⟩ := mem_identifiedReps_iff.1 hz
    obtain ⟨x, v, hS, hc, hx⟩ := (hσ β).exists_lift_of_movedLift hk hzm
    rw [hzw, hx] at hw
    exact support_offsetWalls hk hX hσ hι hS hc hw hp
  nonneg β c z hz j w hw := by
    obtain ⟨hzm, hzw⟩ := mem_identifiedReps_iff.1 hz
    obtain ⟨x, v, hS, hc, hx⟩ := (hσ β).exists_lift_of_movedLift hk hzm
    rw [hzw, hx] at hw
    exact (nonneg_and_corner_offsetWalls hk hX hσ hι hS hc hw).1
  corner β c z hz i j hji w hw := by
    obtain ⟨hzm, hzw⟩ := mem_identifiedReps_iff.1 hz
    obtain ⟨x, v, hS, hc, hx⟩ := (hσ β).exists_lift_of_movedLift hk hzm
    rw [hzw, hx] at hw
    exact (nonneg_and_corner_offsetWalls hk hX hσ hι hS hc hw).2 i hji
  radial β z hz j e pt V b hb hw := by
    obtain ⟨⟨zS, hS, hc, h₁, h₂⟩, hzw⟩ := mem_identifiedReps_iff.1 hz
    rw [hzw, show z.2.frame = zS.2.2 from congrArg Prod.snd h₂,
      show z.1 = _ from h₁] at hw
    exact radial_offsetWalls hk hX hσ hι hS hc hb hw
  const q₀ hq := const_offsetWalls hk hX hσ hι hq
  regular j := isRegularWalls_offsetWalls hk hX hσ hι j
  translated i q₀ hq := by
    obtain ⟨O, hO, hqO, c, hc₀, hwidth⟩ := exists_bandWidth hk hσ hι hq
    refine ⟨O, hO, hqO, c, hc₀, fun β c' z hz hzO ↦ ?_⟩
    obtain ⟨hzm, hzw⟩ := mem_identifiedReps_iff.1 hz
    obtain ⟨x, v, hS, hc, hx⟩ := (hσ β).exists_lift_of_movedLift hk hzm
    rw [hx] at hzw hzO
    exact isTranslated_offsetWalls hk hX hσ hι hS hc
      (hwidth x ((hσ β).mem_doubleOn hk hS hc).1 hzO) i hzw
  nested β c z hz i e rep hrep j w hw p hp := by
    obtain ⟨hzm, hzw⟩ := mem_identifiedReps_iff.1 hz
    obtain ⟨x, v, hS, hc, hx⟩ := (hσ β).exists_lift_of_movedLift hk hzm
    rw [hzw, hx] at hw
    exact nested_offsetWalls hk hX hσ hι hS hc hB hrep hw hp
  family β j := by
    refine ⟨r, fun z hz w hw p hp ↦ ?_, isFamilyOver_offsetPairs hι hk hX hσ β j,
      fun x _ v u hS hc e U V hw ↦ mem_overTangent_offsetPairs hι hk hX hσ hS hc hw⟩
    obtain ⟨hzm, hzw⟩ := mem_identifiedReps_iff.1 hz
    obtain ⟨x, v, hS, hc, hx⟩ := (hσ β).exists_lift_of_movedLift hk hzm
    rw [hzw, hx] at hw
    rw [mem_offsetWalls_iff hk hX hσ hι hS hc] at hw
    obtain ⟨_, e, U, -, -, -, hval⟩ := hw
    rw [hval]
    simp only [offsetValue, linkLift_apply, linkEmb_apply_linkCoord k.le_succ]
    simp [extendZero, hp.not_gt]

end IsOffsetData

end CobordismSingularities.Collar
