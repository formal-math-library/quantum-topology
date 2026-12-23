import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Frames
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedValues
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkFamily

/-!
# Continuity of the values given by an identification

Near a moved point the identified representatives can be chosen near a given one, as the classes
vary continuously and their projection is open.  Near an offset the point of the link with this
offset is near the given point, as the links near a frame lie in a compact set and offsets
determine points, so its representative and the vectors over the offset can be chosen near the
given ones.  So the values and the recorded classes are continuous.

## Main results

* `CobordismSingularities.Collar.IsClassConfigPart.eventually_exists_smul_mem`: representatives.
* `CobordismSingularities.Collar.IsIdentification.eventually_offset_mem`: points of links.
* `CobordismSingularities.Collar.IsIdentification.eventually_exists_over`: products.
* `CobordismSingularities.Collar.IsIdentifiedValue.continuous_value`: the values are continuous.
-/

open Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (IsStandIn coordPart fold placePoint continuous_placePoint
  collarCoords)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep StratumValue
  TopDatum Walls IsWalls IsLinkData IsLinkFamily IsOver IsCollarRep productSet mkValue foldedPoint
  boxComb boxFrame compWalls codim productSet_smul value_eq_of_mem_productSet)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-- The point of the collar below a point moves continuously. -/
theorem continuous_collarPointBelow {n l : ℕ} (k : ℕ) :
    Continuous (Excision.collarPoint (n := n) (l := l) k) := by
  refine ((continuous_pi fun q ↦ ?_).prodMk (by fun_prop)).prodMk continuous_snd
  by_cases h : q ∈ collarCoords k
  · simp only [indicator_of_mem h, fold, coordPart]
    split_ifs <;> fun_prop
  · simp only [indicator_of_notMem h]
    exact continuous_const

/-- Combinations of box vectors are continuous in the vectors and the components. -/
theorem continuous_boxComb {n c : ℕ} :
    Continuous fun q : (Fin n → Ambient n) × (Fin n → ℝ) ↦ boxComb c q.1 q.2 := by
  refine continuous_finsetSum _ fun d _ ↦ ((continuous_apply d).comp continuous_snd).smul ?_
  simp only [boxFrame]
  split_ifs
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp continuous_fst
  · exact continuous_const

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n} {β : Fin m} {c : ℕ}
  {w : Point n a.len × StratumRep X (Fin.last k).succ}

/-- **Representatives near a given one.** Over the points near a moved point some representative
is near the given one. -/
theorem IsClassConfigPart.eventually_exists_smul_mem (hk : k < n) (hσ : IsClassConfig σ)
    (hw : w ∈ identifiedReps σ ω β c) {V : Set (StratumRep X (Fin.last k).succ)} (hV : V ∈ 𝓝 w.2) :
    ∀ᶠ z in 𝓝 w.1, ∀ β', ∀ w' ∈ identifiedReps σ ω β' c, w'.1 = z →
      ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ, g • w'.2 ∈ V := by
  have : ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
      (X.Frame (Fin.last k).succ) :=
    inferInstanceAs (ContinuousConstSMul
      (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) (X.Frame (Fin.last k).succ))
  obtain ⟨zS, hS, hs, hc, h₁, h₂, h₃⟩ := (hσ β).exists_mem_of_identifiedReps hk hw
  have hcn : c ≤ n := by rcases eq_or_eq_of_mem_identifiedReps hw with rfl | rfl <;> omega
  obtain ⟨hd, hv⟩ := (hσ β).exists_place_of_mem_liftStrata hcn hS hc
  let Ψ : Point n a.len → Point n a.len := fun z ↦
    placePoint c ((collarBack k z.1.1, z.1.2), z.2)
  have hΨc : Continuous Ψ := (continuous_placePoint c).comp
    ((((continuous_moveCoord (bulkCoord_injective k) _).comp
      (continuous_fst.comp continuous_fst)).prodMk (by fun_prop)).prodMk continuous_snd)
  have hΨ : ∀ (z : Point n a.len) (y : Point n a.len),
      (∀ p ∉ stratumCoords (k + 1) k, y.1.1 p = 0) →
        z = ((collarMove k y.1.1, y.1.2), y.2) → Ψ z = placePoint c y := by
    rintro z y hy rfl
    show placePoint c ((collarBack k (collarMove k y.1.1), y.1.2), y.2) = _
    rw [collarBack_collarMove hy]
  obtain ⟨N, hN, hNV⟩ := (mem_nhds_induced _ w.2 V).1 hV
  let φ : Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ →
      X.Frame (Fin.last k).succ × (Fin n → Ambient n) :=
    fun x ↦ (x.2, moveFrame k x.1.2)
  have hφ : Continuous φ :=
    continuous_snd.prodMk (continuous_moveFrame.comp (continuous_snd.comp continuous_fst))
  have hW : φ ⁻¹' N ∈ 𝓝 zS.2 := hφ.continuousAt.preimage_mem_nhds (by
    show N ∈ 𝓝 (zS.2.2, moveFrame k zS.2.1.2)
    rw [← h₂, ← h₃]
    exact hN)
  have hcl := (σ.str : TangentField
    (classType (pointShape n k) (X.Frame (Fin.last k).succ)) σ.family.total).continuous_value
  have himg : (fun x ↦ classMk x.1 x.2) '' (φ ⁻¹' N) ∈
      𝓝 (value σ ⟨placePoint c zS.1, σ.family.mem_total_of_mem_part hd⟩) := by
    rw [hv]
    exact isOpenQuotientMap_classMk.isOpenMap.image_mem_nhds hW
  obtain ⟨N', hN', hsub⟩ :=
    (mem_nhds_induced Subtype.val _ _).1 (hcl.continuousAt.preimage_mem_nhds himg)
  filter_upwards [hΨc.continuousAt.preimage_mem_nhds (x := w.1)
    (t := N') (by rw [hΨ w.1 zS.1 hs.1 h₁]; exact hN')] with z hz
  intro β' w' hw' he
  obtain ⟨zS', hS', hs', hc', h₁', h₂', h₃'⟩ := (hσ β').exists_mem_of_identifiedReps hk hw'
  obtain ⟨hd', hv'⟩ := (hσ β').exists_place_of_mem_liftStrata hcn hS' hc'
  obtain ⟨⟨v'', u''⟩, hmem, heq⟩ := hsub (show (⟨placePoint c zS'.1,
      σ.family.mem_total_of_mem_part hd'⟩ : σ.family.total) ∈ Subtype.val ⁻¹' N' by
    show placePoint c zS'.1 ∈ N'
    rw [← hΨ z zS'.1 hs'.1 (he.symm.trans h₁')]
    exact hz)
  obtain ⟨g, hg, hgu⟩ : ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ,
      pointRotate g zS'.2.1 = v'' ∧ g • zS'.2.2 = u'' :=
    classMk_eq_classMk_iff.1 (hv'.symm.trans heq.symm)
  refine ⟨g, hNV ?_⟩
  show (g • w'.2.frame, Structured.Excision.padSMul g w'.2.vec) ∈ N
  rw [h₂', h₃', ← moveFrame_pointRotate, hg, hgu]
  exact hmem

variable {j : Fin (k + 1)} {e pt : ℕ → ℝ}
  {r : StratumRep X (j.castLE (Nat.le_succ _))}

/-- **Points of links near a given one.** Near an offset the point of the link with this offset is
near the given point. -/
theorem IsIdentification.eventually_offset_mem (hω : IsIdentification σ ω) (hL : IsLinkFamily X)
    (hw : w ∈ identifiedReps σ ω β k) (h₀ : ((e, 0), (pt, 0)) ∈ w.2.walls j)
    {O : Set (ℕ → ℝ)} (hO : O ∈ 𝓝 e) :
    ∀ᶠ x : (Point n a.len × X.Frame (Fin.last k).succ) × (ℕ → ℝ) in 𝓝 ((w.1, w.2.frame), pt),
      ∀ β', ∀ w' ∈ identifiedReps σ ω β' k, w'.1 = x.1.1 → w'.2.frame = x.1.2 →
        ∀ e', ((e', 0), (x.2, 0)) ∈ w'.2.walls j → e' ∈ O := by
  obtain ⟨U, hUo, hfU, C, hC, hlink⟩ := hL.compact (Fin.last k) w.2.frame
  obtain ⟨G, hGc, hGe⟩ := (hω.regular j).1
  have hwalls := hω.walls β k w hw
  let P : (Point n a.len × X.Frame (Fin.last k).succ) × (ℕ → ℝ) → (ℕ → ℝ) → Prop := fun x e' ↦
    ∀ β', ∀ w' ∈ identifiedReps σ ω β' k, w'.1 = x.1.1 → w'.2.frame = x.1.2 →
      ((e', 0), (x.2, 0)) ∈ w'.2.walls j → e' ∈ O
  suffices h : ∀ᶠ x in 𝓝 ((w.1, w.2.frame), pt), ∀ e' ∈ C, P x e' by
    have hU : ∀ᶠ x : (Point n a.len × X.Frame (Fin.last k).succ) × (ℕ → ℝ) in
        𝓝 ((w.1, w.2.frame), pt), x.1.2 ∈ U :=
      (continuous_snd.comp continuous_fst).continuousAt (hUo.mem_nhds hfU)
    filter_upwards [h, hU] with x hx hxU β' w' hw' h₁ h₂ e' he'
    obtain ⟨r', hr', -⟩ := ((hω.walls β' k w' hw').domain j e' 0).1 ⟨_, he'⟩
    exact hx e' (hlink x.1.2 hxU j _ (h₂ ▸ hr')) β' w' hw' h₁ h₂ he'
  refine hC.eventually_forall_of_forall_eventually fun e' _ ↦ ?_
  by_cases hint : e' ∈ interior O
  · filter_upwards [continuous_snd.continuousAt (isOpen_interior.mem_nhds hint)] with z hz
    exact fun _ _ _ _ _ _ ↦ interior_subset (s := O) hz
  by_cases hlk : (w.2.frame, e') ∈
      {x : X.Frame (Fin.last k).succ × (ℕ → ℝ) | ∃ r, (x.2, r) ∈ X.link (Fin.last k) x.1 j}
  · obtain ⟨r', hr'⟩ := hlk
    obtain ⟨⟨pt', V'⟩, h'⟩ := (hwalls.domain j e' 0).2 ⟨r', hr', Submodule.zero_mem _⟩
    obtain rfl := hwalls.snd_eq_zero h'
    have hne : pt' ≠ pt := fun hpt ↦ by
      obtain rfl : e' = e := (congrArg Prod.fst
        (hwalls.injective j _ h' _ h₀ (by rw [hpt]) rfl) :)
      exact hint (mem_interior_iff_mem_nhds.2 hO)
    obtain ⟨u, v, hu, hv, hpu, hpv, huv⟩ := t2_separation hne
    have hmem : ((((w.1, w.2.frame), (e', 0)), (pt', 0)) : ((Point n a.len ×
        X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ))) ∈
        {q | ∃ β c, ∃ z ∈ identifiedReps σ ω β c,
          z.1 = q.1.1.1 ∧ z.2.frame = q.1.1.2 ∧ (q.1.2, q.2) ∈ z.2.walls j} :=
      ⟨β, k, w, hw, rfl, rfl, h'⟩
    have hev := eventually_nhdsWithin_iff.1 ((hGc _ ⟨_, hmem, rfl⟩).eventually
      ((continuous_fst.continuousAt (x := G ((w.1, w.2.frame), (e', 0)))).eventually
        (hu.mem_nhds (show (G ((w.1, w.2.frame), (e', 0))).1 ∈ u by
          rw [← hGe _ hmem]; exact hpu))))
    have hι : Continuous fun z : ((Point n a.len × X.Frame (Fin.last k).succ) × (ℕ → ℝ)) ×
        (ℕ → ℝ) ↦ ((z.1.1, (z.2, (0 : Ambient n))) :
          (Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) := by fun_prop
    filter_upwards [(hι.continuousAt (x := (((w.1, w.2.frame), pt), e'))).eventually hev,
      (continuous_snd.comp continuous_fst).continuousAt (x := (((w.1, w.2.frame), pt), e'))
        (hv.mem_nhds hpv)] with z hz hzv β' w' hw' h₁ h₂ he'
    have hm : ((((z.1.1, (z.2, 0)), (z.1.2, 0))) : ((Point n a.len ×
        X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ))) ∈
        {q | ∃ β c, ∃ z ∈ identifiedReps σ ω β c,
          z.1 = q.1.1.1 ∧ z.2.frame = q.1.1.2 ∧ (q.1.2, q.2) ∈ z.2.walls j} :=
      ⟨β', k, w', hw', h₁, h₂, he'⟩
    refine absurd hzv (Set.disjoint_left.1 huv ?_)
    have := hz ⟨_, hm, rfl⟩
    rw [← hGe _ hm] at this
    exact this
  · filter_upwards [((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
      continuous_snd).continuousAt (x := (((w.1, w.2.frame), pt), e'))
      ((hL.isClosed (Fin.last k) j).isOpen_compl.mem_nhds hlk)] with z hz β' w' hw' h₁ h₂ he'
    obtain ⟨r', hr', -⟩ := ((hω.walls β' k w' hw').domain j z.2 0).1 ⟨_, he'⟩
    exact absurd ⟨r', (h₂ ▸ hr' : (z.2, r') ∈ X.link (Fin.last k) z.1.1.2 j)⟩ hz

/-- **Products near a given point.** Near an offset the value over it has a representative near
the given one. -/
theorem IsIdentification.eventually_exists_over (hk : k < n) (hσ : IsClassConfig σ)
    (hω : IsIdentification σ ω) (hL : IsLinkFamily X) (hw : w ∈ identifiedReps σ ω β k)
    (hr : (e, r) ∈ X.link (Fin.last k) w.2.frame j) {r₁ : StratumRep X (j.castLE (Nat.le_succ _))}
    (hover : IsOver w.2 e r pt r₁) {V : Set (StratumRep X (j.castLE (Nat.le_succ _)))}
    (hV : V ∈ 𝓝 r₁) :
    ∀ᶠ x : Point n a.len × (ℕ → ℝ) in 𝓝 (w.1, pt), ∀ β', ∀ w' ∈ identifiedReps σ ω β' k,
      w'.1 = x.1 → ∀ e', ((e', 0), (x.2, 0)) ∈ w'.2.walls j →
        ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ,
          ∃ r' r₁', (e', r') ∈ X.link (Fin.last k) (g • w'.2).frame j ∧
            IsOver (g • w'.2) e' r' x.2 r₁' ∧ r₁' ∈ V := by
  obtain ⟨G, hGc, hGe⟩ := (hω.regular j).1
  set S : Set (((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ))) := {q | ∃ β c, ∃ z ∈ identifiedReps σ ω β c,
    z.1 = q.1.1.1 ∧ z.2.frame = q.1.1.2 ∧ (q.1.2, q.2) ∈ z.2.walls j}
  have hwalls := hω.walls β k w hw
  let Y := (Point n a.len × (X.Frame (Fin.last k).succ × (Fin n → Ambient n))) ×
    ((ℕ → ℝ) × (X.Frame (j.castLE (Nat.le_succ _)) × (Fin n → Ambient n)))
  let T : Set Y := {y | ∀ d, ((y.1.1, y.1.2.1), (y.2.1, y.2.2.2 d)) ∈ Prod.fst '' S}
  let Θ : Y → X.Frame (j.castLE (Nat.le_succ _)) × (Fin n → Ambient n) := fun y ↦
    (y.2.2.1, fun d ↦ ((G ((y.1.1, y.1.2.1), (y.2.1, y.2.2.2 d))).2, 0) +
      boxComb ((Fin.last k).succ : ℕ) y.1.2.2 (y.2.2.2 d).2)
  let y₀ : Y := ((w.1, (w.2.frame, w.2.vec)), (e, (r.frame, r.vec)))
  have hΘ : ContinuousOn Θ T := by
    refine (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn.prodMk
      (continuousOn_pi.2 fun d ↦ ContinuousOn.add ?_ ?_)
    · refine ((continuous_snd.comp_continuousOn (hGc.comp (Continuous.continuousOn ?_)
        fun y (hy : y ∈ T) ↦ hy d)).prodMk continuousOn_const)
      exact ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
        ((continuous_fst.comp continuous_snd).prodMk ((continuous_apply d).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    · exact (continuous_boxComb.comp ((continuous_snd.comp (continuous_snd.comp
        continuous_fst)).prodMk (continuous_snd.comp ((continuous_apply d).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).continuousOn
  have hy₀ : y₀ ∈ T ∧ Θ y₀ = (r₁.frame, r₁.vec) := by
    choose W hW hWe using hover.vec
    have hm : ∀ d, ((((w.1, w.2.frame), (e, r.vec d)), (pt, W d)) :
        ((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
          ((ℕ → ℝ) × (ℕ → ℝ))) ∈ S := fun d ↦ ⟨β, k, w, hw, rfl, rfl, hW d⟩
    refine ⟨fun d ↦ ⟨_, hm d, rfl⟩, Prod.ext hover.frame.symm (funext fun d ↦ ?_)⟩
    show ((G ((w.1, w.2.frame), (e, r.vec d))).2, 0) + _ = _
    rw [← hGe _ (hm d)]
    exact (hWe d).symm
  obtain ⟨N, hN, hNV⟩ := (mem_nhds_induced _ r₁ V).1 hV
  have hev : ∀ᶠ y in 𝓝 y₀, y ∈ T → Θ y ∈ N :=
    eventually_nhdsWithin_iff.1 ((hΘ y₀ hy₀.1).preimage_mem_nhdsWithin (hy₀.2 ▸ hN))
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨A₁, hA₁, A₂, hA₂, hA₁₂⟩ := mem_nhds_prod_iff.1 hA
  obtain ⟨B₁, hB₁, B₂, hB₂, hB₁₂⟩ := mem_nhds_prod_iff.1 hB
  have hVr : (fun r : StratumRep X (j.castLE (Nat.le_succ _)) ↦ (r.frame, r.vec)) ⁻¹' B₂ ∈ 𝓝 r :=
    Structured.Excision.Rep.continuous_frame_vec.continuousAt.preimage_mem_nhds hB₂
  obtain ⟨U₂, hU₂, O₂, hO₂, hUO⟩ := mem_nhds_prod_iff.1 (eventually_nhdsWithin_iff.1
    (hL.eventually_rep (Fin.last k) w.2.frame j e r hr _ hVr))
  obtain ⟨Z, hZ, Ap, hAp, hZA⟩ := mem_nhds_prod_iff.1
    (hω.eventually_offset_mem hL hw hover.offset (inter_mem hB₁ hO₂))
  obtain ⟨Az, hAz, Af, hAf, hZf⟩ := mem_nhds_prod_iff.1 hZ
  have hVw : (fun r : StratumRep X (Fin.last k).succ ↦ (r.frame, r.vec)) ⁻¹'
      (A₂ ∩ Prod.fst ⁻¹' (U₂ ∩ Af)) ∈ 𝓝 w.2 :=
    Structured.Excision.Rep.continuous_frame_vec.continuousAt.preimage_mem_nhds
      (inter_mem hA₂ (continuous_fst.continuousAt.preimage_mem_nhds (inter_mem hU₂ hAf)))
  filter_upwards [prod_mem_nhds (inter_mem (inter_mem hA₁ hAz)
    (IsClassConfigPart.eventually_exists_smul_mem hk hσ hw hVw)) hAp] with x ⟨⟨⟨hx₁, hxz⟩, hx⟩, hx₂⟩
  intro β' w' hw' he e' he'
  obtain ⟨g, hgA, hgU, hgf⟩ := hx β' w' hw' he
  have hw'' : (w'.1, g • w'.2) ∈ identifiedReps σ ω β' k := hω.smul_mem hw' g
  have hg' : ((e', 0), (x.2, 0)) ∈ (g • w'.2).walls j := by
    rw [Structured.Excision.Rep.mem_smul_walls, map_zero]
    exact he'
  have hwalls' := hω.walls β' k _ hw''
  obtain ⟨heB, heO⟩ := hZA (mk_mem_prod (hZf (mk_mem_prod hxz hgf)) hx₂) β' _ hw'' he rfl e' hg'
  obtain ⟨r₀, hr₀, -⟩ := (hwalls'.domain j e' 0).1 ⟨_, hg'⟩
  obtain ⟨r', hr'V, hr'⟩ := hUO (mk_mem_prod hgU heO) ⟨r₀, hr₀⟩
  have hex : ∀ d, ∃ W, ((e', r'.vec d), (x.2, W)) ∈ (g • w'.2).walls j := fun d ↦ by
    obtain ⟨⟨pt', W⟩, hW⟩ := (hwalls'.domain j e' (r'.vec d)).2
      ⟨r', hr', Submodule.subset_span (mem_range_self d)⟩
    obtain rfl := hwalls'.point_eq j e' _ _ pt' x.2 _ _ hW hg'
    exact ⟨W, hW⟩
  choose W hW using hex
  refine ⟨g, r', ⟨r'.frame, fun d ↦ (W d, 0) + boxComb ((Fin.last k).succ : ℕ) (g • w'.2).vec
    (r'.vec d).2, compWalls (g • w'.2).walls e' r'⟩, hr', ⟨hg', rfl, fun d ↦ ⟨W d, hW d, rfl⟩, rfl⟩,
    hNV ?_⟩
  let y : Y := ((x.1, ((g • w'.2).frame, (g • w'.2).vec)), (e', (r'.frame, r'.vec)))
  have hm : ∀ d, ((((x.1, (g • w'.2).frame), (e', r'.vec d)), (x.2, W d)) :
      ((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
        ((ℕ → ℝ) × (ℕ → ℝ))) ∈ S := fun d ↦ ⟨β', k, _, hw'', he, rfl, hW d⟩
  have hy : Θ y ∈ N := hAB (mk_mem_prod (hA₁₂ (mk_mem_prod hx₁ hgA))
    (hB₁₂ (mk_mem_prod heB hr'V))) fun d ↦ ⟨_, hm d, rfl⟩
  have heq : ((r'.frame, fun d ↦ (W d, 0) + boxComb ((Fin.last k).succ : ℕ) (g • w'.2).vec
      (r'.vec d).2) : X.Frame (j.castLE (Nat.le_succ _)) × (Fin n → Ambient n)) = Θ y := by
    refine Prod.ext rfl (funext fun d ↦ ?_)
    show _ = ((G ((x.1, (g • w'.2).frame), (e', r'.vec d))).2, 0) + _
    rw [← hGe _ (hm d)]
  exact (congrArg (· ∈ N) heq).mpr hy

/-- The codimensions near a point with a value are one. -/
theorem IsIdentifiedValue.eventually_codim_eq {p : Point n a.len} {x : ConfigValue X × TopDatum X}
    (h : IsIdentifiedValue σ ω p x) :
    ∀ᶠ q in 𝓝 p, ∀ y, IsIdentifiedValue σ ω q y → codim y.1 = codim x.1 := by
  have hc : Continuous fun q : Point n a.len ↦ q.1.1 0 := by fun_prop
  filter_upwards [hc.continuousAt (isOpen_Ioo.mem_nhds
    (show p.1.1 0 ∈ Ioo ((codim x.1 : ℝ) - 1) ((codim x.1 : ℝ) + 1) by
      rw [h.1.tag]; exact ⟨by linarith, by linarith⟩))] with q hq y hy
  obtain ⟨h₁, h₂⟩ : q.1.1 0 ∈ Ioo ((codim x.1 : ℝ) - 1) ((codim x.1 : ℝ) + 1) := hq
  rw [hy.1.tag] at h₁ h₂
  have h₁' : codim x.1 < codim y.1 + 1 := by exact_mod_cast sub_lt_iff_lt_add.1 h₁
  have h₂' : codim y.1 < codim x.1 + 1 := by exact_mod_cast h₂
  omega

variable {s : Set (Point n a.len)} {F : s → ConfigValue X × TopDatum X}

/-- **The values are continuous.** -/
theorem IsIdentifiedValue.continuous_value (hk : k < n) (hσ : IsClassConfig σ)
    (hω : IsIdentification σ ω) (hX : IsLinkData X) (hL : IsLinkFamily X)
    (hF : ∀ p : s, IsIdentifiedValue σ ω p.1 (F p)) : Continuous fun p ↦ (F p).1 := by
  refine continuous_iff_continuousAt.2 fun p ↦ tendsto_nhds.2 fun U hU hp ↦ ?_
  have hmk : ∀ i : Fin (k + 1 + 1), Continuous (mkValue (X := X) i) :=
    fun i ↦ continuous_sigmaMk.comp continuous_quotient_mk'
  have hcol : Continuous fun q : s ↦ Excision.collarPoint k q.1 :=
    (continuous_collarPointBelow k).comp continuous_subtype_val
  have hcod : ∀ᶠ q in 𝓝 p, codim (F q).1 = codim (F p).1 :=
    ((continuous_subtype_val.continuousAt (x := p)).eventually
      (hF p).eventually_codim_eq).mono fun q hq ↦ hq _ (hF q)
  rcases le_or_gt (codim (F p).1) k with hle | hlt
  · obtain ⟨β, w, hw, hwp, ⟨w₀, hw₀, j, e, r, hr, pt, r₁, hover, h₁, h₂⟩, -⟩ :=
      (hF p).exists_collar hω hle
    rw [show w₀ = w from hw₀] at hr hover h₁
    change (F p).1 = mkValue (j.castLE (Nat.le_succ _)) r₁ at h₂
    have hj : codim (F p).1 = j := by rw [h₂]; rfl
    let off : s → Point n a.len × (ℕ → ℝ) := fun q ↦
      (Excision.collarPoint k q.1, fun t ↦
        fold (k + 1 - j) (coordPart n q.1.1.1) t - (Excision.collarPoint k q.1).1.1 t)
    have hoff : Continuous off := hcol.prodMk (continuous_pi fun t ↦ by
      refine Continuous.sub ?_ ((continuous_apply t).comp (continuous_fst.comp
        (continuous_fst.comp hcol)))
      simp only [fold, coordPart]
      split_ifs <;> fun_prop)
    have hoffp : off p = (w.1, pt) := Prod.ext hwp (funext fun t ↦ by
      show fold (k + 1 - (j : ℕ)) (coordPart n p.1.1.1) t -
        (Excision.collarPoint k p.1).1.1 t = pt t
      rw [hwp, ← hj, sub_eq_iff_eq_add]
      exact congrFun (congrArg (fun q : Point n a.len ↦ q.1.1) h₁ :) t)
    have hev := hω.eventually_exists_over hk hσ hL hw hr hover
      ((hmk _).continuousAt.preimage_mem_nhds (hU.mem_nhds (h₂ ▸ hp)))
    filter_upwards [hcod, (hoff.continuousAt (x := p)).eventually (hoffp.symm ▸ hev)] with q hq hx
    obtain ⟨β', w', hw', hwq, hz, -⟩ := (hF q).exists_collar hω (hq.trans_le hle)
    obtain ⟨w₀', hw₀', j', e', r', -, pt', r₁', hover', h₁', h₂'⟩ := id hz
    rw [show w₀' = w' from hw₀'] at hover' h₁'
    change (F q).1 = mkValue (j'.castLE (Nat.le_succ _)) r₁' at h₂'
    obtain rfl : j' = j := Fin.ext (by rw [← hj, ← hq, h₂']; rfl)
    have hpt : (off q).2 = pt' := funext fun t ↦ by
      show fold (k + 1 - (j' : ℕ)) (coordPart n q.1.1.1) t -
        (Excision.collarPoint k q.1).1.1 t = pt' t
      rw [hwq, ← hj, ← hq, sub_eq_iff_eq_add]
      exact congrFun (congrArg (fun q : Point n a.len ↦ q.1.1) h₁' :) t
    obtain ⟨g, r'', r₁'', hr'', hover'', hmem⟩ :=
      hx β' w' hw' hwq.symm e' (hpt.symm ▸ hover'.offset)
    have hz' : ((foldedPoint q.1 (F q).1).1, mkValue (j'.castLE (Nat.le_succ _)) r₁'') ∈
        productSet (Fin.last k) {(w'.1, w'.2)} := by
      rw [← productSet_smul w'.1 g w'.2]
      exact ⟨_, rfl, j', e', r'', hr'', _, r₁'', hover'', by rw [hpt]; exact h₁', rfl⟩
    have he := value_eq_of_mem_productSet (hω.walls β' k w' hw')
      (fun j e r r' ↦ hX.exists_smul _ _ j e r r') hz hz' rfl (by rw [h₂']; rfl)
    show (F q).1 ∈ U
    rw [show (F q).1 = _ from congrArg Prod.snd he]
    exact hmem
  · have htop : codim (F p).1 = k + 1 := by
      have : codim (F p).1 ≤ k + 1 := Nat.lt_succ_iff.1 (F p).1.1.isLt
      omega
    obtain ⟨β, w, hw, hwp, -, hv, -⟩ := (hF p).exists_top hk hσ htop
    have hev := IsClassConfigPart.eventually_exists_smul_mem hk hσ hw
      ((hmk _).continuousAt.preimage_mem_nhds (hU.mem_nhds (hv ▸ hp)))
    filter_upwards [hcod, (hcol.continuousAt (x := p)).eventually (hwp.symm ▸ hev)] with q hq hx
    obtain ⟨β', w', hw', hwq, -, hv', -⟩ := (hF q).exists_top hk hσ (hq.trans htop)
    obtain ⟨g, hg⟩ := hx β' w' hw' hwq.symm
    show (F q).1 ∈ U
    rw [hv', Structured.Excision.mkValue_eq_iff.2 ⟨g⁻¹, inv_smul_smul g w'.2⟩]
    exact hg

/-- **The recorded classes are continuous.** -/
theorem IsIdentifiedValue.continuous_get (hk : k < n) (hσ : IsClassConfig σ)
    (hω : IsIdentification σ ω) (hF : ∀ p : s, IsIdentifiedValue σ ω p.1 (F p)) :
    Continuous fun p : {p // (F p).2.get ≠ none} ↦
      (F p.1).2.get.get (Option.ne_none_iff_isSome.1 p.2) := by
  have key : ∀ p : {p // (F p).2.get ≠ none}, ∃ β, ∃ w ∈ identifiedReps σ ω β k,
      Excision.collarPoint k p.1.1 = w.1 ∧
        (F p.1).2.get.get (Option.ne_none_iff_isSome.1 p.2) = Quotient.mk _ w.2 := fun p ↦ by
    rcases le_or_gt (codim (F p.1).1) k with hle | hlt
    · obtain ⟨β, w, hw, hwp, -, hget⟩ := (hF p.1).exists_collar hω hle
      exact ⟨β, w, hw, hwp, by simp [hget]⟩
    · have : codim (F p.1).1 ≤ k + 1 := Nat.lt_succ_iff.1 (F p.1).1.1.isLt
      obtain ⟨-, -, -, -, -, -, hget⟩ := (hF p.1).exists_top hk hσ (by omega)
      exact absurd hget p.2
  refine continuous_iff_continuousAt.2 fun p ↦ tendsto_nhds.2 fun U hU hp ↦ ?_
  obtain ⟨β, w, hw, hwp, hget⟩ := key p
  have hp' : Quotient.mk _ w.2 ∈ U := hget ▸ hp
  have hev := IsClassConfigPart.eventually_exists_smul_mem hk hσ hw
    (continuous_quotient_mk'.continuousAt.preimage_mem_nhds (hU.mem_nhds hp'))
  filter_upwards [(((continuous_collarPointBelow k).comp
    (continuous_subtype_val.comp continuous_subtype_val)).continuousAt (x := p)).eventually
      (hwp.symm ▸ hev)] with q hx
  obtain ⟨β', w', hw', hwq, hget'⟩ := key q
  obtain ⟨g, hg⟩ := hx β' w' hw' hwq.symm
  show (F q.1).2.get.get _ ∈ U
  rw [hget', show (Quotient.mk _ w'.2 : StratumValue X (Fin.last k).succ) = Quotient.mk _ (g • w'.2)
    from Quotient.sound ⟨g⁻¹, inv_smul_smul g w'.2⟩]
  exact hg

end CobordismSingularities.Collar
