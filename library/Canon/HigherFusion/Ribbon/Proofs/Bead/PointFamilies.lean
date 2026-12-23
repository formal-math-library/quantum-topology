import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.HigherFusion.Ribbon.Proofs.BeadFamilies
import Canon.TangleGeneral.Continuous.Proofs.MovedMember
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.ToColoured

/-!
# Families of labelled points of the plane

Configurations of points in two directions which near each point are the values of one continuous
section, avoid the intervals and are closed in the boxes are families of tangles of dimension
zero, with any continuous labels.  Conversely such families are made of such sections.

## Main results

* `HigherFusion.Bead.isTangFamily_of_sections`: configurations are families.
* `HigherFusion.Bead.exists_pointSection`: families are configurations.
* `HigherFusion.Bead.notMem_Icc_of_point`: their points avoid the intervals.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open TangleGeneral.Excision (timesInside)
open TangleGeneral.Labels (PathSpace union_eq_part)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion.Bead

variable {P : Type} [TopologicalSpace P] {X : Type} [TopologicalSpace X] {π : C(X, Plane 2 0)}
  {K : Fin (2 + 0) → ℕ} {v : P → TangMember π K}

/-- Near a point a family of points is the value of one continuous section. -/
theorem exists_pointSection (hv : IsTangFamily v) {q : Canon.Bordism.Ambient (2 + 0) × P}
    (hq : q ∈ totalSet fun s ↦ (v s).base) :
    ∃ (U : Set P) (W : Set (Canon.Bordism.Ambient (2 + 0) × P))
      (b : P → Canon.Bordism.Ambient (2 + 0)), IsOpen U ∧ IsOpen W ∧ q ∈ W ∧ ContinuousOn b U ∧
        (∀ s ∈ U, (b s, s) ∈ totalSet fun s ↦ (v s).base) ∧
        ∀ x ∈ W, x ∈ totalSet (fun s ↦ (v s).base) → x.2 ∈ U ∧ b x.2 = x.1 := by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hM := isParamFamilyIn_part G hG hv
  have hpart : ∀ x : Canon.Bordism.Ambient (2 + 0) × P,
      x ∈ G.part 0 ↔ x ∈ totalSet fun s ↦ (v s).base := fun x ↦
    Set.ext_iff.1 (fibre_part_eq_union G hG x.2) x.1
  let proj : Canon.Bordism.Ambient (2 + 0) × P →
      ((Fin 0 → ℝ) × (Fin (2 + 0) → ℝ)) × P := fun x ↦ (projLinear (2 + 0) 0 x.1, x.2)
  have hproj : Continuous proj :=
    ((projLinear (2 + 0) 0).continuous.comp continuous_fst).prodMk continuous_snd
  have hincl : ∀ x ∈ totalSet (fun s ↦ (v s).base), paramIncl 0 (proj x) = x := fun x hx ↦
    paramIncl_projLinear (hM.eq_zero x ((hpart x).2 hx))
  have hqS : proj q ∈ paramIncl 0 ⁻¹' G.part 0 := by
    rw [mem_preimage, hincl q hq]
    exact (hpart q).2 hq
  obtain ⟨Φ, L, hqΦ, hL, hsnd, -, -, hmem⟩ := hM.isFibrewiseSubmanifold _ hqS
  have hbot : L = ⊥ := Submodule.finrank_eq_zero.1 hL
  have hsymm : ∀ x ∈ Φ.target, (Φ.symm x).2 = x.2 := fun x hx ↦ by
    have h := hsnd _ (Φ.map_target hx)
    rw [Φ.right_inv hx] at h
    exact h.symm
  let U : Set P := {s | ((0, s) : ((Fin 0 → ℝ) × (Fin (2 + 0) → ℝ)) × P) ∈ Φ.target}
  refine ⟨U, proj ⁻¹' Φ.source, fun s ↦ inclLinear (2 + 0) 0 (Φ.symm (0, s)).1,
    Φ.open_target.preimage (by fun_prop), Φ.open_source.preimage hproj, hqΦ,
    (inclLinear (2 + 0) 0).continuous.comp_continuousOn (continuous_fst.comp_continuousOn
      (Φ.continuousOn_symm.comp (f := fun s : P ↦ ((0, s) : ((Fin 0 → ℝ) × (Fin (2 + 0) → ℝ)) × P))
        (by fun_prop) fun s hs ↦ hs)), fun s hs ↦ ?_, fun x hxΦ hx ↦ ?_⟩
  · have hin := (hmem _ (Φ.map_target hs)).2 (by
      rw [Φ.right_inv hs]
      exact L.zero_mem)
    rw [mem_preimage, paramIncl_eq, hsymm _ hs] at hin
    exact (hpart _).1 hin
  · have hzero : (Φ (proj x)).1 = 0 := by
      have h := (hmem _ hxΦ).1 (by rw [mem_preimage, hincl x hx]; exact (hpart x).2 hx)
      rwa [hbot, Submodule.mem_bot] at h
    have heq : Φ (proj x) = (0, x.2) := Prod.ext hzero (hsnd _ hxΦ)
    refine ⟨show ((0, x.2) : ((Fin 0 → ℝ) × (Fin (2 + 0) → ℝ)) × P) ∈ Φ.target from
      heq ▸ Φ.map_source hxΦ, ?_⟩
    change inclLinear (2 + 0) 0 (Φ.symm (0, x.2)).1 = x.1
    rw [← heq, Φ.left_inv hxΦ]
    exact (congrArg Prod.fst ((paramIncl_eq _).symm.trans (hincl x hx)) :)

/-- The points of one member near one of its points are this point. -/
theorem eventually_eq_point (hv : IsTangFamily v) {q : Canon.Bordism.Ambient (2 + 0) × P}
    (hq : q ∈ totalSet fun s ↦ (v s).base) :
    ∀ᶠ e in 𝓝 q.1, e ∈ (v q.2).base.union → e = q.1 := by
  obtain ⟨U, W, b, -, hW, hqW, -, -, huniq⟩ := exists_pointSection hv hq
  filter_upwards [(hW.preimage (Continuous.prodMk_left q.2)).mem_nhds hqW] with e he he'
  exact (huniq _ he he').2.symm.trans (huniq _ hqW hq).2

/-- The tangent space of a member at a point is zero. -/
theorem span_tangentConeAt_eq_bot {M : Set (Canon.Bordism.Ambient (2 + 0))}
    {e : Canon.Bordism.Ambient (2 + 0)} (h : ∀ᶠ e' in 𝓝 e, e' ∈ M → e' = e) :
    Submodule.span ℝ (tangentConeAt ℝ M e) = ⊥ :=
  Submodule.span_eq_bot.2 fun x hx ↦ tangentConeAt_subset_zero (fun hacc ↦ by
    obtain ⟨y, ⟨hne, hyM⟩, hy⟩ := ((accPt_iff_frequently.1 hacc).and_eventually h).exists
    exact hne (hy hyM)) hx

/-- The points of a family of points avoid the intervals. -/
theorem notMem_Icc_of_point (hv : IsTangFamily v) {q : Canon.Bordism.Ambient (2 + 0) × P}
    (hq : q ∈ totalSet fun s ↦ (v s).base) (i : Fin (2 + 0)) (j : Fin (K i + 1)) :
    q.1.2 i ∉ Icc ((v q.2).base.lo i j) ((v q.2).base.hi i j) := fun hij ↦ by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hs : G.member q.2 = (v q.2).base := congrFun hG q.2
  rw [← hs] at hij
  have hsub := (isParamFamilyIn_part G hG hv).submersive q
    ((Set.ext_iff.1 (fibre_part_eq_union G hG q.2) q.1).2 hq) i j hij
  rw [paramTangent, fibre_part_eq_union G hG q.2,
    span_tangentConeAt_eq_bot (eventually_eq_point hv hq)] at hsub
  obtain ⟨u, hu, huv⟩ := hsub (Pi.single i 1)
  rw [Submodule.mem_bot] at hu
  simpa [hu] using huv i le_rfl

/-- In dimension zero all planes are one. -/
theorem isPlanePath_bot (γ : PlanePath 2 0) :
    IsPlanePath (⊥ : Submodule ℝ (Canon.Bordism.Ambient (2 + 0))) γ := by
  change (γ 0).toSubmodule = _
  rw [Submodule.map_bot, Submodule.bot_orthogonal_eq_top]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact (γ 0).2.2

/-- **Configurations of points with continuous labels are families of tangles.** -/
theorem isTangFamily_of_sections (G : ParamGrid K P)
    (hlo : ∀ s i j, (v s).base.lo i j = G.lo i j s)
    (hhi : ∀ s i j, (v s).base.hi i j = G.hi i j s)
    (h₀ : ∀ q ∈ totalSet (fun s ↦ (v s).base), q.1.1 = 0)
    (hbox : ∀ q ∈ totalSet (fun s ↦ (v s).base),
      q.1 ∈ timesInside (v q.2).base.lo (v q.2).base.hi)
    (hclosed : ∀ q ∈ closure (totalSet fun s ↦ (v s).base),
      q.1 ∈ timesInside (v q.2).base.lo (v q.2).base.hi → q ∈ totalSet fun s ↦ (v s).base)
    (havoid : ∀ q ∈ totalSet (fun s ↦ (v s).base), ∀ i j,
      q.1.2 i ∉ Icc ((v q.2).base.lo i j) ((v q.2).base.hi i j))
    (hnone : ∀ s e, e ∉ (v s).base.union → (v s).label e = none)
    (hsec : ∀ q ∈ totalSet (fun s ↦ (v s).base), ∃ (U : Set P)
      (W : Set (Canon.Bordism.Ambient (2 + 0) × P)) (b : P → Canon.Bordism.Ambient (2 + 0)),
      IsOpen U ∧ IsOpen W ∧ q ∈ W ∧ ContinuousOn b U ∧
        (∀ s ∈ U, (b s, s) ∈ totalSet fun s ↦ (v s).base) ∧
        ∀ x ∈ W, x ∈ totalSet (fun s ↦ (v s).base) → x.2 ∈ U ∧ b x.2 = x.1)
    (hlabel : ∃ w : totalSet (fun s ↦ (v s).base) → PathSpace π, Continuous w ∧
      ∀ p, (v p.1.2).label p.1.1 = some (w p)) : IsTangFamily v := by
  have hfam : IsMemberFamily 0 fun s ↦ (v s).base := by
    refine ⟨⟨G, fun _ ↦ totalSet fun s ↦ (v s).base, fun _ ↦ ⟨0, ⟨fun q hq i ↦ ?_,
      fun q hq j _ ↦ congrFun (h₀ q hq) j, ?_, fun q hq hb ↦ hclosed q hq fun i ↦ ?_,
      ?_, fun q hq i j hij ↦ absurd hij (by rw [← hlo, ← hhi]; exact havoid q hq i j)⟩⟩,
      fun β γ h ↦ (h (Subsingleton.elim β γ)).elim⟩, funext fun s ↦ ?_⟩
    · have h := hbox q hq i
      rwa [hlo, hhi] at h
    · intro x hx
      obtain ⟨U, W, b, hU, hW, hxW, hb, hmem, huniq⟩ := hsec _ hx
      let E₀ := (Fin 0 → ℝ) × (Fin (2 + 0) → ℝ)
      let t : Set (E₀ × P) := Prod.snd ⁻¹' U
      have ht : IsOpen t := hU.preimage continuous_snd
      have hbt : ContinuousOn (fun y : E₀ × P ↦ projLinear (2 + 0) 0 (b y.2)) t :=
        (projLinear (2 + 0) 0).continuous.comp_continuousOn
          (hb.comp continuous_snd.continuousOn fun y hy ↦ hy)
      let Φ : OpenPartialHomeomorph (E₀ × P) (E₀ × P) :=
        { toFun := fun y ↦ (y.1 - projLinear (2 + 0) 0 (b y.2), y.2)
          invFun := fun y ↦ (y.1 + projLinear (2 + 0) 0 (b y.2), y.2)
          source := t
          target := t
          map_source' := fun y hy ↦ hy
          map_target' := fun y hy ↦ hy
          left_inv' := fun y _ ↦ by simp
          right_inv' := fun y _ ↦ by simp
          open_source := ht
          open_target := ht
          continuousOn_toFun :=
            (continuous_fst.continuousOn.sub hbt).prodMk continuous_snd.continuousOn
          continuousOn_invFun :=
            (continuous_fst.continuousOn.add hbt).prodMk continuous_snd.continuousOn }
      have hs := IsSmoothAlongFibres.of_contDiff (P := P) (U := t) (g := fun e : E₀ ↦ e) contDiff_id
      have hx' : x.2 ∈ U ∧ b x.2 = (paramIncl 0 x).1 := huniq (paramIncl 0 x) hxW hx
      refine ⟨Φ.restrOpen _ (hW.preimage (continuous_paramIncl 0)), ⊥, ⟨hx'.1, hxW⟩,
        finrank_bot ℝ E₀, fun y _ ↦ rfl, ?_, ?_, fun y hy ↦ ?_⟩
      · exact ((hs.add (isSmoothAlongFibres_of_snd
          (f := fun s ↦ -(projLinear (2 + 0) 0 (b s))) hbt.neg)).congr ht fun y _ ↦
            sub_eq_add_neg _ _).mono inter_subset_left
      · exact (hs.add (isSmoothAlongFibres_of_snd
          (f := fun s ↦ projLinear (2 + 0) 0 (b s)) hbt)).mono inter_subset_left
      · change paramIncl 0 y ∈ totalSet (fun s ↦ (v s).base) ↔
          y.1 - projLinear (2 + 0) 0 (b y.2) ∈ (⊥ : Submodule ℝ E₀)
        rw [Submodule.mem_bot, sub_eq_zero]
        constructor
        · intro h
          have hb' : b y.2 = inclLinear (2 + 0) 0 y.1 := by
            have := (huniq _ hy.2 h).2
            rwa [paramIncl_eq] at this
          rw [hb', projLinear_inclLinear]
        · intro h
          have hb' := hmem y.2 hy.1
          have : paramIncl 0 y = (b y.2, y.2) := by
            rw [paramIncl_eq, h]
            refine Prod.ext ?_ rfl
            refine Prod.ext (funext fun j ↦ ?_) rfl
            simpa [inclLinear] using (congrFun (h₀ _ hb') j).symm
          rwa [this]
    · have h := hb i
      rw [hlo, hhi]
      exact h
    · refine (Bornology.isBounded_singleton (x := (0 : ℕ → ℝ))).subset ?_
      rintro _ ⟨q, hq, rfl⟩
      exact h₀ q hq
    · refine FamilyMember.ext (funext fun i ↦ funext fun j ↦ (hlo s i j).symm)
        (funext fun i ↦ funext fun j ↦ (hhi s i j).symm) (funext fun β ↦ ?_)
      change (v s).base.union = (v s).base.part β
      rw [union_eq_part, Subsingleton.elim β 0]
  obtain ⟨w, hw, hwv⟩ := hlabel
  refine ⟨hfam, fun s e he ↦ h₀ (e, s) he, hnone, ⟨w, hw, fun p ↦ ⟨hwv p, ?_⟩⟩⟩
  obtain ⟨U, W, b, -, hW, hpW, -, -, huniq⟩ := hsec p.1 p.2
  rw [span_tangentConeAt_eq_bot (e := p.1.1) (M := (v p.1.2).base.union) ?_]
  · exact isPlanePath_bot _
  filter_upwards [(hW.preimage (Continuous.prodMk_left p.1.2)).mem_nhds hpW] with e he he'
  exact (huniq _ he he').2.symm.trans (huniq _ hpW p.2).2

end HigherFusion.Bead

end
