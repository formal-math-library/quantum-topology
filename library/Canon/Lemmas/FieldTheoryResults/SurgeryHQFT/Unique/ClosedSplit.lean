/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingUnion

/-!
# Parts of closed fillings

An open and closed part of a closed filling is a closed filling, with the coupons and arcs that lie
in it, and a closed filling is the disjoint union of a part and its complement.

## Main definitions

* `FieldTheoryResults.HQFTUnique.restrictClosed`: the part of a closed manifold.

## Main results

* `FieldTheoryResults.HQFTUnique.exists_filling_restrict`: the filling by a part.
* `FieldTheoryResults.HQFTUnique.exists_split`: the decomposition.
-/

open Set Topology CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.HQFTUnique

/-- The coordinate changes of an open subset at a point are those of the manifold, in the other
direction as well. -/
theorem tangentCoordChange_val {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (U : TopologicalSpace.Opens M) (y₀ y : U)
    (hy : (y : M) ∈ (chartAt H (y₀ : M)).source) :
    tangentCoordChange I y₀ y y = tangentCoordChange I (y₀ : M) (y : M) (y : M) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hs : (y : M) ∈ (extChartAt I (y₀ : M)).source := by
    rw [extChartAt_source]
    exact hy
  have hs' : y ∈ (extChartAt I y₀).source := by
    rw [extChartAt_source]
    exact ⟨trivial, hy⟩
  have h : tangentCoordChange I y y₀ y (tangentCoordChange I (y₀ : M) (y : M) (y : M) v) = v := by
    rw [Manifold.tangentCoordChange_opens]
    exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩).trans
      (tangentCoordChange_self hs)
  conv_lhs => rw [← h]
  exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hs'⟩, mem_extChartAt_source y⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source y))

/-- An open and closed part of a manifold without boundary between empty ends. -/
def restrictClosed (Z : XCobordism.{0} PUnit.{1} PUnit.unit 2) (h₀ : IsEmpty Z.base₀.M)
    (h₁ : IsEmpty Z.base₁.M) (V : TopologicalSpace.Opens Z.W) (hV : IsClosed (V : Set Z.W)) :
    XCobordism.{0} PUnit.{1} PUnit.unit 2 where
  W := ↥V
  compactSpace := isCompact_iff_compactSpace.1 hV.isCompact
  orientation :=
    { sign := fun y => Z.orientation.sign y.1
      eventually_coherent := fun y₀ => by
        filter_upwards [continuous_subtype_val.continuousAt.eventually
          (Z.orientation.eventually_coherent y₀.1),
          continuous_subtype_val.continuousAt.eventually
            (chart_source_mem_nhds (EuclideanHalfSpace (2 + 1)) y₀.1)] with y hy hsrc
        rw [tangentCoordChange_val V y₀ y hsrc]
        exact hy }
  base₀ := Z.base₀
  base₁ := Z.base₁
  incl₀ m := h₀.elim m
  incl₁ m := h₁.elim m
  isClosedEmbedding₀ :=
    (continuous_of_const fun a => h₀.elim a).isClosedEmbedding
      fun a => h₀.elim a
  isClosedEmbedding₁ :=
    (continuous_of_const fun a => h₁.elim a).isClosedEmbedding
      fun a => h₁.elim a
  contMDiff₀ m := h₀.elim m
  contMDiff₁ m := h₁.elim m
  disjoint_range := disjoint_left.2 fun _ ⟨m, _⟩ => h₀.elim m
  range_union := by
    have h : ∀ y : V, ¬(𝓡∂ (2 + 1)).IsBoundaryPoint y := fun y hy => by
      have hy' : (y : Z.W) ∈ (𝓡∂ (2 + 1)).boundary Z.W :=
        ((𝓡∂ (2 + 1)).isBoundaryPoint_iff_isBoundaryPoint_val).1 hy
      rw [← Z.range_union] at hy'
      rcases hy' with ⟨m, _⟩ | ⟨m, _⟩
      exacts [h₀.elim m, h₁.elim m]
    rw [eq_empty_of_forall_notMem (s := (𝓡∂ (2 + 1)).boundary V) h]
    exact eq_empty_of_forall_notMem fun y hy => hy.elim (fun ⟨m, _⟩ => h₀.elim m)
      fun ⟨m, _⟩ => h₁.elim m
  orientation₀ m := h₀.elim m
  orientation₁ m := h₁.elim m
  charMap := ContinuousMap.const _ PUnit.unit
  charMap_basepoint₀ _ _ := rfl
  charMap_basepoint₁ _ _ := rfl

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The middle of a coupon. -/
def couponPoint (P : Filling S φ) (c : Fin P.graph.coupons) : P.bare.W :=
  P.graph.coupon c (1 / 2, 1 / 2, 0)

/-- **An open and closed part of a closed filling is a filling**, with the coupons in it. -/
theorem exists_filling_restrict (P : Filling S φ) (h₁ : IsEmpty P.bare.base₁.M)
    (V : TopologicalSpace.Opens P.bare.W) (hV : IsClosed (V : Set P.bare.W)) :
    ∃ (Γ : RibbonGraph (restrictClosed P.bare P.isEmpty₀ h₁ V hV).toCobordism)
      (map : C(↥Γ.supportᶜ, X))
      (hmap : ∀ p ∈ (restrictClosed P.bare P.isEmpty₀ h₁ V hV).base₁.basepoints,
        ∀ h : (restrictClosed P.bare P.isEmpty₀ h₁ V hV).incl₁ p ∈ Γ.supportᶜ,
          map ⟨(restrictClosed P.bare P.isEmpty₀ h₁ V hV).incl₁ p, h⟩ = x)
      (u : Colouring S φ Γ map)
      (F : Filling.GraphImage ⟨restrictClosed P.bare P.isEmpty₀ h₁ V hV, P.isEmpty₀, Γ, map, hmap, u⟩
        P (Subtype.val : ↥V → P.bare.W)),
      range F.index = {c | couponPoint P c ∈ V} := by
  classical
  let Z := restrictClosed P.bare P.isEmpty₀ h₁ V hV
  let Γ' := P.graph
  have hbox : _root_.IsPreconnected box :=
    isPreconnected_Icc.prod (isPreconnected_Icc.prod isPreconnected_Icc)
  have hclop : IsClopen (V : Set P.bare.W) := ⟨hV, V.2⟩
  -- a box lies on one side
  have hside : ∀ e : ℝ × ℝ × ℝ → P.bare.W, IsBoxEmbedding P.bare.toCobordism e →
      ∀ p ∈ box, ∀ q ∈ box, e p ∈ V → e q ∈ V := by
    rintro e ⟨U, -, hU, hsm, -⟩ p hp q hq h
    exact (hbox.image e (hsm.continuousOn.mono hU)).subset_isClopen hclop
      ⟨e p, mem_image_of_mem e hp, h⟩ (mem_image_of_mem e hq)
  have hmid : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  let s : Fin Γ'.coupons → Prop := fun c => couponPoint P c ∈ V
  have hcoupon : ∀ c, s c → ∀ p ∈ box, Γ'.coupon c p ∈ V := fun c hc p hp =>
    hside _ (Γ'.isBoxEmbedding_coupon c) _ hmid _ hp hc
  have hport : ∀ a : Γ'.Arc, portPlace (Γ'.size a.1) a.2 (1 / 2) ∈ Icc (0 : ℝ) 1 :=
    Γ'.portPlace_mem
  have hstart : ∀ a : Γ'.Arc, s a.1 ↔ Γ'.arc a (1 / 2, 1, 0) ∈ V := by
    intro a
    obtain ⟨δ, hδ, H⟩ := Γ'.arc_start a
    have e := H (1 / 2) (by norm_num) 0 (by norm_num) 0 (by simpa using hδ)
    rw [add_zero, mul_zero] at e
    rw [e]
    exact ⟨fun h => hcoupon _ h _ ⟨hport a, by norm_num, by norm_num⟩,
      fun h => hside _ (Γ'.isBoxEmbedding_coupon _) _ ⟨hport a, by norm_num, by norm_num⟩ _ hmid h⟩
  have hstop : ∀ a : Γ'.Arc, s (Γ'.perm a).1 ↔ Γ'.arc a (1 / 2, 0, 0) ∈ V := by
    intro a
    obtain ⟨δ, hδ, H⟩ := Γ'.arc_end a
    have e := H (1 / 2) (by norm_num) 0 (by norm_num) 0 (by simpa using hδ)
    rw [mul_zero, add_zero] at e
    rw [e]
    exact ⟨fun h => hcoupon _ h _ ⟨hport _, by norm_num, by norm_num⟩,
      fun h => hside _ (Γ'.isBoxEmbedding_coupon _) _ ⟨hport _, by norm_num, by norm_num⟩ _ hmid h⟩
  have hperm : ∀ a : Γ'.Arc, s (Γ'.perm a).1 ↔ s a.1 := fun a => by
    rw [hstop a, hstart a]
    exact ⟨hside _ (Γ'.isBoxEmbedding_arc a) _ ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ _
        ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      hside _ (Γ'.isBoxEmbedding_arc a) _ ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ _
        ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩⟩
  have harc : ∀ a : Γ'.Arc, s a.1 → ∀ p ∈ box, Γ'.arc a p ∈ V := fun a ha p hp =>
    hside _ (Γ'.isBoxEmbedding_arc a) _
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ _ hp ((hstart a).1 ha)
  let ρ : Fin (Fintype.card {c // s c}) ≃ {c // s c} := (Fintype.equivFin _).symm
  let A : (Σ c, Fin (Γ'.size (ρ c).1)) ≃ {a : Γ'.Arc // s a.1} :=
    (Equiv.sigmaCongrLeft (β := fun d : {c // s c} => Fin (Γ'.size d.1)) ρ).trans
      (Equiv.subtypeSigmaEquiv (fun c => Fin (Γ'.size c)) s).symm
  let π : Equiv.Perm (Σ c, Fin (Γ'.size (ρ c).1)) :=
    A.trans ((Γ'.perm.subtypePerm fun a => hperm a).trans A.symm)
  have hA : ∀ a, (A (π a)).1 = Γ'.perm (A a).1 := fun a => by
    show (A (A.symm _)).1 = _
    rw [A.apply_symm_apply]
    rfl
  let r : Nonempty ↥V → P.bare.W → Z.W := fun hne y =>
    if h : y ∈ V then ⟨y, h⟩ else Classical.choice hne
  have hr : ∀ hne y, y ∈ V → (r hne y).1 = y := fun hne y h => by simp [r, h]
  let cpn : Fin (Fintype.card {c // s c}) → ℝ × ℝ × ℝ → Z.W := fun c =>
    r ⟨⟨_, (ρ c).2⟩⟩ ∘ Γ'.coupon (ρ c).1
  let arc : (Σ c, Fin (Γ'.size (ρ c).1)) → ℝ × ℝ × ℝ → Z.W := fun a =>
    r ⟨⟨_, (ρ a.1).2⟩⟩ ∘ Γ'.arc (A a).1
  have vc : ∀ c, ∀ p ∈ box, (cpn c p).1 = Γ'.coupon (ρ c).1 p := fun c p hp =>
    hr _ _ (hcoupon _ (ρ c).2 p hp)
  have va : ∀ a, ∀ p ∈ box, (arc a p).1 = Γ'.arc (A a).1 p := fun a p hp =>
    hr _ _ (harc _ (A a).2 p hp)
  have hemb : ∀ (e : ℝ × ℝ × ℝ → P.bare.W) (hne : Nonempty ↥V),
      IsBoxEmbedding P.bare.toCobordism e → (∀ p ∈ box, e p ∈ V) →
      IsBoxEmbedding Z.toCobordism (r hne ∘ e) := by
    rintro e hne ⟨U, hU, hbU, hsm, hi, hm, hpres⟩ hin
    let U' := U ∩ e ⁻¹' V
    have hU' : IsOpen U' := hsm.continuousOn.isOpen_inter_preimage hU V.2
    have hval : ∀ p ∈ U', ((r hne (e p)) : ↥V).1 = e p := fun p hp => hr _ _ hp.2
    have hsm' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (r hne ∘ e) U' := fun p hp =>
      Manifold.contMDiffWithinAt_opens_iff.2
        (((hsm p hp.1).mono inter_subset_left).congr hval (hval p hp))
    have : IsManifold (𝓡∂ (2 + 1)) 1 ↥V := IsManifold.of_le (n := ∞) (by simp)
    refine ⟨U', hU', fun p hp => ⟨hbU hp, hin p hp⟩, hsm', fun p hp q hq he => hi hp.1 hq.1 ?_,
      fun p hp => ?_, fun p hp => ?_⟩
    · rw [← hval p hp, ← hval q hq]
      exact congrArg Subtype.val he
    · refine (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val).2 ?_
      rw [show ((r hne ∘ e) p).1 = e p from hval p hp]
      exact hm hp.1
    · have hsmV : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
          (fun q => (show ↥V from r hne (e q))) p := hsm'.contMDiffAt (hU'.mem_nhds hp)
      show (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
        (P.bare.orientation.toOrientation.restrictOpens V) (fun q => (show ↥V from r hne (e q))) p
      refine Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : ↥V → P.bare.W))
        (P.bare.orientation.toOrientation.restrictOpens_preserves V _) ?_
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        (hsmV.mdifferentiableAt (by simp))
      refine (hpres p hp.1).congr_of_eventuallyEq ?_
      filter_upwards [hU'.mem_nhds hp] with q hq
      exact (hval q hq).symm
  have hcp : ∀ {c : Fin Γ'.coupons} {a : Γ'.Arc}, a.1 = c →
      ∀ s ∈ Icc (0 : ℝ) 1, portPlace (Γ'.size a.1) a.2 s ∈ Icc (0 : ℝ) 1 := by
    rintro _ a rfl s hs
    have h' : ((a.2 : ℕ) : ℝ) + 1 ≤ Γ'.size a.1 := by exact_mod_cast a.2.isLt
    have h'' : (0 : ℝ) ≤ (a.2 : ℕ) := Nat.cast_nonneg _
    exact ⟨div_nonneg (by linarith [hs.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hs.2])⟩
  let Γ : RibbonGraph Z.toCobordism := {
    coupons := Fintype.card {c // s c}
    size := fun c => Γ'.size (ρ c).1
    size_pos := fun c => Γ'.size_pos _
    perm := π
    coupon := cpn
    arc := arc
    isBoxEmbedding_coupon := fun c =>
      hemb _ _ (Γ'.isBoxEmbedding_coupon _) (hcoupon _ (ρ c).2)
    isBoxEmbedding_arc := fun a =>
      hemb _ _ (Γ'.isBoxEmbedding_arc _) (harc _ (A a).2)
    arc_start := fun a => by
      obtain ⟨δ, hδ, H⟩ := Γ'.arc_start (A a).1
      refine ⟨δ, hδ, fun s hs z hz t ht => Subtype.ext ?_⟩
      show (r _ (Γ'.arc (A a).1 (s, 1 + t, z))).1 = (r _ (Γ'.coupon (A a).1.1 _)).1
      rw [H s hs z hz t ht]
      rfl
    arc_end := fun a => by
      obtain ⟨δ, hδ, H⟩ := Γ'.arc_end (A a).1
      refine ⟨δ, hδ, fun s hs z hz t ht => Subtype.ext ?_⟩
      have key : ∀ d : Γ'.Arc, d = Γ'.perm (A a).1 →
          Γ'.arc (A a).1 (s, t, z) = Γ'.coupon d.1 (portPlace (Γ'.size d.1) d.2 s, 1 + 3 * t, z) := by
        rintro _ rfl
        exact H s hs z hz t ht
      show (r _ (Γ'.arc (A a).1 (s, t, z))).1 = (r _ (Γ'.coupon (ρ (π a).1).1 _)).1
      rw [key _ (hA a)]
      rfl
    coupon_disjoint := fun c c' h => disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      exact (Γ'.coupon_disjoint _ _ fun e' => h (ρ.injective (Subtype.ext e'))).ne_of_mem
        (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
        ((vc c p hp).symm.trans ((congrArg Subtype.val e).symm.trans (vc c' q hq))))
    arc_disjoint := fun a a' h => disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      exact (Γ'.arc_disjoint _ _ fun e' => h (A.injective (Subtype.ext e'))).ne_of_mem
        (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
        ((va a p hp).symm.trans ((congrArg Subtype.val e).symm.trans (va a' q hq))))
    arc_coupon := fun a c p hp q hq h => by
      rcases Γ'.arc_coupon (A a).1 (ρ c).1 p hp q hq
        ((va a p hp).symm.trans ((congrArg Subtype.val h).trans (vc c q hq))) with ⟨h₁, hd⟩ | ⟨h₀, hd⟩
      · exact Or.inl ⟨h₁, ρ.injective (Subtype.ext hd)⟩
      · refine Or.inr ⟨h₀, ρ.injective (Subtype.ext (hd.trans ?_))⟩
        exact congrArg Sigma.fst (hA a).symm }
  have hmem : ∀ y : Z.W, y ∈ Γ.supportᶜ → y.1 ∈ Γ'.supportᶜ := by
    intro y hy h
    rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h <;>
      obtain ⟨c, ⟨s₀, t, z⟩, hp, e⟩ := h
    · obtain ⟨hs, ht, rfl : z = 0⟩ := hp
      have hq : (s₀, t, (0 : ℝ)) ∈ box := ⟨hs, ht, by norm_num⟩
      have hc : s c := hside _ (Γ'.isBoxEmbedding_coupon c) _ hq _ hmid (e.symm ▸ y.2)
      refine hy (Or.inl (mem_iUnion.2 ⟨ρ.symm ⟨c, hc⟩, _, ⟨hs, ht, mem_singleton _⟩, Subtype.ext ?_⟩))
      refine (vc _ _ hq).trans ?_
      rw [ρ.apply_symm_apply]
      exact e
    · obtain ⟨rfl : s₀ = 1 / 2, ht, rfl : z = 0⟩ := hp
      have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
      have hc : s c.1 := (hstart c).2 (hside _ (Γ'.isBoxEmbedding_arc c) _ hq _
        ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ (e.symm ▸ y.2))
      refine hy (Or.inr (mem_iUnion.2 ⟨A.symm ⟨c, hc⟩, _, ⟨mem_singleton _, ht, mem_singleton _⟩, Subtype.ext ?_⟩))
      refine (va _ _ hq).trans ?_
      rw [A.apply_symm_apply]
      exact e
  let map : C(↥Γ.supportᶜ, X) := P.map.comp
    ⟨fun y => ⟨y.1.1, hmem y.1 y.2⟩,
      ((continuous_subtype_val (p := fun y => y ∈ V)).comp continuous_subtype_val).subtype_mk _⟩
  have hoff : ∀ y : Z.W, y.1 ∈ Γ'.supportᶜ → y ∈ Γ.supportᶜ := by
    intro y hy h
    rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h <;>
      obtain ⟨c, ⟨s₀, t, z⟩, hp, rfl⟩ := h
    · obtain ⟨hs, ht, rfl : z = 0⟩ := hp
      exact hy ((vc c _ ⟨hs, ht, by norm_num⟩).symm ▸
        Or.inl (mem_iUnion.2 ⟨_, _, ⟨hs, ht, mem_singleton _⟩, rfl⟩))
    · obtain ⟨rfl : s₀ = 1 / 2, ht, rfl : z = 0⟩ := hp
      exact hy ((va c _ ⟨by norm_num, ht, by norm_num⟩).symm ▸
        Or.inr (mem_iUnion.2 ⟨_, _, ⟨mem_singleton _, ht, mem_singleton _⟩, rfl⟩))
  obtain ⟨u, hu⟩ := exists_isPartsColouring (fun _ : Unit => P) Γ map
    (fun c => ⟨(), (ρ c).1⟩) (fun _ => rfl)
    (fun a => congrArg (Sigma.mk (β := fun _ : Unit => Γ'.Arc) ()) (hA a))
    (fun c p hp h => ⟨hoff _ ((vc c p hp).symm ▸ h), congrArg P.map (Subtype.ext (vc c p hp))⟩)
    (fun a p hp h => ⟨hoff _ ((va a p hp).symm ▸ h), congrArg P.map (Subtype.ext (va a p hp))⟩)
  refine ⟨Γ, map, fun p _ _ => h₁.elim p, u, {
    index := fun c => (ρ c).1
    index_injective := Subtype.val_injective.comp ρ.injective
    size_eq := fun _ => rfl
    perm_eq := fun a => (hA a).symm
    coupon_eq := fun c p hp => (vc c p hp).symm
    arc_eq := fun a p hp => (va a p hp).symm
    map_eq := fun _ _ _ => rfl
    arcTrack_eq := fun a t => (hu.arcTrack_eq a t).symm
    couponTrack_eq := fun c t => (hu.couponTrack_eq c t).symm
    colour_eq := fun a => (hu.colour_eq a).symm
    hom_eq := fun c => ?_ }, ?_⟩
  · obtain ⟨h, h', e⟩ := hu.hom_eq c
    exact ⟨h.symm, h'.symm, by rw [e]; simp⟩
  · ext c
    constructor
    · rintro ⟨d, rfl⟩
      exact (ρ d).2
    · exact fun hc => ⟨ρ.symm ⟨c, hc⟩, congrArg Subtype.val (ρ.apply_symm_apply ⟨c, hc⟩)⟩

/-- Three empty X-manifolds form a disjoint union. -/
def emptyUnion {Y : Type*} [TopologicalSpace Y] {y : Y} {M N L : XManifold.{0} Y y 2}
    (hM : IsEmpty M.M) (hN : IsEmpty N.M) (hL : IsEmpty L.M) : M.DisjointUnion N L where
  i m := hM.elim m
  j m := hN.elim m
  isLocalDiffeomorph_i m := hM.elim m
  isLocalDiffeomorph_j m := hN.elim m
  injective_i m := hM.elim m
  injective_j m := hN.elim m
  isPreserving_i m := hM.elim m
  isPreserving_j m := hN.elim m
  isCompl_range := ⟨disjoint_left.2 fun l => hL.elim l,
    codisjoint_iff.2 (eq_univ_of_forall fun l => hL.elim l)⟩
  basepoints := Set.ext fun l => hL.elim l
  charMap_i m := hM.elim m
  charMap_j m := hN.elim m

/-- The inclusion of a part preserves the chart signs. -/
theorem isPreserving_val (Z : XCobordism.{0} PUnit.{1} PUnit.unit 2) (h₀ : IsEmpty Z.base₀.M)
    (h₁ : IsEmpty Z.base₁.M) (V : TopologicalSpace.Opens Z.W) (hV : IsClosed (V : Set Z.W)) :
    (restrictClosed Z h₀ h₁ V hV).orientation.IsPreserving Z.orientation
      (Subtype.val : ↥V → Z.W) := fun y => by
  refine (((restrictClosed Z h₀ h₁ V hV).orientation.preservesAt_toOrientation_iff
    Z.orientation y)).1 ?_
  exact Z.orientation.toOrientation.restrictOpens_preserves V y

/-- **A closed filling is the disjoint union of an open and closed part and of its complement.** -/
theorem exists_split (P : Filling S φ) (h : IsEmpty P.surface.M)
    (V : TopologicalSpace.Opens P.bare.W) (hV : IsClosed (V : Set P.bare.W)) :
    ∃ (P₁ P₂ : Filling S φ) (D₀ : XCobordism.DisjointUnion P₁.bare P₂.bare P.bare)
      (D₁ : XManifold.DisjointUnion P₁.surface P₂.surface P.surface)
      (F : P₁.GraphImage P D₀.i) (F' : P₂.GraphImage P D₀.j),
      IsEmpty P₁.surface.M ∧ IsEmpty P₂.surface.M ∧
      (∀ m, D₁.i m = D₀.base₁.i m) ∧ (∀ m, D₁.j m = D₀.base₁.j m) ∧
      IsCompl (range F.index) (range F'.index) ∧ range D₀.i = V := by
  have h₁ : IsEmpty P.bare.base₁.M := h
  let V' : TopologicalSpace.Opens P.bare.W := ⟨(V : Set P.bare.W)ᶜ, hV.isOpen_compl⟩
  have hV' : IsClosed (V' : Set P.bare.W) := isClosed_compl_iff.2 V.2
  obtain ⟨Γ₁, map₁, hmap₁, u₁, F₁, hF₁⟩ := exists_filling_restrict P h₁ V hV
  obtain ⟨Γ₂, map₂, hmap₂, u₂, F₂, hF₂⟩ := exists_filling_restrict P h₁ V' hV'
  let Z₁ := restrictClosed P.bare P.isEmpty₀ h₁ V hV
  let Z₂ := restrictClosed P.bare P.isEmpty₀ h₁ V' hV'
  let D₀ : XCobordism.DisjointUnion Z₁ Z₂ P.bare :=
    { i := Subtype.val
      j := Subtype.val
      isLocalDiffeomorph_i := Manifold.isLocalDiffeomorph_subtype_val V
      isLocalDiffeomorph_j := Manifold.isLocalDiffeomorph_subtype_val V'
      injective_i := Subtype.val_injective
      injective_j := Subtype.val_injective
      isPreserving_i := isPreserving_val P.bare P.isEmpty₀ h₁ V hV
      isPreserving_j := isPreserving_val P.bare P.isEmpty₀ h₁ V' hV'
      isCompl_range :=
        (congrArg₂ IsCompl (Subtype.range_coe (s := (V : Set P.bare.W)))
          (Subtype.range_coe (s := (V : Set P.bare.W)ᶜ))).mpr isCompl_compl
      charMap_i := fun _ => Subsingleton.elim _ _
      charMap_j := fun _ => Subsingleton.elim _ _
      base₀ := emptyUnion P.isEmpty₀ P.isEmpty₀ P.isEmpty₀
      base₁ := emptyUnion h₁ h₁ h₁
      incl₀_i := fun m => P.isEmpty₀.elim m
      incl₀_j := fun m => P.isEmpty₀.elim m
      incl₁_i := fun m => h₁.elim m
      incl₁_j := fun m => h₁.elim m }
  refine ⟨⟨Z₁, P.isEmpty₀, Γ₁, map₁, hmap₁, u₁⟩, ⟨Z₂, P.isEmpty₀, Γ₂, map₂, hmap₂, u₂⟩, D₀,
    emptyUnion h₁ h₁ h₁, F₁, F₂, h₁, h₁, fun m => h₁.elim m, fun m => h₁.elim m, ?_,
    Subtype.range_coe⟩
  rw [hF₁, hF₂]
  exact isCompl_compl

end FieldTheoryResults.HQFTUnique

end
