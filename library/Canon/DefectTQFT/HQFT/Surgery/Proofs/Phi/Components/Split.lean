/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Components.Part
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.ClosedSplit

/-!
# Fillings split along open and closed parts

A filling, with boundary or without, is the disjoint union of its fillings by an open and closed
part and by the complementary part.  With the direct sum of Lagrangian subspaces of the two parts
of the boundary it is a disjoint union of extended fillings.

## Main results

* `ShortProofs.SurgeryHQFT.exists_filling_part`: the filling by a part.
* `ShortProofs.SurgeryHQFT.exists_filling_split`: the decomposition.
* `ShortProofs.SurgeryHQFT.exists_extended_split`: the decomposition of extended fillings.
-/

open Set Topology CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.HQFTUnique AlgebraicTopology
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- The middle of a box lies in it. -/
theorem boxMiddle_mem : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- A box lies on one side of an open and closed set. -/
theorem box_mem_iff {W : HQFT.Cobordism.{0} 2} {e : ℝ × ℝ × ℝ → W.W} (he : IsBoxEmbedding W e)
    {V : Set W.W} (hV : IsClopen V) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box) :
    e p ∈ V ↔ e q ∈ V := by
  obtain ⟨U, -, hU, hsm, -⟩ := he
  have hc := (isPreconnected_Icc.prod (isPreconnected_Icc.prod isPreconnected_Icc)).image e
    (hsm.continuousOn.mono hU)
  exact ⟨fun h => hc.subset_isClopen hV ⟨_, mem_image_of_mem e hp, h⟩ (mem_image_of_mem e hq),
    fun h => hc.subset_isClopen hV ⟨_, mem_image_of_mem e hq, h⟩ (mem_image_of_mem e hp)⟩

variable {Z : XCobordism.{0} PUnit.{1} PUnit.unit 2} {V : TopologicalSpace.Opens Z.W}

/-- A box inside a part is a box of the part. -/
theorem exists_isBoxEmbedding_part (hV : IsClosed (V : Set Z.W)) {e : ℝ × ℝ × ℝ → Z.W}
    (he : IsBoxEmbedding Z.toCobordism e) (hin : ∀ p ∈ box, e p ∈ V) :
    ∃ e' : ℝ × ℝ × ℝ → ↥V, IsBoxEmbedding (partCobordism Z V hV).toCobordism e' ∧
      ∀ p, e p ∈ V → (e' p : Z.W) = e p := by
  classical
  let e' : ℝ × ℝ × ℝ → ↥V := fun p =>
    if h : e p ∈ V then ⟨e p, h⟩ else ⟨_, hin _ boxMiddle_mem⟩
  have hval : ∀ p, e p ∈ V → (e' p : Z.W) = e p := fun p h => by simp [e', h]
  obtain ⟨U, hU, hbU, hsm, hi, hm, hpres⟩ := he
  have hU' : IsOpen (U ∩ e ⁻¹' V) := hsm.continuousOn.isOpen_inter_preimage hU V.2
  have hsm' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ e' (U ∩ e ⁻¹' V) := fun p hp =>
    Manifold.contMDiffWithinAt_opens_iff.2
      (((hsm p hp.1).mono inter_subset_left).congr (fun q hq => hval q hq.2) (hval p hp.2))
  have : IsManifold (𝓡∂ (2 + 1)) 1 ↥V := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨e', ⟨_, hU', fun p hp => ⟨hbU hp, hin p hp⟩, hsm', fun p hp q hq h => hi hp.1 hq.1 ?_,
    fun p hp => ?_, fun p hp => ?_⟩, hval⟩
  · rw [← hval p hp.2, ← hval q hq.2]
    exact congrArg Subtype.val h
  · refine (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val).2 ?_
    rw [hval p hp.2]
    exact hm hp.1
  · have hsmV := (hsm'.contMDiffAt (hU'.mem_nhds hp)).mdifferentiableAt (by simp)
    show (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (Z.orientation.toOrientation.restrictOpens V) e' p
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : ↥V → Z.W))
      (Z.orientation.toOrientation.restrictOpens_preserves V _) ?_
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hsmV
    refine (hpres p hp.1).congr_of_eventuallyEq ?_
    filter_upwards [hU'.mem_nhds hp] with q hq
    exact (hval q hq.2).symm

/-- The coupons and arcs of a graph in an open and closed part form a graph there. -/
theorem exists_graph_part (Γ : RibbonGraph Z.toCobordism) (hV : IsClosed (V : Set Z.W)) :
    ∃ (Γ' : RibbonGraph (partCobordism Z V hV).toCobordism)
      (ρ : Fin Γ'.coupons → Fin Γ.coupons) (hs : ∀ c, Γ'.size c = Γ.size (ρ c)),
      Function.Injective ρ ∧
      range ρ = {c | Γ.coupon c (1 / 2, 1 / 2, 0) ∈ V} ∧
      (∀ a : Γ'.Arc, Γ.perm ⟨ρ a.1, Fin.cast (hs a.1) a.2⟩ =
        ⟨ρ (Γ'.perm a).1, Fin.cast (hs _) (Γ'.perm a).2⟩) ∧
      (∀ c, ∀ p ∈ box, (Γ'.coupon c p).1 = Γ.coupon (ρ c) p) ∧
      ∀ a : Γ'.Arc, ∀ p ∈ box, (Γ'.arc a p).1 = Γ.arc ⟨ρ a.1, Fin.cast (hs a.1) a.2⟩ p := by
  classical
  have hclop : IsClopen (V : Set Z.W) := ⟨hV, V.2⟩
  let s : Fin Γ.coupons → Prop := fun c => Γ.coupon c (1 / 2, 1 / 2, 0) ∈ V
  have hcoupon : ∀ c, ∀ p ∈ box, s c ↔ Γ.coupon c p ∈ V := fun c p hp =>
    box_mem_iff (Γ.isBoxEmbedding_coupon c) hclop boxMiddle_mem hp
  have hport : ∀ a : Γ.Arc, portPlace (Γ.size a.1) a.2 (1 / 2) ∈ Icc (0 : ℝ) 1 := Γ.portPlace_mem
  have hstart : ∀ a : Γ.Arc, ∀ p ∈ box, s a.1 ↔ Γ.arc a p ∈ V := by
    intro a p hp
    obtain ⟨δ, hδ, H⟩ := Γ.arc_start a
    have e := H (1 / 2) (by norm_num) 0 (by norm_num) 0 (by simpa using hδ)
    rw [add_zero, mul_zero] at e
    have h : s a.1 ↔ Γ.arc a (1 / 2, 1, 0) ∈ (V : Set Z.W) := by
      rw [e]
      exact hcoupon _ _ ⟨hport a, by norm_num, by norm_num⟩
    refine h.trans
      (box_mem_iff (Γ.isBoxEmbedding_arc a) hclop (p := (1 / 2, 1, 0))
        ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩ hp)
  have hperm : ∀ a : Γ.Arc, s (Γ.perm a).1 ↔ s a.1 := by
    intro a
    obtain ⟨δ, hδ, H⟩ := Γ.arc_end a
    have e := H (1 / 2) (by norm_num) 0 (by norm_num) 0 (by simpa using hδ)
    rw [mul_zero, add_zero] at e
    rw [hstart a (1 / 2, 0, 0) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      by norm_num⟩, e]
    exact hcoupon _ _ ⟨hport _, by norm_num, by norm_num⟩
  let ρ : Fin (Fintype.card {c // s c}) ≃ {c // s c} := (Fintype.equivFin _).symm
  let A : (Σ c, Fin (Γ.size (ρ c).1)) ≃ {a : Γ.Arc // s a.1} :=
    (Equiv.sigmaCongrLeft (β := fun d : {c // s c} => Fin (Γ.size d.1)) ρ).trans
      (Equiv.subtypeSigmaEquiv (fun c => Fin (Γ.size c)) s).symm
  let π : Equiv.Perm (Σ c, Fin (Γ.size (ρ c).1)) :=
    A.trans ((Γ.perm.subtypePerm fun a => hperm a).trans A.symm)
  have hA : ∀ a, (A (π a)).1 = Γ.perm (A a).1 := fun a => by
    show (A (A.symm _)).1 = _
    rw [A.apply_symm_apply]
    rfl
  choose cpn hcpn vc' using fun c => exists_isBoxEmbedding_part hV
    (Γ.isBoxEmbedding_coupon (ρ c).1) fun p hp => (hcoupon _ p hp).1 (ρ c).2
  choose arc harc va' using fun a : Σ c, Fin (Γ.size (ρ c).1) => exists_isBoxEmbedding_part hV
    (Γ.isBoxEmbedding_arc (A a).1) fun p hp => (hstart _ p hp).1 (A a).2
  have vc : ∀ c, ∀ p ∈ box, (cpn c p).1 = Γ.coupon (ρ c).1 p := fun c p hp =>
    vc' c p ((hcoupon _ p hp).1 (ρ c).2)
  have va : ∀ a, ∀ p ∈ box, (arc a p).1 = Γ.arc (A a).1 p := fun a p hp =>
    va' a p ((hstart _ p hp).1 (A a).2)
  have hbox : ∀ (n i : ℕ), i < n → ∀ s ∈ Icc (0 : ℝ) 1, portPlace n i s ∈ Icc (0 : ℝ) 1 := by
    intro n i h s hs
    have h' : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h
    have h'' : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    exact ⟨div_nonneg (by linarith [hs.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hs.2])⟩
  refine ⟨{
    coupons := Fintype.card {c // s c}
    size := fun c => Γ.size (ρ c).1
    size_pos := fun c => Γ.size_pos _
    perm := π
    coupon := cpn
    arc := arc
    isBoxEmbedding_coupon := hcpn
    isBoxEmbedding_arc := harc
    arc_start := ?_
    arc_end := ?_
    coupon_disjoint := fun c c' h => disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      exact (Γ.coupon_disjoint _ _ fun e' => h (ρ.injective (Subtype.ext e'))).ne_of_mem
        (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
        ((vc c p hp).symm.trans ((congrArg Subtype.val e).symm.trans (vc c' q hq))))
    arc_disjoint := fun a a' h => disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      exact (Γ.arc_disjoint _ _ fun e' => h (A.injective (Subtype.ext e'))).ne_of_mem
        (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
        ((va a p hp).symm.trans ((congrArg Subtype.val e).symm.trans (va a' q hq))))
    arc_coupon := ?_ },
    fun c => (ρ c).1, fun _ => rfl, Subtype.val_injective.comp ρ.injective, ?_,
    fun a => (hA a).symm, vc, va⟩
  · intro a
    obtain ⟨δ, hδ, H⟩ := Γ.arc_start (A a).1
    refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), fun s hs z hz t ht => Subtype.ext ?_⟩
    have he := H s hs z hz t (lt_of_lt_of_le ht (min_le_left _ _))
    obtain ⟨t₀, t₁⟩ := abs_lt.1 (lt_of_lt_of_le ht (min_le_right _ _))
    have hin : Γ.arc (A a).1 (s, 1 + t, z) ∈ V := by
      rcases le_total t 0 with h | h
      · exact (hstart _ _ ⟨hs, ⟨by linarith, by linarith⟩, hz⟩).1 (A a).2
      · rw [he]
        exact (hcoupon _ _ ⟨hbox _ _ (A a).1.2.isLt s hs, ⟨by linarith, by linarith⟩, hz⟩).1
          (A a).2
    exact ((va' a _ hin).trans he).trans (vc' a.1 _ (he ▸ hin)).symm
  · intro a
    obtain ⟨δ, hδ, H⟩ := Γ.arc_end (A a).1
    refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), fun s hs z hz t ht => Subtype.ext ?_⟩
    obtain ⟨t₀, t₁⟩ := abs_lt.1 (lt_of_lt_of_le ht (min_le_right _ _))
    have key : ∀ d : Γ.Arc, d = Γ.perm (A a).1 →
        Γ.arc (A a).1 (s, t, z) = Γ.coupon d.1 (portPlace (Γ.size d.1) d.2 s, 1 + 3 * t, z) := by
      rintro _ rfl
      exact H s hs z hz t (lt_of_lt_of_le ht (min_le_left _ _))
    have he := key _ (hA a)
    have hin : Γ.arc (A a).1 (s, t, z) ∈ V := by
      rcases le_total 0 t with h | h
      · exact (hstart _ _ ⟨hs, ⟨by linarith, by linarith⟩, hz⟩).1 (A a).2
      · rw [he]
        exact (hcoupon _ _ ⟨hbox _ _ (A (π a)).1.2.isLt s hs, ⟨by linarith, by linarith⟩, hz⟩).1
          (A (π a)).2
    exact ((va' a _ hin).trans he).trans (vc' (π a).1 _ (he ▸ hin)).symm
  · intro a c p hp q hq h
    rcases Γ.arc_coupon (A a).1 (ρ c).1 p hp q hq
      ((va a p hp).symm.trans ((congrArg Subtype.val h).trans (vc c q hq))) with ⟨h₁, hd⟩ | ⟨h₀, hd⟩
    · exact Or.inl ⟨h₁, ρ.injective (Subtype.ext hd)⟩
    · refine Or.inr ⟨h₀, ρ.injective (Subtype.ext (hd.trans ?_))⟩
      exact congrArg Sigma.fst (hA a).symm
  · ext c
    constructor
    · rintro ⟨d, rfl⟩
      exact (ρ d).2
    · exact fun hc => ⟨ρ.symm ⟨c, hc⟩, congrArg Subtype.val (ρ.apply_symm_apply ⟨c, hc⟩)⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The incoming base of a part of a filling is empty. -/
theorem isEmpty_part₀ (P : Filling S φ) (V : TopologicalSpace.Opens P.bare.W)
    (hV : IsClosed (V : Set P.bare.W)) : IsEmpty (partCobordism P.bare V hV).base₀.M :=
  ⟨fun m => P.isEmpty₀.elim m.1⟩

/-- **An open and closed part of a filling is a filling**, with the coupons in it. -/
theorem exists_filling_part (P : Filling S φ) (V : TopologicalSpace.Opens P.bare.W)
    (hV : IsClosed (V : Set P.bare.W)) :
    ∃ (Γ : RibbonGraph (partCobordism P.bare V hV).toCobordism) (map : C(↥Γ.supportᶜ, X))
      (hmap : ∀ p ∈ (partCobordism P.bare V hV).base₁.basepoints,
        ∀ h : (partCobordism P.bare V hV).incl₁ p ∈ Γ.supportᶜ,
          map ⟨(partCobordism P.bare V hV).incl₁ p, h⟩ = x)
      (u : Colouring S φ Γ map)
      (F : Filling.GraphImage
        ⟨partCobordism P.bare V hV, isEmpty_part₀ P V hV, Γ, map, hmap, u⟩ P
        (Subtype.val : ↥V → P.bare.W)),
      range F.index = {c | P.graph.coupon c (1 / 2, 1 / 2, 0) ∈ V} := by
  classical
  obtain ⟨Γ, ρ, hs, hinj, hrange, hperm, hc, ha⟩ := exists_graph_part P.graph hV
  have hmem : ∀ y : ↥V, y ∈ Γ.supportᶜ → y.1 ∈ P.graph.supportᶜ := by
    intro y hy h
    have hclop : IsClopen (V : Set P.bare.W) := ⟨hV, V.2⟩
    rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h <;>
      obtain ⟨c, ⟨s₀, t, z⟩, hp, e⟩ := h
    · obtain ⟨hs₀, ht, rfl : z = 0⟩ := hp
      have hq : (s₀, t, (0 : ℝ)) ∈ box := ⟨hs₀, ht, by norm_num⟩
      obtain ⟨d, rfl⟩ : c ∈ range ρ := hrange ▸
        (box_mem_iff (P.graph.isBoxEmbedding_coupon c) hclop hq boxMiddle_mem).1 (e.symm ▸ y.2)
      exact hy (Or.inl (mem_iUnion.2 ⟨d, _, ⟨hs₀, ht, mem_singleton _⟩,
        Subtype.ext ((hc d _ hq).trans e)⟩))
    · obtain ⟨rfl : s₀ = 1 / 2, ht, rfl : z = 0⟩ := hp
      have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
      obtain ⟨δ, hδ, H⟩ := P.graph.arc_start c
      have e' := H (1 / 2) (by norm_num) 0 (by norm_num) 0 (by simpa using hδ)
      rw [add_zero, mul_zero] at e'
      have h1 : P.graph.arc c (1 / 2, 1, 0) ∈ V := (box_mem_iff (P.graph.isBoxEmbedding_arc c)
        hclop hq ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩).1
          (e.symm ▸ y.2)
      rw [e'] at h1
      obtain ⟨d, hd⟩ : c.1 ∈ range ρ := hrange ▸ (box_mem_iff (P.graph.isBoxEmbedding_coupon c.1)
        hclop ⟨P.graph.portPlace_mem c, by norm_num, by norm_num⟩ boxMiddle_mem).1 h1
      obtain ⟨c, l⟩ := c
      subst hd
      exact hy (Or.inr (mem_iUnion.2 ⟨⟨d, Fin.cast (hs d).symm l⟩, _,
        ⟨mem_singleton _, ht, mem_singleton _⟩, Subtype.ext ((ha _ _ hq).trans e)⟩))
  have hoff : ∀ y : ↥V, y.1 ∈ P.graph.supportᶜ → y ∈ Γ.supportᶜ := by
    intro y hy h
    rcases h with h | h <;>
      obtain ⟨c, ⟨s₀, t, z⟩, hp, rfl⟩ := mem_iUnion.1 h
    · obtain ⟨hs₀, ht, rfl : z = 0⟩ := hp
      exact hy ((hc c _ ⟨hs₀, ht, by norm_num⟩).symm ▸
        Or.inl (mem_iUnion.2 ⟨_, _, ⟨hs₀, ht, mem_singleton _⟩, rfl⟩))
    · obtain ⟨rfl : s₀ = 1 / 2, ht, rfl : z = 0⟩ := hp
      exact hy ((ha c _ ⟨by norm_num, ht, by norm_num⟩).symm ▸
        Or.inr (mem_iUnion.2 ⟨_, _, ⟨mem_singleton _, ht, mem_singleton _⟩, rfl⟩))
  let map : C(↥Γ.supportᶜ, X) := P.map.comp
    ⟨fun y => ⟨y.1.1, hmem y.1 y.2⟩,
      ((continuous_subtype_val (p := fun y => y ∈ V)).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨u, hu⟩ := exists_isPartsColouring (fun _ : Unit => P) Γ map
    (fun c => ⟨(), ρ c⟩) hs
    (fun a => congrArg (Sigma.mk (β := fun _ : Unit => P.graph.Arc) ()) (hperm a).symm)
    (fun c p hp h => ⟨hoff _ ((hc c p hp).symm ▸ h), congrArg P.map (Subtype.ext (hc c p hp))⟩)
    (fun a p hp h => ⟨hoff _ ((ha a p hp).symm ▸ h), congrArg P.map (Subtype.ext (ha a p hp))⟩)
  refine ⟨Γ, map, fun p hp _ => P.map_basepoint p.1 hp _, u, {
    index := ρ
    index_injective := hinj
    size_eq := hs
    perm_eq := hperm
    coupon_eq := fun c p hp => (hc c p hp).symm
    arc_eq := fun a p hp => (ha a p hp).symm
    map_eq := fun _ _ _ => rfl
    arcTrack_eq := fun a t => (hu.arcTrack_eq a t).symm
    couponTrack_eq := fun c t => (hu.couponTrack_eq c t).symm
    colour_eq := fun a => (hu.colour_eq a).symm
    hom_eq := fun c => ?_ }, hrange⟩
  obtain ⟨h, h', e⟩ := hu.hom_eq c
  exact ⟨h.symm, h'.symm, by rw [e]; simp⟩

/-- **A filling is the disjoint union of its parts by an open and closed set and by its
complement.** -/
theorem exists_filling_split (P : Filling S φ) (V : TopologicalSpace.Opens P.bare.W)
    (hV : IsClosed (V : Set P.bare.W)) :
    ∃ (P₁ P₂ : Filling S φ) (D₀ : XCobordism.DisjointUnion P₁.bare P₂.bare P.bare)
      (D₁ : XManifold.DisjointUnion P₁.surface P₂.surface P.surface)
      (F : P₁.GraphImage P D₀.i) (F' : P₂.GraphImage P D₀.j),
      (∀ m, D₁.i m = D₀.base₁.i m) ∧ (∀ m, D₁.j m = D₀.base₁.j m) ∧
      IsCompl (range F.index) (range F'.index) ∧ range D₀.i = V := by
  obtain ⟨Γ₁, map₁, hmap₁, u₁, F₁, hF₁⟩ := exists_filling_part P V hV
  obtain ⟨Γ₂, map₂, hmap₂, u₂, F₂, hF₂⟩ :=
    exists_filling_part P (otherPart P.bare V hV) (isClosed_otherPart P.bare V hV)
  let P₁ : Filling S φ := ⟨_, isEmpty_part₀ P V hV, Γ₁, map₁, hmap₁, u₁⟩
  let P₂ : Filling S φ := ⟨_, isEmpty_part₀ P _ _, Γ₂, map₂, hmap₂, u₂⟩
  let D := (partUnion P.bare V hV).base₁
  let D₁ : XManifold.DisjointUnion P₁.surface P₂.surface P.surface :=
    { i := D.i
      j := D.j
      isLocalDiffeomorph_i := D.isLocalDiffeomorph_i
      isLocalDiffeomorph_j := D.isLocalDiffeomorph_j
      injective_i := D.injective_i
      injective_j := D.injective_j
      isPreserving_i := D.isPreserving_i
      isPreserving_j := D.isPreserving_j
      isCompl_range := D.isCompl_range
      basepoints := D.basepoints
      charMap_i := fun m => F₁.map_eq _ (P₁.incl₁_mem m) (P.incl₁_mem m.1)
      charMap_j := fun m => F₂.map_eq _ (P₂.incl₁_mem m) (P.incl₁_mem m.1) }
  refine ⟨P₁, P₂, partUnion P.bare V hV, D₁, F₁, F₂, fun _ => rfl, fun _ => rfl, ?_,
    Subtype.range_coe⟩
  rw [hF₁, hF₂]
  exact isCompl_compl

/-- **An extended filling with the direct sum of Lagrangian subspaces of two parts is their
disjoint union.** -/
theorem exists_extended_split (P : Filling S φ) (V : TopologicalSpace.Opens P.bare.W)
    (hV : IsClosed (V : Set P.bare.W)) :
    ∃ (P₁ P₂ P' : ExtendedFilling S φ) (_ : P'.toFilling = P)
      (D₀ : XCobordism.DisjointUnion P₁.toFilling.bare P₂.toFilling.bare P'.toFilling.bare)
      (D₁ : P₁.surface.DisjointUnion P₂.surface P'.surface)
      (F : P₁.toFilling.GraphImage P'.toFilling D₀.i)
      (F' : P₂.toFilling.GraphImage P'.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) ∧
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) ∧
      IsCompl (range F.index) (range F'.index) ∧ P'.weight = P₁.weight + P₂.weight ∧
      (Nonempty P₁.toFilling.bare.W ↔ (V : Set P.bare.W).Nonempty) ∧
      (Nonempty P₂.toFilling.bare.W ↔ (V : Set P.bare.W)ᶜ.Nonempty) := by
  obtain ⟨P₁, P₂, D₀, D₁, F, F', hi, hj, hc, hr⟩ := exists_filling_split P V hV
  obtain ⟨Q₁, rfl, hn₁⟩ := exists_extendedFilling P₁ 0
  obtain ⟨Q₂, rfl, hn₂⟩ := exists_extendedFilling P₂ 0
  refine ⟨Q₁, Q₂, ⟨P, _, isLagrangianB_union Q₁.surface Q₂.surface
      P.surface D₁, 0⟩, rfl, D₀,
    ⟨D₁, rfl⟩, F, F', hi, hj, hc, ?_, ?_, ?_⟩
  · rw [hn₁, hn₂, add_zero]
  · rw [← hr, range_nonempty_iff_nonempty]
  · rw [← hr, D₀.isCompl_range.compl_eq, range_nonempty_iff_nonempty]

end ShortProofs.SurgeryHQFT

end
