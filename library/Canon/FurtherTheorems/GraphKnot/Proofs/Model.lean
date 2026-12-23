/-
The piece next to a knot, embedded again so that solid tori are left.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainDisc
import Canon.FurtherTheorems.GraphKnot.Proofs.PushOut
import Canon.FurtherTheorems.GraphKnot.Proofs.Root
import Canon.FurtherTheorems.GraphKnot.Proofs.SeifertModel

/-!
# The piece next to the knot in standard form

The domain about a knot that is cut off by incompressible tori embeds again in the 3-sphere with
solid tori as what is left.  The knot and the cores of the solid tori then form a link with Seifert
fibred complement, which is carried to one of the standard links.

## Main definitions

* `FurtherTheorems.GraphKnot.IsRefilled L U c j s`

## Main results

* `FurtherTheorems.GraphKnot.IsRefilled.exists_homeomorph`: the domain is the complement of the cores.
* `FurtherTheorems.GraphKnot.IsRoot.exists_isRefilled_standard`
-/

noncomputable section

open Set Topology Metric Function
open Canon Canon.SphereThree
open Manifold3 (SeifertFibration)
open scoped Function

namespace FurtherTheorems.GraphKnot

variable {κ : Type*} {L U : Set SphereThree} {c : κ → Torus × ℝ → SphereThree}
  {V : κ → Set SphereThree}

/-- The closed domain is bounded by the tori. -/
theorem IsRoot.mem_closure (h : IsRoot L U c V) {x : SphereThree} :
    x ∈ closure U ↔ x ∈ U ∨ ∃ i, x ∈ range fun y => c i (y, 0) := by
  constructor
  · intro hx
    refine or_iff_not_imp_left.2 fun hxU => ?_
    rw [← h.compl_iUnion_side, mem_compl_iff, not_not, mem_iUnion] at hxU
    obtain ⟨i, hi⟩ := hxU
    refine ⟨i, h.frontier_side_subset i ⟨subset_closure hi, fun hint => ?_⟩⟩
    obtain ⟨y, hy, hyU⟩ := _root_.mem_closure_iff.1 hx _ isOpen_interior hint
    rw [← h.compl_iUnion_side] at hyU
    exact hyU (mem_iUnion.2 ⟨i, interior_subset hy⟩)
  · rintro (hx | ⟨i, y, rfl⟩)
    · exact subset_closure hx
    · exact (h.mem_closure_iff i _).2 le_rfl

/-- The tori do not meet the domain. -/
theorem IsRoot.level_notMem (h : IsRoot L U c V) (i : κ) (y : Torus) : c i (y, 0) ∉ U :=
    fun hy => by
  rw [← h.compl_iUnion_side] at hy
  exact hy (mem_iUnion.2 ⟨i, (h.mem_side_iff i _).2 le_rfl⟩)

/-- The map `j` embeds the closure of `U` again in the 3-sphere, and the rest of the sphere is
filled by the open unit parts of the disjoint open solid tori `s i`, which miss the image of `L`. -/
structure IsRefilled (L U : Set SphereThree) (c : κ → Torus × ℝ → SphereThree)
    (j : C(closure U, SphereThree)) (s : κ → Circle × ℂ → SphereThree) : Prop where
  /-- The map is an embedding. -/
  isEmbedding : IsEmbedding j
  /-- The solid tori are embedded. -/
  isOpenEmbedding : ∀ i, IsOpenEmbedding (s i)
  /-- The solid tori are disjoint. -/
  disjoint : Pairwise (Disjoint on fun i => range (s i))
  /-- The solid tori miss the image of `L`. -/
  disjoint_image : ∀ i, Disjoint (range (s i)) (j '' (Subtype.val ⁻¹' L))
  /-- The solid tori of radius one fill the rest of the sphere. -/
  range_eq : range j = (⋃ i, s i '' {p | ‖p.2‖ < 1})ᶜ
  /-- The boundary of each solid torus of radius one is the image of the torus `c i`. -/
  torus_eq : ∀ i, (range fun y : Torus => s i (y.1, (y.2 : ℂ))) =
    j '' (Subtype.val ⁻¹' range fun y => c i (y, 0))

/-- Finitely many disjoint compact sets have disjoint thickenings. -/
theorem exists_disjoint_thickening {X ι : Type*} [MetricSpace X] [Finite ι] {K : ι → Set X}
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise (Disjoint on K)) :
    ∃ ε > 0, Pairwise (Disjoint on fun i => thickening ε (K i)) := by
  choose δ hδ hd using fun p : {p : ι × ι // p.1 ≠ p.2} =>
    (hd p.2).exists_thickenings (hK _) (hK _).isClosed
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ p, ε ≤ δ p := by
    rcases isEmpty_or_nonempty {p : ι × ι // p.1 ≠ p.2} with h | h
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨p, hp⟩ := Finite.exists_min δ
      exact ⟨δ p, hδ p, hp⟩
  exact ⟨ε, hε, fun i k hik => (hd ⟨(i, k), hik⟩).mono (thickening_mono (hle _) _)
    (thickening_mono (hle _) _)⟩

/-- The domain next to the knot embeds again with solid tori as what is left. -/
theorem IsRoot.exists_isRefilled [Finite κ] (h : IsRoot L U c V) (hL : IsClosed L) :
    ∃ j s, IsRefilled L U c j s := by
  have hdis : Pairwise fun i k =>
      Disjoint (range fun y => c i (y, 0)) (range fun y => c k (y, 0)) := fun i k hik =>
    (h.disjoint_side hik).mono (range_subset_iff.2 fun y => (h.mem_side_iff i _).2 le_rfl)
      (range_subset_iff.2 fun y => (h.mem_side_iff k _).2 le_rfl)
  obtain ⟨j, τ, hj, hτ, hτd, hun, hint, hτb⟩ := exists_refilling isClosed_closure
    h.isConnected.isPreconnected.closure (h.isConnected.nonempty.mono subset_closure)
    h.isOpenEmbedding h.mem_closure_iff hdis (fun x hx => by
      rcases h.mem_closure.1 (isClosed_closure.frontier_subset hx) with hxU | ⟨i, hi⟩
      · exact (hx.2 (interior_maximal subset_closure h.isOpen hxU)).elim
      · exact mem_iUnion.2 ⟨i, hi⟩) h.isOuterIncompressible
  have hjL : ∀ i, Disjoint (range (τ i)) (j '' (Subtype.val ⁻¹' L)) := fun i => by
    refine disjoint_left.2 ?_
    rintro x hx ⟨y, hy, rfl⟩
    obtain ⟨z, ⟨t, ht⟩, hzy⟩ := (hint i).subset ⟨mem_range_self y, hx⟩
    obtain rfl := hj.injective hzy
    exact h.level_notMem i t
      (h.subset (show c i (t, 0) ∈ L from (show c i (t, 0) = z from ht) ▸ hy))
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  obtain ⟨ε, hε, hOd⟩ := exists_disjoint_thickening (X := SphereThree)
    (K := fun o : Option κ => o.elim (j '' (Subtype.val ⁻¹' L)) fun i => range (τ i))
    (fun o => by
      cases o with
      | none => exact (hL.preimage continuous_subtype_val).isCompact.image j.continuous
      | some i => exact isCompact_range (isEmbedding_of_isTube (hτ i)).continuous)
    (fun o o' hoo => by
      cases o with
      | none =>
        cases o' with
        | none => exact (hoo rfl).elim
        | some i => exact (hjL i).symm
      | some i =>
        cases o' with
        | none => exact hjL i
        | some k => exact hτd fun hik => hoo (congrArg some hik))
  choose s hs hsO hτs using fun i =>
    exists_extension_subset (hτ i) isOpen_thickening (self_subset_thickening hε _)
  refine ⟨j, s, hj, hs, fun i k hik => (hOd fun h => hik (Option.some_injective _ h)).mono
    (hsO i) (hsO k), fun i => (hOd (Option.some_ne_none i)).mono (hsO i)
      (self_subset_thickening hε _), ?_, fun i => ?_⟩
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro x hx hx'
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx'
      have hp' : ‖p.2‖ < 1 := hp
      have hpτ : τ i (p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp'.le⟩) = s i p := hτs i _
      have h1 := (hint i).subset ⟨hx, hpτ ▸ mem_range_self _⟩
      rw [← hτb, ← hpτ] at h1
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := h1
      have h2 := congrArg (fun q : SolidTorus => ‖(q.2 : ℂ)‖)
        ((isEmbedding_of_isTube (hτ i)).injective ht)
      simp only [SolidTorus.boundaryMap, Circle.norm_coe] at h2
      exact hp'.ne' h2
    · rcases (hun ▸ mem_univ x : x ∈ range j ∪ ⋃ i, range (τ i)) with hxj | hxτ
      · exact hxj
      · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hxτ
        have hp : ‖(p.2 : ℂ)‖ = 1 := (mem_closedBall_zero_iff.1 p.2.2).antisymm
          (not_lt.1 fun hp => hx (mem_iUnion.2 ⟨i, (p.1, p.2), hp, (hτs i p).symm⟩))
        have h1 : τ i p ∈ τ i '' range SolidTorus.boundaryMap :=
          ⟨p, ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp⟩), rfl⟩, rfl⟩
        rw [hτb] at h1
        exact image_subset_range _ _ h1
  · rw [← hτb, ← range_comp]
    exact congrArg range (funext fun y => (hτs i (SolidTorus.boundaryMap y)).symm)

/-- The new embedding may be followed by a homeomorphism of the 3-sphere. -/
theorem IsRefilled.homeomorph_comp {j : C(closure U, SphereThree)}
    {s : κ → Circle × ℂ → SphereThree} (h : IsRefilled L U c j s) (g : SphereThree ≃ₜ SphereThree) :
    IsRefilled L U c ((g : C(SphereThree, SphereThree)).comp j) fun i => g ∘ s i := by
  refine ⟨g.isEmbedding.comp h.isEmbedding, fun i => g.isOpenEmbedding.comp (h.isOpenEmbedding i),
    fun i k hik => ?_, fun i => ?_, ?_, fun i => ?_⟩
  · simp only [onFun, range_comp]
    exact (disjoint_image_iff g.injective).2 (h.disjoint hik)
  · rw [range_comp, ContinuousMap.coe_comp, image_comp]
    exact (disjoint_image_iff g.injective).2 (h.disjoint_image i)
  · rw [ContinuousMap.coe_comp, range_comp]
    show g '' range j = _
    rw [h.range_eq, image_compl_eq g.bijective, image_iUnion]
    simp only [image_comp]
  · rw [ContinuousMap.coe_comp, image_comp, ← h.torus_eq, ← range_comp]
    rfl

/-- The new embedding carries the domain onto the complement of the closed solid tori of radius
one. -/
theorem IsRefilled.exists_homeomorph_compl_tubes {j : C(closure U, SphereThree)}
    {s : κ → Circle × ℂ → SphereThree} (hj : IsRefilled L U c j s) (h : IsRoot L U c V) :
    ∃ F : U ≃ₜ ↥(⋃ i, s i '' {p | ‖p.2‖ ≤ 1})ᶜ,
      ∀ x : U, (F x : SphereThree) = j ⟨x, subset_closure x.2⟩ := by
  have hlev : ∀ (x : closure U) i, j x ∈ s i '' {p | ‖p.2‖ ≤ 1} ↔
      (x : SphereThree) ∈ range fun y => c i (y, 0) := by
    intro x i
    have h1 : j x ∈ j '' (Subtype.val ⁻¹' range fun y => c i (y, 0)) ↔
        (x : SphereThree) ∈ range fun y => c i (y, 0) := hj.isEmbedding.injective.mem_set_image
    rw [← h1, ← hj.torus_eq]
    constructor
    · rintro ⟨p, hp, hpx⟩
      have hp1 : ‖p.2‖ = 1 := (show ‖p.2‖ ≤ 1 from hp).antisymm (not_lt.1 fun hlt =>
        (hj.range_eq ▸ mem_range_self x : j x ∈ (⋃ i, s i '' {p | ‖p.2‖ < 1})ᶜ)
          (mem_iUnion.2 ⟨i, p, hlt, hpx⟩))
      exact ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp1⟩), hpx⟩
    · rintro ⟨y, hy⟩
      exact ⟨(y.1, (y.2 : ℂ)), y.2.norm_coe.le, hy⟩
  have hU : ∀ x : closure U, (x : SphereThree) ∈ U ↔ j x ∈ (⋃ i, s i '' {p | ‖p.2‖ ≤ 1})ᶜ := by
    intro x
    simp only [mem_compl_iff, mem_iUnion, hlev]
    refine ⟨fun hx ⟨i, y, hy⟩ => h.level_notMem i y ((show c i (y, 0) = x from hy) ▸ hx),
      fun hx => (h.mem_closure.1 x.2).resolve_right hx⟩
  let F : U → ↥(⋃ i, s i '' {p | ‖p.2‖ ≤ 1})ᶜ := fun x =>
    ⟨j ⟨x, subset_closure x.2⟩, (hU ⟨x, subset_closure x.2⟩).1 x.2⟩
  have hF : IsEmbedding F :=
    (hj.isEmbedding.comp (IsEmbedding.inclusion subset_closure)).codRestrict _ _
  have hle : {p : Circle × ℂ | ‖p.2‖ < 1} ⊆ {p | ‖p.2‖ ≤ 1} := fun p hp =>
    le_of_lt (show ‖p.2‖ < 1 from hp)
  have hFs : Surjective F := fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ : y ∈ range j := hj.range_eq ▸ fun hy' => hy
      (iUnion_mono (fun i => image_mono hle) hy')
    exact ⟨⟨x, (hU x).2 hy⟩, rfl⟩
  exact ⟨hF.toHomeomorphOfSurjective hFs, fun x => rfl⟩

/-- **The domain is the complement of the cores.**  The domain next to the knot is homeomorphic to
the complement of the cores of the solid tori, by a homeomorphism that is the new embedding on
`L`. -/
theorem IsRefilled.exists_homeomorph [Finite κ] {j : C(closure U, SphereThree)}
    {s : κ → Circle × ℂ → SphereThree} (hj : IsRefilled L U c j s) (h : IsRoot L U c V) :
    ∃ Ψ : U ≃ₜ ↥(⋃ i, range fun z => s i (z, 0))ᶜ,
      ∀ x : U, (x : SphereThree) ∈ L → (Ψ x : SphereThree) = j ⟨x, subset_closure x.2⟩ := by
  obtain ⟨F, hF⟩ := hj.exists_homeomorph_compl_tubes h
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_compl_cores hj.isOpenEmbedding hj.disjoint
  refine ⟨F.trans Φ.symm, fun x hx => ?_⟩
  have hxs : j ⟨x, subset_closure x.2⟩ ∉ ⋃ i, range (s i) := fun hh => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hh
    exact disjoint_left.1 (hj.disjoint_image i) hi ⟨_, hx, rfl⟩
  have hxc : j ⟨x, subset_closure x.2⟩ ∈ (⋃ i, range fun z => s i (z, 0))ᶜ := fun hh => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hh
    exact hxs (mem_iUnion.2 ⟨i, _, hz⟩)
  have h2 : Φ.symm (F x) = ⟨_, hxc⟩ :=
    Φ.symm_apply_eq.2 (Subtype.ext ((hF x).trans (hΦ ⟨_, hxc⟩ hxs).symm))
  exact congrArg Subtype.val h2

/-- A homeomorphism restricts to the complements of corresponding subsets. -/
theorem nonempty_homeomorph_diff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A L : Set X} {B L' : Set Y} (Ψ : A ≃ₜ B) (h : ∀ x : A, (x : X) ∈ L ↔ (Ψ x : Y) ∈ L') :
    Nonempty (↥(A \ L) ≃ₜ ↥(B \ L')) :=
  ⟨{ toFun := fun x => ⟨Ψ ⟨x, x.2.1⟩, (Ψ _).2, fun hx => x.2.2 ((h _).2 hx)⟩
     invFun := fun y =>
       ⟨Ψ.symm ⟨y, y.2.1⟩, (Ψ.symm _).2, fun hy => y.2.2 (by simpa using (h _).1 hy)⟩
     left_inv := fun x => by simp
     right_inv := fun y => by simp
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop }⟩

/-- **The domain in standard form.**  Let `U` be the domain next to the knot `L`, and let `U ∖ L`
be Seifert fibred.  Then `U` embeds again in the 3-sphere, with solid tori as what is left, so that
the knot and the cores of the solid tori are orbits of a linear circle action, or the circles of a
key chain; the ring of the key chain is the knot or one of the cores. -/
theorem IsRoot.exists_isRefilled_standard [Finite κ] (h : IsRoot L U c V)
    (hS : Nonempty (SeifertFibration ↥(U \ L))) {f : Circle × ℂ → SphereThree}
    (hf : IsOpenEmbedding f) (hL : L = range fun z => f (z, 0)) :
    ∃ j s, IsRefilled L U c j s ∧
      ((∃ a b : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧
        (∃ p, j '' (Subtype.val ⁻¹' L) = linearOrbit a b p) ∧
          ∀ i, ∃ p, (range fun z => s i (z, 0)) = linearOrbit a b p) ∨
      (j '' (Subtype.val ⁻¹' L) = {y | firstCoord y = 0} ∧
        ∀ i, ∃ z, ‖z‖ < 1 ∧ (range fun w => s i (w, 0)) = {y | secondCoord y = z}) ∨
      ∃ i, (range fun w => s i (w, 0)) = {y | firstCoord y = 0} ∧
        (∃ z, ‖z‖ < 1 ∧ j '' (Subtype.val ⁻¹' L) = {y | secondCoord y = z}) ∧
          ∀ k ≠ i, ∃ z, ‖z‖ < 1 ∧ (range fun w => s k (w, 0)) = {y | secondCoord y = z}) := by
  have hLc : IsClosed L := by
    rw [hL]
    exact (isCompact_range (hf.continuous.comp (by fun_prop))).isClosed
  obtain ⟨j, s, hj⟩ := h.exists_isRefilled hLc
  obtain ⟨F, hF⟩ := hj.exists_homeomorph_compl_tubes h
  obtain ⟨Ψ, hΨ⟩ := hj.exists_homeomorph h
  obtain ⟨g, hg, hg0, hgU⟩ := exists_tube_subset hf h.isOpen fun z =>
    h.subset (hL ▸ mem_range_self z)
  have hcl : IsClosed (⋃ i, s i '' {p | ‖p.2‖ ≤ 1}) := isClosed_iUnion_of_finite fun i =>
    Knot.OpenTube.isClosed_image_closedTube (hj.isOpenEmbedding i).continuous 1
  -- solid tori about all the circles
  let t : Option κ → Circle × ℂ → SphereThree := fun o => o.elim (fun p => F ⟨g p, hgU p⟩)
    fun i p => s i (p.1, (Homeomorph.unitBall p.2 : ball (0 : ℂ) 1))
  have ht : ∀ o, IsOpenEmbedding (t o) := by
    rintro (_ | i)
    · exact hcl.isOpen_compl.isOpenEmbedding_subtypeVal.comp (F.isOpenEmbedding.comp
        (IsOpenEmbedding.of_comp _ h.isOpen.isOpenEmbedding_subtypeVal hg))
    · exact (hj.isOpenEmbedding i).comp (IsOpenEmbedding.id.prodMap
        (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding))
  have hnone : range (t none) ⊆ (⋃ i, s i '' {p | ‖p.2‖ ≤ 1})ᶜ :=
    range_subset_iff.2 fun p => (F _).2
  have hsome : ∀ i, range (t (some i)) ⊆ s i '' {p | ‖p.2‖ ≤ 1} := fun i =>
    range_subset_iff.2 fun p => ⟨_, (mem_ball_zero_iff.1 (Homeomorph.unitBall p.2).2).le, rfl⟩
  have hns : ∀ i, Disjoint (range (t none)) (range (t (some i))) := fun i =>
    disjoint_left.2 fun x hx hx' => hnone hx (mem_iUnion.2 ⟨i, hsome i hx'⟩)
  have htd : Pairwise (Disjoint on fun o => range (t o)) := by
    rintro (_ | i) (_ | k) hik
    · exact (hik rfl).elim
    · exact hns k
    · exact (hns i).symm
    · exact (hj.disjoint fun h' => hik (congrArg some h')).mono
        ((hsome i).trans (image_subset_range _ _)) ((hsome k).trans (image_subset_range _ _))
  have ht0 : (range fun z => t none (z, 0)) = j '' (Subtype.val ⁻¹' L) := by
    have h1 : ∀ z, t none (z, 0) =
        j ⟨f (z, 0), subset_closure (h.subset (hL ▸ mem_range_self z))⟩ := fun z =>
      (hF _).trans (congrArg j (Subtype.ext (hg0 z)))
    rw [show (fun z => t none (z, 0)) = _ from funext h1]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, (hL ▸ mem_range_self z : f (z, 0) ∈ L), rfl⟩
    · rintro ⟨⟨_, hy⟩, hyL, rfl⟩
      obtain ⟨z, rfl⟩ := hL ▸ hyL
      exact ⟨z, rfl⟩
  have ht1 : ∀ i, (range fun z => t (some i) (z, 0)) = range fun z => s i (z, 0) := fun i =>
    congrArg range (funext fun z => by simp [t])
  have htS : Nonempty (SeifertFibration ↥(⋃ o, range fun z => t o (z, 0))ᶜ) := by
    have h1 : (⋃ o, range fun z => t o (z, 0))ᶜ =
        (⋃ i, range fun z => s i (z, 0))ᶜ \ j '' (Subtype.val ⁻¹' L) := by
      rw [iUnion_option, ht0, iUnion_congr ht1, compl_union, inter_comm, sdiff_eq]
    rw [h1]
    obtain ⟨e⟩ := nonempty_homeomorph_diff Ψ (L := L) (L' := j '' (Subtype.val ⁻¹' L)) fun x => by
      refine ⟨fun hx => hΨ x hx ▸ ⟨_, hx, rfl⟩, ?_⟩
      rintro ⟨y, hy, hyx⟩
      have h2 := hΨ ⟨y, h.subset hy⟩ hy
      exact (Ψ.injective (Subtype.ext (hyx.symm.trans h2.symm))) ▸ hy
    exact (Manifold3.nonempty_seifertFibration_congr e).1 hS
  obtain ⟨e, he⟩ := exists_linearOrbits_or_keyChain t ht htd htS
  refine ⟨_, _, hj.homeomorph_comp e, ?_⟩
  have he0 : ((e : C(SphereThree, SphereThree)).comp j) '' (Subtype.val ⁻¹' L) =
      e '' range fun z => t none (z, 0) := by
    rw [ht0, ← image_comp]
    rfl
  have he1 : ∀ i, (range fun z => (e ∘ s i) (z, 0)) = e '' range fun z => t (some i) (z, 0) :=
    fun i => by
      rw [ht1, ← range_comp]
      rfl
  simp only [he0, he1]
  rcases he with ⟨a, b, hab, ha, hb, H⟩ | ⟨_ | i, z, hi, H⟩
  · exact Or.inl ⟨a, b, hab, ha, hb, H none, fun i => H (some i)⟩
  · exact Or.inr (Or.inl ⟨hi, fun i => ⟨_, H (some i) (Option.some_ne_none i)⟩⟩)
  · exact Or.inr (Or.inr ⟨i, hi, ⟨_, H none (Option.some_ne_none i).symm⟩, fun k hk =>
      ⟨_, H (some k) fun h' => hk (Option.some_injective _ h')⟩⟩)

end FurtherTheorems.GraphKnot
