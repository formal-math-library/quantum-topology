/-
The sides of a separating inner torus are injective on fundamental groups.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CablingSplit
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.Port.Topology.InjectiveUnion
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups
import Canon.Other.Proofs.Lemmas.Topology.CollaredComplement

/-!
# Injective sides

Let an inner torus be the intersection of two closed sets that cover a connected manifold, neither
of which is the torus alone.  The collar of the torus lies on the two sides.  So each side pushes
along it off the torus, into a closed open part of the complement of the torus, which is injective
on fundamental groups as the torus is.

## Main results

* `LowDimensionalTopology.Tower.exists_sideCollar`: a collar with its positive half in a given side.
* `LowDimensionalTopology.Tower.exists_sidePush`: a side pushes along it off the torus.
* `LowDimensionalTopology.Tower.isPi1Injective_side`: **a side is injective on fundamental groups**.
* `LowDimensionalTopology.Tower.injective_map_side`: the same for sets in a space.
* `LowDimensionalTopology.Tower.IsCablingSplit.injective_map_outer`: the outer side of a cabling split is
  injective in the drilled piece.
-/

open Set Topology Function
open scoped unitInterval
open NormalSurfaces.TorusUniqueness (IsInnerTorus)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {P : Type} [TopologicalSpace P] {F C W : Set P}

/-- A collar of the torus with its positive half in a given side and its negative half off it. -/
theorem exists_sideCollar [PreconnectedSpace P] (hC : IsClosed C) (hW : IsClosed W)
    (hU : C ∪ W = univ) (hI : C ∩ W = F) (hCne : (C \ F).Nonempty) (hWne : (W \ F).Nonempty)
    {c : (Circle × Circle) × ℝ → P} (hc : IsOpenEmbedding c)
    (hcF : range (fun p => c (p, 0)) = F) :
    ∃ c' : (Circle × Circle) × ℝ → P, IsOpenEmbedding c' ∧
      range (fun p => c' (p, 0)) = F ∧ range c' ⊆ range c ∧ ∀ q, c' q ∈ C ↔ 0 ≤ q.2 := by
  have hFc : IsClosed F := hI ▸ hC.inter hW
  have hon : ∀ q, c q ∈ F ↔ q.2 = 0 := fun q => by
    rw [← hcF]
    exact ⟨fun ⟨p, hp⟩ => (congrArg Prod.snd (hc.injective hp)).symm,
      fun h => ⟨q.1, congrArg c (Prod.ext rfl h.symm)⟩⟩
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hhalf : ∀ J : Set ℝ, IsPreconnected J → (0 : ℝ) ∉ J →
      c '' (univ ×ˢ J) ⊆ C \ F ∨ c '' (univ ×ˢ J) ⊆ W \ F := fun J hI' h0 => by
    have hnF : Disjoint (c '' (univ ×ˢ J)) F := disjoint_left.2 fun _ ⟨q, hq, hy⟩ hyF =>
      h0 ((hon q).1 (hy ▸ hyF) ▸ hq.2)
    have hsub : c '' (univ ×ˢ J) ⊆ C ∪ W := hU ▸ subset_univ _
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
      ((isPreconnected_univ.prod hI').image _ hc.continuous.continuousOn) C W hC hW hsub
      (eq_empty_of_forall_notMem fun z hz =>
        disjoint_left.1 hnF hz.1 (hI.subset hz.2)) with h | h
    exacts [.inl fun z hz => ⟨h hz, disjoint_left.1 hnF hz⟩,
      .inr fun z hz => ⟨h hz, disjoint_left.1 hnF hz⟩]
  -- not both halves in one side
  have hnot : ∀ {A A' : Set P}, IsClosed A' → A ∪ A' = univ → A ∩ A' = F → (A' \ F).Nonempty →
      IsClosed A → (A \ F).Nonempty →
      c '' (univ ×ˢ Ioi 0) ⊆ A \ F → c '' (univ ×ˢ Iio 0) ⊆ A \ F → False := by
    intro A A' hA' hu hi hne hA hAne hp hn
    have hsub : range c ⊆ A := by
      rintro _ ⟨q, rfl⟩
      rcases lt_trichotomy q.2 0 with h | h | h
      · exact (hn ⟨q, ⟨mem_univ _, h⟩, rfl⟩).1
      · exact (hi.superset ((hon q).2 h)).1
      · exact (hp ⟨q, ⟨mem_univ _, h⟩, rfl⟩).1
    have heq : A' \ F = Aᶜ := Set.ext fun z => ⟨fun h hz => h.2 (hi.subset ⟨hz, h.1⟩),
      fun h => ⟨((hu ▸ mem_univ z : z ∈ A ∪ A')).resolve_left h, fun hF => h (hi.superset hF).1⟩⟩
    have hcl : IsClosed (A' \ F) := by
      rw [show A' \ F = A' \ range c from Subset.antisymm
        (fun z hz => ⟨hz.1, fun hr => hz.2 (hi.subset ⟨hsub hr, hz.1⟩)⟩)
        (fun z hz => ⟨hz.1, fun hF => hz.2 (by
          obtain ⟨p, rfl⟩ := hcF.superset hF
          exact mem_range_self _)⟩)]
      exact hA'.sdiff hc.isOpen_range
    have huniv := IsClopen.eq_univ (⟨hcl, heq ▸ hA.isOpen_compl⟩ : IsClopen (A' \ F)) hne
    obtain ⟨z, hz⟩ := hAne
    exact (heq.subset (huniv.symm ▸ mem_univ z)) hz.1
  have hfin : ∀ c' : (Circle × Circle) × ℝ → P, (∀ q, c' q ∈ F ↔ q.2 = 0) →
      c' '' (univ ×ˢ Ioi 0) ⊆ C \ F → c' '' (univ ×ˢ Iio 0) ⊆ W \ F → ∀ q, c' q ∈ C ↔ 0 ≤ q.2 :=
    fun c' hon' hp hn q => ⟨fun hqC => le_of_not_gt fun h =>
      (hn ⟨q, ⟨mem_univ _, h⟩, rfl⟩).2 (hI.subset ⟨hqC, (hn ⟨q, ⟨mem_univ _, h⟩, rfl⟩).1⟩),
      fun h => h.eq_or_lt.elim (fun e => (hI.superset ((hon' q).2 e.symm)).1)
        fun h => (hp ⟨q, ⟨mem_univ _, h⟩, rfl⟩).1⟩
  rcases hhalf (Ioi 0) isPreconnected_Ioi (by simp) with hp | hp <;>
    rcases hhalf (Iio 0) isPreconnected_Iio (by simp) with hn | hn
  · exact (hnot hW hU hI hWne hC hCne hp hn).elim
  · exact ⟨c, hc, hcF, subset_rfl, hfin c hon hp hn⟩
  · have hflip : IsOpenEmbedding fun q : (Circle × Circle) × ℝ => c (q.1, -q.2) :=
      hc.comp ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
    refine ⟨_, hflip, by simpa using hcF, range_subset_iff.2 fun q => mem_range_self _,
      hfin _ (fun q => (hon _).trans neg_eq_zero) ?_ ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hn ⟨(q.1, -q.2), ⟨mem_univ _, neg_lt_zero.2 (show (0 : ℝ) < q.2 from hq.2)⟩, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hp ⟨(q.1, -q.2), ⟨mem_univ _, neg_pos.2 (show q.2 < (0 : ℝ) from hq.2)⟩, rfl⟩
  · exact (hnot hC ((union_comm W C).trans hU) ((inter_comm W C).trans hI) hCne hW hWne hp hn).elim

/-- A side pushes along a collar off the torus, fixing what is off the collar. -/
theorem exists_sidePush [T2Space P] {c : (Circle × Circle) × ℝ → P} (hc : IsOpenEmbedding c)
    (hcF : range (fun p => c (p, 0)) = F) (hside : ∀ q, c q ∈ C ↔ 0 ≤ q.2) :
    ∃ push : C(I × P, P), (∀ z, push (0, z) = z) ∧ (∀ s z, z ∈ C → push (s, z) ∈ C) ∧
      (∀ z ∈ C, push (1, z) ∈ Fᶜ) ∧ ∀ s z, z ∉ range c → push (s, z) = z := by
  set N := c '' (univ ×ˢ Icc (-1 : ℝ) 1) with hN
  have hNc : IsClosed N :=
    ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  let lift : ℝ → ℝ → ℝ := fun s t => t + s * max 0 (1 - |t|)
  let push : ℝ → P → P := fun s => extend c (fun q => c (q.1, lift s q.2)) id
  have hpon : ∀ s q, push s (c q) = c (q.1, lift s q.2) := fun s q =>
    hc.injective.extend_apply _ _ q
  have hpoff : ∀ s z, z ∉ c '' (univ ×ˢ Ioo (-1 : ℝ) 1) → push s z = z := fun s z hz => by
    by_cases h : z ∈ range c
    · obtain ⟨q, rfl⟩ := h
      have hq : 1 ≤ |q.2| := not_lt.1 fun h' => hz ⟨q, ⟨mem_univ _, abs_lt.1 h'⟩, rfl⟩
      rw [hpon, show lift s q.2 = q.2 by simp [lift, max_eq_left (by linarith : 1 - |q.2| ≤ 0)]]
    · exact extend_apply' _ _ z h
  have hcont : Continuous fun p : I × P => push p.1 p.2 := by
    rw [← continuousOn_univ, show (univ : Set (I × P)) =
      (univ ×ˢ N) ∪ (univ ×ˢ (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ) from
        (eq_univ_of_forall fun p => (em (p.2 ∈ c '' (univ ×ˢ Ioo (-1 : ℝ) 1))).imp
          (fun h => mk_mem_prod (mem_univ p.1)
            (image_mono (prod_mono le_rfl Ioo_subset_Icc_self) h))
          fun h => mk_mem_prod (mem_univ p.1) h).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hNc) (isClosed_univ.prod
      (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl)
    · have : Nonempty ((Circle × Circle) × ℝ) := ⟨((1, 1), 0)⟩
      let inv := (hc.toOpenPartialHomeomorph c).symm
      have hcin : ContinuousOn (fun p : I × P => inv p.2) (univ ×ˢ N) :=
        inv.continuousOn.comp continuous_snd.continuousOn fun p hp => by
          rw [OpenPartialHomeomorph.symm_source, hc.toOpenPartialHomeomorph_target]
          exact image_subset_range _ _ hp.2
      have hl : Continuous fun p : ℝ × ℝ => lift p.1 p.2 := by fun_prop
      refine (hc.continuous.comp_continuousOn ((continuous_fst.comp_continuousOn hcin).prodMk
        (hl.comp_continuousOn ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
          (continuous_snd.comp_continuousOn hcin))))).congr ?_
      rintro ⟨s, z⟩ ⟨-, q, -, rfl⟩
      show push s (c q) = _
      rw [hpon]
      simp only [comp_apply, show inv (c q) = q from hc.toOpenPartialHomeomorph_left_inv]
    · exact continuous_snd.continuousOn.congr fun p hp => hpoff _ _ hp.2
  have hp0 : ∀ z, push 0 z = z := fun z => by
    by_cases h : z ∈ range c
    · obtain ⟨q, rfl⟩ := h
      simp [hpon, lift]
    · exact extend_apply' _ _ z h
  have hmem : ∀ (s : I) {z}, z ∈ C → push s z ∈ C := fun s z hz => by
    by_cases h : z ∈ range c
    · obtain ⟨q, rfl⟩ := h
      rw [hpon, hside]
      exact add_nonneg ((hside q).1 hz) (mul_nonneg s.2.1 (le_max_left _ _))
    · rwa [show push s z = z from extend_apply' _ _ z h]
  have h1 : ∀ {z}, z ∈ C → push 1 z ∈ Fᶜ := fun {z} hz hzF => by
    by_cases h : z ∈ range c
    · obtain ⟨q, rfl⟩ := h
      rw [hpon] at hzF
      obtain ⟨p, hp⟩ := hcF.superset hzF
      have e2 : (0 : ℝ) = lift 1 q.2 := congrArg Prod.snd (hc.injective hp)
      have hq := (hside q).1 hz
      simp only [lift, one_mul, abs_of_nonneg hq] at e2
      rcases le_total (1 - q.2) 0 with h' | h'
      · rw [max_eq_left h'] at e2; linarith
      · rw [max_eq_right h'] at e2; linarith
    · rw [show push 1 z = z from extend_apply' _ _ z h] at hzF
      obtain ⟨p, rfl⟩ := hcF.superset hzF
      exact h (mem_range_self _)
  exact ⟨⟨fun p => push p.1 p.2, hcont⟩, hp0, fun s z => hmem s, fun z hz => h1 hz,
    fun s z hz => hpoff _ z fun h => hz (image_subset_range _ _ h)⟩

/-- **A side of a separating inner torus is injective on fundamental groups.** -/
theorem isPi1Injective_side [T2Space P] [PreconnectedSpace P]
    (hP : Canon.IsTopologicalManifoldWithBoundary 3 P) (hF : IsInnerTorus F) (hC : IsClosed C)
    (hW : IsClosed W) (hU : C ∪ W = univ) (hI : C ∩ W = F) (hCne : (C \ F).Nonempty)
    (hWne : (W \ F).Nonempty) : Canon.IsPi1Injective C := by
  classical
  obtain ⟨⟨c₀, hc₀, -, hc₀F⟩, hinj⟩ := hF
  obtain ⟨c, hc, hcF, -, hside⟩ := exists_sideCollar hC hW hU hI hCne hWne hc₀ hc₀F
  have hFc : IsClosed F := hI ▸ hC.inter hW
  let e : Circle × Circle ≃ₜ F :=
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr hcF)
  have hk0 : ∀ s : F, c (e.symm s, 0) = s := fun s => congrArg Subtype.val (e.apply_symm_apply s)
  have hcompl : ∀ y : ↥Fᶜ, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Fᶜ, P)) y) :=
    Canon.injective_map_compl_of_collar hFc
      (fun y O hO => hP.exists_simplyConnected_nhds_of_isOpenEmbedding IsOpenEmbedding.id y O hO)
      hinj (Ω := univ) isOpen_univ (fun _ => trivial) (fun _ _ _ _ => trivial)
      (k := fun q => c (e.symm q.1.1, q.1.2))
      ((hc.comp (e.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding).comp
        isOpen_univ.isOpenEmbedding_subtypeVal) fun s => hk0 s
  -- the push off the torus
  obtain ⟨push', hp0, hmem', h1', -⟩ := exists_sidePush hc hcF hside
  let push : I → P → P := fun s z => push' (s, z)
  have hcont : Continuous fun p : I × P => push p.1 p.2 := push'.continuous
  have hmem : ∀ (s : I) {z}, z ∈ C → push s z ∈ C := fun s z => hmem' s z
  have h1 : ∀ {z}, z ∈ C → push 1 z ∈ Fᶜ := fun {z} => h1' z
  have hpushC : ∀ s : I, Continuous fun z : C => push s z := fun s =>
    hcont.comp (Continuous.prodMk_right s |>.comp continuous_subtype_val)
  let off : C(C, ↥Fᶜ) := ⟨fun z => ⟨push (1 : I) z, h1 z.2⟩, (hpushC 1).subtype_mk _⟩
  let ιC : C(C, P) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιF : C(↥Fᶜ, P) := ⟨Subtype.val, continuous_subtype_val⟩
  have hhom : (ιF.comp off).Homotopic ιC :=
    ⟨{ toFun := fun p => push (σ p.1) p.2
       continuous_toFun := hcont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
         (continuous_subtype_val.comp continuous_snd))
       map_zero_left := fun z => by simp [ιF, off]
       map_one_left := fun z => by simpa [ιC] using hp0 z }⟩
  -- the part of the complement in the side is open and closed
  have hcl : IsClopen (Subtype.val ⁻¹' C : Set ↥Fᶜ) := by
    refine ⟨hC.preimage continuous_subtype_val, ?_⟩
    rw [show (Subtype.val ⁻¹' C : Set ↥Fᶜ) = Subtype.val ⁻¹' Wᶜ from Set.ext fun z =>
      ⟨fun h hw => z.2 (hI.subset ⟨h, hw⟩),
        fun h => (hU.superset (mem_univ (z : P))).resolve_right h⟩]
    exact hW.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨z₀, hz₀⟩ := hCne
  let back : C(↥Fᶜ, C) := ⟨fun z => ⟨if (z : P) ∈ C then (z : P) else z₀, by
      split_ifs with h
      exacts [h, hz₀.1]⟩, by
    refine Continuous.subtype_mk (continuous_if (fun z hz => ?_)
      continuous_subtype_val.continuousOn (continuousOn_const (c := z₀))) _
    rw [show {z : ↥Fᶜ | (z : P) ∈ C} = Subtype.val ⁻¹' C from rfl, hcl.frontier_eq] at hz
    exact hz.elim⟩
  have hback : (back.comp off).Homotopic (ContinuousMap.id C) :=
    ⟨{ toFun := fun p => ⟨push (σ p.1) p.2, hmem _ p.2.2⟩
       continuous_toFun := (hcont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
         (continuous_subtype_val.comp continuous_snd))).subtype_mk _
       map_zero_left := fun z => Subtype.ext (by
         simp [back, off, show push 1 (z : P) ∈ C from hmem 1 z.2])
       map_one_left := fun z => Subtype.ext (by simpa using hp0 z) }⟩
  intro z
  refine Canon.fundamentalGroup_map_injective_of_homotopic hhom ?_
  intro a b hab
  rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at hab
  exact FundamentalGroup.map_injective_of_homotopic_id hback z (hcompl _ hab)

/-- **Sides in a space**: a side given as a set of the ambient space is injective on fundamental
groups in the manifold. -/
theorem injective_map_side {E : Type} [TopologicalSpace E] [T2Space E] {Q A B : Set E}
    (hQ : Canon.IsTopologicalManifoldWithBoundary 3 Q) (hQc : IsPreconnected Q) {F : Set Q}
    (hF : IsInnerTorus F) (hA : IsClosed A) (hB : IsClosed B) (hU : A ∪ B = Q)
    (hI : Subtype.val ⁻¹' (A ∩ B) = F) (hAne : (A \ B).Nonempty) (hBne : (B \ A).Nonempty)
    (hAQ : A ⊆ Q) (z : A) :
    Injective (FundamentalGroup.map
      (⟨Set.inclusion hAQ, continuous_inclusion hAQ⟩ : C(A, Q)) z) := by
  have : PreconnectedSpace Q := Subtype.preconnectedSpace hQc
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb⟩ := hBne
  have h := isPi1Injective_side hQ hF (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val)
    (eq_univ_of_forall fun q => (hU.symm ▸ q.2 : (q : E) ∈ A ∪ B)) hI
    ⟨⟨a, hAQ ha.1⟩, ha.1, fun h => ha.2 (hI.superset h).2⟩
    ⟨⟨b, hU ▸ Or.inr hb.1⟩, hb.1, fun h => hb.2 (hI.superset h).1⟩
  let k : C(A, (Subtype.val ⁻¹' A : Set Q)) := ⟨fun w => ⟨⟨w, hAQ w.2⟩, w.2⟩, by fun_prop⟩
  let k' : C((Subtype.val ⁻¹' A : Set Q), A) := ⟨fun w => ⟨w.1.1, w.2⟩, by fun_prop⟩
  intro u v huv
  refine FundamentalGroup.map_injective_of_leftInverse k k' (fun _ => rfl) z (h (k z) ?_)
  rw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply]
  exact huv

/-- **The outer side of a cabling split** is injective on fundamental groups in the drilled
piece. -/
theorem IsCablingSplit.injective_map_outer {B : ℕ} {X T V C : Set (EuclideanSpace ℝ (Fin 3))}
    {τ : SolidTori 1} (hs : IsCablingSplit B X τ T V C)
    (hYm : TopManifold.IsTopologicalManifold 3 ↥(X \ τ.openSet))
    (hYc : IsPreconnected (X \ τ.openSet)) (hne : (frontier X).Nonempty)
    (hCY : C ⊆ X \ τ.openSet) (y : C) :
    Injective (FundamentalGroup.map
      (⟨Set.inclusion hCY, continuous_inclusion hCY⟩ : C(C, ↥(X \ τ.openSet))) y) := by
  have hVcl := hs.polyhedronV.isClosed
  have hCcl := hs.polyhedronC.isClosed
  refine injective_map_side hYm.toOther hYc hs.isInnerTorus hCcl
    (hVcl.sdiff τ.isOpen_openSet) (Subset.antisymm (union_subset hCY fun z hz =>
      ⟨hs.union.subset (Or.inl hz.1), hz.2⟩) fun z hz =>
      (hs.union.superset hz.1).elim (fun h => Or.inr ⟨h, hz.2⟩) Or.inl) ?_ ?_ ?_ hCY y
  · ext z
    exact ⟨fun h => hs.inter.subset ⟨h.2.1, h.1⟩, fun h =>
      ⟨(hs.inter.superset h).2, (hs.inter.superset h).1, z.2.2⟩⟩
  · obtain ⟨z, hz⟩ := hne
    have hzC : z ∈ C := hCcl.frontier_subset (hs.frontierC.superset (Or.inl hz))
    exact ⟨z, hzC, fun h => hz.2 (interior_mono sdiff_subset
      (hs.subset_interior (hs.inter.subset ⟨h.1, hzC⟩)))⟩
  · have hq : ((1, 1) : Circle × ℂ) ∈ (univ : Set Circle) ×ˢ Metric.sphere (0 : ℂ) 1 :=
      ⟨mem_univ _, by simp⟩
    have hz : τ.map 0 (1, 1) ∈ frontier τ.openSet :=
      τ.frontier_openSet.superset (mem_iUnion.2 ⟨0, _, hq, rfl⟩)
    have hzi := hs.tube_subset (frontier_subset_closure hz)
    exact ⟨_, ⟨interior_subset hzi, fun h => hz.2 (τ.isOpen_openSet.interior_eq.symm ▸ h)⟩,
      fun hC => (hs.frontierV.superset (hs.inter.subset ⟨interior_subset hzi, hC⟩)).2 hzi⟩

end LowDimensionalTopology.Tower

end
