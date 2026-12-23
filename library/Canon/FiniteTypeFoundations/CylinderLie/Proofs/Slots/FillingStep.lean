/-
Congruent tangles reach one another's fillings by forward surgeries.
-/
import Canon.Bridge.Proofs.Clasper.StringLink.BoxSoundness
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.OfSucc
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.GermMoves
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Straight
import Canon.Lemmas.FiniteTypeFoundations.Topology.ClasperDies
import Canon.Lemmas.FiniteTypeFoundations.Topology.RegluingExtend
import Canon.Lemmas.TopManifold.Basic

/-!
# Fillings along congruences

The insertion of a realised braid in a box is carried out by surgery along a connected clasper in
the window of the box off the strands, which lies in every filling by a germ.  So along a
congruence the germs keep the classes and the fillings differ by forward surgeries.

## Main results

* `FiniteTypeFoundations.Slots.Reaches.of_isInserted`: one insertion.
* `FiniteTypeFoundations.Slots.reaches_of_isCongruent`: congruent tangles.
* `FiniteTypeFoundations.Slots.exists_filling_of_congruent`: their fillings.
-/

open Set Metric Filter Topology TopManifold AlgebraicTopology SingularHomology Clasper
open FiniteTypeFoundations.LocalDegree
open Canon (SlabTangle BraidWord BraidGroup)
open Canon.SlabTangle (straight slot slotBox IsInsertion IsInserted IsRealised)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {g f m n N : ℕ}

/-- A positive embedding of space has positive Jacobian. -/
theorem det_pos_of_isPositiveEmbedding {e : Space → Space}
    (he : Canon.Skein.IsPositiveEmbedding (Canon.standardOrientation 3) e) (x : Space) :
    0 < (fderiv ℝ e x).det := by
  have h : Canon.PreservesOrientation _ (Canon.euclideanOrientation 3)
      (Canon.euclideanOrientation 3) := he.isOrientationPreserving x
  rw [Canon.preservesOrientation_self_iff_det_pos, Canon.Skein.Closure.differential_eq_fderiv] at h
  exact h

/-- A diffeomorphism of space which is the identity off a bounded set has positive Jacobian. -/
theorem det_pos_of_eq_self (Θ : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space) {S : Set Space} (hS : IsCompact S)
    (hid : ∀ x ∉ S, Θ x = x) (x : Space) : 0 < (fderiv ℝ Θ x).det := by
  have hΘ : ContDiff ℝ ∞ Θ := Θ.contMDiff.contDiff
  have hne : ∀ y, (fderiv ℝ Θ y).det ≠ 0 := fun y h0 => by
    have hb : Function.Bijective (fderiv ℝ Θ y) := by
      rw [← mfderiv_eq_fderiv]
      exact (Θ.mfderivToContinuousLinearEquiv (by simp) y).bijective
    exact (LinearEquiv.isUnit_det'
      (LinearEquiv.ofBijective (fderiv ℝ Θ y : Space →ₗ[ℝ] Space) hb)).ne_zero h0
  obtain ⟨y₀, hy₀⟩ : (Sᶜ).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at he
    exact noncompact_univ Space (he ▸ hS)
  have h1 : (fderiv ℝ Θ y₀).det = 1 := by
    rw [(eventuallyEq_of_mem (hS.isClosed.isOpen_compl.mem_nhds hy₀)
      (fun z hz => hid z hz) : (Θ : Space → Space) =ᶠ[𝓝 y₀] id).fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  by_contra hle
  obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ y₀)
    (ContinuousLinearMap.continuous_det.comp (hΘ.continuous_fderiv (by simp))).continuousOn
    (show (0 : ℝ) ∈ Icc (fderiv ℝ Θ x).det (fderiv ℝ Θ y₀).det from
      ⟨not_lt.1 hle, h1 ▸ zero_le_one⟩)
  exact hne z hz

/-- The slots of a window are vertical. -/
theorem lineCoord_eq_zero_of_mem_slot {p : Fin n} {x : Space} (hx : x ∈ slot p) :
    lineCoord p x = 0 := by
  obtain ⟨z, -, rfl⟩ := hx
  rw [Canon.BraidWord.strand_nil p z]
  simp [lineCoord, Complex.ext_iff]

variable {γ γ' : SlabTangle m 0}

/-- The strands, extended vertically, meet a box in the slab only in their arcs in the slab. -/
theorem iUnion_range_inter_box (γ : SlabTangle m 0) {e : Space → Space}
    (hz : ∀ x ∈ slotBox n, e x 2 ∈ Ioo (0 : ℝ) 1) :
    (⋃ i, range (γ.toFun i)) ∩ e '' slotBox n = γ.image ∩ e '' slotBox n := by
  refine Subset.antisymm ?_ (inter_subset_inter_left _ (iUnion_mono fun i => image_subset_range _ _))
  rintro _ ⟨hy, x, hx, rfl⟩
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hy
  have h2 : γ.toFun i t 2 ∈ Ioo (0 : ℝ) 1 := ht.symm ▸ hz x hx
  exact ⟨mem_iUnion.2 ⟨i, t, Ioo_subset_Icc_self ((γ.toFun_two_mem_Ioo_iff i t).1 h2), ht⟩,
    x, hx, rfl⟩

/-- Off a box in the slab the strands of a tangle and of one inserted in it agree. -/
theorem iUnion_range_sdiff_box {obst : Finset (Fin n)} {X : Fin n → Set Space} {e : Space → Space}
    (hI : IsInserted e obst X γ γ') :
    (⋃ i, range (γ.toFun i)) \ e '' slotBox n = (⋃ i, range (γ'.toFun i)) \ e '' slotBox n := by
  obtain ⟨-, -, -, -, -, heq⟩ := hI
  have key : ∀ {a b : SlabTangle m 0},
      (∀ i, a.toFun i '' Icc 0 1 \ e '' slotBox n = b.toFun i '' Icc 0 1 \ e '' slotBox n) →
      (⋃ i, range (a.toFun i)) \ e '' slotBox n ⊆ ⋃ i, range (b.toFun i) := fun {a b} hab => by
    rintro y ⟨hy, hyB⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨s, -, hs⟩ := ((hab i).le ⟨⟨t, ht, rfl⟩, hyB⟩).1
      exact mem_iUnion.2 ⟨i, s, hs⟩
    · have hn : t ∉ Ioo (0 : ℝ) 1 := fun h => ht (Ioo_subset_Icc_self h)
      exact mem_iUnion.2
        ⟨i, t, (b.toFun_of_notMem_Ioo i hn).trans (a.toFun_of_notMem_Ioo i hn).symm⟩
  exact Subset.antisymm (fun y hy => ⟨key heq hy, hy.2⟩)
    fun y hy => ⟨key (fun i => (heq i).symm) hy, hy.2⟩

/-- With no fixed lines a box has no obstacles. -/
theorem eq_empty_of_isInserted {obst : Finset (Fin n)} {X : Fin n → Set Space} {e : Space → Space}
    (hI : IsInserted e obst X γ γ') : obst = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
  have h : e (BraidWord.strand ([] : BraidWord n) p 0) ∈
      Canon.fixedLines m 0 ∩ e '' slotBox n :=
    hI.2.2.1.ge (mem_image_of_mem e (mem_iUnion₂.2 ⟨p, hp, 0, by norm_num, rfl⟩))
  obtain ⟨j, -⟩ := h.1
  exact j.elim0

/-- **The classes.**  Off a compact part of a clasper in an open piece of space, placed by an
embedding off the image of the lines, a germ followed by a map which carries out the surgery
along the clasper keeps the classes. -/
theorem exists_compact_preserves {W : TopologicalSpace.Opens Space} [Nonempty W]
    {G : GraphClasper ((Manifold.Orientation.euclidean 3).restrictOpens W) (∅ : Set W)}
    (hconn : IsConnected G.carrier) (hA : G.IsAllowable) {U₀ : Set W}
    {κ₀ : Fin G.numEdges × Bool → ℝ × ℂ → W} (hκG : G.IsSurgeryTube U₀ κ₀)
    {e : Space → Space} (he : IsOpenEmbedding e) {F : Space → Space}
    {ν : Fin G.numEdges × Bool → ℝ × ℂ → Space}
    (hreg : IsTopologicalRegluing (fun i q => e (κ₀ i q)) F ν) {S : Set Space} (hS : IsCompact S)
    (hfix : ∀ y ∉ S, F y = y) :
    ∃ K : Set Space, IsCompact K ∧ (GraphClasper.tubeCores fun i q => e (κ₀ i q)) ⊆ K ∧
      K ⊆ range (fun x : W => e x) ∧
      ∀ {γ : SlabTangle m 0} {h : Space → Space} {U U' : Set Space}, IsLineGerm γ h U →
        (∀ x : W, e x ∉ h '' lineTubes m 0) → MapsTo h U' Kᶜ → Preserves m h (F ∘ h) U' := by
  classical
  obtain ⟨K, hK, hKc, hdies⟩ := exists_compact_dies_regluing hconn hA hκG
  set κ : Fin G.numEdges × Bool → ℝ × ℂ → Space := fun i q => (κ₀ i q : Space)
  set C := GraphClasper.tubeCores κ
  have hκ : IsOpenSolidTori κ := isOpenSolidTori_comp_of_isFramedTubes hκG.isFramedTubes
    W.2.isOpenEmbedding_subtypeVal
  have hCc : IsClosed C := hκ.isCompact_tubeCores.isClosed
  set κ' : Fin G.numEdges × Bool → ℝ × ℂ → Space := fun i => e ∘ κ i
  have hκ' : IsOpenSolidTori κ' := hκ.comp he
  set KS : Set Space := e '' (Subtype.val '' K)
  have hCW : C ⊆ W := by
    rintro x hx
    obtain ⟨i, t, rfl⟩ : ∃ i t, (κ₀ i (t, 0) : Space) = x := by
      simpa [C, κ, GraphClasper.tubeCores, -Prod.exists] using hx
    exact (κ₀ i (t, 0)).2
  have hC'KS : GraphClasper.tubeCores κ' ⊆ KS := by
    rw [GraphClasper.tubeCores_comp κ e, show GraphClasper.tubeCores κ =
      Subtype.val '' GraphClasper.tubeCores κ₀ from GraphClasper.tubeCores_comp κ₀ Subtype.val]
    exact image_mono (image_mono hKc)
  refine ⟨KS, (hK.image continuous_subtype_val).image he.continuous, hC'KS,
    fun _ ⟨_, ⟨w, _, rfl⟩, hw⟩ => ⟨w, hw⟩, fun {γ h U U'} hh hWoff hU' => ?_⟩
  intro j A hj hA hc D hD u hu
  set L := h '' lineTubes m 0
  set X₀ : Set Space := (A ∪ j '' L)ᶜ
  obtain ⟨Φ, hΦ, h0⟩ := hu
  have hX₀o : IsOpen X₀ := (hh.isClosed_union_image hj hA hc).isOpen_compl
  have hWX : ∀ x : W, (j ∘ e) x ∈ X₀ := fun x hm => hm.elim
    (fun hm => disjoint_left.1 hA hm (mem_range_self _))
    fun hm => hWoff x (hj.injective.mem_set_image.1 hm)
  let jW : W → X₀ := fun x => ⟨j (e x), hWX x⟩
  have hjWc : IsOpenEmbedding fun x : W => j (e x) :=
    (hj.comp he).comp W.2.isOpenEmbedding_subtypeVal
  have hjW : IsOpenEmbedding jW :=
    IsOpenEmbedding.of_comp _ hX₀o.isOpenEmbedding_subtypeVal hjWc
  set F' := Function.extend j (j ∘ F) id
  have hF'reg : IsTopologicalRegluing (fun i => j ∘ κ' i) F' fun i => j ∘ ν i :=
    hreg.extend hκ' hS hfix hj
  have hL : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, (j ∘ κ' i) q ∉ A ∪ j '' L :=
    fun i q _ => hWX (κ₀ i q)
  have hF'L : F' '' (A ∪ j '' L) = A ∪ j '' ((F ∘ h) '' lineTubes m 0) := by
    have hjL : F' '' (j '' L) = j '' ((F ∘ h) '' lineTubes m 0) := by
      rw [image_image, image_congr fun y _ => hj.injective.extend_apply (j ∘ F) id y,
        image_comp F h, image_comp j F]
    rw [image_union, image_congr (fun y hy => show F' y = id y from
      Function.extend_apply' _ _ _ fun hr => disjoint_left.1 hA hy hr), image_id, hjL]
  have hX₀ne : Nonempty ↥X₀ := ⟨jW (Classical.arbitrary W)⟩
  obtain ⟨w₀, hw₀W, hw₀C⟩ : ∃ x ∈ W, x ∉ C := by
    by_contra! hall
    have hWC : (W : Set Space) = C := Subset.antisymm hall hCW
    rcases isClopen_iff.1 (⟨hWC ▸ hCc, W.2⟩ : IsClopen (W : Set Space)) with h0 | h0
    · exact (Set.ext_iff.1 h0 (Classical.arbitrary W : W).1).1 (Classical.arbitrary W : W).2
    · exact noncompact_univ Space (h0 ▸ hWC ▸ hκ.isCompact_tubeCores)
  have hne' : Nonempty ↥(F' '' (A ∪ j '' L))ᶜ := by
    refine ⟨⟨F' (j (e w₀)), fun ⟨q, hq, hqe⟩ => hWX ⟨w₀, hw₀W⟩ ?_⟩⟩
    have hi : InjOn F' (GraphClasper.tubeCores fun i => j ∘ κ' i)ᶜ :=
      injOn_iff_injective.2 hF'reg.1.injective
    have hqC : q ∉ GraphClasper.tubeCores fun i => j ∘ κ' i := fun hm => by
      obtain ⟨i, t, rfl⟩ : ∃ i t, j (κ' i (t, 0)) = q := by
        simpa [GraphClasper.tubeCores, -Prod.exists] using hm
      exact hL i (t, 0) ⟨trivial, mem_ball_self one_pos⟩ hq
    have hwC : j (e w₀) ∉ GraphClasper.tubeCores fun i => j ∘ κ' i := by
      rw [GraphClasper.tubeCores_comp, GraphClasper.tubeCores_comp, hj.injective.mem_set_image,
        he.injective.mem_set_image]
      exact hw₀C
    rw [hi hqC hwC hqe] at hq
    exact hq
  obtain ⟨κX, ψX, σX, hκX, hψX, hκXe, hCX, hψXe⟩ :=
    hF'reg.exists_restrict (hκ'.comp hj) (L := A ∪ j '' L) hL
  have hreg' : IsTopologicalRegluing (fun i => jW ∘ κ₀ i) ψX σX := by
    have e' : GraphClasper.tubeCores (fun i => jW ∘ κ₀ i) = GraphClasper.tubeCores κX :=
      iUnion_congr fun i => congrArg range (funext fun t => Subtype.ext
        (hκXe i (t, 0) ⟨trivial, mem_ball_self one_pos⟩).symm)
    obtain ⟨g1, g2, g3, g4, g5⟩ := hψX
    refine ⟨e' ▸ g1, g2, e' ▸ g3, e' ▸ g4, fun i t θ r hr => ?_⟩
    rw [← g5 i t θ r hr]
    exact congrArg ψX (Subtype.ext (hκXe i _ ⟨trivial, mem_ball_zero_iff.2 (by
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1] using hr.2)⟩).symm)
  have hout' : ∀ z, (Φ z : Space) ∉ j '' KS := fun z hm => by
    rw [hΦ] at hm
    by_cases hr : (z : Space) ∈ range j
    · obtain ⟨v, hv⟩ := hr
      rw [← hv, hj.injective.extend_apply, Function.comp_apply,
        hj.injective.mem_set_image] at hm
      have hvU : v ∈ U' := not_not.1 fun hn => hD z.2 (.inl ⟨v, .inl hn, hv⟩)
      exact hU' hvU hm
    · rw [Function.extend_apply' _ _ _ hr] at hm
      exact hr (image_subset_range _ _ hm)
  have hpC : ∀ z, ((Φ z : ↥X₀) : Space) ∉ GraphClasper.tubeCores fun i => j ∘ κ' i := fun z hm =>
    hout' z (image_mono hC'KS ((GraphClasper.tubeCores_comp κ' j).le hm))
  let Φ' : C(D, ↥(F' '' (A ∪ j '' L))ᶜ) := ⟨fun z => ψX (Φ z),
    (continuousOn_iff_continuous_domRestrict.2 hψX.1.continuous).comp_continuous Φ.continuous
      fun z hm => hpC z (hCX.le hm)⟩
  have hΦ'0 : integralH1.map Φ' u = 0 := by
    refine hdies ?_ hjW hreg' Φ (fun z ⟨w', hw', e'⟩ => hout' z ?_) u h0 Φ' fun _ => rfl
    · exact TopManifold.isTopologicalManifold_euclideanSpace.of_isOpen hX₀o
    · rw [← e']
      exact mem_image_of_mem j (mem_image_of_mem e (mem_image_of_mem _ hw'))
  let back : C(↥(F' '' (A ∪ j '' L))ᶜ, ↥(A ∪ j '' ((F ∘ h) '' lineTubes m 0))ᶜ) :=
    restrictPair (ContinuousMap.id Space) fun y hy => hF'L ▸ hy
  refine ⟨back.comp Φ', fun z => ?_, by rw [integralH1.map_comp_apply, hΦ'0, map_zero]⟩
  show (ψX (Φ z) : Space) = _
  rw [hψXe _ (hpC z), hΦ]
  by_cases hr : (z : Space) ∈ range j
  · obtain ⟨v, hv⟩ := hr
    rw [← hv, hj.injective.extend_apply, hj.injective.extend_apply]
    exact hj.injective.extend_apply (j ∘ F) id (h v)
  · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr]
    exact Function.extend_apply' _ _ _ hr

/-- **The fillings.**  Surgery along the clasper in a filling by a germ is a filling by the germ
followed by the map which carries the surgery out. -/
theorem exists_surgery_filling {W : TopologicalSpace.Opens Space} [Nonempty W]
    {G : GraphClasper ((Manifold.Orientation.euclidean 3).restrictOpens W) (∅ : Set W)}
    (hconn : IsConnected G.carrier) (hA : G.IsAllowable) {U₀ : Set W}
    {κ₀ : Fin G.numEdges × Bool → ℝ × ℂ → W} (hκG : G.IsSurgeryTube U₀ κ₀)
    {e : Space → Space} (he : IsOpenEmbedding e) (hec : ContDiff ℝ ∞ e)
    (hed : ∀ x, 0 < (fderiv ℝ e x).det) {F : Space → Space}
    {ν : Fin G.numEdges × Bool → ℝ × ℂ → Space}
    (hreg : IsTopologicalRegluing (fun i q => e (κ₀ i q)) F ν)
    (hFo : ∀ p ∉ GraphClasper.tubeCores (fun i q => e (κ₀ i q)),
      Carries spaceClass spaceClass F p)
    {h : Space → Space} {U U' : Set Space} (hh : IsLineGerm γ h U)
    (hoff : ∀ x : W, e x ∉ h '' lineTubes m 0) (hU : U' ⊆ U) (hlU : lineTubes m 0 ⊆ U')
    (hhU : MapsTo h U' (GraphClasper.tubeCores fun i q => e (κ₀ i q))ᶜ) {M M₁ : Cobordism g f}
    {E : Space → M.carrier} (hM₁ : IsFilling M E m h U M₁) :
    ∃ N' : Cobordism g f, IsFilling M E m (F ∘ h) U' N' ∧ M₁.IsYkSurgery G.numNodes N' := by
  classical
  have hWoff : ∀ x ∈ W, e x ∉ h '' lineTubes m 0 := fun x hx => hoff ⟨x, hx⟩
  have hκ : IsOpenSolidTori fun i q => e (κ₀ i q) :=
    isOpenSolidTori_comp_of_isFramedTubes hκG.isFramedTubes
      (he.comp W.2.isOpenEmbedding_subtypeVal)
  obtain ⟨i, E', hM₁⟩ := hM₁
  have hψ : ∀ x ∈ W, (fun x => E' (e x)) x ∈ manifoldInterior 3 M₁.carrier := fun x hx =>
    hM₁.mem_interior _ (hWoff x hx)
  have hemb := isOpenEmbedding_domRestrict M₁ W.2
    (hM₁.continuousOn_inside.comp hec.continuous.continuousOn fun x hx => hWoff x hx)
    (fun a ha b hb e' => he.injective (hM₁.injOn_inside (hWoff a ha) (hWoff b hb) e'))
  have hecar : ∀ x, Carries spaceClass spaceClass e x := fun x =>
    (carries_spaceClass_of_hasFDerivAt isOpen_univ (mem_univ x) hec.continuous.continuousOn
      he.injective.injOn (hec.differentiable (by simp) x).hasFDerivAt).1 (hed x)
  let P : M₁.InteriorPiece :=
    { space := ⟨W, (Manifold.Orientation.euclidean 3).restrictOpens W⟩
      map := fun x => E' (e x)
      isOrientedPiece := isOrientedPiece_of_carries M₁ hemb.1 hψ fun x hx =>
        (hecar x).comp (hM₁.carries _ (hWoff x hx)) }
  have hκP : IsOpenSolidTori fun k => P.map ∘ κ₀ k :=
    isOpenSolidTori_comp_of_isFramedTubes hκG.isFramedTubes P.isOrientedPiece.1
  obtain ⟨N', hN'⟩ := M₁.exists_isSurgeryRelBoundary (fun k => P.map ∘ κ₀ k)
    (fun k => (hκP.1 k).1) hκP.2
  have hYk : M₁.IsYkSurgery G.numNodes N' :=
    ⟨P, G, hconn, hA, rfl, U₀, κ₀, hκG, hN'⟩
  obtain ⟨-, -, φ, ν', hregN, hφ⟩ := id hN'
  have hφo := Cobordism.preservesOn_regluing hκG.isFramedTubes hregN hφ
  have e₁ : (fun k => P.map ∘ κ₀ k) = fun k => E' ∘ fun q => e (κ₀ k q) := rfl
  rw [e₁] at hregN hφo
  obtain ⟨E'', hN''⟩ := hM₁.of_regluing (κ := fun k q => e (κ₀ k q)) hh hκ hreg
    (fun k q _ => hoff (κ₀ k q)) hFo hU hlU (fun v hv => hhU hv) hregN hφ hφo
  exact ⟨N', ⟨_, E'', hN''⟩, hYk⟩

/-- **One insertion.**  A box in which a realised braid on `N + 2` slots is inserted leads to the
moved tangle in every degree at most `N`. -/
theorem Reaches.of_isInserted {b : BraidWord (N + 2)} (hb : IsRealised N b)
    {obst : Finset (Fin (N + 2))} {X : Fin (N + 2) → Set Space}
    (hX : IsInsertion obst (BraidGroup.ofWord b) X) {e : Space → Space}
    (hI : IsInserted e obst X γ γ') {l : ℕ} (hl : 1 ≤ l) (hlN : l ≤ N) : Reaches l γ γ' := by
  classical
  obtain rfl := eq_empty_of_isInserted hI
  obtain ⟨G, U₀, κ₀, ⟨hconn, hn, hA, -⟩, hκG, ⟨R, hR, hfar⟩, F₁, ν₁, Φ₁, hreg, hsm, hdet,
    ⟨C₁, hC₁, hC₁w, hfix₁⟩, -, hΦ₁, hslot⟩ := exists_windowModel hb
  obtain ⟨w, Φ₂, hw, hΦ₂, hXw, -⟩ := id hX
  obtain ⟨D₀, hD₀, hD₀s⟩ := Canon.SlabTangle.carries_of_ofWord_eq hw.symm
  -- the motion of the window which puts the lines on the inserted arcs
  set Θ : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space := Φ₁.symm.trans (D₀.trans Φ₂) with hΘdef
  have hΘout : ∀ x ∉ slotBox (N + 2), Θ x = x := fun x hx => by
    have h1 : Φ₁.symm x = x := by
      conv_lhs => rw [← hΦ₁ x hx]
      exact Φ₁.symm_apply_apply x
    simp only [hΘdef, Diffeomorph.coe_trans, Function.comp_apply, h1]
    rw [hD₀ x fun hm => hx (Canon.SlabTangle.box_subset_slotBox hm), hΦ₂ x hx]
  set κ : Fin G.numEdges × Bool → ℝ × ℂ → Space := fun i q => (κ₀ i q : Space)
  set C := GraphClasper.tubeCores κ
  let W := punctured (N + 2)
  have hWbox : ∀ x ∈ W, x ∈ slotBox (N + 2) ∧ ∀ p, x ∉ slot p := fun x hx => by
    obtain ⟨hw', hne⟩ := mem_punctured.1 hx
    obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := hw'
    exact ⟨⟨⟨a0.le, b0.le⟩, ⟨a1.le, b1.le⟩, a2.le, b2.le⟩,
      fun p hp => hne p (lineCoord_eq_zero_of_mem_slot hp)⟩
  have hκ : IsOpenSolidTori κ := isOpenSolidTori_comp_of_isFramedTubes hκG.isFramedTubes
    W.2.isOpenEmbedding_subtypeVal
  have hCW : C ⊆ W := by
    rintro x hx
    obtain ⟨i, t, rfl⟩ : ∃ i t, (κ₀ i (t, 0) : Space) = x := by
      simpa [C, κ, GraphClasper.tubeCores, -Prod.exists] using hx
    exact (κ₀ i (t, 0)).2
  have hCc : IsClosed C := hκ.isCompact_tubeCores.isClosed
  set F₂ : Space → Space := Θ ∘ F₁
  have hF₂ : IsTopologicalRegluing κ F₂ fun i => Θ ∘ ν₁ i :=
    hreg.comp_homeomorph Θ.toHomeomorph
  set S₂ : Set Space := C₁ ∪ slotBox (N + 2)
  have hS₂ : IsCompact S₂ := hC₁.union (Canon.SlabTangle.isCompact_slotBox _)
  have hid₂ : ∀ x ∉ S₂, F₂ x = x := fun x hx => by
    show Θ (F₁ x) = x
    rw [hfix₁ x fun hm => hx (.inl hm), hΘout x fun hm => hx (.inr hm)]
  have hF₂slot : ∀ p, F₂ '' slot p = X p := fun p => by
    rw [image_comp, hslot p, hXw p]
    simp [hΘdef, image_image, hD₀s]
  -- the same in the box
  have hpos := hI.1
  have hz := hI.2.1
  have he : IsOpenEmbedding e := hpos.1
  have hec : ContDiff ℝ ∞ e := hpos.2.1.contDiff
  have hed : ∀ x, 0 < (fderiv ℝ e x).det := det_pos_of_isPositiveEmbedding hpos
  set κ' : Fin G.numEdges × Bool → ℝ × ℂ → Space := fun i => e ∘ κ i
  set C' := GraphClasper.tubeCores κ'
  have hC'eq : C' = e '' C := GraphClasper.tubeCores_comp κ e
  have hκ' : IsOpenSolidTori κ' := hκ.comp he
  set F := Function.extend e (e ∘ F₂) id
  have hFreg : IsTopologicalRegluing κ' F fun i => e ∘ (Θ ∘ ν₁ i) := hF₂.extend hκ hS₂ hid₂ he
  have hFe : ∀ x, F (e x) = e (F₂ x) := fun x => he.injective.extend_apply _ _ x
  have hout : ∀ y ∉ range e, F y = y := fun y hy => Function.extend_apply' _ _ _ hy
  have hFfix : ∀ y ∉ e '' S₂, F y = y := fun y hy => by
    by_cases hr : y ∈ range e
    · obtain ⟨x, rfl⟩ := hr
      rw [hFe, hid₂ x fun hm => hy ⟨x, hm, rfl⟩]
    · exact hout y hr
  have hFbox : ∀ y ∉ e '' slotBox (N + 2), F y = y := fun y hy => by
    by_cases hr : y ∈ range e
    · obtain ⟨x, rfl⟩ := hr
      have hx : x ∉ slotBox (N + 2) := fun hm => hy ⟨x, hm, rfl⟩
      have hxw : x ∉ window (N + 2) := fun hm => hx (by
        obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := hm
        exact ⟨⟨a0.le, b0.le⟩, ⟨a1.le, b1.le⟩, a2.le, b2.le⟩)
      rw [hFe]
      show e (Θ (F₁ x)) = e x
      rw [hfix₁ x fun hm => hxw (hC₁w hm), hΘout x hx]
    · exact hout y hr
  have hFi : InjOn F C'ᶜ := injOn_iff_injective.2 hFreg.1.injective
  have hC'o : IsOpen C'ᶜ := hκ'.isCompact_tubeCores.isClosed.isOpen_compl
  have hdiff : ∀ y ∈ C'ᶜ, ContDiffAt ℝ ∞ F y ∧ 0 < (fderiv ℝ F y).det := fun y hy => by
    by_cases hr : y ∈ range e
    · obtain ⟨x, rfl⟩ := hr
      have hx : x ∈ Cᶜ := fun hm => hy (hC'eq ▸ ⟨x, hm, rfl⟩)
      let einv : OpenPartialHomeomorph Space Space :=
        he.toOpenPartialHomeomorph e
      have hnz : (fderiv ℝ e x).det ≠ 0 := (hed x).ne'
      let A : Space ≃L[ℝ] Space :=
        (LinearMap.equivOfDetNeZero (fderiv ℝ e x).toLinearMap hnz).toContinuousLinearEquiv
      have hA : HasFDerivAt e (A : Space →L[ℝ] Space) x := by
        rw [show (A : Space →L[ℝ] Space) = fderiv ℝ e x from
          ContinuousLinearMap.ext fun v => rfl]
        exact (hec.differentiable (by simp) x).hasFDerivAt
      have hsymm : ContDiffAt ℝ ∞ einv.symm (e x) :=
        einv.contDiffAt_symm (he.toOpenPartialHomeomorph_target e ▸ mem_range_self x)
          (f₀' := A) (by rwa [show einv.symm (e x) = x from
            he.toOpenPartialHomeomorph_left_inv e])
          hec.contDiffAt
      have hF₂x : ContDiffAt ℝ ∞ F₂ x :=
        Θ.contMDiff.contDiff.contDiffAt.comp x
          ((contMDiffOn_iff_contDiffOn.1 hsm).contDiffAt (hCc.isOpen_compl.mem_nhds hx))
      have hev : F =ᶠ[𝓝 (e x)] (e ∘ F₂) ∘ einv.symm := by
        filter_upwards [he.isOpen_range.mem_nhds (mem_range_self x)] with z hz
        obtain ⟨x', rfl⟩ := hz
        rw [hFe, Function.comp_apply, show einv.symm (e x') = x' from
          he.toOpenPartialHomeomorph_left_inv e]
        rfl
      have hcomp : ContDiffAt ℝ ∞ ((e ∘ F₂) ∘ einv.symm) (e x) := by
        refine ContDiffAt.comp (e x) ?_ hsymm
        rw [show einv.symm (e x) = x from he.toOpenPartialHomeomorph_left_inv e]
        exact hec.contDiffAt.comp x hF₂x
      have hFd : ContDiffAt ℝ ∞ F (e x) := hcomp.congr_of_eventuallyEq hev
      refine ⟨hFd, ?_⟩
      have hΘpos : 0 < (fderiv ℝ Θ (F₁ x)).det :=
        det_pos_of_eq_self Θ (Canon.SlabTangle.isCompact_slotBox _) hΘout (F₁ x)
      have hF₂d : 0 < (fderiv ℝ F₂ x).det := by
        rw [show F₂ = Θ ∘ F₁ from rfl, fderiv_comp x
          (Θ.contMDiff.contDiff.differentiable (by simp) _)
          (((contMDiffOn_iff_contDiffOn.1 hsm).contDiffAt
            (hCc.isOpen_compl.mem_nhds hx)).differentiableAt (by simp))]
        simpa [ContinuousLinearMap.det] using mul_pos hΘpos (hdet x hx)
      have h1 := fderiv_comp x (hFd.differentiableAt (by simp)) (hec.differentiable (by simp) x)
      rw [show F ∘ e = e ∘ F₂ from funext hFe,
        fderiv_comp x (hec.differentiable (by simp) _) (hF₂x.differentiableAt (by simp))] at h1
      have h2 : LinearMap.det (fderiv ℝ e (F₂ x)).toLinearMap *
          LinearMap.det (fderiv ℝ F₂ x).toLinearMap = LinearMap.det (fderiv ℝ F (e x)).toLinearMap *
            LinearMap.det (fderiv ℝ e x).toLinearMap := by
        rw [← LinearMap.det_comp, ← LinearMap.det_comp]
        exact congrArg (fun L : Space →L[ℝ] Space => LinearMap.det L.toLinearMap) h1
      have h3 : 0 < LinearMap.det (fderiv ℝ e (F₂ x)).toLinearMap *
          LinearMap.det (fderiv ℝ F₂ x).toLinearMap := mul_pos (hed _) hF₂d
      rw [h2] at h3
      exact pos_of_mul_pos_left h3 (hed x).le
    · have hev : F =ᶠ[𝓝 y] id := by
        filter_upwards [(hS₂.image hec.continuous).isClosed.isOpen_compl.mem_nhds
          fun ⟨x, _, hx⟩ => hr ⟨x, hx⟩] with z hz
        exact hFfix z hz
      refine ⟨contDiffAt_id.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq, fderiv_id]
      simp [ContinuousLinearMap.det]
  have hFsm : ContDiffOn ℝ ∞ F C'ᶜ := fun y hy => (hdiff y hy).1.contDiffWithinAt
  -- the strands
  have hγbox : (⋃ i, range (γ.toFun i)) ∩ e '' slotBox (N + 2) = e '' ⋃ p : Fin (N + 2), slot p := by
    rw [iUnion_range_inter_box γ hz, hI.2.2.2.1]
    simp
  have hγ'box : (⋃ i, range (γ'.toFun i)) ∩ e '' slotBox (N + 2) = e '' ⋃ p, X p := by
    rw [iUnion_range_inter_box γ' hz, hI.2.2.2.2.1]
    simp
  have himg : F '' (⋃ i, range (γ.toFun i)) = ⋃ i, range (γ'.toFun i) := by
    conv_lhs => rw [← sdiff_union_inter (⋃ i, range (γ.toFun i)) (e '' slotBox (N + 2))]
    conv_rhs => rw [← sdiff_union_inter (⋃ i, range (γ'.toFun i)) (e '' slotBox (N + 2))]
    rw [image_union, hγbox, hγ'box, image_congr (fun y hy => hFbox y hy.2), image_id',
      iUnion_range_sdiff_box hI]
    congr 1
    rw [← iUnion_congr hF₂slot, ← image_iUnion, image_image, image_image,
      image_congr fun x _ => hFe x]
  have hreg' : IsTopologicalRegluing (fun i q => e (κ₀ i q)) F fun i => e ∘ (Θ ∘ ν₁ i) := hFreg
  obtain ⟨KS, hKS, hC'KS, hKW, hpres⟩ :=
    exists_compact_preserves (m := m) hconn (hA (by omega)) hκG he hreg'
      (hS₂.image hec.continuous) hFfix
  intro h U hh
  have hWoff : ∀ x : punctured (N + 2), e x ∉ h '' lineTubes m 0 := fun x hm => by
    rw [hh.image_lineTubes] at hm
    obtain ⟨p, hp⟩ := mem_iUnion.1
      (he.injective.mem_set_image.1 (hγbox.le ⟨hm, x, (hWbox x x.2).1, rfl⟩))
    exact (hWbox x x.2).2 p hp
  set U' := U ∩ h ⁻¹' KSᶜ
  have hU'o : IsOpen U' :=
    hh.contDiffOn.continuousOn.isOpen_inter_preimage hh.isOpen hKS.isClosed.isOpen_compl
  have hlU' : lineTubes m 0 ⊆ U' := fun x hx => ⟨hh.lines_subset hx, fun hm => by
    obtain ⟨w', e'⟩ := hKW hm
    exact hWoff w' ⟨x, hx, e'.symm⟩⟩
  have hU'c : IsCompact U'ᶜ := by
    obtain ⟨C₀, hC₀, hC₀U, hid₀⟩ := hh.eventually_id
    refine ((hh.isCompact_compl.union hC₀).union hKS).of_isClosed_subset hU'o.isClosed_compl
      fun x hx => ?_
    by_cases hxU : x ∈ U
    · by_cases hxC : x ∈ C₀
      · exact .inl (.inr hxC)
      · refine .inr ?_
        have hm : h x ∈ KS := not_not.1 fun hn => hx ⟨hxU, hn⟩
        rwa [hid₀ x hxC] at hm
    · exact .inl (.inl hxU)
  have hhO : MapsTo h U' C'ᶜ := fun x hx hm => hx.2 (hC'KS hm)
  have hh' : IsLineGerm γ' (F ∘ h) U' := hh.comp inter_subset_left hU'o hlU' hU'c hC'o hhO hFsm
    hFi (fun y hy => (hdiff y hy).2) (hS₂.image hec.continuous) hFfix himg
  refine ⟨F ∘ h, U', inter_subset_left, hh', hpres hh hWoff fun x hx => hx.2,
    fun g f M E M₁ hM₁ => ?_⟩
  obtain ⟨N', hN', hYk⟩ := exists_surgery_filling hconn (hA (by omega)) hκG he hec hed hreg'
    (fun p hp => (carries_spaceClass_of_hasFDerivAt hC'o hp hFsm.continuousOn hFi
      ((hdiff p hp).1.differentiableAt (by simp)).hasFDerivAt).1 (hdiff p hp).2)
    hh hWoff inter_subset_left hlU' hhO hM₁
  refine ⟨N', hN', .single ⟨M₁, N', rfl, rfl, ?_⟩⟩
  have hdown : ∀ d k, 1 ≤ k → M₁.IsYkSurgery (k + d) N' → M₁.IsYkSurgery k N' := by
    intro d
    induction d with
    | zero => exact fun k _ h => h
    | succ d ih =>
      exact fun k hk h => (ih (k + 1) (by omega)
        (by rwa [show k + 1 + d = k + (d + 1) by omega])).of_succ hk
  exact hdown (N - l) l hl (by rwa [hn, show N = l + (N - l) by omega] at hYk)

/-- Tangles congruent modulo box moves of weight `2 * (l + 1)` reach one another in degree `l`. -/
theorem reaches_of_isCongruent {l : ℕ} (hl : 1 ≤ l)
    (hc : γ.IsCongruent (2 * (l + 1)) γ') : Reaches l γ γ' ∧ Reaches l γ' γ := by
  let R : SlabTangle m 0 → SlabTangle m 0 → Prop := fun a b => Reaches l a b ∧ Reaches l b a
  have hR : Equivalence R :=
    ⟨fun a => ⟨.refl l a, .refl l a⟩, fun h => ⟨h.2, h.1⟩,
      fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩
  have hiso : ∀ {a b : SlabTangle m 0}, a.IsIsotopic b → R a b := fun h =>
    ⟨.of_isIsotopic h, .of_isIsotopic (.symm _ _ h)⟩
  have hbox : ∀ {N : ℕ}, l ≤ N → ∀ {b b' : BraidWord (N + 2)}, IsRealised N b → IsRealised N b' →
      BraidGroup.ofWord b' = (BraidGroup.ofWord b)⁻¹ →
      Canon.BraidGroup.toPerm (BraidGroup.ofWord b) = 1 →
      Canon.SlabTangle.RelatesInsertions R b := fun {N} hN {b b'} hb hb' hbb hperm obst hne => by
    obtain ⟨X, -, -, hX, -⟩ := hb.exists_insertion hne
    refine ⟨X, hX, fun e a a' hI => ⟨Reaches.of_isInserted hb hX hI hl hN, ?_⟩⟩
    have hY := hX.mirror hperm
    obtain ⟨e', a'', hI', hi⟩ := hI.exists_back hX hperm hY
    rw [← hbb] at hY
    exact (Reaches.of_isInserted hb' hY hI' hl hN).trans (.of_isIsotopic hi)
  have htree : ∀ {N : ℕ} {t : BraidWord (N + 2)} {obst : Finset (Fin (N + 2))}
      {X : Fin (N + 2) → Set Space} {e : Space → Space} {a a' : SlabTangle m 0},
      BraidWord.IsTreeWord N t → obst ≠ Finset.univ → 2 * (l + 1) ≤ N + (N + 2 - obst.card) →
      IsInsertion obst (BraidGroup.ofWord t) X → IsInserted e obst X a a' → R a a' := by
    intro N t obst X e a a' ht hobst hw hX hI
    have hN : l ≤ N := by omega
    have hbr := Canon.SlabTangle.isRealised_brunnianWord N
    have hbr' := Canon.SlabTangle.isRealised_invWord_brunnianWord N
    have hp := BraidWord.toPerm_brunnianWord N
    refine Canon.SlabTangle.rel_of_treeWord ht hobst hX hI hR hiso
      (hbox hN hbr hbr' (BraidWord.braid_invWord _) hp) (hbox hN hbr' hbr ?_ ?_)
    · rw [BraidWord.braid_invWord, inv_inv]
    · rw [BraidWord.braid_invWord, map_inv, hp, inv_one]
  suffices R γ γ' from this
  induction hc with
  | rel a b hab =>
    rcases hab with ⟨N, t, obst, X, e, ht, hobst, hw, hX, hI⟩ | hj
    · rcases ht with ht | ht
      · exact htree ht hobst hw hX hI
      · have hp := Canon.SlabTangle.toPerm_treeWord (Or.inr ht)
        have hY := hX.mirror hp
        obtain ⟨e', δ, hδ, hδi⟩ := hI.exists_back hX hp hY
        rw [← BraidWord.braid_invWord] at hY
        exact hR.symm (hR.trans (htree ht hobst hw hY hδ) (hiso hδi))
    · exact hiso (.rel _ _ hj)
  | refl a => exact hR.refl a
  | symm a b _ ih => exact hR.symm ih
  | trans a b c _ _ ih₁ ih₂ => exact hR.trans ih₁ ih₂

/-- An untwisted germ which is moved with the classes kept stays untwisted. -/
theorem IsUntwisted.of_preserves_right {h h' : Space → Space} {U U' : Set Space}
    (hh' : IsLineGerm γ' h' U') (hu : IsUntwisted m h U)
    (hp : Preserves m h h' U') : IsUntwisted m h' U' := by
  obtain ⟨V, hVU, hV, hlV, hVc, hu⟩ := hu
  refine ⟨V ∩ U', inter_subset_right, hV.inter hh'.isOpen, subset_inter hlV hh'.lines_subset, ?_,
    fun D hD u h0 => ?_⟩
  · rw [compl_inter]
    exact hVc.union hh'.isCompact_compl
  have key := hp id ∅ IsOpenEmbedding.id (empty_disjoint _)
    (by simpa using isClosed_lineTubes (m := m) 0) D (fun x hx => by
      simpa using ⟨(hD hx).1.2, (hD hx).2⟩) u
  simp only [empty_union, image_id, Function.extend_id] at key
  exact key (hu D (fun x hx => ⟨(hD hx).1.1, (hD hx).2⟩) u h0)

/-- **Fillings along a congruence.**  From a filling by an untwisted germ of `γ` surgeries of
degree `l` lead to one by an untwisted germ of a tangle congruent to `γ`. -/
theorem exists_filling_of_congruent {M N : Cobordism g f} {E : Space → M.carrier} {l : ℕ}
    (hl : 1 ≤ l) (hc : γ.IsCongruent (2 * (l + 1)) γ') {h : Space → Space} {U : Set Space}
    (hh : IsLineGerm γ h U) (hu : IsUntwisted m h U) (hN : IsFilling M E m h U N) :
    ∃ (h' : Space → Space) (U' : Set Space) (N' : Cobordism g f), IsLineGerm γ' h' U' ∧
      IsUntwisted m h' U' ∧ IsFilling M E m h' U' N' ∧
      Relation.ReflTransGen (surgeryStep l) (Quot.mk _ N : CobordismClass g f) (Quot.mk _ N') := by
  obtain ⟨h', U', -, hh', hp, hfill⟩ := (reaches_of_isCongruent hl hc).1 h U hh
  obtain ⟨N', hN', hs⟩ := hfill g f M E N hN
  exact ⟨h', U', N', hh', hu.of_preserves_right hh' hp, hN', hs⟩

end FiniteTypeFoundations.Slots

end
