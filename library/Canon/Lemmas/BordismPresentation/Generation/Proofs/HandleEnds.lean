/-
Bordisms of surfaces homeomorphic relative to the incoming end.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.Equiv
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.BordismPresentation.Generation.Assembly.DiffeoClasses
import Canon.Lemmas.BordismPresentation.Generation.Handle.EndIsotopy
import Canon.Lemmas.BordismPresentation.Model.CollarInset
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoSmoothing
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# Homeomorphisms relative to the incoming end

Let `W : L → L'` and `W' : L → M'` be three-dimensional bordisms and `ψ` a homeomorphism between
their spaces which respects the incoming end point by point.  It carries the outgoing end to the
outgoing end, where it is isotopic to a diffeomorphism `b`.  The isotopy is absorbed in a thin
collar, and straightening along the collars and smoothing inside give a diffeomorphism `Φ` which
agrees with the collars, through `b` at the outgoing end; nothing is changed on a given closed set
of interior points.  Such a `Φ` preserves orientation on the components which meet the incoming
end, so if these are all components then `W'` is `W` relabelled by `b`: no orientation is asked
of `ψ`.

## Main results

* `BordismPresentation.Handle.exists_diffeomorph_of_homeomorph_of_isotopic`,
  `BordismPresentation.Handle.exists_diffeomorph_of_homeomorph`: the diffeomorphisms.
* `BordismPresentation.Handle.preservesAt_of_inEnd_mem_connectedComponent`: its sign.
* `BordismPresentation.Handle.mk_eq_comp_ofDiffeo`: the classes, given the sign.
* `BordismPresentation.Handle.exists_eq_comp_of_homeomorph`: the classes, when every component
  meets the incoming end.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter Manifold Topology CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Handle

open Generation

variable {L L' M' : ClosedOrientedManifold 2} {W : BordismB L L'} {W' : BordismB L M'}

/-- The boundary of a bordism consists of the points of its two ends. -/
theorem mem_boundary_iff {A B : ClosedOrientedManifold 2} (V : BordismB A B) (v : V.carrier) :
    v ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
      (∃ x, V.inEnd x = v) ∨ ∃ y, V.outEnd y = v := by
  rw [V.boundary_eq]
  have hz : ∀ {t : EuclideanHalfSpace 1}, t.1 0 = 0 ↔ t = halfLineMk 0 := fun {t} =>
    ⟨fun h => halfLine_ext (h.trans (halfLineCoord_mk_of_nonneg le_rfl).symm),
      fun h => h ▸ halfLineCoord_mk_of_nonneg le_rfl⟩
  refine or_congr ⟨?_, fun ⟨x, hx⟩ => ⟨(halfLineMk 0, x), hz.2 rfl, hx⟩⟩
    ⟨?_, fun ⟨x, hx⟩ => ⟨(halfLineMk 0, x), hz.2 rfl, hx⟩⟩ <;>
  · rintro ⟨⟨t, x⟩, ht, hx⟩
    obtain rfl : t = halfLineMk 0 := hz.1 ht
    exact ⟨x, hx⟩

/-- A closed set which misses the end of a collar misses all levels near it. -/
theorem exists_level_notMem {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    [CompactSpace F] {c : EuclideanHalfSpace 1 × F → X} (hc : Continuous c) {K : Set X}
    (hK : IsClosed K) (h0 : ∀ y, c (halfLineMk 0, y) ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p, halfLineCoord p.1 ≤ δ → c p ∉ K := by
  have hS : IsCompact ((halfLineMk '' Icc (0 : ℝ) 1) ×ˢ (univ : Set F) ∩ c ⁻¹' K) :=
    ((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).inter_right
      (hK.preimage hc)
  have hmem : ∀ p : EuclideanHalfSpace 1 × F, halfLineCoord p.1 ≤ 1 → c p ∈ K →
      p ∈ (halfLineMk '' Icc (0 : ℝ) 1) ×ˢ (univ : Set F) ∩ c ⁻¹' K := fun p hp hpK =>
    ⟨⟨⟨halfLineCoord p.1, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩, mem_univ _⟩, hpK⟩
  rcases ((halfLineMk '' Icc (0 : ℝ) 1) ×ˢ (univ : Set F) ∩ c ⁻¹' K).eq_empty_or_nonempty
    with he | hne
  · exact ⟨1, one_pos, fun p hp hpK => (he ▸ hmem p hp hpK : p ∈ (∅ : Set _))⟩
  obtain ⟨r, hr, hmin⟩ := hS.exists_isMinOn hne
    (continuous_halfLineCoord.comp continuous_fst).continuousOn
  have hr0 : 0 < halfLineCoord r.1 := (halfLineCoord_nonneg _).lt_of_ne fun h => h0 r.2 <| by
    have : r.1 = halfLineMk 0 := halfLine_ext (by rw [halfLineCoord_mk_of_nonneg le_rfl, ← h])
    rw [← this]
    exact hr.2
  refine ⟨min 1 (halfLineCoord r.1 / 2), lt_min one_pos (by linarith), fun p hp hpK => ?_⟩
  have h := hmin (hmem p (hp.trans (min_le_left _ _)) hpK)
  have h' : halfLineCoord r.1 ≤ halfLineCoord p.1 := h
  linarith [hp.trans (min_le_right _ _)]

/-- A homeomorphism relative to the incoming end restricts to a homeomorphism of the outgoing
ends. -/
theorem exists_outEnd_homeomorph (ψ : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ x, ψ (W.inEnd x) = W'.inEnd x) :
    ∃ θ : L'.carrier ≃ₜ M'.carrier, ∀ y, W'.outEnd (θ y) = ψ (W.outEnd y) := by
  have hinjO : ∀ {A B : ClosedOrientedManifold 2} (V : BordismB A B), Injective V.outEnd :=
    fun V x y h => congrArg Prod.snd (V.injective_outCollar h)
  have hne : ∀ {A B : ClosedOrientedManifold 2} (V : BordismB A B) x y,
      V.inEnd x ≠ V.outEnd y := fun V x y h =>
    disjoint_left.1 V.disjoint_range (mem_range_self (_, x)) ⟨(_, y), h.symm⟩
  have hbd := Brouwer.image_boundary_of_homeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ
  have hout : ψ '' range W.outEnd = range W'.outEnd := by
    ext v
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      have hv : ψ (W.outEnd y) ∈ (𝓡∂ (2 + 1)).boundary W'.carrier :=
        hbd ▸ mem_image_of_mem ψ ((mem_boundary_iff W _).2 (.inr ⟨y, rfl⟩))
      rcases (mem_boundary_iff W' _).1 hv with ⟨x, hx⟩ | h
      · exact absurd (ψ.injective ((hin x).trans hx)) (hne W x y)
      · exact h
    · rintro ⟨z, rfl⟩
      have hv : W'.outEnd z ∈ ψ '' (𝓡∂ (2 + 1)).boundary W.carrier :=
        hbd ▸ (mem_boundary_iff W' _).2 (.inr ⟨z, rfl⟩)
      obtain ⟨w, hw, hwv⟩ := hv
      rcases (mem_boundary_iff W _).1 hw with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact absurd ((hin x).symm.trans hwv) (hne W' x z)
      · exact ⟨_, ⟨y, rfl⟩, hwv⟩
  let e : L'.carrier ≃ₜ range W.outEnd :=
    (W.outEnd.continuous.isClosedEmbedding (hinjO W)).isEmbedding.toHomeomorph
  let e' : M'.carrier ≃ₜ range W'.outEnd :=
    (W'.outEnd.continuous.isClosedEmbedding (hinjO W')).isEmbedding.toHomeomorph
  let θ : L'.carrier ≃ₜ M'.carrier :=
    (e.trans ((ψ.image (range W.outEnd)).trans (Homeomorph.setCongr hout))).trans e'.symm
  have hθ : ∀ y, W'.outEnd (θ y) = ψ (W.outEnd y) := fun y =>
    congrArg Subtype.val (e'.apply_symm_apply _)
  exact ⟨θ, hθ⟩

/-- **A homeomorphism relative to the incoming end is made smooth, with the smoothed outgoing map
given.**  Let `q` be a diffeomorphism isotopic to the restriction of `ψ` to the outgoing ends.
There are a diffeomorphism `Φ` and a homeomorphism `ψ₁` which agree with the collars below a
level, through `q` on the outgoing side, and `ψ₁` agrees with `ψ` on a given closed set of
interior points. -/
theorem exists_diffeomorph_of_homeomorph_of_isotopic (ψ : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ x, ψ (W.inEnd x) = W'.inEnd x) {θ : L'.carrier ≃ₜ M'.carrier}
    (hθ : ∀ y, W'.outEnd (θ y) = ψ (W.outEnd y)) {q : L'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier}
    (hq : Canon.AreIsotopic θ q.toHomeomorph) {K : Set W.carrier} (hK : IsClosed K)
    (hKi : ∀ w ∈ K, (𝓡∂ (2 + 1)).IsInteriorPoint w) :
    ∃ (Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
      (ψ₁ : W.carrier ≃ₜ W'.carrier) (ε : ℝ), 0 < ε ∧ EqOn ψ₁ ψ K ∧
      (∀ p, halfLineCoord p.1 < ε →
        Φ (W.inCollar p) = W'.inCollar p ∧ ψ₁ (W.inCollar p) = W'.inCollar p) ∧
      ∀ p, halfLineCoord p.1 < ε → Φ (W.outCollar p) = W'.outCollar (p.1, q p.2) ∧
        ψ₁ (W.outCollar p) = W'.outCollar (p.1, q p.2) := by
  have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨F, hF, hF0, hF1⟩ := hq
  let c : EuclideanHalfSpace 1 × M'.carrier → W.carrier := W.outCollar ∘ Prod.map id q.symm
  have hcl : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c :=
    isLocalDiffeomorph_comp_prodMap_id q.symm W.isLocalDiffeomorph_outCollar
  have hci : Injective c := injective_comp_prodMap_id q.symm W.injective_outCollar
  have hemb : ∀ {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
      {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
      {f : EuclideanHalfSpace 1 × A → X},
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ f → Injective f →
        IsOpenEmbedding f :=
    fun hf hi => IsOpenEmbedding.of_continuous_injective_isOpenMap hf.contMDiff.continuous hi
      hf.isOpenMap
  have hI := hemb W.isLocalDiffeomorph_inCollar W.injective_inCollar
  have hI' := hemb W'.isLocalDiffeomorph_inCollar W'.injective_inCollar
  have hO := hemb hcl hci
  have hO' := hemb W'.isLocalDiffeomorph_outCollar W'.injective_outCollar
  have hcr : range c = range W.outCollar :=
    (surjective_id.prodMap q.symm.surjective).range_comp W.outCollar
  -- the levels below which the collars miss the set
  have hnb : ∀ {A B : ClosedOrientedManifold 2} (V : BordismB A B) {C : Set V.carrier},
      (∀ v ∈ C, (𝓡∂ (2 + 1)).IsInteriorPoint v) →
      (∀ x, V.inEnd x ∉ C) ∧ ∀ y, V.outEnd y ∉ C := by
    intro A B V C hC
    have h : ∀ v, v ∈ (𝓡∂ (2 + 1)).boundary V.carrier → v ∉ C := fun v hv hvC => by
      rw [← (𝓡∂ (2 + 1)).compl_interior] at hv
      exact hv (hC v hvC)
    exact ⟨fun x => h _ ((mem_boundary_iff V _).2 (.inl ⟨x, rfl⟩)),
      fun y => h _ ((mem_boundary_iff V _).2 (.inr ⟨y, rfl⟩))⟩
  have hK' : ∀ v ∈ ψ '' K, (𝓡∂ (2 + 1)).IsInteriorPoint v := by
    rintro _ ⟨w, hw, rfl⟩
    exact (Brouwer.image_interior_of_homeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ).le
      ⟨w, hKi w hw, rfl⟩
  have hK'c : IsClosed (ψ '' K) := ψ.isClosedMap _ hK
  obtain ⟨δ₁, hδ₁, hd₁⟩ := exists_level_notMem hI.continuous hK (hnb W hKi).1
  obtain ⟨δ₂, hδ₂, hd₂⟩ := exists_level_notMem hO.continuous hK fun z => (hnb W hKi).2 (q.symm z)
  obtain ⟨δ₃, hδ₃, hd₃⟩ := exists_level_notMem hI'.continuous hK'c (hnb W' hK').1
  obtain ⟨δ₄, hδ₄, hd₄⟩ := exists_level_notMem hO'.continuous hK'c (hnb W' hK').2
  set a := min (min δ₁ δ₂) (min δ₃ δ₄) / 3 with ha_def
  have hm : 0 < min (min δ₁ δ₂) (min δ₃ δ₄) := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  have ha : 0 < a := by positivity
  have hle : 2 * a ≤ δ₁ ∧ 2 * a ≤ δ₂ ∧ 2 * a ≤ δ₃ ∧ 2 * a ≤ δ₄ := by
    have h1 := min_le_left (min δ₁ δ₂) (min δ₃ δ₄)
    have h2 := min_le_right (min δ₁ δ₂) (min δ₃ δ₄)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left δ₁ δ₂, min_le_right δ₁ δ₂, min_le_left δ₃ δ₄, min_le_right δ₃ δ₄]
  have htw : ∀ {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
      {f : EuclideanHalfSpace 1 × A → X}, IsOpenEmbedding f → ∀ {C : Set X} {δ : ℝ}, 2 * a ≤ δ →
      (∀ p, halfLineCoord p.1 ≤ δ → f p ∉ C) → ∀ v ∈ C, collarTwist f (insetProfile a) v = v := by
    intro A X _ _ f hf C δ hδ hC v hv
    by_cases h : v ∈ range f
    · obtain ⟨p, rfl⟩ := h
      exact collarTwist_apply_of_eq hf.injective (insetProfile_of_le
        (hδ.trans (le_of_lt (not_le.1 fun hp => hC p hp hv))))
    · exact collarTwist_of_notMem_range h _
  -- absorb the isotopy of the outgoing end
  let Θ : I × M'.carrier ≃ₜ I × M'.carrier :=
    ((Homeomorph.refl I).prodCongr θ.symm).trans F
  obtain ⟨G, hG, hGfix⟩ := exists_homeomorph_of_end_isotopy hO' Θ (fun p => hF _) (fun y => by
    show F (0, θ.symm y) = (0, y)
    rw [hF0, θ.apply_symm_apply]) ha
  have hψ' : ∀ x, (ψ.trans G) (W.inEnd x) = W'.inEnd x := fun x => by
    show G (ψ (W.inEnd x)) = _
    rw [hin]
    exact hGfix _ fun p hp => absurd ⟨p, hp⟩
      (disjoint_left.1 W'.disjoint_range (mem_range_self _))
  -- straighten along the two collars
  obtain ⟨ψ₁, i₁, f₁⟩ := exists_homeomorph_collar_eq hI hI' (ψ.trans G) hψ' ha
  have o₁ : ∀ z, ψ₁ (c (halfLineMk 0, z)) = W'.outCollar (halfLineMk 0, z) := fun z => by
    have hn : c (halfLineMk 0, z) ∉ range W.inCollar :=
      disjoint_right.1 W.disjoint_range (hcr ▸ mem_range_self _)
    have hn' : W'.outCollar (halfLineMk 0, z) ∉ range W'.inCollar :=
      disjoint_right.1 W'.disjoint_range (mem_range_self _)
    have h := f₁ (c (halfLineMk 0, z))
    rw [collarTwist_of_notMem_range hn] at h
    have he : (ψ.trans G) (c (halfLineMk 0, z)) = W'.outCollar (halfLineMk 0, z) := by
      show G (ψ (W.outEnd (q.symm z))) = _
      rw [← hθ]
      refine (hG (θ (q.symm z))).trans
        (congrArg (fun u => W'.outCollar (halfLineMk 0, u)) ?_)
      show (F (1, θ.symm (θ (q.symm z)))).2 = z
      rw [θ.symm_apply_apply, hF1]
      exact q.apply_symm_apply z
    rw [h, he, collarTwist_of_notMem_range hn']
  obtain ⟨ψ₂, o₂, f₂⟩ := exists_homeomorph_collar_eq hO hO' ψ₁ o₁ ha
  have i₂ : ∀ p, halfLineCoord p.1 ≤ a → ψ₂ (W.inCollar p) = W'.inCollar p := fun p hp => by
    have hn : W.inCollar p ∉ range c := hcr ▸ disjoint_left.1 W.disjoint_range (mem_range_self p)
    have hn' : W'.inCollar p ∉ range W'.outCollar :=
      disjoint_left.1 W'.disjoint_range (mem_range_self p)
    have h := f₂ (W.inCollar p)
    rw [collarTwist_of_notMem_range hn] at h
    rw [h, i₁ p hp, collarTwist_of_notMem_range hn']
  have heq : EqOn ψ₂ ψ K := fun w hw => by
    have hv : ψ w ∈ ψ '' K := mem_image_of_mem ψ hw
    have hG' : G (ψ w) = ψ w := hGfix _ fun p hp => by
      by_contra hlt
      exact hd₄ p ((not_le.1 hlt).le.trans (by linarith [hle.2.2.2])) (hp ▸ hv)
    have h1 := f₁ w
    rw [htw hI hle.1 hd₁ w hw] at h1
    have h2 := f₂ w
    rw [htw hO hle.2.1 hd₂ w hw, h1, Homeomorph.trans_apply, hG', htw hI' hle.2.2.1 hd₃ _ hv,
      htw hO' hle.2.2.2 hd₄ _ hv] at h2
    exact h2
  -- smooth inside
  have hint : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w ↔ (𝓡∂ (2 + 1)).IsInteriorPoint (ψ₂ w) :=
    fun w => by
      have h := Brouwer.image_interior_of_homeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ₂
      exact ⟨fun hw => h.le ⟨w, hw, rfl⟩,
        fun hw => (ψ₂.injective.mem_set_image).1 (h.ge hw)⟩
  let P : Set W.carrier :=
    W.inCollar '' {p | halfLineCoord p.1 ≤ a / 2} ∪ c '' {p | halfLineCoord p.1 ≤ a / 2}
  have hP : IsClosed P :=
    (isClosed_image_halfLineCoord_le W.isLocalDiffeomorph_inCollar.contMDiff.continuous _).union
      (isClosed_image_halfLineCoord_le hcl.contMDiff.continuous _)
  have hreg : ∀ {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
      {f : EuclideanHalfSpace 1 × A → W.carrier} {f' : EuclideanHalfSpace 1 × A → W'.carrier},
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ f →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ f' →
      (∀ p, halfLineCoord p.1 ≤ a → ψ₂ (f p) = f' p) →
      ∀ p : EuclideanHalfSpace 1 × A, halfLineCoord p.1 ≤ a / 2 →
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ₂ (f p) := by
    intro A _ _ f f' hf hf' h p hp
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hf p) (hf' p) ?_
    exact eventually_of_mem ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds (show halfLineCoord p.1 < a by linarith))
      fun r hr => h r (le_of_lt hr)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_eqOn_of_boundary
    (by simp) ψ₂ hint hP
    (fun w hw => by
      rw [(𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hw
      rcases (mem_boundary_iff W w).1 hw with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact .inl ⟨(halfLineMk 0, x), h0.le.trans (by linarith), rfl⟩
      · exact .inr ⟨(halfLineMk 0, q y), h0.le.trans (by linarith), by simp [c]; rfl⟩)
    (by
      rintro w (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      exacts [hreg W.isLocalDiffeomorph_inCollar W'.isLocalDiffeomorph_inCollar i₂ p hp,
        hreg hcl W'.isLocalDiffeomorph_outCollar o₂ p hp])
  have hcq : ∀ p : EuclideanHalfSpace 1 × L'.carrier, c (p.1, q p.2) = W.outCollar p := fun p => by
    show W.outCollar (p.1, q.symm (q p.2)) = _
    rw [q.symm_apply_apply]
  refine ⟨Φ, ψ₂, a / 2, by linarith, heq,
    fun p hp => ⟨(hΦ (.inl ⟨p, hp.le, rfl⟩)).trans (i₂ p (by linarith)), i₂ p (by linarith)⟩,
    fun p hp => ?_⟩
  have hp' : halfLineCoord (p.1, q p.2).1 ≤ a / 2 := hp.le
  have hψ₂ : ψ₂ (W.outCollar p) = W'.outCollar (p.1, q p.2) :=
    hcq p ▸ o₂ (p.1, q p.2) (hp'.trans (by linarith))
  exact ⟨(hΦ (.inr ⟨(p.1, q p.2), hp', hcq p⟩)).trans hψ₂, hψ₂⟩

/-- **A homeomorphism relative to the incoming end is made smooth.**  There are a diffeomorphism
`b` of the outgoing ends, a diffeomorphism `Φ` and a homeomorphism `ψ₁` which agree with the
collars below a level, through `b` on the outgoing side, and `ψ₁` agrees with `ψ` on a given
closed set of interior points. -/
theorem exists_diffeomorph_of_homeomorph (ψ : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ x, ψ (W.inEnd x) = W'.inEnd x) {K : Set W.carrier} (hK : IsClosed K)
    (hKi : ∀ w ∈ K, (𝓡∂ (2 + 1)).IsInteriorPoint w) :
    ∃ (b : L'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier)
      (Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
      (ψ₁ : W.carrier ≃ₜ W'.carrier) (ε : ℝ), 0 < ε ∧ EqOn ψ₁ ψ K ∧
      (∀ p, halfLineCoord p.1 < ε →
        Φ (W.inCollar p) = W'.inCollar p ∧ ψ₁ (W.inCollar p) = W'.inCollar p) ∧
      ∀ p, halfLineCoord p.1 < ε → Φ (W.outCollar p) = W'.outCollar (p.1, b p.2) ∧
        ψ₁ (W.outCollar p) = W'.outCollar (p.1, b p.2) := by
  obtain ⟨θ, hθ⟩ := exists_outEnd_homeomorph ψ hin
  obtain ⟨q, hq⟩ := Canon.exists_diffeomorph_areIsotopic θ
  exact ⟨q, exists_diffeomorph_of_homeomorph_of_isotopic ψ hin hθ hq hK hKi⟩

variable {Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier} {ε : ℝ}

/-- Near an end the points of the collar below a positive level form a neighbourhood. -/
theorem eventually_halfLineCoord_lt {A : Type*} [TopologicalSpace A] (hε : 0 < ε) (x : A) :
    ∀ᶠ p in 𝓝 ((halfLineMk 0, x) : EuclideanHalfSpace 1 × A), halfLineCoord p.1 < ε :=
  (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
    (show halfLineCoord (halfLineMk 0) < ε by rwa [halfLineCoord_mk_of_nonneg le_rfl])

/-- A diffeomorphism which agrees with the incoming collars preserves orientation on every
component which meets the incoming end. -/
theorem preservesAt_of_inEnd_mem_connectedComponent (hε : 0 < ε)
    (hin : ∀ p, halfLineCoord p.1 < ε → Φ (W.inCollar p) = W'.inCollar p) {w : W.carrier}
    {x : L.carrier} (hx : W.inEnd x ∈ connectedComponent w) :
    W.orientation.PreservesAt W'.orientation Φ w := by
  have h : W.orientation.PreservesAt W'.orientation Φ (W.inEnd x) :=
    Orientation.PreservesAt.of_comp_right (j := W.inCollar) (w := (halfLineMk 0, x))
      (W.preserves_inCollar _)
      ((W'.preserves_inCollar _).congr_of_eventuallyEq
        ((eventually_halfLineCoord_lt hε x).mono fun p hp => (hin p hp).symm))
      (Φ.mdifferentiable (by simp) _)
      ((W.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
  exact h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_connectedComponent (fun v _ => Φ.isLocalDiffeomorph v) hx
    mem_connectedComponent

/-- **The classes.**  An orientation preserving diffeomorphism which agrees with the collars,
through `b` on the outgoing side, makes `b` orientation preserving and `W'` the bordism `W`
followed by `b`. -/
theorem mk_eq_comp_ofDiffeo {b : L'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} (hε : 0 < ε)
    (hin : ∀ p, halfLineCoord p.1 < ε → Φ (W.inCollar p) = W'.inCollar p)
    (hout : ∀ p, halfLineCoord p.1 < ε → Φ (W.outCollar p) = W'.outCollar (p.1, b p.2))
    (hΦ : W.orientation.Preserves W'.orientation Φ) :
    ∃ hb : L'.orientation.Preserves M'.orientation b,
      (Hom.mk W' : L ⟶ M') =
        CategoryStruct.comp (X := L) (Y := L') (Z := M') (Hom.mk W) (Hom.ofDiffeo b hb) := by
  have hb : L'.orientation.Preserves M'.orientation b := fun y => by
    refine (L'.orientation.preservesAt_or_neg M'.orientation
      ((b.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_right
      fun hy => ?_
    have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
        (Prod.map id b) (halfLineMk 0, y) :=
      mdifferentiableAt_id.prodMap ((b.mdifferentiable (by simp)) y)
    have hpm := Orientation.PreservesAt.prodMap (f := id) (g := b) (p := (halfLineMk 0, y))
      (BordismB.halfLine.preservesAt_id _) hy mdifferentiableAt_id
      ((b.mdifferentiable (by simp)) y)
    rw [Manifold.Orientation.prod_neg] at hpm
    have hcomp := (Orientation.PreservesAt.comp (g := W'.outCollar)
      (Orientation.preservesAt_neg_neg_iff.2 (W'.reverses_outCollar _)) hpm
      ((W'.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)) hd).congr_of_eventuallyEq
        (g := Φ ∘ W.outCollar)
        ((eventually_halfLineCoord_lt hε y).mono fun p hp => (hout p hp).symm)
    exact (Orientation.PreservesAt.comp (g := Φ) (f := W.outCollar)
      (Orientation.preservesAt_neg_neg_iff.2 (hΦ (W.outEnd y))) (W.reverses_outCollar _)
      (Φ.mdifferentiable (by simp) _)
      ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))).not_neg hcomp
  have h : W'.Equiv (W.relabelOut b hb) := BordismB.Equiv.symm
    ⟨Φ, hΦ, ⟨ε, hε, hin⟩, ⟨ε, hε, fun p hp => (hout (p.1, b.symm p.2) hp).trans
      (congrArg (fun z => W'.outCollar (p.1, z)) (b.apply_symm_apply _))⟩⟩
  exact ⟨hb, (Hom.mk_eq_mk_iff.2 h).trans (Hom.mk_comp_ofDiffeo W b hb).symm⟩

/-- **A homeomorphism relative to the incoming end gives a diffeomorphism of the outgoing
ends**, when every component of the bordism meets the incoming end. -/
theorem exists_eq_comp_of_homeomorph (ψ : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ x, ψ (W.inEnd x) = W'.inEnd x)
    (hconn : ∀ w : W.carrier, ∃ x, W.inEnd x ∈ connectedComponent w) :
    ∃ q : L' ⟶ M', diffeoClasses 2 q ∧ (Hom.mk W' : L ⟶ M') = (Hom.mk W : L ⟶ L') ≫ q := by
  obtain ⟨b, Φ, ψ₁, ε, hε, -, hi, ho⟩ :=
    exists_diffeomorph_of_homeomorph ψ hin isClosed_empty fun w hw => hw.elim
  obtain ⟨hb, e⟩ := mk_eq_comp_ofDiffeo hε (fun p hp => (hi p hp).1) (fun p hp => (ho p hp).1)
    fun w => preservesAt_of_inEnd_mem_connectedComponent hε (fun p hp => (hi p hp).1)
      (hconn w).choose_spec
  exact ⟨_, diffeoClasses.ofDiffeo b hb, e⟩

end BordismPresentation.Handle
