/-
Handles of index one with corresponding feet differ by diffeomorphisms which match the belts.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.BeltTube
import Canon.Lemmas.BordismPresentation.Generation.Proofs.HandleUnique
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Pieces

/-!
# Standardisation of handles of index one

Two handles of index one whose feet lie in corresponding components differ by diffeomorphisms of
the ends, and these carry the one belt to the other up to homotopy and reversal.  A homeomorphism
of the handles which respects the decompositions respects the belts; making it smooth changes the
map of the outgoing ends only by a homotopy, because this can be done within thin collars.

## Main definitions

* `BordismPresentation.Handle.IsBeltAt W d γ`: `W` is a handle on the feet `d` with belt `γ`.

## Main results

* `BordismPresentation.Handle.exists_eq_comp_homotopic`: the homotopy of the outgoing maps.
* `BordismPresentation.Handle.IsBeltAt.exists_eq_comp`: the standardisation.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric CategoryTheory BordismB Filter Topology
open Manifold (halfLineMk halfLineCoord)
open BordismPresentation.Surgery BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Handle

variable {L M L' M' : ClosedOrientedManifold 2}

/-- **Smoothing changes the outgoing map by a homotopy.**  A homeomorphism relative to the
incoming end gives a diffeomorphism of the outgoing ends which relates the classes and is
homotopic to the restriction of the homeomorphism. -/
theorem exists_eq_comp_homotopic {W : BordismB L M} {W' : BordismB L M'}
    (ψ : W.carrier ≃ₜ W'.carrier) (hin : ∀ x, ψ (W.inEnd x) = W'.inEnd x)
    (hconn : ∀ w : W.carrier, ∃ x, W.inEnd x ∈ connectedComponent w) :
    ∃ (b : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hb : M.orientation.Preserves M'.orientation b)
      (θ : C(M.carrier, M'.carrier)),
      (Hom.mk W' : L ⟶ M') =
        CategoryStruct.comp (X := L) (Y := M) (Z := M') (Hom.mk W) (Hom.ofDiffeo b hb) ∧
      (∀ y, W'.outEnd (θ y) = ψ (W.outEnd y)) ∧
      (b.toHomeomorph : C(M.carrier, M'.carrier)).Homotopic θ := by
  have h0 : halfLineCoord (halfLineMk 0) = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hI : IsOpenEmbedding W.inCollar := IsOpenEmbedding.of_continuous_injective_isOpenMap
    W.isLocalDiffeomorph_inCollar.contMDiff.continuous W.injective_inCollar
    W.isLocalDiffeomorph_inCollar.isOpenMap
  have hO : IsOpenEmbedding W.outCollar := IsOpenEmbedding.of_continuous_injective_isOpenMap
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous W.injective_outCollar
    W.isLocalDiffeomorph_outCollar.isOpenMap
  -- the complement of thin collars
  let U : Set W.carrier := W.inCollar '' {p | halfLineCoord p.1 < 1} ∪
    W.outCollar '' {p | halfLineCoord p.1 < 1}
  have hlt : ∀ {A : Type} [TopologicalSpace A],
      IsOpen {p : EuclideanHalfSpace 1 × A | halfLineCoord p.1 < 1} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hU : IsOpen U := (hI.isOpenMap _ hlt).union (hO.isOpenMap _ hlt)
  have hUi : ∀ w ∈ Uᶜ, (𝓡∂ (2 + 1)).IsInteriorPoint w := fun w hw => by
    rw [(𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    rcases (mem_boundary_iff W w).1 hb with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact hw (.inl ⟨(halfLineMk 0, x), h0.trans_lt one_pos, rfl⟩)
    · exact hw (.inr ⟨(halfLineMk 0, y), h0.trans_lt one_pos, rfl⟩)
  obtain ⟨b, Φ, ψ₁, ε, hε, hK, hi, ho⟩ :=
    exists_diffeomorph_of_homeomorph ψ hin hU.isClosed_compl hUi
  obtain ⟨hb, e⟩ := mk_eq_comp_ofDiffeo hε (fun p hp => (hi p hp).1) (fun p hp => (ho p hp).1)
    fun w => preservesAt_of_inEnd_mem_connectedComponent hε (fun p hp => (hi p hp).1)
      (hconn w).choose_spec
  have hbd := Brouwer.image_boundary_of_homeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ
  have hout : ∀ y, ∃ z, W'.outEnd z = ψ (W.outEnd y) := fun y => by
    rcases (mem_boundary_iff W' _).1 (hbd ▸ mem_image_of_mem ψ ((mem_boundary_iff W _).2
      (.inr ⟨y, rfl⟩))) with ⟨x, hx⟩ | h
    · exact (disjoint_left.1 W.disjoint_range (mem_range_self (halfLineMk 0, x))
        ⟨(halfLineMk 0, y), (ψ.injective ((hin x).trans hx)).symm⟩).elim
    · exact h
  choose θ hθ using hout
  have hθc : Continuous θ :=
    (W'.outEnd.continuous.isClosedEmbedding (injective_outEnd W')).isEmbedding.continuous_iff.2
      ((ψ.continuous.comp W.outEnd.continuous).congr fun y => (hθ y).symm)
  -- `ψ⁻¹ ∘ ψ₁` moves the points of the outgoing collar within it
  let T : W.carrier ≃ₜ W.carrier := ψ₁.trans ψ.symm
  have hTK : ∀ w ∉ U, T w = w := fun w hw => by
    show ψ.symm (ψ₁ w) = w
    rw [hK hw, ψ.symm_apply_apply]
  let P : I × M.carrier → W.carrier := fun p => T (W.outCollar (halfLineMk p.1, p.2))
  have hPc : Continuous P := T.continuous.comp (hO.continuous.comp
    (((Manifold.continuous_halfLineMk.comp continuous_subtype_val).comp continuous_fst).prodMk
      continuous_snd))
  have hone : ∀ y, W.outCollar (halfLineMk (1 : I), y) ∉ U := fun y => by
    rintro (⟨p, -, hp⟩ | ⟨p, hp1, hp⟩)
    · exact disjoint_left.1 W.disjoint_range (mem_range_self p) ⟨_, hp.symm⟩
    · rw [W.injective_outCollar hp] at hp1
      simp at hp1
  have hP1 : ∀ y, P (1, y) = W.outCollar (halfLineMk (1 : I), y) := fun y => hTK _ (hone y)
  have hP : ∀ p, P p ∈ range W.outCollar := by
    rintro ⟨s, y⟩
    let A : Set I := {t | P (t, y) ∈ range W.outCollar}
    have hfc : Continuous fun t : I => P (t, y) := hPc.comp (continuous_id.prodMk continuous_const)
    have hor : ∀ t, t ∈ A ∨ P (t, y) ∈ range W.inCollar := fun t => by
      by_cases ht : P (t, y) ∈ U
      · rcases ht with h | h
        exacts [.inr (image_subset_range _ _ h), .inl (image_subset_range _ _ h)]
      · refine .inl ⟨(halfLineMk t, y), (T.injective ?_)⟩
        exact (hTK _ ht).symm
    have hA : IsClopen A := by
      refine ⟨⟨?_⟩, hO.isOpen_range.preimage hfc⟩
      have he : Aᶜ = (fun t : I => P (t, y)) ⁻¹' range W.inCollar := by
        ext t
        exact ⟨fun h => (hor t).resolve_left h,
          fun h h' => disjoint_left.1 W.disjoint_range h h'⟩
      exact he ▸ hI.isOpen_range.preimage hfc
    exact eq_univ_iff_forall.1 (hA.eq_univ ⟨1, ⟨_, (hP1 y).symm⟩⟩) s
  let e₀ : EuclideanHalfSpace 1 × M.carrier ≃ₜ range W.outCollar := hO.isEmbedding.toHomeomorph
  let H : C(I × M.carrier, M.carrier) := ⟨fun p => (e₀.symm ⟨P p, hP p⟩).2,
    continuous_snd.comp (e₀.symm.continuous.comp (hPc.subtype_mk _))⟩
  have hH : ∀ (p : I × M.carrier) q, W.outCollar q = P p → H p = q.2 := fun p q h => by
    show (e₀.symm ⟨P p, hP p⟩).2 = q.2
    rw [show (⟨P p, hP p⟩ : range W.outCollar) = e₀ q from Subtype.ext h.symm,
      e₀.symm_apply_apply]
  have hH1 : ∀ y, H (1, y) = y := fun y => hH _ _ (hP1 y).symm
  have hH0 : ∀ y, θ (H (0, y)) = b y := fun y => by
    refine injective_outEnd W' ?_
    have hψ₁ : ψ₁ (W.outEnd y) = W'.outEnd (b y) :=
      (ho (halfLineMk 0, y) (h0.trans_lt hε)).2
    have hw : P (0, y) = ψ.symm (W'.outEnd (b y)) := congrArg ψ.symm hψ₁
    have hz : P (0, y) ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
      have h := (Brouwer.image_boundary_of_homeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) T).le
        ⟨W.outEnd y, (mem_boundary_iff W _).2 (.inr ⟨y, rfl⟩), rfl⟩
      exact h
    rcases (mem_boundary_iff W _).1 hz with ⟨x, hx⟩ | ⟨z, hz'⟩
    · exact (disjoint_left.1 W.disjoint_range ⟨_, hx⟩ (hP _)).elim
    · have hHz : H (0, y) = z := hH _ (halfLineMk 0, z) hz'
      rw [hHz, hθ, hz', hw, ψ.apply_symm_apply]
  refine ⟨b, hb, ⟨θ, hθc⟩, e, hθ, ⟨?_⟩⟩
  exact
    { toFun := fun p => θ (H p)
      continuous_toFun := hθc.comp H.continuous
      map_zero_left := fun y => hH0 y
      map_one_left := fun y => congrArg θ (hH1 y) }

/-- The bordism `W` is a handle of index one on the feet `d` with belt circle `γ`. -/
def IsBeltAt (W : BordismB L M) (d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier)
    (γ : C(Circle, M.carrier)) : Prop :=
  IsDiscPair d ∧ ∃ (c : L.carrier × I → W.carrier)
    (h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier),
    IsEndCylinder W c ∧ Continuous h ∧ Injective h ∧ range c ∪ range h = univ ∧
    (∀ z, h (0, z) = c (d false z, 1)) ∧ (∀ z, h (1, z) = c (d true z, 1)) ∧
    (∀ q, h q ∈ range c → q.1 = 0 ∨ q.1 = 1) ∧
    ∀ u, W.outEnd (γ u) = h (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u)

/-- A morphism with a belt is represented by a handle on some feet with that belt. -/
theorem exists_isBeltAt {x : L ⟶ M} {γ : C(Circle, M.carrier)} (hx : IsBelt x γ) :
    ∃ W d, x = Hom.mk W ∧ IsBeltAt W d γ := by
  obtain ⟨W, d, c, h, e, hd, hc, hh, hhi, hu, h0, h1, hm, hγ⟩ := hx
  exact ⟨W, d, e, hd, c, h, hc, hh, hhi, hu, h0, h1, hm, hγ⟩

namespace IsBeltAt

variable {W : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
  {γ : C(Circle, M.carrier)}

/-- A handle with a belt is a handle of index one. -/
theorem isOneHandle (hW : IsBeltAt W d γ) : IsOneHandle W d := by
  obtain ⟨hd, c, h, hc, hh, hhi, hu, h0, h1, hm, -⟩ := hW
  exact ⟨hd, c, h, hc, hh, hhi, hu, h0, h1, hm⟩

/-- The reflection of the plane inverts the boundary circle of the disc. -/
theorem reflectPlane_discBoundary (u : Circle) :
    Canon.Cone.reflectPlane (discBoundary u : EuclideanSpace ℝ (Fin 2)) = discBoundary u⁻¹ := by
  ext i
  fin_cases i <;>
    simp [discBoundary, Canon.Cone.reflectPlane,
      Complex.orthonormalBasisOneI_repr_apply]

/-- Reflecting the parameters of both feet reverses the belt. -/
theorem reflect (hW : IsBeltAt W d γ) :
    IsBeltAt W (fun i => d i ∘ Canon.Cone.reflectPlane)
      (γ.comp (Homeomorph.inv Circle : C(Circle, Circle))) := by
  obtain ⟨hd, c, h, hc, hh, hhi, hu, h0, h1, hm, hγ⟩ := hW
  let r : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Canon.Cone.reflectPlane.toHomeomorph.subtype fun v => by simp [norm_reflectPlane]
  refine ⟨⟨fun i => (Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff
      Canon.Cone.reflectPlane.toDiffeomorph).2 (hd.isLocalDiffeomorph i),
      hd.injective.comp (injective_id.prodMap Canon.Cone.reflectPlane.injective)⟩,
    c, h ∘ Prod.map id r, hc, hh.comp (continuous_id.prodMap r.continuous),
    hhi.comp (injective_id.prodMap r.injective), ?_, fun z => h0 (r z), fun z => h1 (r z),
    fun q hq => hm (q.1, r q.2) hq, fun u => (hγ u⁻¹).trans ?_⟩
  · rw [(surjective_id.prodMap r.surjective).range_comp]
    exact hu
  · exact congrArg (fun z => h (_, z)) (Subtype.ext (reflectPlane_discBoundary u).symm)

/-- Feet parameters can be chosen so that the first foot is positive and the second is not; the
belt stays the same circle. -/
theorem exists_oriented (hW : IsBeltAt W d γ) :
    ∃ d₁ γ₁, IsBeltAt W d₁ γ₁ ∧ SameCircle γ₁ γ ∧ (∀ i, d₁ i 0 = d i 0) ∧
      ∀ i, (Manifold.Orientation.euclidean 2).Preserves L.orientation (d₁ i) ↔ i = false := by
  suffices key : ∀ d₁, IsOneHandle W d₁ →
      (Manifold.Orientation.euclidean 2).Preserves L.orientation (d₁ false) →
      ∀ i, (Manifold.Orientation.euclidean 2).Preserves L.orientation (d₁ i) ↔ i = false by
    rcases preserves_or_preserves_comp_reflectPlane L.orientation
      (hW.1.isLocalDiffeomorph false) with h | h
    · exact ⟨d, γ, hW, .refl γ, fun _ => rfl, key d hW.isOneHandle h⟩
    · exact ⟨_, _, hW.reflect, .inr (.refl _), fun i => congrArg (d i) (map_zero _),
        key _ hW.reflect.isOneHandle h⟩
  intro d₁ h₁ h i
  cases i
  · simpa using h
  · simp only [Bool.true_eq_false, iff_false]
    exact fun h' => h₁.not_preservesAt_both
      ⟨Manifold.Orientation.preserves_iff_forall_preservesAt.1 h 0,
        Manifold.Orientation.preserves_iff_forall_preservesAt.1 h' 0⟩

/-- A diffeomorphism of the incoming end moves the feet along and keeps the belt. -/
theorem relabelIn (hW : IsBeltAt W d γ) (f : L'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
    (hf : L'.orientation.Preserves L.orientation f) :
    IsBeltAt (W.relabelIn f hf) (fun i => f.symm ∘ d i) γ := by
  obtain ⟨hd, c, h, hc, hh, hhi, hu, h0, h1, hm, hγ⟩ := hW
  have hr : range (fun p : L'.carrier × I => c (f p.1, p.2)) = range c :=
    (f.surjective.prodMap surjective_id).range_comp c
  refine ⟨⟨fun i => (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff f.symm).2
      (hd.isLocalDiffeomorph i), fun p q hpq => hd.injective (f.symm.injective hpq)⟩,
    fun p => c (f p.1, p.2), h,
    ⟨hc.continuous.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd),
      hc.injective.comp (f.injective.prodMap injective_id), fun x => hc.apply_zero (f x)⟩,
    hh, hhi, ?_, fun z => (h0 z).trans ?_, fun z => (h1 z).trans ?_, fun q hq => hm q (hr ▸ hq),
    hγ⟩
  · exact (congrArg (· ∪ range h) hr).trans hu
  all_goals exact congrArg (fun x => c (x, 1)) (f.apply_symm_apply _).symm

/-- The two feet may be exchanged, keeping the belt. -/
theorem swap (hW : IsBeltAt W d γ) : IsBeltAt W (fun i => d (!i)) γ := by
  obtain ⟨hd, c, h, hc, hh, hhi, hu, h0, h1, hm, hγ⟩ := hW
  refine ⟨hd.swap, c, fun q => h (σ q.1, q.2), hc,
    hh.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd),
    hhi.comp (unitInterval.symm_bijective.injective.prodMap injective_id), ?_,
    fun z => by simpa using h1 z, fun z => by simpa using h0 z, fun q hq => ?_, fun u => ?_⟩
  · rw [← hu]
    congr 1
    exact (unitInterval.symm_bijective.surjective.prodMap surjective_id).range_comp h
  · rcases hm _ hq with e | e
    · exact .inr (by simpa using congrArg σ e)
    · exact .inl (by simpa using congrArg σ e)
  · refine (hγ u).trans (congrArg (fun t => h (t, _)) (Subtype.ext ?_))
    norm_num [unitInterval.coe_symm_eq]

/-- Handles with the same parametrised feet are homeomorphic by a map which respects the
incoming ends and the belts. -/
theorem exists_homeomorph {W' : BordismB L M'}
    {d' : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {γ' : C(Circle, M'.carrier)}
    (hW : IsBeltAt W d γ) (hW' : IsBeltAt W' d' γ')
    (he : ∀ i, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, d i v = d' i v) :
    ∃ ψ : W.carrier ≃ₜ W'.carrier, (∀ x, ψ (W.inEnd x) = W'.inEnd x) ∧
      ∀ u, ψ (W.outEnd (γ u)) = W'.outEnd (γ' u) := by
  obtain ⟨-, c, h, hc, hh, hhi, hu, h0, h1, hm, hγ⟩ := hW
  obtain ⟨-, c', h', hc', hh', hhi', hu', h0', h1', hm', hγ'⟩ := hW'
  obtain ⟨ψ, hψ, hψh⟩ := exists_homeomorph_of_pieces hc.continuous hh hc'.continuous hh'
    hc.injective hhi hc'.injective hhi' hu hu' fun p q => by
      obtain ⟨t, z⟩ := q
      constructor <;> intro e
      · rcases hm _ ⟨p, e⟩ with rfl | rfl
        · rw [h0] at e
          rw [hc.injective e, h0', he false z z.2]
        · rw [h1] at e
          rw [hc.injective e, h1', he true z z.2]
      · rcases hm' _ ⟨p, e⟩ with rfl | rfl
        · rw [h0'] at e
          rw [hc'.injective e, h0, he false z z.2]
        · rw [h1'] at e
          rw [hc'.injective e, h1, he true z z.2]
  exact ⟨ψ, fun x => by rw [← hc.apply_zero, hψ, hc'.apply_zero],
    fun u => by rw [hγ, hψh, hγ']⟩

/-- **Standardisation.**  Two handles of index one with corresponding components of feet differ
by diffeomorphisms of the ends which carry the centres of the feet to those of the other and the one
belt to the other. -/
theorem exists_eq_comp {W' : BordismB L' M'}
    {d' : Bool → EuclideanSpace ℝ (Fin 2) → L'.carrier} {γ' : C(Circle, M'.carrier)}
    (hW : IsBeltAt W d γ) (hW' : IsBeltAt W' d' γ')
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hf : L.orientation.Preserves L'.orientation f)
    (hcomp : ∀ i, d' i 0 ∈ connectedComponent (f (d i 0))) :
    ∃ (a : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (ha : L.orientation.Preserves L'.orientation a)
      (b : M'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier) (hb : M'.orientation.Preserves M.orientation b),
      (Hom.mk W : L ⟶ M) = CategoryStruct.comp (X := L) (Y := L') (Z := M) (Hom.ofDiffeo a ha)
        (CategoryStruct.comp (X := L') (Y := M') (Z := M) (Hom.mk W') (Hom.ofDiffeo b hb)) ∧
      SameCircle ((b.toHomeomorph : C(M'.carrier, M.carrier)).comp γ') γ ∧
      ∀ i, a (d i 0) = d' i 0 := by
  obtain ⟨d₁, γ₁, h₁, hγ₁, hd₁, hs₁⟩ := hW.exists_oriented
  obtain ⟨d₂, γ₂, h₂, hγ₂, hd₂, hs₂⟩ := hW'.exists_oriented
  obtain ⟨a, ha, hae⟩ := exists_diffeomorph_eqOn_discPairs h₁.1 h₂.1 f hf
    (fun i => by simpa [hd₁, hd₂] using hcomp i) fun i => (hs₁ i).trans (hs₂ i).symm
  obtain ⟨ψ, hψ, hψγ⟩ := h₁.exists_homeomorph (h₂.relabelIn a ha) fun i v hv => by
    rw [comp_apply, ← hae i v hv, a.symm_apply_apply]
  obtain ⟨q, hq, θ, e, hθ, hhom⟩ :=
    exists_eq_comp_homotopic ψ hψ h₁.isOneHandle.exists_inEnd_mem_connectedComponent
  refine ⟨a, ha, q.symm, preserves_symm q hq, ?_, ?_, fun i => ?_⟩
  · have h₁' : CategoryStruct.comp (X := L) (Y := L') (Z := M') (Hom.ofDiffeo a ha) (Hom.mk W') =
        Hom.mk (W'.relabelIn a ha) := Hom.ofDiffeo_comp_mk W' a ha
    have h₂' : CategoryStruct.comp (X := M) (Y := M') (Z := M) (Hom.ofDiffeo q hq)
        (Hom.ofDiffeo q.symm (preserves_symm q hq)) = 𝟙 M :=
      (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _).trans
        (by simp only [Diffeomorph.self_trans_symm]; exact Hom.ofDiffeo_refl _)
    rw [← Category.assoc, h₁', e, Category.assoc, h₂']
    exact (Category.comp_id (X := L) (Y := M) (Hom.mk W)).symm
  · have hθγ : θ.comp γ₁ = γ₂ := ContinuousMap.ext fun u => injective_outEnd
      (W'.relabelIn a ha) ((hθ (γ₁ u)).trans (hψγ u))
    have h : ((q.toHomeomorph : C(M.carrier, M'.carrier)).comp γ₁).Homotopic γ₂ :=
      hθγ ▸ hhom.comp (ContinuousMap.Homotopic.refl γ₁)
    have h' := (SameCircle.map (.inl h) (q.symm.toHomeomorph : C(M'.carrier, M.carrier)))
    have hc : (q.symm.toHomeomorph : C(M'.carrier, M.carrier)).comp
        ((q.toHomeomorph : C(M.carrier, M'.carrier)).comp γ₁) = γ₁ :=
      ContinuousMap.ext fun u => q.symm_apply_apply (γ₁ u)
    rw [hc] at h'
    exact ((hγ₂.map _).symm.trans h'.symm).trans hγ₁
  · rw [← hd₁ i, ← hd₂ i]
    exact hae i 0 (mem_closedBall_self zero_le_one)

end IsBeltAt

end BordismPresentation.Handle
