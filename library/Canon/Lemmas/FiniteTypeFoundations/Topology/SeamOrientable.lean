/-
Two orientable manifolds glued along a surface in their boundaries give an orientable manifold.
-/
import Canon.Lemmas.FiniteTypeFoundations.LocalDegree.Carries
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamGluing
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# Orientability of a manifold glued along a seam

The interior of the glued manifold is covered by the interiors of the two pieces, which are
disjoint, and the band over the interior of the seam.  The band is homeomorphic to an open subset
of either piece, hence oriented, and it meets each piece in a connected set, so the orientations
of the pieces can be signed to agree with that of the band.  No condition relating the
orientations of the pieces is needed.

## Main results

* `FiniteTypeFoundations.IsSeamGluing.nonempty_orientation`
-/

open AlgebraicTopology Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- A continuous injective map of a boundaryless 3-manifold to a 3-manifold is an open embedding
into the interior. -/
theorem isOpenEmbedding_interior_of_injective {X M : Type} [TopologicalSpace X]
    [TopologicalSpace M] (hM : IsTopologicalManifold 3 M)
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ e.source)
    {g : X → M} (hg : Continuous g) (hi : Function.Injective g) :
    IsOpenEmbedding g ∧ ∀ x, g x ∈ manifoldInterior 3 M := by
  have := hM.t2Space
  have hge : IsOpenEmbedding g := .of_continuous_injective_isOpenMap hg hi
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_subtype_val Subtype.val_injective hX
      hM.exists_halfSpace_chart hg hi)
  refine ⟨hge, fun x {_} hx => ?_⟩
  obtain ⟨e, he⟩ := hX x
  exact notMem_boundary_of_mem_source e he ((mem_boundary_iff_of_isOpenEmbedding hge x).1 hx)

/-- Families of generators which agree on the set are interchangeable. -/
theorem LocalDegree.IsFamilyOn.congr {n : ℕ} {X : Type} [TopologicalSpace X] {μ ν : ClassFamily n X}
    {U : Set X} (hμ : IsFamilyOn μ U) (h : ∀ x ∈ U, μ x = ν x) : IsFamilyOn ν U := by
  obtain ⟨hU, hch, ω, hc, hgen, hω⟩ := hμ
  exact ⟨hU, hch, ω, hc, hgen, fun p => (hω p).trans (h p p.2)⟩

/-- A family of generators pulls back along an open embedding. -/
theorem exists_isFamilyOn_pullback {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] [RegularSpace Y] {ν : ClassFamily n Y} {V : Set Y} (hν : IsFamilyOn ν V)
    {f : X → Y} (hf : IsOpenEmbedding f) (hfV : ∀ x, f x ∈ V) :
    ∃ μ : ClassFamily n X, IsFamilyOn μ univ := by
  obtain ⟨hV, hch, ω, hc, hgen, -⟩ := hν
  let f₀ : ↥(univ : Set X) → V := fun x => ⟨f x.1, hfV x.1⟩
  have hf₀ : IsOpenEmbedding f₀ := IsOpenEmbedding.of_comp _ hV.isOpenEmbedding_subtypeVal
    (hf.comp isOpen_univ.isOpenEmbedding_subtypeVal)
  obtain ⟨π, hπ⟩ := homologyAlong.exists_map_eq (R := ℤ) f₀ hf₀ ω
  have : T1Space X := hf.isEmbedding.t1Space
  let hi : IsOpenEmbedding (Subtype.val : ↥(univ : Set X) → X) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  let μ : ClassFamily n X := fun x => (homologyAlong.map ℤ (Subtype.val : ↥(univ : Set X) → X)
    continuous_subtype_val Subtype.val_injective ⟨x, mem_univ x⟩ n).hom (π ⟨x, mem_univ x⟩)
  refine ⟨μ, isOpen_univ, fun x _ => ?_, π, hc.of_map_eq f₀ hf₀ hπ, fun p => ?_, fun p => rfl⟩
  · obtain ⟨e, he⟩ := hch (f x) (hfV x)
    have : Nonempty X := ⟨x⟩
    exact ⟨(hf.toOpenPartialHomeomorph f).trans e, by simpa using he⟩
  · refine (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ _ hf₀ p n) _).1 ?_
    rw [hπ]
    exact hgen _

namespace IsSeamGluing

variable {F A B P : Type} [TopologicalSpace F] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace P] {α : C(F, A)} {β : C(F, B)} {jA : C(A, P)} {jB : C(B, P)}
  (h : IsSeamGluing α β jA jB)

include h

/-- The interior of the first piece is openly embedded in the glued manifold. -/
theorem isOpenEmbedding_left :
    IsOpenEmbedding ((manifoldInterior 3 A).domRestrict jA) := by
  refine ⟨h.isClosedEmbedding_left.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  have := h.isOpen_union_image (LocalDegree.isOpen_manifoldInterior h.left.isTopologicalManifold)
    (isOpen_empty (X := B)) fun x =>
      iff_of_false (fun a => a (h.left.range_subset ⟨x, rfl⟩)) (notMem_empty _)
  rw [image_empty, union_empty] at this
  rwa [Set.range_domRestrict]

/-- The classes of an orientation of the first piece, in the glued manifold. -/
theorem exists_family_left (o : TopManifold.Orientation 3 A) :
    ∃ ν : ClassFamily 3 P, IsFamilyOn ν (jA '' manifoldInterior 3 A) := by
  have := h.t2Space
  have := h.left.isTopologicalManifold.t2Space
  obtain ⟨ν, hν⟩ := exists_carries (LocalDegree.isOpen_manifoldInterior h.left.isTopologicalManifold)
    h.isOpenEmbedding_left (localClass o)
  exact ⟨ν, (isFamilyOn_localClass o h.left.isTopologicalManifold).image h.isOpenEmbedding_left hν⟩

/-- **The glued manifold is orientable** when the pieces are. -/
theorem nonempty_orientation [ConnectedSpace F] (oA : Nonempty (TopManifold.Orientation 3 A))
    (oB : Nonempty (TopManifold.Orientation 3 B)) :
    Nonempty (TopManifold.Orientation 3 P) := by
  classical
  have hA := h.left.isTopologicalManifold
  have hB := h.right.isTopologicalManifold
  have := h.t2Space
  have := hA.t2Space
  have := regularSpace_of_manifold hA
  have := h.left.compactSpace_surface
  obtain ⟨hP, hPb⟩ := h.isTopologicalManifold
  have := regularSpace_of_manifold hP
  obtain ⟨oA⟩ := oA
  obtain ⟨oB⟩ := oB
  obtain ⟨νA, hνA⟩ := h.exists_family_left oA
  obtain ⟨νB, hνB⟩ := h.symm.exists_family_left oB
  obtain ⟨HA, hHA, hHA0, hHAa, -⟩ := h.left.exists_sideCollar
  obtain ⟨HB, hHB, hHB0, hHBb, -⟩ := h.right.exists_sideCollar
  let F₀ := ↥(boundary 2 F)ᶜ
  let J := ↥(Ioo (-1 : ℝ) 1)
  let X := F₀ × J
  have hF₀ : ∀ x : F₀, ∃ e : OpenPartialHomeomorph F₀ (EuclideanSpace ℝ (Fin 2)), x ∈ e.source := by
    intro x
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
        (x : F) ∈ Ψ.source := by
      by_contra hc
      exact x.2 ((h.left.isTopologicalManifold_surface.mem_boundary_iff _).2 hc)
    have : Nonempty F₀ := ⟨x⟩
    have hi := h.left.isClosed_boundary_surface.isOpen_compl.isOpenEmbedding_subtypeVal
    exact ⟨(hi.toOpenPartialHomeomorph _).trans Ψ, trivial, hΨ⟩
  have hX : ∀ p : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), p ∈ e.source := by
    intro p
    obtain ⟨Ψ, hΨ⟩ := hF₀ p.1
    have : Nonempty J := ⟨p.2⟩
    exact ⟨(Ψ.prod ((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal
      |>.toOpenPartialHomeomorph _)).transHomeomorph (consCoord 2), ⟨hΨ, trivial⟩⟩
  -- the band is oriented, being homeomorphic to an open subset of the first piece
  let ℓ : X → A := fun p => HA (p.1.1, projIcc 0 1 zero_le_one ((1 + (p.2 : ℝ)) / 2))
  have hℓc : Continuous ℓ := HA.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_projIcc.comp
      ((continuous_const.add (continuous_subtype_val.comp continuous_snd)).div_const 2)))
  have hℓi : Function.Injective ℓ := fun p q e => by
    obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hHA.injective e)
    rw [projIcc_of_mem _ ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩,
      projIcc_of_mem _ ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩] at e2
    exact Prod.ext (Subtype.ext e1) (Subtype.ext (by linarith [Subtype.mk.inj e2]))
  obtain ⟨hℓ, hℓI⟩ := isOpenEmbedding_interior_of_injective hA hX hℓc hℓi
  obtain ⟨μX, hμX⟩ := exists_isFamilyOn_pullback (isFamilyOn_localClass oA hA) hℓ hℓI
  -- the band in the glued manifold
  let G : X → P := fun p => if (p.2 : ℝ) ≤ 0 then
      jA (HA (p.1.1, projIcc 0 1 zero_le_one (-(p.2 : ℝ))))
    else jB (HB (p.1.1, projIcc 0 1 zero_le_one (p.2 : ℝ)))
  have hpre : Continuous fun p : X => ((p.2 : J) : ℝ) := continuous_subtype_val.comp continuous_snd
  have hGc : Continuous G := by
    refine continuous_if_le hpre continuous_const (Continuous.continuousOn ?_)
      (Continuous.continuousOn ?_) fun p hp => ?_
    · exact jA.continuous.comp (HA.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_projIcc.comp hpre.neg)))
    · exact jB.continuous.comp (HB.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_projIcc.comp hpre)))
    · simp only [hp, neg_zero, projIcc_left]
      exact (congrArg jA (hHA0 p.1.1)).trans ((h.glue p.1.1).trans (congrArg jB (hHB0 p.1.1)).symm)
  have hneg : ∀ p : X, (p.2 : ℝ) ≤ 0 →
      G p = jA (HA (p.1.1, projIcc 0 1 zero_le_one (-(p.2 : ℝ)))) := fun p hp => if_pos hp
  have hpos : ∀ p : X, 0 < (p.2 : ℝ) →
      G p = jB (HB (p.1.1, projIcc 0 1 zero_le_one (p.2 : ℝ))) := fun p hp => if_neg (not_le.2 hp)
  have hval : ∀ p : X, 0 ≤ (p.2 : ℝ) →
      (projIcc 0 1 zero_le_one (p.2 : ℝ) : ℝ) = (p.2 : ℝ) := fun p hp => by
    rw [projIcc_of_mem _ ⟨hp, p.2.2.2.le⟩]
  have hval' : ∀ p : X, (p.2 : ℝ) ≤ 0 →
      (projIcc 0 1 zero_le_one (-(p.2 : ℝ)) : ℝ) = -(p.2 : ℝ) := fun p hp => by
    rw [projIcc_of_mem _ ⟨neg_nonneg.2 hp, by linarith [p.2.2.1]⟩]
  have hsep : ∀ p q : X, (p.2 : ℝ) ≤ 0 → 0 < (q.2 : ℝ) → G p ≠ G q := fun p q hp hq e => by
    rw [hneg p hp, hpos q hq] at e
    obtain ⟨x, -, hx⟩ := h.meet _ _ e
    have := congrArg Subtype.val (hHBb _ x hx)
    rw [hval q hq.le] at this
    exact hq.ne' this
  have hGi : Function.Injective G := fun p q e => by
    rcases le_or_gt (p.2 : ℝ) 0 with hp | hp <;> rcases le_or_gt (q.2 : ℝ) 0 with hq | hq
    · rw [hneg p hp, hneg q hq] at e
      obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hHA.injective (h.injective_left e))
      have := congrArg Subtype.val e2
      rw [hval' p hp, hval' q hq] at this
      exact Prod.ext (Subtype.ext e1) (Subtype.ext (neg_inj.1 this))
    · exact absurd e (hsep p q hp hq)
    · exact absurd e.symm (hsep q p hq hp)
    · rw [hpos p hp, hpos q hq] at e
      obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hHB.injective (h.injective_right e))
      have := congrArg Subtype.val e2
      rw [hval p hp.le, hval q hq.le] at this
      exact Prod.ext (Subtype.ext e1) (Subtype.ext this)
  obtain ⟨hG, hGI⟩ := isOpenEmbedding_interior_of_injective hP hX hGc hGi
  have : T2Space X := hℓ.isEmbedding.t2Space
  have : RegularSpace X := hℓ.isEmbedding.isInducing.regularSpace
  have hGU : IsOpenEmbedding ((univ : Set X).domRestrict G) :=
    hG.comp isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨νD, hνD⟩ := exists_carries isOpen_univ hGU μX
  have hνD' := hμX.image hGU hνD
  rw [image_univ] at hνD'
  -- the two halves of the band
  let XA : Set X := {p | (p.2 : ℝ) < 0}
  let XB : Set X := {p | 0 < (p.2 : ℝ)}
  have hXA : IsOpen XA := isOpen_lt hpre continuous_const
  have hXB : IsOpen XB := isOpen_lt continuous_const hpre
  have : PreconnectedSpace F₀ := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_compl_boundary h.left.isTopologicalManifold_surface)
  have hconn : ∀ S : Set J, IsPreconnected (Subtype.val '' S) →
      IsPreconnected {p : X | p.2 ∈ S} := fun S hS => by
    have e : {p : X | p.2 ∈ S} = (univ : Set F₀) ×ˢ S :=
      Set.ext fun p => ⟨fun hp => ⟨mem_univ _, hp⟩, fun hp => hp.2⟩
    rw [e]
    exact isPreconnected_univ.prod (IsInducing.subtypeVal.isPreconnected_image.1 hS)
  have hXAc : IsPreconnected XA := hconn {t | (t : ℝ) < 0} (by
    rw [show (Subtype.val '' {t : J | (t : ℝ) < 0}) = Ioo (-1 : ℝ) 0 from ?_]
    · exact isPreconnected_Ioo
    ext t
    exact ⟨fun ⟨s, hs, e⟩ => e ▸ ⟨s.2.1, hs⟩, fun ht => ⟨⟨t, ht.1, by linarith [ht.2]⟩, ht.2, rfl⟩⟩)
  have hXBc : IsPreconnected XB := hconn {t | 0 < (t : ℝ)} (by
    rw [show (Subtype.val '' {t : J | 0 < (t : ℝ)}) = Ioo (0 : ℝ) 1 from ?_]
    · exact isPreconnected_Ioo
    ext t
    exact ⟨fun ⟨s, hs, e⟩ => e ▸ ⟨hs, s.2.2⟩, fun ht => ⟨⟨t, by linarith [ht.1], ht.2⟩, ht.1, rfl⟩⟩)
  have hintA : ∀ p : X, (p.2 : ℝ) < 0 →
      HA (p.1.1, projIcc 0 1 zero_le_one (-(p.2 : ℝ))) ∈ manifoldInterior 3 A := by
    intro p hp
    have e : ℓ (p.1, ⟨-2 * (p.2 : ℝ) - 1, by linarith, by linarith [p.2.2.1]⟩) =
        HA (p.1.1, projIcc 0 1 zero_le_one (-(p.2 : ℝ))) :=
      congrArg (fun t => HA (p.1.1, projIcc 0 1 zero_le_one t)) (by
        show (1 + (-2 * (p.2 : ℝ) - 1)) / 2 = -(p.2 : ℝ)
        ring)
    rw [← e]
    exact fun {_} => hℓI _
  have hintB : ∀ p : X, 0 < (p.2 : ℝ) →
      HB (p.1.1, projIcc 0 1 zero_le_one (p.2 : ℝ)) ∈ manifoldInterior 3 B := by
    let X' := ↥XB
    have hX' : ∀ p : X', ∃ e : OpenPartialHomeomorph X' (EuclideanSpace ℝ (Fin 3)),
        p ∈ e.source := fun p => by
      obtain ⟨e, he⟩ := hX p.1
      have : Nonempty X' := ⟨p⟩
      exact ⟨(hXB.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e, by simp [he]⟩
    intro p hp
    refine (isOpenEmbedding_interior_of_injective hB hX'
      (g := fun q : X' => HB (q.1.1.1, projIcc 0 1 zero_le_one (q.1.2 : ℝ))) ?_ ?_).2 ⟨p, hp⟩
    · exact HB.continuous.comp ((continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val)).prodMk (continuous_projIcc.comp (hpre.comp continuous_subtype_val)))
    · intro a b e
      obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hHB.injective e)
      have := congrArg Subtype.val e2
      rw [hval a.1 a.2.le, hval b.1 b.2.le] at this
      exact Subtype.ext (Prod.ext (Subtype.ext e1) (Subtype.ext this))
  have hmA : MapsTo G XA (jA '' manifoldInterior 3 A) :=
    fun p hp => ⟨_, hintA p hp, (hneg p (le_of_lt hp)).symm⟩
  have hmB : MapsTo G XB (jB '' manifoldInterior 3 B) :=
    fun p hp => ⟨_, hintB p hp, (hpos p hp).symm⟩
  have hGA : IsOpenEmbedding (XA.domRestrict G) := hG.comp hXA.isOpenEmbedding_subtypeVal
  have hGB : IsOpenEmbedding (XB.domRestrict G) := hG.comp hXB.isOpenEmbedding_subtypeVal
  -- signs
  have sgn : ∀ (ν : ClassFamily 3 P) (U : Set P) (S : Set X), IsFamilyOn ν U → IsOpen S →
      IsPreconnected S → IsOpenEmbedding (S.domRestrict G) → MapsTo G S U →
      ∃ ν', IsFamilyOn ν' U ∧ ∀ p ∈ S, ν' (G p) = νD (G p) := by
    intro ν U S hν hS hSc hSe hSU
    rcases carries_or_carries_neg (hμX.mono hS (subset_univ _)) hν hSc hSe hSU with hc | hc
    · exact ⟨ν, hν, fun p hp => (hc p hp).unique (hνD p (mem_univ p))⟩
    · exact ⟨-ν, hν.neg, fun p hp => (hc p hp).unique (hνD p (mem_univ p))⟩
  obtain ⟨νA', hνA', hAD⟩ := sgn νA _ XA hνA hXA hXAc hGA hmA
  obtain ⟨νB', hνB', hBD⟩ := sgn νB _ XB hνB hXB hXBc hGB hmB
  let μ : ClassFamily 3 P := fun z =>
    if z ∈ range G then νD z else if z ∈ jA '' manifoldInterior 3 A then νA' z else νB' z
  -- the three sets
  have hGA' : ∀ p : X, G p ∈ jA '' manifoldInterior 3 A → (p.2 : ℝ) < 0 := by
    rintro p ⟨u, hu, e⟩
    rcases lt_trichotomy (p.2 : ℝ) 0 with hp | hp | hp
    · exact hp
    · rw [hneg p hp.le, hp, neg_zero, projIcc_left] at e
      rw [h.injective_left e] at hu
      exact absurd (h.left.range_subset ⟨p.1.1, (hHA0 p.1.1).symm⟩) hu
    · rw [hpos p hp] at e
      obtain ⟨x, rfl, -⟩ := h.meet _ _ e
      exact absurd (h.left.range_subset ⟨x, rfl⟩) hu
  have hGB' : ∀ p : X, G p ∈ jB '' manifoldInterior 3 B → 0 < (p.2 : ℝ) := by
    rintro p ⟨v, hv, e⟩
    rcases lt_trichotomy (p.2 : ℝ) 0 with hp | hp | hp
    · rw [hneg p hp.le] at e
      obtain ⟨x, -, rfl⟩ := h.meet _ _ e.symm
      exact absurd (h.right.range_subset ⟨x, rfl⟩) hv
    · rw [hneg p hp.le] at e
      obtain ⟨x, -, rfl⟩ := h.meet _ _ e.symm
      exact absurd (h.right.range_subset ⟨x, rfl⟩) hv
    · exact hp
  have hdisj : ∀ z ∈ jB '' manifoldInterior 3 B, z ∉ jA '' manifoldInterior 3 A := by
    rintro _ ⟨v, hv, rfl⟩ ⟨u, hu, e⟩
    obtain ⟨x, rfl, -⟩ := h.meet u v e
    exact hu (h.left.range_subset ⟨x, rfl⟩)
  have hμD : IsFamilyOn μ (range G) := hνD'.congr fun z hz => (if_pos hz).symm
  have hμA : IsFamilyOn μ (jA '' manifoldInterior 3 A) := hνA'.congr fun z hz => by
    by_cases hzD : z ∈ range G
    · obtain ⟨p, rfl⟩ := hzD
      exact (hAD p (hGA' p hz)).trans (if_pos (mem_range_self p)).symm
    · simp only [μ, if_neg hzD, if_pos hz]
  have hμB : IsFamilyOn μ (jB '' manifoldInterior 3 B) := hνB'.congr fun z hz => by
    by_cases hzD : z ∈ range G
    · obtain ⟨p, rfl⟩ := hzD
      exact (hBD p (hGB' p hz)).trans (if_pos (mem_range_self p)).symm
    · simp only [μ, if_neg hzD, if_neg (hdisj z hz)]
  have hsub : ∀ z ∈ manifoldInterior 3 P, z ∈ range G ∨ z ∈ jA '' manifoldInterior 3 A ∨
      z ∈ jB '' manifoldInterior 3 B := by
    intro z hz
    have hz' : z ∉ boundary 3 P := hz
    rw [hPb, mem_union, not_or] at hz'
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    have hseam : ∀ x : F, x ∉ boundary 2 F → jA (α x) ∈ range G := fun x hx =>
      ⟨(⟨x, hx⟩, ⟨0, h0⟩), by
        rw [hneg _ le_rfl]
        simp only [neg_zero, projIcc_left]
        exact congrArg jA (hHA0 x)⟩
    rcases h.range_union.symm.subset (mem_univ z) with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · by_cases hu : u ∈ boundary 3 A
      · have : u ∈ α '' (boundary 2 F)ᶜ := by_contra fun hn => hz'.1 ⟨u, ⟨hu, hn⟩, rfl⟩
        obtain ⟨x, hx, rfl⟩ := this
        exact Or.inl (hseam x hx)
      · exact Or.inr (Or.inl ⟨u, fun {_} => hu, rfl⟩)
    · by_cases hv : v ∈ boundary 3 B
      · have : v ∈ β '' (boundary 2 F)ᶜ := by_contra fun hn => hz'.2 ⟨v, ⟨hv, hn⟩, rfl⟩
        obtain ⟨x, hx, rfl⟩ := this
        exact Or.inl (h.glue x ▸ hseam x hx)
      · exact Or.inr (Or.inr ⟨v, fun {_} => hv, rfl⟩)
  have hfam : IsFamilyOn μ (manifoldInterior 3 P) := by
    refine IsFamilyOn.of_local fun z hz => ?_
    rcases hsub z hz with hzD | hzA | hzB
    · exact ⟨_, hzD, range_subset_iff.2 hGI, hμD⟩
    · refine ⟨_, hzA, ?_, hμA⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (mem_manifoldInterior_iff_of_embedding (LocalDegree.isOpen_manifoldInterior hA)
        h.isOpenEmbedding_left hu).2 hu
    · refine ⟨_, hzB, ?_, hμB⟩
      rintro _ ⟨v, hv, rfl⟩
      exact (mem_manifoldInterior_iff_of_embedding (LocalDegree.isOpen_manifoldInterior hB)
        h.symm.isOpenEmbedding_left hv).2 hv
  obtain ⟨o, -⟩ := exists_orientation hP hfam
  exact ⟨o⟩

end IsSeamGluing

end FiniteTypeFoundations

end
