/-
Coordinates along a surface lying in the boundary of a compact 3-manifold.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.HomologyCylinder.BoundaryPair
import Canon.Lemmas.TopManifold.AmbientChart
import Canon.Lemmas.Topology.DeformsInto

/-!
# A surface in the boundary of a 3-manifold

Let `a` embed a compact surface `F` in the boundary of a compact 3-manifold `A`, and let the
image of the boundary of `F` have a collar outside the surface, as the bottom and top surfaces of
a cobordism with vertical boundary do.  By invariance of domain the interior of the surface and
the band of the two collars around its boundary are open in `∂A`.  With a collar of `∂A` this
gives product coordinates over the interior of the surface, coordinates near its boundary circle,
and an open neighbourhood of the surface which deforms onto it.

## Main definitions and results

* `FiniteTypeFoundations.IsSeamSide a`: the hypotheses on `a`.
* `FiniteTypeFoundations.IsSeamSide.exists_band`: the band around the boundary circle in `∂A`.
* `FiniteTypeFoundations.IsSeamSide.exists_sideCollar`: product coordinates along the surface.
* `FiniteTypeFoundations.IsSeamSide.exists_cornerCollar`: coordinates near its boundary.
* `FiniteTypeFoundations.IsSeamSide.exists_deformsInto`: the deforming neighbourhood.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- An embedding `a` of a compact surface `F` into the boundary of a compact 3-manifold `A` whose
boundary circles have an outer collar in `∂A`, one which meets the surface only at its bottom. -/
structure IsSeamSide {F A : Type} [TopologicalSpace F] [TopologicalSpace A] (a : C(F, A)) :
    Prop where
  /-- The source is a surface. -/
  isTopologicalManifold_surface : IsTopologicalManifold 2 F
  /-- The surface is compact. -/
  compactSpace_surface : CompactSpace F
  /-- The target is a 3-manifold. -/
  isTopologicalManifold : IsTopologicalManifold 3 A
  /-- The manifold is compact. -/
  compactSpace : CompactSpace A
  /-- The surface is embedded. -/
  isEmbedding : IsEmbedding a
  /-- The surface lies in the boundary. -/
  range_subset : range a ⊆ boundary 3 A
  /-- The outer collar. -/
  exists_outerCollar : ∃ r : C(boundary 2 F × I, A), Function.Injective r ∧
    range r ⊆ boundary 3 A ∧ (∀ y, r (y, 0) = a y) ∧ ∀ p, r p ∈ range a → p.2 = 0

namespace IsSeamSide

variable {F A : Type} [TopologicalSpace F] [TopologicalSpace A] {a : C(F, A)} (h : IsSeamSide a)

include h

/-- The boundary of the surface is closed. -/
theorem isClosed_boundary_surface : IsClosed (boundary 2 F) :=
  isClosed_boundary_of_forall_exists_chart fun x =>
    h.isTopologicalManifold_surface.exists_halfSpace_chart x

/-- The boundary of the surface is compact. -/
theorem compactSpace_boundary_surface : CompactSpace (boundary 2 F) :=
  have := h.compactSpace_surface
  isCompact_iff_compactSpace.1 h.isClosed_boundary_surface.isCompact

/-- **The interior of the surface is open in the boundary of the manifold.** -/
theorem isOpen_interior :
    IsOpen {q : boundary 3 A | (q : A) ∈ a '' (boundary 2 F)ᶜ} := by
  let g : ↥(boundary 2 F)ᶜ → boundary 3 A := fun x => ⟨a x, h.range_subset ⟨x, rfl⟩⟩
  have hg : Continuous g := (a.continuous.comp continuous_subtype_val).subtype_mk _
  have hgi : Function.Injective g := fun x y e =>
    Subtype.ext (h.isEmbedding.injective (congrArg Subtype.val e))
  have hN : ∀ p : ↥(boundary 2 F)ᶜ,
      ∃ φ : OpenPartialHomeomorph ↥(boundary 2 F)ᶜ (EuclideanSpace ℝ (Fin 2)), p ∈ φ.source := by
    intro p
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
        (p : F) ∈ Ψ.source := by
      by_contra hc
      exact p.2 ((h.isTopologicalManifold_surface.mem_boundary_iff _).2 hc)
    have : Nonempty ↥(boundary 2 F)ᶜ := ⟨p⟩
    have hi := h.isClosed_boundary_surface.isOpen_compl.isOpenEmbedding_subtypeVal
    exact ⟨(hi.toOpenPartialHomeomorph _).trans Ψ, trivial, hΨ⟩
  have hopen := (Brouwer.isOpenMap_of_continuous_of_injective (ι := id) rfl continuous_id
    Function.injective_id hN exists_chart_boundary hg hgi).isOpen_range
  convert hopen using 1
  ext q
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.2, rfl⟩

/-- **The band around the boundary of the surface**: a collar `c` of `∂F` in `F` and the outer
collar form one band in `∂A`, whose middle is open. -/
theorem exists_band {c : C(boundary 2 F × I, F)} (hc : IsClosedEmbedding c)
    (hc0 : ∀ y, c (y, 0) = y) :
    ∃ φ : C(boundary 2 F × Icc (-1 : ℝ) 1, boundary 3 A), Function.Injective φ ∧
      (∀ y (b : Icc (-1 : ℝ) 1), 0 ≤ (b : ℝ) → (φ (y, b) : A) = a (c (y, projIcc 0 1 zero_le_one (b : ℝ)))) ∧
      (∀ p, (φ p : A) ∈ range a → 0 ≤ (p.2 : ℝ)) ∧ IsOpen (φ '' {p | |(p.2 : ℝ)| < 1}) := by
  classical
  obtain ⟨r, hr, hrY, hr0, hra⟩ := h.exists_outerCollar
  have haY : ∀ x, a x ∈ boundary 3 A := fun x => h.range_subset ⟨x, rfl⟩
  let φ : C(boundary 2 F × Icc (-1 : ℝ) 1, boundary 3 A) :=
    ⟨fun p => if 0 ≤ (p.2 : ℝ) then
        ⟨a (c (p.1, projIcc 0 1 zero_le_one (p.2 : ℝ))), haY _⟩
      else ⟨r (p.1, projIcc 0 1 zero_le_one (-(p.2 : ℝ))), hrY ⟨_, rfl⟩⟩, by
      refine continuous_if_le continuous_const (continuous_subtype_val.comp continuous_snd)
        (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) ?_
      · exact (a.continuous.comp (c.continuous.comp (continuous_fst.prodMk
          (continuous_projIcc.comp
            (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
      · exact (r.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp
          (continuous_subtype_val.comp continuous_snd).neg))).subtype_mk _
      · intro p hp
        refine Subtype.ext ?_
        simp only [← hp, neg_zero, projIcc_left]
        exact (congrArg a (hc0 p.1)).trans (hr0 p.1).symm⟩
  have hpos : ∀ y (b : Icc (-1 : ℝ) 1), 0 ≤ (b : ℝ) →
      (φ (y, b) : A) = a (c (y, projIcc 0 1 zero_le_one (b : ℝ))) := fun y b hb => by
    simp only [φ, ContinuousMap.coe_mk, if_pos hb]
  have hneg : ∀ p : boundary 2 F × Icc (-1 : ℝ) 1, (p.2 : ℝ) < 0 →
      (φ p : A) = r (p.1, projIcc 0 1 zero_le_one (-(p.2 : ℝ))) := fun p hp => by
    simp only [φ, ContinuousMap.coe_mk, if_neg (not_le.2 hp)]
  have hval : ∀ b : ℝ, b < 0 → -1 ≤ b → ((projIcc 0 1 zero_le_one (-b) : I) : ℝ) = -b :=
    fun b hb hb' => by rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  have hside : ∀ p, (φ p : A) ∈ range a → 0 ≤ (p.2 : ℝ) := fun p hp => by
    by_contra hb
    rw [hneg p (not_le.1 hb)] at hp
    have := congrArg Subtype.val (hra _ hp)
    rw [hval _ (not_le.1 hb) p.2.2.1] at this
    simp only [Icc.coe_zero] at this
    linarith [not_le.1 hb]
  have hφ : Function.Injective φ := by
    intro p q e
    have e' : (φ p : A) = φ q := congrArg Subtype.val e
    rcases le_or_gt 0 (p.2 : ℝ) with hp | hp
    · have hq := hside q ⟨_, (hpos p.1 p.2 hp).symm.trans e'⟩
      rw [hpos p.1 p.2 hp, hpos q.1 q.2 hq] at e'
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (hc.injective (h.isEmbedding.injective e'))
      rw [projIcc_of_mem _ ⟨hp, p.2.2.2⟩, projIcc_of_mem _ ⟨hq, q.2.2.2⟩] at h2
      have h3 : (p.2 : ℝ) = (q.2 : ℝ) := Subtype.mk.inj h2
      exact Prod.ext h1 (Subtype.ext h3)
    · have hq : (q.2 : ℝ) < 0 := lt_of_not_ge fun hq =>
        absurd (hside p ⟨_, (hpos q.1 q.2 hq).symm.trans e'.symm⟩) (not_le.2 hp)
      rw [hneg p hp, hneg q hq] at e'
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (hr e')
      have h3 := congrArg Subtype.val h2
      rw [hval _ hp p.2.2.1, hval _ hq q.2.2.1] at h3
      exact Prod.ext h1 (Subtype.ext (neg_inj.1 h3))
  refine ⟨φ, hφ, hpos, hside, ?_⟩
  have hnorm : ∀ p : boundary 2 F × ℝ, |p.2 / (1 + |p.2|)| < 1 := fun p => by
    have hden : (0 : ℝ) < 1 + |p.2| := by positivity
    rw [abs_div, abs_of_pos hden, div_lt_one hden]
    linarith
  let g : C(boundary 2 F × ℝ, boundary 3 A) :=
    φ.comp ⟨fun p => (p.1, ⟨p.2 / (1 + |p.2|), (abs_le.1 (hnorm p).le).1,
      (abs_le.1 (hnorm p).le).2⟩), continuous_fst.prodMk
        ((continuous_snd.div (continuous_const.add continuous_snd.abs)
          fun p => (show (0 : ℝ) < 1 + |p.2| by positivity).ne').subtype_mk _)⟩
  have hgi : Function.Injective g := by
    intro p q e
    obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hφ e)
    have e3 : p.2 / (1 + |p.2|) = q.2 / (1 + |q.2|) := congrArg Subtype.val e2
    refine Prod.ext e1 ?_
    rw [div_eq_div_iff (by positivity) (by positivity)] at e3
    rcases abs_cases p.2 with ⟨hp, hp'⟩ | ⟨hp, hp'⟩ <;>
      rcases abs_cases q.2 with ⟨hq, hq'⟩ | ⟨hq, hq'⟩ <;> rw [hp, hq] at e3 <;> nlinarith
  have hN : ∀ p : boundary 2 F × ℝ, ∃ ψ : OpenPartialHomeomorph (boundary 2 F × ℝ)
      (EuclideanSpace ℝ (Fin 2)), p ∈ ψ.source := fun p => by
    obtain ⟨Ψ, hΨ⟩ := exists_chart_boundary (n := 1) p.1
    exact ⟨(Ψ.prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph (consCoord 1),
      hΨ, mem_univ _⟩
  have hopen := (Brouwer.isOpenMap_of_continuous_of_injective (ι := id) rfl continuous_id
    Function.injective_id hN exists_chart_boundary g.continuous hgi).isOpen_range
  convert hopen using 1
  ext q
  constructor
  · rintro ⟨⟨y, b⟩, hb, rfl⟩
    have hb' : |(b : ℝ)| < 1 := hb
    refine ⟨(y, (b : ℝ) / (1 - |(b : ℝ)|)), congrArg φ (Prod.ext rfl (Subtype.ext ?_))⟩
    show (b : ℝ) / (1 - |(b : ℝ)|) / (1 + |(b : ℝ) / (1 - |(b : ℝ)|)|) = b
    have h1 : (0 : ℝ) < 1 - |(b : ℝ)| := by linarith
    rw [abs_div, abs_of_pos h1]
    field_simp
    ring
  · rintro ⟨p, rfl⟩
    exact ⟨_, hnorm p, rfl⟩

/-- **Product coordinates along the surface.** -/
theorem exists_sideCollar : ∃ H : C(F × I, A), IsClosedEmbedding H ∧
    (∀ x, H (x, 0) = a x) ∧ (∀ p x, H p = a x → p.2 = 0) ∧
    IsOpen (H '' {p | p.1 ∉ boundary 2 F ∧ (p.2 : ℝ) < 1}) := by
  have := h.compactSpace
  have := h.compactSpace_surface
  have := h.isTopologicalManifold.t2Space
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar h.isTopologicalManifold
  let ι : C(F, boundary 3 A) := ⟨fun x => ⟨a x, h.range_subset ⟨x, rfl⟩⟩, by fun_prop⟩
  let H : C(F × I, A) := k.comp (ι.prodMap (ContinuousMap.id I))
  have hι : IsEmbedding ι :=
    IsEmbedding.of_comp ι.continuous continuous_subtype_val h.isEmbedding
  have hH : IsClosedEmbedding H := H.continuous.isClosedEmbedding
    (hk.injective.comp (hι.injective.prodMap Function.injective_id))
  refine ⟨H, hH, fun x => hk0 (ι x), fun p x e => hkY (ι p.1) p.2 ?_, ?_⟩
  · rw [show k (ι p.1, p.2) = a x from e]
    exact h.range_subset ⟨x, rfl⟩
  · let O : Set (boundary 3 A × I) :=
      {q | (q.1 : A) ∈ a '' (boundary 2 F)ᶜ ∧ (q.2 : ℝ) < 1}
    have hO : IsOpen O := (h.isOpen_interior.preimage continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    convert isOpen_image_of_subset_of_isClosedEmbedding hk hop hO (fun q hq => hq.2) using 1
    ext z
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact ⟨(ι x, t), ⟨⟨x, hx, rfl⟩, ht⟩, rfl⟩
    · rintro ⟨⟨⟨q, hq⟩, t⟩, ⟨⟨x, hx, rfl⟩, ht⟩, rfl⟩
      exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩

/-- **Coordinates near the boundary of the surface**, over a collar `c` of it in the surface. -/
theorem exists_cornerCollar {c : C(boundary 2 F × I, F)} (hc : IsClosedEmbedding c)
    (hc0 : ∀ y, c (y, 0) = y) :
    ∃ G : C((boundary 2 F × Icc (-1 : ℝ) 1) × I, A), IsClosedEmbedding G ∧
      (∀ y (b : Icc (-1 : ℝ) 1), (0 : ℝ) ≤ b.1 → G ((y, b), 0) = a (c (y, projIcc 0 1 zero_le_one b.1))) ∧
      (∀ p x, G p = a x → p.2 = 0 ∧ 0 ≤ (p.1.2 : ℝ)) ∧
      IsOpen (G '' {p | |(p.1.2 : ℝ)| < 1 ∧ (p.2 : ℝ) < 1}) := by
  have := h.compactSpace
  have := h.compactSpace_boundary_surface
  have := h.isTopologicalManifold.t2Space
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar h.isTopologicalManifold
  obtain ⟨φ, hφ, hφpos, hφside, hφo⟩ := h.exists_band hc hc0
  let G : C((boundary 2 F × Icc (-1 : ℝ) 1) × I, A) :=
    k.comp (φ.prodMap (ContinuousMap.id I))
  have hG : IsClosedEmbedding G := G.continuous.isClosedEmbedding
    (hk.injective.comp (hφ.prodMap Function.injective_id))
  refine ⟨G, hG, fun y b hb => (hk0 _).trans (hφpos y b hb), fun p x e => ?_, ?_⟩
  · have ht : p.2 = 0 := hkY (φ p.1) p.2 (by
      rw [show k (φ p.1, p.2) = a x from e]; exact h.range_subset ⟨x, rfl⟩)
    refine ⟨ht, hφside p.1 ⟨x, ?_⟩⟩
    rw [← hk0 (φ p.1), ← ht]
    exact e.symm
  · let O : Set (boundary 3 A × I) := {q | q.1 ∈ φ '' {p | |(p.2 : ℝ)| < 1} ∧ (q.2 : ℝ) < 1}
    have hO : IsOpen O := (hφo.preimage continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    convert isOpen_image_of_subset_of_isClosedEmbedding hk hop hO (fun q hq => hq.2) using 1
    ext z
    constructor
    · rintro ⟨⟨p, t⟩, ⟨hb, ht⟩, rfl⟩
      exact ⟨(φ p, t), ⟨⟨p, hb, rfl⟩, ht⟩, rfl⟩
    · rintro ⟨⟨q, t⟩, ⟨⟨p, hp, rfl⟩, ht⟩, rfl⟩
      exact ⟨(p, t), ⟨hp, ht⟩, rfl⟩

/-- **A neighbourhood of the surface deforming onto it.** -/
theorem exists_deformsInto :
    ∃ W : Set A, IsOpen W ∧ range a ⊆ W ∧ W.DeformsInto (range a) := by
  have := h.compactSpace
  have := h.compactSpace_surface
  have := h.compactSpace_boundary_surface
  have := h.isTopologicalManifold.t2Space
  obtain ⟨k, hk, hk0, -, hop⟩ := exists_boundaryCollar h.isTopologicalManifold
  obtain ⟨c, hc, hc0, -, -⟩ := exists_boundaryCollar h.isTopologicalManifold_surface
  obtain ⟨φ, hφ, hφpos, hφside, hφo⟩ := h.exists_band hc hc0
  let ι : C(F, boundary 3 A) := ⟨fun x => ⟨a x, h.range_subset ⟨x, rfl⟩⟩, by fun_prop⟩
  have hιc : IsClosed (range ι) := (isCompact_range ι.continuous).isClosed
  let ν : C(boundary 2 F × I, boundary 3 A) :=
    φ.comp ⟨fun p => (p.1, ⟨-(p.2 : ℝ), by linarith [p.2.2.2], by linarith [p.2.2.1]⟩),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)⟩
  have hν : IsClosedEmbedding ν := ν.continuous.isClosedEmbedding fun p q e => by
    obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hφ e)
    exact Prod.ext e1 (Subtype.ext (neg_inj.1 (congrArg Subtype.val e2)))
  have hν0 : ∀ y, ν (y, 0) = ι (c (y, 0)) := fun y => Subtype.ext (by
    refine (hφpos y _ (by simp)).trans ?_
    show a (c (y, projIcc 0 1 zero_le_one (-((0 : I) : ℝ)))) = _
    rw [Icc.coe_zero, neg_zero, projIcc_left]
    rfl)
  have hνside : ∀ p, ν p ∈ range ι → p.2 = 0 := fun p ⟨x, hx⟩ => by
    have := hφside _ ⟨x, congrArg Subtype.val hx⟩
    have h0 : (p.2 : ℝ) ≤ 0 := by simpa using this
    exact Subtype.ext (le_antisymm h0 p.2.2.1)
  let T : Set (boundary 2 F × I) := univ ×ˢ {0}
  let Q : Set (boundary 2 F × I) := univ ×ˢ {t : I | (t : ℝ) < 1}
  have hTQ : T ⊆ Q := prod_mono_right (singleton_subset_iff.2 (by simp))
  have hd : (range ι ∪ ν '' Q).DeformsInto (range ι ∪ ν '' T) := by
    refine DeformsInto.union hιc hν.isClosed_range Subset.rfl (image_subset_range _ _)
      Subset.rfl (image_mono hTQ) ?_ (deformsInto_of_subset Subset.rfl)
      ((DeformsInto.prod (deformsInto_of_subset Subset.rfl) deformsInto_Iio_zero).image
        hν.isEmbedding)
    rintro q ⟨⟨hq, p, rfl⟩, -⟩
    exact ⟨hq, p, ⟨trivial, hνside p hq⟩, rfl⟩
  rw [union_eq_left.2 (by
    rintro _ ⟨⟨y, t⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨_, (hν0 y).symm⟩ : ν '' T ⊆ range ι)] at hd
  set V : Set (boundary 3 A) := range ι ∪ ν '' Q with hV
  have hVo : IsOpen V := by
    convert h.isOpen_interior.union hφo using 1
    ext q
    constructor
    · rintro (⟨x, rfl⟩ | ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩)
      · by_cases hx : x ∈ boundary 2 F
        · refine Or.inr ⟨(⟨x, hx⟩, ⟨0, by norm_num, by norm_num⟩), ?_, Subtype.ext ?_⟩
          · show |(0 : ℝ)| < 1
            simp
          · refine (hφpos _ _ le_rfl).trans ?_
            simp only [projIcc_left]
            exact congrArg a (hc0 ⟨x, hx⟩)
        · exact Or.inl ⟨x, hx, rfl⟩
      · refine Or.inr ⟨_, ?_, rfl⟩
        show |-(t : ℝ)| < 1
        rwa [abs_neg, abs_of_nonneg t.2.1]
    · rintro (⟨x, -, e⟩ | ⟨⟨y, b⟩, hb, rfl⟩)
      · exact Or.inl ⟨x, Subtype.ext e⟩
      · rcases le_or_gt 0 (b : ℝ) with hb0 | hb0
        · exact Or.inl ⟨_, Subtype.ext (hφpos y b hb0).symm⟩
        · refine Or.inr ⟨(y, ⟨-(b : ℝ), by linarith, by linarith [b.2.1]⟩), ⟨trivial, ?_⟩, ?_⟩
          · show -(b : ℝ) < 1
            linarith [(abs_lt.1 (show |(b : ℝ)| < 1 from hb)).1]
          · exact congrArg φ (Prod.ext rfl (Subtype.ext (neg_neg _)))
  refine ⟨k '' (V ×ˢ {t : I | (t : ℝ) < 1}),
    isOpen_image_of_subset_of_isClosedEmbedding hk hop
      (hVo.prod (isOpen_lt continuous_subtype_val continuous_const)) fun q hq => hq.2, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(ι x, 0), ⟨Or.inl ⟨x, rfl⟩, by simp⟩, hk0 _⟩
  · have e : k '' (range ι ×ˢ {0}) = range a := by
      ext z
      constructor
      · rintro ⟨⟨q, t⟩, ⟨⟨x, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, (hk0 (ι x)).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(ι x, 0), ⟨⟨x, rfl⟩, rfl⟩, hk0 _⟩
    exact e ▸ (hd.prod deformsInto_Iio_zero).image hk.isEmbedding

end IsSeamSide

end FiniteTypeFoundations
