/-
Tests for gluing of open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.Cylinder
import Canon.Bordism.OpenClosed.DisjointUnion
import Canon.Bordism.OpenClosed.Generators.Sanity
import Canon.Bordism.OpenClosed.Glue
import Canon.Bordism.OpenClosed.Relabel
import Canon.Lemmas.OpenClosedBordism.CylinderUnit
import Canon.Lemmas.OpenClosedBordism.GluingAssoc
import Canon.Lemmas.OpenClosedBordism.GluingUnique
import Canon.Lemmas.OpenClosedTFT.Marked.GluingBoundary
import Mathlib.Topology.LocalAtTarget

/-!
# Tests for gluing

A gluing identifies exactly the common end, keeps the outer ends, joins what is joined through
the seam, and is unique up to equivalence; gluing a cylinder changes nothing and gluing is
associative.  Two discs glue to a closed connected surface, two half discs to a surface with a
free boundary, and the free boundary of any gluing is that of the parts.  Exchanged ends, a
reversed orientation and a further component spoil a gluing.
-/

noncomputable section

namespace OpenClosedBordism.GlueSanity

open scoped Manifold ContDiff
open Set Manifold

variable {X Y Z : CompactOrientedCurve}

theorem joined_of_isGluing {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) {x : X.carrier} {y : Y.carrier} {z : Z.carrier}
    (h₁ : Joined (W₁.inEnd x) (W₁.outEnd y)) (h₂ : Joined (W₂.inEnd y) (W₂.outEnd z)) :
    Joined (V.inEnd x) (V.outEnd z) := by
  have hc := h.continuous_pair
  have e : j₁ (W₁.outEnd y) = j₂ (W₂.inEnd y) := h.apply_outEnd y
  obtain ⟨-, hi, ho⟩ := h
  have a : Joined (j₁ (W₁.inEnd x)) (j₁ (W₁.outEnd y)) := ⟨h₁.somePath.map hc.1⟩
  have b : Joined (j₂ (W₂.inEnd y)) (j₂ (W₂.outEnd z)) := ⟨h₂.somePath.map hc.2⟩
  rw [← hi x, ← ho z]
  exact a.trans (e ▸ b)

/-- The first surface comes first, also when the three curves agree. -/
theorem glue_joins_in_order {X : CompactOrientedCurve} (W₁ W₂ : OpenClosedBordism X X)
    (x y z : X.carrier) (h₁ : Joined (W₁.inEnd x) (W₁.outEnd y))
    (h₂ : Joined (W₂.inEnd y) (W₂.outEnd z)) :
    Joined ((glue W₁ W₂).inEnd x) ((glue W₁ W₂).outEnd z) :=
  joined_of_isGluing (isGluing_glue W₁ W₂) h₁ h₂

theorem eq_seam_of_isGluing {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) {a : W₁.carrier} {b : W₂.carrier} (he : j₁ a = j₂ b) :
    a ∈ range W₁.outEnd ∧ b ∈ range W₂.inEnd := by
  obtain ⟨y, ha, hb⟩ := (h.apply_eq_apply_iff a b).1 he
  exact ⟨⟨y, ha.symm⟩, ⟨y, hb.symm⟩⟩

theorem unique_of_isGluing {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) : V.Equiv (glue W₁ W₂) :=
  h.equiv_of_equiv (isGluing_glue W₁ W₂) (Equiv.refl _) (Equiv.refl _)

theorem equiv_of_isGluing_of_equiv {W₁ W₁' : OpenClosedBordism X Y}
    {W₂ W₂' : OpenClosedBordism Y Z} {V V' : OpenClosedBordism X Z}
    {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    {j₁' : W₁'.carrier → V'.carrier} {j₂' : W₂'.carrier → V'.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) (h' : IsGluing W₁' W₂' V' j₁' j₂')
    (e₁ : W₁.Equiv W₁') (e₂ : W₂.Equiv W₂') : V.Equiv V' :=
  h.equiv_of_equiv h' e₁ e₂

theorem glueInl_outEnd (W₁ : OpenClosedBordism X Y) (W₂ : OpenClosedBordism Y Z) (y : Y.carrier) :
    glueInl W₁ W₂ (W₁.outEnd y) = glueInr W₁ W₂ (W₂.inEnd y) :=
  (isGluing_glue W₁ W₂).apply_outEnd y

theorem glue_inEnd (W₁ : OpenClosedBordism X Y) (W₂ : OpenClosedBordism Y Z) (x : X.carrier) :
    (glue W₁ W₂).inEnd x = glueInl W₁ W₂ (W₁.inEnd x) := rfl

theorem glue_outEnd (W₁ : OpenClosedBordism X Y) (W₂ : OpenClosedBordism Y Z) (z : Z.carrier) :
    (glue W₁ W₂).outEnd z = glueInr W₁ W₂ (W₂.outEnd z) := rfl

theorem glue_cylinder_equiv (W : OpenClosedBordism X Y) : (glue (cylinder X) W).Equiv W := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_cylinder_self W
  exact (isGluing_glue (cylinder X) W).equiv_of_equiv h (Equiv.refl _) (Equiv.refl _)

theorem glue_equiv_cylinder (W : OpenClosedBordism X Y) : (glue W (cylinder Y)).Equiv W := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder W
  exact (isGluing_glue W (cylinder Y)).equiv_of_equiv h (Equiv.refl _) (Equiv.refl _)

theorem isGluing_glue_self (W₁ : OpenClosedBordism X Y) (W₂ : OpenClosedBordism Y Z) :
    IsGluing W₁ W₂ (glue W₁ W₂) (glueInl W₁ W₂) (glueInr W₁ W₂) :=
  isGluing_glue W₁ W₂

theorem exists_isGluing_cylinder (W : OpenClosedBordism X Y) :
    (∃ j₁ j₂, IsGluing (cylinder X) W W j₁ j₂) ∧ ∃ j₁ j₂, IsGluing W (cylinder Y) W j₁ j₂ :=
  ⟨exists_isGluing_cylinder_self W, exists_isGluing_self_cylinder W⟩

theorem glue_assoc {T : CompactOrientedCurve} (W₁ : OpenClosedBordism X Y)
    (W₂ : OpenClosedBordism Y Z) (W₃ : OpenClosedBordism Z T) :
    (glue (glue W₁ W₂) W₃).Equiv (glue W₁ (glue W₂ W₃)) :=
  (exists_isGluing_glue_glue W₁ W₂ W₃).choose_spec.choose_spec.equiv_of_equiv (isGluing_glue _ _)
    (Equiv.refl _) (Equiv.refl _)

theorem preconnectedSpace_of_isGluing {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) [PreconnectedSpace W₁.carrier] [PreconnectedSpace W₂.carrier]
    [Nonempty Y.carrier] : PreconnectedSpace V.carrier := by
  obtain ⟨y⟩ := ‹Nonempty Y.carrier›
  refine ⟨h.range_union ▸ IsPreconnected.union (j₁ (W₁.outEnd y)) ⟨_, rfl⟩
    ⟨W₂.inEnd y, (h.apply_outEnd y).symm⟩ (isPreconnected_range h.continuous_pair.1)
    (isPreconnected_range h.continuous_pair.2)⟩

/-! ### Two discs, two half discs -/

theorem connected_sphere :
    PreconnectedSpace (glue disc cap).carrier ∧ Nonempty (glue disc cap).carrier := by
  have := GeneratorsSanity.connected_disc
  have := GeneratorsSanity.connected_cap
  have := GeneratorsSanity.exists_circle_point
  obtain ⟨y⟩ := GeneratorsSanity.exists_circle_point
  exact ⟨preconnectedSpace_of_isGluing (isGluing_glue disc cap),
    ⟨glueInl disc cap (disc.outEnd y)⟩⟩

theorem sphere_freeBoundary : (glue disc cap).freeBoundary = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v hv => ?_
  rcases GluedSpace.exists_inl_or_inr v with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · have ha := ((isGluing_glue disc cap).mem_freeBoundary_left_iff a).1 hv
    rwa [GeneratorsSanity.disc_freeBoundary] at ha
  · have hb := ((isGluing_glue disc cap).mem_freeBoundary_right_iff b).1 hv
    rwa [GeneratorsSanity.cap_inEnd_freeBoundary, GeneratorsSanity.disc_freeBoundary] at hb

theorem sphere_not_equiv_empty :
    ¬ (glue disc cap).Equiv (cylinder CompactOrientedCurve.empty) := by
  rintro ⟨ψ, -⟩
  obtain ⟨w⟩ := connected_sphere.2
  exact isEmptyElim (ψ w).2

theorem glue_halfDiscs_freeBoundary : (glue halfDisc halfDiscCap).freeBoundary.Nonempty := by
  obtain ⟨w, hw, -⟩ := GeneratorsSanity.halfDisc_freeBoundary_mid
  exact ⟨glueInl halfDisc halfDiscCap w,
    ((isGluing_glue halfDisc halfDiscCap).mem_freeBoundary_left_iff w).2 hw⟩

theorem connected_glue_halfDiscs : PreconnectedSpace (glue halfDisc halfDiscCap).carrier := by
  have := GeneratorsSanity.connected_halfDisc
  have := GeneratorsSanity.connected_halfDiscCap
  have := GeneratorsSanity.exists_interval_point
  exact preconnectedSpace_of_isGluing (isGluing_glue halfDisc halfDiscCap)

/-! ### What is no gluing -/

theorem not_isGluing_exchange :
    ¬ ∃ j₁ j₂, IsGluing
      (cylinder (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle))
      (cylinder (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle))
      ((glue (cylinder (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle))
          (cylinder (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle))).relabelOut
        (CompactOrientedCurve.sumComm CompactOrientedCurve.circle CompactOrientedCurve.circle)
        (CompactOrientedCurve.preserves_sumComm CompactOrientedCurve.circle
          CompactOrientedCurve.circle)) j₁ j₂ := by
  rintro ⟨j₁, j₂, h⟩
  obtain ⟨z⟩ := GeneratorsSanity.exists_circle_point
  let W := cylinder (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle)
  have hj : Joined (W.inEnd (Sum.inl z)) (W.outEnd (Sum.inl z)) := by
    let i := BordismB.cylinderInCollar (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle).carrier
      (halfLineMk 0, Sum.inl z)
    let j := BordismB.cylinderOutCollar (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle).carrier
      (halfLineMk 0, Sum.inl z)
    show Joined i j
    have hp : PathConnectedSpace (Icc (0 : ℝ) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc 0 1).isPathConnected ⟨0, by simp⟩)
    exact ⟨(PathConnectedSpace.joined i.1 j.1).somePath.prod (Path.refl (Sum.inl z))⟩
  obtain ⟨γ⟩ := joined_of_isGluing h hj hj
  let side : W.carrier → Bool := fun p => Sum.elim (fun _ => false) (fun _ => true) p.2
  have hside : Continuous side :=
    (continuous_const.sumElim continuous_const).comp continuous_snd
  let f : GlueCarrier W W → Bool := GluedSpace.desc side side fun y => rfl
  have hf : Continuous f := GluedSpace.continuous_desc _ hside hside
  have h01 : f (γ 0) = f (γ 1) :=
    (isPreconnected_range (hf.comp γ.continuous)).subsingleton ⟨0, rfl⟩ ⟨1, rfl⟩
  rw [γ.source, γ.target] at h01
  exact Bool.false_ne_true h01

theorem not_isGluing_reverse :
    ¬ IsGluing disc cap (glue disc cap).reverse (glueInl disc cap) (glueInr disc cap) := by
  intro h
  obtain ⟨y⟩ := GeneratorsSanity.exists_circle_point
  have ha : disc.outCollar (halfLineMk 1, y) ∉ range disc.outEnd := by
    rintro ⟨z, hz⟩
    have he := (Prod.mk.inj (disc.injective_outCollar ((disc.outCollar_zero z).trans hz))).1
    simpa [halfLineMk] using congrArg (fun p : EuclideanHalfSpace 1 => p.1 0) he
  have : IsManifold quarterPlane 1 disc.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold quarterPlane 1 (glue disc cap).carrier := IsManifold.of_le (n := ∞) (by simp)
  exact ((isGluing_glue disc cap).left_off_seam ha).2.not_neg (h.left_off_seam ha).2

theorem not_isGluing_two_spheres :
    ¬ ∃ j₁ j₂, IsGluing disc cap
      ((((glue disc cap).sum (glue disc cap)).relabelIn
          (CompactOrientedCurve.sumEmpty CompactOrientedCurve.empty).symm
          (Manifold.Orientation.Preserves.diffeomorph_symm
            (CompactOrientedCurve.preserves_sumEmpty _))).relabelOut
        (CompactOrientedCurve.sumEmpty CompactOrientedCurve.empty)
        (CompactOrientedCurve.preserves_sumEmpty _)) j₁ j₂ := by
  rintro ⟨j₁, j₂, h⟩
  have := GeneratorsSanity.connected_disc
  have := GeneratorsSanity.connected_cap
  have := GeneratorsSanity.exists_circle_point
  have hV : PreconnectedSpace ((glue disc cap).carrier ⊕ (glue disc cap).carrier) :=
    preconnectedSpace_of_isGluing h
  obtain ⟨w⟩ := connected_sphere.2
  rcases isClopen_iff.1 (isClopen_range_inl : IsClopen (range (Sum.inl :
    (glue disc cap).carrier → (glue disc cap).carrier ⊕ (glue disc cap).carrier))) with e | e
  · exact (Set.range_nonempty_iff_nonempty.2 ⟨w⟩).ne_empty e
  · obtain ⟨u, hu⟩ := e.symm.subset (mem_univ (Sum.inr w))
    exact Sum.inl_ne_inr hu

/-- Other choices of the two surfaces in their classes, with any collars, glue to an equivalent
surface. -/
theorem glue_equiv_of_equiv {W₁ W₁' : OpenClosedBordism X Y} {W₂ W₂' : OpenClosedBordism Y Z}
    (h₁ : W₁.Equiv W₁') (h₂ : W₂.Equiv W₂') : (glue W₁ W₂).Equiv (glue W₁' W₂') :=
  (isGluing_glue W₁ W₂).equiv_of_equiv (isGluing_glue W₁' W₂') h₁ h₂

/-- The free boundary of a gluing is made of those of the two parts. -/
theorem glue_freeBoundary (W₁ : OpenClosedBordism X Y) (W₂ : OpenClosedBordism Y Z) :
    (glue W₁ W₂).freeBoundary =
      glueInl W₁ W₂ '' W₁.freeBoundary ∪ glueInr W₁ W₂ '' W₂.freeBoundary := by
  refine Set.ext fun v => ⟨fun hv => ?_, ?_⟩
  · rcases GluedSpace.exists_inl_or_inr v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, ((isGluing_glue W₁ W₂).mem_freeBoundary_left_iff a).1 hv, rfl⟩
    · exact Or.inr ⟨b, ((isGluing_glue W₁ W₂).mem_freeBoundary_right_iff b).1 hv, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ((isGluing_glue W₁ W₂).mem_freeBoundary_left_iff a).2 ha
    · exact ((isGluing_glue W₁ W₂).mem_freeBoundary_right_iff b).2 hb

/-- In any gluing the free boundary is made of those of the two parts. -/
theorem freeBoundary_of_isGluing {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) :
    V.freeBoundary = j₁ '' W₁.freeBoundary ∪ j₂ '' W₂.freeBoundary := by
  refine Set.ext fun v => ⟨fun hv => ?_, ?_⟩
  · rcases h.range_union.symm.subset (mem_univ v) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, (h.mem_freeBoundary_left_iff a).1 hv, rfl⟩
    · exact Or.inr ⟨b, (h.mem_freeBoundary_right_iff b).1 hv, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact (h.mem_freeBoundary_left_iff a).2 ha
    · exact (h.mem_freeBoundary_right_iff b).2 hb

/-- As in (3.21), cylinders relabelled by two rearrangements of the components glue to the
cylinder relabelled by their composite. -/
theorem isGluing_relabelled_cylinders (f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier)
    (hf : X.orientation.Preserves Y.orientation f)
    (g : Y.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Z.carrier) (hg : Y.orientation.Preserves Z.orientation g) :
    ∃ j₁ j₂, IsGluing (ofDiffeo f hf) (ofDiffeo g hg)
      (ofDiffeo (f.trans g) (hf.diffeomorph_trans hg)) j₁ j₂ := by
  obtain ⟨j₁, j₂, h, hin, hout⟩ := exists_isGluing_self_cylinder (ofDiffeo f hf)
  exact ⟨j₁, j₂, h, hin, fun z => hout (g.symm z)⟩

/-- Colourings of the free boundaries of the two parts which agree at the ends of the glued
intervals fit together to exactly one colouring of the free boundary of the gluing, so that the
gluing of coloured cobordisms is the gluing of the cobordisms with that colouring. -/
theorem existsUnique_colouring {S : Type*} [TopologicalSpace S]
    {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) (γ₁ : C(W₁.freeBoundary, S)) (γ₂ : C(W₂.freeBoundary, S))
    (hγ : ∀ (y : Y.carrier) (h₁ : W₁.outEnd y ∈ W₁.freeBoundary)
      (h₂ : W₂.inEnd y ∈ W₂.freeBoundary), γ₁ ⟨_, h₁⟩ = γ₂ ⟨_, h₂⟩) :
    ∃! γ : C(V.freeBoundary, S),
      (∀ a : W₁.freeBoundary, γ ⟨j₁ a, (h.mem_freeBoundary_left_iff a.1).2 a.2⟩ = γ₁ a) ∧
        ∀ b : W₂.freeBoundary, γ ⟨j₂ b, (h.mem_freeBoundary_right_iff b.1).2 b.2⟩ = γ₂ b := by
  have key : ∀ {A : Type} [TopologicalSpace A] [CompactSpace A] (j : A → V.carrier)
      (s : Set A) (_ : Continuous j) (_ : Function.Injective j) (hs : ∀ a, j a ∈ V.freeBoundary ↔ a ∈ s),
      Topology.IsClosedEmbedding
        (fun a : s => (⟨j a.1, (hs a.1).2 a.2⟩ : V.freeBoundary)) := fun j s hc hi hs =>
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hc.restrictPreimage
      (hi.restrictPreimage _) (IsClosedMap.restrictPreimage hc.isClosedMap V.freeBoundary)).comp
      (Homeomorph.setCongr (Set.ext fun a => (hs a).symm)).isClosedEmbedding
  have h₁ := key j₁ _ h.continuous_pair.1 h.injective_pair.1 h.mem_freeBoundary_left_iff
  have h₂ := key j₂ _ h.continuous_pair.2 h.injective_pair.2 h.mem_freeBoundary_right_iff
  let q : C(W₁.freeBoundary ⊕ W₂.freeBoundary, V.freeBoundary) :=
    ⟨Sum.elim (fun a => ⟨j₁ a.1, (h.mem_freeBoundary_left_iff a.1).2 a.2⟩)
      fun b => ⟨j₂ b.1, (h.mem_freeBoundary_right_iff b.1).2 b.2⟩,
      h₁.continuous.sumElim h₂.continuous⟩
  have hs : Function.Surjective q := fun v => by
    rcases (freeBoundary_of_isGluing h).subset v.2 with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
    · exact ⟨Sum.inl ⟨a, ha⟩, Subtype.ext e⟩
    · exact ⟨Sum.inr ⟨b, hb⟩, Subtype.ext e⟩
  have hq : Topology.IsQuotientMap q :=
    (h₁.isClosedMap.sumElim h₂.isClosedMap).isQuotientMap q.continuous hs
  let f : C(W₁.freeBoundary ⊕ W₂.freeBoundary, S) :=
    ⟨Sum.elim γ₁ γ₂, γ₁.continuous.sumElim γ₂.continuous⟩
  have hm : ∀ (a : W₁.freeBoundary) (b : W₂.freeBoundary), j₁ a.1 = j₂ b.1 → γ₁ a = γ₂ b :=
    fun ⟨a, ha⟩ ⟨b, hb⟩ e => by
      obtain ⟨y, rfl, rfl⟩ := (h.apply_eq_apply_iff a b).1 e
      exact hγ y ha hb
  have hf : Function.FactorsThrough f q := by
    rintro (a | b) (a' | b') e
    · exact congrArg γ₁ (Subtype.ext (h.injective_pair.1 (congrArg Subtype.val e)))
    · exact hm _ _ (congrArg Subtype.val e)
    · exact (hm _ _ (congrArg Subtype.val e).symm).symm
    · exact congrArg γ₂ (Subtype.ext (h.injective_pair.2 (congrArg Subtype.val e)))
  have hl : ∀ p, hq.lift f hf (q p) = f p := fun p => DFunLike.congr_fun (hq.lift_comp f hf) p
  refine ⟨hq.lift f hf, ⟨fun a => hl (Sum.inl a), fun b => hl (Sum.inr b)⟩, ?_⟩
  rintro γ ⟨e₁, e₂⟩
  refine ContinuousMap.ext fun v => ?_
  obtain ⟨a | b, rfl⟩ := hs v
  · exact (e₁ a).trans (hl (Sum.inl a)).symm
  · exact (e₂ b).trans (hl (Sum.inr b)).symm

/-- A pair of pants capped off has no free boundary, a zipper put after it gives some. -/
theorem glue_pants_freeBoundary : (glue pants cap).freeBoundary = ∅ ∧
    (glue pants zipper).freeBoundary.Nonempty := by
  refine ⟨?_, ?_⟩
  · rw [glue_freeBoundary, GeneratorsSanity.pants_freeBoundary, GeneratorsSanity.cap_freeBoundary,
      image_empty, image_empty, union_empty]
    rfl
  · obtain ⟨w, hw, -⟩ := GeneratorsSanity.zipper_freeBoundary_mid
    rw [glue_freeBoundary]
    exact ⟨_, Or.inr ⟨w, hw, rfl⟩⟩

end OpenClosedBordism.GlueSanity

end
