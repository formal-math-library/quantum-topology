/-
A gadget with an end, induced along a larger group.
-/
import Canon.Lemmas.CassonGordon.Gadget.End.Tube
import Canon.Lemmas.CassonGordon.Gadget.EndedManifold
import Canon.Lemmas.CassonGordon.Gadget.InducedAlong

/-!
# The induced gadget

Let a gadget over a finite group `H` have maps of its end with compact rest, and let `ι : H →* G`
be a homomorphism to a finite group, usually injective.  The space induced from the gadget has
the legs with the characters composed with `ι`, its end is the cylinder over the space induced
from the section, and it is a free manifold with legs and an end.  The induced section covers the
base regularly with group `G`.

## Main definitions and results

* `CassonGordon.Leg.along`, `CassonGordon.Gadget.inducedLeg`.
* `CassonGordon.EndMaps.inducedEnd`, `CassonGordon.EndMaps.inducedSectionProj`.
* `CassonGordon.EndMaps.exists_endedManifold_induced`.
* `CassonGordon.EndMaps.inducedSectionProj_monodromy`.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {G H : Type} [CommGroup G] [CommGroup H]

/-- A leg with its character composed with a homomorphism. -/
abbrev Leg.along (l : Leg H) (ι : H →* G) : Leg G where
  order := l.order
  neZero := l.neZero
  weight := l.weight
  isUnit_weight := l.isUnit_weight
  char := ι.comp l.char

variable (ι : H →* G) {L : Fin 3 → Leg H} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction H C]
  {K : Centre L C} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [MulAction H W]

namespace Gadget

variable (Γ : Gadget K W)

/-- The first sheet of a leg is equivariant along the character. -/
theorem leg_class_one_smul (i : Fin 3) (k : Multiplicative (ZMod (L i).order)) (v : (L i).Plane) :
    Γ.leg i (inducedClass (L i).char 1 (k • v)) =
      (L i).char k • Γ.leg i (inducedClass (L i).char 1 v) := by
  rw [← Γ.leg_smul, inducedClass_smul, smul_inducedClass, one_mul, mul_one]

/-- A leg in the space induced from the gadget. -/
def inducedLeg (i : Fin 3) : ((L i).along ι).Space → InducedQuotient ι W :=
  inducedMap (Z := (L i).Plane) (φ := ι.comp (L i).char) (χ := (L i).char) (fun _ => rfl)
    (fun v : (L i).Plane => Γ.leg i (inducedClass (L i).char 1 v)) (Γ.leg_class_one_smul i)

/-- A leg on a class. -/
theorem inducedLeg_class (i : Fin 3) (g : G) (v : (L i).Plane) :
    Γ.inducedLeg ι i (inducedClass ((L i).along ι).char g v) =
      inducedClass ι g (Γ.leg i (inducedClass (L i).char 1 v)) := rfl

/-- A class of a leg of the gadget in the induced space. -/
theorem inducedClass_leg (i : Fin 3) (g : G) (h : H) (v : (L i).Plane) :
    inducedClass ι g (Γ.leg i (inducedClass (L i).char h v)) =
      inducedClass ι (g * ι h) (Γ.leg i (inducedClass (L i).char 1 v)) := by
  rw [← inducedClass_smul, ← Γ.leg_smul, smul_inducedClass, mul_one]

end Gadget

namespace EndMaps

variable {B : Type} [TopologicalSpace B] (D : EndMaps K B) (Γ : Gadget K W) [Nonempty B]
  [Nonempty W]

instance continuousConstSMul_section [ContinuousConstSMul H W] :
    ContinuousConstSMul H (D.Section Γ) :=
  ⟨fun g => (((continuous_const_smul g).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩

instance isCancelSMul_section [IsCancelSMul H W] : IsCancelSMul H (D.Section Γ) where
  right_cancel' h h' _ e :=
    IsCancelSMul.right_cancel h h' _ (congrArg (fun z : D.Section Γ => ((z : D.endSet Γ) : W)) e)

/-- The projection of the section is invariant. -/
theorem sectionProj_smul (h : H) (y : D.Section Γ) :
    D.sectionProj Γ (h • y) = D.sectionProj Γ y := by
  show (D.value Γ (h • ((y : D.endSet Γ) : W))).2.1 = _
  rw [value_eq ((D.isOver_section Γ y).smul h)]
  rfl

/-- The end in the space induced from the gadget. -/
def inducedEnd (a : InducedQuotient ι (D.Section Γ) × ℝ) : InducedQuotient ι W :=
  inducedMap (φ := ι) (χ := MonoidHom.id H) (fun _ => rfl)
    (fun y => D.endEmbedding Γ (y, a.2)) (fun h _ => D.endEmbedding_smul Γ h _ a.2) a.1

/-- The end on a class. -/
theorem inducedEnd_class (g : G) (y : D.Section Γ) (t : ℝ) :
    D.inducedEnd ι Γ (inducedClass ι g y, t) = inducedClass ι g (D.endEmbedding Γ (y, t)) := rfl

/-- The parts of the induced end over sets of heights. -/
theorem image_inducedEnd (S : Set ℝ) :
    D.inducedEnd ι Γ '' (univ ×ˢ S) = inducedImage ι (D.endEmbedding Γ '' (univ ×ˢ S)) := by
  ext x
  constructor
  · rintro ⟨⟨e, t⟩, ⟨-, ht⟩, rfl⟩
    obtain ⟨g, y, rfl⟩ := exists_inducedClass_eq e
    exact mem_iUnion.2 ⟨g, _, ⟨(y, t), ⟨trivial, ht⟩, rfl⟩, (D.inducedEnd_class ι Γ g y t).symm⟩
  · intro hx
    obtain ⟨g, _, ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(inducedClass ι g y, t), ⟨trivial, ht⟩, D.inducedEnd_class ι Γ g y t⟩

/-- The projection of the induced section to the base. -/
def inducedSectionProj : C(InducedQuotient ι (D.Section Γ), B) :=
  inducedBase ι (D.sectionProj Γ) (D.sectionProj_smul Γ)

variable [Finite G] [Finite H] [T2Space W] [ContinuousConstSMul H W] [T2Space B]
  [CompactSpace (D.Section Γ)]

/-- **The induced section covers the base regularly.** -/
theorem isQuotientCoveringMap_inducedSectionProj :
    IsQuotientCoveringMap (D.inducedSectionProj ι Γ) G :=
  isQuotientCoveringMap_inducedBase _ _ (D.isQuotientCoveringMap_sectionProj Γ)

/-- **A lift which closes up by `c` in the section closes up by `ι c`.** -/
theorem inducedSectionProj_monodromy (γ : C(unitInterval, B)) (c : H)
    (hc : ∀ v : C(unitInterval, D.Section Γ), (∀ r, D.sectionProj Γ (v r) = γ r) → v 1 = c • v 0)
    (u : C(unitInterval, InducedQuotient ι (D.Section Γ)))
    (hu : ∀ r, D.inducedSectionProj ι Γ (u r) = γ r) : u 1 = ι c • u 0 :=
  monodromy_inducedBase _ _ (D.isQuotientCoveringMap_sectionProj Γ) γ c hc u hu

variable [IsCancelSMul H W]

omit [Finite G] [T2Space B] in
/-- The induced section is a manifold. -/
theorem isManifold_inducedSection :
    letI := D.sectionChartedSpace Γ
    IsManifold (𝓡 3) ∞ (InducedQuotient ι (D.Section Γ)) := by
  let := D.sectionChartedSpace Γ
  have : IsManifold (𝓡 3) ∞ (D.Section Γ) := (D.heightShift Γ).isManifold
  exact isManifold_inducedQuotient_of_model (D.contMDiff_smul_section Γ)

omit [Finite G] [T2Space B] in
/-- The group acts smoothly on the induced section. -/
theorem contMDiff_smul_inducedSection (a : G) :
    letI := D.sectionChartedSpace Γ
    ContMDiff (𝓡 3) (𝓡 3) ∞
      (a • · : InducedQuotient ι (D.Section Γ) → InducedQuotient ι (D.Section Γ)) := by
  let := D.sectionChartedSpace Γ
  have : IsManifold (𝓡 3) ∞ (D.Section Γ) := (D.heightShift Γ).isManifold
  have := D.isManifold_inducedSection ι Γ
  exact contMDiff_smul_inducedQuotient_of_model (D.contMDiff_smul_section Γ) a

variable [LocallyCompactSpace W] [IsManifold (𝓡 4) ∞ (InducedQuotient ι W)]

omit [Finite G] [T2Space B] [IsManifold (𝓡 4) ∞ (InducedQuotient ι W)] in
/-- The induced end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inducedEnd :
    letI := D.sectionChartedSpace Γ
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (D.inducedEnd ι Γ) := by
  let := D.sectionChartedSpace Γ
  have : IsManifold (𝓡 3) ∞ (D.Section Γ) := (D.heightShift Γ).isManifold
  rintro ⟨e, t⟩
  obtain ⟨g, y, rfl⟩ := exists_inducedClass_eq e
  refine isLocalDiffeomorphAt_of_comp_right
    (j := fun p : D.Section Γ × ℝ => (inducedClass ι g p.1, p.2)) (w := (y, t))
    ((isLocalDiffeomorph_inducedClass (D.contMDiff_smul_section Γ) g y).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)) ?_
  exact IsLocalDiffeomorphAt.comp (𝓡 4) (InducedQuotient ι W)
    (D.isLocalDiffeomorph_endEmbedding Γ (y, t))
    (isLocalDiffeomorph_inducedClass Γ.contMDiff_smul g (D.endEmbedding Γ (y, t)))

omit [Finite G] [T2Space B] [IsManifold (𝓡 4) ∞ (InducedQuotient ι W)] in
/-- The induced end is openly embedded. -/
theorem isOpenEmbedding_inducedEnd : IsOpenEmbedding (D.inducedEnd ι Γ) := by
  let := D.sectionChartedSpace Γ
  refine (D.isLocalDiffeomorph_inducedEnd ι Γ).isLocalHomeomorph.isOpenEmbedding_of_injective ?_
  rintro ⟨e, t⟩ ⟨e', t'⟩ he
  obtain ⟨g, y, rfl⟩ := exists_inducedClass_eq e
  obtain ⟨g', y', rfl⟩ := exists_inducedClass_eq e'
  rw [D.inducedEnd_class, D.inducedEnd_class] at he
  obtain ⟨h, h1, h2⟩ := inducedClass_eq_iff.1 he
  rw [← D.endEmbedding_smul] at h2
  obtain ⟨h3, rfl⟩ := Prod.ext_iff.1 ((D.isOpenEmbedding_endEmbedding Γ).injective h2)
  exact Prod.ext (inducedClass_eq_iff.2 ⟨h, h1, h3⟩) rfl

omit [T2Space B] in
/-- **The induced gadget is a free manifold with legs and an end**, in which every copy of the
gadget keeps its orientation. -/
theorem exists_endedManifold_induced
    (hball : ∀ i, ∀ v ∈ D.legSet i, 1 ≤ ‖v‖)
    (hrest : ∀ t δ : ℝ, 0 < δ → δ ≤ 1 → IsCompact (D.endEmbedding Γ '' (univ ×ˢ Ioi t) ∪
      ⋃ i, ⋃ h : H, (fun v => Γ.leg i (inducedClass (L i).char h v)) ''
        {v : (L i).Plane | ‖(v : EuclideanSpace ℝ (Fin 4))‖ < δ})ᶜ) :
    letI := D.sectionChartedSpace Γ
    ∃ M : EndedManifold (fun i => (L i).along ι) (InducedQuotient ι (D.Section Γ))
        (InducedQuotient ι W),
      M.leg = Γ.inducedLeg ι ∧ M.endMap = D.inducedEnd ι Γ ∧
        ∀ g : G, Γ.orientation.Preserves M.orientation (inducedClass ι g) := by
  let := D.sectionChartedSpace Γ
  obtain ⟨O, hO, hOa⟩ := exists_orientation_inducedQuotient (ι := ι) Γ.contMDiff_smul
    Γ.orientation Γ.preserves_smul
  have hd : ∀ g, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞
      (inducedClass ι g : W → InducedQuotient ι W) :=
    isLocalDiffeomorph_inducedClass Γ.contMDiff_smul
  have hleg : ∀ i g, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞
      (Γ.inducedLeg ι i ∘ inducedClass ((L i).along ι).char g) := fun i g v =>
    IsLocalDiffeomorphAt.comp (𝓡 4) (InducedQuotient ι W) (Γ.isLocalDiffeomorph_leg i 1 v)
      (hd g _)
  have hlegOpen : ∀ i, IsOpenEmbedding (Γ.inducedLeg ι i) := fun i => by
    have hloc : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (Γ.inducedLeg ι i) := fun x => by
      obtain ⟨g, v, rfl⟩ := exists_inducedClass_eq x
      exact isLocalDiffeomorphAt_of_comp_right
        (isLocalDiffeomorph_inducedClass ((L i).along ι).contMDiff_smul g v) (hleg i g v)
    refine hloc.isLocalHomeomorph.isOpenEmbedding_of_injective
      (injective_inducedMap _ _ _ fun c v v' e => ?_)
    rw [← Γ.leg_smul, smul_inducedClass, mul_one] at e
    obtain ⟨k, hk, hk'⟩ := inducedClass_eq_iff.1 ((Γ.isOpenEmbedding_leg i).injective e)
    exact ⟨k, (mul_inv_eq_one.1 hk).symm, hk'⟩
  have hopen : ∀ t δ : ℝ, IsOpen (D.inducedEnd ι Γ '' (univ ×ˢ Ioi t) ∪
      ⋃ (i : Fin 3) (_ : ((L i).along ι).order ≠ 1) (g : G),
        (fun v => Γ.inducedLeg ι i (inducedClass ((L i).along ι).char g v)) ''
          {v : (L i).Plane | ‖(v : EuclideanSpace ℝ (Fin 4))‖ < δ}) := fun t δ =>
    ((D.isOpenEmbedding_inducedEnd ι Γ).isOpenMap _ (isOpen_univ.prod isOpen_Ioi)).union
      (isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_iUnion fun g =>
        (hleg i g).isLocalHomeomorph.isOpenMap _
          (isOpen_lt continuous_subtype_val.norm continuous_const))
  refine ⟨{
    free := fun a x e => eq_one_of_smul_inducedQuotient e
    contMDiff_smul := contMDiff_smul_inducedQuotient Γ.contMDiff_smul
    orientation := O
    preserves_smul := hOa
    leg := Γ.inducedLeg ι
    isOpenEmbedding_leg := hlegOpen
    isLocalDiffeomorph_leg := hleg
    leg_smul := fun i g q => inducedMap_smul _ _ _ g q
    disjoint_leg := fun i j hij => disjoint_left.2 ?_
    preserves_leg := fun i g v => (hO g _).comp (Γ.preserves_leg i 1 v)
      ((hd g).contMDiff.mdifferentiableAt (by simp))
      ((Γ.isLocalDiffeomorph_leg i 1).contMDiff.mdifferentiableAt (by simp))
    isClosed_tail_tip := fun i hN {ρ} hρ hρ1 t => ?_
    endMap := D.inducedEnd ι Γ
    isOpenEmbedding_endMap := D.isOpenEmbedding_inducedEnd ι Γ
    isLocalDiffeomorph_endMap := D.isLocalDiffeomorph_inducedEnd ι Γ
    endMap_smul := fun g e t => inducedMap_smul _ _ _ g e
    endMap_ne_leg := fun p i g v hv e => ?_
    isClosed_tail := fun t => ?_
    isCompact_rest := fun t δ hδ hδ1 => ?_ }, rfl, rfl, hO⟩
  · rintro _ ⟨q, rfl⟩ ⟨q', e⟩
    obtain ⟨g, v, rfl⟩ := exists_inducedClass_eq q
    obtain ⟨g', v', rfl⟩ := exists_inducedClass_eq q'
    obtain ⟨h, -, h2⟩ := inducedClass_eq_iff.1 (e :
      inducedClass ι g' (Γ.leg j (inducedClass (L j).char 1 v')) =
        inducedClass ι g (Γ.leg i (inducedClass (L i).char 1 v)))
    rw [← Γ.leg_smul] at h2
    exact disjoint_left.1 (Γ.disjoint_leg i j hij) ⟨_, rfl⟩ ⟨_, h2.symm⟩
  · have hreg : ∀ v : EuclideanSpace ℝ (Fin 4), ‖v‖ ≤ ρ → v ∉ Leg.region := fun v hv hr => by
      linarith [Leg.mem_region.1 hr, Leg.norm_fst_le v]
    have hset : (fun p => Γ.inducedLeg ι i (((L i).along ι).tipCylinder hρ p)) '' (univ ×ˢ Ici t) =
        inducedImage ι ((Γ.leg i ∘ (L i).tipCylinder hρ) '' (univ ×ˢ Ici t)) := by
      ext x
      constructor
      · rintro ⟨⟨l, s⟩, ⟨-, hs⟩, rfl⟩
        obtain ⟨g, u, rfl⟩ := exists_inducedClass_eq l
        exact mem_iUnion.2 ⟨g, _, ⟨(inducedClass (L i).char 1 u, s), ⟨trivial, hs⟩, rfl⟩, rfl⟩
      · intro hx
        obtain ⟨g, _, ⟨⟨l, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨h, u, rfl⟩ := exists_inducedClass_eq l
        exact ⟨(inducedClass ((L i).along ι).char (g * ι h) u, s), ⟨trivial, hs⟩,
          (Γ.inducedClass_leg ι i g h _).symm⟩
    rw [hset]
    refine isClosed_inducedImage ?_ (Γ.isClosed_tail_tip hρ i hN hreg t)
    rintro h _ ⟨⟨l, s⟩, hs, rfl⟩
    exact ⟨(h • l, s), ⟨trivial, hs.2⟩, by
      simp only [comp_apply, Leg.tipCylinder_smul, Γ.leg_smul]⟩
  · obtain ⟨e', s⟩ := p
    obtain ⟨g', y, rfl⟩ := exists_inducedClass_eq e'
    obtain ⟨h, -, h2⟩ := inducedClass_eq_iff.1 (e :
      inducedClass ι g' (D.endEmbedding Γ (y, s)) =
        inducedClass ι g (Γ.leg i (inducedClass (L i).char 1 v)))
    rw [← Γ.leg_smul, smul_inducedClass] at h2
    have h3 : Γ.leg i (inducedClass (L i).char (h * 1) v) = D.endEmbedding Γ (y, s) := h2
    have hov := D.isOver_endEmbedding Γ (y, s)
    rw [← h3] at hov
    obtain ⟨hmem, -⟩ := exists_legValue_of_isOver hov
    exact absurd (hball i _ hmem) (not_le.2 hv)
  · rw [D.image_inducedEnd]
    refine isClosed_inducedImage ?_ (D.isClosed_image_Ici Γ t)
    rintro h _ ⟨⟨y, s⟩, hs, rfl⟩
    exact ⟨(h • y, s), ⟨trivial, hs.2⟩, D.endEmbedding_smul Γ h y s⟩
  · let Q := (D.endEmbedding Γ '' (univ ×ˢ Ioi t) ∪
      ⋃ i, ⋃ h : H, (fun v => Γ.leg i (inducedClass (L i).char h v)) ''
        {v : (L i).Plane | ‖(v : EuclideanSpace ℝ (Fin 4))‖ < δ})ᶜ ∪
      ⋃ (i : Fin 3) (_ : (L i).order = 1) (h : H),
        (fun v => Γ.leg i (inducedClass (L i).char h v)) ''
          {v : (L i).Plane | ‖(v : EuclideanSpace ℝ (Fin 4))‖ ≤ δ}
    have hQ : IsCompact Q := (hrest t δ hδ hδ1).union <| isCompact_iUnion fun i =>
      isCompact_iUnion fun hN => isCompact_iUnion fun h => by
        refine IsCompact.image ?_ (Γ.isLocalDiffeomorph_leg i h).isLocalHomeomorph.continuous
        refine IsInducing.subtypeVal.isCompact_iff.2 ?_
        have himg : Subtype.val ''
            {v : (L i).Plane | ‖(v : EuclideanSpace ℝ (Fin 4))‖ ≤ δ} = Metric.closedBall 0 δ := by
          ext v
          rw [mem_closedBall_zero_iff]
          exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hv => ⟨⟨v, Or.inr hN⟩, hv, rfl⟩⟩
        exact himg.symm ▸ isCompact_closedBall _ _
    refine (isCompact_inducedImage (ι := ι) hQ).of_isClosed_subset (hopen t δ).isClosed_compl
      fun x hx => ?_
    obtain ⟨g, w, rfl⟩ := exists_inducedClass_eq x
    rw [mem_compl_iff, mem_union, not_or, D.image_inducedEnd] at hx
    refine mem_iUnion.2 ⟨g, w, ?_, rfl⟩
    by_cases hw : w ∈ D.endEmbedding Γ '' (univ ×ˢ Ioi t) ∪
        ⋃ i, ⋃ h : H, (fun v => Γ.leg i (inducedClass (L i).char h v)) ''
          {v : (L i).Plane | ‖(v : EuclideanSpace ℝ (Fin 4))‖ < δ}
    · rcases hw with hw | hw
      · exact (hx.1 (mem_iUnion.2 ⟨g, w, hw, rfl⟩)).elim
      · obtain ⟨i, hw⟩ := mem_iUnion.1 hw
        obtain ⟨h, v, hv, rfl⟩ := mem_iUnion.1 hw
        by_cases hN : (L i).order = 1
        · exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hN, mem_iUnion.2
            ⟨h, v, (show ‖(v : EuclideanSpace ℝ (Fin 4))‖ < δ from hv).le, rfl⟩⟩⟩)
        · exact (hx.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hN, mem_iUnion.2
            ⟨g * ι h, v, hv, (Γ.inducedClass_leg ι i g h v).symm⟩⟩⟩)).elim
    · exact Or.inl hw

end EndMaps

end CassonGordon

end
