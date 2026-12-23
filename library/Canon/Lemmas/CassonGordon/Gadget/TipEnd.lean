/-
The ends of a gadget at the tips of its legs.
-/
import Canon.Lemmas.CassonGordon.Gadget.End.Basic
import Canon.Lemmas.CassonGordon.Model.PolarBall

/-!
# The tips of the legs

Near the origin a leg of order at least two is the cylinder over the space induced from the
rotated sphere, with the origin at plus infinity.  If the ball avoids the regions its tails are
closed in a gadget and the tips of different legs are disjoint.

## Main definitions and results

* `CassonGordon.Leg.tipCylinder`, `CassonGordon.Leg.image_tipCylinder_Ioi`.
* `CassonGordon.Gadget.isClosed_tail_tip`.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {G : Type} [CommGroup G]

namespace Leg

variable (L : Leg G) {ρ : ℝ} (hρ : 0 < ρ)

/-- The point near the origin with given direction and time. -/
def tipPoint : C(RotSphere L.rot × ℝ, L.Plane) :=
  ⟨fun p => ⟨(polarBall hρ (p.1, -p.2) : EuclideanSpace ℝ (Fin 4)),
      Or.inl (mem_puncturedBall.1 (polarBall hρ (p.1, -p.2)).2).2⟩,
    (continuous_subtype_val.comp ((polarBall hρ).continuous.comp
      (continuous_fst.prodMk continuous_snd.neg))).subtype_mk _⟩

/-- Its coordinates. -/
theorem coe_tipPoint (p : RotSphere L.rot × ℝ) :
    (L.tipPoint hρ p : EuclideanSpace ℝ (Fin 4)) = polarBall hρ (p.1, -p.2) := rfl

/-- It is openly embedded. -/
theorem isOpenEmbedding_tipPoint : IsOpenEmbedding (L.tipPoint hρ) :=
  IsOpenEmbedding.of_comp _ L.points.isOpen.isOpenEmbedding_subtypeVal
    ((puncturedBall ρ).isOpen.isOpenEmbedding_subtypeVal.comp
      ((polarBall hρ).isOpenEmbedding.comp
        ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding))

/-- It is equivariant. -/
theorem tipPoint_smul (h : Multiplicative (ZMod L.order)) (u : RotSphere L.rot) (t : ℝ) :
    L.tipPoint hρ (h • u, t) = h • L.tipPoint hρ (u, t) :=
  Subtype.ext (polarBall_smul hρ h u (-t))

/-- The cylinder at the tip. -/
def tipCylinder (p : InducedQuotient L.char (RotSphere L.rot) × ℝ) : L.Space :=
  Quotient.lift (fun z => inducedClass L.char (Induced.index z)
    (L.tipPoint hρ (Induced.proj z, p.2))) (fun z z' hz => by
    obtain ⟨h, rfl⟩ : ∃ h : Multiplicative (ZMod L.order), h • z' = z := hz
    refine inducedClass_eq_iff.2 ⟨h, rfl, ?_⟩
    exact (L.tipPoint_smul hρ h _ _).symm) p.1

/-- The cylinder on a class. -/
theorem tipCylinder_class (g : G) (u : RotSphere L.rot) (t : ℝ) :
    L.tipCylinder hρ (inducedClass L.char g u, t) =
      inducedClass L.char g (L.tipPoint hρ (u, t)) := rfl

/-- The cylinder is equivariant. -/
theorem tipCylinder_smul (a : G) (l : InducedQuotient L.char (RotSphere L.rot)) (t : ℝ) :
    L.tipCylinder hρ (a • l, t) = a • L.tipCylinder hρ (l, t) := by
  obtain ⟨g, u, rfl⟩ := exists_inducedClass_eq l
  rfl

/-- The cylinder is openly embedded. -/
theorem isOpenEmbedding_tipCylinder : IsOpenEmbedding (L.tipCylinder hρ) := by
  let q := inducedProj L.char (Y := RotSphere L.rot)
  have hq : IsOpenQuotientMap (Prod.map q id :
      Induced L.char (RotSphere L.rot) × ℝ → _ × ℝ) :=
    MulAction.isOpenQuotientMap_quotientMk.prodMap IsOpenQuotientMap.id
  have hsheet : ∀ g : G, IsOpenEmbedding (Prod.map (Induced.mk L.char g) id :
      RotSphere L.rot × ℝ → Induced L.char (RotSphere L.rot) × ℝ) :=
    fun g => (Induced.isOpenEmbedding_mk g).prodMap IsOpenEmbedding.id
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ fun S hS => ?_
  · refine hq.isQuotientMap.continuous_iff.2 (continuous_iff_continuousAt.2 fun ⟨z, t⟩ => ?_)
    refine ((hsheet (Induced.index z)).continuousAt_iff
      (x := ((Induced.proj z, t) : RotSphere L.rot × ℝ))).1 ?_
    exact ((inducedClass L.char (Induced.index z)).continuous.comp
      (L.tipPoint hρ).continuous).continuousAt
  · rintro ⟨l, t⟩ ⟨l', t'⟩ e
    obtain ⟨g, u, rfl⟩ := exists_inducedClass_eq l
    obtain ⟨g', u', rfl⟩ := exists_inducedClass_eq l'
    rw [tipCylinder_class, tipCylinder_class] at e
    obtain ⟨h, h1, h2⟩ := inducedClass_eq_iff.1 e
    rw [← L.tipPoint_smul hρ h] at h2
    obtain ⟨h3, rfl⟩ := Prod.ext_iff.1 ((L.isOpenEmbedding_tipPoint hρ).injective h2)
    exact Prod.ext (inducedClass_eq_iff.2 ⟨h, h1, h3⟩) rfl
  · have himg : L.tipCylinder hρ '' S = inducedProj L.char '' ⋃ g : G, Induced.mk L.char g ''
        (L.tipPoint hρ '' (Prod.map (inducedClass L.char g) id ⁻¹' S)) := by
      ext y
      constructor
      · rintro ⟨⟨l, t⟩, hp, rfl⟩
        obtain ⟨g, u, rfl⟩ := exists_inducedClass_eq l
        exact ⟨_, mem_iUnion.2 ⟨g, _, ⟨(u, t), hp, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, hz, rfl⟩
        obtain ⟨g, _, ⟨⟨u, t⟩, hp, rfl⟩, rfl⟩ := mem_iUnion.1 hz
        exact ⟨_, hp, rfl⟩
    rw [himg]
    exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ (isOpen_iUnion fun g =>
      (Induced.isOpenEmbedding_mk g).isOpenMap _ ((L.isOpenEmbedding_tipPoint hρ).isOpenMap _
        (hS.preimage ((inducedClass L.char g).continuous.prodMap continuous_id))))

/-- The cylinder at times in a set: the classes of the points of the radii at these times. -/
theorem image_tipCylinder (s : Set ℝ) :
    L.tipCylinder hρ '' (univ ×ˢ s) = ⋃ g : G, inducedClass L.char g ''
      {v : L.Plane | ∃ t ∈ s, ‖(v : EuclideanSpace ℝ (Fin 4))‖ = radiusAt ρ (-t)} := by
  ext q
  constructor
  · rintro ⟨⟨l, t⟩, ⟨-, ht⟩, rfl⟩
    obtain ⟨g, u, rfl⟩ := exists_inducedClass_eq l
    exact mem_iUnion.2 ⟨g, L.tipPoint hρ (u, t), ⟨t, ht, norm_polarBall hρ (u, -t)⟩,
      (L.tipCylinder_class hρ g u t).symm⟩
  · intro hq
    obtain ⟨g, v, ⟨t, ht, hv⟩, rfl⟩ := mem_iUnion.1 hq
    have h := radiusAt_mem_Ioo hρ (-t)
    have hvm : (v : EuclideanSpace ℝ (Fin 4)) ∈ puncturedBall ρ :=
      mem_puncturedBall.2 ⟨hv.trans_lt h.2, norm_pos_iff.1 (hv ▸ h.1)⟩
    obtain ⟨⟨u, t'⟩, he⟩ := (polarBall (R := L.rot) hρ).surjective ⟨_, hvm⟩
    obtain rfl : t' = -t := (strictMono_radiusAt hρ).injective <| by
      rw [← hv, ← norm_polarBall hρ (u, t'), he]
    refine ⟨(inducedClass L.char g u, t), ⟨trivial, ht⟩, ?_⟩
    rw [tipCylinder_class]
    refine congrArg (inducedClass L.char g) (Subtype.ext ?_)
    rw [coe_tipPoint, he]

include hρ in
/-- A point of a leg of order at least two of norm below `ρ` has a radius at a time. -/
theorem exists_radiusAt_eq (hN : L.order ≠ 1) (v : L.Plane)
    (hv : ‖(v : EuclideanSpace ℝ (Fin 4))‖ < ρ) :
    ∃ t, ‖(v : EuclideanSpace ℝ (Fin 4))‖ = radiusAt ρ (-t) := by
  obtain ⟨⟨u, t⟩, he⟩ := (polarBall (R := L.rot) hρ).surjective
    ⟨_, mem_puncturedBall.2 ⟨hv, v.2.resolve_right hN⟩⟩
  exact ⟨-t, by rw [neg_neg, ← norm_polarBall hρ (u, t), he]⟩

/-- The open tails: open balls without the origin. -/
theorem image_tipCylinder_Ioi (hN : L.order ≠ 1) (T : ℝ) :
    L.tipCylinder hρ '' (univ ×ˢ Ioi T) = ⋃ g : G, inducedClass L.char g ''
      {v : L.Plane | ‖(v : EuclideanSpace ℝ (Fin 4))‖ < radiusAt ρ (-T)} := by
  rw [image_tipCylinder]
  refine iUnion_congr fun g => congrArg _ (ext fun v => ⟨?_, fun hv => ?_⟩)
  · rintro ⟨t, ht, hv⟩
    exact hv.trans_lt (strictMono_radiusAt hρ (neg_lt_neg ht))
  · obtain ⟨t, ht⟩ := L.exists_radiusAt_eq hρ hN v
      (lt_trans hv (radiusAt_mem_Ioo hρ (-T)).2)
    refine ⟨t, neg_lt_neg_iff.1 ((strictMono_radiusAt hρ).lt_iff_lt.1 ?_), ht⟩
    rw [← ht]
    exact hv

/-- The closed tails: closed balls without the origin. -/
theorem image_tipCylinder_Ici (hN : L.order ≠ 1) (T : ℝ) :
    L.tipCylinder hρ '' (univ ×ˢ Ici T) = ⋃ g : G, inducedClass L.char g ''
      {v : L.Plane | ‖(v : EuclideanSpace ℝ (Fin 4))‖ ≤ radiusAt ρ (-T)} := by
  rw [image_tipCylinder]
  refine iUnion_congr fun g => congrArg _ (ext fun v => ⟨?_, fun hv => ?_⟩)
  · rintro ⟨t, ht, hv⟩
    exact hv.trans_le ((strictMono_radiusAt hρ).monotone (neg_le_neg ht))
  · obtain ⟨t, ht⟩ := L.exists_radiusAt_eq hρ hN v
      (lt_of_le_of_lt hv (radiusAt_mem_Ioo hρ (-T)).2)
    refine ⟨t, neg_le_neg_iff.1 ((strictMono_radiusAt hρ).le_iff_le.1 ?_), ht⟩
    rw [← ht]
    exact hv

end Leg

namespace Gadget

variable {L : Fin 3 → Leg G} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction G C]
  {K : Centre L C} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [MulAction G W] (Γ : Gadget K W) {ρ : ℝ} (hρ : 0 < ρ)

/-- **The tails at the tips are closed**, when the ball avoids the region. -/
theorem isClosed_tail_tip (i : Fin 3) (hN : (L i).order ≠ 1)
    (hreg : ∀ v : EuclideanSpace ℝ (Fin 4), ‖v‖ ≤ ρ → v ∉ Leg.region) (t : ℝ) :
    IsClosed ((Γ.leg i ∘ (L i).tipCylinder hρ) '' (univ ×ˢ Ici t)) := by
  rw [image_comp, (L i).image_tipCylinder_Ici hρ hN, image_iUnion]
  refine ⟨EndMaps.isOpen_of_preimages (Γ := Γ) ?_ fun j g => ?_⟩
  · convert isOpen_univ using 1
    refine eq_univ_of_forall fun x hx => ?_
    obtain ⟨g, _, ⟨v, hv, rfl⟩, e⟩ := mem_iUnion.1 hx
    exact hreg v (le_trans hv (radiusAt_mem_Ioo hρ (-t)).2.le)
      ((Γ.leg_eq_centre_iff i g v x).1 e).1
  · rcases eq_or_ne j i with rfl | hij
    · refine (?_ : IsClosed {v : (L j).Plane | Γ.leg j (inducedClass (L j).char g v) ∈
        ⋃ g : G, Γ.leg j '' (inducedClass (L j).char g ''
          {v : (L j).Plane | ‖(v : EuclideanSpace ℝ (Fin 4))‖ ≤ radiusAt ρ (-t)})}).isOpen_compl
      convert isClosed_le continuous_subtype_val.norm (continuous_const (y := radiusAt ρ (-t)))
      rename_i v
      refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨g, _, ⟨v, h, rfl⟩, rfl⟩⟩
      obtain ⟨g', _, ⟨w, hw, rfl⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨h, -, h2⟩ := inducedClass_eq_iff.1 ((Γ.isOpenEmbedding_leg j).injective e)
      rw [← h2, mem_ofPred_eq, Leg.coe_smul, LinearIsometryEquiv.norm_map] at hw
      exact hw
    · convert isOpen_univ using 1
      refine eq_univ_of_forall fun v hv => ?_
      obtain ⟨g', _, ⟨w, -, rfl⟩, e⟩ := mem_iUnion.1 hv
      exact disjoint_left.1 (Γ.disjoint_leg j i hij) ⟨_, rfl⟩ ⟨_, e⟩

end Gadget

end CassonGordon

end
