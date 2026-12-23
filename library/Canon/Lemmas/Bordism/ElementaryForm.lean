/-
The form of an elementary model: a cylinder together with one connected piece.
-/
import Canon.Bordism.Elementary
import Canon.Lemmas.Bordism.CircleParam
import Canon.Lemmas.Bordism.CutMorse
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Bordism.TrivialCobordism
import Canon.Lemmas.Bordism.TwoDim

/-!
# The form of an elementary model

A bordism which is the disjoint union of a cylinder and one connected piece `P`, with an adapted
Morse function between the levels `a` and `t`, is an elementary cobordism in the sense of
`BordismB.IsElementaryBetween`: the component of a point of `P` has the form of `P`, and all other
components are cylinders over circles.

## Main results

* `BordismB.hasFormBetween_cylinder_of_isOpenEmbedding`: an openly embedded product `[0, 1] × M₁`
  whose two ends are the two levels consists of cylinders over circles.
* `BordismB.IsMorseOn.isElementaryBetween_sum_relabelIn`: the form of an elementary model.
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- A product `[0, 1] × M₁` which is embedded as an open part of a bordism, with a function whose
extreme levels `a` and `b` cut out the two ends of the product, consists of cylinders over
circles: the component of each of its points has the form of the cylinder over the circle. -/
theorem hasFormBetween_cylinder_of_isOpenEmbedding {W : BordismB M N}
    {M₁ : ClosedOrientedManifold 1} {Θ : Icc (0 : ℝ) 1 × M₁.carrier → W.carrier}
    (hΘ : Topology.IsOpenEmbedding Θ) {f : W.carrier → ℝ} {a b : ℝ} (hf : ∀ x, f x ∈ Icc a b)
    (ha : ∀ q, f (Θ q) = a ↔ (q.1 : ℝ) = 0) (hb : ∀ q, f (Θ q) = b ↔ (q.1 : ℝ) = 1)
    (q : Icc (0 : ℝ) 1 × M₁.carrier) : HasFormBetween W f a b (Θ q) (cylinder circle) := by
  obtain ⟨φ, hφ⟩ := ClosedOrientedManifold.exists_isParam M₁ (ConnectedComponents.mk q.2)
  have hI : ConnectedSpace (Icc (0 : ℝ) 1) := inferInstanceAs (ConnectedSpace unitInterval)
  have hC : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Icc (0 : ℝ) 1 × circle.carrier → W.carrier,
      ∀ z, Ψ z = Θ (z.1, φ z.2) := ⟨_, fun _ => rfl⟩
  have hΨc : Continuous Ψ := by
    have : Ψ = fun z => Θ (z.1, φ z.2) := funext hΨ
    rw [this]
    exact hΘ.continuous.comp (continuous_fst.prodMk (φ.continuous.comp continuous_snd))
  have hΨi : Injective Ψ := by
    intro z z' h
    rw [hΨ, hΨ] at h
    have h2 := hΘ.injective h
    exact Prod.ext (Prod.ext_iff.1 h2).1 (hφ.injective (Prod.ext_iff.1 h2).2)
  have hemb := hΨc.isClosedEmbedding hΨi
  have hrange : range Ψ =
      Θ '' (univ ×ˢ (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk q.2})) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z.1, φ z.2), ⟨mem_univ _, (hφ.eq_mk z.2).symm⟩, (hΨ z).symm⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      have hp' : p.2 ∈ range φ := by rw [hφ.range_eq]; exact hp
      obtain ⟨z, hz⟩ := hp'
      exact ⟨(p.1, z), by rw [hΨ]; exact congrArg Θ (Prod.ext rfl hz)⟩
  have hq : Θ q ∈ range Ψ := by
    rw [hrange]
    exact ⟨q, ⟨mem_univ _, rfl⟩, rfl⟩
  have hcomp : connectedComponentIn (f ⁻¹' Icc a b) (Θ q) = range Ψ := by
    have huniv : f ⁻¹' Icc a b = univ := eq_univ_of_forall hf
    rw [huniv, connectedComponentIn_univ]
    refine Subset.antisymm (IsClopen.connectedComponent_subset ⟨hemb.isClosed_range, ?_⟩ hq)
      ((isPreconnected_range hΨc).subset_connectedComponent hq)
    rw [hrange, connectedComponents_preimage_singleton]
    exact hΘ.isOpenMap _ (isOpen_univ.prod isOpen_connectedComponent)
  obtain ⟨e, he⟩ : ∃ e : connectedComponentIn (f ⁻¹' Icc a b) (Θ q) ≃ₜ (cylinder circle).carrier,
      ∀ w, (e.symm w : W.carrier) = Ψ (cylinderDiffeomorph circle w) :=
    ⟨(Homeomorph.setCongr hcomp).trans (hemb.isEmbedding.toHomeomorph.symm.trans
      (cylinderDiffeomorph circle).symm.toHomeomorph), fun w => rfl⟩
  refine ⟨e, ?_, ?_⟩
  · rw [image_inCollar_cylinder_eq, e.image_eq_preimage_symm]
    ext w
    show f (e.symm w) = a ↔ _
    rw [he, hΨ, ha]
    rfl
  · rw [image_outCollar_cylinder_eq, e.image_eq_preimage_symm]
    ext w
    show f (e.symm w) = b ↔ _
    rw [he, hΨ, hb]
    rfl

/-- A point of the first summand lies in a union of images of the two inclusions if and only
if it lies in the first set. -/
theorem inl_mem_image_union_image {X Y : Type*} {A : Set X} {B : Set Y} {x : X} :
    (Sum.inl x : X ⊕ Y) ∈ Sum.inl '' A ∪ Sum.inr '' B ↔ x ∈ A := by
  constructor
  · rintro (⟨x', hx', h⟩ | ⟨y, -, h⟩)
    · exact Sum.inl_injective h ▸ hx'
    · cases h
  · exact fun h => Or.inl ⟨x, h, rfl⟩

/-- A point of the second summand lies in a union of images of the two inclusions if and only
if it lies in the second set. -/
theorem inr_mem_image_union_image {X Y : Type*} {A : Set X} {B : Set Y} {y : Y} :
    (Sum.inr y : X ⊕ Y) ∈ Sum.inl '' A ∪ Sum.inr '' B ↔ y ∈ B := by
  constructor
  · rintro (⟨x, -, h⟩ | ⟨y', hy', h⟩)
    · cases h
    · exact Sum.inr_injective h ▸ hy'
  · exact fun h => Or.inr ⟨y, h, rfl⟩

/-- In a disjoint union with a connected second summand, the component of a point of the second
summand in the whole space is the second summand. -/
theorem connectedComponentIn_univ_inr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace Y] (y : Y) :
    connectedComponentIn (univ : Set (X ⊕ Y)) (Sum.inr y) = range Sum.inr := by
  rw [connectedComponentIn_univ, connectedComponent_inr_eq_image,
    PreconnectedSpace.connectedComponent_eq_univ, image_univ]

/-- **The form of an elementary model.**  Let `P` be a connected bordism and let `F` be an
adapted Morse function with values in `[a, t]` on the disjoint union of a cylinder and `P`, with
the incoming end relabelled.  Then this bordism is an elementary cobordism between the levels `a`
and `t`: the component of any point of `P` has the form of `P`, and all other components are
cylinders over circles. -/
theorem IsMorseOn.isElementaryBetween_sum_relabelIn {M M₁ S L₀ : ClosedOrientedManifold 1}
    (P : BordismB S L₀) [ConnectedSpace P.carrier]
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (M₁.sum S).carrier)
    (hφ : M.orientation.Preserves (M₁.sum S).orientation φ)
    {F : (((cylinder M₁).sum P).relabelIn φ hφ).carrier → ℝ} {a t : ℝ}
    (hF : IsMorseOn (((cylinder M₁).sum P).relabelIn φ hφ) F a t) (pP : P.carrier) :
    IsElementaryBetween (((cylinder M₁).sum P).relabelIn φ hφ) F a t (Sum.inr pP) P := by
  have hin : (((cylinder M₁).sum P).relabelIn φ hφ).inCollar '' {p | p.1.1 0 = 0} =
      Sum.inl '' ((cylinder M₁).inCollar '' {p | p.1.1 0 = 0}) ∪
        Sum.inr '' (P.inCollar '' {p | p.1.1 0 = 0}) := by
    rw [relabelIn_image_inCollar]
    exact Manifold.image_sumCollar _ _ {s : EuclideanHalfSpace 1 | s.1 0 = 0}
  have hout : (((cylinder M₁).sum P).relabelIn φ hφ).outCollar '' {p | p.1.1 0 = 0} =
      Sum.inl '' ((cylinder M₁).outCollar '' {p | p.1.1 0 = 0}) ∪
        Sum.inr '' (P.outCollar '' {p | p.1.1 0 = 0}) :=
    Manifold.image_sumCollar _ _ {s : EuclideanHalfSpace 1 | s.1 0 = 0}
  have hFa : ∀ x, F x = a ↔
      x ∈ (((cylinder M₁).sum P).relabelIn φ hφ).inCollar '' {p | p.1.1 0 = 0} := fun x =>
    ⟨fun h => hF.mem_image_inCollar_of_apply_eq h, by
      rintro ⟨p, hp, rfl⟩
      exact hF.apply_inCollar_of_eq_zero hp⟩
  have hFt : ∀ x, F x = t ↔
      x ∈ (((cylinder M₁).sum P).relabelIn φ hφ).outCollar '' {p | p.1.1 0 = 0} := fun x =>
    ⟨fun h => hF.mem_image_outCollar_of_apply_eq h, by
      rintro ⟨p, hp, rfl⟩
      exact hF.apply_outCollar_of_eq_zero hp⟩
  have hFal : ∀ c : (cylinder M₁).carrier, F (Sum.inl c) = a ↔
      c ∈ (cylinder M₁).inCollar '' {p | p.1.1 0 = 0} := fun c => by
    refine (hFa _).trans ?_
    rw [hin]
    exact inl_mem_image_union_image
  have hFar : ∀ w : P.carrier, F (Sum.inr w) = a ↔ w ∈ P.inCollar '' {p | p.1.1 0 = 0} :=
    fun w => by
      refine (hFa _).trans ?_
      rw [hin]
      exact inr_mem_image_union_image
  have hFtl : ∀ c : (cylinder M₁).carrier, F (Sum.inl c) = t ↔
      c ∈ (cylinder M₁).outCollar '' {p | p.1.1 0 = 0} := fun c => by
    refine (hFt _).trans ?_
    rw [hout]
    exact inl_mem_image_union_image
  have hFtr : ∀ w : P.carrier, F (Sum.inr w) = t ↔ w ∈ P.outCollar '' {p | p.1.1 0 = 0} :=
    fun w => by
      refine (hFt _).trans ?_
      rw [hout]
      exact inr_mem_image_union_image
  have huniv : F ⁻¹' Icc a t = univ := eq_univ_of_forall hF.apply_mem_Icc
  have hcomp : connectedComponentIn (F ⁻¹' Icc a t) (Sum.inr pP) =
      range (Sum.inr : P.carrier → (cylinder M₁).carrier ⊕ P.carrier) := by
    rw [huniv]
    exact connectedComponentIn_univ_inr pP
  refine ⟨hF.apply_mem_Icc _, ?_, ?_⟩
  · obtain ⟨e, he⟩ : ∃ e : connectedComponentIn (F ⁻¹' Icc a t) (Sum.inr pP) ≃ₜ P.carrier,
        ∀ w, ((e.symm w : (((cylinder M₁).sum P).relabelIn φ hφ).carrier)) = Sum.inr w :=
      ⟨(Homeomorph.setCongr hcomp).trans Topology.IsEmbedding.inr.toHomeomorph.symm,
        fun w => rfl⟩
    refine ⟨e, ?_, ?_⟩
    · rw [e.image_eq_preimage_symm]
      ext w
      show F (e.symm w) = a ↔ _
      rw [he]
      exact hFar w
    · rw [e.image_eq_preimage_symm]
      ext w
      show F (e.symm w) = t ↔ _
      rw [he]
      exact hFtr w
  · intro y _ hy
    rw [hcomp] at hy
    obtain ⟨Θ, hΘ⟩ : ∃ Θ : Icc (0 : ℝ) 1 × M₁.carrier →
        (((cylinder M₁).sum P).relabelIn φ hφ).carrier,
        ∀ q, Θ q = Sum.inl ((cylinderDiffeomorph M₁).symm q) := ⟨_, fun _ => rfl⟩
    have hΘe : Topology.IsOpenEmbedding Θ := by
      have : Θ = Sum.inl ∘ (cylinderDiffeomorph M₁).symm := funext hΘ
      rw [this]
      exact Topology.IsOpenEmbedding.inl.comp
        (cylinderDiffeomorph M₁).symm.toHomeomorph.isOpenEmbedding
    rcases y with c | p
    · have hc : Θ (cylinderDiffeomorph M₁ c) = Sum.inl c := by
        rw [hΘ, Diffeomorph.symm_apply_apply]
      rw [← hc]
      refine hasFormBetween_cylinder_of_isOpenEmbedding hΘe hF.apply_mem_Icc (fun q => ?_)
        (fun q => ?_) _
      · rw [hΘ]
        refine (hFal _).trans ?_
        rw [image_inCollar_cylinder_eq, mem_ofPred_eq, Diffeomorph.apply_symm_apply]
      · rw [hΘ]
        refine (hFtl _).trans ?_
        rw [image_outCollar_cylinder_eq, mem_ofPred_eq, Diffeomorph.apply_symm_apply]
    · exact absurd (mem_range_self p) hy

end BordismB

