/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Cylinder.IsotopyDiffeo
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.FillingSystem
import Canon.Lemmas.HQFT.StateSum.Cylinder.Compare
import Canon.Lemmas.HQFT.StateSum.Cylinder.Transport
import Canon.Lemmas.HQFT.StateSum.HolonomyTrans

/-!
# Collared maps of cylinders

The collared map of a weighted X-cobordism that is X-homeomorphic to a cylinder with a map of the
same holonomy is the idempotent of a mark, transported to the two ends.  So every cylinder of
weight zero, and the cylinder between two isotopic X-homeomorphisms, has such a map.

## Main statements

* `DefectTQFT.SurgeryHQFT.FillingSystem.collared_of_cylinder`: the map of a cylinder.
* `DefectTQFT.SurgeryHQFT.FillingSystem.collar_comp_transport_of_isotopic`: the map between the
  images of a mark under isotopic X-homeomorphisms.
-/

open scoped Manifold ContDiff TensorProduct
open Set AlgebraicTopology HQFT HQFT.StateSum

universe v w

noncomputable section

namespace DefectTQFT.SurgeryHQFT

namespace FillingSystem

variable {X : Type v} [TopologicalSpace X] {x : X} {K : Type w} [Field K]
  (Z : FillingSystem.{v, w} X x K) {M N L : ExtendedXSurface X x}

/-- Transports compose. -/
theorem transport_comp_transport {f : M.toXManifold.XHomeomorph N.toXManifold}
    {g : N.toXManifold.XHomeomorph L.toXManifold} {h : M.toXManifold.XHomeomorph L.toXManifold}
    {m : Mark x M.toXManifold} {m' : Mark x N.toXManifold} {m'' : Mark x L.toXManifold}
    (hh' : ∀ a, h.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a))
    (i : Mark.Iso f m m') (j : Mark.Iso g m' m'') (l : Mark.Iso h m m'')
    (hf : Z.free ∨ RespectsLagrangian M N f) (hg : Z.free ∨ RespectsLagrangian N L g)
    (hh : Z.free ∨ RespectsLagrangian M L h) :
    (Z.transport j hg).toLinearMap ∘ₗ (Z.transport i hf).toLinearMap =
      (Z.transport l hh).toLinearMap :=
  LinearMap.ext fun y => Z.transport_transport hh' i j l hf hg hh y

/-- An X-cobordism X-homeomorphic to a cylinder with a map of the same holonomy has the
idempotent of a mark as collared map. -/
theorem collared_of_sameHolonomy {W : WeightedXCobordism X x}
    {g : C((weightedCylinder M).toXCobordism.W, X)}
    {g₀ : ∀ p ∈ (weightedCylinder M).toXCobordism.base₀.basepoints,
      g ((weightedCylinder M).toXCobordism.incl₀ p) = x}
    {g₁ : ∀ p ∈ (weightedCylinder M).toXCobordism.base₁.basepoints,
      g ((weightedCylinder M).toXCobordism.incl₁ p) = x}
    (hg : SameHolonomy ((𝓡∂ 3).boundary (weightedCylinder M).toXCobordism.W) g
      (weightedCylinder M).toXCobordism.charMap)
    (e : (withCharMap (weightedCylinder M) g g₀ g₁).toXCobordism.XHomeomorph W.toXCobordism)
    {ψ₀ : M.toXManifold.XHomeomorph W.base₀.toXManifold}
    {ψ₁ : M.toXManifold.XHomeomorph W.base₁.toXManifold}
    (hψ₀ : ∀ p, ψ₀.toDiffeomorph p = e.base₀.toDiffeomorph p)
    (hψ₁ : ∀ p, ψ₁.toDiffeomorph p = e.base₁.toDiffeomorph p)
    (h₀ : Z.free ∨ RespectsLagrangian M W.base₀ ψ₀)
    (h₁ : Z.free ∨ RespectsLagrangian M W.base₁ ψ₁) (hw : Z.free ∨ W.weight = 0)
    {m : Mark x M.toXManifold} {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} (i : Mark.Iso ψ₀ m a) (j : Mark.Iso ψ₁ m b) :
    Z.collared W a b ∘ₗ (Z.transport i h₀).toLinearMap =
      (Z.transport j h₁).toLinearMap ∘ₗ Z.idem M m := by
  obtain ⟨δ, hA, -⟩ := id hg
  let W' := withCharMap (weightedCylinder M) g g₀ g₁
  let c₀ : M.toXManifold.XHomeomorph W'.base₀.toXManifold :=
    { toDiffeomorph := (XManifold.XHomeomorph.refl M.toXManifold).toDiffeomorph
      isPreserving := (XManifold.XHomeomorph.refl M.toXManifold).isPreserving
      image_basepoints := (XManifold.XHomeomorph.refl M.toXManifold).image_basepoints
      charMap_comp := fun p => (hA _
        (M.toXManifold.cylinderCobordism.range_union.subset (Or.inl ⟨p, rfl⟩))).fst.symm }
  let c₁ : M.toXManifold.XHomeomorph W'.base₁.toXManifold :=
    { toDiffeomorph := (XManifold.XHomeomorph.refl M.toXManifold).toDiffeomorph
      isPreserving := (XManifold.XHomeomorph.refl M.toXManifold).isPreserving
      image_basepoints := (XManifold.XHomeomorph.refl M.toXManifold).image_basepoints
      charMap_comp := fun p => (hA _
        (M.toXManifold.cylinderCobordism.range_union.subset (Or.inr ⟨p, rfl⟩))).fst.symm }
  have hc₀ : Z.free ∨ RespectsLagrangian M W'.base₀ c₀ := Or.inr (respectsLagrangian_refl M)
  have hc₁ : Z.free ∨ RespectsLagrangian M W'.base₁ c₁ := Or.inr (respectsLagrangian_refl M)
  let E₀ : W'.base₀.toXManifold.XHomeomorph W.base₀.toXManifold := e.base₀
  have he₀ : Z.free ∨ RespectsLagrangian W'.base₀ W.base₀ E₀ := h₀.imp_right fun h =>
    (congrArg (fun φ : C(_, _) => Submodule.map (singularCohomologyB.map ℝ ℝ 1 φ)
      W.base₀.lagrangian) (ContinuousMap.ext fun p => (hψ₀ p).symm)).trans h
  let E₁ : W'.base₁.toXManifold.XHomeomorph W.base₁.toXManifold := e.base₁
  have he₁ : Z.free ∨ RespectsLagrangian W'.base₁ W.base₁ E₁ := h₁.imp_right fun h =>
    (congrArg (fun φ : C(_, _) => Submodule.map (singularCohomologyB.map ℝ ℝ 1 φ)
      W.base₁.lagrangian) (ContinuousMap.ext fun p => (hψ₁ p).symm)).trans h
  obtain ⟨F⟩ := Z.nonempty_filling (weightedCylinder M) m m
  obtain ⟨F', hF'⟩ := Z.value_holonomy (weightedCylinder M) g g₀ g₁ hg c₀ c₁ (fun _ => rfl)
    (fun _ => rfl) hc₀ hc₁ (Mark.pushIso c₀ m) (Mark.pushIso c₁ m) F
  rw [← Z.collared_eq F, ← Z.collared_eq F'] at hF'
  let i' : Mark.Iso E₀ (Mark.push c₀ m) a :=
    ((Mark.pushIso c₀ m).symm.trans i).ofEq fun p => (hψ₀ p).symm
  let j' : Mark.Iso E₁ (Mark.push c₁ m) b :=
    ((Mark.pushIso c₁ m).symm.trans j).ofEq fun p => (hψ₁ p).symm
  have he := Z.collared_map (W := W') e he₀ he₁ (hw.imp_right Eq.symm) i' j'
  have hi := Z.transport_comp_transport (fun p => hψ₀ p) (Mark.pushIso c₀ m) i' i hc₀ he₀ h₀
  have hj := Z.transport_comp_transport (fun p => hψ₁ p) (Mark.pushIso c₁ m) j' j hc₁ he₁ h₁
  refine LinearMap.ext fun y => ?_
  exact (congrArg (Z.collared W a b) (LinearMap.congr_fun hi y).symm).trans
    ((LinearMap.congr_fun he _).trans
      ((congrArg (Z.transport j' he₁) (DFunLike.congr_fun hF' y)).trans
        ((LinearMap.congr_fun hj _).trans
          (congrArg (Z.transport j h₁) (LinearMap.congr_fun (Z.collar_self M m) y)))))

/-- A cylinder of weight zero has the idempotent of a mark as collared map. -/
theorem collared_of_cylinder {W : WeightedXCobordism X x}
    (C : M.toXManifold.Cylinder W.toXCobordism)
    (h₀ : Z.free ∨ RespectsLagrangian M W.base₀ C.base₀)
    (h₁ : Z.free ∨ RespectsLagrangian M W.base₁ C.base₁) (hw : Z.free ∨ W.weight = 0)
    (m : Mark x M.toXManifold) :
    Z.collared W (Mark.push (N := W.base₀.toXManifold) C.base₀ m)
          (Mark.push (N := W.base₁.toXManifold) C.base₁ m) ∘ₗ
        (Z.transport (Mark.pushIso (N := W.base₀.toXManifold) C.base₀ m) h₀).toLinearMap =
      (Z.transport (Mark.pushIso (N := W.base₁.toXManifold) C.base₁ m) h₁).toLinearMap ∘ₗ
        Z.idem M m := by
  obtain ⟨g, g₀, g₁, e, he₀, he₁, hg⟩ := C.exists_xHomeomorph_cylinderCobordism
  exact Z.collared_of_sameHolonomy (W := W) (g₀ := g₀) (g₁ := g₁) hg.symm e
    (fun p => (he₀ p).symm) (fun p => (he₁ p).symm) h₀ h₁ hw _ _

open Manifold Manifold.ProdOverHalfSpace InstantonFloer in
/-- Between the images of a mark under isotopic X-homeomorphisms the collared map of the cylinder
is the idempotent of the mark. -/
theorem collar_comp_transport_of_isotopic (f g : M.toXManifold.XHomeomorph N.toXManifold)
    (hfg : f.Isotopic g) (hf : Z.free ∨ RespectsLagrangian M N f)
    (hg : Z.free ∨ RespectsLagrangian M N g) (m : Mark x M.toXManifold) :
    Z.collar N (m.push f) (m.push g) ∘ₗ (Z.transport (Mark.pushIso f m) hf).toLinearMap =
      (Z.transport (Mark.pushIso g m) hg).toLinearMap ∘ₗ Z.idem M m := by
  obtain ⟨F, hFc, hF₀, hF₁, hF⟩ := hfg
  let S := N.toXManifold
  let ψ : S.XHomeomorph S := f.symm.trans g
  let T : C(S.M × Icc (0 : ℝ) 1, S.M) :=
    ⟨fun q => F (f.toDiffeomorph.symm q.1, q.2), hFc.comp
      ((f.toDiffeomorph.symm.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have hT : ∀ t, Function.Bijective fun p => T (p, t) := fun t => by
    obtain ⟨h, hh⟩ := hF t
    rw [show (fun p => T (p, t)) = fun p => h.toDiffeomorph (f.toDiffeomorph.symm p) from
      funext fun p => (hh _).symm]
    exact h.toDiffeomorph.bijective.comp f.toDiffeomorph.symm.bijective
  have hT₀ : ∀ p, T (p, ⊥) = p := fun p =>
    (hF₀ _).trans (f.toDiffeomorph.apply_symm_apply p)
  have hT₁ : ∀ p, T (p, ⊤) = ψ.toDiffeomorph p := fun p => hF₁ _
  have hch : ∀ t, ∀ p ∈ S.basepoints, S.charMap (T (p, t)) = x := fun t p hp => by
    obtain ⟨h, hh⟩ := hF t
    refine S.charMap_basepoint _ ?_
    change F _ ∈ _
    rw [← hh, ← h.image_basepoints]
    exact ⟨_, (f.symm.image_basepoints ▸ ⟨p, hp, rfl⟩ :
      f.toDiffeomorph.symm p ∈ M.toXManifold.basepoints), rfl⟩
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦo, hΦT⟩ :=
    exists_diffeomorph_homotopicRel_isotopyTrack T hT hT₀ ψ.toDiffeomorph hT₁
  let c : C(OrientedCylinder.Space 2 S.M, X) := S.cylinderCobordism.charMap
  have hψ : ∀ p, S.charMap (ψ.toDiffeomorph p) = S.charMap p := ψ.charMap_comp
  have hs : SameHolonomy ((𝓡∂ 3).boundary (OrientedCylinder.Space 2 S.M)) c
      (c.comp (isotopyTrack T)) :=
    sameHolonomy_of_cylinder _ (fun p => congrArg S.charMap (hT₀ p))
      (fun p => (congrArg S.charMap (hT₁ p)).trans (hψ p)) hch
  have hr : SameHolonomy ((𝓡∂ 3).boundary (OrientedCylinder.Space 2 S.M))
      (c.comp (Φ.toHomeomorph : C(_, _))) (c.comp (isotopyTrack T)) :=
    .of_homotopicRel (hΦT.comp_continuousMap c)
  have g₀ : ∀ p ∈ S.cylinderCobordism.base₀.basepoints,
      c.comp (Φ.toHomeomorph : C(OrientedCylinder.Space 2 S.M, OrientedCylinder.Space 2 S.M))
        (S.cylinderCobordism.incl₀ p) = x := fun p hp =>
    (congrArg c (hΦ₀ p)).trans (S.charMap_basepoint p hp)
  have g₁ : ∀ p ∈ S.cylinderCobordism.base₁.basepoints,
      c.comp (Φ.toHomeomorph : C(OrientedCylinder.Space 2 S.M, OrientedCylinder.Space 2 S.M))
        (S.cylinderCobordism.incl₁ p) = x := fun p hp =>
    (congrArg c (hΦ₁ p)).trans ((hψ p).trans (S.charMap_basepoint p hp))
  let e : (XCobordism.mk S.cylinderCobordism.toCobordism _ g₀ g₁).XHomeomorph
      S.cylinderCobordism :=
    { toDiffeomorph := Φ
      isPreserving := hΦo S.orientation
      base₀ :=
        { toDiffeomorph := (XManifold.XHomeomorph.refl S).toDiffeomorph
          isPreserving := (XManifold.XHomeomorph.refl S).isPreserving
          image_basepoints := (XManifold.XHomeomorph.refl S).image_basepoints
          charMap_comp := fun p => (congrArg c (hΦ₀ p)).symm }
      base₁ :=
        { toDiffeomorph := ψ.toDiffeomorph
          isPreserving := ψ.isPreserving
          image_basepoints := ψ.image_basepoints
          charMap_comp := fun p => (congrArg c (hΦ₁ p)).symm }
      incl₀_comp := hΦ₀
      incl₁_comp := hΦ₁
      charMap_comp := fun _ => rfl }
  have hψL : Z.free ∨ RespectsLagrangian N N ψ :=
    Z.admissible_trans (hf.imp_right RespectsLagrangian.symm) hg fun _ => rfl
  let j : Mark.Iso ψ (m.push f) (m.push g) :=
    (Mark.pushIso f m).symm.trans (Mark.pushIso g m)
  have h := Z.collared_of_sameHolonomy (M := N) (W := weightedCylinder N) (g₀ := g₀) (g₁ := g₁)
    (hr.trans hs.symm) e (ψ₀ := XManifold.XHomeomorph.refl S) (ψ₁ := ψ) (fun _ => rfl)
    (fun _ => rfl) (Z.admissible_refl N) hψL (Or.inr rfl)
    (a := Mark.push (N := (weightedCylinder N).base₀.toXManifold) f m)
    (b := Mark.push (N := (weightedCylinder N).base₁.toXManifold) g m)
    (Mark.Iso.refl (m.push f)) j
  have hg' : ∀ a, g.toDiffeomorph a = ψ.toDiffeomorph (f.toDiffeomorph a) := fun a =>
    congrArg g.toDiffeomorph (f.toDiffeomorph.symm_apply_apply a).symm
  refine LinearMap.ext fun y => ?_
  have h' : Z.collar N (m.push f) (m.push g) (Z.transport (Mark.pushIso f m) hf y) =
      Z.transport j hψL (Z.idem N (m.push f) (Z.transport (Mark.pushIso f m) hf y)) :=
    (congrArg (Z.collar N (m.push f) (m.push g))
      (LinearEquiv.congr_fun (Z.transport_refl (Mark.Iso.refl (m.push f))
        (Z.admissible_refl N)) _).symm).trans (LinearMap.congr_fun h _)
  exact h'.trans ((congrArg (Z.transport j hψL) (LinearMap.congr_fun
    (Z.transport_idem (Mark.pushIso f m) hf) y).symm).trans
    (Z.transport_transport hg' (Mark.pushIso f m) j (Mark.pushIso g m) hf hψL hg _))

end FillingSystem

end DefectTQFT.SurgeryHQFT

end
