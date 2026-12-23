/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.Transport
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Cylinder.IsotopyDiffeo
import Canon.Lemmas.HQFT.StateSum.Cylinder.Compare
import Canon.Lemmas.HQFT.StateSum.Cylinder.Transport
import Canon.Lemmas.HQFT.StateSum.HolonomyTrans

/-!
# The laws of homotopies, cylinders and isotopies

Homotopic characteristic maps have fillings of equal value, as they have the same holonomy.
A cylinder, and the cylinder between two isotopic X-homeomorphisms, is X-homeomorphic to the
standard cylinder with a characteristic map of the same holonomy, so the collar of a mark gives
a filling of it.
-/

open CategoryTheory MonoidalCategory TensorCat Matrix Set
open scoped Manifold unitInterval

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

/-- Two reindexings of a matrix in turn are the reindexing by their composites. -/
private theorem submatrix_eq_of_trans {K a b c d m n : Type*} {A : Matrix a b K} {B : Matrix c d K}
    {D : Matrix m n K} {i : d ≃ b} {j : c ≃ a} {p : n ≃ d} {q : m ≃ c} {r : n ≃ b} {s : m ≃ a}
    (hB : A.submatrix j i = B) (hD : B.submatrix q p = D) (hr : p.trans i = r)
    (hs : q.trans j = s) : A.submatrix s r = D := by
  subst hB hD hr hs
  rfl

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)

open Classical in
/-- Maps homotopic relative to the boundary have fillings of equal value. -/
theorem exists_value_eq_of_homotopicRel {W : XCobordism.{u} X x 2} {g : C(W.W, X)}
    {h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x}
    {h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x}
    (hg : W.charMap.HomotopicRel g ((𝓡∂ 3).boundary W.W))
    (e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀)
    (e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁)
    (he₀ : ∀ m, e₀.toDiffeomorph m = m) (he₁ : ∀ m, e₁.toDiffeomorph m = m)
    {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    {a' : Mark x (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀}
    {b' : Mark x (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁}
    (i : Mark.Iso e₀ a a') (j : Mark.Iso e₁ b b') (Z : Filling W a b) :
    ∃ Z' : Filling (XCobordism.mk W.toCobordism g h₀ h₁) a' b',
      (Z'.value φ R).submatrix (j.colEquiv φ R) (i.colEquiv φ R) = Z.value φ R :=
  Z.exists_value_submatrix_of_sameHolonomy φ R (SameHolonomy.of_homotopicRel hg.symm) he₀ he₁ i j

variable {φ R}
  (hmap : ∀ {W W' : XCobordism.{u} X x 2} (F : W.XHomeomorph W') {a : Mark x W.xBase₀}
    {b : Mark x W.xBase₁} {a' : Mark x W'.xBase₀} {b' : Mark x W'.xBase₁}
    (i : Mark.Iso F.base₀ a a') (j : Mark.Iso F.base₁ b b') (Z : Filling W a b),
    ∃ Z' : Filling W' a' b',
      (Z'.value φ R).submatrix (j.colEquiv φ R) (i.colEquiv φ R) = Z.value φ R)

include hmap

open Classical in
/-- A cobordism X-homeomorphic to another one with a map of the same holonomy has a filling of
the same value. -/
theorem exists_value_eq_of_sameHolonomy {V W : XCobordism.{u} X x 2} {g : C(V.W, X)}
    {h₀ : ∀ p ∈ V.base₀.basepoints, g (V.incl₀ p) = x}
    {h₁ : ∀ p ∈ V.base₁.basepoints, g (V.incl₁ p) = x}
    (hg : SameHolonomy ((𝓡∂ 3).boundary V.W) g V.charMap)
    (e : (XCobordism.mk V.toCobordism g h₀ h₁).XHomeomorph W)
    {ψ₀ : V.xBase₀.XHomeomorph W.xBase₀} {ψ₁ : V.xBase₁.XHomeomorph W.xBase₁}
    (hψ₀ : ∀ p, ψ₀.toDiffeomorph p = e.base₀.toDiffeomorph p)
    (hψ₁ : ∀ p, ψ₁.toDiffeomorph p = e.base₁.toDiffeomorph p)
    {m₀ : Mark x V.xBase₀} {m₁ : Mark x V.xBase₁} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    (i : Mark.Iso ψ₀ m₀ a) (j : Mark.Iso ψ₁ m₁ b) (F : Filling V m₀ m₁) :
    ∃ Z : Filling W a b,
      (Z.value φ R).submatrix (j.colEquiv φ R) (i.colEquiv φ R) = F.value φ R := by
  obtain ⟨δ, hA, -⟩ := id hg
  let c₀ : V.xBase₀.XHomeomorph (XCobordism.mk V.toCobordism g h₀ h₁).xBase₀ :=
    { toDiffeomorph := (XManifold.XHomeomorph.refl V.xBase₀).toDiffeomorph
      isPreserving := (XManifold.XHomeomorph.refl V.xBase₀).isPreserving
      image_basepoints := (XManifold.XHomeomorph.refl V.xBase₀).image_basepoints
      charMap_comp := fun p => (hA _ (V.range_union.subset (Or.inl ⟨p, rfl⟩))).fst.symm }
  let c₁ : V.xBase₁.XHomeomorph (XCobordism.mk V.toCobordism g h₀ h₁).xBase₁ :=
    { toDiffeomorph := (XManifold.XHomeomorph.refl V.xBase₁).toDiffeomorph
      isPreserving := (XManifold.XHomeomorph.refl V.xBase₁).isPreserving
      image_basepoints := (XManifold.XHomeomorph.refl V.xBase₁).image_basepoints
      charMap_comp := fun p => (hA _ (V.range_union.subset (Or.inr ⟨p, rfl⟩))).fst.symm }
  obtain ⟨F', hF'⟩ := Filling.exists_value_submatrix_of_sameHolonomy (F := F) φ R (e₀ := c₀)
    (e₁ := c₁) hg (fun _ => rfl) (fun _ => rfl) (Mark.pushIso c₀ m₀) (Mark.pushIso c₁ m₁)
  let i' : Mark.Iso e.base₀ (Mark.push c₀ m₀) a :=
    ((Mark.pushIso c₀ m₀).symm.trans i).ofEq fun p => (hψ₀ p).symm
  let j' : Mark.Iso e.base₁ (Mark.push c₁ m₁) b :=
    ((Mark.pushIso c₁ m₁).symm.trans j).ofEq fun p => (hψ₁ p).symm
  obtain ⟨Z, hZ⟩ := hmap e i' j' F'
  have hi : ((Mark.pushIso c₀ m₀).colEquiv φ R).trans (i'.colEquiv φ R) = i.colEquiv φ R :=
    (Mark.Iso.colEquiv_trans _ _).symm.trans (Mark.Iso.colEquiv_congr _ _ (Equiv.ext fun v =>
      congrArg i.e ((Mark.pushIso c₀ m₀).e.symm_apply_apply v)))
  have hj : ((Mark.pushIso c₁ m₁).colEquiv φ R).trans (j'.colEquiv φ R) = j.colEquiv φ R :=
    (Mark.Iso.colEquiv_trans _ _).symm.trans (Mark.Iso.colEquiv_congr _ _ (Equiv.ext fun v =>
      congrArg j.e ((Mark.pushIso c₁ m₁).e.symm_apply_apply v)))
  exact ⟨Z, submatrix_eq_of_trans hZ hF' hi hj⟩

open Classical in
/-- An X-cobordism X-homeomorphic to the standard cylinder with a map of the same holonomy has a
filling with the value of a collar. -/
theorem exists_value_eq_collarValue {M : XManifold.{u} X x 2} {W : XCobordism.{u} X x 2}
    {g : C(M.cylinderCobordism.W, X)}
    {h₀ : ∀ p ∈ M.cylinderCobordism.base₀.basepoints, g (M.cylinderCobordism.incl₀ p) = x}
    {h₁ : ∀ p ∈ M.cylinderCobordism.base₁.basepoints, g (M.cylinderCobordism.incl₁ p) = x}
    (hcollar : ∀ m : Mark x M,
      ∃ F : Filling M.cylinderCobordism m m, cylValue φ R F = m.collarValue φ R)
    (hg : SameHolonomy ((𝓡∂ 3).boundary M.cylinderCobordism.W) g M.cylinderCobordism.charMap)
    (e : (XCobordism.mk M.cylinderCobordism.toCobordism g h₀ h₁).XHomeomorph W)
    {ψ₀ : M.XHomeomorph W.xBase₀} {ψ₁ : M.XHomeomorph W.xBase₁}
    (hψ₀ : ∀ p, ψ₀.toDiffeomorph p = e.base₀.toDiffeomorph p)
    (hψ₁ : ∀ p, ψ₁.toDiffeomorph p = e.base₁.toDiffeomorph p)
    {m : Mark x M} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    (i : Mark.Iso ψ₀ m a) (j : Mark.Iso ψ₁ m b) :
    ∃ Z : Filling W a b,
      (Z.value φ R).submatrix (j.colEquiv φ R) (i.colEquiv φ R) = m.collarValue φ R := by
  obtain ⟨F, hF⟩ := hcollar m
  obtain ⟨Z, hZ⟩ := exists_value_eq_of_sameHolonomy hmap hg e (ψ₀ := ψ₀) (ψ₁ := ψ₁) hψ₀ hψ₁ i j F
  exact ⟨Z, hZ.trans hF⟩

open Classical in
/-- Every cylinder has a filling with the value of a collar. -/
theorem exists_value_eq_of_cylinder {M : XManifold.{u} X x 2} {W : XCobordism.{u} X x 2}
    (hcollar : ∀ m : Mark x M,
      ∃ F : Filling M.cylinderCobordism m m, cylValue φ R F = m.collarValue φ R)
    (D : M.Cylinder W) (m : Mark x M) :
    ∃ Z : Filling W (m.push D.base₀) (m.push D.base₁),
      (Z.value φ R).submatrix ((Mark.pushIso D.base₁ m).colEquiv φ R)
          ((Mark.pushIso D.base₀ m).colEquiv φ R) = m.collarValue φ R := by
  obtain ⟨g, h₀, h₁, e, he₀, he₁, hg⟩ := D.exists_xHomeomorph_cylinderCobordism
  exact exists_value_eq_collarValue hmap hcollar hg.symm e (fun p => (he₀ p).symm)
    (fun p => (he₁ p).symm) _ _

open Manifold Manifold.ProdOverHalfSpace InstantonFloer in
open Classical in
/-- Isotopic X-homeomorphisms are connected by a filling with the value of a collar. -/
theorem exists_value_eq_of_isotopic {M N : XManifold.{u} X x 2}
    (hcollar : ∀ m : Mark x N,
      ∃ F : Filling N.cylinderCobordism m m, cylValue φ R F = m.collarValue φ R)
    (hnat : ∀ (f : M.XHomeomorph N) {m : Mark x M} {m' : Mark x N} (i : Mark.Iso f m m'),
      (m'.collarValue φ R).submatrix (i.colEquiv φ R) (i.colEquiv φ R) = m.collarValue φ R)
    (f g : M.XHomeomorph N) (hfg : f.Isotopic g) (m : Mark x M) :
    ∃ Z : Filling N.cylinderCobordism (m.push f) (m.push g),
      (cylValue φ R Z).submatrix ((Mark.pushIso g m).colEquiv φ R)
          ((Mark.pushIso f m).colEquiv φ R) = m.collarValue φ R := by
  obtain ⟨F, hFc, hF₀, hF₁, hF⟩ := hfg
  let ψ : N.XHomeomorph N := f.symm.trans g
  let K : C(N.M × Icc (0 : ℝ) 1, N.M) :=
    ⟨fun q => F (f.toDiffeomorph.symm q.1, q.2), hFc.comp
      ((f.toDiffeomorph.symm.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have hK : ∀ t, Function.Bijective fun p => K (p, t) := fun t => by
    obtain ⟨h, hh⟩ := hF t
    rw [show (fun p => K (p, t)) = fun p => h.toDiffeomorph (f.toDiffeomorph.symm p) from
      funext fun p => (hh _).symm]
    exact h.toDiffeomorph.bijective.comp f.toDiffeomorph.symm.bijective
  have hK₀ : ∀ p, K (p, ⊥) = p := fun p =>
    (hF₀ _).trans (f.toDiffeomorph.apply_symm_apply p)
  have hK₁ : ∀ p, K (p, ⊤) = ψ.toDiffeomorph p := fun p => hF₁ _
  have hch : ∀ t, ∀ p ∈ N.basepoints, N.charMap (K (p, t)) = x := fun t p hp => by
    obtain ⟨h, hh⟩ := hF t
    refine N.charMap_basepoint _ ?_
    change F _ ∈ _
    rw [← hh, ← h.image_basepoints]
    exact ⟨_, (f.symm.image_basepoints ▸ ⟨p, hp, rfl⟩ :
      f.toDiffeomorph.symm p ∈ M.basepoints), rfl⟩
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦo, hΦK⟩ :=
    exists_diffeomorph_homotopicRel_isotopyTrack K hK hK₀ ψ.toDiffeomorph hK₁
  let c : C(OrientedCylinder.Space 2 N.M, X) := N.cylinderCobordism.charMap
  have hψ : ∀ p, N.charMap (ψ.toDiffeomorph p) = N.charMap p := ψ.charMap_comp
  have hs : SameHolonomy ((𝓡∂ 3).boundary (OrientedCylinder.Space 2 N.M)) c
      (c.comp (isotopyTrack K)) :=
    sameHolonomy_of_cylinder _ (fun p => congrArg N.charMap (hK₀ p))
      (fun p => (congrArg N.charMap (hK₁ p)).trans (hψ p)) hch
  have hr : SameHolonomy ((𝓡∂ 3).boundary (OrientedCylinder.Space 2 N.M))
      (c.comp (Φ.toHomeomorph : C(_, _))) (c.comp (isotopyTrack K)) :=
    .of_homotopicRel (hΦK.comp_continuousMap c)
  have hg := hr.trans hs.symm
  have h₀ : ∀ p ∈ N.cylinderCobordism.base₀.basepoints,
      c.comp (Φ.toHomeomorph : C(OrientedCylinder.Space 2 N.M, OrientedCylinder.Space 2 N.M))
        (N.cylinderCobordism.incl₀ p) = x := fun p hp =>
    (congrArg c (hΦ₀ p)).trans (N.charMap_basepoint p hp)
  have h₁ : ∀ p ∈ N.cylinderCobordism.base₁.basepoints,
      c.comp (Φ.toHomeomorph : C(OrientedCylinder.Space 2 N.M, OrientedCylinder.Space 2 N.M))
        (N.cylinderCobordism.incl₁ p) = x := fun p hp =>
    (congrArg c (hΦ₁ p)).trans ((hψ p).trans (N.charMap_basepoint p hp))
  let e : (XCobordism.mk N.cylinderCobordism.toCobordism _ h₀ h₁).XHomeomorph
      N.cylinderCobordism :=
    { toDiffeomorph := Φ
      isPreserving := hΦo N.orientation
      base₀ :=
        { toDiffeomorph := (XManifold.XHomeomorph.refl N).toDiffeomorph
          isPreserving := (XManifold.XHomeomorph.refl N).isPreserving
          image_basepoints := (XManifold.XHomeomorph.refl N).image_basepoints
          charMap_comp := fun p => (congrArg c (hΦ₀ p)).symm }
      base₁ :=
        { toDiffeomorph := ψ.toDiffeomorph
          isPreserving := ψ.isPreserving
          image_basepoints := ψ.image_basepoints
          charMap_comp := fun p => (congrArg c (hΦ₁ p)).symm }
      incl₀_comp := hΦ₀
      incl₁_comp := hΦ₁
      charMap_comp := fun _ => rfl }
  obtain ⟨Z, hZ⟩ := exists_value_eq_collarValue hmap hcollar hg e
    (ψ₀ := XManifold.XHomeomorph.refl N) (ψ₁ := ψ) (fun _ => rfl) (fun _ => rfl)
    (Mark.Iso.refl (m.push f)) ((Mark.pushIso f m).symm.trans (Mark.pushIso g m))
  have hi : ((Mark.pushIso f m).colEquiv φ R).trans ((Mark.Iso.refl (m.push f)).colEquiv φ R) =
      (Mark.pushIso f m).colEquiv φ R :=
    (Mark.Iso.colEquiv_trans _ _).symm.trans (Mark.Iso.colEquiv_congr _ _ rfl)
  have hj : ((Mark.pushIso f m).colEquiv φ R).trans
      (((Mark.pushIso f m).symm.trans (Mark.pushIso g m)).colEquiv φ R) =
      (Mark.pushIso g m).colEquiv φ R :=
    (Mark.Iso.colEquiv_trans _ _).symm.trans
      (Mark.Iso.colEquiv_congr _ _ (Equiv.ext fun v => congrArg (Mark.pushIso g m).e (by simp)))
  exact ⟨Z, submatrix_eq_of_trans hZ (hnat f (Mark.pushIso f m)) hi hj⟩

end HQFT.StateSum

end
