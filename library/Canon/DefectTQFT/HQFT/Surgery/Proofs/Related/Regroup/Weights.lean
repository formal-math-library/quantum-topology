/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling
import Canon.Lemmas.HQFT.CarriedSubspaces

/-!
# Carried subspaces and weights of regrouped gluings

Subspaces are carried through a glued X-cobordism piece by piece.  Together with the exchange
identity of the Maslov index this shows that the weight of an extended filling glued to two
cobordisms one after the other is that of the filling glued to their composite.

## Main results

* `ShortProofs.SurgeryHQFT.weight_regroup`: the identity of weights.
-/

open Set Function Manifold AlgebraicTopology HQFT DefectTQFT DefectTQFT.SurgeryHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [CategoryTheory.Category.{v} C] [CategoryTheory.Preadditive C]
  [CategoryTheory.Linear k C] [CategoryTheory.MonoidalCategory C]
  {S : TensorCat.BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The subspace a filling carries forwards, read on the base it is attached to, is Lagrangian. -/
theorem isLagrangianB_attached {P : ExtendedFilling S φ} {W₀ : WeightedXCobordism X x}
    (h : P.surface.Iso W₀.base₀)
    {βM : LinearMap.BilinForm ℝ (singularCohomologyB ℝ W₀.toXCobordism.xBase₀.M ℝ 1)}
    (hβM : (toClosedSurface W₀.toXCobordism.xBase₀).IsCupPairing (p := 1) (q := 1) ℝ βM) :
    βM.IsLagrangianB (P.bare.pushLagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      (⟨h.toXHomeomorph.toDiffeomorph, h.toXHomeomorph.toDiffeomorph.continuous⟩ :
        C(P.bare.toXCobordism.xBase₁.M, W₀.toXCobordism.xBase₀.M)))) := by
  let hd := h.toXHomeomorph.toDiffeomorph
  obtain ⟨βE, hβE, hbE⟩ := P.bare.isLagrangian₀
  have hU := ((cobordismBordism P.bare.toXCobordism).relabelOut
    (N' := toClosedSurface W₀.toXCobordism.xBase₀) hd
    (preserves_xHomeomorph h.toXHomeomorph)).isLagrangianB_pushLagrangian hβE hβM hbE
  refine Eq.mp (congrArg βM.IsLagrangianB ?_) hU
  refine Eq.trans ?_ (map_diffeomorph_eq_comap hd.symm P.bare.pushLagrangian)
  refine Eq.trans ?_ (congrArg (Submodule.map _) (pushLagrangian_eq_map_comap
    P.bare.toXCobordism P.bare.lagrangian₀))
  exact (map_map_diffeomorph _ (cobordismBordism P.bare.toXCobordism).outEnd _ (fun _ => rfl)
    _).symm

/-- The subspace carried back through a cobordism, read on the surface glued to it, is
Lagrangian. -/
theorem isLagrangianB_pulledBack {W₀ W₁ : WeightedXCobordism X x} (f : W₀.base₁.Iso W₁.base₀)
    {βN : LinearMap.BilinForm ℝ (singularCohomologyB ℝ W₀.toXCobordism.xBase₁.M ℝ 1)}
    (hβN : (toClosedSurface W₀.toXCobordism.xBase₁).IsCupPairing (p := 1) (q := 1) ℝ βN) :
    βN.IsLagrangianB (W₁.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
      (⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩ :
        C(W₀.toXCobordism.xBase₁.M, W₁.toXCobordism.xBase₀.M)))) := by
  let fm := singularCohomologyB.map ℝ ℝ 1
    (⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩ :
      C(W₀.toXCobordism.xBase₁.M, W₁.toXCobordism.xBase₀.M))
  obtain ⟨βE, hβE, hbE⟩ := W₁.isLagrangian₁
  refine Eq.mp (congrArg βN.IsLagrangianB ?_)
    ((attachedBordism f.toXHomeomorph).isLagrangianB_pullLagrangian hβN hβE hbE)
  refine Eq.trans ?_ (congrArg (Submodule.map fm) (pullLagrangian_eq_map_comap
    W₁.toXCobordism W₁.lagrangian₁))
  exact (map_map_diffeomorph _ (cobordismBordism W₁.toXCobordism).inEnd _ (fun m => rfl) _).symm

/-- The Maslov index of a filling glued to a cobordism and then attached to another, read on the
common surface of the two cobordisms. -/
theorem maslovIndexB_attached {P Q₀ : ExtendedFilling S φ} {W₀ W₁ : WeightedXCobordism X x}
    {h : P.surface.Iso W₀.base₀}
    (g₀ : XCobordism.Gluing P.bare.toXCobordism W₀.forgetTarget.toXCobordism Q₀.bare.toXCobordism
      (P.attachIso W₀ h).toXHomeomorph)
    (hL₁ : Q₀.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
      ⟨g₀.base₁.toDiffeomorph, g₀.base₁.toDiffeomorph.continuous⟩) = W₀.lagrangian₁)
    (f : W₀.base₁.Iso W₁.base₀) (b₁ : Q₀.surface.Iso W₁.base₀)
    (hb₁ : ∀ m, b₁.toXHomeomorph.toDiffeomorph (g₀.base₁.toDiffeomorph m) =
      f.toXHomeomorph.toDiffeomorph m)
    {β₁ : LinearMap.BilinForm ℝ (singularCohomologyB ℝ Q₀.bare.toXCobordism.xBase₁.M ℝ 1)}
    (hβ₁ : (toClosedSurface Q₀.bare.toXCobordism.xBase₁).IsCupPairing (p := 1) (q := 1) ℝ β₁)
    {βN : LinearMap.BilinForm ℝ (singularCohomologyB ℝ W₀.toXCobordism.xBase₁.M ℝ 1)}
    (hβN : (toClosedSurface W₀.toXCobordism.xBase₁).IsCupPairing (p := 1) (q := 1) ℝ βN) :
    β₁.maslovIndexB Q₀.bare.pushLagrangian Q₀.lagrangian
        (W₁.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
          ⟨(Q₀.attachIso W₁ b₁).toXHomeomorph.toDiffeomorph,
            (Q₀.attachIso W₁ b₁).toXHomeomorph.toDiffeomorph.continuous⟩)) =
      βN.maslovIndexB
        ((cobordismBordism W₀.toXCobordism).pushLagrangian
          (P.bare.pushLagrangian.comap (singularCohomologyB.map ℝ ℝ 1
            (⟨h.toXHomeomorph.toDiffeomorph, h.toXHomeomorph.toDiffeomorph.continuous⟩ :
              C(P.bare.toXCobordism.xBase₁.M, W₀.toXCobordism.xBase₀.M)))))
        W₀.lagrangian₁
        (W₁.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
          (⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩ :
            C(W₀.toXCobordism.xBase₁.M, W₁.toXCobordism.xBase₀.M)))) := by
  let hh := singularCohomologyB.map ℝ ℝ 1
    (⟨h.toXHomeomorph.toDiffeomorph, h.toXHomeomorph.toDiffeomorph.continuous⟩ :
      C(P.bare.toXCobordism.xBase₁.M, W₀.toXCobordism.xBase₀.M))
  refine (maslovIndexB_map_diffeomorph (T := toClosedSurface W₀.toXCobordism.xBase₁)
    (U := toClosedSurface Q₀.bare.toXCobordism.xBase₁) g₀.base₁.toDiffeomorph
    (preserves_xHomeomorph g₀.base₁) hβN hβ₁ _ _ _).symm.trans ?_
  refine congr (congrArg₂ βN.maslovIndexB ?_ hL₁) ?_
  · refine (congrArg (Submodule.map _) (pushLagrangian_eq_map_comap Q₀.bare.toXCobordism
      Q₀.bare.lagrangian₀).symm).trans ((map_comap_gluing₁ g₀ _).trans ?_)
    refine (pushLagrangian_eq_map_comap W₀.forgetTarget.toXCobordism _).trans ?_
    refine Eq.trans ?_ (pushLagrangian_eq_map_comap W₀.toXCobordism _).symm
    refine congrArg (fun L => Submodule.map _ (Submodule.comap _ (Submodule.comap hh L))) ?_
    exact (congrArg _ (Submodule.map_bot _)).trans
      (pushLagrangian_eq_map_comap P.bare.toXCobordism P.bare.lagrangian₀)
  · refine (map_map_diffeomorph _ _ _ (fun m => ?_) _).trans rfl
    exact hb₁ m

/-- **The identity of weights behind regrouping**: gluing a filling to the composite of two
cobordisms gives the weight of gluing them one after the other. -/
theorem weight_regroup {P Q₀ : ExtendedFilling S φ} {W₀ W₁ W : WeightedXCobordism X x}
    {h : P.surface.Iso W₀.base₀}
    {g₀ : XCobordism.Gluing P.bare.toXCobordism W₀.forgetTarget.toXCobordism Q₀.bare.toXCobordism
      (P.attachIso W₀ h).toXHomeomorph}
    (hg₀ : WeightedXCobordism.IsGluing P.bare W₀.forgetTarget Q₀.bare (P.attachIso W₀ h) g₀)
    {f : W₀.base₁.Iso W₁.base₀}
    {g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph}
    (hg : WeightedXCobordism.IsGluing W₀ W₁ W f g)
    (b₁ : Q₀.surface.Iso W₁.base₀)
    (hb₁ : ∀ m, b₁.toXHomeomorph.toDiffeomorph (g₀.base₁.toDiffeomorph m) =
      f.toXHomeomorph.toDiffeomorph m)
    (b : P.surface.Iso W.base₀)
    (hb : ∀ m, b.toXHomeomorph.toDiffeomorph m =
      g.base₀.toDiffeomorph (h.toXHomeomorph.toDiffeomorph m))
    {β₁ : LinearMap.BilinForm ℝ (singularCohomologyB ℝ Q₀.bare.toXCobordism.xBase₁.M ℝ 1)}
    (hβ₁ : (toClosedSurface Q₀.bare.toXCobordism.xBase₁).IsCupPairing (p := 1) (q := 1) ℝ β₁) :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ P.bare.toXCobordism.xBase₁.M ℝ 1),
      (toClosedSurface P.bare.toXCobordism.xBase₁).IsCupPairing (p := 1) (q := 1) ℝ β ∧
      P.weight + W.weight - β.maslovIndexB P.bare.pushLagrangian P.lagrangian
          (W.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
            ⟨(P.attachIso W b).toXHomeomorph.toDiffeomorph,
              (P.attachIso W b).toXHomeomorph.toDiffeomorph.continuous⟩)) =
        Q₀.weight + W₁.weight - β₁.maslovIndexB Q₀.bare.pushLagrangian Q₀.lagrangian
          (W₁.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
            ⟨(Q₀.attachIso W₁ b₁).toXHomeomorph.toDiffeomorph,
              (Q₀.attachIso W₁ b₁).toXHomeomorph.toDiffeomorph.continuous⟩)) := by
  obtain ⟨-, hL₁, βP, hβP, hw₀⟩ := hg₀
  obtain ⟨hM₀, hM₁, βN, hβN, hw⟩ := hg
  obtain ⟨βM, hβM, hbM⟩ := W₀.isLagrangian₀
  let hd := h.toXHomeomorph.toDiffeomorph
  let hh := singularCohomologyB.map ℝ ℝ 1
    (⟨hd, hd.continuous⟩ : C(P.bare.toXCobordism.xBase₁.M, W₀.toXCobordism.xBase₀.M))
  let fm := singularCohomologyB.map ℝ ℝ 1
    (⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩ :
      C(W₀.toXCobordism.xBase₁.M, W₁.toXCobordism.xBase₀.M))
  let a := P.bare.pushLagrangian.comap hh
  let e := W₁.pullLagrangian.map fm
  let V := cobordismBordism W₀.toXCobordism
  refine ⟨βP, hβP, ?_⟩
  -- the subspaces are Lagrangian
  have haL : βM.IsLagrangianB a := isLagrangianB_attached h hβM
  have heL : βN.IsLagrangianB e := isLagrangianB_pulledBack f hβN
  -- the index at the middle surface of the second gluing
  have hQ : β₁.maslovIndexB Q₀.bare.pushLagrangian Q₀.lagrangian
      (W₁.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨(Q₀.attachIso W₁ b₁).toXHomeomorph.toDiffeomorph,
          (Q₀.attachIso W₁ b₁).toXHomeomorph.toDiffeomorph.continuous⟩)) =
      βN.maslovIndexB (V.pushLagrangian a) W₀.lagrangian₁ e :=
    maslovIndexB_attached g₀ hL₁ f b₁ hb₁ hβ₁ hβN
  -- the index at the middle surface of the composite gluing
  have hb' : W.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨(P.attachIso W b).toXHomeomorph.toDiffeomorph,
          (P.attachIso W b).toXHomeomorph.toDiffeomorph.continuous⟩) =
      (V.pullLagrangian e).map hh := by
    have h₀ : W.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨g.base₀.toDiffeomorph, g.base₀.toDiffeomorph.continuous⟩) = V.pullLagrangian e := by
      refine (congrArg (Submodule.map _) (pullLagrangian_eq_map_comap W.toXCobordism
        W.lagrangian₁).symm).trans ((map_comap_gluing₀ g _).trans ?_)
      refine congrArg (fun L : Submodule ℝ (singularCohomologyB ℝ W₁.toXCobordism.xBase₀.M ℝ 1) =>
        V.pullLagrangian (L.map fm)) ?_
      exact (congrArg _ hM₁).trans (pullLagrangian_eq_map_comap W₁.toXCobordism W₁.lagrangian₁)
    rw [← h₀]
    exact (map_map_diffeomorph _ _ _ (fun m => (hb m).symm) _).symm
  have hP : ∀ Z, βP.maslovIndexB P.bare.pushLagrangian P.lagrangian (Z.map hh) =
      βM.maslovIndexB a W₀.lagrangian₀ Z := fun Z => by
    refine Eq.trans ?_ (maslovIndexB_map_diffeomorph
      (T := toClosedSurface P.bare.toXCobordism.xBase₁)
      (U := toClosedSurface W₀.toXCobordism.xBase₀) hd (preserves_xHomeomorph h.toXHomeomorph)
      hβP hβM a W₀.lagrangian₀ Z)
    refine congrFun (congrArg₂ βP.maslovIndexB ?_ h.map_lagrangian.symm) _
    exact (Submodule.map_comap_eq_of_surjective (bijective_map_diffeomorph hd).2 _).symm
  have hL : βN.IsLagrangianB W₀.lagrangian₁ :=
    BordismB.ClosedOrientedManifold.IsLagrangianB.of_isCupPairing
      (M := toClosedSurface W₀.toXCobordism.xBase₁) W₀.isLagrangian₁ hβN
  have hx := BordismB.maslovIndexB_exchange (W := V) (a := a) (b := W₀.lagrangian₀)
    (e := W₀.lagrangian₁) (f := e) hβM hβN haL hbM hL heL
  have hVpull : V.pullLagrangian W₀.lagrangian₁ = W₀.pullLagrangian :=
    pullLagrangian_eq_map_comap W₀.toXCobordism W₀.lagrangian₁
  have hVpush : V.pushLagrangian W₀.lagrangian₀ = W₀.pushLagrangian :=
    pushLagrangian_eq_map_comap W₀.toXCobordism W₀.lagrangian₀
  have hw₀' : Q₀.weight = P.weight + W₀.weight - βM.maslovIndexB a W₀.lagrangian₀
      W₀.pullLagrangian := hw₀.trans (congrArg (fun t => P.weight + W₀.weight - t) (hP _))
  have key : P.weight + W.weight - βM.maslovIndexB a W₀.lagrangian₀ (V.pullLagrangian e) =
      Q₀.weight + W₁.weight - βN.maslovIndexB (V.pushLagrangian a) W₀.lagrangian₁ e := by
    have arith : ∀ {p q w w₀ w₁ A B C D : ℤ}, w = w₀ + w₁ - C → q = p + w₀ - A →
        A + B = C + D → p + w - D = q + w₁ - B := by intros; omega
    rw [← hVpush] at hw
    rw [← hVpull] at hw₀'
    exact arith hw hw₀' hx
  have hPb := (congrArg (βP.maslovIndexB P.bare.pushLagrangian P.lagrangian) hb').trans (hP _)
  exact ((congrArg (fun t => P.weight + W.weight - t) hPb).trans key).trans
    (congrArg (fun t => Q₀.weight + W₁.weight - t) hQ.symm)

end ShortProofs.SurgeryHQFT

end
