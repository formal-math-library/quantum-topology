/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Assoc
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.CapWeight
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Pairing
import Canon.Lemmas.HQFT.AbsorbCylinder
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopExample

/-!
# Cobordisms into empty surfaces as test fillings

A weighted cobordism into an empty surface, read backwards, fills the reversed surface.  Capping a
filling off with it is gluing the cobordism, up to a homotopy of the map.

## Main results

* `ShortProofs.SurgeryHQFT.turnFilling`: the test filling.
* `ShortProofs.SurgeryHQFT.exists_capped`: capping off is gluing.
* `ShortProofs.SurgeryHQFT.KeepsFillings.exists_cap`: cobordisms into empty surfaces pair as test
  fillings.
-/

open Set Topology Function Manifold CategoryTheory TensorCat HQFT DefectTQFT
  FieldTheoryResults.SurgeryHQFT AlgebraicTopology
open FieldTheoryResults.HQFTUnique (capUnion reversePointed reverseManifold)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A cobordism into an empty surface read as one out of it into the reversed surface. -/
def turnCobordism (W : XCobordism.{0} X x 2) (h : IsEmpty W.base₁.M) : XCobordism.{0} X x 2 where
  W := W.W
  orientation := W.orientation
  base₀ := W.base₁
  base₁ := reversePointed W.base₀
  incl₀ := W.incl₁
  incl₁ := W.incl₀
  isClosedEmbedding₀ := W.isClosedEmbedding₁
  isClosedEmbedding₁ := W.isClosedEmbedding₀
  contMDiff₀ := W.contMDiff₁
  contMDiff₁ := W.contMDiff₀
  disjoint_range := W.disjoint_range.symm
  range_union := (union_comm _ _).trans W.range_union
  orientation₀ m := h.elim m
  orientation₁ m := by
    show 0 < (((W.orientation.sign (W.incl₀ m) * -W.base₀.orientation.sign m : ℤˣ) : ℤ) : ℝ) * _
    rw [mul_neg, Units.val_neg, Int.cast_neg, neg_mul]
    exact neg_pos.2 (W.orientation₀ m)
  charMap := W.charMap
  charMap_basepoint₀ := W.charMap_basepoint₁
  charMap_basepoint₁ := W.charMap_basepoint₀

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

variable (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G) in
/-- The test filling of a cobordism into an empty surface: the cobordism turned round, with the
empty graph. -/
def turnFilling (W : WeightedXCobordism X x) (h : IsEmpty W.base₁.toXManifold.M) :
    ExtendedFilling S φ :=
  ⟨ofCobordism S φ (turnCobordism W.toXCobordism h) h, W.lagrangian₀,
    (revSurface W.base₀).isLagrangian, W.weight⟩

variable (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G) in
/-- The test filling fills the reversed surface. -/
def turnIso (W : WeightedXCobordism X x) (h : IsEmpty W.base₁.toXManifold.M) :
    (turnFilling S φ W h).surface.Iso (revSurface W.base₀) :=
  isoRefl (revSurface W.base₀)

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {W : WeightedXCobordism X x} {hW : IsEmpty W.base₁.toXManifold.M}
  {P U Z : ExtendedFilling S φ} (f : P.surface.Iso W.base₀)
  (C₀ : XCobordism.DisjointUnion P.toFilling.bare (turnFilling S φ W hW).toFilling.bare
    U.toFilling.bare)
  (C₁ : P.surface.DisjointUnion (turnFilling S φ W hW).surface U.surface)
  (hCi : ∀ m, C₁.toDisjointUnion.i m = C₀.base₁.i m)
  (hCj : ∀ m, C₁.toDisjointUnion.j m = C₀.base₁.j m)
  (h : U.surface.Iso (capW W.base₀ 0).base₀)
  (hi : ∀ m, h.toXHomeomorph.toDiffeomorph (C₁.toDisjointUnion.i m) =
    (capUnion W.base₀.toXManifold).i (f.toXHomeomorph.toDiffeomorph m))
  (hj : ∀ m, h.toXHomeomorph.toDiffeomorph (C₁.toDisjointUnion.j m) =
    (capUnion W.base₀.toXManifold).j ((turnIso S φ W hW).toXHomeomorph.toDiffeomorph m))

include hCi hCj hi hj in
/-- The Maslov index at the capped surface is the one at the surface of the cobordism. -/
theorem maslovIndexB_turn
    {βU : LinearMap.BilinForm ℝ (singularCohomologyB ℝ U.bare.toXCobordism.xBase₁.M ℝ 1)}
    (hβU : (toClosedSurface U.bare.toXCobordism.xBase₁).IsCupPairing (p := 1) (q := 1) ℝ βU)
    {βP : LinearMap.BilinForm ℝ (singularCohomologyB ℝ P.bare.toXCobordism.xBase₁.M ℝ 1)}
    (hβP : (toClosedSurface P.bare.toXCobordism.xBase₁).IsCupPairing (p := 1) (q := 1) ℝ βP) :
    βU.maslovIndexB U.bare.pushLagrangian U.bare.lagrangian₁
        ((capW W.base₀ 0).forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
          ⟨(U.attachIso (capW W.base₀ 0) h).toXHomeomorph.toDiffeomorph,
            (U.attachIso (capW W.base₀ 0) h).toXHomeomorph.toDiffeomorph.continuous⟩)) =
      βP.maslovIndexB P.bare.pushLagrangian P.bare.lagrangian₁
        (W.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
          ⟨(P.attachIso W f).toXHomeomorph.toDiffeomorph,
            (P.attachIso W f).toXHomeomorph.toDiffeomorph.continuous⟩)) := by
  let T := turnFilling S φ W hW
  let iS : C(P.surface.toXManifold.M, U.surface.toXManifold.M) := ⟨C₁.toDisjointUnion.i,
    C₁.toDisjointUnion.isLocalDiffeomorph_i.contMDiff.continuous⟩
  let jS : C(T.surface.toXManifold.M, U.surface.toXManifold.M) := ⟨C₁.toDisjointUnion.j,
    C₁.toDisjointUnion.isLocalDiffeomorph_j.contMDiff.continuous⟩
  have hpush : U.bare.pushLagrangian =
      P.bare.pushLagrangian.comap (singularCohomologyB.map ℝ ℝ 1 iS) ⊓
        T.bare.pushLagrangian.comap (singularCohomologyB.map ℝ ℝ 1 jS) := by
    have hbot : (⊥ : Submodule ℝ (singularCohomologyB ℝ U.toFilling.bare.base₀.M ℝ 1)) =
        Submodule.comap (singularCohomologyB.map ℝ ℝ 1
          ⟨C₀.base₀.i, C₀.base₀.isLocalDiffeomorph_i.contMDiff.continuous⟩) ⊥ ⊓
        Submodule.comap (singularCohomologyB.map ℝ ℝ 1
          ⟨C₀.base₀.j, C₀.base₀.isLocalDiffeomorph_j.contMDiff.continuous⟩) ⊥ := by
      have : IsEmpty U.toFilling.bare.base₀.M := U.toFilling.isEmpty₀
      have : Subsingleton (singularCohomologyB ℝ U.toFilling.bare.base₀.M ℝ 1) :=
        subsingleton_singularCohomology_of_subsingleton ℝ U.toFilling.bare.base₀.M ℝ one_ne_zero
      exact Subsingleton.elim _ _
    show ((⊥ : Submodule ℝ (singularCohomologyB ℝ U.toFilling.bare.base₀.M ℝ 1)).comap _).map _ = _
    rw [hbot]
    exact map_comap_union
      ⟨C₀.base₀.i, C₀.base₀.isLocalDiffeomorph_i.contMDiff.continuous⟩
      ⟨C₀.base₀.j, C₀.base₀.isLocalDiffeomorph_j.contMDiff.continuous⟩ iS jS
      ⟨C₀.i, C₀.isLocalDiffeomorph_i.contMDiff.continuous⟩
      ⟨C₀.j, C₀.isLocalDiffeomorph_j.contMDiff.continuous⟩
      (bijective_prod_map_surfaces C₁.toDisjointUnion).injective
      (bijective_prod_map_union C₀).surjective
      ⟨P.toFilling.bare.incl₀, P.toFilling.bare.isClosedEmbedding₀.continuous⟩
      ⟨T.toFilling.bare.incl₀, T.toFilling.bare.isClosedEmbedding₀.continuous⟩
      ⟨U.toFilling.bare.incl₀, U.toFilling.bare.isClosedEmbedding₀.continuous⟩
      ⟨P.toFilling.bare.incl₁, P.toFilling.bare.isClosedEmbedding₁.continuous⟩
      ⟨T.toFilling.bare.incl₁, T.toFilling.bare.isClosedEmbedding₁.continuous⟩
      ⟨U.toFilling.bare.incl₁, U.toFilling.bare.isClosedEmbedding₁.continuous⟩
      (ContinuousMap.ext fun a => (C₀.incl₀_i a).symm)
      (ContinuousMap.ext fun a => (C₀.incl₀_j a).symm)
      (ContinuousMap.ext fun a => (congrArg U.toFilling.bare.incl₁ (hCi a)).trans
        (C₀.incl₁_i a).symm)
      (ContinuousMap.ext fun a => (congrArg U.toFilling.bare.incl₁ (hCj a)).trans
        (C₀.incl₁_j a).symm) _ _
  obtain ⟨β, hβ, -⟩ := W.isLagrangian₀
  -- the subspace carried back through the cobordism
  obtain ⟨βE, hβE, hbE⟩ := W.isLagrangian₁
  have hK : β.IsLagrangianB W.pullLagrangian :=
    Eq.mp (congrArg β.IsLagrangianB (pullLagrangian_eq_map_comap W.toXCobordism W.lagrangian₁))
      (BordismB.isLagrangianB_pullLagrangian (DefectTQFT.SurgeryHQFT.cobordismBordism
        W.toXCobordism) hβ hβE hbE)
  have hT : T.bare.pushLagrangian = W.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
      (⟨(turnIso S φ W hW).toXHomeomorph.toDiffeomorph,
        (turnIso S φ W hW).toXHomeomorph.toDiffeomorph.continuous⟩ :
        C(T.surface.toXManifold.M, W.base₀.toXManifold.M))) := by
    have h1 : singularCohomologyB.map ℝ ℝ 1
        (⟨(turnIso S φ W hW).toXHomeomorph.toDiffeomorph,
          (turnIso S φ W hW).toXHomeomorph.toDiffeomorph.continuous⟩ :
          C(T.surface.toXManifold.M, W.base₀.toXManifold.M)) = LinearMap.id :=
      singularCohomologyB.map_id ℝ ℝ 1 (X := W.base₀.toXManifold.M)
    refine Eq.trans ?_ ((congrArg (fun F => Submodule.map F W.pullLagrangian) h1).trans
      (Submodule.map_id _)).symm
    have : IsEmpty W.toXCobordism.base₁.M := hW
    have hs : Subsingleton (singularCohomologyB ℝ W.toXCobordism.base₁.M ℝ 1) :=
      subsingleton_singularCohomology_of_subsingleton ℝ W.toXCobordism.base₁.M ℝ one_ne_zero
    have hsub : Subsingleton (Submodule ℝ (singularCohomologyB ℝ W.toXCobordism.base₁.M ℝ 1)) :=
      inferInstance
    exact congrArg (fun L : Submodule ℝ (singularCohomologyB ℝ W.toXCobordism.base₁.M ℝ 1) =>
      (L.comap _).map _) (hsub.elim _ W.lagrangian₁)
  let fm : C(P.surface.toXManifold.M, W.base₀.toXManifold.M) :=
    ⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩
  have key := maslovIndexB_capped W.base₀ C₁ f (turnIso S φ W hW) h hi hj hβU hβ
    (A := P.bare.pushLagrangian) (isLagrangianB_attached f hβ) hK
  have hP : βP.maslovIndexB P.bare.pushLagrangian P.bare.lagrangian₁
      (W.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1 fm)) =
      β.maslovIndexB (P.bare.pushLagrangian.comap (singularCohomologyB.map ℝ ℝ 1 fm))
        W.lagrangian₀ W.pullLagrangian := by
    refine Eq.trans ?_ (maslovIndexB_map_diffeomorph
      (T := toClosedSurface P.bare.toXCobordism.xBase₁)
      (U := toClosedSurface W.toXCobordism.xBase₀) f.toXHomeomorph.toDiffeomorph
      (preserves_xHomeomorph f.toXHomeomorph) hβP hβ _ _ _)
    refine congr (congrArg₂ βP.maslovIndexB ?_ ?_) ?_
    · exact (Submodule.map_comap_eq_of_surjective
        (bijective_map_diffeomorph f.toXHomeomorph.toDiffeomorph).2 _).symm
    · exact f.map_lagrangian.symm
    · rfl
  refine Eq.trans ?_ (Eq.trans key (Eq.trans hP.symm ?_))
  · refine congr (congrArg₂ βU.maslovIndexB ?_ ?_) ?_
    · rw [hpush, hT]
    · rfl
    · rfl
  · rfl

variable (F₁ : P.toFilling.GraphImage U.toFilling C₀.i)
  (F₂ : (turnFilling S φ W hW).toFilling.GraphImage U.toFilling C₀.j)
  (hF : IsCompl (range F₁.index) (range F₂.index))
  (hwU : U.weight = P.weight + (turnFilling S φ W hW).weight)
  {a : (capW W.base₀ 0).base₁.Iso Z.surface}

include hCi hCj hi hj hF hwU in
/-- **Capping off with the test filling is gluing the cobordism**, up to a homotopy of the map. -/
theorem exists_capped (hg : IsGlued U (capW W.base₀ 0) h Z a) :
    ∃ (g' : C(↥Z.toFilling.graph.supportᶜ, X))
      (hg' : ∀ z, z.1 ∈ boxSet Z.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary Z.toFilling.bare.W → g' z = Z.toFilling.map z)
      (a' : W.base₁.Iso (withMap Z g' hg').surface),
      Z.toFilling.map.HomotopicRel g'
        {z | z.1 ∈ boxSet Z.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary Z.toFilling.bare.W} ∧
      IsGlued P W f (withMap Z g' hg') a' := by
  obtain ⟨g, F, -, hbij, hm, -, -, βU, hβU, hw⟩ := hg
  let M := W.toXCobordism.xBase₀
  let T := turnFilling S φ W hW
  let τ : M.M → U.surface.toXManifold.M := C₁.toDisjointUnion.j
  have hτ : ∀ m, U.toFilling.bare.incl₁ (τ m) = C₀.j (W.toXCobordism.incl₀ m) := fun m =>
    (congrArg U.toFilling.bare.incl₁ (hCj m)).trans (C₀.incl₁_j m).symm
  have hτh : ∀ m, (capW W.base₀ 0).toXCobordism.incl₀ (h.toXHomeomorph.toDiffeomorph (τ m)) =
      M.cylinderCobordism.incl₁ m := fun m =>
    congrArg (capW W.base₀ 0).toXCobordism.incl₀ (hj m)
  have hout_i : ∀ m, U.toFilling.bare.incl₁ (C₁.toDisjointUnion.i m) =
      C₀.i (P.toFilling.bare.incl₁ m) := fun m =>
    (congrArg U.toFilling.bare.incl₁ (hCi m)).trans (C₀.incl₁_i m).symm
  have hdis : ∀ p q, C₀.i p ≠ C₀.j q := fun p q e =>
    disjoint_left.1 C₀.isCompl_range.disjoint ⟨p, rfl⟩ ⟨q, e.symm⟩
  have hcases : ∀ m : U.surface.toXManifold.M,
      (∃ p, C₁.toDisjointUnion.i p = m) ∨ ∃ q, τ q = m := fun m =>
    (Set.ext_iff.1 C₁.toDisjointUnion.isCompl_range.sup_eq_top m).2 trivial
  -- the embeddings of the cylinder and of the cobordism
  obtain ⟨u, hu₀, hu₁, D, hD, -, hu⟩ := W.toXCobordism.exists_absorbed₀
  let i₀ : M.cylinderCobordism.W → Z.toFilling.bare.W := g.j₁
  let i₁ : W.toXCobordism.W → Z.toFilling.bare.W := g.j₀ ∘ C₀.j
  have hmeet : ∀ p q, i₀ p = i₁ q ↔ ∃ m, p = M.cylinderCobordism.incl₁ m ∧
      q = W.toXCobordism.incl₀ ((XManifold.XHomeomorph.refl M).toDiffeomorph m) := fun p q => by
    constructor
    · intro e
      obtain ⟨y, hy⟩ := g.range_inter.subset ⟨⟨C₀.j q, rfl⟩, ⟨p, e⟩⟩
      have hy' : C₀.j q = U.toFilling.bare.incl₁ y := (g.isClosedEmbedding₀.injective hy).symm
      rcases hcases y with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact absurd ((hy'.trans (hout_i m)).symm) (hdis _ _)
      · refine ⟨m, g.isClosedEmbedding₁.injective ((e.trans hy.symm).trans ((g.glue _).trans
          (congrArg g.j₁ (hτh m)))), C₀.injective_j (hy'.trans (hτ m))⟩
    · rintro ⟨m, rfl, rfl⟩
      exact ((congrArg g.j₁ (hτh m)).symm.trans (g.glue (τ m)).symm).trans
        (congrArg g.j₀ (hτ m))
  obtain ⟨cU, cC, ⟨hcU, hcUi, hcU0⟩, ⟨hcC, hcCi, hcC0⟩, hseamg⟩ := exists_fitting_collars g
  have hτd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ τ := C₁.toDisjointUnion.isLocalDiffeomorph_j
  have hτi : Injective τ := C₁.toDisjointUnion.injective_j
  have hid : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (Prod.map id τ : EuclideanHalfSpace 1 × M.M → _) := fun p =>
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1).prodMap (hτd p.2)
  obtain ⟨d₁, hd₁, hdi₁, hde₁, -, ε, hε, hdc⟩ := exists_collar_lift
    (A := W.toXCobordism.toCobordism) (i := C₀.j) (c := cU ∘ Prod.map id τ) C₀.injective_j
    isOpen_univ (fun w _ => C₀.isLocalDiffeomorph_j w)
    (fun p => IsLocalDiffeomorphAt.comp _ _ (hid p) (hcU _))
    (hcUi.comp (injective_id.prodMap hτi)) (ι := W.toXCobordism.incl₀) (fun y => mem_univ _)
    (fun y => (hcU0 (τ y)).trans (hτ y))
  have hseam : ∀ m, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × M.M => if p.1 ≤ 0 then i₀ ((cC ∘ Prod.map id τ) (halfLineMk (-p.1), p.2))
        else i₁ (d₁ (halfLineMk p.1, p.2))) (0, m) := fun m => by
    let ν : ℝ × M.M → ℝ × U.bare.toXCobordism.xBase₁.M := fun p => (-p.1, τ p.2)
    have hν : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ ν (0, m) :=
      ((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph (0 : ℝ)).prodMap (hτd m)
    have hν0 : ν (0, m) = (0, τ m) := Prod.ext neg_zero rfl
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ hν (hν0 ▸ hseamg (τ m))) ?_
    have hsmall : ∀ᶠ p : ℝ × M.M in 𝓝 (0, m), |p.1| < ε :=
      (continuous_abs.comp continuous_fst).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simpa using hε))
    filter_upwards [hsmall] with p hp
    show (if -p.1 ≤ 0 then g.j₀ (cU (halfLineMk (- -p.1), τ p.2))
      else g.j₁ (cC (halfLineMk (-p.1), τ p.2))) = if p.1 ≤ 0 then _ else _
    rcases lt_trichotomy p.1 0 with ht | ht | ht
    · refine (if_neg (by linarith)).trans (Eq.trans ?_ (if_pos ht.le).symm)
      rfl
    · refine (if_pos (by linarith)).trans (Eq.trans ?_ (if_pos ht.le).symm)
      show g.j₀ (cU (halfLineMk (- -p.1), τ p.2)) = g.j₁ (cC (halfLineMk (-p.1), τ p.2))
      rw [ht, neg_zero, neg_zero]
      exact ((congrArg g.j₀ (hcU0 _)).trans (g.glue _)).trans (congrArg g.j₁ (hcC0 _).symm)
    · refine (if_pos (by linarith)).trans (Eq.trans ?_ (if_neg (not_le.2 ht)).symm)
      rw [neg_neg]
      refine congrArg g.j₀ (hdc (halfLineMk p.1, p.2) ?_).symm
      rw [halfLineCoord_mk_of_nonneg ht.le]
      exact (le_abs_self _).trans_lt hp
  obtain ⟨Φ₀, Φ₁, j₁, hj₁, hj₁c, hj₁p, hj₁r, hk₀, hk₁, hΦ₀, hΦ₁⟩ := exists_seamMap D
    Z.toFilling.bare.toCobordism (i₀ := i₀) (i₁ := i₁) g.contMDiff₁
    g.isClosedEmbedding₁.injective g.isPreserving₁
    (g.contMDiff₀.comp C₀.isLocalDiffeomorph_j.contMDiff)
    (g.isClosedEmbedding₀.injective.comp C₀.injective_j)
    (g.isPreserving₀.comp C₀.isPreserving_j
      (fun z => (g.contMDiff₀ z).mdifferentiableAt (by simp))
      fun z => (C₀.isLocalDiffeomorph_j.contMDiff z).mdifferentiableAt (by simp))
    hmeet (fun p => IsLocalDiffeomorphAt.comp _ _ (hid p) (hcC _))
    (hcCi.comp (injective_id.prodMap hτi)) hd₁ hdi₁
    (fun m => (hcC0 (τ m)).trans (hτh m)) hde₁ hseam
  -- the two embeddings
  let j₀ : P.toFilling.bare.W → Z.toFilling.bare.W := g.j₀ ∘ C₀.i
  have hj₀ : IsClosedEmbedding j₀ := g.isClosedEmbedding₀.comp
    (C₀.isLocalDiffeomorph_i.contMDiff.continuous.isClosedEmbedding C₀.injective_i)
  have hglue : ∀ m, j₀ (P.toFilling.bare.incl₁ m) =
      j₁ (W.toXCobordism.incl₀ (f.toXHomeomorph.toDiffeomorph m)) := fun m => by
    refine (congrArg g.j₀ (hout_i m).symm).trans ((g.glue _).trans
      (Eq.trans (congrArg (fun y => g.j₁ ((capW W.base₀ 0).toXCobordism.incl₀ y)) (hi m)) ?_))
    refine Eq.trans ?_ (congrArg j₁ (hD _))
    refine Eq.trans ?_ (hk₀ _).symm
    exact congrArg i₀ (hΦ₀.fst_eq_snd
      (M.cylinderCobordism.range_union ▸ Or.inl ⟨_, rfl⟩))
  have hinter : range j₀ ∩ range j₁ = range (j₀ ∘ P.toFilling.bare.incl₁) := by
    refine Subset.antisymm ?_ fun z ⟨m, hm⟩ => hm ▸ ⟨⟨_, rfl⟩, _, (hglue m).symm⟩
    rintro _ ⟨⟨p, rfl⟩, hp⟩
    rcases hj₁r.subset hp with ⟨q, hq⟩ | ⟨q, hq⟩
    · obtain ⟨y, hy⟩ := g.range_inter.subset ⟨⟨C₀.i p, rfl⟩, ⟨q, hq⟩⟩
      have hy' : C₀.i p = U.toFilling.bare.incl₁ y := (g.isClosedEmbedding₀.injective hy).symm
      rcases hcases y with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m, congrArg g.j₀ (hy'.trans (hout_i m)).symm⟩
      · exact absurd (hy'.trans (hτ m)) (hdis _ _)
    · exact absurd (g.isClosedEmbedding₀.injective hq).symm (hdis _ _)
  have hcov : range j₀ ∪ range j₁ = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases (Set.ext_iff.1 g.range_union z).2 trivial with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rcases (Set.ext_iff.1 C₀.isCompl_range.sup_eq_top y).2 trivial with ⟨p, rfl⟩ | ⟨q, rfl⟩
      exacts [Or.inl ⟨p, rfl⟩, Or.inr (hj₁r.symm.subset (Or.inr ⟨q, rfl⟩))]
    · exact Or.inr (hj₁r.symm.subset (Or.inl ⟨y, rfl⟩))
  -- the graph
  obtain ⟨K, hK⟩ := exists_graphImage_comp F₁ F (J := j₀) fun _ => rfl
  have hKbij : Bijective K.index := by
    rw [hK]
    refine hbij.comp ⟨F₁.index_injective, fun c => ?_⟩
    rcases ((Set.ext_iff.1 hF.sup_eq_top c).2 trivial : c ∈ range F₁.index ∪ range F₂.index) with
      hc | ⟨d, -⟩
    · exact hc
    · exact (show Fin 0 from d).elim0
  -- the map
  obtain ⟨v, hv₀, hv₁, hv⟩ := exists_adjustedMap D Φ₀ Φ₁ hΦ₀ hΦ₁
  have hku : ∀ q hq, Z.toFilling.map ⟨j₁ q, hq⟩ = v q := fun q hq => by
    rcases (D.range_union.symm ▸ mem_univ q : q ∈ range D.j₀ ∪ range D.j₁) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have hm' : i₀ (Φ₀ p) ∈ Z.toFilling.graph.supportᶜ := hk₀ p ▸ hq
      refine (congrArg Z.toFilling.map (Subtype.ext (hk₀ p) :
        (⟨_, hq⟩ : ↥Z.toFilling.graph.supportᶜ) = ⟨_, hm'⟩)).trans ?_
      exact (hm _ hm').trans (hv₀ p).symm
    · have hm' : i₁ (Φ₁ p) ∈ Z.toFilling.graph.supportᶜ := hk₁ p ▸ hq
      have hmU := notMem_support_of_graphImage F hm'
      have hmT := notMem_support_of_graphImage F₂ hmU
      refine (congrArg Z.toFilling.map (Subtype.ext (hk₁ p) :
        (⟨_, hq⟩ : ↥Z.toFilling.graph.supportᶜ) = ⟨_, hm'⟩)).trans ?_
      exact ((F.map_eq _ hmU hm').trans (F₂.map_eq _ hmT hmU)).trans (hv₁ p).symm
  have he₁ : IsEmpty Z.surface.toXManifold.M :=
    isEmpty_of_iso a (isEmpty_capW₁ W.base₀ 0)
  have he₀ : IsEmpty Z.toFilling.bare.base₀.M := Z.toFilling.isEmpty₀
  obtain ⟨g', hgj, hgk, hH⟩ := exists_regroupedMap hj₀ hj₁c hcov
    (s := (𝓡∂ (2 + 1)).boundary W.toXCobordism.W) (fun p q e => by
      obtain ⟨m, hm'⟩ := hinter.subset ⟨⟨p, rfl⟩, ⟨q, e.symm⟩⟩
      rw [hj₁c.injective (e.symm.trans (hm'.symm.trans (hglue m)))]
      exact W.toXCobordism.range_union ▸ Or.inl ⟨_, rfl⟩)
    (boxSet_subset_range K hKbij.2) (by
      rw [← Z.toFilling.bare.range_union]
      rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact isEmptyElim y
      · exact (he₁.false y).elim)
    (hv.trans hu) hku
  have hg' : ∀ z, z.1 ∈ boxSet Z.toFilling.graph ∪
      (𝓡∂ (2 + 1)).boundary Z.toFilling.bare.W → g' z = Z.toFilling.map z :=
    fun z hz => (hH.fst_eq_snd hz).symm
  let a' : W.base₁.Iso (withMap Z g' hg').surface :=
    ⟨emptyHomeo _ _ hW he₁, by
      have : IsEmpty W.base₁.toXManifold.M := hW
      have := subsingleton_singularCohomology_of_subsingleton ℝ
        W.base₁.toXManifold.M ℝ one_ne_zero
      exact Subsingleton.elim _ _⟩
  let G : XCobordism.Gluing P.bare.toXCobordism W.forgetTarget.toXCobordism
      (withMap Z g' hg').bare.toXCobordism (P.attachIso W f).toXHomeomorph :=
    { j₀ := j₀
      j₁ := j₁
      isClosedEmbedding₀ := hj₀
      isClosedEmbedding₁ := hj₁c
      contMDiff₀ := g.contMDiff₀.comp C₀.isLocalDiffeomorph_i.contMDiff
      contMDiff₁ := hj₁
      isPreserving₀ := g.isPreserving₀.comp C₀.isPreserving_i
        (fun z => (g.contMDiff₀ z).mdifferentiableAt (by simp))
        fun z => (C₀.isLocalDiffeomorph_i.contMDiff z).mdifferentiableAt (by simp)
      isPreserving₁ := hj₁p
      glue := hglue
      range_inter := hinter
      range_union := hcov
      base₀ := emptyHomeo _ _ P.toFilling.isEmpty₀ he₀
      base₁ := emptyHomeo _ _ hW he₁
      incl₀_comp := fun m => P.toFilling.isEmpty₀.elim m
      incl₁_comp := fun m => hW.elim m
      charMap₀ := fun _ => Subsingleton.elim _ _
      charMap₁ := fun _ => Subsingleton.elim _ _ }
  refine ⟨g', hg', a', hH, G, graphImageWithMap K hg' fun w hw => hgj w hw,
    fun m => hW.elim m, hKbij, fun q hq => hgk q hq, Submodule.map_bot _, ?_, ?_⟩
  · exact a'.map_lagrangian
  obtain ⟨βP, hβP, -⟩ := P.bare.isLagrangian₁
  refine ⟨βP, hβP, ?_⟩
  have hμ := maslovIndexB_turn f C₀ C₁ hCi hCj h hi hj hβU hβP
  have key : ∀ {z u p w μ μ' : ℤ}, u = p + w → μ = μ' → z = u + 0 - μ → z = p + w - μ' := by
    intros
    omega
  exact key hwU hμ hw

variable {V H : ExtendedHQFT X x k}
  {Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface}

/-- **Cobordisms into empty surfaces pair as test fillings**, if the scalars of closed fillings do
not see homotopies of maps. -/
theorem KeepsFillings.exists_cap (hK : KeepsFillings Φ)
    (hinv : ∀ (Z : ExtendedFilling S φ) (g : C(↥Z.toFilling.graph.supportᶜ, X))
      (h : ∀ z, z.1 ∈ boxSet Z.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary Z.toFilling.bare.W → g z = Z.toFilling.map z),
      Z.toFilling.map.HomotopicRel g
        {z | z.1 ∈ boxSet Z.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary Z.toFilling.bare.W} →
      ∀ hZ : IsEmpty Z.surface.toXManifold.M,
        closedScalar Φ (withMap Z g h) hZ = closedScalar Φ Z hZ)
    (W : WeightedXCobordism X x) (hW : IsEmpty W.base₁.toXManifold.M) :
    ∃ (n : ℤ) (T : ExtendedFilling S φ) (eT : T.surface.Iso (revSurface W.base₀)),
      ∀ (P : ExtendedFilling S φ) (f : P.surface.Iso W.base₀),
        ∃ (Z : ExtendedFilling S φ) (hZ : IsPaired Φ P f T eT n Z) (Z' : ExtendedFilling S φ)
          (a : W.base₁.Iso Z'.surface) (h' : IsEmpty Z'.surface.toXManifold.M),
          IsGlued P W f Z' a ∧ closedScalar Φ Z' h' = closedScalar Φ Z hZ.isEmpty := by
  refine ⟨0, turnFilling S φ W hW, turnIso S φ W hW, fun P f => ?_⟩
  obtain ⟨U, D₀, D₁, G₁, G₂, hi, hj, hc, hw⟩ :=
    exists_extendedFilling_sum P (turnFilling S φ W hW)
  let E := unionData W.base₀ (revSurface W.base₀) (capUnion W.base₀.toXManifold)
  obtain ⟨h, hhi, hhj⟩ := exists_iso_of_unions D₁ E f (turnIso S φ W hW)
  obtain ⟨Z, a, hg⟩ := exists_isGlued U (capW W.base₀ 0) h
  have hp : IsPaired Φ P f (turnFilling S φ W hW) (turnIso S φ W hW) 0 Z :=
    ⟨U, h, a, hg, (unionHom_eq_conjIso E f (turnIso S φ W hW) h hhi hhj
      (hK.union P _ U D₀ D₁ G₁ G₂ hi hj hc hw)).symm⟩
  obtain ⟨g', hg', a', hH, hgl⟩ := exists_capped f D₀ D₁ hi hj h hhi hhj G₁ G₂ hc hw hg
  exact ⟨Z, hp, withMap Z g' hg', a', hp.isEmpty, hgl, hinv Z g' hg' hH hp.isEmpty⟩

end ShortProofs.SurgeryHQFT

end
