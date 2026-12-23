/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Torus
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.ConstantTransition
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.Proofs.InducedBundles
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CoordinateCover
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GenusOneLines
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Coproduct
import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.MainEquivalence.CurveClasses.ConstantDegree
import Canon.Lemmas.MainEquivalence.CurveClasses.LineDegree
import Canon.StatementNotions.InducedBundle

/-!
# Deformations of bundles induced from a torus on a curve of genus one

On a curve of genus one let all root line bundles of a torus bundle have degree zero and be
non-trivial. Then they have no cohomology, so that the bundle of the group that the torus bundle
induces deforms only with the torus bundle.

## Main results

* `ClassicalLanglands.exists_gluedBundle_hom`: torus bundles are glued by points of the torus.
* `ClassicalLanglands.exists_gluedBundle_iso`: the deformations of a glued bundle are glued.
* `ClassicalLanglands.exists_inducedBundle_iso`: **the deformations are induced from the torus**.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open HopfAlgebra ClassicalLanglands.BunG AlgebraicGeometry.SplitTorus BunUnipotent
open SatakeTheory.MainEquivalence (curveGenus)
open ClassicalLanglands.Picard (TwoChartCover)
open Multiplicative (ofAdd)

namespace ClassicalLanglands

variable {k : Type u} [Field k]

/-- The inverse image of an associated bundle along a map with a right inverse. -/
theorem nonempty_pullback_associatedBundle_iso {H : Type u} [CommRing H] [HopfAlgebra k H]
    {V : FDComod.{u, u} k H} {Y Y' : Over (Spec (CommRingCat.of k))} {i : Y ⟶ Y'} {j : Y' ⟶ Y}
    (h : i ≫ j = 𝟙 Y) {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'} (m : SchemeTorsor.MapOver j Q P) :
    Nonempty ((Scheme.Modules.pullback i.left).obj (Q.associatedBundle V) ≅
      P.associatedBundle V) := by
  have := LanglandsSpectral.isIso_pullbackComparison m V
  have e : i.left ≫ j.left = 𝟙 Y.left := congrArg (·.left) h
  exact ⟨(Scheme.Modules.pullback i.left).mapIso
    (asIso (LanglandsSpectral.pullbackComparison m V)).symm ≪≫
    (Scheme.Modules.pullbackComp i.left j.left).app _ ≪≫
    (Scheme.Modules.pullbackCongr e).app _ ≪≫ (Scheme.Modules.pullbackId Y.left).app _⟩

/-- A map of bundles over an isomorphism of the bases is an isomorphism. -/
theorem isIso_of_isIso_base {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {a b : Bun X G}
    (m : a ⟶ b) [h : IsIso m.base] : IsIso m :=
  have : IsIso (Bun.toBase.map m) := h
  Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase) m

variable {Λ : Type u} [AddCommGroup Λ]

/-- The point of a split torus with given values of the characters. -/
abbrev characterPoint {A : Type u} [CommRing A] [Algebra k A] (τ : Multiplicative Λ →* A) :
    Points k (AddMonoidAlgebra k Λ) A :=
  torusPoint (AlgHom.id k (AddMonoidAlgebra k Λ)) τ

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Algebra.FinitePresentation k (AddMonoidAlgebra k Λ)]

/-- **A torus bundle is glued by a point of the torus** over the overlap of two charts. On a curve
of genus one each function there is a sum of functions on the charts, for the transition of a
non-trivial line bundle of degree zero that a character gives. -/
theorem exists_gluedBundle_hom [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hX : curveGenus X = 1)
    {a : Bun X (scheme k Λ)} (e : a.base ≅ (Spec (.of k)).asOver (Spec (.of k))) :
    ∃ (C : TwoChartCover X.hom) (τ : Multiplicative Λ →* C.toTwoChartCurve.A),
      Nonempty (gluedBundle C (constantPoint _ C (characterPoint τ)) ⟶ a) ∧
      ∀ χ, HasFibreDegree (a.torsor.associatedBundle (FDComod.character k χ)) 0 →
        ¬ Nonempty (a.torsor.associatedBundle (FDComod.character k χ) ≅
          Scheme.Modules.structureModule _) → ∀ x : C.toTwoChartCurve.A, ∃ b c,
            x = C.toTwoChartCurve.i₀ b + τ (ofAdd χ) * C.toTwoChartCurve.i₁ c := by
  let P := a.torsor.pullback (X ◁ e.inv)
  let F := P.pullback (toProdPoint X)
  let q := SchemeTorsor.MapOver.ofPullback P (toProdPoint X)
  obtain ⟨C, c, hc₀, hc₁⟩ := exists_coordinateTwoCharts F
  refine ⟨C, c.point, ?_, fun χ hd hχ x ↦ ?_⟩
  · have hq : BeilinsonDrinfeldGrassmannian.IsBaseChange F P (toProdPoint X) q.hom :=
      ⟨q.isPullback, q.act_hom⟩
    have h₀ : (c.sect₀ ≫ q.hom) ≫ P.proj = chartι C.isAffineOpen₀ ≫ toProdPoint X := by
      rw [Category.assoc, hq.isPullback.w, reassoc_of% c.sect₀_proj, hc₀]
      rfl
    have h₁ : (c.sect₁ ≫ q.hom) ≫ P.proj = chartι C.isAffineOpen₁ ≫ toProdPoint X := by
      rw [Category.assoc, hq.isPullback.w, reassoc_of% c.sect₁_proj, hc₁]
      rfl
    have hg := congrArg (· ≫ q.hom) c.transition
    simp only [Category.assoc] at hg
    rw [← Category.assoc _ F.act, ← hq.lift_act, Category.assoc] at hg
    have h : LanglandsSpectral.groupPoint (characterPoint c.point) = charPoint c.point :=
      congrArg algHomEquivSpec (AlgHom.comp_id _)
    obtain ⟨m⟩ := nonempty_gluedBundle_hom_of_points (C := C) (P := P)
      (g := characterPoint c.point) h₀ h₁
      ((congrArg (fun z ↦ CartesianMonoidalCategory.lift _ z ≫ P.act) h).trans hg.symm)
    exact ⟨m ≫ ⟨e.inv, .ofPullback _ _⟩⟩
  · have hj : fst X a.base ≫ toProdPoint X ≫ X ◁ e.inv = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [toProdPoint]
      · rw [← cancel_mono e.hom]
        exact hom_ext_asOver _ _
    obtain ⟨i⟩ := nonempty_pullback_associatedBundle_iso (V := FDComod.character k χ) hj
      (q.compOver (SchemeTorsor.MapOver.ofPullback a.torsor (X ◁ e.inv)) rfl)
    obtain ⟨t, ht⟩ := SatakeTheory.MainEquivalence.exists_hasLineDegree X.hom
      (L := F.associatedBundle (FDComod.character k χ))
      (Module.finrank_self k ▸ F.isTorsorAction.isLocallyFreeOfRank_associatedBundle _)
    obtain ⟨-, -, hL, -⟩ := id ht
    obtain rfl : t = 0 := HasFibreDegree.eq ((hL.pullback _).of_iso i)
      (e.inv.left (IsLocalRing.closedPoint k)) ((ht.hasFibreDegree a.base).of_iso i) hd
    have : Nonempty ↑(C.U₀ ⊓ C.U₁) := C.nonempty_inf
    have := Scheme.Modules.isIso_unitPullback (fst X a.base).left
    exact c.exists_eq_add hX C.isAffineOpen₀ C.isAffineOpen₁
      (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t) C.sup_eq_top hc₀ hc₁ ht
      (fun ⟨t⟩ ↦ hχ ⟨i.symm ≪≫ (Scheme.Modules.pullback _).mapIso t ≪≫
        asIso (Scheme.Modules.unitPullback _)⟩) x

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {C : TwoChartCover X.hom}

/-- **The deformations of a glued bundle are glued** by points over the dual numbers. -/
theorem exists_gluedBundle_iso [Algebra.Smooth k H] {w : Points k H (k ⊗[k] C.toTwoChartCurve.A)}
    {z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (e : z.base ≅ (Spec (.of (TrivSqZeroExt k k))).asOver (Spec (.of k)))
    (u : gluedBundle C w ⟶ z) :
    ∃ g : Points k H (TrivSqZeroExt k k ⊗[k] C.toTwoChartCurve.A),
      paramMap H C.toTwoChartCurve.A (TrivSqZeroExt.fstHom k k k) g = w ∧
        Nonempty (gluedBundle C g ≅ z) := by
  obtain ⟨T, M, v, hv⟩ := exists_model_hom C z e.inv
  have : IsIso v.base := hv ▸ inferInstance
  have := isIso_of_isIso_base v
  obtain ⟨f, φ, hφ⟩ := M.exists_map (gluedModel C w) (u ≫ inv v)
  obtain rfl := algHom_trivSqZeroExt_eq f
  obtain ⟨s₀, s₁, g, hg, -, -, hw⟩ := (TwoChartTorsor.isTransition_glue w).exists_lift
    TrivSqZeroExt.fst_surjective (TwoChartTorsor.ker_fstHom_sq k) φ
  obtain ⟨ψ, -⟩ := hg.exists_hom_of_eq (TwoChartTorsor.isTransition_glue g) (AlgHom.id k _)
    (paramMap_id g)
  let m : gluedBundle C g ⟶ M.obj := M.map (gluedModel C g) ψ
  have : IsIso m.base := by
    rw [show m.base = 𝟙 _ from algHomEquivSpec_id]
    exact IsIso.id ((Spec (.of (TrivSqZeroExt k k))).asOver (Spec (.of k)))
  have := isIso_of_isIso_base m
  exact ⟨g, hw, ⟨asIso (m ≫ v)⟩⟩

attribute [local instance] SatakeTheory.Tori.flat_hopfGroup
  SatakeTheory.Tori.locallyOfFinitePresentation_hopfGroup BorelTorus.isMonHom_algHomEquivSpec

variable {ι Y : Type*} [AddCommGroup Y] (D : CellDatum k H ι Λ Y)
  [IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom]

/-- The bundle induced from the torus bundle glued by `τ` is glued by `τ`. -/
theorem nonempty_gluedBundle_iso_inducedBundle {R : Type u} [CommRing R] [Algebra k R]
    (τ : Multiplicative Λ →* R ⊗[k] C.toTwoChartCurve.A) :
    Nonempty (gluedBundle C (D.tor τ) ≅ (StatementNotions.inducedBundle X
      (algHomEquivSpec (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ))).obj
        (gluedBundle C (characterPoint τ))) := by
  have h : DerivedGeometry.pointsPrecomp D.torus (.of k (R ⊗[k] C.toTwoChartCurve.A))
      (characterPoint τ) = D.tor τ := Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ ↦ rfl))
  exact h ▸ nonempty_gluedBundle_iso_hopfTorsor D.torus (characterPoint τ)

omit [Algebra.FinitePresentation k (AddMonoidAlgebra k Λ)] in
/-- **Deformations of bundles induced from the torus.** Let `a` be a torus bundle on a curve of
genus one all of whose root line bundles have degree zero and are not trivial. Then each first-order
deformation of the bundle that it induces is induced from a deformation of `a`. -/
theorem exists_inducedBundle_iso [Algebra.Smooth k H] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hX : curveGenus X = 1) {a : Bun X (scheme k Λ)}
    (e : a.base ≅ (Spec (.of k)).asOver (Spec (.of k)))
    (hd : ∀ i, HasFibreDegree (a.torsor.associatedBundle (FDComod.character k (D.P.root i))) 0)
    (hn : ∀ i, ¬ Nonempty (a.torsor.associatedBundle (FDComod.character k (D.P.root i)) ≅
      Scheme.Modules.structureModule _))
    {z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (e' : z.base ≅ (Spec (.of (TrivSqZeroExt k k))).asOver (Spec (.of k)))
    (u : (StatementNotions.inducedBundle X
      (algHomEquivSpec (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ))).obj a ⟶ z) :
    ∃ (b : Bun X (scheme k Λ)) (_ : a ⟶ b), Nonempty ((StatementNotions.inducedBundle X
      (algHomEquivSpec (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ))).obj b ≅ z) := by
  have : AddMonoid.FG Λ :=
    AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  have : Algebra.FinitePresentation k (AddMonoidAlgebra k Λ) := .of_finiteType.1 inferInstance
  obtain ⟨C, τ, ⟨m⟩, hτ⟩ := exists_gluedBundle_hom hX e
  let r : C.toTwoChartCurve.A →ₐ[k] k ⊗[k] C.toTwoChartCurve.A :=
    Algebra.TensorProduct.includeRight
  let τ₀ : Multiplicative Λ →* k ⊗[k] C.toTwoChartCurve.A := (r : C.toTwoChartCurve.A →* _).comp τ
  rw [show constantPoint _ C (characterPoint τ) = characterPoint τ₀ from
    pointsMap_torusPoint _ _ _] at m
  have hm : m.base = e.inv := (cancel_mono e.hom).1 (hom_ext_asOver _ _)
  have : IsIso m.base := hm ▸ inferInstanceAs (IsIso e.inv)
  have := isIso_of_isIso_base m
  -- the deformation is glued by a point of the torus
  obtain ⟨i⟩ := nonempty_gluedBundle_iso_inducedBundle D τ₀
  obtain ⟨g, hg, ⟨j⟩⟩ := exists_gluedBundle_iso e' (i.hom ≫ (StatementNotions.inducedBundle X
      (algHomEquivSpec (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ))).map m ≫ u)
  obtain ⟨τ', u₀, u₁, h, -, -, h'⟩ := exists_tor_of_fst_eq D (fun i ↦ hτ _ (hd i) (hn i))
    (hg.trans (D.map_tor _ _).symm)
  obtain ⟨n, hn⟩ := (exists_gluedBundle_hom_iff (AlgHom.id k _) (D.tor τ') g).2
    ⟨u₀, u₁, by rwa [paramMap_id]⟩
  have : IsIso n.base := by
    rw [hn.trans algHomEquivSpec_id]
    exact IsIso.id ((Spec (.of (TrivSqZeroExt k k))).asOver (Spec (.of k)))
  have := isIso_of_isIso_base n
  -- that point glues a deformation of the torus bundle
  obtain ⟨v, -⟩ := (exists_gluedBundle_hom_iff (TrivSqZeroExt.fstHom k k k) (characterPoint τ')
    (characterPoint τ₀)).2 ⟨1, 1, by
      rw [map_one, map_one, mul_one, one_mul, paramMap, pointsMap_torusPoint]
      exact congrArg _ (MonoidHom.ext h)⟩
  obtain ⟨l⟩ := nonempty_gluedBundle_iso_inducedBundle D τ'
  exact ⟨gluedBundle C (characterPoint τ'), inv m ≫ v, ⟨l.symm ≪≫ (asIso n).symm ≪≫ j⟩⟩

end ClassicalLanglands

end
