/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.Proofs.Cocharacters
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Point
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.FrameBundle
import Canon.Lemmas.SatakeTheory.Tori.Modification.DiagonalTorsor

/-!
# The components of the stack of bundles

Every bundle of a split reductive group on a curve is linked to one that is induced from a line
bundle of degree one along a cocharacter. The values of a coroot at units are products of root
elements, so two cocharacters that differ by a sum of coroots give linked bundles.

## Main results

* `ClassicalLanglands.exists_line_points`: a line bundle of degree one, trivial on two charts.
* `ClassicalLanglands.exists_line_isLinked`: **the classes of linked bundles**.
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open HopfAlgebra LanglandsTheory.BunPicard LanglandsStatement ClassicalLanglands.BunG SatakeTheory.Tori
open ClassicalLanglands.Picard (TwoChartCover specOver)
open LanglandsSpectral (groupPoint)
open DerivedGeometry (pointsPrecomp)

universe u

/-- A point of the multiplicative group, moved along a cocharacter. -/
theorem HopfAlgebra.CellDatum.exists_pointsPrecomp_eq_tor {k H R : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing R] [Algebra k R] {ι M : Type*} {Λ : Type u} [AddCommGroup Λ]
    [AddCommGroup M] (D : CellDatum k H ι Λ M) (z : Points k (AddMonoidAlgebra k ℤ) R) :
    ∃ u : Rˣ, ∀ y : Λ →+ ℤ, pointsPrecomp ((AddMonoidAlgebra.mapDomainBialgHom k y).comp D.torus)
      (.of k R) z = D.tor (cocharacterPoint y.toIntLinearMap u) := by
  let f : Multiplicative ℤ →* R := (z.toAlgHom : AddMonoidAlgebra k ℤ →* R).comp
    (AddMonoidAlgebra.of k ℤ)
  refine ⟨f.toHomUnits (.ofAdd 1), fun y ↦ ?_⟩
  have h : z.toAlgHom.comp (AddMonoidAlgebra.mapDomainBialgHom k y : _ →ₐ[k] _) =
      AddMonoidAlgebra.lift k R Λ
        (cocharacterPoint y.toIntLinearMap (f.toHomUnits (.ofAdd 1))) := by
    ext x
    have : f (.ofAdd (y x)) = ((f.toHomUnits (.ofAdd 1)) ^ (y x) : Rˣ) := by
      rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
      rfl
    simpa [f, cocharacterPoint] using this
  refine Units.ext (WithConv.ofConv_injective (Eq.trans ?_ (Points.toAlgHom_ofAlgHom
    ((AddMonoidAlgebra.lift k R Λ (cocharacterPoint y.toIntLinearMap
      (f.toHomUnits (.ofAdd 1)))).comp (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ))).symm))
  rw [← h]
  rfl


namespace HopfAlgebra.CellDatum

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {ι Λ M : Type*} [AddCommGroup Λ] [AddCommGroup M] (D : CellDatum k H ι Λ M)

/-- The torus point of a sum of cocharacters. -/
theorem tor_cocharacterPoint_add (y y' : Λ →ₗ[ℤ] ℤ) (u : Rˣ) :
    D.tor (cocharacterPoint (y + y') u) =
      D.tor (cocharacterPoint y u) * D.tor (cocharacterPoint y' u) := by
  rw [tor, tor, tor, ← torusPoint_mul]
  congr 1
  ext x
  simp [cocharacterPoint, zpow_add]

/-- The torus point of the cocharacter zero is the unit. -/
theorem tor_cocharacterPoint_zero (u : Rˣ) : D.tor (cocharacterPoint (0 : Λ →ₗ[ℤ] ℤ) u) = 1 := by
  have := D.tor_cocharacterPoint_add 0 0 u
  rwa [add_zero, left_eq_mul] at this

/-- The values of sums of coroots at units are elementary. -/
theorem tor_cocharacterPoint_mem_elementary {y : Λ →ₗ[ℤ] ℤ}
    (hy : y ∈ AddSubgroup.closure (Set.range D.P.coroot')) (u : Rˣ) :
    D.tor (cocharacterPoint y u) ∈ D.elementary R := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact D.cotor_mem_elementary i u
  | zero => exact D.tor_cocharacterPoint_zero u ▸ one_mem _
  | add y y' _ _ hy hy' => exact D.tor_cocharacterPoint_add y y' u ▸ mul_mem hy hy'
  | neg y _ hy =>
    refine (mul_mem_cancel_right hy).1 ?_
    rw [← tor_cocharacterPoint_add, neg_add_cancel, tor_cocharacterPoint_zero]
    exact one_mem _

end HopfAlgebra.CellDatum

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- **A line bundle of degree one that is trivial on two charts.** -/
theorem exists_line_points : ∃ (C : TwoChartCover X.hom)
    (L : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k ℤ)) (X ⊗ specOver k k))
    (σ₀ : (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) ⟶ L.tot)
    (σ₁ : (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ L.tot),
    HasFibreDegree (SchemeTorsor.characterLine L) 1 ∧ σ₀ ≫ L.proj = C.ι₀ ≫ toProdPoint X ∧
      σ₁ ≫ L.proj = C.ι₁ ≫ toProdPoint X := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨χ⟩ := C.toTwoChartCurve.infinite_point.nonempty
  let a : specOver k k ⟶ (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) :=
    algHomEquivSpec (χ.comp C.toTwoChartCurve.i₀)
  let x : PUnit.{u + 1} → (specOver k k ⟶ X) := fun _ ↦ a ≫ C.ι₀
  let p : (specOver k k).left := (⊥ : PrimeSpectrum k)
  have hp (p' : (specOver k k).left) : p' = p := Subsingleton.elim (α := PrimeSpectrum k) _ _
  obtain ⟨D, hD⟩ := exists_diagonalTorsor X
  let L := D.atPoint (x ⟨⟩)
  let q : (X ⊗ specOver k k).left := (lift (x ⟨⟩) (𝟙 _)).left p
  have hq (y : (X ⊗ specOver k k).left) (hy : y ∉ graphsComplementOpens x) : y = q := by
    rw [mem_graphsComplementOpens] at hy
    push Not at hy
    obtain ⟨-, p', rfl⟩ := hy
    rw [hp p']
    rfl
  obtain ⟨V, s, hqV, hs, hu⟩ := L.exists_isUnit_lineFun q
  have hx : x ⟨⟩ ≫ toProdPoint X = lift (x ⟨⟩) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact ((Category.assoc _ _ _).trans ((congrArg (x ⟨⟩ ≫ ·) (lift_fst _ _)).trans
        (Category.comp_id _))).trans (lift_fst _ _).symm
    · exact hom_ext_asOver _ _
  let W₀ : X.left.Opens := (toProdPoint X).left ⁻¹ᵁ graphsComplementOpens x
  let W₁ : X.left.Opens := (toProdPoint X).left ⁻¹ᵁ V
  have hW₀ : Nonempty W₀ := by
    refine ⟨⟨C.ι₀.left (⊥ : PrimeSpectrum C.toTwoChartCurve.A₀), ?_⟩⟩
    by_contra h
    have h₁ : (⊥ : PrimeSpectrum C.toTwoChartCurve.A₀) = a.left p := by
      have : IsOpenImmersion C.ι₀.left := C.isOpenPair_ι.left
      refine C.ι₀.left.injective ?_
      have e₁ : toProdPoint X ≫ fst X (specOver k k) = 𝟙 X := lift_fst _ _
      have e₂ : lift (x ⟨⟩) (𝟙 _) ≫ fst X (specOver k k) = x ⟨⟩ := lift_fst _ _
      have h' := congrArg (fst X (specOver k k)).left (hq _ h)
      change (toProdPoint X ≫ fst X (specOver k k)).left _ =
        (lift (x ⟨⟩) (𝟙 _) ≫ fst X (specOver k k)).left p at h'
      rwa [e₁, e₂] at h'
    have h₂ : C.toTwoChartCurve.t - algebraMap k _ (χ (C.toTwoChartCurve.i₀ C.toTwoChartCurve.t)) ∈
        (⊥ : PrimeSpectrum C.toTwoChartCurve.A₀).asIdeal := by
      rw [h₁]
      change χ (C.toTwoChartCurve.i₀ _) ∈ (⊥ : PrimeSpectrum k).asIdeal
      simp
    refine C.toTwoChartCurve.transcendental₀ ?_
    rw [sub_eq_zero.1 h₂]
    exact isAlgebraic_algebraMap _
  have hW₁ : Nonempty W₁ := ⟨⟨(x ⟨⟩).left p, by
    change (x ⟨⟩ ≫ toProdPoint X).left p ∈ V
    rwa [hx]⟩⟩
  have hW : W₀ ⊔ W₁ = ⊤ := top_unique fun y _ ↦ by
    by_cases h : (toProdPoint X).left y ∈ graphsComplementOpens x
    · exact .inl h
    · exact .inr (show (toProdPoint X).left y ∈ V from hq _ h ▸ hqV)
  obtain ⟨C', h₀, h₁⟩ := Picard.exists_twoChartCover_le X.hom hW
  obtain ⟨l, hl⟩ := exists_comp_eq_of_isOpenImmersion (graphsComplementι x)
    (C'.ι₀ ≫ toProdPoint X) (by
      rintro _ ⟨z, rfl⟩
      exact ⟨⟨_, h₀ (C'.isAffineOpen₀.range_fromSpec.le ⟨z, rfl⟩)⟩, rfl⟩)
  obtain ⟨σ₁, ⟨hσ₁, -⟩, -⟩ := SchemeTorsor.existsUnique_point_of_isUnit hu
    (C'.ι₁ ≫ toProdPoint X) (fun z _ ↦ h₁ (C'.isAffineOpen₁.range_fromSpec.le ⟨z, rfl⟩)) 1
  exact ⟨C', L, l ≫ D.atPointSection x, σ₁,
    (isDegreeClass_atPoint hD (x ⟨⟩)).hasFibreDegree rfl,
    (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (D.atPointSection_proj x)).trans hl), hσ₁⟩

variable {X} {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]

/-- The trivial bundle is glued by the unit. -/
theorem nonempty_gluedBundle_one_hom (C : TwoChartCover X.hom) :
    Nonempty (gluedBundle C (constantPoint H C 1) ⟶
      (⟨specOver k k, SchemeTorsor.trivial _ _⟩ : Bun X (hopfGroup k H))) := by
  let P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver k k) := SchemeTorsor.trivial _ _
  let s : X ⟶ P.tot :=
    toProdPoint X ≫ CartesianMonoidalCategory.lift (𝟙 _) (toUnit _ ≫ MonObj.one)
  have hs : s ≫ P.proj = toProdPoint X :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans (Category.comp_id _))
  refine nonempty_gluedBundle_hom_of_points (P := P) (σ₀ := C.ι₀ ≫ s) (σ₁ := C.ι₁ ≫ s)
    ((Category.assoc _ _ _).trans (congrArg (C.ι₀ ≫ ·) hs))
    ((Category.assoc _ _ _).trans (congrArg (C.ι₁ ≫ ·) hs)) ?_
  rw [groupPoint, Units.val_one, algHomEquivSpec_one, P.action.act_one_point,
    C.isPullback_ι.w_assoc]

variable (X) {ι M : Type*} {Λ : Type u} [AddCommGroup Λ] [AddCommGroup M] (D : CellDatum k H ι Λ M)

/-- **The classes of linked bundles**: for some line bundle of degree one, every bundle is linked to
one from a cocharacter, cocharacters that differ by coroots give linked bundles, and the cocharacter
zero gives the trivial bundle. -/
theorem exists_line_isLinked [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [AddMonoid.FG Λ]
    [Module.Free ℤ Λ] (hH : HopfAlgebra.IsReductive k H) :
    ∃ L : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k ℤ)) (X ⊗ specOver k k),
      (∀ P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver k k), ∃ y : Λ →+ ℤ,
        IsLinked Bun.toBase ⟨specOver k k, P⟩ (cocharacterBundle D L y)) ∧
      (∀ y y' : Λ →+ ℤ,
        y'.toIntLinearMap - y.toIntLinearMap ∈ AddSubgroup.closure (Set.range D.P.coroot') →
          IsLinked Bun.toBase (cocharacterBundle D L y) (cocharacterBundle D L y')) ∧
      IsLinked Bun.toBase (cocharacterBundle D L 0) ⟨specOver k k, SchemeTorsor.trivial _ _⟩ := by
  obtain ⟨C, L, σ₀, σ₁, hL, h₀, h₁⟩ := exists_line_points X
  obtain ⟨g, hg, -⟩ := L.existsUnique_act (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ σ₀)
    (algHomEquivSpec C.toTwoChartCurve.i₁ ≫ σ₁) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₀).trans ((C.isPullback_ι.w_assoc (toProdPoint X)).trans
        ((congrArg (_ ≫ ·) h₁.symm).trans (Category.assoc _ _ _).symm))))
  obtain ⟨z, rfl⟩ : ∃ z : Points k (AddMonoidAlgebra k ℤ) C.toTwoChartCurve.A,
      groupPoint z = g := by
    obtain ⟨f, rfl⟩ := algHomEquivSpec.surjective g
    exact ⟨Points.ofAlgHom k _ f, congrArg algHomEquivSpec (Points.toAlgHom_ofAlgHom f)⟩
  obtain ⟨u, hu⟩ := D.exists_pointsPrecomp_eq_tor z
  have h (y : Λ →+ ℤ) : Nonempty (gluedBundle C (constantPoint H C
      (D.tor (cocharacterPoint y.toIntLinearMap u))) ⟶ cocharacterBundle D L y) := by
    let π := (AddMonoidAlgebra.mapDomainBialgHom k y).comp D.torus
    have e := lift_toHopfTorsor π L hg
    rw [← hu y]
    exact nonempty_gluedBundle_hom_of_points (P := hopfTorsor π L) (σ₀ := σ₀ ≫ toHopfTorsor π L)
      (σ₁ := σ₁ ≫ toHopfTorsor π L)
      ((Category.assoc _ _ _).trans ((congrArg (σ₀ ≫ ·) (toHopfTorsor_proj π L)).trans h₀))
      ((Category.assoc _ _ _).trans ((congrArg (σ₁ ≫ ·) (toHopfTorsor_proj π L)).trans h₁))
      ((congrArg (fun w ↦ CartesianMonoidalCategory.lift w _ ≫ _) (Category.assoc _ _ _).symm).trans
        (e.trans (Category.assoc _ _ _)))
  refine ⟨L, fun P ↦ exists_isLinked_cocharacter D hH P hL, fun y y' hy ↦ ?_, ?_⟩
  · obtain ⟨m⟩ := h y
    obtain ⟨m'⟩ := h y'
    refine (isLinked_of_hom m).2.trans (Relation.ReflTransGen.trans ?_ (isLinked_of_hom m').1)
    have := D.tor_cocharacterPoint_add (y'.toIntLinearMap - y.toIntLinearMap) y.toIntLinearMap u
    rw [sub_add_cancel] at this
    rw [this, map_mul]
    exact (isLinked_gluedBundle_mul D (D.pointsMap_mem_elementary _
      (D.tor_cocharacterPoint_mem_elementary hy u)) _).2
  · obtain ⟨m⟩ := h 0
    obtain ⟨m'⟩ := nonempty_gluedBundle_one_hom (H := H) C
    rw [show (0 : Λ →+ ℤ).toIntLinearMap = 0 from rfl, D.tor_cocharacterPoint_zero] at m
    exact (isLinked_of_hom m).2.trans (isLinked_of_hom m').1

end ClassicalLanglands
