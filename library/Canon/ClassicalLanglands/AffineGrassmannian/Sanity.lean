/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.ClassicalLanglands.LoopQuotient.Sanity
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.AffineGroupDisc
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.LocalLoops
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.TwoTrivialisations
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.UniformizerChange
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.Models.FurtherNotions.AffineGrassmannian.LineSections

/-!
# Tests for the affine Grassmannian of trivialised torsors

Distinct cosets of loops give distinct classes, a loop being recovered from the trivialisation, and
for a smooth group every class comes from a coset étale locally.  For `𝔾_m` the powers of `t` are
distinct points, and for `𝔾_a` the points of loops are the Laurent series modulo the power series.

For an affine group scheme over a field restriction to the disc at a rational point is bijective,
and loops are the torsors with a trivialisation away from the point and one on the disc.  Both hold
for group schemes over the curve as well, which may vary along it.  On the affine line restriction
to the disc at `0` turns the coordinate `x` into `t` and `r / x` into `r t⁻¹`, and another
uniformiser changes it by an automorphism of the disc.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits WithConv HopfAlgebra
open scoped MonObj PowerSeries LaurentPolynomial

namespace AlgebraicGeometry.AffineGrassmannianTests

open FurtherNotions.TorsorGluing

section Cosets

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

omit [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom] in
/-- Loops are the maps from the punctured disc to the group. -/
theorem loopSection_bijective (R : CommAlgCat.{u} k) : Function.Bijective (loopSection k H R) := by
  refine ⟨fun p q h => Units.ext (WithConv.ofConv_injective (algHomEquivSpec.injective h)),
    fun s => ⟨Points.ofAlgHom k H (algHomEquivSpec.symm s), ?_⟩⟩
  exact (congrArg algHomEquivSpec (AlgHom.ext fun _ => rfl)).trans
    (algHomEquivSpec.apply_symm_apply s)

/-- Two loops give one class of trivialised torsors exactly when they differ by an arc on the
right. -/
theorem loopTorsorClass_eq_iff (R : CommAlgCat.{u} k) (g g' : LoopGroup k H R) :
    loopTorsorClass k H R g = loopTorsorClass k H R g' ↔
      ∃ a : ArcGroup k H R, g * ArcGroup.toLoopGroup k H R a = g' := by
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ => ha ▸ (loopTorsorClass_mul k H R g a).symm⟩
  obtain ⟨s, hs⟩ := TrivialisedTorsor.toClass_ofSection_eq_iff.1 h
  let f : H →ₐ[k] PowerSeries R := algHomEquivSpec.symm s
  let b : ArcGroup k H R := Points.ofAlgHom k H f
  have hb : (algHomEquivSpec b.val.ofConv : discOver k R ⟶ _) = s :=
    (congrArg algHomEquivSpec (show b.val.ofConv = f from AlgHom.ext fun _ => rfl)).trans
      (algHomEquivSpec.apply_symm_apply s)
  rw [← hb, ← loopSection_toLoopGroup, ← loopSection_mul] at hs
  refine ⟨b⁻¹, ?_⟩
  rw [map_inv, eq_comm, ← inv_inj, mul_inv_rev, inv_inv]
  exact ((loopSection_bijective k H R).1 hs).symm

/-- The map from cosets to classes is injective in every algebra. -/
theorem cosetToTorsorGrassmannian_injective (R : CommAlgCat.{u} k) :
    Function.Injective ((cosetToTorsorGrassmannian k H).app R) := by
  rintro ⟨c⟩ ⟨d⟩ h
  induction c using Quotient.inductionOn' with
  | h g =>
    induction d using Quotient.inductionOn' with
    | h g' =>
      obtain ⟨a, ha⟩ := (loopTorsorClass_eq_iff k H R g g').1 h
      refine congrArg ULift.up (Quotient.sound' (QuotientGroup.leftRel_apply.2 ⟨a, ?_⟩))
      rw [← ha, inv_mul_cancel_left]

/-- The class of `g` has a trivialisation that `g` moves to the unit section: the unit of the
trivial torsor corresponds to `g`. -/
theorem cosetToTorsorGrassmannian_translate (R : CommAlgCat.{u} k) (g : LoopGroup k H R) :
    ∃ a : TrivialisedTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
        (puncturedDiscInclusion k R),
      a.toClass = (cosetToTorsorGrassmannian k H).app R
          (ULift.up (AffineGrassmannian.ofLoop k H R g)) ∧
        ∃ s : discOver k R ⟶ a.torsor.tot, s ≫ a.torsor.proj = 𝟙 _ ∧
          lift a.triv (loopSection k H R g) ≫ a.torsor.act = puncturedDiscInclusion k R ≫ s := by
  refine ⟨TrivialisedTorsor.ofSection (puncturedDiscInclusion k R) (loopSection k H R g⁻¹), rfl,
    lift (𝟙 _) 1, lift_fst _ _, ?_⟩
  suffices h : ∀ (j : puncturedDiscOver k R ⟶ discOver k R)
      (p q : puncturedDiscOver k R ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))),
      p * q = 1 →
      lift (lift j p) q ≫ lift (fst (discOver k R ⊗
          (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) _ ≫ fst _ _)
        ((fst (discOver k R ⊗ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) _ ≫
          snd _ _) * snd _ _) = j ≫ lift (𝟙 _) 1 from
    h _ _ _ (by
      rw [← loopSection_mul, inv_mul_cancel]
      exact algHomEquivSpec_one)
  intro j p q hpq
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.comp_one, hpq]

/-- The unit loop gives the trivial torsor with its unit section. -/
theorem cosetToTorsorGrassmannian_one (R : CommAlgCat.{u} k) :
    (cosetToTorsorGrassmannian k H).app R (ULift.up (AffineGrassmannian.ofLoop k H R 1)) =
      TrivialisedTorsor.Class.unit _ (puncturedDiscInclusion k R) := by
  refine congrArg (fun s => (TrivialisedTorsor.ofSection _ s).toClass) ?_
  rw [inv_one]
  exact algHomEquivSpec_one

/-- A change of parameters acts on the coefficients of the loop. -/
theorem torsorGrassmannian_map_coset {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (g : LoopGroup k H R) :
    (torsorGrassmannian _).map φ
        ((cosetToTorsorGrassmannian k H).app R (ULift.up (AffineGrassmannian.ofLoop k H R g))) =
      (cosetToTorsorGrassmannian k H).app S
        (ULift.up (AffineGrassmannian.ofLoop k H S ((loopGroupPresheaf k H).map φ g))) :=
  map_loopTorsorClass k H φ g

end Cosets

section MultiplicativeGroup

variable (F : Type u) [Field F]

instance : Algebra.FinitePresentation F F[T;T⁻¹] :=
  Algebra.FinitePresentation.of_finiteType.1 inferInstance

/-- For `𝔾_m` over a field the powers of `t` give pairwise distinct points of the affine
Grassmannian. -/
theorem cosetToTorsorGrassmannian_gm_injective :
    Function.Injective fun n : ℤ => (cosetToTorsorGrassmannian F F[T;T⁻¹]).app
      (CommAlgCat.of F F) (ULift.up (AffineGrassmannian.ofLoop F F[T;T⁻¹] F
        (gmPointOfUnit F (LaurentSeries F) (LaurentSeries.singleUnit F n)))) :=
  fun _ _ h => (LoopQuotientTests.loopCosetFunctor_gm_bijective F).1
    (congrArg ULift.down (cosetToTorsorGrassmannian_injective F F[T;T⁻¹] _ h))

/-- The affine Grassmannian of `𝔾_m` has more than one point. -/
theorem nontrivial_torsorGrassmannian_gm :
    Nontrivial ((torsorGrassmannian
      ((Spec (CommRingCat.of F[T;T⁻¹])).asOver (Spec (CommRingCat.of F)))).obj
        (CommAlgCat.of F F)) :=
  ⟨⟨_, _, fun h => zero_ne_one (cosetToTorsorGrassmannian_gm_injective F (a₁ := 0) (a₂ := 1) h)⟩⟩

end MultiplicativeGroup

section Smooth

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

/-- For a smooth group every point of the affine Grassmannian comes from a coset after an étale
extension of the coefficients. -/
theorem cosetToTorsorGrassmannian_locally_surjective [Infinite k] {R : CommAlgCat.{u} k}
    (c : (torsorGrassmannian ((Spec (.of H)).asOver (Spec (CommRingCat.of k)))).obj R) :
    ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S), φ.hom.toRingHom.Etale ∧
      φ.hom.toRingHom.FaithfullyFlat ∧
        ∃ a, (cosetToTorsorGrassmannian k H).app S a = (torsorGrassmannian _).map φ c := by
  obtain ⟨S, φ, g, h, h', hg⟩ := FurtherNotions.LoopTests.exists_etale_map_eq_coset R c
  exact ⟨S, φ, h, h', ULift.up (AffineGrassmannian.ofLoop k H S g), hg.symm⟩

/-- For a smooth group the map from loops to the affine Grassmannian is formally smooth: over a
nilpotent thickening a point comes from a loop that extends a given one. -/
theorem cosetToTorsorGrassmannian_formallySmooth {R R₀ : CommAlgCat.{u} k} (φ : R ⟶ R₀)
    (hφ : Function.Surjective φ.hom) (hn : IsNilpotent (RingHom.ker φ.hom.toRingHom))
    (c : (torsorGrassmannian ((Spec (.of H)).asOver (Spec (CommRingCat.of k)))).obj R)
    (g₀ : LoopGroup k H R₀) (h : (torsorGrassmannian _).map φ c =
      (cosetToTorsorGrassmannian k H).app R₀ (ULift.up (AffineGrassmannian.ofLoop k H R₀ g₀))) :
    ∃ g : LoopGroup k H R, (loopGroupPresheaf k H).map φ g = g₀ ∧
      c = (cosetToTorsorGrassmannian k H).app R (ULift.up (AffineGrassmannian.ofLoop k H R g)) :=
  FurtherNotions.LoopTests.exists_loop_of_isNilpotent φ hφ hn c g₀ h

/-- For a smooth group the points over an algebraically closed field `k` are the cosets
`G(k((t)))/G(k⟦t⟧)`. -/
theorem cosetToTorsorGrassmannian_bijective [IsAlgClosed k] :
    Function.Bijective ((cosetToTorsorGrassmannian k H).app (CommAlgCat.of k k)) :=
  ⟨cosetToTorsorGrassmannian_injective k H _, cosetToTorsorGrassmannian_surjective⟩

end Smooth

/-- For a flat affine group scheme restriction to the disc at a rational point is bijective: away
from the disc nothing is lost or added. -/
theorem restrictToDisc_bijective {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] (R : CommAlgCat.{u} k) :
    Function.Bijective ((restrictToDisc G ht).app R) :=
  (glues_disc ht R G).pullback_bijective (puncturedDiscMapOver_comp ht R)

/-- A torsor on `Y` with a trivialisation `β` over `U` and a trivialisation `α` over `D` is glued by
the point `g = β α⁻¹` of the group on `D'`: there the section `α` is `g` times the section `β`. -/
structure IsGluedBy {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y U D D' : Over B} {j : U ⟶ Y}
    (v : D' ⟶ U) (l : D' ⟶ D) (i : D ⟶ Y) (g : D' ⟶ G) (β : TrivialisedTorsor G j)
    (α : D ⟶ β.torsor.tot) : Prop where
  proj : α ≫ β.torsor.proj = i
  act : lift (v ≫ β.triv) g ≫ β.torsor.act = l ≫ α

section AwayFromPoint

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

/-- The local ring of `X` at the point `x`. -/
abbrev localRing : CommRingCat := X.left.presheaf.stalk (ratPointImage x)

variable [IsSeparated X.hom] (R : CommAlgCat.{u} k)

/-- The complement of `x × Spec R` in `X × Spec R`. -/
abbrev awayFrom : Over (Spec (CommRingCat.of k)) :=
  Over.mk ((punctureAt x (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))).ι ≫
    (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))).hom)

/-- The inclusion of the complement. -/
abbrev awayFromInclusion :
    awayFrom x R ⟶ X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
  openInclusion (punctureAt x _)

/-- The torsors on `X × Spec R` under the group with functions `H`, trivialised away from `x`. -/
abbrev TorsorAwayFrom (H : Type u) [CommRing H] [HopfAlgebra k H] : Type (u + 1) :=
  TrivialisedTorsor ((Spec (.of H)).asOver (Spec (CommRingCat.of k))) (awayFromInclusion x R)

end AwayFromPoint

section Loops

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : localRing x}
  (ht : IsUniformizerAt x t) {R : CommAlgCat.{u} k} (g : LoopGroup k H R)

/-- A torsor on `X × Spec R` with a trivialisation away from the point and one on the disc is glued
by the loop `g`. -/
abbrev IsGluedByLoop (β : TorsorAwayFrom x R H) (α : discOver k R ⟶ β.torsor.tot) : Prop :=
  IsGluedBy (puncturedDiscMapOver R ht) (puncturedDiscInclusion k R) (discMapOver ht R)
    (loopSection k H R g) β α

/-- **Every loop glues a torsor**, unique up to a unique isomorphism. -/
theorem exists_isGluedByLoop [LocallyOfFiniteType X.hom] [Algebra.FinitePresentation k H] :
    ∃ β α, IsGluedByLoop ht g β α ∧ ∀ β' α', IsGluedByLoop ht g β' α' →
      ∃! e : β.torsor ≅ β'.torsor, β.triv ≫ e.hom.hom = β'.triv ∧ α ≫ e.hom.hom = α' :=
  have := StatementNotions.isAffineHom_asOver k H
  have ⟨β, α, hα, h⟩ := (glues_disc ht R _).exists_sections (loopSection k H R g)
  ⟨β, α, ⟨hα, h⟩, fun _ _ h' => (glues_disc ht R _).existsUnique_iso hα h'.proj h h'.act⟩

variable {ht g} {β : TorsorAwayFrom x R H} {α : discOver k R ⟶ β.torsor.tot}

/-- A torsor trivialised away from the point and on the disc is glued by exactly one loop. -/
theorem existsUnique_isGluedByLoop (hα : α ≫ β.torsor.proj = discMapOver ht R) :
    ∃! g : LoopGroup k H R, IsGluedByLoop ht g β α := by
  obtain ⟨g, hg, hg'⟩ := existsUnique_translate β.triv_proj hα (puncturedDiscMapOver_comp ht R)
  obtain ⟨g, rfl⟩ := (loopSection_bijective k H R).2 g
  exact ⟨g, ⟨hα, hg⟩, fun g' h => (loopSection_bijective k H R).1 (hg' _ h.act)⟩

/-- The loop is natural in the algebra. -/
theorem IsGluedByLoop.map {S : CommAlgCat.{u} k} (φ : R ⟶ S) (h : IsGluedByLoop ht g β α) :
    ∃ α', α' ≫ β.torsor.pullbackFst (X ◁ parameterMap φ) = discOverMap φ ≫ α ∧
      IsGluedByLoop ht ((loopGroupPresheaf k H).map φ g)
        (β.pullback (X ◁ parameterMap φ) (punctureMap x (parameterMap φ)) (punctureMap_comp _))
        α' := by
  have ⟨α', h₁, h₂, h₃⟩ := exists_section_pullback (punctureMap_comp (x := x) (parameterMap φ))
    (discOverMap_discMapOver ht φ) (hom_ext_punctureAt ?_) (puncturedDiscOverMap_comp φ)
    (puncturedDiscMapOver_comp ht S) h.proj h.act
  · exact ⟨α', h₂, h₁, puncturedDiscOverMap_loopSection k H φ g ▸ h₃⟩
  · rw [Category.assoc, Category.assoc, puncturedDiscMapOver_comp, punctureMap_comp,
      ← Category.assoc, ← Category.assoc, puncturedDiscOverMap_comp, puncturedDiscMapOver_comp,
      Category.assoc, Category.assoc, discOverMap_discMapOver]

/-- A torsor glued by a loop restricts to the coset of the loop. -/
theorem IsGluedByLoop.restrictToDisc_eq [Algebra.FinitePresentation k H]
    (h : IsGluedByLoop ht g β α) : (restrictToDisc _ ht).app R β.toClass =
      (cosetToTorsorGrassmannian k H).app R (ULift.up (AffineGrassmannian.ofLoop k H R g)) := by
  refine (toClass_pullback_eq h.proj h.act (puncturedDiscMapOver_comp ht R)).trans
    (congrArg (fun s => (TrivialisedTorsor.ofSection _ s).toClass) (inv_eq_of_mul_eq_one_right ?_))
  rw [← loopSection_mul, mul_inv_cancel]
  exact algHomEquivSpec_one

end Loops

/-! The group scheme may vary along the curve `X`: it may live over any scheme `B` to which `X`
maps, such as `X` itself. -/

section GroupOverCurve

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : localRing x} (ht : IsUniformizerAt x t)
  {B : Scheme.{u}} (γ : X.left ⟶ B) (R : CommAlgCat.{u} k)

variable (X) in
/-- The family `X × Spec R`, over `B`. -/
abbrev familyOver : Over B :=
  Over.mk ((fst X (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))).left ≫ γ)

variable (x) in
/-- The complement of the point in the family, over `B`. -/
abbrev complementOver :
    Over.mk ((punctureAt x _).ι ≫ (familyOver X γ R).hom) ⟶ familyOver X γ R :=
  Over.homMk (punctureAt x _).ι

/-- The disc at the point, over `B`. -/
abbrev disc : Over B :=
  Over.mk ((discMapOver ht R).left ≫ (familyOver X γ R).hom)

/-- The punctured disc, over `B`. -/
abbrev puncturedDisc : Over B :=
  Over.mk ((puncturedDiscInclusion k R).left ≫ (disc ht γ R).hom)

/-- The disc at the point in the family, over `B`. -/
abbrev discInFamily : disc ht γ R ⟶ familyOver X γ R :=
  Over.homMk (discMapOver ht R).left

/-- The punctured disc in the disc, over `B`. -/
abbrev puncturedInDisc : puncturedDisc ht γ R ⟶ disc ht γ R :=
  Over.homMk (puncturedDiscInclusion k R).left

/-- The punctured disc in the complement of the point, over `B`. -/
abbrev puncturedInComplement :
    puncturedDisc ht γ R ⟶ Over.mk ((punctureAt x _).ι ≫ (familyOver X γ R).hom) :=
  Over.homMk (puncturedDiscMapOver R ht).left (by
    simpa using congr(($(puncturedDiscMapOver_comp ht R)).left ≫ (familyOver X γ R).hom))

theorem puncturedInComplement_comp : puncturedInComplement ht γ R ≫ complementOver x γ R =
    puncturedInDisc ht γ R ≫ discInFamily ht γ R :=
  Over.OverMorphism.ext congr(($(puncturedDiscMapOver_comp ht R)).left)

/-- For a group scheme over `k` the classes of torsors on the family trivialised away from the point
are the points of the Grassmannian at the point. -/
theorem pointGrassmannian_obj (G : Over (Spec (CommRingCat.of k))) [GrpObj G] :
    (pointGrassmannian x G).obj R = TrivialisedTorsor.Class G (complementOver x X.hom R) :=
  rfl

variable (G : Over B) [GrpObj G] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] [LocallyOfFiniteType X.hom]

/-- For a flat affine group scheme over `B` torsors trivialised away from the point are the same as
torsors on the disc trivialised on the punctured disc. -/
theorem pullback_disc_bijective :
    Function.Bijective fun c : TrivialisedTorsor.Class G (complementOver x γ R) =>
      c.pullback (discInFamily ht γ R) (puncturedInComplement ht γ R)
        (puncturedInComplement_comp ht γ R) :=
  (glues_disc_over ht R (familyOver X γ R).hom G).pullback_bijective _

variable {G} (g : puncturedDisc ht γ R ⟶ G)

omit [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  [LocallyOfFiniteType X.hom] in
/-- A torsor on the family with a trivialisation away from the point and one on the disc is glued by
the point `g` of the group on the punctured disc. -/
abbrev IsGluedInFamily (β : TrivialisedTorsor G (complementOver x γ R))
    (α : disc ht γ R ⟶ β.torsor.tot) : Prop :=
  IsGluedBy (puncturedInComplement ht γ R) (puncturedInDisc ht γ R) (discInFamily ht γ R) g β α

/-- Every point of the group on the punctured disc glues a torsor, unique up to a unique
isomorphism. -/
theorem exists_isGluedInFamily :
    ∃ β α, IsGluedInFamily ht γ R g β α ∧ ∀ β' α', IsGluedInFamily ht γ R g β' α' →
      ∃! e : β.torsor ≅ β'.torsor, β.triv ≫ e.hom.hom = β'.triv ∧ α ≫ e.hom.hom = α' :=
  have H := glues_disc_over ht R (familyOver X γ R).hom G
  have ⟨β, α, hα, h⟩ := H.exists_sections g
  ⟨β, α, ⟨hα, h⟩, fun _ _ h' => H.existsUnique_iso hα h'.proj h h'.act⟩

omit [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  [LocallyOfFiniteType X.hom] in
/-- A torsor trivialised away from the point and on the disc is glued by exactly one point. -/
theorem existsUnique_isGluedInFamily {β : TrivialisedTorsor G (complementOver x γ R)}
    {α : disc ht γ R ⟶ β.torsor.tot} (hα : α ≫ β.torsor.proj = discInFamily ht γ R) :
    ∃! g, IsGluedInFamily ht γ R g β α :=
  have ⟨g, hg, hg'⟩ := existsUnique_translate β.triv_proj hα (puncturedInComplement_comp ht γ R)
  ⟨g, ⟨hα, hg⟩, fun _ h => hg' _ h.act⟩

end GroupOverCurve

section Curve

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : localRing x}
  (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  (ht : IsUniformizerAt x t) (R : CommAlgCat.{u} k)

/-- The trivial torsor restricts to the trivial one. -/
theorem restrictToDisc_trivial :
    (restrictToDisc G ht).app R (TrivialisedTorsor.Class.unit G _) =
      TrivialisedTorsor.Class.unit G (puncturedDiscInclusion k R) :=
  TrivialisedTorsor.Class.pullback_trivial _ _ _

/-- A map of algebras carries the trivial class away from the point to the trivial one. -/
theorem pointGrassmannian_map_trivial {S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    (pointGrassmannian x G).map φ (TrivialisedTorsor.Class.unit G _) =
      TrivialisedTorsor.Class.unit G _ :=
  TrivialisedTorsor.Class.pullback_trivial _ _ _

/-- A trivialisation restricts to its composite with the punctured disc. -/
theorem restrictToDisc_ofSection (s : awayFrom x R ⟶ G) :
    (restrictToDisc G ht).app R (TrivialisedTorsor.ofSection (awayFromInclusion x R) s).toClass =
      (TrivialisedTorsor.ofSection (puncturedDiscInclusion k R)
        (puncturedDiscMapOver R ht ≫ s)).toClass :=
  TrivialisedTorsor.pullback_toClass_ofSection _ _ _ _

end Curve

/-- Another uniformiser changes the restriction to the disc by an automorphism of the disc alone. -/
theorem restrictToDisc_uniformizer {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsSeparated X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {s t : X.left.presheaf.stalk (ratPointImage x)} (hs : IsUniformizerAt x s)
    (ht : IsUniformizerAt x t) (G : Over (Spec (CommRingCat.of k))) [GrpObj G]
    (R : CommAlgCat.{u} k) :
    ∃ (e : Aut (discOver k R)) (e' : Aut (puncturedDiscOver k R))
      (w : e'.hom ≫ puncturedDiscInclusion k R = puncturedDiscInclusion k R ≫ e.hom),
      ∀ c, (restrictToDisc G hs).app R c =
        TrivialisedTorsor.Class.pullback ((restrictToDisc G ht).app R c) e.hom e'.hom w := by
  obtain ⟨e, e', w, h⟩ := hs.exists_disc_iso ht R
  refine ⟨e, e', w, fun c => TrivialisedTorsor.Class.pullback_eq_pullback_pullback c
    (puncturedDiscMapOver_comp ht R) w h.symm (hom_ext_punctureAt ?_)
      (puncturedDiscMapOver_comp hs R)⟩
  rw [Category.assoc, puncturedDiscMapOver_comp, puncturedDiscMapOver_comp, ← Category.assoc, w,
    Category.assoc, h]

section AffineLine

open FormalDiscAtPointTests

variable (k : Type u) [Field k]

/-- Restriction to the disc at `0` turns the coordinate into the series `t`: the class of the
trivial torsor with the coordinate as trivialisation is the point `t⁻¹`. -/
theorem restrictToDisc_coordinate :
    (restrictToDisc _ (isUniformizerAt_line k 0)).app (CommAlgCat.of k k)
        (TrivialisedTorsor.ofSection _ (coordinate k (CommAlgCat.of k k))).toClass =
      (cosetToTorsorGrassmannian k k[T;T⁻¹]).app (CommAlgCat.of k k)
        (ULift.up (AffineGrassmannian.ofLoop k k[T;T⁻¹] k
          (gmPointOfUnit k (LaurentSeries k) (LaurentSeries.singleUnit k (-1))))) := by
  refine (restrictToDisc_ofSection _ _ _ _).trans ?_
  refine congrArg (fun s => (TrivialisedTorsor.ofSection _ s).toClass) ?_
  have hinv : (gmPointOfUnit k (LaurentSeries k) (LaurentSeries.singleUnit k (-1)))⁻¹ =
      gmPointOfUnit k (LaurentSeries k) (LaurentSeries.singleUnit k 1) := by
    refine gmPointValue_injective k _ ?_
    rw [map_inv, gmPointValue_gmPointOfUnit, gmPointValue_gmPointOfUnit]
    refine Units.ext ?_
    change HahnSeries.single (- -1 : ℤ) (1 : k) = _
    rw [neg_neg]
    rfl
  rw [hinv]
  refine puncturedDiscMapOver_coordinate k (isUniformizerAt_line k 0) _ ?_
  rw [coordinateSeries_line]
  exact congrArg Units.val (gmPointValue_gmPointOfUnit k _ (LaurentSeries.singleUnit k 1))

/-- Restriction to the disc is not constant: the coordinate does not give the trivial class. -/
theorem restrictToDisc_coordinate_ne_trivial :
    (restrictToDisc _ (isUniformizerAt_line k 0)).app (CommAlgCat.of k k)
        (TrivialisedTorsor.ofSection _ (coordinate k (CommAlgCat.of k k))).toClass ≠
      TrivialisedTorsor.Class.unit _ (puncturedDiscInclusion k k) := by
  rw [restrictToDisc_coordinate]
  intro h
  have h1 := h.trans (cosetToTorsorGrassmannian_one k k[T;T⁻¹] (CommAlgCat.of k k)).symm
  rw [show (1 : LoopGroup k k[T;T⁻¹] k) = gmPointOfUnit k (LaurentSeries k)
    (LaurentSeries.singleUnit k 0) by rw [← gmPointOfUnit_one]; congr 1] at h1
  exact absurd (cosetToTorsorGrassmannian_gm_injective k h1) (by omega)

end AffineLine

section AdditiveGroup

open FormalDiscAtPointTests

variable (k : Type u) [Field k]

/-- For `𝔾_a` two Laurent series give one point exactly when they differ by a power series. -/
theorem cosetToTorsorGrassmannian_additive_iff (R : CommAlgCat.{u} k) (f g : LaurentSeries R) :
    (cosetToTorsorGrassmannian k (SymmetricAlgebra k k)).app R
          (ULift.up (AffineGrassmannian.ofLoop k (SymmetricAlgebra k k) R (gaPoint k f))) =
        (cosetToTorsorGrassmannian k (SymmetricAlgebra k k)).app R
          (ULift.up (AffineGrassmannian.ofLoop k (SymmetricAlgebra k k) R (gaPoint k g))) ↔
      ∃ p : R⟦X⟧, g = f + HahnSeries.ofPowerSeries ℤ R p := by
  refine (loopTorsorClass_eq_iff k _ R _ _).trans ⟨fun ⟨a, ha⟩ => ?_, fun ⟨p, hp⟩ => ?_⟩
  · obtain ⟨p, rfl⟩ := (gaPoint_bijective k).2 a
    refine ⟨p, (gaPoint_bijective k).1 (ha.symm.trans ?_)⟩
    rw [gaPoint_add]
    exact congrArg _ (pointsMap_gaPoint k _ p)
  · refine ⟨gaPoint k p, ?_⟩
    rw [hp, gaPoint_add]
    exact congrArg _ (pointsMap_gaPoint k _ p)

/-- Restriction to the disc at `0` turns the function `r / x` into the series `r t⁻¹`: the class of
the trivial `𝔾_a`-torsor with this trivialisation is the point `-r t⁻¹`. -/
theorem restrictToDisc_polar (R : CommAlgCat.{u} k) (r : R) :
    (restrictToDisc _ (isUniformizerAt_line k 0)).app R
        (TrivialisedTorsor.ofSection _ (polar k R r)).toClass =
      (cosetToTorsorGrassmannian k (SymmetricAlgebra k k)).app R
        (ULift.up (AffineGrassmannian.ofLoop k (SymmetricAlgebra k k) R
          (gaPoint k (-HahnSeries.single (-1 : ℤ) r)))) := by
  let t : (LaurentSeries R)ˣ := ⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1,
    by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl,
    by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl⟩
  refine (restrictToDisc_ofSection _ _ _ _).trans ?_
  rw [puncturedDiscMapOver_polar R (isUniformizerAt_line k 0) t (coordinateSeries_line k R).symm]
  refine congrArg (fun s => (TrivialisedTorsor.ofSection _ s).toClass) ?_
  have h : t.inv * HahnSeries.C r = HahnSeries.single (-1 : ℤ) r := by
    refine HahnSeries.single_mul_single.trans ?_
    rw [add_zero, one_mul]
  rw [gaPoint_neg, inv_inv, h]
  rfl

/-- A map of algebras acts on the function `r / x` through its numerator. -/
theorem pointGrassmannian_map_polar {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (r : R) :
    (pointGrassmannian (point k 0) _).map φ (TrivialisedTorsor.ofSection _ (polar k R r)).toClass =
      (TrivialisedTorsor.ofSection _ (polar k S (φ.hom r))).toClass := by
  refine (TrivialisedTorsor.pullback_toClass_ofSection _ _ _ _).trans ?_
  refine congrArg (fun s => (TrivialisedTorsor.ofSection _ s).toClass) ?_
  have h₁ : punctureMap (point k 0) (parameterMap φ) ≫ coordinate k R = coordinate k S := by
    refine Over.OverMorphism.ext ((cancel_mono (gmToLine k)).1 ?_)
    change ((punctureMap (point k 0) (parameterMap φ)).left ≫ coordinateMap k _) ≫ gmToLine k =
      coordinateMap k _ ≫ gmToLine k
    rw [Category.assoc, coordinateMap_fac, coordinateMap_fac, ← Category.assoc]
    refine (congrArg (· ≫ (fst (line k) _).left) (congrArg CommaMorphism.left
      (punctureMap_comp (x := point k 0) (parameterMap φ)))).trans ((Category.assoc _ _ _).trans
        (congrArg ((punctureAt (point k 0) _).ι ≫ ·) ?_))
    exact congrArg CommaMorphism.left (whiskerLeft_fst (line k) (parameterMap φ))
  have h₂ := congrArg (· ≫ snd (line k) _) (punctureMap_comp (x := point k 0) (parameterMap φ))
  simp only [Category.assoc, whiskerLeft_snd] at h₂
  rw [polar, comp_lift_assoc, h₁, h₂, ← Category.assoc]
  exact lift_comp_parameterMap φ.hom _ _ _ r

/-- The class of `r / x` is trivial exactly when `r = 0`. -/
theorem toClass_polar_eq_unit_iff (R : CommAlgCat.{u} k) (r : R) :
    ((TrivialisedTorsor.ofSection _ (polar k R r)).toClass :
      (pointGrassmannian (point k 0) _).obj R) = TrivialisedTorsor.Class.unit _ _ ↔ r = 0 := by
  have h₀ : ((TrivialisedTorsor.ofSection _ (polar k R 0)).toClass :
      (pointGrassmannian (point k 0) _).obj R) = TrivialisedTorsor.Class.unit _ _ := by
    refine congrArg (fun s => (TrivialisedTorsor.ofSection _ s).toClass) ?_
    rw [polar, TensorProduct.tmul_zero, gaHom_zero, algHomEquivSpec_one]
    exact (congrArg (_ ≫ ·) (MonObj.comp_one _)).trans (MonObj.comp_one _)
  refine ⟨fun h => ?_, fun h => h ▸ h₀⟩
  have h' := congrArg ((restrictToDisc _ (isUniformizerAt_line k 0)).app R) (h.trans h₀.symm)
  rw [restrictToDisc_polar, restrictToDisc_polar, cosetToTorsorGrassmannian_additive_iff] at h'
  obtain ⟨p, hp⟩ := h'
  have hc := congrArg (fun s : LaurentSeries R => s.coeff (-1)) hp
  simpa [PowerSeries.coeff_coe, eq_comm] using hc

/-- Different classes can agree at a point of the parameters: over the dual numbers those of `ε / x`
and of `0` agree at `ε = 0`. -/
theorem exists_pointGrassmannian_map_eq :
    ∃ (X : Over (Spec (CommRingCat.of k))) (_ : IsSeparated X.hom)
      (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (G : Over (Spec (CommRingCat.of k))) (_ : GrpObj G) (_ : Flat G.hom)
      (_ : LocallyOfFinitePresentation G.hom) (R S : CommAlgCat.{u} k) (φ : R ⟶ S)
      (c c' : (pointGrassmannian x G).obj R), c ≠ c' ∧
        (pointGrassmannian x G).map φ c = (pointGrassmannian x G).map φ c' :=
  ⟨line k, inferInstance, point k 0, (Spec (.of (SymmetricAlgebra k k))).asOver _,
    inferInstance, inferInstance, inferInstance, .of k (DualNumber k), .of k k,
    CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k),
    (TrivialisedTorsor.ofSection _ (polar k (DualNumber k) DualNumber.eps)).toClass,
    (TrivialisedTorsor.ofSection _ (polar k (DualNumber k) 0)).toClass,
    fun h => one_ne_zero (congrArg TrivSqZeroExt.snd
      ((toClass_polar_eq_unit_iff k (.of k (DualNumber k)) _).1
        (h.trans ((toClass_polar_eq_unit_iff k (.of k (DualNumber k)) 0).2 rfl)))),
    (pointGrassmannian_map_polar k (R := .of k (DualNumber k)) (S := .of k k) _ _).trans
      (pointGrassmannian_map_polar k (R := .of k (DualNumber k)) (S := .of k k)
        (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)) 0).symm⟩

end AdditiveGroup

/-- Over the zero algebra the disc is empty, so there is at most one trivialised torsor. -/
theorem subsingleton_torsorGrassmannian_punit {k : Type u} [CommRing k]
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] :
    Subsingleton ((torsorGrassmannian G).obj (CommAlgCat.of k PUnit.{u + 1})) := by
  have hY : IsEmpty (discOver k PUnit.{u + 1}).left :=
    inferInstanceAs (IsEmpty (PrimeSpectrum (PowerSeries PUnit.{u + 1})))
  refine ⟨fun c d => ?_⟩
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨b, rfl⟩ := TrivialisedTorsor.exists_toClass_eq d
  have ha : IsEmpty a.torsor.tot.left := Function.isEmpty a.torsor.proj.left.base
  have hb : IsEmpty b.torsor.tot.left := Function.isEmpty b.torsor.proj.left.base
  have hsub : ∀ {P Q : Over (Spec (CommRingCat.of k))}, IsEmpty P.left →
      Subsingleton (P ⟶ Q) := fun hP => ⟨fun f g => Over.OverMorphism.ext
    ((isInitialOfIsEmpty).hom_ext _ _)⟩
  let e : a.torsor.tot ≅ b.torsor.tot := Over.isoMk
    ((isInitialOfIsEmpty (X := a.torsor.tot.left)).uniqueUpToIso
      (isInitialOfIsEmpty (X := b.torsor.tot.left)))
    ((isInitialOfIsEmpty (X := a.torsor.tot.left)).hom_ext _ _)
  have := hsub (Q := discOver k PUnit.{u + 1}) ha
  have : IsEmpty (a.torsor.tot ⊗ G).left := Function.isEmpty (fst a.torsor.tot G).left.base
  have := hsub (Q := b.torsor.tot) this
  have : IsEmpty (puncturedDiscOver k PUnit.{u + 1}).left :=
    Function.isEmpty (puncturedDiscInclusion k PUnit.{u + 1}).left.base
  have := hsub (Q := b.torsor.tot) this
  exact TrivialisedTorsor.toClass_eq_iff.2
    ⟨SchemeTorsor.isoMk e (Subsingleton.elim _ _) (Subsingleton.elim _ _), Subsingleton.elim _ _⟩

open FormalDiscAtPointTests in
/-- Restriction to the disc is not constant: on the affine line some torsor trivialised away
from `0` restricts to a nontrivial point. -/
theorem exists_restrictToDisc_ne_trivial (k : Type u) [Field k] :
    ∃ (X : Over (Spec (CommRingCat.of k))) (_ : IsSeparated X.hom)
      (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t)
      (G : Over (Spec (CommRingCat.of k))) (_ : GrpObj G) (_ : Flat G.hom)
      (_ : LocallyOfFinitePresentation G.hom),
      ¬ ∀ c, (restrictToDisc G ht).app (CommAlgCat.of k k) c =
        TrivialisedTorsor.Class.unit G (puncturedDiscInclusion k k) :=
  ⟨line k, inferInstance, point k 0, _, isUniformizerAt_line k 0,
    (Spec (CommRingCat.of k[T;T⁻¹])).asOver (Spec (CommRingCat.of k)), inferInstance,
    inferInstance, inferInstance, fun h => restrictToDisc_coordinate_ne_trivial k (h _)⟩

open FormalDiscAtPointTests in
/-- Away from a point there are nontrivial classes: on the affine line the coordinate and the unit
give two points of the Grassmannian at `0`. -/
theorem exists_pointGrassmannian_ne (k : Type u) [Field k] :
    ∃ (X : Over (Spec (CommRingCat.of k))) (_ : IsSeparated X.hom)
      (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (G : Over (Spec (CommRingCat.of k))) (_ : GrpObj G) (_ : Flat G.hom)
      (_ : LocallyOfFinitePresentation G.hom)
      (c d : (pointGrassmannian x G).obj (CommAlgCat.of k k)), c ≠ d :=
  ⟨line k, inferInstance, point k 0,
    (Spec (CommRingCat.of k[T;T⁻¹])).asOver (Spec (CommRingCat.of k)), inferInstance,
    inferInstance, inferInstance,
    (TrivialisedTorsor.ofSection _ (coordinate k (CommAlgCat.of k k))).toClass,
    TrivialisedTorsor.Class.unit _ _, fun h => restrictToDisc_coordinate_ne_trivial k
      ((congrArg _ h).trans (restrictToDisc_trivial _ _ _))⟩

end AlgebraicGeometry.AffineGrassmannianTests

end
