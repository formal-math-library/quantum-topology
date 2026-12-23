/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.ClassicalLanglands.LoopQuotient
import Canon.ClassicalLanglands.TrivialisedTorsor
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# The affine Grassmannian of trivialised torsors

For a group scheme `G` over `k` the affine Grassmannian sends a `k`-algebra `R` to the isomorphism
classes of `G`-torsors on the disc `Spec R⟦t⟧` with a trivialisation on the punctured disc
`Spec R((t))`.  For affine `G` a loop `g ∈ G(R((t)))` gives the trivial torsor with the
trivialisation that multiplies by `g`, which depends on the coset `g L⁺G` alone, and a torsor on
`X × Spec R` trivialised away from `x × Spec R` restricts to a point of the Grassmannian once a
uniformiser at the rational point `x` of `X` is chosen.

## Main definitions

* `AlgebraicGeometry.torsorGrassmannian`: the affine Grassmannian of `G` as a functor on algebras.
* `AlgebraicGeometry.cosetToTorsorGrassmannian`: the map from the cosets of loops.
* `AlgebraicGeometry.pointGrassmannian`: torsors on `X × Spec R` trivialised away from a point.
* `AlgebraicGeometry.restrictToDisc`: the natural restriction of these to the disc at the point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite WithConv
open HopfAlgebra
open scoped MonObj

namespace AlgebraicGeometry

namespace TrivialisedTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {U Y U' Y' : Over B} {j : U ⟶ Y} {j' : U' ⟶ Y'}

/-- The trivial torsor with the section `g` over `U`. -/
abbrev ofSection (j : U ⟶ Y) (g : U ⟶ G) : TrivialisedTorsor G j where
  torsor := SchemeTorsor.trivial G Y
  triv := lift j g
  triv_proj := lift_fst _ _

/-- Left multiplication by a point of `G` on the whole base does not change the class. -/
theorem toClass_ofSection_mul (h : Y ⟶ G) (g : U ⟶ G) :
    (ofSection j ((j ≫ h) * g)).toClass = (ofSection j g).toClass := by
  let e : Y ⊗ G ≅ Y ⊗ G :=
    { hom := lift (fst Y G) ((fst Y G ≫ h)⁻¹ * snd Y G)
      inv := lift (fst Y G) ((fst Y G ≫ h) * snd Y G)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv] }
  refine toClass_eq_iff.2 ⟨SchemeTorsor.isoMk e (lift_fst _ _) ?_, ?_⟩
  · show lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) ≫ e.hom =
      lift (fst (Y ⊗ G) G ≫ e.hom) (snd (Y ⊗ G) G) ≫
        lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G)
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [e, MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]
  · show lift j ((j ≫ h) * g) ≫ e.hom = lift j g
    apply CartesianMonoidalCategory.hom_ext <;> simp [e, MonObj.comp_mul, GrpObj.comp_inv]

/-- Two sections of the trivial torsor give one class exactly when a point of `G` on the whole base
carries one to the other by multiplication on the left. -/
theorem toClass_ofSection_eq_iff {g g' : U ⟶ G} :
    (ofSection j g).toClass = (ofSection j g').toClass ↔ ∃ h : Y ⟶ G, (j ≫ h) * g = g' := by
  refine ⟨fun H => ?_, fun ⟨h, hh⟩ => hh ▸ (toClass_ofSection_mul h g).symm⟩
  obtain ⟨e, he⟩ := toClass_eq_iff.1 H
  refine ⟨lift (𝟙 Y) (1 : Y ⟶ G) ≫ (e.hom.hom : Y ⊗ G ⟶ Y ⊗ G) ≫ snd Y G, ?_⟩
  suffices key : ∀ f : Y ⊗ G ⟶ Y ⊗ G,
      lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) ≫ f =
        lift (fst (Y ⊗ G) G ≫ f) (snd (Y ⊗ G) G) ≫
          lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) →
      lift j g ≫ f = lift j g' → (j ≫ lift (𝟙 Y) (1 : Y ⟶ G) ≫ f ≫ snd Y G) * g = g' from
    key e.hom.hom e.hom.act_hom he
  intro f h₁ h₂
  have h₃ := congrArg (fun m => lift (lift j (1 : U ⟶ G)) g ≫ m ≫ snd Y G) h₁
  simp [comp_lift_assoc, MonObj.comp_mul] at h₃
  rw [reassoc_of% h₂, lift_snd] at h₃
  rw [h₃, show lift j (1 : U ⟶ G) = j ≫ lift (𝟙 Y) (1 : Y ⟶ G) by simp [MonObj.comp_one],
    Category.assoc]

/-- The inverse image of a trivial torsor with a section is the trivial torsor with the composed
section. -/
theorem pullback_toClass_ofSection (g : U ⟶ G) (f : Y' ⟶ Y) (f' : U' ⟶ U)
    (w : f' ≫ j = j' ≫ f) :
    (ofSection j g).toClass.pullback f f' w = (ofSection j' (f' ≫ g)).toClass := by
  refine (toClass_eq_pullback (a := ofSection j g) (b := ofSection j' (f' ≫ g)) w
    (lift (fst Y' G ≫ f) (snd Y' G)) (isPullback_map_fst f G) ?_ ?_).symm
  · show lift (fst (Y' ⊗ G) G ≫ fst Y' G)
        ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫ lift (fst Y' G ≫ f) (snd Y' G) =
      lift (fst (Y' ⊗ G) G ≫ lift (fst Y' G ≫ f) (snd Y' G)) (snd (Y' ⊗ G) G) ≫
        lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G)
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]
  · show lift j' (f' ≫ g) ≫ lift (fst Y' G ≫ f) (snd Y' G) = f' ≫ lift j g
    apply CartesianMonoidalCategory.hom_ext <;> simp [w]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Inverse image along a composed square is the inverse image in two steps. -/
theorem Class.pullback_eq_pullback_pullback {U'' Y'' : Over B} {j'' : U'' ⟶ Y''} (c : Class G j)
    {f : Y' ⟶ Y} {g : U' ⟶ U} (w : g ≫ j = j' ≫ f) {f' : Y'' ⟶ Y'} {g' : U'' ⟶ U'}
    (w' : g' ≫ j' = j'' ≫ f') {h : Y'' ⟶ Y} {l : U'' ⟶ U} (hh : h = f' ≫ f) (hl : l = g' ≫ g)
    (w'' : l ≫ j = j'' ≫ h) :
    c.pullback h l w'' = (c.pullback f g w).pullback f' g' w' := by
  subst hh hl
  exact (c.pullback_pullback f g w f' g' w').symm

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Inverse image along a square of identities is the identity. -/
theorem Class.pullback_eq_self (c : Class G j) {h : Y ⟶ Y} {l : U ⟶ U} (hh : h = 𝟙 Y)
    (hl : l = 𝟙 U) (w : l ≫ j = j ≫ h) : c.pullback h l w = c := by
  subst hh hl
  exact c.pullback_id w

end TrivialisedTorsor

/-- An affine scheme of finite presentation over a ring is locally of finite presentation. -/
instance locallyOfFinitePresentation_asOver_of_finitePresentation (k H : Type u) [CommRing k]
    [CommRing H] [Algebra k H] [Algebra.FinitePresentation k H] :
    LocallyOfFinitePresentation
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2 inferInstance)

/-- An affine scheme over a field is flat. -/
instance flat_asOver_of_field (k H : Type u) [Field k] [CommRing H] [Algebra k H] :
    Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 inferInstance)

variable {k : Type u} [CommRing k]

/-- The map of discs given by a map of coefficient algebras. -/
def discOverMap {R S : CommAlgCat.{u} k} (φ : R ⟶ S) : discOver k S ⟶ discOver k R :=
  algHomEquivSpec (PowerSeries.mapAlgHom φ.hom)

/-- The map of punctured discs given by a map of coefficient algebras. -/
def puncturedDiscOverMap {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    puncturedDiscOver k S ⟶ puncturedDiscOver k R :=
  algHomEquivSpec (LaurentSeries.mapCoeffAlgHom φ.hom)

/-- The inclusion of the punctured disc is the map of spectra of `R⟦t⟧ ⊆ R((t))`. -/
theorem puncturedDiscInclusion_eq (R : Type u) [CommRing R] [Algebra k R] :
    puncturedDiscInclusion k R = algHomEquivSpec (LaurentSeries.ofPowerSeriesAlgHom k R) :=
  rfl

/-- The maps of discs commute with the inclusions of the punctured discs. -/
theorem puncturedDiscOverMap_comp {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    puncturedDiscOverMap φ ≫ puncturedDiscInclusion k R =
      puncturedDiscInclusion k S ≫ discOverMap φ :=
  ((algHomEquivSpec_comp _ _).symm.trans
    (congrArg algHomEquivSpec (ofPowerSeriesAlgHom_mapAlgHom k φ))).trans
      (algHomEquivSpec_comp _ _)

theorem discOverMap_id (R : CommAlgCat.{u} k) : discOverMap (𝟙 R) = 𝟙 (discOver k R) := by
  rw [discOverMap, show PowerSeries.mapAlgHom (𝟙 R : R ⟶ R).hom = AlgHom.id k (PowerSeries R) from
    AlgHom.ext fun f => PowerSeries.ext fun n => by simp [PowerSeries.mapAlgHom_apply]]
  exact algHomEquivSpec_id

theorem puncturedDiscOverMap_id (R : CommAlgCat.{u} k) :
    puncturedDiscOverMap (𝟙 R) = 𝟙 (puncturedDiscOver k R) :=
  algHomEquivSpec_id

theorem discOverMap_comp {R S T : CommAlgCat.{u} k} (φ : R ⟶ S) (ψ : S ⟶ T) :
    discOverMap (φ ≫ ψ) = discOverMap ψ ≫ discOverMap φ := by
  rw [discOverMap, show PowerSeries.mapAlgHom (φ ≫ ψ).hom =
    (PowerSeries.mapAlgHom ψ.hom).comp (PowerSeries.mapAlgHom φ.hom) from
      AlgHom.ext fun f => PowerSeries.ext fun n => by simp [PowerSeries.mapAlgHom_apply]]
  exact algHomEquivSpec_comp _ _

theorem puncturedDiscOverMap_comp' {R S T : CommAlgCat.{u} k} (φ : R ⟶ S) (ψ : S ⟶ T) :
    puncturedDiscOverMap (φ ≫ ψ) = puncturedDiscOverMap ψ ≫ puncturedDiscOverMap φ := by
  rw [puncturedDiscOverMap, show LaurentSeries.mapCoeffAlgHom (φ ≫ ψ).hom =
    (LaurentSeries.mapCoeffAlgHom ψ.hom).comp (LaurentSeries.mapCoeffAlgHom φ.hom) from
      AlgHom.ext fun f => HahnSeries.ext (funext fun n => rfl)]
  exact algHomEquivSpec_comp _ _

/-- The **affine Grassmannian** `Gr` of a group scheme `G` over `k`, as a functor on commutative
`k`-algebras: `R` goes to the isomorphism classes of `G`-torsors on the disc `Spec R⟦t⟧` with a
trivialisation on the punctured disc `Spec R((t))`, and a map of algebras acts by inverse image
along the maps of discs it gives on coefficients.

See more: zhu-intro-affine-grassmannians p.10
Convention: `G` may be any group scheme over a commutative ring `k`; a torsor is flat, surjective and locally of finite presentation, which for a smooth group is the étale notion. -/
def torsorGrassmannian (G : Over (Spec (CommRingCat.of k))) [GrpObj G] :
    CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj R := TrivialisedTorsor.Class G (puncturedDiscInclusion k R)
  map φ := ↾fun c => c.pullback (discOverMap φ) (puncturedDiscOverMap φ)
    (puncturedDiscOverMap_comp φ)
  map_id R := by
    ext c
    exact TrivialisedTorsor.Class.pullback_eq_self c (discOverMap_id R)
      (puncturedDiscOverMap_id R) (puncturedDiscOverMap_comp (𝟙 R))
  map_comp φ ψ := by
    ext c
    exact TrivialisedTorsor.Class.pullback_eq_pullback_pullback c (puncturedDiscOverMap_comp φ)
      (puncturedDiscOverMap_comp ψ) (discOverMap_comp φ ψ) (puncturedDiscOverMap_comp' φ ψ)
      (puncturedDiscOverMap_comp (φ ≫ ψ))

section Cosets

variable (k) (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

/-- A loop as a map from the punctured disc to the group. -/
def loopSection (R : CommAlgCat.{u} k) (g : LoopGroup k H R) :
    puncturedDiscOver k R ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)) :=
  algHomEquivSpec g.val.ofConv

omit [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom] in
theorem loopSection_mul (R : CommAlgCat.{u} k) (g g' : LoopGroup k H R) :
    loopSection k H R (g * g') = loopSection k H R g * loopSection k H R g' :=
  algHomEquivSpec_mul g.val g'.val

omit [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom] in
theorem loopSection_toLoopGroup (R : CommAlgCat.{u} k) (a : ArcGroup k H R) :
    loopSection k H R (ArcGroup.toLoopGroup k H R a) =
      puncturedDiscInclusion k R ≫
        (algHomEquivSpec a.val.ofConv : discOver k R ⟶ _) :=
  algHomEquivSpec_comp (LaurentSeries.ofPowerSeriesAlgHom k R) a.val.ofConv

omit [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom] in
theorem puncturedDiscOverMap_loopSection {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (g : LoopGroup k H R) :
    puncturedDiscOverMap φ ≫ loopSection k H R g =
      loopSection k H S ((loopGroupPresheaf k H).map φ g) :=
  (algHomEquivSpec_comp (LaurentSeries.mapCoeffAlgHom φ.hom) g.val.ofConv).symm

/-- The class of the trivial torsor trivialised by a loop `g`: the point `1` of the trivial torsor
over the punctured disc corresponds to `g`, so that the section is `g⁻¹`. -/
def loopTorsorClass (R : CommAlgCat.{u} k) (g : LoopGroup k H R) :
    (torsorGrassmannian ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).obj R :=
  (TrivialisedTorsor.ofSection (puncturedDiscInclusion k R) (loopSection k H R g⁻¹)).toClass

/-- The class of a loop depends on its coset alone. -/
theorem loopTorsorClass_mul (R : CommAlgCat.{u} k) (g : LoopGroup k H R) (a : ArcGroup k H R) :
    loopTorsorClass k H R (g * ArcGroup.toLoopGroup k H R a) = loopTorsorClass k H R g := by
  rw [loopTorsorClass, mul_inv_rev, ← map_inv, loopSection_mul, loopSection_toLoopGroup]
  exact TrivialisedTorsor.toClass_ofSection_mul _ _

/-- The class of a loop is natural in the algebra. -/
theorem map_loopTorsorClass {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : LoopGroup k H R) :
    (loopTorsorClass k H R g).pullback (discOverMap φ) (puncturedDiscOverMap φ)
        (puncturedDiscOverMap_comp φ) =
      loopTorsorClass k H S ((loopGroupPresheaf k H).map φ g) := by
  refine (TrivialisedTorsor.pullback_toClass_ofSection _ _ _ _).trans ?_
  rw [puncturedDiscOverMap_loopSection]
  exact congrArg (fun a => (TrivialisedTorsor.ofSection _ (loopSection k H S a)).toClass)
    (map_inv ((loopGroupPresheaf k H).map φ).hom g)

/-- The map from the presheaf of cosets `LG/L⁺G` to the affine Grassmannian of the affine group
scheme `G = Spec H`: the coset `g L⁺G` goes to the trivial torsor on the disc, trivialised on the
punctured disc by left multiplication by `g`, that is, by the section `g⁻¹`.  Here `G` is a group
scheme over `k`, which may be any commutative ring, and need only be flat and locally of finite
presentation; the source has a field `k` and smooth groups, also ones over `k⟦t⟧`.

See more: zhu-intro-affine-grassmannians p.14 -/
def cosetToTorsorGrassmannian : loopCosetFunctor k H ⋙ uliftFunctor.{u + 1} ⟶
    torsorGrassmannian ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) where
  app R := ↾fun c => Quotient.liftOn' c.down (loopTorsorClass k H R) fun g g' hg => by
    obtain ⟨a, ha⟩ := QuotientGroup.leftRel_apply.mp hg
    rw [← loopTorsorClass_mul k H R g a, ha, mul_inv_cancel_left]
  naturality R S φ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨c⟩ => ?_
    induction c using Quotient.inductionOn' with
    | h g => exact (map_loopTorsorClass k H φ g).symm

end Cosets

section Curve

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (G : Over (Spec (CommRingCat.of k))) [GrpObj G]

theorem puncturedDiscMapOver_comp (ht : IsUniformizerAt x t) (R : CommAlgCat.{u} k) :
    puncturedDiscMapOver R ht ≫
        Over.homMk (punctureAt x (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))).ι =
      puncturedDiscInclusion k R ≫ discMapOver ht R :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

/-- The base `Spec R` of a family over an algebra `R`, with the map induced by a map of
algebras. -/
def parameterMap {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k S))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
  algHomEquivSpec φ.hom

theorem parameterMap_id (R : CommAlgCat.{u} k) : parameterMap (𝟙 R) = 𝟙 _ :=
  algHomEquivSpec_id

theorem parameterMap_comp {R S T : CommAlgCat.{u} k} (φ : R ⟶ S) (ψ : S ⟶ T) :
    parameterMap (φ ≫ ψ) = parameterMap ψ ≫ parameterMap φ :=
  algHomEquivSpec_comp _ _

variable (x) in
/-- The map of the complements of `x` induced by a map of parameters. -/
def punctureMap {S S' : Over (Spec (CommRingCat.of k))} (f : S' ⟶ S) :
    Over.mk ((punctureAt x S').ι ≫ (X ⊗ S').hom) ⟶ Over.mk ((punctureAt x S).ι ≫ (X ⊗ S).hom) :=
  Over.homMk ((X ◁ f).left.resLE _ _ (by
    rw [punctureAt, punctureAt, ← Scheme.Hom.comp_preimage, ← Over.comp_left, whiskerLeft_fst]))
    (by simp)

theorem punctureMap_comp {S S' : Over (Spec (CommRingCat.of k))} (f : S' ⟶ S) :
    punctureMap x f ≫ Over.homMk (punctureAt x S).ι =
      Over.homMk (U := Over.mk ((punctureAt x S').ι ≫ (X ⊗ S').hom)) (punctureAt x S').ι ≫
        X ◁ f :=
  Over.OverMorphism.ext (Scheme.Hom.resLE_comp_ι _ _)

theorem hom_ext_punctureAt {T S : Over (Spec (CommRingCat.of k))}
    {a b : T ⟶ Over.mk ((punctureAt x S).ι ≫ (X ⊗ S).hom)}
    (h : a ≫ Over.homMk (punctureAt x S).ι = b ≫ Over.homMk (punctureAt x S).ι) : a = b :=
  Over.OverMorphism.ext ((cancel_mono (punctureAt x S).ι).1 (congrArg CommaMorphism.left h))

variable (x) in
/-- The **Grassmannian of a curve at a point**, `Gr_{G,x}`: an algebra `R` goes to the isomorphism
classes of `G`-torsors on `X × Spec R` with a trivialisation away from `x × Spec R`, and a map of
algebras acts by inverse image.  In the source `X` is a reduced connected curve, smooth at `x`, and
`G` is smooth and affine.

See more: zhu-intro-affine-grassmannians p.16
Convention: `G` is a group scheme over `k`, which Remark 1.2.4 of the source allows, and stands for the constant group scheme over `X`; `x` is a rational point, as the source's local fields have residue field `k`, and `X` may be any separated scheme, `G` any group scheme. -/
def pointGrassmannian : CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj R := TrivialisedTorsor.Class G (Over.homMk
    (punctureAt x (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))).ι :
      Over.mk ((punctureAt x (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))).ι ≫
        (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))).hom) ⟶
          X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))
  map φ := ↾fun c => c.pullback (X ◁ parameterMap φ) (punctureMap x (parameterMap φ))
    (punctureMap_comp _)
  map_id R := by
    ext c
    refine TrivialisedTorsor.Class.pullback_eq_self c (by rw [parameterMap_id, whiskerLeft_id])
      (hom_ext_punctureAt ?_) (punctureMap_comp _)
    rw [punctureMap_comp, parameterMap_id, whiskerLeft_id, Category.id_comp, Category.comp_id]
  map_comp φ ψ := by
    ext c
    refine TrivialisedTorsor.Class.pullback_eq_pullback_pullback c (punctureMap_comp _)
      (punctureMap_comp _) (by rw [parameterMap_comp, whiskerLeft_comp])
      (hom_ext_punctureAt ?_) (punctureMap_comp _)
    rw [punctureMap_comp, parameterMap_comp, whiskerLeft_comp, Category.assoc, punctureMap_comp,
      ← Category.assoc (punctureMap x (parameterMap ψ)), punctureMap_comp, Category.assoc]

omit [IsSeparated X.hom] in
/-- The maps of discs at a point are natural in the algebra. -/
theorem discOverMap_discMapOver (ht : IsUniformizerAt x t) {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    discOverMap φ ≫ discMapOver ht R = discMapOver ht S ≫ X ◁ parameterMap φ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerLeft_fst, discMapOver,
      CartesianMonoidalCategory.lift_fst]
    rw [← Category.assoc]
    congr 1
    refine Over.OverMorphism.ext ?_
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun f => PowerSeries.ext fun n => by simp [PowerSeries.mapAlgHom_apply]
  · simp only [Category.assoc, whiskerLeft_snd, discMapOver,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc]
    refine Over.OverMorphism.ext ?_
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun r => by simp [PowerSeries.mapAlgHom_apply]

/-- **Restriction to the disc at a point**, `res : Gr_{G,x} ⟶ Gr`: for a uniformiser `t` at the
rational point `x` of `X`, a torsor on `X × Spec R` with a trivialisation away from `x × Spec R`
gives by inverse image a torsor on `Spec R⟦t⟧` with a trivialisation on `Spec R((t))`, naturally
in `R`.  In the source `X` is a reduced connected curve, smooth at `x`, and `G` is smooth and
affine; here `X` is any separated scheme with a uniformiser at `x`, and `G` any group scheme.

See more: zhu-intro-affine-grassmannians p.16, zhu-intro-affine-grassmannians p.7
Convention: `G` is constant along `X`, so that `G_x` is `G` over `k⟦t⟧`, the disc at `x` being identified with `Spec k⟦t⟧` by the uniformiser. -/
def restrictToDisc (ht : IsUniformizerAt x t) : pointGrassmannian x G ⟶ torsorGrassmannian G where
  app R := ↾fun c =>
    c.pullback (discMapOver ht R) (puncturedDiscMapOver R ht) (puncturedDiscMapOver_comp ht R)
  naturality R S φ := by
    ext c
    exact (c.pullback_pullback _ _ _ _ _ _).trans
      ((c.pullback_congr (discOverMap_discMapOver ht φ).symm (hom_ext_punctureAt (by
        rw [Category.assoc, Category.assoc, punctureMap_comp, puncturedDiscMapOver_comp,
          ← Category.assoc, puncturedDiscMapOver_comp, Category.assoc,
          ← discOverMap_discMapOver, ← Category.assoc, ← puncturedDiscOverMap_comp,
          Category.assoc])) _).trans (c.pullback_pullback _ _ _ _ _ _).symm)

end Curve

end AlgebraicGeometry
