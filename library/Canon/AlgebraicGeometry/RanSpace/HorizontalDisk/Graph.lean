import Canon.AlgebraicGeometry.RanSpace.FactorizationSpace
import Canon.AlgebraicGeometry.RanSpace.HorizontalDisk.Section
import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.Graph
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Graphs of points of the Ran space

Let `X = Spec R` be an affine scheme over `Spec k`. A point over `S` of the Ran space of `X` is a
finite set of maps from the reduction of `S` to `X`. The functions on `X × S` that vanish on the
graphs of these maps form an ideal, which pulls back along a map of test schemes, turns unions into
intersections and is comaximal for disjoint points.

## Main definitions

* `ComplementaryLemmas.functionsOn`: the algebra of functions on an affine scheme over `Spec k`.
* `ComplementaryLemmas.graphIdeal`: the ideal of the graph of a point of the Ran space.
-/

universe u

open CategoryTheory Opposite TensorProduct AlgebraicGeometry AlgebraicGeometry.Prestack
open AlgebraicGeometry.AffineScheme

noncomputable section

namespace ComplementaryLemmas

variable {k R : Type u} [CommRing k] [CommRing R]

/-- The ring map `R → Γ(T)` of a morphism `T → Spec R`. -/
def specPointHom {T : Scheme.{u}} (a : T ⟶ Spec (CommRingCat.of R)) : R →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ a.appTop).hom

theorem specPointHom_comp {T T' : Scheme.{u}} (g : T' ⟶ T) (a : T ⟶ Spec (CommRingCat.of R)) :
    specPointHom (g ≫ a) = g.appTop.hom.comp (specPointHom a) := by
  rw [specPointHom, Scheme.Hom.comp_appTop]
  rfl

theorem toSpecΓ_specPointHom {T : Scheme.{u}} (a : T ⟶ Spec (CommRingCat.of R)) :
    T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (specPointHom a)) = a := by
  change T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ a.appTop) = a
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

theorem exists_comp_eq_comp {T : Scheme.{u}} [IsAffine T] {a b : T ⟶ Spec (CommRingCat.of R)}
    {K : Type u} [CommRing K] (g : Γ(T, ⊤) →+* K)
    (h : g.comp (specPointHom a) = g.comp (specPointHom b)) :
    ∃ g' : Spec (CommRingCat.of K) ⟶ T, g' ≫ a = g' ≫ b := by
  refine ⟨Spec.map (CommRingCat.ofHom g) ≫ inv T.toSpecΓ, ?_⟩
  have e (c : T ⟶ Spec (CommRingCat.of R)) :
      (Spec.map (CommRingCat.ofHom g) ≫ inv T.toSpecΓ) ≫ c =
        Spec.map (CommRingCat.ofHom (g.comp (specPointHom c))) := by
    conv_lhs => rw [← toSpecΓ_specPointHom c]
    rw [Category.assoc, IsIso.inv_hom_id_assoc, ← Spec.map_comp]
    rfl
  rw [e, e, h]

/-- The `k`-algebra of functions on an affine scheme over `Spec k`. -/
def functionsOn (S : AffineOver (Spec (CommRingCat.of k))) : CommAlgCat.{u} k :=
  letI := (specPointHom S.hom).toAlgebra
  CommAlgCat.of k Γ(forgetToScheme.obj S.left, ⊤)

/-- The pullback of functions along a morphism over `Spec k`. -/
def functionsMap {S S' : AffineOver (Spec (CommRingCat.of k))} (g : S' ⟶ S) :
    functionsOn S →ₐ[k] functionsOn S' where
  toRingHom := (forgetToScheme.map g.left).appTop.hom
  commutes' r := by
    change (forgetToScheme.map g.left).appTop.hom (specPointHom S.hom r) = specPointHom S'.hom r
    rw [← CostructuredArrow.w g, specPointHom_comp]
    rfl

theorem functionsMap_id (S : AffineOver (Spec (CommRingCat.of k))) :
    functionsMap (𝟙 S) = AlgHom.id k _ := AlgHom.ext fun s => by
  change (forgetToScheme.map (𝟙 S.left)).appTop.hom s = s
  rw [forgetToScheme.map_id]
  rfl

theorem functionsMap_comp {S S' S'' : AffineOver (Spec (CommRingCat.of k))} (f : S'' ⟶ S')
    (g : S' ⟶ S) : functionsMap (f ≫ g) = (functionsMap f).comp (functionsMap g) :=
  AlgHom.ext fun s => by
    change (forgetToScheme.map (f.left ≫ g.left)).appTop.hom s = _
    rw [forgetToScheme.map_comp, Scheme.Hom.comp_appTop]
    rfl

/-- The reduction `S_red` of an affine scheme `S` over `Spec k`. -/
abbrev reduced (S : AffineOver (Spec (CommRingCat.of k))) : AffineOver (Spec (CommRingCat.of k)) :=
  CostructuredArrow.mk (Y := reduction.obj S.left)
    (forgetToScheme.map (fromReduction.app S.left) ≫ S.hom)

/-- The closed immersion of `S_red` in `S`. -/
abbrev fromReduced (S : AffineOver (Spec (CommRingCat.of k))) : reduced S ⟶ S :=
  CostructuredArrow.homMk (fromReduction.app S.left) rfl

/-- The map `S'_red → S_red` of a morphism `S' → S`. -/
abbrev reducedMap {S S' : AffineOver (Spec (CommRingCat.of k))} (g : S' ⟶ S) :
    reduced S' ⟶ reduced S :=
  CostructuredArrow.homMk (reduction.map g.left) (by
    change forgetToScheme.map _ ≫ forgetToScheme.map _ ≫ S.hom = forgetToScheme.map _ ≫ S'.hom
    rw [← Category.assoc, ← Functor.map_comp, fromReduction.naturality g.left, Functor.map_comp,
      Category.assoc, Functor.id_map, CostructuredArrow.w])

variable [Algebra k R]

variable (k R) in
/-- The structure map of `X = Spec R` over `Spec k`. -/
abbrev structureMap : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k R))

theorem specPointHom_structureMap {T : Scheme.{u}} (a : T ⟶ Spec (CommRingCat.of R)) :
    specPointHom (a ≫ structureMap k R) = (specPointHom a).comp (algebraMap k R) := by
  rw [specPointHom, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

variable {S S' : (AffineOver (Spec (CommRingCat.of k)))ᵒᵖ}

/-- The `k`-algebra map `R → Γ(S_red)` of a point `a : S_red → X`. -/
def redPointHom (a : (redPointsOver (structureMap k R)).obj S) :
    R →ₐ[k] functionsOn (reduced S.unop) where
  toRingHom := specPointHom a.1
  commutes' r := by
    have h := RingHom.congr_fun (specPointHom_structureMap a.1) r
    rw [a.2] at h
    exact h.symm

/-- The restriction of functions on `X × S` to the graph of a point `a : S_red → X`. -/
def graphHom (a : (redPointsOver (structureMap k R)).obj S) :
    R ⊗[k] functionsOn S.unop →ₐ[k] functionsOn (reduced S.unop) :=
  Algebra.TensorProduct.productMap (redPointHom a) (functionsMap (fromReduced S.unop))

theorem graphHom_map (g : S ⟶ S') (a : (redPointsOver (structureMap k R)).obj S) :
    (graphHom ((redPointsOver (structureMap k R)).map g a)).comp
        ((HorizontalSection.baseChange (functionsMap g.unop)).restrictScalars k) =
      (functionsMap (reducedMap g.unop)).comp (graphHom a) := by
  refine Algebra.TensorProduct.ext' fun r s => ?_
  have h₁ : redPointHom ((redPointsOver (structureMap k R)).map g a) r =
      functionsMap (reducedMap g.unop) (redPointHom a r) :=
    RingHom.congr_fun (specPointHom_comp _ a.1) r
  have h₂ : functionsMap (fromReduced S'.unop) (functionsMap g.unop s) =
      functionsMap (reducedMap g.unop) (functionsMap (fromReduced S.unop) s) := by
    have e : fromReduced S'.unop ≫ g.unop = reducedMap g.unop ≫ fromReduced S.unop :=
      CostructuredArrow.hom_ext _ _ (fromReduction.naturality g.unop.left).symm
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← functionsMap_comp, ← functionsMap_comp, e]
  change graphHom _ (Algebra.TensorProduct.map _ _ (r ⊗ₜ[k] s)) = _
  rw [Algebra.TensorProduct.map_tmul]
  refine (Algebra.TensorProduct.productMap_apply_tmul ..).trans ?_
  rw [AlgHom.comp_apply]
  refine Eq.trans ?_ (congrArg _ (Algebra.TensorProduct.productMap_apply_tmul ..)).symm
  rw [map_mul, ← h₁, ← h₂]
  rfl

/-- The ideal of the functions on `X × S` that vanish on the graph of a point of the Ran space. -/
def graphIdeal (x : (ran (structureMap k R)).obj S) : Ideal (R ⊗[k] functionsOn S.unop) :=
  ⨅ a ∈ x.1, RingHom.ker (graphHom a)

theorem graphIdeal_le_comap (g : S ⟶ S') (x : (ran (structureMap k R)).obj S) :
    graphIdeal x ≤ (graphIdeal ((ran (structureMap k R)).map g x)).comap
      (HorizontalSection.baseChange (functionsMap g.unop)) := by
  intro f hf
  refine Ideal.mem_comap.2 ((Submodule.mem_iInf _).2 fun a' => (Submodule.mem_iInf _).2 ?_)
  rintro ⟨a, ha, rfl⟩
  have h : graphHom a f = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hf a) ha
  exact (AlgHom.congr_fun (graphHom_map g a) f).trans
    ((congrArg (functionsMap (reducedMap g.unop)) h).trans (map_zero _))

theorem graphIdeal_union (x y : (ran (structureMap k R)).obj S) :
    graphIdeal ((ranUnion (structureMap k R)).app S (x, y)) = graphIdeal x ⊓ graphIdeal y :=
  iInf_union

theorem graphIdeal_sup {x y : (ran (structureMap k R)).obj S}
    (h : RanDisjoint (structureMap k R) x y) : graphIdeal x ⊔ graphIdeal y = ⊤ := by
  have key (a b) (ha : a ∈ x.1) (hb : b ∈ y.1) :
      RingHom.ker (graphHom a) ⊔ RingHom.ker (graphHom b) = ⊤ :=
    sup_ker_productMap_eq_top _ _ (surjective_appTop_fromReduction S.unop.left) fun K _ g hg => by
      have : IsAffine (forgetToScheme.obj (reduction.obj S.unop.left)) := isAffine_affineScheme _
      obtain ⟨g', hg'⟩ := exists_comp_eq_comp (a := a.1) (b := b.1) g hg
      exact h a ha b hb K g' hg'
  have e (z : (ran (structureMap k R)).obj S) :
      graphIdeal z = ⨅ a ∈ z.2.1.toFinset, RingHom.ker (graphHom a) := by
    simp only [graphIdeal, Set.Finite.mem_toFinset]
  rw [e, e]
  exact Ideal.iInf_sup_eq_top fun a ha => Ideal.sup_iInf_eq_top fun b hb =>
    key a b (x.2.1.mem_toFinset.1 ha) (y.2.1.mem_toFinset.1 hb)

end ComplementaryLemmas
