import Canon.Lemmas.ClassicalLanglands.BunUnipotent.AffineCocycle
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsDescent
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Canon.AlgebraicGeometry.Group.Torsor
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Torsors on affine schemes without cohomology are trivial

A scheme which is flat, surjective and locally of finite presentation over an affine scheme has a
point over a faithfully flat algebra. If a group acts freely, the two images of such a point
differ by the group and its descent one-cocycles are coboundaries, a translate of the point
descends.

## Main results

* `AlgebraicGeometry.exists_point_faithfullyFlat`: a point over a faithfully flat algebra.
* `AlgebraicGeometry.exists_point_descent`: descent of such a point along one-coboundaries.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}}

/-- A scheme which is flat, surjective and locally of finite presentation over `Spec R` has a
point over a faithfully flat `R`-algebra. -/
theorem exists_point_faithfullyFlat (P : Over (Spec R)) [Flat P.hom] [Surjective P.hom]
    [LocallyOfFinitePresentation P.hom] :
    ∃ B : CommAlgCat.{u} R, Module.FaithfullyFlat R B ∧
      Nonempty ((algSpec R).obj (op B) ⟶ P) := by
  classical
  obtain ⟨s, hs⟩ := (isCompact_univ (X := Spec R)).elim_finite_subcover
    (fun U : P.left.affineOpens => P.hom '' (U.1 : Set P.left))
    (fun U => P.hom.isOpenMap _ U.1.2) (fun x _ => by
      obtain ⟨p, rfl⟩ := P.hom.surjective x
      obtain ⟨U, hU, hp, -⟩ := exists_isAffineOpen_mem_and_subset
        (TopologicalSpace.Opens.mem_top p)
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, Set.mem_image_of_mem _ hp⟩)
  let W : Scheme.{u} := ∐ fun U : s => (U.1.1 : P.left.Opens).toScheme
  let w : W ⟶ P.left := Sigma.desc fun U : s => (U.1.1 : P.left.Opens).ι
  have : ∀ U : s, IsAffine (U.1.1 : P.left.Opens).toScheme := fun U => U.1.2
  have : Flat w := inferInstanceAs (Flat (Sigma.desc fun U : s => (U.1.1 : P.left.Opens).ι))
  let f : W ⟶ Spec R := w ≫ P.hom
  have hsurj : Surjective f := by
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hU, p, hp, rfl⟩ : ∃ U ∈ s, ∃ p ∈ (U.1 : Set P.left), P.hom p = x := by
      simpa using hs (Set.mem_univ x)
    refine ⟨(Sigma.ι (fun U : s => (U.1.1 : P.left.Opens).toScheme) ⟨U, hU⟩) ⟨p, hp⟩, ?_⟩
    have e : Sigma.ι (fun U : s => (U.1.1 : P.left.Opens).toScheme) ⟨U, hU⟩ ≫ f =
        U.1.ι ≫ P.hom := by simp [f, w]
    exact congrArg (fun q : U.1.toScheme ⟶ Spec R => q ⟨p, hp⟩) e
  let φ : R ⟶ Γ(W, ⊤) := (Scheme.ΓSpecIso R).inv ≫ f.appTop
  have hfact : W.isoSpec.inv ≫ f = Spec.map φ := by
    rw [Iso.inv_comp_eq]
    change f = W.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop)
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp
  have hff : φ.hom.FaithfullyFlat := (flat_and_surjective_SpecMap_iff φ).mp
    (by rw [← hfact]; exact ⟨inferInstance, inferInstance⟩)
  algebraize [φ.hom]
  refine ⟨CommAlgCat.of R Γ(W, ⊤), hff, ⟨Over.homMk (W.isoSpec.inv ≫ w) ?_⟩⟩
  exact (Category.assoc _ _ _).trans hfact

variable {k : CommRingCat.{u}} {A B : Type u} [CommRing A] [CommRing B] [Algebra k A]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B]

/-- The spectrum of an algebra as a scheme over `Spec k`. -/
abbrev overSpec (A : Type u) [CommRing A] [Algebra k A] : Over (Spec k) :=
  (algSpec k).obj (op (CommAlgCat.of k A))

/-- The morphism of spectra given by a map of algebras. -/
abbrev overSpecMap {A A' : Type u} [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A']
    (φ : A →ₐ[k] A') : overSpec (k := k) A' ⟶ overSpec A :=
  (algSpec k).map (CommAlgCat.ofHom φ).op

/-- Maps of spectra compose as the maps of algebras do, in the opposite order. -/
theorem overSpecMap_comp {A A' A'' : Type u} [CommRing A] [CommRing A'] [CommRing A'']
    [Algebra k A] [Algebra k A'] [Algebra k A''] (φ : A →ₐ[k] A') (ψ : A' →ₐ[k] A'') :
    overSpecMap ψ ≫ overSpecMap φ = overSpecMap (ψ.comp φ) := by
  rw [← Functor.map_comp]
  rfl

open Algebra.TensorProduct in
variable (k A B) in
/-- The tensor square of `B` over `A` is a pushout in `k`-algebras. -/
theorem isPushout_tensorSquare :
    IsPushout (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B))
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B))
      (CommAlgCat.ofHom ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k))
      (CommAlgCat.ofHom ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k)) := by
  refine ⟨⟨CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)⟩, ⟨?_⟩⟩
  · exact (includeLeft : B →ₐ[A] B ⊗[A] B).commutes a |>.trans
      ((includeRight : B →ₐ[A] B ⊗[A] B).commutes a).symm
  refine PushoutCocone.IsColimit.mk _ (fun s => ?_) (fun s => ?_) (fun s => ?_)
    (fun s m h₁ h₂ => ?_)
  all_goals
    let _ : Algebra A s.pt := (s.inl.hom.toRingHom.comp (algebraMap A B)).toAlgebra
    have : IsScalarTower k A s.pt := .of_algebraMap_eq fun c => by
      simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    let l : B →ₐ[A] s.pt := { s.inl.hom.toRingHom with commutes' := fun _ => rfl }
    let r : B →ₐ[A] s.pt :=
      { s.inr.hom.toRingHom with
        commutes' := fun a =>
          (congrArg (fun q => q a) (congrArg CommAlgCat.Hom.hom s.condition)).symm }
  · exact CommAlgCat.ofHom ((productMap l r).restrictScalars k)
  · exact CommAlgCat.hom_ext (AlgHom.ext fun b => productMap_left_apply l r b)
  · exact CommAlgCat.hom_ext (AlgHom.ext fun b => productMap_right_apply l r b)
  · refine CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul x y =>
      have e : x ⊗ₜ[A] y = (includeLeft : B →ₐ[A] B ⊗[A] B) x *
          (includeRight : B →ₐ[A] B ⊗[A] B) y := by simp
      rw [e, map_mul, map_mul]
      exact congrArg₂ (· * ·) (congrArg (fun q => q x) (congrArg CommAlgCat.Hom.hom h₁) |>.trans
        (productMap_left_apply l r x).symm) (congrArg (fun q => q y)
        (congrArg CommAlgCat.Hom.hom h₂) |>.trans (productMap_right_apply l r y).symm)

variable {G P : Over (Spec k)} [GrpObj G] [RightActObj G P]

open Algebra.TensorProduct in
/-- If the two images in `P` of a point over a faithfully flat `A`-algebra differ by an element of
`G`, the action is free there and one-cocycles of `G` are coboundaries, then the point can be
moved by the group to one defined over `A`. -/
theorem exists_point_descent [Module.FaithfullyFlat A B] (x : overSpec (k := k) B ⟶ P)
    {g : overSpec (k := k) (B ⊗[A] B) ⟶ G}
    (hg : lift (overSpecMap ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k) ≫ x) g ≫
        RightActObj.act = overSpecMap ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) ≫ x)
    (hfree : ∀ (p : overSpec (k := k) (B ⊗[A] (B ⊗[A] B)) ⟶ overSpec B)
      (a a' : overSpec (k := k) (B ⊗[A] (B ⊗[A] B)) ⟶ G),
      lift (p ≫ x) a ≫ RightActObj.act = lift (p ≫ x) a' ≫ RightActObj.act → a = a')
    (hG : ∀ g : overSpec (k := k) (B ⊗[A] B) ⟶ G,
      overSpecMap ((coface₁₃ A B).restrictScalars k) ≫ g =
        (overSpecMap ((coface₁₂ A B).restrictScalars k) ≫ g) *
          (overSpecMap ((coface₂₃ A B).restrictScalars k) ≫ g) →
      ∃ h : overSpec (k := k) B ⟶ G, g =
        (overSpecMap ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k) ≫ h)⁻¹ *
          (overSpecMap ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) ≫ h)) :
    ∃ (y : overSpec (k := k) A ⟶ P) (h : overSpec (k := k) B ⟶ G),
      overSpecMap (IsScalarTower.toAlgHom k A B) ≫ y = lift x h ≫ RightActObj.act := by
  let p₁ := overSpecMap ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k)
  let p₂ := overSpecMap ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k)
  let q₁₂ := overSpecMap ((coface₁₂ A B).restrictScalars k)
  let q₁₃ := overSpecMap ((coface₁₃ A B).restrictScalars k)
  let q₂₃ := overSpecMap ((coface₂₃ A B).restrictScalars k)
  have h₁ : q₁₃ ≫ p₁ = q₁₂ ≫ p₁ := by
    refine (overSpecMap_comp _ _).trans (Eq.trans ?_ (overSpecMap_comp _ _).symm)
    exact congrArg overSpecMap (AlgHom.ext fun b => by simp)
  have h₂ : q₁₃ ≫ p₂ = q₂₃ ≫ p₂ := by
    refine (overSpecMap_comp _ _).trans (Eq.trans ?_ (overSpecMap_comp _ _).symm)
    exact congrArg overSpecMap (AlgHom.ext fun b => by simp)
  have h₁₂ : q₁₂ ≫ p₂ = q₂₃ ≫ p₁ := by
    refine (overSpecMap_comp _ _).trans (Eq.trans ?_ (overSpecMap_comp _ _).symm)
    exact congrArg overSpecMap (AlgHom.ext fun b => by simp)
  have e (q : overSpec (k := k) (B ⊗[A] (B ⊗[A] B)) ⟶ overSpec (B ⊗[A] B)) :
      lift ((q ≫ p₁) ≫ x) (q ≫ g) ≫ RightActObj.act = (q ≫ p₂) ≫ x := by
    rw [Category.assoc, Category.assoc, ← comp_lift_assoc, hg]
  have hcocycle : q₁₃ ≫ g = (q₁₂ ≫ g) * (q₂₃ ≫ g) := by
    refine hfree (q₁₃ ≫ p₁) _ _ ?_
    rw [e, RightActObj.act_mul, h₁, e, h₁₂, e, h₂]
  obtain ⟨h, rfl⟩ := hG g hcocycle
  have hx : p₁ ≫ lift x h⁻¹ ≫ RightActObj.act = p₂ ≫ lift x h⁻¹ ≫ RightActObj.act := by
    rw [comp_lift_assoc, comp_lift_assoc, ← hg, GrpObj.comp_inv, GrpObj.comp_inv,
      ← RightActObj.act_mul, mul_inv_cancel_right]
  obtain ⟨y, hy, -⟩ := existsUnique_algSpec_map_comp_eq P
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B))
    (RingHom.faithfullyFlat_algebraMap_iff.mpr ‹_›) (isPushout_tensorSquare k A B)
    (lift x h⁻¹ ≫ RightActObj.act) hx
  exact ⟨y, h⁻¹, hy⟩

end AlgebraicGeometry
