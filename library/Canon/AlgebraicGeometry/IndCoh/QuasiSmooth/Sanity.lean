import Canon.AlgebraicGeometry.IndCoh.QuasiSmooth
import Mathlib.LinearAlgebra.Dual.Lemmas

universe u v₂ u₂

open CategoryTheory MonoidalCategory Simplicial

namespace AlgebraicGeometry

section VectorSpace

variable (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V]

/-- The `k`-point of `V` at `v` gives the linear coordinate `φ ∈ V^*` the value `φ v`: the
`k`-points of the scheme `V` are the vectors of `V`, with the pairing `⟨φ, v⟩ = φ v`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.1.1, unnumbered.
Catalogue: rt-con-presentation-affine-dg-scheme-global-complete-intersection. -/
theorem vectorSpaceScheme.point_coordinate (v : V) (φ : Module.Dual k V) :
    (Spec.preimage (vectorSpaceScheme.point k V v).left).hom
      (SymmetricAlgebra.ι k (Module.Dual k V) φ) = φ v := by
  change (Spec.preimage (Spec.map (CommRingCat.ofHom (SymmetricAlgebra.lift
    (Module.Dual.eval k V v) : vectorSpaceScheme.coordinateRing k V →ₐ[k] k).toRingHom))).hom
      (SymmetricAlgebra.ι k (Module.Dual k V) φ) = φ v
  rw [Spec.preimage_map, CommRingCat.hom_ofHom]
  exact SymmetricAlgebra.lift_ι_apply _ φ

/-- A `k`-point of `V` is the origin if and only if every linear coordinate vanishes at it.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.1.1, unnumbered.
Catalogue: rt-con-presentation-affine-dg-scheme-global-complete-intersection. -/
theorem vectorSpaceScheme.eq_origin_iff
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ vectorSpaceScheme k V) :
    p = vectorSpaceScheme.origin k V ↔ ∀ φ : Module.Dual k V,
      (Spec.preimage p.left).hom (SymmetricAlgebra.ι k (Module.Dual k V) φ) = 0 := by
  constructor
  · rintro rfl φ
    rw [vectorSpaceScheme.origin, vectorSpaceScheme.point_coordinate, map_zero]
  · intro h
    obtain ⟨g, hg⟩ := Spec.map_surjective (p.left : Spec (CommRingCat.of k) ⟶
      Spec (CommRingCat.of (vectorSpaceScheme.coordinateRing k V)))
    have e : Spec.preimage p.left = g := by rw [← hg, Spec.preimage_map]
    have hp : CommRingCat.ofHom (algebraMap k (vectorSpaceScheme.coordinateRing k V)) ≫ g =
        𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hg, Spec.map_id]
      exact Over.w p
    apply Over.OverMorphism.ext
    change p.left = Spec.map (CommRingCat.ofHom (SymmetricAlgebra.lift
      (Module.Dual.eval k V 0) : vectorSpaceScheme.coordinateRing k V →ₐ[k] k).toRingHom)
    rw [← hg]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change vectorSpaceScheme.coordinateRing k V at x
    induction x using SymmetricAlgebra.induction with
    | algebraMap r =>
      have h1 : g.hom (algebraMap k _ r) = r := by
        simpa only [CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, RingHom.coe_comp,
          Function.comp_apply, CommRingCat.hom_id, RingHom.id_apply] using
          congrArg (fun f => f.hom r) hp
      rw [h1]
      exact ((SymmetricAlgebra.lift _).commutes r).symm
    | ι φ =>
      have h2 := h φ
      rw [e] at h2
      rw [h2]
      exact ((SymmetricAlgebra.lift_ι_apply _ φ).trans (map_zero φ)).symm
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The degenerate case `V = 0`: the origin `pt → V` is an isomorphism if and only if `V` is the
zero space (for `V ≠ 0` the scheme `V` has `k`-points other than the origin).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.1.1, unnumbered.
Catalogue: rt-con-presentation-affine-dg-scheme-global-complete-intersection. -/
theorem vectorSpaceScheme.isIso_origin_iff :
    IsIso (vectorSpaceScheme.origin k V) ↔ Subsingleton V := by
  constructor
  · intro _
    have h0 : ∀ v : V, v = 0 := fun v => by
      have hp : vectorSpaceScheme.point k V v = vectorSpaceScheme.origin k V := by
        have h : vectorSpaceScheme.point k V v ≫ inv (vectorSpaceScheme.origin k V) = 𝟙 _ :=
          Over.mkIdTerminal.hom_ext _ _
        rw [← Category.comp_id (vectorSpaceScheme.point k V v),
          ← IsIso.inv_hom_id (vectorSpaceScheme.origin k V), ← Category.assoc, h,
          Category.id_comp]
      rw [← Module.forall_dual_apply_eq_zero_iff k]
      intro φ
      rw [← vectorSpaceScheme.point_coordinate k V v φ]
      exact (vectorSpaceScheme.eq_origin_iff k V _).1 hp φ
    exact ⟨fun v w => (h0 v).trans (h0 w).symm⟩
  · intro _
    let f := SymmetricAlgebra.lift (R := k) (M := Module.Dual k V) (Module.Dual.eval k V 0)
    have hsurj : Function.Surjective f := fun c => ⟨algebraMap k _ c, f.commutes c⟩
    have key : ∀ x, x = algebraMap k _ (f x) := by
      intro x
      induction x using SymmetricAlgebra.induction with
      | algebraMap r => rw [f.commutes r, Algebra.algebraMap_self, RingHom.id_apply]
      | ι φ =>
        have : φ = 0 := LinearMap.ext fun v => by
          rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]
        subst this
        rw [map_zero, map_zero, map_zero]
      | mul a b ha hb => rw [map_mul, map_mul, ← ha, ← hb]
      | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
    have hinj : Function.Injective f := fun a b hab => by rw [key a, key b, hab]
    let e := RingEquiv.ofBijective f.toRingHom ⟨hinj, hsurj⟩
    have : IsIso (CommRingCat.ofHom f.toRingHom) := e.toCommRingCatIso.isIso_hom
    have : IsIso (vectorSpaceScheme.origin k V).left := by
      change IsIso (Spec.map (CommRingCat.ofHom f.toRingHom))
      infer_instance
    have : IsIso ((Over.forget _).map (vectorSpaceScheme.origin k V)) := this
    exact isIso_of_reflects_iso _ (Over.forget _)

variable {k} (G : DerivedGeometry.{u, u + 1, v₂, u₂} (Over (Spec (CommRingCat.of k))))

/-- The derived zero locus `U ×^L_V pt` of any `s : U → V` on a smooth `U`, affine or not, is a
global complete intersection (when it is affine).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.1.1, unnumbered.
Catalogue: rt-con-presentation-affine-dg-scheme-global-complete-intersection. -/
theorem DerivedGeometry.GlobalCompleteIntersection.nonempty_derivedZeroLocus
    (U : Over (Spec (CommRingCat.of k))) (hU : Smooth U.hom) (V : ModuleCat.{u} k)
    [Module.Finite k V] (s : U ⟶ vectorSpaceScheme k V)
    (hZ : IsAffine (nerveEquiv (G.trunc.app _
      (G.derivedFiberProduct s (vectorSpaceScheme.origin k V)))).left) :
    Nonempty (G.GlobalCompleteIntersection
      (G.derivedFiberProduct s (vectorSpaceScheme.origin k V))) :=
  ⟨{ isAffine := hZ, U := U, smooth := hU, V := V, s := s, equiv := Iso.refl _ }⟩

/-- Being a global complete intersection is invariant under equivalence of affine DG schemes.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.1.1, unnumbered.
Catalogue: rt-con-presentation-affine-dg-scheme-global-complete-intersection. -/
theorem DerivedGeometry.GlobalCompleteIntersection.nonempty_of_iso {z z' : G.DSch _⦋0⦌}
    (P : G.GlobalCompleteIntersection z) (e : G.hoObj z ≅ G.hoObj z')
    (hZ' : IsAffine (nerveEquiv (G.trunc.app _ z')).left) :
    Nonempty (G.GlobalCompleteIntersection z') :=
  ⟨{ P with isAffine := hZ', equiv := e.symm ≪≫ P.equiv }⟩

/-- A DG scheme whose classical truncation is not affine has no presentation as a global complete
intersection.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.1.1, unnumbered.
Catalogue: rt-con-presentation-affine-dg-scheme-global-complete-intersection. -/
theorem DerivedGeometry.GlobalCompleteIntersection.isEmpty_of_not_isAffine {z : G.DSch _⦋0⦌}
    (h : ¬ IsAffine (nerveEquiv (G.trunc.app _ z)).left) :
    IsEmpty (G.GlobalCompleteIntersection z) :=
  ⟨fun P => h P.isAffine⟩

/-- Instance search finds that the vector space `V` of a presentation is finite-dimensional.
Catalogue: rt-con-presentation-affine-dg-scheme-global-complete-intersection. -/
example {z : G.DSch _⦋0⦌} (P : G.GlobalCompleteIntersection z) : Module.Finite k P.V :=
  inferInstance

end VectorSpace

end AlgebraicGeometry
