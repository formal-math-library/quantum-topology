/-
Tests for `(X, E)`-structures on smooth manifolds.
-/
import Canon.Geometry.Manifold.VectorBundle.TangentialStructure
import Canon.Lemmas.Manifold.TotalSpaceHomeomorph
import Canon.Lemmas.Tangle.Higher.SphereFraming
import Canon.Lemmas.Tangle.Higher.StableFramingTrivialization
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tests for `VectorBundle.TangentialStructure`

* Examples: the tautological `(M, TM)`-structure of any manifold (`tangent`); the framings of
  `ℝ^k` by continuous families of isomorphisms (`ofFamily`, `exists_of_le`, `exists_exp`); a
  point with a frame of a fibre of any bundle (`ofFrame`); the sphere `S^n` with its
  `(n + 1)`-framing (`ofSphere`, `nonempty_sphere`).
* What fails: a discontinuous family of isomorphisms (`not_sign`); manifolds of dimension
  larger than the rank (`isEmpty_of_lt`).
* Properties: for `n = k` a structure is an isomorphism `TM ≅ f*E` (`tangentHomeomorph`,
  `ofTangentIso`); over a point the structures are the tangential framings (`framingEquiv`,
  `trivialHomeomorph`), which are the stable framings `HigherTangle.StableFraming` of the
  library (`stableFramingEquiv`); the bundle map to `E` is continuous (`continuous_lift`);
  change of the pair `(X, E)` (`map`).
-/

namespace VectorBundle.TangentialStructure.Sanity

open Bundle
open scoped Manifold ContDiff

section General

variable {n k : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {X : Type*} [TopologicalSpace X] {E : X → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- A manifold of dimension larger than the rank of `E` has no `(X, E)`-structure, unless it is
empty: the fibres of `TM ⊕ ℝ^0` have dimension `k`, those of `E` dimension `n`. -/
theorem isEmpty_of_lt (h : n < k) [Nonempty M] : IsEmpty (TangentialStructure n k I M E) := by
  refine ⟨fun θ => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have h1 := (θ.triv x).toLinearEquiv.finrank_eq
  rw [finrank_fiber (EuclideanSpace ℝ (Fin n)) E] at h1
  have h2 : Module.finrank ℝ (TangentSpace I x × EuclideanSpace ℝ (Fin (n - k))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) := rfl
  rw [h2, Module.finrank_prod] at h1
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h1
  omega

/-- The bundle map `TM ⊕ (M × ℝ^(n - k)) → E` over `f` that a structure gives is continuous. -/
theorem continuous_lift (θ : TangentialStructure n k I M E) :
    Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))
        ((TangentSpace I : M → Type _) ×ᵇ Bundle.Trivial M (EuclideanSpace ℝ (Fin (n - k)))) =>
      (⟨θ.toContinuousMap v.proj, θ.triv v.proj v.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) :=
  (Pullback.continuous_lift (EuclideanSpace ℝ (Fin n)) E θ.toContinuousMap).comp
    θ.isHomeomorph_triv.continuous

/-- Change of the pair `(X, E)`: a structure for the pullback of a bundle `E'` over `Y` along
`g : X → Y` is a structure for `(Y, E')`, with map `g ∘ f` and the same isomorphisms. -/
noncomputable def map {Y : Type*} [TopologicalSpace Y] {E' : Y → Type*} [∀ y, AddCommMonoid (E' y)]
    [∀ y, Module ℝ (E' y)] [∀ y, TopologicalSpace (E' y)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E')]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E']
    (g : C(X, Y)) (θ : TangentialStructure n k I M ((g : X → Y) *ᵖ E')) :
    TangentialStructure n k I M E' where
  toContinuousMap := g.comp θ.toContinuousMap
  triv := θ.triv
  isHomeomorph_triv := (pullbackCompHomeomorph (EuclideanSpace ℝ (Fin n)) E' θ.toContinuousMap g
    θ.toContinuousMap.continuous).isHomeomorph.comp θ.isHomeomorph_triv

/-- A structure for a trivial bundle over `X` is a framing of `TM ⊕ (M × ℝ^(n - k))`: its
total space becomes the product `M × ℝ^n`. -/
noncomputable def trivialHomeomorph
    (θ : TangentialStructure n k I M (Bundle.Trivial X (EuclideanSpace ℝ (Fin n)))) :
    TotalSpace (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))
        ((TangentSpace I : M → Type _) ×ᵇ Bundle.Trivial M (EuclideanSpace ℝ (Fin (n - k)))) ≃ₜ
      M × EuclideanSpace ℝ (Fin n) :=
  (θ.isHomeomorph_triv.homeomorph _).trans (pullbackTrivialHomeomorph (EuclideanSpace ℝ (Fin n))
    θ.toContinuousMap θ.toContinuousMap.continuous)

/-- The framing sends a vector over `x` to the pair of `x` and its image in `ℝ^n`. -/
theorem trivialHomeomorph_apply
    (θ : TangentialStructure n k I M (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))))
    (v : TotalSpace (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))
      ((TangentSpace I : M → Type _) ×ᵇ Bundle.Trivial M (EuclideanSpace ℝ (Fin (n - k))))) :
    trivialHomeomorph θ v = (v.proj, θ.triv v.proj v.2) :=
  rfl

/-- Over a point the structures are the tangential framings: the families of linear
isomorphisms `T_x M × ℝ^(n - k) ≃ ℝ^n` that make up a homeomorphism from the total space of
`TM ⊕ (M × ℝ^(n - k))` onto `M × ℝ^n`, that is, the trivializations of that bundle. -/
noncomputable def framingEquiv :
    TangentialStructure n k I M (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin n))) ≃
      {τ : ∀ x : M, (TangentSpace I x × EuclideanSpace ℝ (Fin (n - k))) ≃L[ℝ]
          EuclideanSpace ℝ (Fin n) //
        IsHomeomorph fun v : TotalSpace
            (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))
            ((TangentSpace I : M → Type _) ×ᵇ
              Bundle.Trivial M (EuclideanSpace ℝ (Fin (n - k)))) =>
          ((v.proj, τ v.proj v.2) : M × EuclideanSpace ℝ (Fin n))} where
  toFun θ := ⟨θ.triv, (trivialHomeomorph θ).isHomeomorph⟩
  invFun τ := ⟨ContinuousMap.const M (), τ.1, (pullbackTrivialHomeomorph
    (EuclideanSpace ℝ (Fin n)) (fun _ : M => ()) continuous_const).symm.isHomeomorph.comp τ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The framing of a structure for a trivial bundle is inverted by the inverse isomorphisms. -/
theorem trivialHomeomorph_symm_apply
    (θ : TangentialStructure n k I M (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))))
    (p : M × EuclideanSpace ℝ (Fin n)) :
    (trivialHomeomorph θ).symm p = ⟨p.1, (θ.triv p.1).symm p.2⟩ := by
  rw [Homeomorph.symm_apply_eq, trivialHomeomorph_apply]
  exact Prod.ext rfl ((θ.triv p.1).apply_symm_apply p.2).symm

/-- Over a point the structures are the `n`-framings of `M` of the library, the stable framings
`HigherTangle.StableFraming` of `M` stabilised by `ℝ^(n - k)` with values in `ℝ^n`. -/
noncomputable def stableFramingEquiv :
    TangentialStructure n k I M (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin n))) ≃
      HigherTangle.StableFraming I M (EuclideanSpace ℝ (Fin (n - k)))
        (EuclideanSpace ℝ (Fin n)) where
  toFun θ := ⟨θ.triv,
    (continuous_snd.comp (trivialHomeomorph θ).continuous).comp
      (HigherTangle.stableTangentHomeomorph I M (EuclideanSpace ℝ (Fin (n - k)))).symm.continuous,
    ((HigherTangle.stableTangentHomeomorph I M (EuclideanSpace ℝ (Fin (n - k)))).continuous.comp
      (trivialHomeomorph θ).symm.continuous).congr fun p => by
        rw [Function.comp_apply, trivialHomeomorph_symm_apply]
        rfl⟩
  invFun τ := ⟨ContinuousMap.const M (), τ.1, (pullbackTrivialHomeomorph
    (EuclideanSpace ℝ (Fin n)) (fun _ : M => ()) continuous_const).symm.isHomeomorph.comp
      τ.toHomeomorph.isHomeomorph⟩
  left_inv _ := rfl
  right_inv _ := rfl

end General

section Equidimensional

variable {k : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {X : Type*} [TopologicalSpace X] {E : X → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin k)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin k)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) E]

/-- For `n = k` an isomorphism of vector bundles `TM ≅ f*E` is an `(X, E)`-structure. -/
noncomputable def ofTangentIso (f : C(M, X)) (τ : ∀ x : M, TangentSpace I x ≃L[ℝ] E (f x))
    (hτ : IsHomeomorph fun v : TotalSpace (EuclideanSpace ℝ (Fin k))
        (TangentSpace I : M → Type _) =>
      (⟨v.proj, τ v.proj v.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin k)) (f *ᵖ E))) :
    TangentialStructure k k I M E where
  toContinuousMap := f
  triv x := (ContinuousLinearEquiv.prodOfSubsingleton (TangentSpace I x)
    (EuclideanSpace ℝ (Fin (k - k))) (EuclideanSpace.subsingleton_fin_sub le_rfl)).trans (τ x)
  isHomeomorph_triv := hτ.comp (prodTrivialHomeomorph (EuclideanSpace ℝ (Fin k))
    (TangentSpace I : M → Type _) (EuclideanSpace ℝ (Fin (k - k)))
    (EuclideanSpace.subsingleton_fin_sub le_rfl)).isHomeomorph

/-- The isomorphisms of the structure made from `TM ≅ f*E` are those of `TM ≅ f*E`. -/
theorem ofTangentIso_triv (f : C(M, X)) (τ : ∀ x : M, TangentSpace I x ≃L[ℝ] E (f x))
    (hτ : IsHomeomorph fun v : TotalSpace (EuclideanSpace ℝ (Fin k))
        (TangentSpace I : M → Type _) =>
      (⟨v.proj, τ v.proj v.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin k)) (f *ᵖ E)))
    (x : M) (v : TangentSpace I x) (t : EuclideanSpace ℝ (Fin (k - k))) :
    (ofTangentIso f τ hτ).triv x (v, t) = τ x v :=
  rfl

/-- For `n = k` an `(X, E)`-structure is an isomorphism of `TM` with `f*E`: the homeomorphism
of the total spaces, linear on every tangent space. -/
noncomputable def tangentHomeomorph (θ : TangentialStructure k k I M E) :
    TotalSpace (EuclideanSpace ℝ (Fin k)) (TangentSpace I : M → Type _) ≃ₜ
      TotalSpace (EuclideanSpace ℝ (Fin k)) (θ.toContinuousMap *ᵖ E) :=
  (prodTrivialHomeomorph (EuclideanSpace ℝ (Fin k)) (TangentSpace I : M → Type _)
    (EuclideanSpace ℝ (Fin (k - k))) (EuclideanSpace.subsingleton_fin_sub le_rfl)).symm.trans
      (θ.isHomeomorph_triv.homeomorph _)

/-- The isomorphism `TM ≅ f*E` of a structure with `n = k` is `triv` on tangent vectors. -/
theorem tangentHomeomorph_apply (θ : TangentialStructure k k I M E)
    (v : TotalSpace (EuclideanSpace ℝ (Fin k)) (TangentSpace I : M → Type _)) :
    tangentHomeomorph θ v = ⟨v.proj, θ.triv v.proj (v.2, 0)⟩ :=
  rfl

variable (I M) in
/-- Every smooth manifold `M` of dimension `k` has an `(M, TM)`-structure: the identity map
of `M` with the identity of its tangent bundle. -/
noncomputable def tangent : TangentialStructure k k I M (TangentSpace I : M → Type _) :=
  ofTangentIso (ContinuousMap.id M) (fun x => ContinuousLinearEquiv.refl ℝ (TangentSpace I x))
    (pullbackIdHomeomorph (EuclideanSpace ℝ (Fin k)) (TangentSpace I : M → Type _)).isHomeomorph

/-- The tautological structure has the identity map and the identity on tangent vectors. -/
theorem tangent_triv (x : M) (v : TangentSpace I x) (t : EuclideanSpace ℝ (Fin (k - k))) :
    (tangent I M).toContinuousMap x = x ∧ (tangent I M).triv x (v, t) = v :=
  ⟨rfl, rfl⟩

end Equidimensional

section Model

variable {n k : ℕ} {X : Type*} [TopologicalSpace X]

/-- Framings of `ℝ^k`: a map `f : ℝ^k → X` and a family of linear isomorphisms
`φ x : ℝ^k × ℝ^(n - k) ≃ ℝ^n`, continuous in `x` with its inverses for the operator norm, make
a structure on `ℝ^k` for the trivial bundle of rank `n` over `X`. -/
noncomputable def ofFamily (f : C(EuclideanSpace ℝ (Fin k), X))
    (φ : EuclideanSpace ℝ (Fin k) →
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hφ : Continuous fun x => (φ x : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))
      →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hφ' : Continuous fun x => ((φ x).symm : EuclideanSpace ℝ (Fin n) →L[ℝ]
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))))) :
    TangentialStructure n k 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) where
  toContinuousMap := f
  triv x := φ x
  isHomeomorph_triv :=
    ((pullbackTrivialHomeomorph (EuclideanSpace ℝ (Fin n)) f f.continuous).symm.isHomeomorph.comp
      (ContinuousLinearEquiv.familyHomeomorph φ hφ hφ').isHomeomorph).comp
      (tangentProdTrivialHomeomorph (EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin (n - k)))).isHomeomorph

/-- The structure of a family of isomorphisms has that family as its isomorphisms. -/
theorem ofFamily_triv (f : C(EuclideanSpace ℝ (Fin k), X))
    (φ : EuclideanSpace ℝ (Fin k) →
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hφ : Continuous fun x => (φ x : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))
      →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hφ' : Continuous fun x => ((φ x).symm : EuclideanSpace ℝ (Fin n) →L[ℝ]
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))))
    (x : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℝ (Fin k))
    (t : EuclideanSpace ℝ (Fin (n - k))) :
    (ofFamily f φ hφ hφ').toContinuousMap = f ∧ (ofFamily f φ hφ hφ').triv x (v, t) = φ x (v, t) :=
  ⟨rfl, rfl⟩

/-- For `k ≤ n`, every continuous map from `ℝ^k` to a space `X` underlies a structure for the
trivial bundle of rank `n` over `X`. -/
theorem exists_of_le (h : k ≤ n) (f : C(EuclideanSpace ℝ (Fin k), X)) :
    ∃ θ : TangentialStructure n k 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))), θ.toContinuousMap = f := by
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [Module.finrank_prod]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega
  exact ⟨ofFamily f (fun _ => ContinuousLinearEquiv.ofFinrankEq hrank) continuous_const
    continuous_const, rfl⟩

end Model

section Point

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {E : X → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The case `k = 0` for any bundle: a point `b` of `X` with a frame of the fibre of `E` at
`b` is an `(X, E)`-structure on the one-point manifold `ℝ^0`. -/
noncomputable def ofFrame (b : X) (φ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E b) :
    TangentialStructure n 0 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) E where
  toContinuousMap := ContinuousMap.const _ b
  triv _ := (ContinuousLinearEquiv.uniqueProd ℝ (EuclideanSpace ℝ (Fin (n - 0)))
    (EuclideanSpace ℝ (Fin 0))).trans φ
  isHomeomorph_triv :=
    ((pullbackConstHomeomorph (EuclideanSpace ℝ (Fin n)) E b).symm.isHomeomorph.comp
      ((Homeomorph.refl (EuclideanSpace ℝ (Fin 0))).prodCongr
        ((Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0))
          (EuclideanSpace ℝ (Fin (n - 0)))).trans φ.toHomeomorph)).isHomeomorph).comp
      (tangentProdTrivialHomeomorph (EuclideanSpace ℝ (Fin 0))
        (EuclideanSpace ℝ (Fin (n - 0)))).isHomeomorph

/-- The structure of a frame at `b` sends the point to `b` and `ℝ^n` to the fibre by the
frame. -/
theorem ofFrame_triv (b : X) (φ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E b)
    (x v : EuclideanSpace ℝ (Fin 0)) (t : EuclideanSpace ℝ (Fin n)) :
    (ofFrame b φ).toContinuousMap x = b ∧ (ofFrame b φ).triv x (v, t) = φ t :=
  ⟨rfl, rfl⟩

end Point

section Sphere

/-- The sphere `S^n` has a structure for the trivial bundle of rank `n + 1` over a point (an
`(n + 1)`-framing), though `S^2` has no framing of its tangent bundle: at the point `z` the
tangent vector `v` and the vector `t` of the added line go to `d(incl)_z v + e t • z`, for an
identification `e` of the line `ℝ^(n + 1 - n)` with `ℝ`. -/
noncomputable def ofSphere (n : ℕ) (e : EuclideanSpace ℝ (Fin (n + 1 - n)) ≃L[ℝ] ℝ) :
    TangentialStructure (n + 1) n (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin (n + 1)))) :=
  stableFramingEquiv.symm ⟨fun z => ((ContinuousLinearEquiv.refl ℝ _).prodCongr e).trans
      ((HigherTangle.StableFraming.sphere n).1 z),
    ((HigherTangle.StableFraming.sphere n).2.1.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd))).congr fun _ => rfl,
    ((continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)).comp
      (HigherTangle.StableFraming.sphere n).2.2).congr fun _ => rfl⟩

/-- The isomorphisms of the structure of the sphere: the differential of the inclusion into
`ℝ^(n + 1)` on the tangent vectors, the position vector on the added line. -/
theorem ofSphere_triv (n : ℕ) (e : EuclideanSpace ℝ (Fin (n + 1 - n)) ≃L[ℝ] ℝ)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v : TangentSpace (𝓡 n) z)
    (t : EuclideanSpace ℝ (Fin (n + 1 - n))) :
    (ofSphere n e).triv z (v, t) =
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) z v + e t • (z : EuclideanSpace ℝ (Fin (n + 1))) :=
  HigherTangle.StableFraming.sphere_apply z v (e t)

/-- Every sphere `S^n` has a structure for the trivial bundle of rank `n + 1` over a point. -/
theorem nonempty_sphere (n : ℕ) :
    Nonempty (TangentialStructure (n + 1) n (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin (n + 1))))) :=
  ⟨ofSphere n (ContinuousLinearEquiv.ofFinrankEq (by simp))⟩

end Sphere

section Line

/-- A framing need not be constant: on the line, multiplying the tangent vectors at `x` by
`exp x` is a structure for the trivial line bundle over a point. -/
theorem exists_exp :
    ∃ θ : TangentialStructure 1 1 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin 1))),
      ∀ (x v : EuclideanSpace ℝ (Fin 1)) (t : EuclideanSpace ℝ (Fin (1 - 1))),
        θ.triv x (v, t) = Real.exp (x 0) • v := by
  have hR : Subsingleton (EuclideanSpace ℝ (Fin (1 - 1))) :=
    EuclideanSpace.subsingleton_fin_sub le_rfl
  have hx : Continuous fun x : EuclideanSpace ℝ (Fin 1) => Real.exp (x 0) :=
    Real.continuous_exp.comp (EuclideanSpace.proj (0 : Fin 1)).continuous
  refine ⟨ofFamily (ContinuousMap.const _ ()) (fun x =>
    (ContinuousLinearEquiv.prodOfSubsingleton (EuclideanSpace ℝ (Fin 1)) _ hR).trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp (x 0)) (Real.exp_pos _).ne')))
    ?_ ?_, fun x v t => rfl⟩
  · refine (hx.smul (continuous_const (y := ((ContinuousLinearEquiv.prodOfSubsingleton
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin (1 - 1))) hR :
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (1 - 1))) →L[ℝ]
          EuclideanSpace ℝ (Fin 1)))))).congr fun x => ?_
    exact ContinuousLinearMap.ext fun p => rfl
  · refine ((hx.inv₀ fun x => (Real.exp_pos _).ne').smul (continuous_const
      (y := (((ContinuousLinearEquiv.prodOfSubsingleton (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin (1 - 1))) hR).symm : EuclideanSpace ℝ (Fin 1) →L[ℝ]
          (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (1 - 1)))))))).congr fun x => ?_
    exact ContinuousLinearMap.ext fun w => Prod.ext rfl (Subsingleton.elim _ _)

/-- Flipping the sign of the tangent vectors over the negative half-line is not a structure:
the isomorphisms have to vary continuously with the point. -/
theorem not_sign :
    ¬ ∃ θ : TangentialStructure 1 1 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin 1))),
      ∀ (x v : EuclideanSpace ℝ (Fin 1)) (t : EuclideanSpace ℝ (Fin (1 - 1))),
        θ.triv x (v, t) = (if 0 ≤ x 0 then (1 : ℝ) else -1) • v := by
  rintro ⟨θ, hθ⟩
  have hγ : Continuous fun s : ℝ => (tangentProdTrivialHomeomorph (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin (1 - 1)))).symm
        (s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (EuclideanSpace.single 0 1, 0)) :=
    (Homeomorph.continuous _).comp
      ((continuous_id.smul continuous_const).prodMk continuous_const)
  have h := ((trivialHomeomorph θ).continuous.comp hγ).snd
  refine not_continuous_ite_smul (w := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ?_
    (h.congr fun s => ?_)
  · intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h0
    simp at this
  · have hs : (s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = s := by simp
    exact (hθ _ _ _).trans (by rw [show (TotalSpace.proj ((tangentProdTrivialHomeomorph
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin (1 - 1)))).symm
        (s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (EuclideanSpace.single 0 1, 0)))) 0 = s
      from hs])

end Line

end VectorBundle.TangentialStructure.Sanity
