/-
Uniqueness of diagonal approximations up to boundaries.
-/
import Canon.AlgebraicTopology.SingularHomology.CrossProduct
import Canon.Lemmas.StatementNotions.ChainPairing.Contractible
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homotopy.Contractible

/-!
# Diagonal approximations

Two diagonal approximations of singular chains differ, on every cycle, by a boundary.  The proof is
that of acyclic models: the tensor square of the chains of a simplex is exact in positive degrees.

## Main statements

* `Checks.DiagonalApproximation.exists_d_eq`: exactness on contractible spaces.
* `Checks.DiagonalApproximation.exists_d_eq_sub`: uniqueness.
-/

open CategoryTheory Limits MonoidalCategory Simplicial
open StatementNotions.ChainPairing

universe u

noncomputable section

namespace Checks.DiagonalApproximation

variable (R : Type u) [CommRing R]

/-- The singular chains of a space. -/
abbrev chains (X : TopCat.{u}) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (TopCat.singularChainComplex R).obj X

/-- The tensor square of the singular chains of a space. -/
abbrev square (X : TopCat.{u}) : ChainComplex (ModuleCat.{u} R) ℕ :=
  chains R X ⊗ chains R X

/-- On a contractible space the identity of the tensor square of the chains is homotopic to a map
that vanishes in positive degrees. -/
theorem exists_homotopy (X : TopCat.{u}) [ContractibleSpace X] :
    ∃ f : square R X ⟶ square R X, (∀ n, f.f (n + 1) = 0) ∧ Nonempty (Homotopy f (𝟙 _)) := by
  obtain ⟨x, ⟨h⟩⟩ := id_nullhomotopic X
  let v : (TopCat.toSSet.obj X) _⦋0⦌ := (TopCat.toSSetObjEquiv X _).symm (ContinuousMap.const _ x)
  have H : SSet.Homotopy (SSet.const v) (𝟙 (TopCat.toSSet.obj X)) := by
    have h1 := TopCat.Homotopy.toSSet (f := TopCat.ofHom (ContinuousMap.const X x)) (g := 𝟙 X)
      h.symm
    have e1 : TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X x)) = SSet.const v := by
      ext n σ
      rfl
    rw [e1, CategoryTheory.Functor.map_id] at h1
    exact h1
  let K := chains R X
  let ε : K ⟶ 𝟙_ _ := augmentation R (TopCat.toSSet.obj X)
  let η : 𝟙_ _ ⟶ K := ChainFactorization.unitHom (simplexChain R v)
  have hg : Homotopy (ε ≫ η) (𝟙 K) := augmentationHomotopy R H
  refine ⟨(ε ⊗ₘ ε) ≫ (η ⊗ₘ η), fun n => ?_, ⟨?_⟩⟩
  · let e := λ_ (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ))
    have hz : IsZero ((𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ) ⊗ 𝟙_ _).X (n + 1)) :=
      (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 (ModuleCat.of R R) (n + 1)
        (by omega)).of_iso ((HomologicalComplex.eval _ _ (n + 1)).mapIso e)
    rw [HomologicalComplex.comp_f, hz.eq_of_tgt ((ε ⊗ₘ ε).f (n + 1)) 0]
    exact zero_comp
  · have h1 : Homotopy ((ε ≫ η) ▷ K) (𝟙 K ▷ K) := whiskerRightHomotopy hg K
    have h2 : Homotopy (K ◁ (ε ≫ η)) (K ◁ 𝟙 K) :=
      HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) hg (curriedTensor (ModuleCat.{u} R))
        (.down ℕ)
    refine (Homotopy.ofEq ?_).trans ((h1.comp h2).trans (Homotopy.ofEq ?_))
    · rw [tensorHom_comp_tensorHom, tensorHom_def]
    · rw [id_whiskerRight, whiskerLeft_id, Category.comp_id]

/-- On a contractible space the tensor square of the chains is exact in positive degrees. -/
theorem exists_d_eq (X : TopCat.{u}) [ContractibleSpace X] {n : ℕ} (t : (square R X).X (n + 1))
    (ht : ((square R X).d (n + 1) n).hom t = 0) :
    ∃ s, ((square R X).d (n + 2) (n + 1)).hom s = t := by
  obtain ⟨f, hf, ⟨h⟩⟩ := exists_homotopy R X
  have e := h.comm (n + 1)
  rw [hf, Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at e
  have e' := congr(ModuleCat.Hom.hom $e t)
  refine ⟨-(h.hom (n + 1) (n + 2)).hom t, ?_⟩
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply, ht,
    map_zero, zero_add, ModuleCat.hom_zero, LinearMap.zero_apply] at e'
  rw [map_neg]
  exact neg_eq_of_add_eq_zero_right e'.symm

/-- The standard simplex, as a space in the universe at hand, is contractible. -/
theorem contractibleSpace_toTop (n : ℕ) :
    ContractibleSpace (SimplexCategory.toTop.{u}.obj ⦋n⦌) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  exact (Homeomorph.ulift (X := stdSimplex ℝ (Fin (n + 1)))).contractibleSpace

variable {R}

/-- The map of the tensor squares that a continuous map induces. -/
abbrev squareMap {X Y : TopCat.{u}} (f : X ⟶ Y) : square R X ⟶ square R Y :=
  (TopCat.singularChainComplex R).map f ⊗ₘ (TopCat.singularChainComplex R).map f

/-- The maps of tensor squares compose. -/
theorem squareMap_comp_apply {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {n : ℕ}
    (t : (square R X).X n) : ((squareMap g).f n).hom (((squareMap f).f n).hom t) =
      ((squareMap (f ≫ g)).f n).hom t := by
  have e : squareMap (R := R) f ≫ squareMap g = squareMap (f ≫ g) := by
    rw [squareMap, squareMap, squareMap, tensorHom_comp_tensorHom, Functor.map_comp]
  exact congr(ModuleCat.Hom.hom (HomologicalComplex.Hom.f $e n) t)

/-- A diagonal approximation commutes with the boundary. -/
theorem d_app (τ : TopCat.DiagonalApproximation R) (X : TopCat.{u}) (n : ℕ)
    (z : (chains R X).X (n + 1)) :
    ((square R X).d (n + 1) n).hom (((τ.app X).f (n + 1)).hom z) =
      ((τ.app X).f n).hom (((chains R X).d (n + 1) n).hom z) :=
  congr(ModuleCat.Hom.hom $((τ.app X).comm (n + 1) n) z)

/-- A diagonal approximation is natural. -/
theorem squareMap_app (τ : TopCat.DiagonalApproximation R) {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (z : (chains R X).X n) :
    ((squareMap f).f n).hom (((τ.app X).f n).hom z) =
      ((τ.app Y).f n).hom ((((TopCat.singularChainComplex R).map f).f n).hom z) :=
  congr(ModuleCat.Hom.hom (HomologicalComplex.Hom.f $((τ.naturality f).symm) n) z)

/-- The continuous map of a singular simplex. -/
def toMap {X : TopCat.{u}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ X :=
  ULift.down σ

/-- The continuous map of the image of a singular simplex. -/
theorem toMap_map {X Y : TopCat.{u}} {n : ℕ} (f : X ⟶ Y) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    toMap ((TopCat.toSSet.map f).app _ σ) = toMap σ ≫ f :=
  rfl

variable (R) in
/-- The identity of the standard simplex, as a singular chain. -/
def identityChain (n : ℕ) :
    ((TopCat.singularChainComplex R).obj (SimplexCategory.toTop.{u}.obj ⦋n⦌)).X n :=
  simplexChain R (K := TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n⦌)) ⟨𝟙 _⟩

/-- Every simplex is an image of the identity of the standard simplex. -/
theorem map_identityChain {X : TopCat.{u}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (((TopCat.singularChainComplex R).map (toMap σ)).f n).hom (identityChain R n) =
      simplexChain R σ :=
  (chainComplexMap_simplexChain R _ _).trans
    (congrArg (simplexChain R) (congrArg ULift.up (Category.id_comp σ.down)))

/-- Linear maps on singular chains are determined on the simplices. -/
theorem singular_ext {X : TopCat.{u}} {n : ℕ} {A : Type u} [AddCommGroup A] [Module R A]
    {f g : (chains R X).X n →ₗ[R] A}
    (h : ∀ σ : (TopCat.toSSet.obj X) _⦋n⦌, f (simplexChain R σ) = g (simplexChain R σ)) : f = g :=
  chain_ext R (K := TopCat.toSSet.obj X) h

/-- The natural map out of the chains that takes the identity of the standard simplex to `c`. -/
def naturalLift {n m : ℕ} (c : (square R (SimplexCategory.toTop.{u}.obj ⦋n⦌)).X m)
    (X : TopCat.{u}) : (chains R X).X n →ₗ[R] (square R X).X m :=
  chainLift R (K := TopCat.toSSet.obj X) fun σ => ((squareMap (toMap σ)).f m).hom c

/-- The natural map on a simplex. -/
theorem naturalLift_simplexChain {n m : ℕ}
    (c : (square R (SimplexCategory.toTop.{u}.obj ⦋n⦌)).X m) {X : TopCat.{u}}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    naturalLift c X (simplexChain R σ) = ((squareMap (toMap σ)).f m).hom c :=
  chainLift_simplexChain R _ σ

/-- The natural map is natural. -/
theorem squareMap_naturalLift {n m : ℕ} (c : (square R (SimplexCategory.toTop.{u}.obj ⦋n⦌)).X m)
    {X Y : TopCat.{u}} (f : X ⟶ Y) (z : (chains R X).X n) :
    ((squareMap f).f m).hom (naturalLift c X z) =
      naturalLift c Y ((((TopCat.singularChainComplex R).map f).f n).hom z) := by
  have e : ((squareMap f).f m).hom ∘ₗ naturalLift c X =
      naturalLift c Y ∘ₗ (((TopCat.singularChainComplex R).map f).f n).hom := by
    refine singular_ext fun σ => ?_
    refine (congrArg _ (naturalLift_simplexChain c σ)).trans ?_
    refine (squareMap_comp_apply _ f c).trans ?_
    refine ((congrArg (naturalLift c Y) (chainComplexMap_simplexChain R _ σ)).trans ?_).symm
    exact naturalLift_simplexChain c _
  exact congr($e z)

/-- The maps of tensor squares commute with the boundary. -/
theorem d_squareMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (t : (square R X).X (n + 1)) :
    ((square R Y).d (n + 1) n).hom (((squareMap f).f (n + 1)).hom t) =
      ((squareMap f).f n).hom (((square R X).d (n + 1) n).hom t) :=
  congr(ModuleCat.Hom.hom $((squareMap (R := R) f).comm (n + 1) n) t)

/-- The maps of singular chains commute with the boundary. -/
theorem d_map {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (z : (chains R X).X (n + 1)) :
    ((chains R Y).d (n + 1) n).hom
        ((((TopCat.singularChainComplex R).map f).f (n + 1)).hom z) =
      (((TopCat.singularChainComplex R).map f).f n).hom
        (((chains R X).d (n + 1) n).hom z) :=
  congr(ModuleCat.Hom.hom $(((TopCat.singularChainComplex R).map f).comm (n + 1) n) z)

/-- **Diagonal approximations are naturally homotopic.** In every degree two of them differ by the
boundary of a natural map `b`, up to a natural map `b'` of the boundary. -/
theorem exists_natural (τ τ' : TopCat.DiagonalApproximation R) (n : ℕ) :
    ∃ (b : ∀ X : TopCat.{u}, (chains R X).X n →ₗ[R] (square R X).X (n + 1))
      (b' : ∀ X : TopCat.{u}, (chains R X).X (n - 1) →ₗ[R] (square R X).X n),
      (∀ (X Y : TopCat.{u}) (f : X ⟶ Y) z, ((squareMap f).f (n + 1)).hom (b X z) =
        b Y ((((TopCat.singularChainComplex R).map f).f n).hom z)) ∧
      ∀ (X : TopCat.{u}) z, ((square R X).d (n + 1) n).hom (b X z) +
        b' X (((chains R X).d n (n - 1)).hom z) =
          ((τ.app X).f n).hom z - ((τ'.app X).f n).hom z := by
  induction n with
  | zero =>
    refine ⟨fun X => 0, fun X => 0, fun X Y f z => by simp, fun X z => ?_⟩
    have e : ((τ.app X).f 0).hom = ((τ'.app X).f 0).hom :=
      singular_ext fun σ => (τ.app_zero X σ).trans (τ'.app_zero X σ).symm
    rw [e, sub_self, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, add_zero]
  | succ n ih =>
    obtain ⟨b, b', hb, hd⟩ := ih
    let Δ := SimplexCategory.toTop.{u}.obj ⦋n + 1⦌
    let z := identityChain R (n + 1)
    have := contractibleSpace_toTop.{u} (n + 1)
    obtain ⟨c, hc⟩ := exists_d_eq R Δ (((τ.app Δ).f (n + 1)).hom z - ((τ'.app Δ).f (n + 1)).hom z -
      b Δ (((chains R Δ).d (n + 1) n).hom z)) <| by
        have h1 := hd Δ (((chains R Δ).d (n + 1) n).hom z)
        have h2 : ((chains R Δ).d n (n - 1)).hom (((chains R Δ).d (n + 1) n).hom z) = 0 :=
          congr(ModuleCat.Hom.hom $((chains R Δ).d_comp_d (n + 1) n (n - 1)) z)
        rw [h2, map_zero, add_zero] at h1
        rw [map_sub, map_sub, d_app, d_app, h1, sub_self]
    refine ⟨naturalLift c, b, fun X Y f w => squareMap_naturalLift c f w, fun X w => ?_⟩
    have e : ((square R X).d (n + 2) (n + 1)).hom ∘ₗ naturalLift c X =
        ((τ.app X).f (n + 1)).hom - ((τ'.app X).f (n + 1)).hom -
          b X ∘ₗ ((chains R X).d (n + 1) n).hom := by
      refine singular_ext fun σ => ?_
      refine (congrArg ((square R X).d (n + 2) (n + 1)).hom (naturalLift_simplexChain c σ)).trans ?_
      refine (d_squareMap _ _ c).trans ((congrArg _ hc).trans ?_)
      rw [map_sub, map_sub, squareMap_app, squareMap_app, hb, ← d_map, map_identityChain]
      rfl
    exact eq_sub_iff_add_eq.1 congr($e w)

/-- **Uniqueness of diagonal approximations.** On a cycle, two diagonal approximations differ by a
boundary. -/
theorem exists_d_eq_sub (τ τ' : TopCat.DiagonalApproximation R) {X : TopCat.{u}} {n : ℕ}
    (z : (chains R X).X n)
    (hz : ((chains R X).d n (n - 1)).hom z = 0) :
    ∃ t, ((square R X).d (n + 1) n).hom t = ((τ.app X).f n).hom z - ((τ'.app X).f n).hom z := by
  obtain ⟨b, b', -, h⟩ := exists_natural τ τ' n
  refine ⟨b X z, ?_⟩
  rw [← h, hz, map_zero, add_zero]

end Checks.DiagonalApproximation
