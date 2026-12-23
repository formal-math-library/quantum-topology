import Canon.DerivedGeometry.AnimatedModule
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductTransport
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Free modules of finite rank over animated algebras

A map from a pair of a polynomial algebra and a free module of rank `r` to `(B, B^m)` is a map
from the polynomial algebra in `r * m` further variables to `B`.  So the free module of rank `m`
over an animated algebra `B` is the restriction of `B` along the functor that adjoins these
variables.

## Main definitions

* `DerivedGeometry.animatedModules.free m B`: the pair of `B` and `B^m`.
-/

universe u

open CategoryTheory MvPolynomial MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (m : ℕ)

namespace PolynomialModuleCat

/-- The algebra that adjoins to a polynomial algebra `m` variables for every basis vector. -/
abbrev coordinateAlgebra (P : PolynomialModuleCat k) : PolynomialAlgebraCat k :=
  ⟨P.algebra.arity + P.rank * m⟩

variable {m}

/-- The variable that stands for a coordinate of a basis vector. -/
def coordinate {P : PolynomialModuleCat k} (i : Fin P.rank) (l : Fin m) :
    (coordinateAlgebra m P).Ring :=
  X (Fin.natAdd P.algebra.arity (finProdFinEquiv (i, l)))

/-- The map of algebras with coordinates of a map of pairs: on the coordinates it is the matrix. -/
def coordinateMap {P Q : PolynomialModuleCat k} (f : P ⟶ Q) :
    coordinateAlgebra m P ⟶ coordinateAlgebra m Q :=
  aeval (Fin.append (fun x => rename (Fin.castAdd _) (f.algebraMap (X x))) fun y =>
    ∑ j, rename (Fin.castAdd _) (f.matrix (finProdFinEquiv.symm y).1 j) *
      coordinate j (finProdFinEquiv.symm y).2)


/-- The underlying map of polynomial rings. -/
abbrev coordinateHom {P Q : PolynomialModuleCat k} (f : P ⟶ Q) :
    (coordinateAlgebra m P).Ring →ₐ[k] (coordinateAlgebra m Q).Ring :=
  coordinateMap f

theorem coordinateHom_rename {P Q : PolynomialModuleCat k} (f : P ⟶ Q) (p : P.algebra.Ring) :
    coordinateHom (m := m) f (rename (Fin.castAdd _) p) =
      rename (Fin.castAdd _) (f.algebraMap p) := by
  refine AlgHom.congr_fun (φ₁ := (coordinateHom (m := m) f).comp (rename (Fin.castAdd _)))
    (φ₂ := (rename (Fin.castAdd _)).comp f.algebraMap) (MvPolynomial.algHom_ext fun i => ?_) p
  simp [coordinateHom, coordinateMap]

theorem coordinateHom_coordinate {P Q : PolynomialModuleCat k} (f : P ⟶ Q) (i : Fin P.rank)
    (l : Fin m) : coordinateHom f (coordinate i l) =
      ∑ j, rename (Fin.castAdd _) (f.matrix i j) * coordinate j l := by
  simp [coordinateHom, coordinateMap, coordinate, -finProdFinEquiv_symm_apply]

theorem coordinateHom_ext {P : PolynomialModuleCat k} {B : Type u} [CommRing B] [Algebra k B]
    {f g : (coordinateAlgebra m P).Ring →ₐ[k] B}
    (h : ∀ x, f (rename (Fin.castAdd _) (X x : P.algebra.Ring)) = g (rename (Fin.castAdd _) (X x)))
    (h' : ∀ i l, f (coordinate i l) = g (coordinate i l)) : f = g := by
  refine MvPolynomial.algHom_ext fun i => i.addCases (fun x => ?_) fun y => ?_
  · simpa using h x
  · have hy := h' (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2
    rwa [coordinate, Prod.mk.eta, Equiv.apply_symm_apply] at hy

variable (k m)

/-- The functor that adjoins `m` coordinates for every basis vector. -/
def coordinates : PolynomialModuleCat k ⥤ PolynomialAlgebraCat k where
  obj := coordinateAlgebra m
  map f := coordinateMap f
  map_id P := by
    refine coordinateHom_ext (f := coordinateHom (𝟙 P)) (g := AlgHom.id k _) (fun x => ?_)
      fun i l => ?_
    · rw [coordinateHom_rename]
      rfl
    · rw [coordinateHom_coordinate]
      simp [Matrix.one_apply, apply_ite (rename (Fin.castAdd (P.rank * m))), ite_mul]
  map_comp {P Q R} f g := by
    refine coordinateHom_ext (f := coordinateHom (f ≫ g))
      (g := (coordinateHom g).comp (coordinateHom f)) (fun x => ?_) fun i l => ?_
    · rw [AlgHom.comp_apply, coordinateHom_rename, coordinateHom_rename, coordinateHom_rename]
      rfl
    · rw [AlgHom.comp_apply, coordinateHom_coordinate, coordinateHom_coordinate, map_sum]
      simp only [map_mul, coordinateHom_rename, coordinateHom_coordinate, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.mul_apply, map_sum, Finset.sum_mul, mul_assoc]

variable {k m}

/-- The relabelling that sorts the coordinates of a coproduct of pairs by the summand. -/
def sortEquiv (P Q : PolynomialModuleCat k) :
    Fin (P.sum Q).algebra.arity ⊕ (Fin (P.sum Q).rank × Fin m) ≃
      (Fin P.algebra.arity ⊕ Fin P.rank × Fin m) ⊕ (Fin Q.algebra.arity ⊕ Fin Q.rank × Fin m) :=
  (Equiv.sumCongr finSumFinEquiv.symm
      ((Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _))).trans
    (Equiv.sumSumSumComm _ _ _ _)

/-- The variables of the algebra with coordinates, as variables or coordinates. -/
def coordinateEquiv (P : PolynomialModuleCat k) :
    Fin (coordinateAlgebra m P).arity ≃ Fin P.algebra.arity ⊕ Fin P.rank × Fin m :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- The relabelling of the variables for a coproduct of pairs. -/
def coordinateSumEquiv (P Q : PolynomialModuleCat k) :
    Fin (coordinateAlgebra m (P.sum Q)).arity ≃
      Fin ((coordinateAlgebra m P).sum (coordinateAlgebra m Q)).arity :=
  (((coordinateEquiv (P.sum Q)).trans (sortEquiv P Q)).trans
    (Equiv.sumCongr (coordinateEquiv P).symm (coordinateEquiv Q).symm)).trans finSumFinEquiv

/-- The algebra with coordinates of a coproduct is the coproduct of those of the summands. -/
def coordinateSumIso (P Q : PolynomialModuleCat k) :
    coordinateAlgebra m (P.sum Q) ≅ (coordinateAlgebra m P).sum (coordinateAlgebra m Q) where
  hom := rename (coordinateSumEquiv P Q)
  inv := rename (coordinateSumEquiv P Q).symm
  hom_inv_id := MvPolynomial.algHom_ext fun i => by
    change rename _ (rename _ (X i)) = X i
    simp
  inv_hom_id := MvPolynomial.algHom_ext fun i => by
    change rename _ (rename _ (X i)) = X i
    simp

theorem coordinates_map_inl (P Q : PolynomialModuleCat k) :
    (coordinates k m).map (inl P Q) ≫ (coordinateSumIso P Q).hom =
      (coordinateAlgebra m P).inl (coordinateAlgebra m Q) := by
  refine coordinateHom_ext
    (f := (rename (coordinateSumEquiv P Q) :
      (coordinateAlgebra m (P.sum Q)).Ring →ₐ[k] _).comp (coordinateHom (inl P Q)))
    (g := rename (Fin.castAdd _)) (fun x => ?_) fun i l => ?_
  · rw [AlgHom.comp_apply, coordinateHom_rename]
    simp [inl, PolynomialAlgebraCat.inl, coordinateSumEquiv, coordinateEquiv, sortEquiv]
  · rw [AlgHom.comp_apply, coordinateHom_coordinate]
    simp [inl, apply_ite (rename (Fin.castAdd ((P.sum Q).rank * m))), ite_mul, coordinate,
      coordinateSumEquiv, coordinateEquiv, sortEquiv]

theorem coordinates_map_inr (P Q : PolynomialModuleCat k) :
    (coordinates k m).map (inr P Q) ≫ (coordinateSumIso P Q).hom =
      (coordinateAlgebra m P).inr (coordinateAlgebra m Q) := by
  refine coordinateHom_ext
    (f := (rename (coordinateSumEquiv P Q) :
      (coordinateAlgebra m (P.sum Q)).Ring →ₐ[k] _).comp (coordinateHom (inr P Q)))
    (g := rename (Fin.natAdd _)) (fun x => ?_) fun i l => ?_
  · rw [AlgHom.comp_apply, coordinateHom_rename]
    simp [inr, PolynomialAlgebraCat.inr, coordinateSumEquiv, coordinateEquiv, sortEquiv]
  · rw [AlgHom.comp_apply, coordinateHom_coordinate]
    simp [inr, apply_ite (rename (Fin.castAdd ((P.sum Q).rank * m))), ite_mul, coordinate,
      coordinateSumEquiv, coordinateEquiv, sortEquiv]

end PolynomialModuleCat

namespace animatedModules

open PolynomialModuleCat

/-- A product-preserving functor stays one when restricted along the adjunction of coordinates. -/
theorem isProductPreservingModule_coordinates
    {p : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (hp : IsProductPreservingAlgebra k p) :
    IsProductPreservingModule k (opIndexMap (coordinates k m) ≫ p) := by
  refine ⟨takesToPoint_comp (coordinates k m) p ?_ hp.1, fun P Q => ?_⟩
  · change (⟨0 + 0 * m⟩ : PolynomialAlgebraCat k) = ⟨0⟩
    simp
  · have h := takesToProduct_of_iso p (coordinateSumIso (m := m) P Q)
      (coordinates_map_inl P Q) (coordinates_map_inr P Q) (hp.2 _ _)
    rw [TakesToProduct, spaceMap_comp, spaceMap_comp]
    have e : lift (eqToHom (spaceAt_comp (coordinates k m) p (P.sum Q)) ≫
          spaceMap p ((coordinates k m).map (inl P Q)) ≫
            eqToHom (spaceAt_comp (coordinates k m) p P).symm)
        (eqToHom (spaceAt_comp (coordinates k m) p (P.sum Q)) ≫
          spaceMap p ((coordinates k m).map (inr P Q)) ≫
            eqToHom (spaceAt_comp (coordinates k m) p Q).symm) =
        eqToHom (spaceAt_comp (coordinates k m) p (P.sum Q)) ≫
          lift (spaceMap p ((coordinates k m).map (inl P Q)))
            (spaceMap p ((coordinates k m).map (inr P Q))) ≫
            eqToHom (by rw [spaceAt_comp, spaceAt_comp]) := by
      generalize_proofs a b c d
      revert a b c d
      generalize spaceAt (opIndexMap (coordinates k m) ≫ p) (P.sum Q) = u₁
      generalize spaceAt (opIndexMap (coordinates k m) ≫ p) P = u₂
      generalize spaceAt (opIndexMap (coordinates k m) ≫ p) Q = u₃
      rintro rfl rfl rfl d
      simp
    rw [e]
    exact isHomotopyEquivalence_eqToHom_comp _ _ h

/-- The free module of rank `m` over an animated algebra `B`, as the pair of `B` and `B^m`.

See more: standard textbooks
Convention: a free module of finite rank in degree zero; a map to it from a pair of a polynomial algebra and a free module of rank r is a point of B at r * m further variables. -/
def free (B : (animatedAlgebras k) _⦋0⦌) : (animatedModules k) _⦋0⦌ :=
  ⟨((MonoidalClosed.pre (opIndexMap (coordinates k m))).app
      SSet.infinityCategoryOfSpaces.{u}).app _ B.1, fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id_apply]
    change IsProductPreservingModule k (SSet.homOfVertex _)
    rw [SSet.homOfVertex_pre_app_vertex]
    refine isProductPreservingModule_coordinates m ?_
    have h := B.2 (𝟙 _)
    rw [op_id, CategoryTheory.Functor.map_id_apply] at h
    exact h⟩

theorem eqToHom_eq_rename {R S : PolynomialAlgebraCat k} (h : R = S) :
    ((eqToHom h : R ⟶ S) : R.Ring →ₐ[k] S.Ring) =
      rename (Fin.cast (congrArg PolynomialAlgebraCat.arity h)) := by
  subst h
  refine MvPolynomial.algHom_ext fun i => ?_
  change X i = rename _ (X i)
  rw [rename_X]
  rfl

/-- Adjoining coordinates to no basis vector changes nothing. -/
theorem zeroModule_comp_coordinates :
    zeroModule k ⋙ coordinates k m = 𝟭 (PolynomialAlgebraCat k) := by
  have hobj : ∀ R : PolynomialAlgebraCat k,
      coordinateAlgebra m ((zeroModule k).obj R) = R := fun R =>
    congrArg PolynomialAlgebraCat.mk (show R.arity + 0 * m = R.arity by simp)
  refine CategoryTheory.Functor.ext hobj fun R S f => ?_
  let c : R.Ring →ₐ[k] S.Ring := f
  refine coordinateHom_ext (P := (zeroModule k).obj R)
    (f := coordinateHom ((zeroModule k).map f))
    (g := (((eqToHom (hobj S).symm : S ⟶ coordinateAlgebra m ((zeroModule k).obj S)) :
        S.Ring →ₐ[k] _).comp c).comp
      ((eqToHom (hobj R) : coordinateAlgebra m ((zeroModule k).obj R) ⟶ R) : _ →ₐ[k] R.Ring))
    (fun x => ?_) fun i => i.elim0
  rw [coordinateHom_rename, eqToHom_eq_rename, eqToHom_eq_rename, AlgHom.comp_apply,
    AlgHom.comp_apply, rename_X, rename_X]
  exact congrArg₂ (fun e p => rename e (c (X p))) (funext fun i => Fin.ext rfl) (Fin.ext rfl)

/-- The algebra of a free module over `B` is `B`. -/
theorem toAlgebra_free (B : (animatedAlgebras k) _⦋0⦌) :
    (animatedModules.toAlgebra k).app _ (free m B) = B := by
  refine Subtype.ext ?_
  rw [← SSet.diagramVertex_homOfVertex_eq ((animatedModules.toAlgebra k).app _ (free m B)).1,
    ← SSet.diagramVertex_homOfVertex_eq B.1]
  refine congrArg SSet.diagramVertex ?_
  rw [homOfVertex_toAlgebra]
  change opIndexMap (zeroModule k) ≫ SSet.homOfVertex
    (((MonoidalClosed.pre (opIndexMap (coordinates k m))).app _).app _ B.1) = _
  rw [SSet.homOfVertex_pre_app_vertex, ← Category.assoc]
  refine (congrArg (· ≫ SSet.homOfVertex B.1) ?_).trans (Category.id_comp _)
  have h : opIndexMap (zeroModule k) ≫ opIndexMap (coordinates k m) =
      opIndexMap (zeroModule k ⋙ coordinates k m) := rfl
  rw [h, zeroModule_comp_coordinates]
  rfl

end animatedModules

end DerivedGeometry
end
