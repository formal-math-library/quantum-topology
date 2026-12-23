import Canon.DerivedGeometry.ProductPreservingModule

/-!
# Connective modules over animated algebras

A pair of an animated algebra and a connective module over it is a product-preserving functor to
spaces on the opposite of the category of pairs of a polynomial algebra and a free module of
finite rank.  Restriction along the two functors from polynomial algebras to pairs, the one that
adjoins the zero module and the one that adjoins the module of differentials, gives the
projection to the algebra and the trivial square-zero extension.

## Main definitions

* `DerivedGeometry.animatedModules.toAlgebra k`: the projection to the algebra.
* `DerivedGeometry.animatedModules.trivialSquareZero k`: the trivial square-zero extension.
* `DerivedGeometry.animatedModules.ofModule A M`: the discrete pair of an ordinary algebra and an
  ordinary module over it.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace DerivedGeometry

section comp

variable {C D : Type} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
  (p : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u})

theorem opIndexMap_opVertex (a : C) : (opIndexMap F).app _ (opVertex a) = opVertex (F.obj a) :=
  ComposableArrows.ext₀ rfl

theorem opIndexMap_opEdge {a b : C} (f : a ⟶ b) :
    (opIndexMap F).app _ (opEdge f) = opEdge (F.map f) :=
  nerveMap_app_mk₁ _ _

theorem spaceAt_comp (a : C) : spaceAt (opIndexMap F ≫ p) a = spaceAt p (F.obj a) := by
  change SSet.simplexSpace (p.app _ ((opIndexMap F).app _ (opVertex a))) 0 = _
  rw [opIndexMap_opVertex]
  rfl

theorem edgeMap_congr {s t : SSet.infinityCategoryOfSpaces.{u} _⦋1⦌} (h : s = t) :
    SSet.infinityCategoryOfSpaces.edgeMap s = eqToHom (by rw [h]) ≫
      SSet.infinityCategoryOfSpaces.edgeMap t ≫ eqToHom (by rw [h]) := by
  subst h
  simp

theorem spaceMap_comp {a b : C} (f : a ⟶ b) : spaceMap (opIndexMap F ≫ p) f =
    eqToHom (spaceAt_comp F p b) ≫ spaceMap p (F.map f) ≫
      eqToHom (spaceAt_comp F p a).symm := by
  have h : (opIndexMap F ≫ p).app _ (opEdge f) = p.app _ (opEdge (F.map f)) := by
    change p.app _ ((opIndexMap F).app _ (opEdge f)) = _
    rw [opIndexMap_opEdge]
  rw [spaceMap, edgeMap_congr h, spaceMap]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

theorem isHomotopyEquivalence_eqToHom_comp {A A' B B' : SSet.{u}} (h : A' = A) (h' : B = B')
    {f : A ⟶ B} (hf : InfinityCat.IsHomotopyEquivalence f) :
    InfinityCat.IsHomotopyEquivalence (eqToHom h ≫ f ≫ eqToHom h') := by
  subst h h'
  simpa using hf

theorem takesToPoint_comp {a : C} {a' : D} (e : F.obj a = a') (h : TakesToPoint p a') :
    TakesToPoint (opIndexMap F ≫ p) a := by
  subst e
  have := isHomotopyEquivalence_eqToHom_comp (spaceAt_comp F p a) rfl h
  have e : toUnit (spaceAt (opIndexMap F ≫ p) a) =
      eqToHom (spaceAt_comp F p a) ≫ toUnit _ ≫ eqToHom rfl := toUnit_unique _ _
  rw [TakesToPoint, e]
  exact this

theorem takesToProduct_comp {a b c : C} {c' : D} {i : a ⟶ c} {j : b ⟶ c}
    {i' : F.obj a ⟶ c'} {j' : F.obj b ⟶ c'} (e : F.obj c = c') (hi : F.map i ≫ eqToHom e = i')
    (hj : F.map j ≫ eqToHom e = j') (h : TakesToProduct p i' j') :
    TakesToProduct (opIndexMap F ≫ p) i j := by
  subst e
  simp only [eqToHom_refl, Category.comp_id] at hi hj
  subst hi hj
  have hB : spaceAt p (F.obj a) ⊗ spaceAt p (F.obj b) =
      spaceAt (opIndexMap F ≫ p) a ⊗ spaceAt (opIndexMap F ≫ p) b := by
    rw [spaceAt_comp, spaceAt_comp]
  have := isHomotopyEquivalence_eqToHom_comp (spaceAt_comp F p c) hB h
  rw [TakesToProduct]
  convert this using 1
  rw [spaceMap_comp, spaceMap_comp]
  have aux : ∀ {A A' X Y X' Y' : SSet.{u}} (hA : A' = A) (hX : X = X') (hY : Y = Y')
      (u : A ⟶ X) (v : A ⟶ Y), lift (eqToHom hA ≫ u ≫ eqToHom hX) (eqToHom hA ≫ v ≫ eqToHom hY) =
        eqToHom hA ≫ lift u v ≫ eqToHom (by rw [hX, hY]) := by
    intro A A' X Y X' Y' hA hX hY u v
    subst hA hX hY
    simp
  exact aux _ _ _ _ _

end comp

variable {k : Type u} [CommRing k]

open PolynomialModuleCat

/-- Restriction along a functor from polynomial algebras to pairs that respects coproducts
takes a product-preserving functor to a product-preserving one. -/
theorem isProductPreservingAlgebra_of_comp {F : PolynomialAlgebraCat k ⥤ PolynomialModuleCat k}
    (h₀ : F.obj ⟨0⟩ = ⟨⟨0⟩, 0⟩)
    (h : ∀ R S, ∃ e : F.obj (R.sum S) = (F.obj R).sum (F.obj S),
      F.map (R.inl S) ≫ eqToHom e = inl (F.obj R) (F.obj S) ∧
        F.map (R.inr S) ≫ eqToHom e = inr (F.obj R) (F.obj S))
    {p : opIndex (PolynomialModuleCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (hp : IsProductPreservingModule k p) : IsProductPreservingAlgebra k (opIndexMap F ≫ p) :=
  ⟨takesToPoint_comp F p h₀ hp.1, fun R S =>
    have ⟨e, hi, hj⟩ := h R S
    takesToProduct_comp F p e hi hj (hp.2 _ _)⟩

theorem zeroModule_map_inl (R S : PolynomialAlgebraCat k) :
    (zeroModule k).map (R.inl S) = inl ((zeroModule k).obj R) ((zeroModule k).obj S) :=
  hom_ext rfl (Matrix.ext fun i => i.elim0)

theorem zeroModule_map_inr (R S : PolynomialAlgebraCat k) :
    (zeroModule k).map (R.inr S) = inr ((zeroModule k).obj R) ((zeroModule k).obj S) :=
  hom_ext rfl (Matrix.ext fun i => i.elim0)

theorem differentials_map_inl (R S : PolynomialAlgebraCat k) :
    (differentials k).map (R.inl S) = inl ((differentials k).obj R) ((differentials k).obj S) :=
  hom_ext rfl (jacobian_rename _)

theorem differentials_map_inr (R S : PolynomialAlgebraCat k) :
    (differentials k).map (R.inr S) = inr ((differentials k).obj R) ((differentials k).obj S) :=
  hom_ext rfl (jacobian_rename _)

/-- The map of functor infinity-categories given by restriction along a functor from polynomial
algebras to pairs. -/
noncomputable def restrictToAlgebras (F : PolynomialAlgebraCat k ⥤ PolynomialModuleCat k) :
    (ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u} ⟶
      (ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u} :=
  (pre (opIndexMap F)).app SSet.infinityCategoryOfSpaces.{u}

theorem range_restrictToAlgebras_le {F : PolynomialAlgebraCat k ⥤ PolynomialModuleCat k}
    (h : ∀ p, IsProductPreservingModule k p → IsProductPreservingAlgebra k (opIndexMap F ≫ p)) :
    SSet.Subcomplex.range (animatedModules.ι k ≫ restrictToAlgebras F) ≤
      InfinityCat.fullSubcomplex ((ihom (opIndex (PolynomialAlgebraCat k))).obj
        SSet.infinityCategoryOfSpaces.{u}) {G | IsProductPreservingAlgebra k (SSet.homOfVertex G)} := by
  rintro Δ _ ⟨x, rfl⟩ v
  have hx := h _ (x.2 v)
  rw [← SSet.homOfVertex_pre_app_vertex] at hx
  have e := NatTrans.naturality_apply (restrictToAlgebras F) v.op x.1
  exact e ▸ hx

variable (k)

/-- The projection that takes a pair to its animated algebra: restriction along the functor that
adjoins the zero module.

See more: lurie-sag, Notation 25.2.1.1 -/
noncomputable def animatedModules.toAlgebra : animatedModules k ⟶ animatedAlgebras k :=
  SSet.Subcomplex.lift (animatedModules.ι k ≫ restrictToAlgebras (zeroModule k))
    (range_restrictToAlgebras_le fun _ hp => isProductPreservingAlgebra_of_comp rfl
      (fun R S => ⟨rfl, (Category.comp_id _).trans (zeroModule_map_inl R S),
        (Category.comp_id _).trans (zeroModule_map_inr R S)⟩) hp)

/-- The trivial square-zero extension `B ⊕ M` of an animated algebra `B` by a connective
`B`-module `M`: the restriction of the pair `(B, M)` along the functor that takes a polynomial
algebra to itself and its module of differentials, so that a map from `R` to `B ⊕ M` is a map
from `R` to `B` with a linear map from the differentials of `R` to `M` along it.

See more: lurie-sag, Construction 25.3.1.6 -/
noncomputable def animatedModules.trivialSquareZero : animatedModules k ⟶ animatedAlgebras k :=
  SSet.Subcomplex.lift (animatedModules.ι k ≫ restrictToAlgebras (differentials k))
    (range_restrictToAlgebras_le fun _ hp => isProductPreservingAlgebra_of_comp rfl
      (fun R S => ⟨rfl, (Category.comp_id _).trans (differentials_map_inl R S),
        (Category.comp_id _).trans (differentials_map_inr R S)⟩) hp)

/-- The underlying algebra of a pair is its restriction along the zero module. -/
theorem animatedModules.homOfVertex_toAlgebra (X : (animatedModules k) _⦋0⦌) :
    SSet.homOfVertex ((animatedModules.toAlgebra k).app _ X).1 =
      opIndexMap (zeroModule k) ≫ SSet.homOfVertex X.1 :=
  SSet.homOfVertex_pre_app_vertex (opIndexMap (zeroModule k)) X.1

/-- The square-zero extension of a pair is its restriction along the differentials. -/
theorem animatedModules.homOfVertex_trivialSquareZero (X : (animatedModules k) _⦋0⦌) :
    SSet.homOfVertex ((animatedModules.trivialSquareZero k).app _ X).1 =
      opIndexMap (differentials k) ≫ SSet.homOfVertex X.1 :=
  SSet.homOfVertex_pre_app_vertex (opIndexMap (differentials k)) X.1

section ofModule

variable {k} (A : Type u) [CommRing A] [Algebra k A] (M : Type u) [AddCommGroup M] [Module A M]

/-- The discrete pair of an ordinary commutative `k`-algebra `A` and an ordinary `A`-module `M`.
With `M` free of finite rank it is the free module of that rank over `A`, in degree zero.

See more: lurie-sag, Notation 25.2.1.1 -/
noncomputable def animatedModules.ofModule : (animatedModules k) _⦋0⦌ :=
  ⟨SSet.diagramVertex (spacesOfFunctor (modulePointsFunctor (k := k) A M)), fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id_apply]
    change IsProductPreservingModule k (SSet.homOfVertex _)
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact ⟨takesToPoint_modulePointsFunctor A M, takesToProduct_modulePointsFunctor A M⟩⟩

end ofModule

end DerivedGeometry
