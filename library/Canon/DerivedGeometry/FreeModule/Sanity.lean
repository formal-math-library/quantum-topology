import Canon.Lemmas.DerivedGeometry.FreeModule.Tuples
import Canon.Lemmas.DerivedGeometry.FreeModulePoints
import Canon.Lemmas.DerivedGeometry.FreeModuleSums

/-!
# Tests for free modules of finite rank over animated algebras

* The free module of rank `m` over an animated algebra `B` has the universal property: among the
  modules over `B` it has a universal `m`-tuple, and the maps from it to a module `X` form the
  `m`-fold power of the space of `X`.
* Over the discrete animated algebra of an ordinary algebra `A` the free module of rank `m` is the
  discrete pair of `A` and `A^m`, naturally in all maps of pairs: a map of free modules acts on
  `A^m` by its matrix, evaluated at the point of the algebra.
* The algebra of a free module over any animated algebra `B` is `B`.  The module of rank zero is
  zero, that of rank one has the space of `B`, and the space of the module of rank `m + n` is the
  product of those of the modules of ranks `m` and `n`.  If `A` is the algebra of components of `B`,
  the components of the module of rank `m` are `A^m`.
-/

noncomputable section

namespace DerivedGeometry.FreeModuleSanity

universe u

open CategoryTheory Simplicial Opposite MvPolynomial PolynomialModuleCat MonoidalCategory
  CartesianMonoidalCategory

variable {k : Type u} [CommRing k] (m : ℕ) (A : Type u) [CommRing A] [Algebra k A]

/-- Restriction of spaces along a functor is composition of the functors. -/
theorem opIndexMap_comp_spacesOfFunctor {C D : Type} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
    (G : Dᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y) :
    opIndexMap F ≫ spacesOfFunctor G = spacesOfFunctor (F.op ⋙ G) := by
  ext d x
  rfl

theorem homOfVertex_free_ofAlgebra :
    SSet.homOfVertex (animatedModules.free (k := k) m (animatedAlgebras.ofAlgebra A)).1 =
      spacesOfFunctor ((coordinates k m).op ⋙ pointsFunctor (k := k) A) := by
  refine (SSet.homOfVertex_pre_app_vertex (opIndexMap (coordinates k m))
    (animatedAlgebras.ofAlgebra (k := k) A).1).trans ?_
  exact (congrArg (opIndexMap (coordinates k m) ≫ ·)
    (SSet.homOfVertex_diagramVertex_eq _)).trans (opIndexMap_comp_spacesOfFunctor _ _)

/-- The free module of rank `m` over a discrete algebra `A` is the discrete pair of `A` and
`A^m`. -/
theorem exists_free_ofAlgebra_iso :
    ∃ G, Nonempty (G ≅ modulePointsFunctor (k := k) A (Fin m → A)) ∧
      SSet.homOfVertex (animatedModules.free (k := k) m (animatedAlgebras.ofAlgebra A)).1 =
        spacesOfFunctor G :=
  ⟨_, ⟨Functor.isoWhiskerRight (coordinatesPointsIso m A) discreteKanComplex⟩,
    homOfVertex_free_ofAlgebra m A⟩

/-- At one basis vector and no variable the free module of rank `m` over `A` has the points of
`A^m`. -/
theorem nonempty_free_points :
    Nonempty ((spaceAt (SSet.homOfVertex
      (animatedModules.free (k := k) m (animatedAlgebras.ofAlgebra A)).1)
        (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)) _⦋0⦌ ≃ (Fin m → A)) := by
  rw [homOfVertex_free_ofAlgebra, spaceAt_spacesOfFunctor]
  exact ⟨((coordinatesPointsIso m A).app (op (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k))).toEquiv.trans
    { toFun := fun x => x.2 0
      invFun := fun a => ((aeval Fin.elim0 : MvPolynomial (Fin 0) k →ₐ[k] A), fun _ => a)
      left_inv := fun x => Prod.ext (MvPolynomial.algHom_ext fun i => i.elim0)
        (funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0])
      right_inv := fun a => rfl }⟩

/-- The free module of rank one is not the zero module: over `A = k = ZMod 2` it has two points
at one basis vector. -/
theorem card_free_one_points :
    Nat.card ((spaceAt (SSet.homOfVertex (animatedModules.free (k := ULift.{u} (ZMod 2)) 1
      (animatedAlgebras.ofAlgebra (ULift.{u} (ZMod 2)))).1)
        (⟨⟨0⟩, 1⟩ : PolynomialModuleCat (ULift.{u} (ZMod 2)))) _⦋0⦌) = 2 := by
  obtain ⟨e⟩ := nonempty_free_points (k := ULift.{u} (ZMod 2)) 1 (ULift.{u} (ZMod 2))
  rw [Nat.card_congr e]
  simp

section animated

variable (n : ℕ) (B : (animatedAlgebras k) _⦋0⦌)

/-- The space of the module of a pair: its value at one basis vector and no variable. -/
abbrev moduleSpace (X : (animatedModules k) _⦋0⦌) : SSet.{u} :=
  spaceAt (SSet.homOfVertex X.1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)

/-- The algebra of a free module over `B` is `B`. -/
theorem algebra_free : (animatedModules.toAlgebra k).app _ (animatedModules.free m B) = B :=
  animatedModules.toAlgebra_free m B

/-- The free module of rank `m` over `B`, as a module over `B`. -/
abbrev freeOver : (modulesOver B) _⦋0⦌ :=
  ⟨animatedModules.free m B, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 (algebra_free m B)⟩

/-- **The universal property**: the maps from the free module of rank `m` over `B` to a module `X`
over `B` form the `m`-fold power of the space of `X`. -/
theorem exists_isHomotopyEquivalence_maps (X : (modulesOver B) _⦋0⦌) :
    ∃ f : SSet.mapSpace (modulesOver B) (freeOver m B) X ⟶
        SSet.uliftFunctor.{u + 1}.obj (∏ᶜ fun _ : Fin m => moduleSpace X.1),
      InfinityCat.IsHomotopyEquivalence f :=
  exists_isHomotopyEquivalence_mapSpace_free m _ X

/-- The free module of rank `m` over `B` has a universal `m`-tuple: composition with this point of
its value at `m` basis vectors identifies maps to any module with the points of the same value. -/
theorem exists_isUniversalArrow_tuple :
    ∃ e : SSet.Edge SSet.kanComplexNerve.point.{u} ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
        (opVertex (⟨⟨0⟩, m⟩ : PolynomialModuleCat k))).app _ (animatedModules.free m B).1),
      InfinityCat.IsUniversalArrow ((InfinityCat.fibre (animatedModules.toAlgebra k) B).ι ≫
        animatedModules.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
          (opVertex (⟨⟨0⟩, m⟩ : PolynomialModuleCat k))) (d := freeOver m B) e :=
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  exists_isUniversalArrow_free m B ((InfinityCat.isStronglyFinal_iff_isHomTerminal _).2
    SSet.isHomTerminal_pt.{u}) _

theorem moduleSpace_free : moduleSpace (animatedModules.free m B) =
    spaceAt (SSet.homOfVertex B.1) (⟨m⟩ : PolynomialAlgebraCat k) := by
  have h : SSet.homOfVertex (animatedModules.free m B).1 =
      opIndexMap (coordinates k m) ≫ SSet.homOfVertex B.1 :=
    SSet.homOfVertex_pre_app_vertex (opIndexMap (coordinates k m)) B.1
  rw [moduleSpace, h, spaceAt_comp]
  exact congrArg (fun r => spaceAt (SSet.homOfVertex B.1) (⟨r⟩ : PolynomialAlgebraCat k))
    ((Nat.zero_add _).trans (Nat.one_mul m))

/-- The free module of rank one over `B` has the space of `B`. -/
theorem moduleSpace_free_one : moduleSpace (animatedModules.free 1 B) =
    spaceAt (SSet.homOfVertex B.1) (⟨1⟩ : PolynomialAlgebraCat k) :=
  moduleSpace_free 1 B

theorem isProductPreservingAlgebra_val : IsProductPreservingAlgebra k (SSet.homOfVertex B.1) := by
  have h := B.2 (𝟙 _)
  rwa [op_id, CategoryTheory.Functor.map_id_apply] at h

/-- The free module of rank zero is zero: its space is contractible. -/
theorem isHomotopyEquivalence_free_zero :
    InfinityCat.IsHomotopyEquivalence (toUnit (moduleSpace (animatedModules.free 0 B))) := by
  rw [moduleSpace_free]
  exact (isProductPreservingAlgebra_val B).1

/-- Among the modules over `B` the free module of rank zero is a zero object. -/
theorem isZeroVertex_free_zero :
    SSet.IsZeroVertex (modulesOver B : SSet.{u + 1}) (freeOver 0 B) :=
  animatedModules.isZeroVertex_free_zero B _

/-- The space of the free module of rank `m + n` is the product of those of ranks `m` and `n`. -/
theorem exists_isHomotopyEquivalence_free_add :
    ∃ f : moduleSpace (animatedModules.free (m + n) B) ⟶
        moduleSpace (animatedModules.free m B) ⊗ moduleSpace (animatedModules.free n B),
      InfinityCat.IsHomotopyEquivalence f :=
  animatedModules.exists_isHomotopyEquivalence_free_add B m n

/-- If the components of `B` are the points of an algebra `A`, those of its free module of rank `m`
are the points of `A` and `A^m`. -/
theorem nonempty_components_free {A : Type u} [CommRing A] [Algebra k A]
    (e : animatedAlgebras.components B ≅ PolynomialAlgebraCat.points A) :
    Nonempty (animatedModules.components (animatedModules.free m B) ≅
      PolynomialModuleCat.points A (Fin m → A)) :=
  ⟨animatedModules.componentsFreeIso e m⟩

end animated

end DerivedGeometry.FreeModuleSanity

end
