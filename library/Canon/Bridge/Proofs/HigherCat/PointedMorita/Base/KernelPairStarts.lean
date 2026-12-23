import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellMap
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Marked
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.PairFibre

/-!
# Adjoints for edges starting at diagonal objects

The first end of a 1-morphism, as an object, and as the start of an edge of the bisimplicial space
of cells of degree one agree.  Hence adjoints for the edges of the homotopy fibres of a leg of a
kernel pair that start at diagonal objects give adjoints for all 1-morphisms of the homotopy
fibres of the map.

## Main results

* `HigherCat.Bridge.startOf_mapPoint_counit_eq`
* `HigherCat.Bridge.admitsAdjointCells_fibre_of_starts`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The index of a vertex of a cell of degree one, through the zero index. -/
theorem cellIndex_map_startVertex :
    (cellIndexFunctor 1 n).map
        ((SimplexCategory.δ (1 : Fin 2), 𝟙 ⦋0⦌) :
          ((⦋0⦌ : SimplexCategory), (⦋0⦌ : SimplexCategory)) ⟶ (⦋1⦌, ⦋0⦌)) =
      toZero _ ≫ (fun _ => SimplexCategory.const ⦋0⦌ _ 0) := by
  funext i
  have key : ∀ G : SimplexCategory × SimplexCategory ⥤ SimplexCategory,
      G = CategoryTheory.Prod.fst _ _ ∨ G = CategoryTheory.Prod.snd _ _ ∨
        G = (Functor.const _).obj ⦋0⦌ →
      G.map ((SimplexCategory.δ (1 : Fin 2), 𝟙 ⦋0⦌) :
          ((⦋0⦌ : SimplexCategory), (⦋0⦌ : SimplexCategory)) ⟶ (⦋1⦌, ⦋0⦌)) =
        (G.obj (⦋0⦌, ⦋0⦌)).const ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ (G.obj (⦋1⦌, ⦋0⦌)) 0 := by
    rintro G (rfl | rfl | rfl) <;> ext x <;> fin_cases x <;> rfl
  refine key _ ?_
  split_ifs with h₁ h₂ h₃
  · omega
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The start of the edge of a 1-morphism is its first end. -/
theorem startOf_mapPoint_counit_eq {X : NUpleSimplicialSpace.{u} n}
    (f : levelPoint (((underlyingSegal n).obj X).cells 1) 1) :
    startOf (mapPoint (cellsMap 1 ((underlyingSegalCounit n).app X)) f) =
      (X.map (toZero ((cellIndexFunctor 1 n).obj (⦋0⦌, ⦋0⦌))).op).app (op ⦋0⦌) (sourceObject f) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (congrArg
    (fun t => NatTrans.app t (op ⦋0⦌)) (X.map_comp _ _)) _)
  refine congrArg (fun t => (X.map t).app (op ⦋0⦌) _) ?_
  exact congrArg Quiver.Hom.op cellIndex_map_startVertex

/-- The image of an object under a section lies over the object at the zero index. -/
theorem const_objMap_comp_app_zeroIndex {A Z : NUpleSimplicialSpace.{u} n} {i : Z ⟶ A}
    {d : A ⟶ Z} (hd : d ≫ i = 𝟙 A) (x : A.Obj) :
    (SSet.const (objMap d x) : Δ[0] ⟶ _) ≫ i.app (op (zeroIndex n)) =
      𝟙 _ ≫ (pointMap A x).app (op (zeroIndex n)) := by
  rw [SSet.const_comp, Category.id_comp, pointMap_app_zeroIndex]
  exact congrArg (fun t => SSet.const ((t.app (op (zeroIndex n))).app (op ⦋0⦌) x)) hd

variable {A B Z : NUpleSimplicialSpace.{u} n} (φ : A ⟶ B) {i i' : Z ⟶ A} (d : A ⟶ Z)
  (w : i' ≫ φ = i ≫ φ) (hd : d ≫ i = 𝟙 A) (hd' : d ≫ i' = 𝟙 A)
  (kA : ∀ K, SSet.KanComplex (A.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))
  (kZ : ∀ K, SSet.KanComplex (Z.obj K))
  (hZ : ∀ K, IsWeakEquivalence ((hoPullbackFunctor.lift w).app K))

include hd hd' kA kB kZ hZ in
/-- Adjoints for the edges that start at the diagonal objects in the homotopy fibres of a leg of
the kernel pair give adjoints for all 1-morphisms of the homotopy fibres of the map. -/
theorem admitsAdjointCells_fibre_of_starts
    (h : ∀ (x : A.Obj) (o : (fibre i x).Obj),
      o = SSet.yonedaEquiv (hoPullback.lift (f := i.app (op (zeroIndex n)))
        (g := (pointMap A x).app (op (zeroIndex n))) (a := SSet.const (objMap d x)) (b := 𝟙 _)
        (by rw [SSet.const_comp, Category.id_comp, pointMap_app_zeroIndex]
            exact congrArg (fun t => SSet.const ((t.app (op (zeroIndex n))).app (op ⦋0⦌) x)) hd)) →
      ∀ g : levelPoint (((underlyingSegal n).obj (fibre i x)).cells 1) 1,
        SSet.π₀.mk (startOf (mapPoint
            (cellsMap 1 ((underlyingSegalCounit n).app (fibre i x))) g)) =
          SSet.π₀.mk (((fibre i x).map (toZero _).op).app (op ⦋0⦌) o) →
        HasAdjointCells (((underlyingSegal n).obj (fibre i x)).cells 1) g) (q : B.Obj) :
    AdmitsAdjointCells (((underlyingSegal n).obj (fibre φ q)).cells 1) :=
  admitsAdjointCells_fibre_of_kernelPair φ d w hd hd' kA kB kZ hZ
    (fun x o ho g hg => h x o ho g ((congrArg SSet.π₀.mk (startOf_mapPoint_counit_eq g)).trans
      (π₀_mk_app_eq _ hg))) q

end HigherCat.Bridge
