import Canon.DerivedGeometry.AlgebraInComplexes
import Canon.DerivedGeometry.DG.ConstantForms.Sanity
import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.OperationEdges
import Canon.Lemmas.InfinityCat.NerveMapping

/-!
# Tests of the diagram of complexes of a commutative algebra

Over `{*, 1, …, n}` the diagram has `n` copies of the complex of `A`, which is `A` in degree zero.
Along a pointed map and a map `g` of algebras it takes the elements `a i` to the images under `g` of
their products over the fibres: so it multiplies along the fold map, gives the unit along the map
from no points and selects an entry along a projection.  These products make it a commutative
algebra object, it loses no map of algebras, and other bases give an equivalent diagram.
-/

namespace DerivedGeometry.AlgebraInComplexesSanity

open CategoryTheory Simplicial Opposite InfinityCat DerivedGeometry.Koszul MonoidalCategory
  MonoidalClosed SSet

universe u

variable {k : Type u} [Field k] (A : CommAlgCat.{u} k)

/-- The coordinates identify the complex with the algebra, linearly. -/
theorem bijective_ofCoords : Function.Bijective (ofCoords A) :=
  ⟨Function.LeftInverse.injective (toCoords_ofCoords A),
    fun a => ⟨toCoords A a, ofCoords_toCoords A a⟩⟩

/-- The coordinates of an element are a cycle of degree zero. -/
theorem toCoords_mem_cycles (a : A) : toCoords A a ∈ (algebraComplex A).toDGModule.cycles 0 :=
  ⟨toCoords_mem A a, algebraComplex_d A _⟩

/-- Nothing is a boundary: the homology of degree zero of a nonzero algebra does not vanish. -/
theorem not_homologyVanishes_zero [Nontrivial A] :
    ¬ (algebraComplex A).toDGModule.HomologyVanishes 0 := by
  intro h
  obtain ⟨y, -, hy⟩ := h (toCoords_mem_cycles A 1)
  rw [algebraComplex_d] at hy
  have h1 := congrArg (ofCoords A) hy
  rw [map_zero, ofCoords_toCoords] at h1
  exact zero_ne_one h1

/-- Over `{*, 1, …, n}` the diagram is the tuple of `n` copies of the complex. -/
theorem diagram_pt (n : ℕ) :
    tupleOf (((SSet.homOfVertex ((algebraDiagram k).app _
      (ComposableArrows.mk₀ A : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌))).app _
        (NFin.pt.{u + 1} n)).1.1) =
      (algebraTuple A (FinPtd.of n)).toTuple (R := groundSemifree k) := by
  simp only [algebraDiagram]
  erw [homOfVertex_curry]
  rfl

/-- Along a map `g` of algebras and a pointed map `α` the diagram is the tuple of multilinear chain
maps that take the elements `a i` to `g` of their products over the fibres of `α`. -/
theorem diagram_edge {A B : CommAlgCat.{u} k} (g : A ⟶ B) {m n : ℕ}
    (α : FinPtd.of.{u + 1} m ⟶ FinPtd.of n) :
    ∃ F : (algebraTuple A (FinPtd.of m) : SemifreeOperators (groundAlgebra k)) ⟶
        algebraTuple B (FinPtd.of n),
      ((uncurry (algebraDiagram k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ α, ComposableArrows.mk₁ g)).1 =
          (constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ F) ∧
      F.1.indexHom = α ∧ ∀ (j : Fin n) (a : Fin m → A),
        (F.1.maps j).toFun (fun i => ⟨0, toCoords A (a i), toCoords_mem A (a i)⟩) =
          toCoords B (g.hom (∏ i with α i = some j, a i)) := by
  refine ⟨(algebraOperators k).map (X := (A, FinPtd.of m)) (Y := (B, FinPtd.of n)) (g, α), ?_,
    rfl, fun j a => ?_⟩
  · rw [algebraDiagram, uncurry_curry]
    refine congrArg ((constantForms (groundSemifree k)).app (op ⦋1⦌)) ?_
    exact ComposableArrows.ext₁ (F := (Functor.prod' (ComposableArrows.mk₁ g)
      (ComposableArrows.mk₁ α) ⋙ algebraOperators k :
        ComposableArrows (SemifreeOperators (groundAlgebra k)) 1)) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine congrArg (fun t => toCoords B (g.hom t)) ?_
    refine Finset.prod_congr ?_ fun i _ => ofCoords_toCoords A (a i)
    ext i
    simp [mem_fibre]

/-- The diagram loses no map of algebras. -/
theorem diagram_injective {A B : CommAlgCat.{u} k} : Function.Injective fun g : A ⟶ B =>
    (algebraDiagram k).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  intro g g' h
  obtain ⟨F, hF, -, hval⟩ := diagram_edge g (𝟙 (FinPtd.of.{u + 1} 1))
  obtain ⟨F', hF', -, hval'⟩ := diagram_edge g' (𝟙 (FinPtd.of.{u + 1} 1))
  rw [uncurry_eq] at hF hF'
  have h' : (constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ F) =
      (constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ F') :=
    hF.symm.trans ((congrArg (fun x => (((ihom.ev NFin.{u + 1}).app
      (connectiveVect k : SSet.{u + 1})).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} 1)), x)).1) h).trans hF')
  have h'' : (constantFormsFunctor (groundSemifree k)).map F =
      (constantFormsFunctor (groundSemifree k)).map F' :=
    eq_of_heq (congr_arg_heq (fun x : ComposableArrows (moduleTuples k).Obj 1 => x.hom)
      (CoherentNerve.ofNerve_app_injective (moduleTuples k).Obj (op ⦋1⦌)
        (congrArg Subtype.val h')))
  obtain rfl : F = F' :=
    ConstantFormsSanity.constantFormsFunctor_map_injective (R := groundSemifree k) h''
  refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
  have h1 := Function.LeftInverse.injective (ofCoords_toCoords B)
    ((hval 0 fun _ => a).symm.trans (hval' 0 fun _ => a))
  rw [Finset.filter_true_of_mem (p := fun i => 𝟙 (FinPtd.of.{u + 1} 1) i = some 0) fun i _ =>
    congrArg some (Subsingleton.elim i 0)] at h1
  simpa using h1

/-- The diagram of an algebra is a commutative algebra object of the connective complexes. -/
theorem diagram_mem [CharZero k] : (algebraDiagram k).app (op ⦋0⦌) (ComposableArrows.mk₀ A) ∈
    (operadAlgebras (𝟙 NFin.{u + 1}) (connectiveVectProj k)).obj (op ⦋0⦌) :=
  range_algebraDiagram_le _ ⟨_, rfl⟩

/-- Equivalences of coordinates, as isomorphisms of tuples. -/
noncomputable def coordsIso {m : ℕ} {I J : Fin m → Type u} (f : ∀ j, (I j →₀ k) ≃ₗ[k] (J j →₀ k)) :
    (coordsTuple I : SemifreeOperators (groundAlgebra k)) ≅ coordsTuple J where
  hom := coordsTupleHom fun j => (f j).toLinearMap
  inv := coordsTupleHom fun j => (f j).symm.toLinearMap
  hom_inv_id := by rw [coordsTupleHom_comp]; simp only [LinearEquiv.symm_comp, coordsTupleHom_id]
  inv_hom_id := by rw [coordsTupleHom_comp]; simp only [LinearEquiv.comp_symm, coordsTupleHom_id]

section Bases

variable {ι : CommAlgCat.{u} k → Type u} (b : ∀ A : CommAlgCat.{u} k, Module.Basis (ι A) k A)

/-- The tuples `(A, …, A)` with any bases `b A` in place of the chosen ones: the complexes are free
on `b A` and the maps are read in its coordinates. -/
noncomputable def basisOperators :
    CommAlgCat.{u} k × FinPtd.{u + 1} ⥤ SemifreeOperators (groundAlgebra k) :=
  (algebraOperators k).copyObj (fun P => coordsTuple fun _ : Fin P.2.card => ι P.1) fun P =>
    coordsIso fun _ => (Module.Free.chooseBasis k P.1).repr.symm.trans (b P.1).repr

/-- The composite of maps of tuples, on elements of degree zero. -/
theorem comp_toFun_zero {X Y Z : SemifreeOperators (groundAlgebra k)} (F : X ⟶ Y) (G : Y ⟶ Z)
    (l : Fin Z.index.card) (x : ∀ a, ((X.obj a).toDGModule).Homog) (hx : ∀ a, (x a).degree = 0)
    (y : ∀ b, (Y.obj b).toDGModule.Homog) (hy : ∀ b, (y b).degree = 0)
    (h : ∀ b, (F.1.maps b).toFun x = (y b).val) :
    ((F ≫ G).1.maps l).toFun x = (G.1.maps l).toFun y := by
  refine (moduleTuple_comp_toFun F G l x).trans ?_
  refine (crossing_smul_eq _ _ _ fun a _ ha => absurd (hx a) ha).trans ?_
  refine congrArg _ (funext fun b => DGModule.Homog.ext ?_ (h b))
  exact (show ∑ a ∈ fibre F.1.indexHom b, (x a).degree = 0 from
    Finset.sum_eq_zero fun a _ => hx a).trans (hy b).symm

/-- In the coordinates of the bases `b A` the maps take the products over the fibres. -/
theorem basisOperators_map {A B : CommAlgCat.{u} k} (g : A ⟶ B) {s t : FinPtd.{u + 1}}
    (α : s ⟶ t) (j : Fin t.card) (a : Fin s.card → A) :
    (((basisOperators b).map (X := (A, s)) (Y := (B, t)) (g, α)).1.maps j).toFun
        (fun i => ⟨0, (b A).repr (a i), mem_coords_zero _⟩) =
      (b B).repr (g.hom (∏ i with α i = some j, a i)) := by
  let I := coordsIso (m := s.card) fun _ =>
    (Module.Free.chooseBasis k A).repr.symm.trans (b A).repr
  let J := coordsIso (m := t.card) fun _ =>
    (Module.Free.chooseBasis k B).repr.symm.trans (b B).repr
  let F : (algebraTuple A s : SemifreeOperators (groundAlgebra k)) ⟶ algebraTuple B t :=
    (algebraOperators k).map (X := (A, s)) (Y := (B, t)) (g, α)
  let y : Fin s.card → (algebraComplex A).toDGModule.Homog :=
    fun i => ⟨0, toCoords A (a i), toCoords_mem A (a i)⟩
  let z : Fin t.card → (algebraComplex B).toDGModule.Homog := fun j =>
    ⟨0, toCoords B (g.hom (∏ i with α i = some j, a i)), toCoords_mem B _⟩
  refine (comp_toFun_zero I.inv (F ≫ J.hom) j _ (fun _ => rfl) y (fun _ => rfl) fun i => ?_).trans
    ((comp_toFun_zero F J.hom j _ (fun _ => rfl) z (fun _ => rfl) fun i => ?_).trans ?_)
  · exact congrArg (Module.Free.chooseBasis k A).repr ((b A).repr.symm_apply_apply (a i))
  · refine congrArg (fun c => toCoords B (g.hom c)) ?_
    refine Finset.prod_congr ?_ fun i _ => ofCoords_toCoords A (a i)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_fibre
  · exact congrArg (b B).repr ((Module.Free.chooseBasis k B).repr.symm_apply_apply _)

/-- Pairs of a chain of pointed finite sets and one of algebras, as chains of pairs. -/
def pairChains : NFin.{u + 1} ⊗ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
    nerve (CommAlgCat.{u} k × FinPtd.{u + 1}) where
  app d := ↾fun (y : ComposableArrows FinPtd d.unop.len ×
      ComposableArrows (CommAlgCat.{u} k) d.unop.len) =>
    (Functor.prod' y.2 y.1 : ComposableArrows (CommAlgCat.{u} k × FinPtd.{u + 1}) d.unop.len)
  naturality _ _ _ := rfl

/-- **The chosen bases do not matter**: with any others the diagram is naturally equivalent. -/
theorem diagram_bases :
    AreEquivalentFunctors (uncurry (algebraDiagram k) ≫ (connectiveVect k).ι)
      (pairChains ≫ nerveMap (basisOperators b) ≫ constantForms (groundSemifree k)) := by
  have e : algebraOperators k ≅ basisOperators b := Functor.isoCopyObj _ _ _
  have h := nonempty_hoIso_of_edge _ (isInvertibleEdge_mapSimplex_nerveHomotopy e.hom)
  rw [δ_one_mapSimplex, δ_zero_mapSimplex, ι₀_nerveHomotopy, ι₁_nerveHomotopy] at h
  have hA : uncurry (algebraDiagram k) ≫ (connectiveVect k).ι =
      pairChains ≫ nerveMap (algebraOperators k) ≫ constantForms (groundSemifree k) := by
    rw [algebraDiagram, uncurry_curry, SSet.Subcomplex.lift_ι]
    rfl
  rw [hA]
  exact CobordismGeneral.Localisation.natEquiv_comp_left pairChains
    (CobordismGeneral.Localisation.natEquiv_comp_right h (constantForms (groundSemifree k)))

end Bases

end DerivedGeometry.AlgebraInComplexesSanity
