import Canon.CobordismGeneral.ClassifyingSpace
import Canon.AlgebraicTopology.SimplicialSet.Bisimplicial
import Canon.Bordism.Higher.EmptyBordism
import Canon.Bordism.Higher.FramedPoint
import Canon.CobordismProgram.Realisation
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.SSet.RealizationComponents
import Canon.Lemmas.AlgebraicTopology.KanRealization.Approximation
import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.BoundaryHomotopy
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.CubeFamilies
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.RadialPush
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.VertexPoints
import Canon.Lemmas.CobordismProgram.Realization.Homotopy
import Canon.TensorCat.TC.Presentation
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Tests of the classifying space and of the empty framed object

* A multisimplicial space that is constant in its multi-index has as diagonal the simplicial set it
  is constant at, and one that is a simplicial set placed along any one of the directions, with
  discrete levels, has that simplicial set: every direction, the internal one too, takes part.
* Without directions the diagonal is the only level.
* The source and the target of a morphism in any direction lie in one component of the diagonal,
  and so do two objects joined by a path: for the interval placed along a direction the diagonal
  is connected though the space of objects has two points.
* A simplicial set placed along a direction times one placed in the internal direction or along
  any direction has their product as diagonal: an operator acts in both at once.
* The components of the diagonal are the path components of the realisation.
* A bisimplicial set, read as a space along one direction, has its diagonal `BisSet.diagonal` as
  diagonal; for one direction these are all the spaces.
* An object gives the point of its vertex: for the interval placed along a direction the two
  objects give the two ends of the unit interval.
* A map of spaces takes the point of an object to that of its image; forgetting framings takes
  the base point of the framed bordisms to that of the unframed ones, and the empty manifold
  alone gives it.
* With any tangential structure the empty manifold gives the base point of the unstructured
  bordisms, and a cell from an object to itself gives a loop at the point of that object.
* The empty framed object has the unit intervals and no manifold, forgets to the empty bordism,
  comes from the empty tuple, is not the point, and its disjoint union with the point is the
  point.
* The diagonal agrees with `CobordismProgram.realisation`.
* The point of an object is the only choice of points natural in the space, so any change inside
  the realisation map that stays natural leaves it as it is.
* A family of `n`-cells of the top level gives a family of `n`-cubes in the realisation with
  corners at the points of the corners of the cells; when the cells carry their boundary to one
  object the cubes carry theirs to its point, so that a single such cell gives a class of the
  `n`-th homotopy group there.  Bordisms with empty facets, such as the framed circle, carry the
  boundaries of their cubes among the empty manifolds, in the component of the base point.
* The empty manifolds over all intervals have a contractible classifying space, so a family of
  closed manifolds gives a family of `n`-loops at the base point.
* The point of an object is the image of the object under the unit of realisation and singular
  complex.
* Among the objects over the intervals of the point, the empty object is what is left when all
  manifolds are dropped, the strict unit of disjoint union and the only one disjoint from itself;
  over any other intervals the empty manifold lies in its component.
-/

namespace CobordismGeneral.ClassifyingSpaceSanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord
  HigherCat.NUpleSimplicialSpace

universe u

variable {n : ℕ}

/-- A simplicial set placed along the direction `i`, with discrete levels: the level of a
multi-index is the set of simplices of the dimension of its `i`-th entry. -/
def along (i : Fin n) (K : SSet.{u}) : NUpleSimplicialSpace.{u} n :=
  (Pi.eval (fun _ : Fin n => SimplexCategory) i).op ⋙ K ⋙ Functor.const _

/-- The map of diagonals that a map of spaces gives. -/
def diagonalMap {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) :
    classifyingDiagonal X ⟶ classifyingDiagonal Y :=
  Functor.whiskerLeft _ (Functor.uncurry.map (Functor.whiskerLeft _ f))

/-- The diagonal of a constant multisimplicial space is its value: the internal direction takes
part. -/
theorem nonempty_iso_const (K : SSet.{u}) :
    Nonempty (classifyingDiagonal (const n K) ≅ K) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext x; rfl)⟩

/-- The diagonal of a simplicial set placed along any of the directions is that simplicial set:
each direction takes part. -/
theorem nonempty_iso_along (i : Fin n) (K : SSet.{u}) :
    Nonempty (classifyingDiagonal (along i K) ≅ K) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext x; rfl)⟩

/-- The diagonal of the product of a simplicial set placed along a direction and one placed in the
internal direction is their product: an operator acts in both at once. -/
theorem nonempty_iso_along_tensor_const (i : Fin n) (K L : SSet.{u}) :
    Nonempty (classifyingDiagonal (along i K ⊗ const n L) ≅ K ⊗ L) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext x; rfl)⟩

/-- The diagonal of the product of simplicial sets placed along two directions is their product:
an operator acts in both directions at once, and for two copies along one direction as well. -/
theorem nonempty_iso_along_tensor_along (i j : Fin n) (K L : SSet.{u}) :
    Nonempty (classifyingDiagonal (along i K ⊗ along j L) ≅ K ⊗ L) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext x; rfl)⟩

/-- The operators of a bisimplicial set in its two indices combine to the operator in both. -/
theorem bisimplicial_map_map (B : BisSet.{u}) {a a' b b' : SimplexCategoryᵒᵖ} (g : a ⟶ a')
    (h : b ⟶ b') (x : B.obj (a, b)) :
    B.map (Prod.mkHom (𝟙 a') h) (B.map (Prod.mkHom g (𝟙 b)) x) = B.map (Prod.mkHom g h) x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  simp

/-- A bisimplicial set, read as a space whose `i`-th direction is the first index and whose
internal direction is the second, has the diagonal of bisimplicial sets as its diagonal. -/
theorem nonempty_iso_bisimplicial_diagonal (i : Fin n) (B : BisSet.{u}) :
    Nonempty (classifyingDiagonal ((Pi.eval (fun _ : Fin n => SimplexCategory) i).op ⋙
      Functor.curry.obj B) ≅ BisSet.diagonal.obj B) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    ext x
    exact bisimplicial_map_map B _ _ x)⟩

/-- With one direction every space is such a bisimplicial set. -/
theorem exists_bisimplicial_of_one_direction (X : NUpleSimplicialSpace.{u} 1) :
    ∃ B : BisSet.{u}, Nonempty ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
      Functor.curry.obj B ≅ X) :=
  let P : SimplexCategory ⥤ (Fin 1 → SimplexCategory) := Functor.pi' fun _ => 𝟭 SimplexCategory
  let E : (Fin 1 → SimplexCategory) ⥤ SimplexCategory :=
    Pi.eval (fun _ : Fin 1 => SimplexCategory) 0
  let η : E ⋙ P ≅ 𝟭 _ := NatIso.ofComponents
    (fun k => Pi.isoMk fun j => eqToIso (congrArg k (Subsingleton.elim 0 j)))
    (fun f => funext fun j => by
      obtain rfl : (0 : Fin 1) = j := Subsingleton.elim _ _
      simp [E, P]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  ⟨Functor.uncurry.obj (P.op ⋙ X), ⟨Functor.isoWhiskerLeft E.op
    (Functor.currying.unitIso.app (P.op ⋙ X)).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((Functor.opComp E P).symm ≪≫ NatIso.op η.symm ≪≫
        Functor.opId _) X ≪≫
        X.leftUnitor⟩⟩

/-- Without directions all operators between two levels agree, and they commute with the internal
ones. -/
theorem map_app_comp_of_no_directions (X : NUpleSimplicialSpace.{u} 0)
    {A B C : (Fin 0 → SimplexCategory)ᵒᵖ} (g : A ⟶ B) (g' : B ⟶ C) (g'' : A ⟶ C)
    {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    ((X.map g).app a ≫ (X.obj B).map f) ≫ (X.map g').app b =
      (X.map g'').app a ≫ (X.obj C).map f := by
  have h : g ≫ g' = g'' := Quiver.Hom.unop_inj (funext fun i => i.elim0)
  rw [← h, Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc,
    NatTrans.naturality]

/-- Without directions the diagonal is the only level of the space. -/
theorem nonempty_iso_of_no_directions (X : NUpleSimplicialSpace.{u} 0) :
    Nonempty (classifyingDiagonal X ≅ X.core) := by
  have h : ∀ m : SimplexCategory, (fun _ : Fin 0 => m) = zeroIndex 0 :=
    fun m => funext fun i => i.elim0
  refine ⟨NatIso.ofComponents (fun m => ((X.mapIso (eqToIso (congrArg op (h m.unop)))).app m)) ?_⟩
  intro a b f
  dsimp [classifyingDiagonal, NUpleSimplicialSpace.core]
  exact map_app_comp_of_no_directions X _ _ _ f

/-- An operator from a level back to the level `(0, …, 0)` undoes the degeneracy. -/
theorem map_app_degeneracy (X : NUpleSimplicialSpace.{u} n)
    {A : (Fin n → SimplexCategory)ᵒᵖ} (g : op (zeroIndex n) ⟶ A) (g' : A ⟶ op (zeroIndex n))
    {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (z : (X.obj (op (zeroIndex n))).obj a) :
    ((X.map g').app a ≫ (X.obj (op (zeroIndex n))).map f) ((X.map g).app a z) =
      (X.obj (op (zeroIndex n))).map f z := by
  have h : g ≫ g' = 𝟙 _ := Quiver.Hom.unop_inj (funext fun i => SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => Subsingleton.elim (α := Fin 1) _ _)))
  have h₁ : (X.map g).app a ≫ (X.map g').app a = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, h, X.map_id, NatTrans.id_app]
  exact congrArg _ (ConcreteCategory.congr_hom h₁ z)

/-- An internal operator after two operators between levels is their composite after it. -/
theorem cell_end (X : NUpleSimplicialSpace.{u} n) {A B C : (Fin n → SimplexCategory)ᵒᵖ}
    (g : A ⟶ B) (g' : B ⟶ C) {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (z : (X.obj A).obj a) :
    ((X.map g').app a ≫ (X.obj C).map f) ((X.map g).app a z) =
      (X.map (g ≫ g')).app b ((X.obj A).map f z) := by
  have h : ((X.map g).app a ≫ (X.map g').app a) ≫ (X.obj C).map f =
      (X.obj A).map f ≫ (X.map (g ≫ g')).app b := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, NatTrans.naturality]
  exact ConcreteCategory.congr_hom h z

/-- A vertex of the level `(0, …, 0)` joined to another by an edge of that level is in the same
component of the diagonal. -/
theorem π₀_mk_eq_of_edge (X : NUpleSimplicialSpace.{u} n) {x y : X.Obj}
    (e : SSet.Edge (X := X.core) x y) :
    SSet.π₀.mk (X := classifyingDiagonal X) x = SSet.π₀.mk (X := classifyingDiagonal X) y := by
  have key : ∀ k : Fin 2,
      (classifyingDiagonal X).δ k ((X.map (toZero fun _ => ⦋1⦌).op).app (op ⦋1⦌) e.edge) =
        X.core.δ k e.edge := by
    intro k
    dsimp [classifyingDiagonal, SimplicialObject.δ, NUpleSimplicialSpace.core]
    exact map_app_degeneracy X _ _ _ _
  exact SSet.π₀.sound ⟨_, (key 1).trans e.src_eq, (key 0).trans e.tgt_eq⟩

/-- The faces of the edge that a cell gives in the diagonal are its two ends. -/
theorem cell_of_degenerate (X : NUpleSimplicialSpace.{u} n) (k : Fin n → SimplexCategory)
    (g : (fun _ : Fin n => (⦋1⦌ : SimplexCategory)) ⟶ k) (e : (X.obj (op k)) _⦋0⦌) (j : Fin 2) :
    (classifyingDiagonal X).δ j
      ((X.map g.op).app (op ⦋1⦌) (SimplicialObject.σ (X.obj (op k)) (0 : Fin 1) e)) =
        (X.map ((fun _ => SimplexCategory.δ j) ≫ g : zeroIndex n ⟶ k).op).app (op ⦋0⦌) e := by
  have hσ : SimplicialObject.δ (X.obj (op k)) j (SimplicialObject.σ (X.obj (op k)) (0 : Fin 1) e)
      = e := by
    rw [← ConcreteCategory.comp_apply]
    fin_cases j
    · exact ConcreteCategory.congr_hom ((X.obj (op k)).δ_comp_σ_self (i := (0 : Fin 1))) e
    · exact ConcreteCategory.congr_hom ((X.obj (op k)).δ_comp_σ_succ (i := (0 : Fin 1))) e
  exact (cell_end X g.op _ (SimplexCategory.δ j).op _).trans (congrArg _ hσ)

/-- The two ends of a cell of any level, read along an operator from the level `(1, …, 1)`, lie in
one component of the diagonal; for the level of the morphisms in one direction these are the
source and the target. -/
theorem π₀_mk_eq_of_cell (X : NUpleSimplicialSpace.{u} n) (k : Fin n → SimplexCategory)
    (g : (fun _ : Fin n => (⦋1⦌ : SimplexCategory)) ⟶ k) (e : (X.obj (op k)) _⦋0⦌) :
    let d : Fin 2 → (zeroIndex n ⟶ k) := fun j => (fun _ => SimplexCategory.δ j) ≫ g
    SSet.π₀.mk (X := classifyingDiagonal X) ((X.map (d 1).op).app (op ⦋0⦌) e) =
      SSet.π₀.mk (X := classifyingDiagonal X) ((X.map (d 0).op).app (op ⦋0⦌) e) := by
  intro d
  exact SSet.π₀.sound ⟨_, cell_of_degenerate X k g e 1, cell_of_degenerate X k g e 0⟩

/-- The diagonal of the interval placed along a direction is connected. -/
theorem subsingleton_π₀_along_interval (i : Fin n) :
    Subsingleton (SSet.π₀ (classifyingDiagonal (along i (Δ[1] : SSet.{u})))) := by
  obtain ⟨e⟩ := nonempty_iso_along i (Δ[1] : SSet.{u})
  have h : Subsingleton (SSet.π₀ (Δ[1] : SSet.{u})) := by
    have key : ∀ a b : (Δ[1] : SSet.{u}) _⦋0⦌, a 0 ≤ b 0 → SSet.π₀.mk a = SSet.π₀.mk b := by
      intro a b hab
      refine SSet.π₀.sound ⟨SSet.stdSimplex.objMk
        ⟨![a 0, b 0], Fin.monotone_iff_le_succ.2 fun k => ?_⟩, ?_, ?_⟩
      · fin_cases k
        exact hab
      · apply SSet.stdSimplex.ext
        intro k
        fin_cases k
        rfl
      · apply SSet.stdSimplex.ext
        intro k
        fin_cases k
        rfl
    refine ⟨fun u v => ?_⟩
    induction u with | mk a => ?_
    induction v with | mk b => ?_
    exact (le_total (a 0) (b 0)).elim (key a b) fun h => (key b a h).symm
  exact @Equiv.subsingleton _ _ (SSet.π₀Functor.mapIso e).toEquiv h

/-- The objects of the interval placed along a direction are two points. -/
theorem nontrivial_obj_along_interval (i : Fin n) :
    Nontrivial (SSet.π₀ (along i (Δ[1] : SSet.{u})).core) := by
  let f : SSet.π₀ (along i (Δ[1] : SSet.{u})).core → (Δ[1] : SSet.{u}) _⦋0⦌ :=
    SSet.π₀.lift (fun x => x) fun _ _ e => e.src_eq.symm.trans e.tgt_eq
  refine ⟨⟨SSet.π₀.mk (X := (along i (Δ[1] : SSet.{u})).core) (SSet.stdSimplex.objMk
      ⟨fun _ => 0, monotone_const⟩),
    SSet.π₀.mk (X := (along i (Δ[1] : SSet.{u})).core) (SSet.stdSimplex.objMk
      ⟨fun _ => 1, monotone_const⟩), fun h => ?_⟩⟩
  have h' := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => x 0) (congrArg f h)
  exact absurd h' (by decide : (0 : Fin 2) ≠ 1)

/-- The two objects of the interval placed along a direction give the two ends of the unit interval
in the realisation. -/
theorem classifyingPoint_along (i : Fin n) :
    ∃ e : classifyingDiagonal (along i (Δ[1] : SSet.{u})) ≅ Δ[1], ∀ θ : ⦋0⦌ ⟶ ⦋1⦌,
      SSet.toTopSimplex.{u}.hom.app ⦋1⦌ (SSet.toTop.map e.hom
          (classifyingPoint (along i (Δ[1] : SSet.{u})) (SSet.stdSimplex.objEquiv.symm θ))) =
        ULift.up (stdSimplex.vertex (θ.toOrderHom 0)) := by
  refine ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext x; rfl), fun θ => ?_⟩
  refine (congrArg _ (SSet.toTop_map_toTopVertex _ _)).trans ?_
  exact SSet.toTopSimplex_hom_toTopVertex _ θ

/-- The components of the diagonal are the path components of the realisation, the component of
an object being that of its point. -/
theorem exists_equiv_zerothHomotopy (X : NUpleSimplicialSpace.{u} n) :
    ∃ e : SSet.π₀ (classifyingDiagonal X) ≃
        ZerothHomotopy (SSet.toTop.obj (classifyingDiagonal X)),
      ∀ x : X.Obj, e (SSet.π₀.mk x) = ZerothHomotopy.mk (classifyingPoint X x) :=
  ⟨Equiv.ofBijective _ (SSet.π₀ToZerothHomotopy_bijective _), fun _ => rfl⟩

/-- The empty framed object has the intervals from `0` to `1` and no manifold. -/
theorem emptyFramedObject_value (n : ℕ) :
    (∀ i j s, ((emptyFramedObject n).1.1 i).a j s = 0 ∧ ((emptyFramedObject n).1.1 i).b j s = 1) ∧
      (emptyFramedObject n).1.2 0 = ∅ :=
  ⟨fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩

/-- Forgetting the framing gives the empty bordism. -/
theorem forget_emptyFramedObject (n : ℕ) :
    objMap ((PBordFrGamma.forget n n).app (1 : ℕ)) (emptyFramedObject n) =
      PBordGamma.empty n n 1 :=
  Subtype.ext (Prod.ext rfl (funext fun _ => Set.image_empty _))

/-- The empty object comes from the empty tuple, the object of the value at `⟨0⟩`. -/
theorem exists_map_unitMorphism_eq (n : ℕ) :
    ∃ e, objMap ((PBordFrGamma n n).map TensorCat.unitMorphism) e = emptyFramedObject n :=
  ⟨StableStrTuple.empty _ _ n 0 fun _ => IntSimplex.unitFamily 0 0,
    StableStrTuple.empty_gamma n _ _⟩

/-- The empty object is not the point. -/
theorem emptyFramedObject_ne_point (n : ℕ) : emptyFramedObject n ≠ PBordFrGamma.point n := by
  intro h
  obtain ⟨z, hz⟩ : ((PBordFrGamma.point n).1.2 0).Nonempty :=
    ⟨(((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)), ⟨PUnit.unit, 0⟩),
      (HigherBord.PBordFrGamma.mem_point_graph n _).2 ⟨rfl, fun _ => by norm_num, rfl, by simp⟩⟩
  rw [← h] at hz
  exact hz

/-- A map of spaces takes the point of an object to the point of its image. -/
theorem map_classifyingPoint {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) (x : X.Obj) :
    SSet.toTop.map (diagonalMap f) (classifyingPoint X x) =
      classifyingPoint Y (objMap f x) :=
  SSet.toTop_map_toTopVertex _ _

/-- Forgetting the framings takes the base point of the framed bordisms to the base point of the
bordisms without structure, the point of the empty manifold. -/
theorem map_forget_classifyingPoint_emptyFramedObject (n : ℕ) :
    SSet.toTop.map (diagonalMap ((PBordFrGamma.forget n n).app (1 : ℕ)))
        (classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ)) (emptyFramedObject n)) =
      classifyingPoint ((PBordGamma n n).obj (1 : ℕ)) (PBordGamma.empty n n 1) :=
  (map_classifyingPoint _ _).trans (congrArg _ (forget_emptyFramedObject n))

/-- The base point, the point of the empty manifold, is given by no object with a manifold; in
particular it is not the point of the framed point. -/
theorem classifyingPoint_eq_emptyFramedObject_iff (n : ℕ)
    (x : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ))) :
    classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ)) x =
        classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ)) (emptyFramedObject n) ↔
      x = emptyFramedObject n :=
  ⟨fun h => toTopVertex_injective
      (X := classifyingDiagonal ((PBordFrGamma n n).obj (1 : ℕ))) h, fun h => by rw [h]⟩

/-- The base point is not the point of the framed point. -/
theorem classifyingPoint_point_ne (n : ℕ) :
    classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ)) (PBordFrGamma.point n) ≠
      classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ)) (emptyFramedObject n) :=
  fun h => emptyFramedObject_ne_point n
    ((classifyingPoint_eq_emptyFramedObject_iff n _).1 h).symm

/-- For every tangential structure, oriented or any other, the point of the empty manifold goes to
the base point of the bordisms without structure when the structure is forgotten. -/
theorem map_forget_classifyingPoint_emptyObj {X : Type} [TopologicalSpace X] (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : X → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] (n d : ℕ) :
    SSet.toTop.map (diagonalMap ((PBordStrGamma.forget F E n d).app (1 : ℕ)))
        (classifyingPoint ((PBordStrGamma F E n d).obj (1 : ℕ))
          (PBordStrGamma.emptyObj F E n d)) =
      classifyingPoint ((PBordGamma n d).obj (1 : ℕ)) (PBordGamma.empty n d 1) :=
  (map_classifyingPoint _ _).trans (congrArg _
    (Subtype.ext (Prod.ext rfl (funext fun _ => Set.image_empty _))))

/-- A cell whose two ends are `x`, such as a bordism from the empty manifold to itself, gives a
loop at the point of `x`: the characteristic map of the edge that it gives in the diagonal takes
both ends of the interval to that point. -/
theorem exists_loop_of_cell (X : NUpleSimplicialSpace.{u} n) (x : X.Obj)
    (k : Fin n → SimplexCategory)
    (g : (fun _ : Fin n => (⦋1⦌ : SimplexCategory)) ⟶ k) (e : (X.obj (op k)) _⦋0⦌)
    (h : ∀ j : Fin 2, (X.map ((fun _ => SimplexCategory.δ j) ≫ g :
      zeroIndex n ⟶ k).op).app (op ⦋0⦌) e = x) :
    ∃ p : Path (classifyingPoint X x) (classifyingPoint X x), ∀ t,
      p t = SSet.toTopSimplexMap (X := classifyingDiagonal X) (n := ⦋1⦌)
        ((X.map g.op).app (op ⦋1⦌) (SimplicialObject.σ (X.obj (op k)) (0 : Fin 1) e))
        (stdSimplexHomeomorphUnitInterval.symm t) := by
  have hv : ∀ j : Fin 2,
      SSet.toTopSimplexMap (X := classifyingDiagonal X) (n := ⦋1⦌)
        ((X.map g.op).app (op ⦋1⦌) (SimplicialObject.σ (X.obj (op k)) (0 : Fin 1) e))
        (stdSimplex.map ((⦋0⦌ : SimplexCategory).const ⦋1⦌ j) default) = classifyingPoint X x := by
    intro j
    refine (SSet.toTopVertex_vertex (X := classifyingDiagonal X) _ j).symm.trans (congrArg _ ?_)
    refine Eq.trans ?_ (h (1 - j))
    have hj : (⦋0⦌ : SimplexCategory).const ⦋1⦌ j = SimplexCategory.δ (1 - j) := by
      fin_cases j <;> refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q => ?_)) <;>
        fin_cases q <;> rfl
    refine Eq.trans ?_ ((congrArg (fun f => ((classifyingDiagonal X).map f.op)
      ((X.map g.op).app (op ⦋1⦌) (SimplicialObject.σ (X.obj (op k)) (0 : Fin 1) e))) hj).trans
        (cell_of_degenerate X k g e (1 - j)))
    rfl
  have hend : ∀ j : Fin 2,
      stdSimplex.map ((⦋0⦌ : SimplexCategory).const ⦋1⦌ j) default =
        (stdSimplex.vertex j : stdSimplex ℝ (Fin 2)) := by
    intro j
    rw [Subsingleton.elim (default : stdSimplex ℝ (Fin 1)) (stdSimplex.vertex 0)]
    exact stdSimplex.map_vertex _ 0
  let s := SSet.toTopSimplexMap (X := classifyingDiagonal X) (n := ⦋1⦌)
    ((X.map g.op).app (op ⦋1⦌) (SimplicialObject.σ (X.obj (op k)) (0 : Fin 1) e))
  have h0 : stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex 0 :=
    stdSimplexHomeomorphUnitInterval.injective (by simp [stdSimplex.vertex])
  have h1 : stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex 1 :=
    stdSimplexHomeomorphUnitInterval.injective (by simp [stdSimplex.vertex])
  refine ⟨Path.mk ⟨fun t => s (stdSimplexHomeomorphUnitInterval.symm t), ?_⟩ ?_ ?_, fun _ => rfl⟩
  · exact s.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
  · exact (congrArg s (h0.trans (hend 0).symm)).trans (hv 0)
  · exact (congrArg s (h1.trans (hend 1).symm)).trans (hv 1)

/-- A map of pointed sets acts on tuples of framed bordisms by unions over its fibres. -/
theorem map_value (n : ℕ) {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m')
    (q : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj m)) (j : Fin m') :
    (objMap ((PBordFrGamma n n).map f) q).1.2 j =
      ⋃ β : Fin m, ⋃ (_ : f.hom.toFun β.succ = j.succ), q.1.2 β :=
  rfl

/-- The disjoint union of the empty object and the point is the point. -/
theorem isTensorObj_emptyFramedObject_point (n : ℕ) :
    TensorCat.IsTensorObj (PBordFrGamma n n) (emptyFramedObject n) (PBordFrGamma.point n)
      (PBordFrGamma.point n) := by
  refine ⟨⟨((PBordFrGamma.point n).1.1, ![∅, (PBordFrGamma.point n).1.2 0]),
    ⟨0, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨σ, hI, hG⟩ := StrSimplex.exists_iUnion_graphInf (ι := Empty) (r := 0) (n := n)
      (F := EuclideanSpace ℝ (Fin n)) (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      (PBordFrGamma.point n).1.1 (fun β => β.elim) (fun β => β.elim) fun β => β.elim
    intro β
    fin_cases β
    · exact ⟨σ, hI, by simpa using hG⟩
    · exact ⟨_, rfl, rfl⟩
  · intro β β' h
    fin_cases β <;> fin_cases β' <;> simp_all [Function.onFun, GraphInf.support]
  all_goals
    refine Eq.subst (motive := fun z => IsEquivalentObj _ z _) ?_ (isEquivalentObj_self _ _)
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    fin_cases j
    ext z
    refine Eq.to_iff (congrArg (z ∈ ·) ?_)
    refine Eq.trans ?_ (Eq.symm (map_value n _ _ 0))
    ext w
    simp [Fin.exists_fin_two, TensorCat.foldMorphism, SegalGamma.segalMorphism,
      emptyFramedObject_value n]

/-- The diagonal is the realisation used for the groupoid completion of the bordisms. -/
theorem classifyingDiagonal_eq_realisation (X : NUpleSimplicialSpace.{u} n) :
    classifyingDiagonal X = (CobordismProgram.realisation n).obj X := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun q q' f => ?_
  ext x
  simp [classifyingDiagonal, CobordismProgram.realisation, CobordismProgram.diagonalIndex]
  rfl

/-- The point of an object is the only choice of a point of the realisation for each object of each
space that commutes with all maps of spaces: the space on one object is a single point, and every
object is the image of that one. -/
theorem classifyingPoint_unique
    (q : ∀ X : NUpleSimplicialSpace.{u} n, X.Obj → SSet.toTop.obj (classifyingDiagonal X))
    (hq : ∀ (X Y : NUpleSimplicialSpace.{u} n) (f : X ⟶ Y) (x : X.Obj),
      SSet.toTop.map (diagonalMap f) (q X x) = q Y (objMap f x))
    (X : NUpleSimplicialSpace.{u} n) (x : X.Obj) : q X x = classifyingPoint X x := by
  let R : NUpleSimplicialSpace.{u} n := const n Δ[0]
  let e : R.Obj := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  let f : R ⟶ X :=
    { app := fun A => SSet.const ((X.map (toZero A.unop).op).app (op ⦋0⦌) x)
      naturality := fun A B g => by
        refine NatTrans.ext (funext fun m => ?_)
        ext z
        have hg : (toZero A.unop).op ≫ g = (toZero B.unop).op :=
          Quiver.Hom.unop_inj (funext fun i => SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun a => Subsingleton.elim (α := Fin 1) _ _)))
        refine Eq.symm ?_
        exact ((NatTrans.naturality_apply (X.map g) _ _).trans
          (congrArg _ (by rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
            ← Functor.map_comp, hg]))) }
  have hf : objMap f e = x := by
    have h1 : (toZero (zeroIndex n)).op = 𝟙 (op (zeroIndex n)) :=
      Quiver.Hom.unop_inj (funext fun i => SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun a => Subsingleton.elim (α := Fin 1) _ _)))
    show ((SSet.const ((X.map (toZero (zeroIndex n)).op).app (op ⦋0⦌) x) :
      Δ[0] ⟶ X.obj (op (zeroIndex n))).app (op ⦋0⦌)) e = x
    rw [h1, X.map_id]
    simp
  have hsub : Subsingleton (SSet.toTop.obj (classifyingDiagonal R)) := by
    obtain ⟨i⟩ := nonempty_iso_const (n := n) (Δ[0] : SSet.{u})
    exact (((TopCat.homeoOfIso (SSet.toTop.mapIso i)).trans
      (SimplexCategory.toTopHomeo ⦋0⦌)).injective).subsingleton
  calc q X x = q X (objMap f e) := by rw [hf]
    _ = SSet.toTop.map (diagonalMap f) (q R e) := (hq R X f e).symm
    _ = SSet.toTop.map (diagonalMap f) (classifyingPoint R e) :=
      congrArg _ (Subsingleton.elim _ _)
    _ = classifyingPoint X x := by rw [map_classifyingPoint, hf]

/-- The level `(1, …, 1)` of a space: its `n`-cells. -/
abbrev cellLevel (X : NUpleSimplicialSpace.{u} n) : SSet.{u} :=
  X.obj (op fun _ => ⦋1⦌)

/-- The operator of the corner `v` of an `n`-cell. -/
abbrev corner (v : Fin n → Fin 2) : zeroIndex n ⟶ (fun _ : Fin n => ⦋1⦌) :=
  fun i => ⦋0⦌.const ⦋1⦌ (v i)

/-- The operator onto the facet of an `n`-cell at `ε` in the direction `i`. -/
abbrev facet (i : Fin n) (ε : Fin 2) :
    (fun _ : Fin n => (⦋1⦌ : SimplexCategory)) ⟶ (fun _ : Fin n => ⦋1⦌) :=
  fun i' => if i' = i then ⦋1⦌.const ⦋1⦌ ε else 𝟙 ⦋1⦌

/-- A family of `n`-cells, as a simplicial map into the diagonal from the product of the
parameters with `n` intervals. -/
def cellCube {X : NUpleSimplicialSpace.{u} n} {K : SSet.{u}} (u : K ⟶ cellLevel X) :
    cubeOver K n ⟶ classifyingDiagonal X where
  app m := TypeCat.ofHom fun z => (X.map (Quiver.Hom.op
    ((fun i => SSet.stdSimplex.objEquiv ((cubeCoord K n i).app m z)) :
      (fun _ : Fin n => m.unop) ⟶ (fun _ : Fin n => ⦋1⦌)))).app m
        (u.app m ((cubeBase K n).app m z))
  naturality := fun a b f => by
    ext z
    refine Eq.symm ?_
    refine (cell_end X _ _ f _).trans ?_
    show _ = (X.map _).app b (u.app b ((cubeBase K n).app b ((cubeOver K n).map f z)))
    rw [NatTrans.naturality_apply (cubeBase K n) f, NatTrans.naturality_apply u f]
    refine congrArg (fun g => (X.map g).app b _) (Quiver.Hom.unop_inj (funext fun i => ?_))
    show _ = SSet.stdSimplex.objEquiv ((cubeCoord K n i).app b ((cubeOver K n).map f z))
    rw [NatTrans.naturality_apply (cubeCoord K n i) f]
    rfl

/-- A family of `n`-cells parametrised by a space gives a family of `n`-cubes in the classifying
space. -/
noncomputable def cubeFamily {X : NUpleSimplicialSpace.{u} n} {K : SSet.{u}}
    (u : K ⟶ cellLevel X) : C(SSet.toTop.obj K × (Fin n → _root_.stdSimplex ℝ (Fin 2)),
      SSet.toTop.obj (classifyingDiagonal X)) :=
  cubeMap (cellCube u)

/-- The corners of the cube of a cell are the points of its corners. -/
theorem cubeFamily_corner {X : NUpleSimplicialSpace.{u} n} {K : SSet.{u}}
    (u : K ⟶ cellLevel X) (k : K _⦋0⦌) (v : Fin n → Fin 2) :
    cubeFamily u (K.toTopVertex k, fun i => _root_.stdSimplex.vertex (v i)) =
      classifyingPoint X ((X.map (corner v).op).app (op ⦋0⦌) (u.app (op ⦋0⦌) k)) := by
  refine cubeMap_vertex (cellCube u) k v _ fun z hk hv => ?_
  show (X.map _).app (op ⦋0⦌) (u.app (op ⦋0⦌) ((cubeBase K n).app (op ⦋0⦌) z)) = _
  rw [hk]
  refine congrArg (fun g => (X.map g).app (op ⦋0⦌) _) (Quiver.Hom.unop_inj (funext fun i => ?_))
  exact (congrArg _ (hv i)).trans (Equiv.apply_symm_apply _ _)

/-- When every cell of a family carries each of its facets to the degenerate cell on the object
`x`, every cube of the family carries its boundary to the point of `x`. -/
theorem cubeFamily_boundary {X : NUpleSimplicialSpace.{u} n} {K : SSet.{u}}
    (u : K ⟶ cellLevel X) (x : X.Obj)
    (h : ∀ i ε, u ≫ X.map (facet i ε).op =
      SSet.const ((X.map (toZero fun _ : Fin n => ⦋1⦌).op).app (op ⦋0⦌) x))
    (p : SSet.toTop.obj K) (y : Fin n → _root_.stdSimplex ℝ (Fin 2)) (i : Fin n) (ε : Fin 2)
    (hy : y i = _root_.stdSimplex.vertex ε) :
    cubeFamily u (p, y) = classifyingPoint X x := by
  refine cubeMap_eq_of_facet (cellCube u) x i ε (fun m z hz => ?_) p y hy
  let θ : (fun _ : Fin n => (⦋m⦌ : SimplexCategory)) ⟶ (fun _ : Fin n => ⦋1⦌) :=
    fun i' => SSet.stdSimplex.objEquiv ((cubeCoord K n i').app (op ⦋m⦌) z)
  have hθ : θ = θ ≫ facet i ε := funext fun i' => by
    by_cases h' : i' = i
    · subst h'
      simp only [Pi.comp_apply, facet, if_pos]
      exact hz.trans (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
    · simp [facet, h']
  show (X.map θ.op).app (op ⦋m⦌) (u.app (op ⦋m⦌) ((cubeBase K n).app (op ⦋m⦌) z)) = _
  rw [hθ, op_comp, X.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
  have hc := ConcreteCategory.congr_hom (congr_app (h i ε) (op ⦋m⦌))
    ((cubeBase K n).app (op ⦋m⦌) z)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
  rw [hc]
  have hT : (toZero fun _ : Fin n => (⦋1⦌ : SimplexCategory)).op ≫ θ.op =
      (toZero fun _ : Fin n => (⦋m⦌ : SimplexCategory)).op :=
    Quiver.Hom.unop_inj (funext fun i' => SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun a => Subsingleton.elim (α := Fin 1) _ _)))
  show _ = (X.obj (op fun _ : Fin n => ⦋m⦌)).map (⦋m⦌.const ⦋0⦌ 0).op
    ((X.map (toZero fun _ : Fin n => ⦋m⦌).op).app (op ⦋0⦌) x)
  rw [← hT, X.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact NatTrans.naturality_apply (X.map θ.op) (⦋m⦌.const ⦋0⦌ 0).op _

/-- An `n`-cell whose facets are degenerate on `x` gives an element of the `n`-th homotopy group
of the classifying space at the point of `x`, by the cube that it spans. -/
theorem exists_genLoop_of_cell (X : NUpleSimplicialSpace.{u} n) (x : X.Obj)
    (e : (cellLevel X) _⦋0⦌)
    (h : ∀ i ε, (X.map (facet i ε).op).app (op ⦋0⦌) e =
      (X.map (toZero fun _ : Fin n => ⦋1⦌).op).app (op ⦋0⦌) x) :
    ∃ γ : GenLoop (Fin n) (SSet.toTop.obj (classifyingDiagonal X)) (classifyingPoint X x),
      ∀ t, γ.1 t = cubeFamily (SSet.yonedaEquiv.symm e)
        ((Δ[0] : SSet.{u}).toTopVertex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)),
          fun i => stdSimplexHomeomorphUnitInterval.symm (t i)) := by
  refine ⟨⟨⟨fun t => cubeFamily (SSet.yonedaEquiv.symm e)
      ((Δ[0] : SSet.{u}).toTopVertex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)),
        fun i => stdSimplexHomeomorphUnitInterval.symm (t i)),
    (cubeFamily (SSet.yonedaEquiv.symm e)).continuous.comp (continuous_const.prodMk
      (continuous_pi fun i => stdSimplexHomeomorphUnitInterval.symm.continuous.comp
        (continuous_apply i)))⟩, ?_⟩, fun _ => rfl⟩
  rintro t ⟨i, hi⟩
  obtain ⟨ε, hε⟩ : ∃ ε : Fin 2,
      stdSimplexHomeomorphUnitInterval.symm (t i) = _root_.stdSimplex.vertex ε := by
    rcases hi with hi | hi
    · exact ⟨0, stdSimplexHomeomorphUnitInterval.injective (by simp [hi, stdSimplex.vertex])⟩
    · exact ⟨1, stdSimplexHomeomorphUnitInterval.injective (by simp [hi, stdSimplex.vertex])⟩
  refine cubeFamily_boundary _ x (fun i ε => ?_) _ _ i ε hε
  rw [SSet.yonedaEquiv_symm_comp, h i ε, SSet.yonedaEquiv_symm_zero]

/-- For a simplicial set placed along the only direction, a nondegenerate edge from a vertex to
itself gives a loop at the point of that vertex whose middle lies off that point. -/
theorem exists_genLoop_of_edge (K : SSet.{u}) (x : K _⦋0⦌) (e : SSet.Edge x x)
    (he : e.edge ∈ K.nonDegenerate 1) :
    ∃ γ : GenLoop (Fin 1) (SSet.toTop.obj (classifyingDiagonal (along (0 : Fin 1) K)))
        (classifyingPoint (along (0 : Fin 1) K) x),
      ∃ t, γ.1 t ≠ classifyingPoint (along (0 : Fin 1) K) x := by
  obtain ⟨γ, hγ⟩ := exists_genLoop_of_cell (along (0 : Fin 1) K) x e.edge fun i ε => by
    show K.map (facet i ε 0).op e.edge =
      K.map ((toZero fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) 0).op x
    have hT : (toZero fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) 0 = ⦋1⦌.const ⦋0⦌ 0 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun a => Subsingleton.elim (α := Fin 1) _ _))
    have hf : facet i ε 0 = ⦋1⦌.const ⦋0⦌ 0 ≫ SimplexCategory.δ (1 - ε) := by
      rw [Subsingleton.elim i 0]
      refine (if_pos rfl).trans (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun a => ?_)))
      fin_cases ε <;> fin_cases a <;> rfl
    have hδ : K.map (SimplexCategory.δ (1 - ε)).op e.edge = x := by
      fin_cases ε
      · exact e.src_eq
      · exact e.tgt_eq
    rw [hT, hf, op_comp, K.map_comp, ConcreteCategory.comp_apply, hδ]
  let w : _root_.stdSimplex ℝ (Fin 2) :=
    stdSimplexHomeomorphUnitInterval.symm ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨γ, fun _ => ⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
  rw [hγ]
  obtain ⟨z, -, hz⟩ := exists_cubeOver_simplex
    (K := (Δ[0] : SSet.{u})) (m := 1) (SSet.stdSimplex.objEquiv.symm (⦋1⦌.const ⦋0⦌ 0)) 1
    fun _ => SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have hv : cubeFamily (X := along (0 : Fin 1) K) (SSet.yonedaEquiv.symm e.edge)
      ((Δ[0] : SSet.{u}).toTopVertex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)), fun _ => w) =
        SSet.simplexMap (X := classifyingDiagonal (along (0 : Fin 1) K)) e.edge w := by
    have hzh := cubeHomeomorph_simplexMap (K := (Δ[0] : SSet.{u})) 1 z w
    have hs : Subsingleton (SSet.toTop.obj (Δ[0] : SSet.{u})) :=
      (SimplexCategory.toTopHomeo ⦋0⦌).injective.subsingleton
    have hp : cubeHomeomorph (Δ[0] : SSet.{u}) 1 (SSet.simplexMap z w) =
        ((Δ[0] : SSet.{u}).toTopVertex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)),
          fun _ => w) := by
      rw [hzh]
      refine Prod.ext (Subsingleton.elim _ _) (funext fun i => ?_)
      dsimp only
      rw [hz i, Equiv.apply_symm_apply]
      exact _root_.stdSimplex.map_id_apply w
    rw [← hp]
    refine (cubeMap_simplexMap _ z w).trans (congrArg (fun σ => SSet.simplexMap σ w) ?_)
    show K.map (SSet.stdSimplex.objEquiv
      ((cubeCoord (Δ[0] : SSet.{u}) 1 0).app (op ⦋1⦌) z)).op e.edge = e.edge
    rw [hz 0, Equiv.apply_symm_apply, op_id, K.map_id]
    rfl
  refine fun h => ?_
  have h' : SSet.simplexMap (X := classifyingDiagonal (along (0 : Fin 1) K)) e.edge w =
      classifyingPoint (along (0 : Fin 1) K) x := hv.symm.trans h
  let i : classifyingDiagonal (along (0 : Fin 1) K) ≅ K :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext y; rfl)
  have hK : SSet.toTopSimplexMap (X := K) (n := ⦋1⦌) e.edge w =
      SSet.toTopSimplexMap (X := K) (n := ⦋0⦌) x default := by
    rw [← SSet.toTopVertex_eq, SSet.toTopSimplexMap_apply]
    exact ((SSet.toTop_map_simplexMap i.hom e.edge w).symm.trans
      (congrArg (SSet.toTop.map i.hom) h')).trans (SSet.toTop_map_toTopVertex _ _)
  have hw : IsInterior (n := ⦋1⦌) w := fun j => by
    fin_cases j
    · show (0 : ℝ) < 1 - 1 / 2
      norm_num
    · show (0 : ℝ) < 1 / 2
      norm_num
  have hd := congrArg (fun p => (cellAt p).dim) hK
  simp only [cellAt_interior ⟨e.edge, he⟩ hw,
    cellAt_interior ⟨x, by simp⟩
      (u := (default : Simp ⦋0⦌))
      (fun j => by simp [Fin.eq_zero j])] at hd
  exact one_ne_zero hd

/-- For the nerve of the group with two elements the nontrivial element gives such a loop at the
only object. -/
theorem exists_genLoop_nerve_cyclic :
    ∃ γ : GenLoop (Fin 1) (SSet.toTop.obj (classifyingDiagonal
          (along (0 : Fin 1) (nerve (SingleObj (Multiplicative (ZMod 2)))))))
        (classifyingPoint (along (0 : Fin 1) (nerve (SingleObj (Multiplicative (ZMod 2)))))
          (nerveEquiv.symm (SingleObj.star _))),
      ∃ t, γ.1 t ≠ classifyingPoint
        (along (0 : Fin 1) (nerve (SingleObj (Multiplicative (ZMod 2)))))
        (nerveEquiv.symm (SingleObj.star _)) := by
  refine exists_genLoop_of_edge _ _ (nerve.edgeMk (C := SingleObj (Multiplicative (ZMod 2)))
    (x := SingleObj.star _) (y := SingleObj.star _) (Multiplicative.ofAdd 1)) ?_
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ]
  rintro ⟨_, ⟨j, rfl⟩, y, hy⟩
  obtain rfl : j = 0 := Fin.ext (by omega)
  have h : (Multiplicative.ofAdd (1 : ZMod 2)) = 1 :=
    (congrArg (fun f : ComposableArrows (SingleObj (Multiplicative (ZMod 2))) 1 => f.hom)
      hy).symm.trans
      (y.map_id 0)
  exact absurd (congrArg Multiplicative.toAdd h) (by decide)

/-- The empty manifold over any intervals lies in the path component of the base point: the
choice of the intervals does not affect the base point up to a path. -/
theorem joined_classifyingPoint_empty (n : ℕ) (I : ∀ _ : Fin n, IntSimplex 0 0) :
    Joined
      (classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ)) (StableStrTuple.empty
        (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 1 I))
      (classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ)) (emptyFramedObject n)) := by
  let φ : ExtSimplex 1 → ℝ := fun s => Real.smoothTransition (s.1 1)
  let J : ∀ _ : Fin n, IntSimplex 0 1 := fun i =>
    { a := fun _ s => (1 - φ s) * (I i).a 0 (ExtSimplex.vertex 0)
      b := fun _ s => (1 - φ s) * (I i).b 0 (ExtSimplex.vertex 0) + φ s
      smooth_a := fun _ => ⟨fun x => (1 - Real.smoothTransition (x 1)) *
          (I i).a 0 (ExtSimplex.vertex 0),
        ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
          (contDiff_apply ℝ ℝ 1))).mul contDiff_const), fun _ => rfl⟩
      smooth_b := fun _ => ⟨fun x => (1 - Real.smoothTransition (x 1)) *
          (I i).b 0 (ExtSimplex.vertex 0) + Real.smoothTransition (x 1),
        ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
          (contDiff_apply ℝ ℝ 1))).mul contDiff_const).add
          (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)), fun _ => rfl⟩
      lt := fun _ s => by
        have h0 : 0 ≤ φ s := Real.smoothTransition.nonneg _
        have h1 : φ s ≤ 1 := Real.smoothTransition.le_one _
        have hI := (I i).lt 0 (ExtSimplex.vertex 0)
        rcases h0.eq_or_lt with hφ | hφ
        · simp only [← hφ]
          linarith
        · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hI.le)]
      a_mono := fun _ _ _ _ => le_rfl
      b_mono := fun _ _ _ _ => le_rfl }
  let X : NUpleSimplicialSpace n := (PBordFrGamma n n).obj (1 : ℕ)
  refine (SSet.joined_toTopVertex_iff (X := classifyingDiagonal X) _ _).2
    (π₀_mk_eq_of_edge X (SSet.Edge.mk (X := X.core) (StableStrTuple.empty
      (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 1 J) ?_ ?_))
  all_goals
    refine (StableStrTuple.empty_spatial n 1 J _).trans ?_
  · refine congrArg (StableStrTuple.empty _ _ n 1) (funext fun i => IntSimplex.ext
      (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_))
    all_goals
      simp only [Fin.eq_zero j]
      rw [ExtSimplex.eq_vertex_zero s]
      simp only [J, φ, IntSimplex.spatial]
      erw [ExtSimplex.map_vertex]
      simp [ExtSimplex.vertex, SimplexCategory.δ]
  · refine congrArg (StableStrTuple.empty _ _ n 1) (funext fun i => IntSimplex.ext
      (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_))
    all_goals
      simp only [Fin.eq_zero j]
      rw [ExtSimplex.eq_vertex_zero s]
      simp only [J, φ, IntSimplex.spatial]
      erw [ExtSimplex.map_vertex]
      simp [ExtSimplex.vertex, IntSimplex.unitFamily, SimplexCategory.δ]

/-- A family of `n`-cells whose facets all come from a space `Y` mapping to `X` gives cubes with
boundary in the image of the classifying space of `Y`. -/
theorem cubeFamily_boundary_mem_range {X Y : NUpleSimplicialSpace.{u} n} (ι : Y ⟶ X)
    {K : SSet.{u}} (u : K ⟶ cellLevel X)
    (h : ∀ i ε (m : SimplexCategoryᵒᵖ) (c : K.obj m), ∃ e,
      (ι.app (op fun _ => ⦋1⦌)).app m e = (X.map (facet i ε).op).app m (u.app m c))
    (p : SSet.toTop.obj K) (y : Fin n → _root_.stdSimplex ℝ (Fin 2)) (i : Fin n) (ε : Fin 2)
    (hy : y i = _root_.stdSimplex.vertex ε) :
    cubeFamily u (p, y) ∈ Set.range (SSet.toTop.map (diagonalMap ι)) := by
  refine cubeMap_mem_range_of_facet (cellCube u) (diagonalMap ι) i ε (fun m z hz => ?_) p y hy
  let θ : (fun _ : Fin n => (⦋m⦌ : SimplexCategory)) ⟶ (fun _ : Fin n => ⦋1⦌) :=
    fun i' => SSet.stdSimplex.objEquiv ((cubeCoord K n i').app (op ⦋m⦌) z)
  have hθ : θ = θ ≫ facet i ε := funext fun i' => by
    by_cases h' : i' = i
    · subst h'
      simp only [Pi.comp_apply, facet, if_pos]
      exact hz.trans (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
    · simp [facet, h']
  obtain ⟨e, he⟩ := h i ε (op ⦋m⦌) ((cubeBase K n).app (op ⦋m⦌) z)
  refine ⟨(Y.map θ.op).app (op ⦋m⦌) e, ?_⟩
  show (ι.app (op fun _ => ⦋m⦌)).app (op ⦋m⦌) _ =
    (X.map θ.op).app (op ⦋m⦌) (u.app (op ⦋m⦌) ((cubeBase K n).app (op ⦋m⦌) z))
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ι.naturality θ.op, NatTrans.comp_app,
    ConcreteCategory.comp_apply, he, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← X.map_comp, ← op_comp, ← hθ]

/-- A family of bordisms whose facets are all empty gives cubes with boundary in the realisation
of the empty manifolds over all intervals, all in the component of the base point: such a family
of closed manifolds carries the boundary of each cube to the base point up to a path. -/
theorem cubeFamily_boundary_empty (n : ℕ) {K : SSet.{0}}
    (u : K ⟶ cellLevel (n := n) ((PBordFrGamma n n).obj (1 : ℕ)))
    (h : ∀ i ε (m : SimplexCategoryᵒᵖ) (c : K.obj m) (β : Fin 1),
      ((((PBordFrGamma n n).obj (1 : ℕ)).map (facet i ε).op).app m (u.app m c)).1.2 β = ∅)
    (p : SSet.toTop.obj K) (y : Fin n → _root_.stdSimplex ℝ (Fin 2)) (i : Fin n) (ε : Fin 2)
    (hy : y i = _root_.stdSimplex.vertex ε) :
    cubeFamily u (p, y) ∈
        Set.range (SSet.toTop.map (diagonalMap ((PBordFrGamma n n).map TensorCat.unitMorphism))) ∧
      Joined (cubeFamily u (p, y))
        (classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ)) (emptyFramedObject n)) := by
  let X : NUpleSimplicialSpace n := (PBordFrGamma n n).obj (1 : ℕ)
  let ι := (PBordFrGamma n n).map TensorCat.unitMorphism
  have hr := cubeFamily_boundary_mem_range ι u (fun i ε m c =>
    ⟨StableStrTuple.empty (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0
        ((X.map (facet i ε).op).app m (u.app m c)).1.1,
      (StableStrTuple.empty_gamma n _ _).trans
        (Subtype.ext (Prod.ext rfl (funext fun β => (h i ε m c β).symm)))⟩) p y i ε hy
  refine ⟨hr, ?_⟩
  obtain ⟨q, hq⟩ := hr
  obtain ⟨e, ⟨γ⟩⟩ := SSet.exists_joined_toTopVertex
    (X := classifyingDiagonal ((PBordFrGamma n n).obj (0 : ℕ))) q
  rw [← hq]
  refine Joined.trans (Joined.symm ⟨γ.map (SSet.toTop.map (diagonalMap ι)).hom.continuous⟩) ?_
  rw [SSet.toTop_map_toTopVertex]
  obtain ⟨⟨I, G⟩, hG⟩ := e
  have he : (diagonalMap ι).app (op ⦋0⦌) ⟨⟨I, G⟩, hG⟩ = StableStrTuple.empty
      (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 1 I :=
    Subtype.ext (Prod.ext rfl (funext fun β => Set.eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨β', -⟩ := Set.mem_iUnion.1 hz
      exact β'.elim0))
  rw [he]
  exact joined_classifyingPoint_empty n I

/-- Both facets of the framed circle are empty. -/
theorem facet_circle_eq_empty (i : Fin 1) (δ : Fin 2) (m : SimplexCategoryᵒᵖ)
    (c : (Δ[0] : SSet.{0}).obj m) (β : Fin 1) :
    ((((PBordFrGamma 1 1).obj (1 : ℕ)).map (facet i δ).op).app m
      ((SSet.yonedaEquiv.symm (PBordStrGamma.circle : (cellLevel (n := 1)
        ((PBordFrGamma 1 1).obj (1 : ℕ))) _⦋0⦌)).app m c)).1.2 β = ∅ := by
  let e : (cellLevel (n := 1) ((PBordFrGamma 1 1).obj (1 : ℕ))) _⦋0⦌ := PBordStrGamma.circle
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective c
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, Subsingleton.elim i 0]
  refine (congrArg (fun x => x.1.2 β) (NatTrans.naturality_apply
    (((PBordFrGamma 1 1).obj (1 : ℕ)).map (facet 0 δ).op) g.op e)).trans ?_
  have h0 : ∀ δ : Fin 2, ((((PBordFrGamma 1 1).obj (1 : ℕ)).map (facet 0 δ).op).app
      (op ⦋0⦌) e).1.2 β = ∅ := by
    intro δ
    fin_cases δ
    all_goals
      rw [show facet (n := 1) 0 _ = fun _ => ⦋1⦌.const ⦋1⦌ _ from
        funext fun i' => if_pos (Subsingleton.elim i' 0)]
    · exact Eq.trans rfl (congrArg (fun x => x.1.2 β) PBordStrGamma.circle_reindex_zero)
    · exact Eq.trans rfl (congrArg (fun x => x.1.2 β) PBordStrGamma.circle_reindex_one)
  exact (congrArg (Set.preimage _) (h0 δ)).trans Set.preimage_empty

/-- The framed circle is such a closed manifold: its cube is an arc in the classifying space
with both ends in the component of the base point. -/
theorem joined_cubeFamily_circle (y : Fin 1 → _root_.stdSimplex ℝ (Fin 2)) (ε : Fin 2)
    (hy : y 0 = _root_.stdSimplex.vertex ε) :
    Joined
      (cubeFamily (X := (PBordFrGamma 1 1).obj (1 : ℕ))
        (SSet.yonedaEquiv.symm (PBordStrGamma.circle : (cellLevel (n := 1)
          ((PBordFrGamma 1 1).obj (1 : ℕ))) _⦋0⦌))
        ((Δ[0] : SSet.{0}).toTopVertex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)), y))
      (classifyingPoint ((PBordFrGamma 1 1).obj (1 : ℕ)) (emptyFramedObject 1)) :=
  (cubeFamily_boundary_empty 1 _ facet_circle_eq_empty _ y 0 ε hy).2

/-- The framed circle gives a loop at the base point, so an element `[S¹]` of the fundamental
group of the classifying space: the arc of its cube, joined at both ends through the empty
manifolds to the base point. -/
theorem exists_loop_circle :
    ∃ γ : Path (classifyingPoint ((PBordFrGamma 1 1).obj (1 : ℕ)) (emptyFramedObject 1))
        (classifyingPoint ((PBordFrGamma 1 1).obj (1 : ℕ)) (emptyFramedObject 1)),
      ∀ t : unitInterval,
        cubeFamily (X := (PBordFrGamma 1 1).obj (1 : ℕ))
          (SSet.yonedaEquiv.symm (PBordStrGamma.circle : (cellLevel (n := 1)
            ((PBordFrGamma 1 1).obj (1 : ℕ))) _⦋0⦌))
          ((Δ[0] : SSet.{0}).toTopVertex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)),
            fun _ => stdSimplexHomeomorphUnitInterval.symm t) ∈ Set.range γ := by
  let f : C(unitInterval, SSet.toTop.obj (classifyingDiagonal (n := 1)
      ((PBordFrGamma 1 1).obj (1 : ℕ)))) :=
    (cubeFamily (X := (PBordFrGamma 1 1).obj (1 : ℕ))
      (SSet.yonedaEquiv.symm (PBordStrGamma.circle : (cellLevel (n := 1)
        ((PBordFrGamma 1 1).obj (1 : ℕ))) _⦋0⦌))).comp
      ⟨fun t => ((Δ[0] : SSet.{0}).toTopVertex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)),
          fun _ => stdSimplexHomeomorphUnitInterval.symm t),
        continuous_const.prodMk (continuous_pi fun _ =>
          stdSimplexHomeomorphUnitInterval.symm.continuous)⟩
  let arc : Path (f 0) (f 1) := Path.mk f rfl rfl
  obtain ⟨p⟩ := joined_cubeFamily_circle (fun _ => stdSimplexHomeomorphUnitInterval.symm 0) 0
    (stdSimplexHomeomorphUnitInterval.injective (by simp [stdSimplex.vertex]))
  obtain ⟨q⟩ := joined_cubeFamily_circle (fun _ => stdSimplexHomeomorphUnitInterval.symm 1) 1
    (stdSimplexHomeomorphUnitInterval.injective (by simp [stdSimplex.vertex]))
  refine ⟨p.symm.trans (arc.trans q), fun t => ?_⟩
  rw [Path.trans_range, Path.trans_range]
  exact Or.inr (Or.inl ⟨t, rfl⟩)

/-- The composite `⟨1⟩ ⟶ ⟨0⟩ ⟶ ⟨1⟩` of Segal's category, which drops every manifold. -/
def dropMorphism : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk { toFun := fun _ : Fin 2 => (0 : Fin 2), map_point := rfl }

/-- Dropping the manifold of an object over the intervals of the point leaves the base point. -/
theorem objMap_dropMorphism (n : ℕ) (x : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ)))
    (hx : x.1.1 = (PBordFrGamma.point n).1.1) :
    objMap ((PBordFrGamma n n).map dropMorphism) x = emptyFramedObject n := by
  refine Subtype.ext (Prod.ext hx (funext fun j => ?_))
  refine (map_value n dropMorphism x j).trans (Set.eq_empty_of_forall_notMem fun z hz => ?_)
  obtain ⟨β, hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨h, -⟩ := Set.mem_iUnion.1 hz
  exact (Fin.succ_ne_zero j) h.symm

/-- The base point is the strict unit of disjoint union for the objects over the intervals of the
point: it makes a pair with each of them, whose union is that object. -/
theorem exists_pair_emptyFramedObject (n : ℕ)
    (x : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ)))
    (hx : x.1.1 = (PBordFrGamma.point n).1.1) :
    ∃ q : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (2 : ℕ)),
      objMap ((PBordFrGamma n n).map (SegalGamma.segalMorphism 2 0)) q = emptyFramedObject n ∧
      objMap ((PBordFrGamma n n).map (SegalGamma.segalMorphism 2 1)) q = x ∧
      objMap ((PBordFrGamma n n).map TensorCat.foldMorphism) q = x := by
  obtain ⟨r, hr⟩ := x.2.1
  obtain ⟨τ, hτI, hτG⟩ := StrSimplex.exists_iUnion_graphInf (ι := Empty) (r := r) (n := n)
    (F := EuclideanSpace ℝ (Fin n)) (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
    x.1.1 (fun β => β.elim) (fun β => β.elim) fun β => β.elim
  let q : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (2 : ℕ)) :=
    ⟨(x.1.1, ![∅, x.1.2 0]), ⟨r, fun β => by
      fin_cases β
      · exact ⟨τ, hτI, by simpa using hτG⟩
      · exact hr 0⟩, fun β β' h => by
      fin_cases β <;> fin_cases β' <;> simp_all [Function.onFun, GraphInf.support]⟩
  refine ⟨q, ?_, ?_, ?_⟩
  all_goals
    refine Subtype.ext (Prod.ext ?_ (funext fun j => (map_value n _ q j).trans ?_))
  · exact hx
  · fin_cases j
    ext w
    simp [q, SegalGamma.segalMorphism, emptyFramedObject_value n]
  · rfl
  · fin_cases j
    ext w
    simp [q, Fin.exists_fin_two, SegalGamma.segalMorphism]
  · rfl
  · fin_cases j
    ext w
    simp [q, Fin.exists_fin_two, TensorCat.foldMorphism]

/-- The base point is the only object over the intervals of the point that is disjoint from
itself. -/
theorem exists_double_iff (n : ℕ) (x : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ)))
    (hx : x.1.1 = (PBordFrGamma.point n).1.1) :
    (∃ q : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (2 : ℕ)),
      objMap ((PBordFrGamma n n).map (SegalGamma.segalMorphism 2 0)) q = x ∧
      objMap ((PBordFrGamma n n).map (SegalGamma.segalMorphism 2 1)) q = x) ↔
      x = emptyFramedObject n := by
  constructor
  · rintro ⟨q, h0, h1⟩
    have e0 : q.1.2 0 = x.1.2 0 := by
      rw [← congrArg (fun p => p.1.2 0) h0]
      refine ((map_value n _ q 0).trans ?_).symm
      ext w
      simp [SegalGamma.segalMorphism]
    have e1 : q.1.2 1 = x.1.2 0 := by
      rw [← congrArg (fun p => p.1.2 0) h1]
      refine ((map_value n _ q 0).trans ?_).symm
      ext w
      simp [Fin.exists_fin_two, SegalGamma.segalMorphism]
    have hd := q.2.2 (zero_ne_one : (0 : Fin 2) ≠ 1)
    simp only [Function.onFun, e0, e1, disjoint_self, GraphInf.support, Set.bot_eq_empty,
      Set.image_eq_empty] at hd
    refine Subtype.ext (Prod.ext hx (funext fun j => ?_))
    rw [Subsingleton.elim j 0]
    exact hd
  · rintro rfl
    exact (exists_pair_emptyFramedObject n (emptyFramedObject n) hx).imp fun q h => ⟨h.1, h.2.1⟩

/-- The convex contraction of the intervals of empty tuples to the unit intervals, in all
directions of the diagonal at once. -/
noncomputable def emptyContraction (n : ℕ) :
    classifyingDiagonal ((PBordFrGamma n n).obj (0 : ℕ)) ⊗ (Δ[1] : SSet.{0}) ⟶
      classifyingDiagonal ((PBordFrGamma n n).obj (0 : ℕ)) where
  app m := TypeCat.ofHom fun p =>
    PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0
      (K := op fun _ : Fin n => m.unop) (L := m) fun i =>
        IntSimplex.contract (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ))
          (p.1.1.1 i)
  naturality a b f := by
    ext p : 3
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β : Fin 0 => β.elim0))
    exact (IntSimplex.contract_spatial f.unop.toOrderHom
      (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) _).symm

/-- The classifying space of the empty manifolds, over all intervals, is contractible. -/
theorem contractibleSpace_emptyTuples (n : ℕ) :
    ContractibleSpace (SSet.toTop.obj (classifyingDiagonal ((PBordFrGamma n n).obj (0 : ℕ)))) := by
  let E : SSet.{0} := classifyingDiagonal ((PBordFrGamma n n).obj (0 : ℕ))
  let v : E _⦋0⦌ := PBordStrGamma.empty (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n 0
  let H : SSet.Homotopy (𝟙 E) (SSet.const v) :=
    { h := emptyContraction n
      h₀ := by
        refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
        exact Subtype.ext (Prod.ext (funext fun i => IntSimplex.contract_eq_self
          (c := fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₀.app m p).2).toOrderHom j : ℕ) : ℝ))
          (fun j => Nat.cast_zero) _) (funext fun β : Fin 0 => β.elim0))
      h₁ := by
        refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
        refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β : Fin 0 => β.elim0))
        exact (IntSimplex.contract_eq_unit
          (c := fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₁.app m p).2).toOrderHom j : ℕ) : ℝ))
          (fun j => Nat.cast_one) _).trans rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }
  refine (contractible_iff_id_nullhomotopic _).2 ⟨E.toTopVertex v, ?_⟩
  have hv : (SSet.toTop.map (SSet.const v : E ⟶ E)).hom = ContinuousMap.const _ (E.toTopVertex v) :=
    ContinuousMap.ext fun z => by
      rw [SSet.toTop_map_const]
      exact (toTopVertex_eq_simplexMap v).symm
  have h := CobordismProgram.Realization.homotopic_toTop_map H
  rw [hv, CategoryTheory.Functor.map_id] at h
  exact h

/-- A family of closed `n`-manifolds, given as bordisms all of whose facets are empty, gives a
family of `n`-loops at the base point, so a closed manifold a class in the `n`-th homotopy group
of the classifying space.  In the middle half of the cube a loop is the cube of its manifold; on
the shell it runs through empty manifolds to the base point. -/
theorem exists_genLoop_of_closed (n : ℕ) {K : SSet.{0}}
    (u : K ⟶ cellLevel (n := n) ((PBordFrGamma n n).obj (1 : ℕ)))
    (h : ∀ i ε (m : SimplexCategoryᵒᵖ) (c : K.obj m) (β : Fin 1),
      ((((PBordFrGamma n n).obj (1 : ℕ)).map (facet i ε).op).app m (u.app m c)).1.2 β = ∅) :
    ∃ Φ : C(SSet.toTop.obj K,
        GenLoop (Fin n) (SSet.toTop.obj (classifyingDiagonal ((PBordFrGamma n n).obj (1 : ℕ))))
          (classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ)) (emptyFramedObject n))),
      ∀ p (t : Fin n → unitInterval), (∀ i, abs (2 * (t i : ℝ) - 1) ≤ 1 / 2) →
        (Φ p).1 t = cubeFamily u (p, fun i => stdSimplexHomeomorphUnitInterval.symm
          (Set.projIcc 0 1 zero_le_one (2 * (t i : ℝ) - 1 / 2))) := by
  let X : NUpleSimplicialSpace n := (PBordFrGamma n n).obj (1 : ℕ)
  let toEmpty : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) :=
    InducedCategory.homMk { toFun := fun _ : Fin 2 => (0 : Fin 1), map_point := rfl }
  let ι := (PBordFrGamma n n).map TensorCat.unitMorphism
  let r := (PBordFrGamma n n).map toEmpty
  have hι : ι ≫ r = 𝟙 _ := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    refine congrArg _ (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_)))
    exact Subsingleton.elim (α := Fin 1) _ _
  let J := (SSet.toTop.map (diagonalMap ι)).hom
  let R := (SSet.toTop.map (diagonalMap r)).hom
  have hRJ : ∀ q, R (J q) = q := fun q => by
    have e : SSet.toTop.map (diagonalMap ι) ≫ SSet.toTop.map (diagonalMap r) = 𝟙 _ := by
      rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      refine congrArg SSet.toTop.map ?_
      refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun q => ?_)
      exact ConcreteCategory.congr_hom (congr_app (congr_app hι _) m) q
    exact ConcreteCategory.congr_hom e q
  obtain ⟨e₀, he₀⟩ := exists_map_unitMorphism_eq n
  have := contractibleSpace_emptyTuples n
  have hD : (J.comp R).Homotopic
      (ContinuousMap.const _ (classifyingPoint X (emptyFramedObject n))) := by
    obtain ⟨v, hv⟩ := id_nullhomotopic
      (SSet.toTop.obj (classifyingDiagonal ((PBordFrGamma n n).obj (0 : ℕ))))
    have hJ := map_classifyingPoint ι e₀
    obtain ⟨γ⟩ := PathConnectedSpace.joined v
      (classifyingPoint ((PBordFrGamma n n).obj (0 : ℕ)) e₀)
    have hc : (ContinuousMap.id _).Homotopic (ContinuousMap.const _
        (classifyingPoint ((PBordFrGamma n n).obj (0 : ℕ)) e₀)) :=
      hv.trans ⟨⟨⟨fun x => γ x.1, γ.continuous.comp continuous_fst⟩, fun _ => γ.source,
        fun _ => γ.target⟩⟩
    refine Eq.subst (motive := fun b => (J.comp R).Homotopic (ContinuousMap.const _ b))
      (hJ.trans (congrArg (classifyingPoint X) he₀)) ?_
    exact ((ContinuousMap.Homotopic.refl J).comp hc).comp (ContinuousMap.Homotopic.refl R)
  obtain ⟨Φ, hΦ⟩ := exists_genLoop_of_fixed_boundary
    ((cubeFamily u).comp ⟨fun x => (x.1, fun i => stdSimplexHomeomorphUnitInterval.symm (x.2 i)),
      continuous_fst.prodMk (continuous_pi fun i =>
        stdSimplexHomeomorphUnitInterval.symm.continuous.comp
          ((continuous_apply i).comp continuous_snd))⟩) hD fun p t ⟨i, hi⟩ => by
    obtain ⟨ε, hε⟩ : ∃ ε : Fin 2,
        stdSimplexHomeomorphUnitInterval.symm (t i) = _root_.stdSimplex.vertex ε := by
      rcases hi with hi | hi
      · exact ⟨0, stdSimplexHomeomorphUnitInterval.injective (by simp [hi, stdSimplex.vertex])⟩
      · exact ⟨1, stdSimplexHomeomorphUnitInterval.injective (by simp [hi, stdSimplex.vertex])⟩
    obtain ⟨q, hq⟩ := (cubeFamily_boundary_empty n u h p
      (fun i => stdSimplexHomeomorphUnitInterval.symm (t i)) i ε hε).1
    show J (R (cubeFamily u (p, fun i => stdSimplexHomeomorphUnitInterval.symm (t i)))) =
      cubeFamily u (p, fun i => stdSimplexHomeomorphUnitInterval.symm (t i))
    rw [← hq]
    exact congrArg J (hRJ q)
  exact ⟨Φ, hΦ⟩

/-- The framed circle gives an element of the first homotopy group at the base point, the class
of a loop whose middle half is its cube. -/
theorem exists_genLoop_circle :
    ∃ γ : GenLoop (Fin 1) (SSet.toTop.obj (classifyingDiagonal ((PBordFrGamma 1 1).obj (1 : ℕ))))
        (classifyingPoint ((PBordFrGamma 1 1).obj (1 : ℕ)) (emptyFramedObject 1)),
      ∀ t : Fin 1 → unitInterval, (∀ i, abs (2 * (t i : ℝ) - 1) ≤ 1 / 2) →
        γ.1 t = cubeFamily (X := (PBordFrGamma 1 1).obj (1 : ℕ))
          (SSet.yonedaEquiv.symm (PBordStrGamma.circle : (cellLevel (n := 1)
            ((PBordFrGamma 1 1).obj (1 : ℕ))) _⦋0⦌))
          ((Δ[0] : SSet.{0}).toTopVertex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)),
            fun i => stdSimplexHomeomorphUnitInterval.symm
              (Set.projIcc 0 1 zero_le_one (2 * (t i : ℝ) - 1 / 2))) :=
  let ⟨Φ, hΦ⟩ := exists_genLoop_of_closed 1 _ facet_circle_eq_empty
  ⟨Φ _, hΦ _⟩

/-- The point of an object is the image of that object under the unit of realisation and singular
complex, read as a point. -/
theorem toSSetObj₀Equiv_unit (X : NUpleSimplicialSpace.{u} n) (x : X.Obj) :
    TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app (classifyingDiagonal X)).app (op ⦋0⦌) x) =
      classifyingPoint X x :=
  rfl

end CobordismGeneral.ClassifyingSpaceSanity
