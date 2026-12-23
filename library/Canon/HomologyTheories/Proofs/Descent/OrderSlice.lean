/-
Diagrams indexed by an ordered set in the slices of a coherent nerve.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.ArrowNerve
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SliceColimit
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.CoveringColimit

/-!
# Ordered diagrams in the slices of a coherent nerve

Let a functor from an ordered set to a simplicial category send an element `a` and the elements
of a diagram below it to objects such that composition with each of the maps to the object at `a`
is injective on simplices.  Then the diagram, followed by `a`, gives a map to the slice over the
object at `a`, the map of these arrows, and a cylinder on a part of the slice is a colimit exactly
if its restriction along this map is one, once the maps factoring through the arrows model the
spaces of maps from the vertices of the part.

## Main definitions

* `HomologyTheories.orderSlim`

## Main results

* `HomologyTheories.arrowsMap_orderArrow`
* `HomologyTheories.isColimitCylinder_orderSlim_iff`

See more: Lurie, *Higher algebra*, Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)
open SSet.coneSlice (Arrow point factorPart upPart homSpace arrowsMap arrowsAt IsGrowing)
open SSet.overVertex (fullSlice)

universe u

noncomputable section

namespace HomologyTheories

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]

/-- The vertex of the coherent nerve at an object. -/
abbrev objectVertex (A : C) : (SimplicialNerve C) _⦋0⦌ :=
  (CoherentNerve.ofNerve C).app _ (nerveEquiv.symm A)

variable {X : Type (u + 1)} [Preorder X] (F : X ⥤ C) (a : X)
  {T : Type (u + 1)} [Category.{u + 1} T] (f : T ⥤ X) (hle : ∀ t, f.obj t ≤ a)

include hle in
/-- A chain of the diagram followed by the element above it is monotone. -/
theorem monotone_chainTop {m : SimplexCategoryᵒᵖ} (t : (CategoryTheory.nerve T).obj m) :
    Monotone (Fin.lastCases (motive := fun _ ↦ X) a fun i ↦ f.obj (t.obj i)) :=
  fun i j hij ↦ by
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact le_rfl
      | cast i => simpa using hle _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        simpa using leOfHom (f.map (t.map (homOfLE (Fin.castSucc_le_castSucc_iff.1 hij))))

/-- A chain of the diagram followed by the element above it. -/
def chainTop {m : SimplexCategoryᵒᵖ} (t : (CategoryTheory.nerve T).obj m) :
    ComposableArrows X (m.unop.len + 1) :=
  (monotone_chainTop a f hle t).functor

/-- The chain has the values of the diagram before its last member. -/
theorem chainTop_castSucc {m : SimplexCategoryᵒᵖ} (t : (CategoryTheory.nerve T).obj m)
    (i : Fin (m.unop.len + 1)) : (chainTop a f hle t).obj i.castSucc = f.obj (t.obj i) :=
  Fin.lastCases_castSucc (motive := fun _ ↦ X) i

/-- The last member of the chain is the element above the diagram. -/
theorem chainTop_last {m : SimplexCategoryᵒᵖ} (t : (CategoryTheory.nerve T).obj m) :
    (chainTop a f hle t).obj (Fin.last _) = a :=
  Fin.lastCases_last (motive := fun _ ↦ X)

/-- The diagram followed by the element above it, as a map to the slice over its object. -/
def orderSlim : CategoryTheory.nerve T ⟶ SSet.overVertex (objectVertex (F.obj a)) where
  app m := ↾fun t ↦ ⟨(CoherentNerve.ofNerve C).app (op ⦋m.unop.len + 1⦌) (chainTop a f hle t ⋙ F),
    SSet.coneSlice.vertex_ext (congrArg F.obj (chainTop_last a f hle t))⟩
  naturality m m' g := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (CoherentNerve.ofNerve C)
      (SSet.overVertex.extendLast g.unop).op (chainTop a f hle t ⋙ F))
    refine congrArg (fun c : ComposableArrows X (m'.unop.len + 1) ↦
      (CoherentNerve.ofNerve C).app (op ⦋m'.unop.len + 1⦌) (c ⋙ F))
      (?_ : chainTop a f hle ((CategoryTheory.nerve _).map g t) =
        (CategoryTheory.nerve X).map (SSet.overVertex.extendLast g.unop).op (chainTop a f hle t))
    refine SSet.chain_ext fun i ↦ ?_
    show (chainTop a f hle _).obj i =
      (chainTop a f hle t).obj ((SSet.overVertex.extendLast g.unop).toOrderHom i)
    induction i using Fin.lastCases with
    | last => rw [SSet.overVertex.extendLast_last, chainTop_last, chainTop_last]
    | cast i =>
      rw [SSet.overVertex.extendLast_castSucc, chainTop_castSucc, chainTop_castSucc]
      rfl

variable (hinj : ∀ (t : T) (A : C) (L : SimplexCategoryᵒᵖ), Function.Injective
  fun φ : (SimplicialCategory.sHom A (F.obj (f.obj t))).obj L ↦
    CoherentNerve.sComp φ (CoherentNerve.constSimplex (F.map (homOfLE (hle t))) L))

/-- The arrow from the object of a member of the diagram to the object above it. -/
def orderArrow (t : (CategoryTheory.nerve T) _⦋0⦌) : Arrow (point (objectVertex (F.obj a))) where
  obj := F.obj (f.obj (t.obj 0))
  hom := F.map (homOfLE (hle _))
  injective := hinj _

/-- The maps factoring through the arrow of a member factor through those of the later ones. -/
theorem factorPart_orderArrow_mono (e : (CategoryTheory.nerve T) _⦋1⦌) (A : C) :
    factorPart (orderArrow F a f hle hinj ((CategoryTheory.nerve T).δ 1 e)) A ≤
      factorPart (orderArrow F a f hle hinj ((CategoryTheory.nerve T).δ 0 e)) A := by
  rintro L _ ⟨φ, rfl⟩
  let g : f.obj (((CategoryTheory.nerve T).δ 1 e).obj 0) ⟶
      f.obj (((CategoryTheory.nerve T).δ 0 e).obj 0) :=
    f.map (e.map' 0 1)
  refine ⟨CoherentNerve.sComp φ (CoherentNerve.constSimplex (F.map g) L), ?_⟩
  refine (CoherentNerve.sComp_assoc _ _ _).trans
    (congrArg (CoherentNerve.sComp φ) ((SSet.coneSlice.sComp_constSimplex _ _ L).trans ?_))
  exact congrArg (CoherentNerve.constSimplex · L) ((F.map_comp _ _).symm.trans
    (congrArg F.map (Subsingleton.elim _ _)))

/-- The arrows of the members grow. -/
theorem isGrowing_orderArrow : IsGrowing (orderArrow F a f hle hinj) :=
  SSet.coneSlice.isGrowing_of_factorPart_le (factorPart_orderArrow_mono F a f hle hinj)

variable {Q : (SimplicialNerve C) _⦋0⦌ → Prop}
  (hQ : ∀ (t : T) z, point z = F.obj (f.obj t) → Q z)

/-- The map of the arrows is the diagram in the slice. -/
theorem arrowsMap_orderArrow :
    arrowsMap (isGrowing_orderArrow F a f hle hinj) (fun t z h ↦ hQ (t.obj 0) z h) ≫
        (fullSlice (objectVertex (F.obj a)) Q).ι = orderSlim F a f hle := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦
    (SSet.coneSlice.eq_arrowChain ((isGrowing_orderArrow F a f hle hinj).isArrowChain t)
      (σ := (orderSlim F a f hle).app m t) (fun i ↦ ?_) fun i L p ↦ ?_).symm
  · exact congrArg F.obj (chainTop_castSucc a f hle t i)
  · refine (SSet.coneSlice.leg_heq _ p).trans ((heq_of_eq
      (SSet.coneSlice.value_ofNerve _ p)).trans ?_)
    have key : ∀ {x x' y y' : X} (_ : x = x') (_ : y = y') (g : x ⟶ y) (g' : x' ⟶ y'),
        CoherentNerve.constSimplex (F.map g) L ≍ CoherentNerve.constSimplex (F.map g') L := by
      rintro x _ y _ rfl rfl g g'
      rw [Subsingleton.elim g g']
    exact key (chainTop_castSucc a f hle t i) (chainTop_last a f hle t)
      ((chainTop a f hle t).map (homOfLE (Fin.le_last _))) (homOfLE (hle _))

include hQ in
/-- A cylinder on a part of the slice is a colimit exactly if its restriction along the diagram
is one, once the arrows of the diagram model the spaces of maps from the vertices of the part. -/
theorem isColimitCylinder_orderSlim_iff [SSet.Quasicategory (SimplicialNerve C)]
    (hK : ∀ z, SSet.KanComplex (homSpace z (objectVertex (F.obj a))))
    (hKG : ∀ t z, SSet.KanComplex
      (upPart.{u + 1} (factorPart (orderArrow F a f hle hinj t) (point z)) : SSet.{u + 1}))
    (hcover : ∀ z, Q z → Canon.IsWeakEquivalence
      ((SSet.mappingSimplex fun t ↦
          upPart.{u + 1} (factorPart (orderArrow F a f hle hinj t) (point z))).ι ≫
        snd (CategoryTheory.nerve T) (homSpace z (objectVertex (F.obj a)))))
    {Y : SSet.{u + 1}} [SSet.Quasicategory Y]
    {k : SSet.overVertex (objectVertex (F.obj a)) ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (hk : SSet.ι₁ ≫ k = SSet.const z) :
    SSet.IsColimitCylinder (orderSlim F a f hle ▷ Δ[1] ≫ k) z ↔
      SSet.IsColimitCylinder ((fullSlice (objectVertex (F.obj a)) Q).ι ▷ Δ[1] ≫ k) z := by
  rw [← arrowsMap_orderArrow F a f hle hinj hQ, comp_whiskerRight_assoc]
  exact SSet.coneSlice.isColimitCylinder_arrowsMap_iff_of_cover
    (isGrowing_orderArrow F a f hle hinj) (fun t z h ↦ hQ (t.obj 0) z h)
    (factorPart_orderArrow_mono F a f hle hinj)
    (fun t : (CategoryTheory.nerve T) _⦋0⦌ ↦ objectVertex (F.obj (f.obj (t.obj 0))))
    (fun _ ↦ rfl) hK hKG hcover (by rw [SSet.ι₁_comp_assoc, hk, SSet.comp_const])

end HomologyTheories

end
