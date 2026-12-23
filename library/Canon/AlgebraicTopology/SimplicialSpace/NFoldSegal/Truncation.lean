import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.AlgebraicTopology.Spectrum.GammaSpace


universe v₁ u₁ u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace CategoryTheory

abbrev constSimplicialPresheaf (C : Type u₁) [Category.{v₁} C] : (C ⥤ Type u) ⥤ C ⥤ SSet.{u} :=
  (Functor.whiskeringRight C _ _).obj (Functor.const SimplexCategoryᵒᵖ)

namespace NFoldSimplicialObject

variable {C : Type u₁} [Category.{v₁} C] {m : ℕ}

def appendZero (k m : ℕ) : (Fin k → SimplexCategoryᵒᵖ) ⥤ (Fin (k + m) → SimplexCategoryᵒᵖ) :=
  Functor.pi' fun j => if h : j.val < k then Pi.eval (fun _ => SimplexCategoryᵒᵖ) ⟨j.val, h⟩
    else (Functor.const _).obj (op ⦋0⦌)

def truncation (k m : ℕ) : NFoldSimplicialObject (k + m) C ⥤ NFoldSimplicialObject k C :=
  (Functor.whiskeringLeft _ _ C).obj (appendZero k m)

def extension (n : ℕ) : NFoldSimplicialObject n C ⥤ NFoldSimplicialObject (n + 1) C :=
  (Functor.whiskeringLeft _ _ C).obj
    (Functor.pi' fun j => Pi.eval (fun _ => SimplexCategoryᵒᵖ) j.castSucc)

noncomputable def inversion (n : ℕ) :
    NFoldSimplicialObject (n + 1) DeltaGenerated.{u} ⥤ NFoldSimplicialObject n DeltaGenerated.{u} :=
  (Functor.whiskeringLeft _ _ _).obj (Prod.swap _ _ ⋙ insertCoordinate (Fin.last n)) ⋙
    Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj
      ((Functor.whiskeringRight _ _ _).obj DeltaGenerated.deltaGeneratedToTop ⋙
        SimplicialObject.geometricRealization ⋙ TopCat.toDeltaGenerated)

def consZero : (Fin m → SimplexCategoryᵒᵖ) ⥤ (Fin (m + 1) → SimplexCategoryᵒᵖ) :=
  Functor.pi' (Fin.cons (α := fun _ => (Fin m → SimplexCategoryᵒᵖ) ⥤ SimplexCategoryᵒᵖ)
    ((Functor.const _).obj (op ⦋0⦌)) fun j => Pi.eval (fun _ => SimplexCategoryᵒᵖ) j)

@[simps]
noncomputable def coskZero [HasFiniteProducts C] :
    NFoldSimplicialObject m C ⥤ NFoldSimplicialObject (m + 1) C where
  obj Y :=
    { obj a := ∏ᶜ fun _ : Fin ((a 0).unop.len + 1) => Y.obj (Fin.tail a)
      map {a b} φ := Pi.lift fun i => Pi.π _ (((Pi.eval _ 0).map φ).unop.toOrderHom i) ≫
        Y.map ((Functor.pi' fun j : Fin m => Pi.eval (fun _ => SimplexCategoryᵒᵖ) j.succ).map φ)
      map_id a := Pi.hom_ext _ _ fun i => by
        erw [Pi.lift_π, Functor.map_id, Y.map_id, Category.comp_id, Category.id_comp]
        rfl
      map_comp φ ψ := Pi.hom_ext _ _ fun i => by
        erw [Pi.lift_π, Category.assoc, Pi.lift_π, Pi.lift_π_assoc, Functor.map_comp, Y.map_comp]
        exact (Category.assoc _ _ _).symm }
  map η :=
    { app a := Limits.Pi.map fun _ => η.app _
      naturality a b φ := Pi.hom_ext _ _ fun i => by
        simp only [Pi.eval_map, Category.assoc, Pi.map_π, limit.lift_π_assoc, Fan.mk_pt,
          Discrete.functor_obj_eq_as, Fan.mk_π_app, limit.lift_π]
        erw [Pi.map_π_assoc, Category.assoc, η.naturality]
        rfl }
  map_id Y := NatTrans.ext (funext fun a => Pi.hom_ext _ _ fun i => by
    simp only [NatTrans.id_app, Limits.Pi.map_id, Category.id_comp])
  map_comp η θ := NatTrans.ext (funext fun a => Pi.hom_ext _ _ fun i => by
    simp only [NatTrans.comp_app, Pi.map_π, Category.assoc, Pi.map_π_assoc])

def bottomTruncation :
    (l : ℕ) → NFoldSimplicialObject (m + l) C → NFoldSimplicialObject m C := fun l X =>
  match l, X with
  | 0, X => X
  | l + 1, X => bottomTruncation l (consZero ⋙ X)

noncomputable def coskeleton [HasFiniteProducts C] :
    (l : ℕ) → NFoldSimplicialObject m C ⥤ NFoldSimplicialObject (m + l) C := fun l =>
  match l with
  | 0 => 𝟭 _
  | l + 1 => coskeleton l ⋙ coskZero

noncomputable def coskZeroUnit [HasFiniteProducts C] (X : NFoldSimplicialObject (m + 1) C) :
    X ⟶ coskZero.obj (consZero ⋙ X) where
  app a := Pi.lift fun i => X.map fun j =>
    Fin.cases (motive := fun j => a j ⟶ (consZero.obj (Fin.tail a)) j)
      (const ⦋0⦌ (a 0).unop i).op (fun _ => 𝟙 _) j
  naturality a b φ := Pi.hom_ext _ _ fun i => by
    erw [Category.assoc, Pi.lift_π, Category.assoc, Pi.lift_π, Pi.lift_π_assoc, Functor.comp_map,
      ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl

noncomputable def coskUnit [HasFiniteProducts C] : (l : ℕ) → (X : NFoldSimplicialObject (m + l) C) →
    (X ⟶ (coskeleton l).obj (bottomTruncation l X)) := fun l X =>
  match l, X with
  | 0, X => 𝟙 X
  | l + 1, X => coskZeroUnit X ≫ coskZero.map (coskUnit l (consZero ⋙ X))

def isInitialZero (n : ℕ) : IsInitial (fun _ => op ⦋0⦌ : Fin n → SimplexCategoryᵒᵖ) :=
  IsInitial.ofUniqueHom fromZero fun _ _ => funext fun _ =>
    Quiver.Hom.unop_inj (eq_const_to_zero _)

/-- `preL^l_x(X)`: the homotopy pullback of `X → cosk^l_0(X)` along the point `x`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.28. -/
noncomputable def preLocalization (l : ℕ) (X : NFoldSimplicialObject (m + l) DeltaGenerated.{u})
    (x : X.obj fun _ => op ⦋0⦌) : NFoldSimplicialObject (m + l) DeltaGenerated.{u} :=
  let f := Functor.whiskerRight (coskUnit l X) DeltaGenerated.deltaGeneratedToTop
  let p :
      (Functor.const _).obj (TopCat.of PUnit.{u + 1}) ⟶ X ⋙ DeltaGenerated.deltaGeneratedToTop :=
    (Functor.const _).map (TopCat.ofHom (ContinuousMap.const _ x)) ≫
      (coneOfDiagramInitial (isInitialZero (m + l)) (X ⋙ DeltaGenerated.deltaGeneratedToTop)).π
  (cospan f (p ≫ f)).flip ⋙ TopCat.homotopyPullbackFunctor ⋙ TopCat.toDeltaGenerated

/-- An `l`-hybrid localization `L^l_x(X)` of `X` at its object `x`, for `l ≥ 1`: a point at every
level with a `0` among the first `l` indices, and `preL^l_x(X)` in the homotopy category. For
`l ≥ 2` one exists only where those levels of `preL^l_x(X)` are weakly contractible.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.28. -/
structure HybridLocalization (l : ℕ) (hl : 1 ≤ l)
    (X : NFoldSimplicialObject (m + l) DeltaGenerated.{u}) (x : X.obj fun _ => op ⦋0⦌) where
  /-- The `(m + l)`-fold simplicial space. -/
  obj : NFoldSimplicialObject (m + l) DeltaGenerated.{u}
  /-- The levels with a `0` among the first `l` indices are points. -/
  unique (a : Fin (m + l) → SimplexCategoryᵒᵖ) (i : Fin (m + l)) (hi : i.val < l)
    (ha : (a i).unop.len = 0) : Nonempty (Unique (obj.obj a))
  /-- It is levelwise weakly equivalent to `preL^l_x(X)`. -/
  iso : (levelwiseWeakEquivalences (m + l)).Q.obj obj ≅
    (levelwiseWeakEquivalences (m + l)).Q.obj (preLocalization l X x)

end NFoldSimplicialObject

end CategoryTheory
