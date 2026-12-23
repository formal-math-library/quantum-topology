/-
The categories of strings of 1-morphisms of a Γ-object of 2-categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Nerve
import Canon.Lemmas.HigherCat.VertexPower

/-!
# A strict diagram of categories for a `Γ`-object of 2-categories

The simplices of an (n+1)-uple simplicial space whose vertices in the first direction are constant
at objects form a part with a discrete space of objects. Over a functor from Segal's category `Γ` to
2-uple simplicial spaces the homotopy categories of the strings of 1-morphisms between objects are a
strict diagram of categories, to the space of which the part maps.

## Main definitions

* `FurtherProofs.CatC.strictPart`, `strictPartι`: the part with a discrete space of objects.
* `FurtherProofs.CatC.HasVertexFibrations X`: the ends of the simplices form Kan fibrations.
* `FurtherProofs.CatC.stringRows L`, `stringCats L`: the spaces and the categories of strings.
* `FurtherProofs.CatC.toStringCats`: the map to the space of the categories of strings.
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  HomotopicalAlgebra SSet.modelCategoryQuillen BraidedDualizability.BrTensModel.Universe

universe u

noncomputable section

namespace FurtherProofs.CatC

variable {n : ℕ}

/-- The inclusion of a vertex in the first direction. -/
def vertexIncl (K : Fin (n + 1) → SimplexCategory) (v : Fin ((K 0).len + 1)) :
    (consFunctor n).obj (⦋0⦌, fun j => K j.succ) ⟶ K :=
  fun j => Fin.cases (motive := fun j =>
    (consFunctor n).obj (⦋0⦌, fun j => K j.succ) j ⟶ K j) (SimplexCategory.const ⦋0⦌ (K 0) v)
    (fun j => 𝟙 (K j.succ)) j

/-- The restriction of a vertex in the first direction. -/
theorem vertexIncl_comp {K' K : Fin (n + 1) → SimplexCategory} (θ : K' ⟶ K)
    (v : Fin ((K' 0).len + 1)) :
    vertexIncl K' v ≫ θ = (consFunctor n).map ((𝟙 ⦋0⦌, fun j => θ j.succ) :
      ((⦋0⦌, fun j => K' j.succ) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
        (⦋0⦌, fun j => K j.succ)) ≫ vertexIncl K ((θ 0).toOrderHom v) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact SimplexCategory.const_comp _ _ _
  · exact (Category.id_comp (θ j.succ)).trans (Category.comp_id (θ j.succ)).symm

/-- Restriction of the simplices of a level to their vertices in the first direction. -/
def vertexLift (X : NUpleSimplicialSpace.{u} (n + 1)) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    X.obj K ⟶ (vertexPower.obj (op (K.unop 0))).obj
      (X.obj (op ((consFunctor n).obj (⦋0⦌, fun j => K.unop j.succ)))) :=
  vertexPower.lift _ fun v => X.map (vertexIncl K.unop v).op

/-- The restrictions to the vertices in the first direction are Kan fibrations. -/
def HasVertexFibrations (X : NUpleSimplicialSpace.{u} (n + 1)) : Prop :=
  ∀ K, Fibration (vertexLift X K)

/-- The simplex of a level that is degenerate on an object in every direction. -/
def constSimplex (X : NUpleSimplicialSpace.{u} n) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (l : SimplexCategoryᵒᵖ) (x : X.Obj) : (X.obj K).obj l :=
  (X.map (toZero K.unop).op).app l ((X.obj (op (zeroIndex n))).map
    (SimplexCategory.const l.unop ⦋0⦌ 0).op x)

theorem map_constSimplex (X : NUpleSimplicialSpace.{u} n) {K K' : (Fin n → SimplexCategory)ᵒᵖ}
    (θ : K ⟶ K') (l : SimplexCategoryᵒᵖ) (x : X.Obj) :
    (X.map θ).app l (constSimplex X K l x) = constSimplex X K' l x := by
  have h₁ : toZero K'.unop = θ.unop ≫ toZero K.unop := hom_zeroIndex_ext _ _
  rw [constSimplex, constSimplex, h₁, op_comp, X.map_comp]
  rfl

theorem constSimplex_map (X : NUpleSimplicialSpace.{u} n) (K : (Fin n → SimplexCategory)ᵒᵖ)
    {l l' : SimplexCategoryᵒᵖ} (φ : l ⟶ l') (x : X.Obj) :
    (X.obj K).map φ (constSimplex X K l x) = constSimplex X K l' x := by
  have h₂ : SimplexCategory.const l'.unop ⦋0⦌ 0 = φ.unop ≫ SimplexCategory.const l.unop ⦋0⦌ 0 :=
    Subsingleton.elim _ _
  rw [constSimplex, constSimplex, h₂, op_comp, Functor.map_comp]
  exact (ConcreteCategory.congr_hom ((X.map (toZero K.unop).op).naturality φ) _).symm

theorem app_constSimplex {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ) (x : X.Obj) :
    (f.app K).app l (constSimplex X K l x) = constSimplex Y K l (objMap f x) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (f.naturality (toZero K.unop).op) l) _).trans ?_
  exact congrArg ((Y.map (toZero K.unop).op).app l) (ConcreteCategory.congr_hom
    ((f.app (op (zeroIndex n))).naturality (SimplexCategory.const l.unop ⦋0⦌ 0).op) x)

/-- The simplices whose vertices in the first direction are objects. -/
def discreteVertices (X : NUpleSimplicialSpace.{u} (n + 1))
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : (X.obj K).Subcomplex where
  obj l := {s | ∀ v, ∃ x : X.Obj, (X.map (vertexIncl K.unop v).op).app l s = constSimplex X _ l x}
  map {l l'} φ s hs v := by
    obtain ⟨x, hx⟩ := hs v
    refine ⟨x, ?_⟩
    refine (ConcreteCategory.congr_hom ((X.map (vertexIncl K.unop v).op).naturality φ) s).trans ?_
    exact (congrArg ((X.obj _).map φ) hx).trans (constSimplex_map X _ φ x)

theorem map_mem_discreteVertices (X : NUpleSimplicialSpace.{u} (n + 1))
    {K K' : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (θ : K ⟶ K') {l : SimplexCategoryᵒᵖ}
    {s : (X.obj K).obj l} (hs : s ∈ (discreteVertices X K).obj l) :
    (X.map θ).app l s ∈ (discreteVertices X K').obj l := fun v => by
  obtain ⟨x, hx⟩ := hs ((θ.unop 0).toOrderHom v)
  refine ⟨x, ?_⟩
  have h := congrArg (fun t => (X.map (Quiver.Hom.op t)).app l s) (vertexIncl_comp θ.unop v)
  simp only [op_comp, X.map_comp] at h
  refine h.trans ?_
  exact (congrArg ((X.map _).app l) hx).trans (map_constSimplex X _ l x)

theorem app_mem_discreteVertices {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {s : (X.obj K).obj l} (hs : s ∈ (discreteVertices X K).obj l) :
    (f.app K).app l s ∈ (discreteVertices Y K).obj l := fun v => by
  obtain ⟨x, hx⟩ := hs v
  refine ⟨objMap f x, ?_⟩
  refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
    (f.naturality (vertexIncl K.unop v).op) l) s).symm ?_
  exact (congrArg ((f.app _).app l) hx).trans (app_constSimplex f _ l x)

/-- The part of an (n+1)-uple simplicial space with a discrete space of objects. -/
def strictPart : NUpleSimplicialSpace.{u} (n + 1) ⥤ NUpleSimplicialSpace.{u} (n + 1) where
  obj X :=
    { obj := fun K => discreteVertices X K
      map := fun {K K'} θ => SSet.Subcomplex.lift ((discreteVertices X K).ι ≫ X.map θ) (by
        rintro l _ ⟨s, rfl⟩
        exact map_mem_discreteVertices X θ s.2)
      map_id := fun K => by
        refine (cancel_mono (discreteVertices X K).ι).1 ?_
        simp
      map_comp := fun {K K' K''} θ θ' => by
        refine (cancel_mono (discreteVertices X K'').ι).1 ?_
        exact congrArg ((discreteVertices X K).ι ≫ ·) (X.map_comp θ θ') }
  map {X Y} f :=
    { app := fun K => SSet.Subcomplex.lift ((discreteVertices X K).ι ≫ f.app K) (by
        rintro l _ ⟨s, rfl⟩
        exact app_mem_discreteVertices f s.2)
      naturality := fun {K K'} θ => by
        refine (cancel_mono (discreteVertices Y K').ι).1 ?_
        exact congrArg ((discreteVertices X K).ι ≫ ·) (f.naturality θ) }
  map_id X := by
    refine NatTrans.ext (funext fun K => (cancel_mono (discreteVertices X K).ι).1 ?_)
    simp
  map_comp {X Y Z} f g := by
    refine NatTrans.ext (funext fun K => (cancel_mono (discreteVertices Z K).ι).1 ?_)
    rfl

/-- The inclusion of the part with a discrete space of objects. -/
def strictPartι : (strictPart : NUpleSimplicialSpace.{u} (n + 1) ⥤ _) ⟶ 𝟭 _ where
  app X := { app := fun K => (discreteVertices X K).ι, naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The homotopy category, as a functor to categories. -/
def hoCatFunctor (n : ℕ) : NUpleSimplicialSpace.{u} (n + 1) ⥤ Cat.{u, u} where
  obj X := Cat.of (hoCat X)
  map f := (hoCat.map f).toCatHom
  map_id X := Cat.Hom.ext (hoCat.map_id X)
  map_comp f g := Cat.Hom.ext (hoCat.map_comp f g)

/-- Splitting off the first direction, as a functor. -/
def rowsFunctor (n : ℕ) :
    NUpleSimplicialSpace.{u} (n + 1) ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n) where
  obj X := X.curry
  map f := curryMap f
  map_id := curryMap_id
  map_comp f g := curryMap_comp f g

variable (L : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2)

/-- The spaces of strings of 1-morphisms between objects. -/
abbrev stringRows : SegalGamma × SimplexCategoryᵒᵖ ⥤ NUpleSimplicialSpace.{u} 1 :=
  Functor.uncurry.obj (L ⋙ strictPart ⋙ rowsFunctor 1)

/-- The categories of strings of 1-morphisms between objects. -/
abbrev stringCats : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{u, u} :=
  stringRows L ⋙ hoCatFunctor 0

/-- A multi-index of length two is the list of its entries. -/
def consEta (K : Fin 2 → SimplexCategory) :
    (consFunctor 1).obj (K 0, fun _ => K 1) ⟶ K
  | 0 => 𝟙 (K 0)
  | 1 => 𝟙 (K 1)

theorem consEta_comp {K K' : Fin 2 → SimplexCategory} (θ : K' ⟶ K) :
    consEta K' ≫ θ = (consFunctor 1).map ((θ 0, fun _ => θ 1) :
      ((K' 0, fun _ => K' 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
        (K 0, fun _ => K 1)) ≫ consEta K := by
  funext j
  fin_cases j
  · exact (Category.id_comp (θ 0)).trans (Category.comp_id (θ 0)).symm
  · exact (Category.id_comp (θ 1)).trans (Category.comp_id (θ 1)).symm

variable {L} in
theorem stringRows_map_id (m : SegalGamma) {a b : SimplexCategoryᵒᵖ} (φ : a ⟶ b) :
    (stringRows L).map ((𝟙 m, φ) : (m, a) ⟶ (m, b)) =
      (strictPart.obj (L.obj m)).curry.map φ := by
  refine (congrArg (fun t => NatTrans.app t _ ≫ _)
    ((L ⋙ strictPart ⋙ rowsFunctor 1).map_id m)).trans ?_
  exact Category.id_comp _

variable (η : 𝟭 (NUpleSimplicialSpace.{u} 1) ⟶ hoCatFunctor 0 ⋙ chainNerve)

/-- A simplex of strings in the level at its own list of entries. -/
theorem map_consEta (m : SegalGamma) {K K' : (Fin 2 → SimplexCategory)ᵒᵖ} (θ : K ⟶ K') :
    (strictPart.obj (L.obj m)).map θ ≫ (strictPart.obj (L.obj m)).map (consEta K'.unop).op =
      (strictPart.obj (L.obj m)).map (consEta K.unop).op ≫
        ((stringRows L).obj (m, op (K.unop 0))).map
            (Quiver.Hom.op fun _ => θ.unop 1 : op (fun _ => K.unop 1) ⟶ op fun _ => K'.unop 1) ≫
          ((stringRows L).map ((𝟙 m, (θ.unop 0).op) : (m, op (K.unop 0)) ⟶ (m, op (K'.unop 0)))).app
            (op fun _ => K'.unop 1) := by
  rw [stringRows_map_id]
  let X := strictPart.obj (L.obj m)
  have h (a : (consFunctor 1).obj (K'.unop 0, fun _ => K'.unop 1) ⟶ K.unop)
      (b : (consFunctor 1).obj (K'.unop 0, fun _ => K'.unop 1) ⟶
        (consFunctor 1).obj (K.unop 0, fun _ => K'.unop 1))
      (c : (consFunctor 1).obj (K.unop 0, fun _ => K'.unop 1) ⟶
        (consFunctor 1).obj (K.unop 0, fun _ => K.unop 1))
      (e : a = b ≫ c ≫ consEta K.unop) :
      X.map a.op = X.map (consEta K.unop).op ≫ X.map c.op ≫ X.map b.op := by
    rw [e, op_comp, op_comp, X.map_comp, X.map_comp, Category.assoc]
  refine (X.map_comp _ _).symm.trans (h (consEta K'.unop ≫ θ.unop) _ _ ?_)
  rw [consEta_comp, ← Category.assoc, ← Functor.map_comp]
  exact congrArg (fun t => (consFunctor 1).map t ≫ consEta K.unop)
    (Prod.ext (Category.comp_id (θ.unop 0)).symm
      (funext fun _ => (Category.id_comp (θ.unop 1)).symm))

/-- The map to the space of the categories of strings. -/
def toStringCats : L ⋙ strictPart ⟶ Functor.curry.obj (stringCats L) ⋙ columnNerve where
  app m :=
    { app := fun K => (strictPart.obj (L.obj m)).map (consEta K.unop).op ≫
        (η.app ((stringRows L).obj (m, op (K.unop 0)))).app (op fun _ => K.unop 1)
      naturality := fun {K K'} θ => by
        have h₂ := NatTrans.congr_app (η.naturality ((stringRows L).map
          ((𝟙 m, (θ.unop 0).op) : (m, op (K.unop 0)) ⟶ (m, op (K'.unop 0)))))
            (op fun _ => K'.unop 1)
        have h₃ := (η.app ((stringRows L).obj (m, op (K.unop 0)))).naturality
          (Quiver.Hom.op fun _ => θ.unop 1 : op (fun _ => K.unop 1) ⟶ op fun _ => K'.unop 1)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_consEta L m θ)).trans ?_)
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine congrArg ((strictPart.obj (L.obj m)).map (consEta K.unop).op ≫ ·) ?_
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        exact (coreNerve.{u}.map_comp (X := ((stringCats L).obj (m, op (K.unop 0)), op (K.unop 1)))
          (Y := ((stringCats L).obj (m, op (K.unop 0)), op (K'.unop 1)))
          (Z := ((stringCats L).obj (m, op (K'.unop 0)), op (K'.unop 1)))
          (𝟙 _, (θ.unop 1).op) ((stringCats L).map (𝟙 m, (θ.unop 0).op), 𝟙 _)).symm.trans
            (congrArg coreNerve.{u}.map (Prod.ext (Category.id_comp _) (Category.comp_id _))) }
  naturality m m' f := by
    refine NatTrans.ext (funext fun K => ?_)
    have h₁ : (strictPart.map (L.map f)).app K ≫
        (strictPart.obj (L.obj m')).map (consEta K.unop).op =
          (strictPart.obj (L.obj m)).map (consEta K.unop).op ≫
            ((stringRows L).map ((f, 𝟙 _) : (m, op (K.unop 0)) ⟶ (m', op (K.unop 0)))).app
              (op fun _ => K.unop 1) := by
      refine ((strictPart.map (L.map f)).naturality (consEta K.unop).op).symm.trans
        (congrArg (_ ≫ ·) ?_)
      refine (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_)
      exact (NatTrans.congr_app ((strictPart.obj (L.obj m')).curry.map_id (op (K.unop 0)))
        (op fun _ => K.unop 1)).symm
    have h₂ := NatTrans.congr_app (η.naturality ((stringRows L).map
      ((f, 𝟙 _) : (m, op (K.unop 0)) ⟶ (m', op (K.unop 0))))) (op fun _ => K.unop 1)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg ((strictPart.obj (L.obj m)).map (consEta K.unop).op ≫ ·) h₂

end FurtherProofs.CatC
