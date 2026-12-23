/-
The part of a fold Segal space with a discrete space of objects.
-/
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringCats
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.VertexPowerSegal
import Canon.TangleGeneral.Values.Proofs.Seam.Vertices

/-!
# The part with a discrete space of objects is a fold Segal space

Where the ends of the simplices form Kan fibrations, the part of a fold Segal space with a discrete
space of objects is levelwise the homotopy fibre product of the space and of the families of its
objects. So it is a fold Segal space, Dwyer–Kan equivalent to the given one.

## Main results

* `FurtherProofs.CatC.isNFoldSegal_strictPart`
* `FurtherProofs.CatC.isDwyerKanEquivalence_strictPartι`
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  HomotopicalAlgebra SSet.modelCategoryQuillen MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace FurtherProofs.CatC

variable {n : ℕ}

section Powers

variable {Z : NUpleSimplicialSpace.{u} n}

/-- The powers of the levels of a fold Segal space by the vertices of a simplex form one. -/
theorem isNFoldSegal_comp_vertexPower (hZ : IsNFoldSegal Z) (kZ : ∀ k, SSet.KanComplex (Z.obj k))
    (a : SimplexCategoryᵒᵖ) : IsNFoldSegal (Z ⋙ vertexPower.obj a) :=
  ⟨fun i k => isSegalSpace_comp_vertexPower_obj (hZ.1 i k) a, fun i k l =>
    @IsWeakEquivalence.vertexPower_map _ _ a (kZ _) (kZ _) _ (hZ.2 i k l)⟩

/-- The powers of an essentially constant fold Segal space by the vertices of all simplices form a
fold Segal space with one more direction. -/
theorem isNFoldSegal_vertexPowers (hZ : IsNFoldSegal Z) (kZ : ∀ k, SSet.KanComplex (Z.obj k))
    (cZ : IsEssentiallyConstant Z) : IsNFoldSegal ((joinFirst n).obj ((vertexPowers n).obj Z)) :=
  isNFoldSegal_joinFirst _
    (fun κ => @isSegalSpace_vertexPower_flip_obj (Z.obj (op κ)) (kZ _))
    (fun a => isNFoldSegal_comp_vertexPower hZ kZ (op a))
    fun k => @IsWeakEquivalence.vertexPower_map _ _ (op ⦋0⦌) (kZ _) (kZ _) _ (cZ k)

end Powers

variable (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The constant simplices on the objects. -/
def objectsMap : (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (discrete.obj X.Obj) ⟶
    X.curry.obj (op ⦋0⦌) where
  app k := { app := fun l => ↾fun x => constSimplex X _ l x
             naturality := fun l l' φ => by
              ext x
              exact (constSimplex_map X _ φ x).symm }
  naturality k k' θ := by
    ext l x
    exact (map_constSimplex X _ l x).symm

/-- The vertices of the simplices in the first direction. -/
def verticesMap : X ⟶ (joinFirst n).obj ((vertexPowers n).obj (X.curry.obj (op ⦋0⦌))) where
  app K := vertexLift X K
  naturality K K' θ := by
    refine vertexPower.hom_ext fun v => ?_
    have h := congrArg (fun t => X.map (Quiver.Hom.op t)) (vertexIncl_comp θ.unop v)
    simp only [op_comp, X.map_comp] at h
    exact h

/-- The constant simplex of an object in the level of objects is the object. -/
theorem constSimplex_zero {Y : NUpleSimplicialSpace.{u} n} (x : Y.Obj) :
    constSimplex Y (op (zeroIndex n)) (op ⦋0⦌) x = x := by
  have h₁ : toZero (zeroIndex n) = 𝟙 _ := hom_zeroIndex_ext _ _
  have h₂ : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id (op (zeroIndex n))) (op ⦋0⦌))
    x
  have h₄ := ConcreteCategory.congr_hom ((Y.obj (op (zeroIndex n))).map_id (op ⦋0⦌)) x
  simp only [constSimplex, h₁, h₂, op_id]
  exact (congrArg _ h₄).trans h₃

/-- An object is known by its constant simplices. -/
theorem constSimplex_injective {Y : NUpleSimplicialSpace.{u} n}
    (K : (Fin n → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    Function.Injective (constSimplex Y K l) := fun x y h => by
  let θ : K ⟶ op (zeroIndex n) := Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (K.unop i) 0
  have key (x : Y.Obj) : (Y.obj _).map (SimplexCategory.const ⦋0⦌ l.unop 0).op
      ((Y.map θ).app l (constSimplex Y K l x)) = x := by
    rw [map_constSimplex, constSimplex_map]
    exact constSimplex_zero x
  rw [← key x, h, key y]

/-- A map of diagrams whose simplices lie in the image of an injective one factors through it. -/
theorem exists_comp_eq_of_injective {J : Type*} [Category J] {P V W : J ⥤ SSet.{u}} {g : W ⟶ V}
    (hg : ∀ j l, Function.Injective ((g.app j).app l)) {φ : P ⟶ V}
    (h : ∀ j l (s : (P.obj j).obj l), ∃ t, (g.app j).app l t = (φ.app j).app l s) :
    ∃ ψ : P ⟶ W, ψ ≫ g = φ := by
  choose t ht using h
  refine ⟨{ app := fun j => { app := fun l => ↾t j l, naturality := fun l l' θ => ?_ }
            naturality := fun j j' θ => ?_ }, ?_⟩
  · ext s
    refine hg j l' ((ht _ _ _).trans ?_)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom ((g.app j).naturality θ) _).symm
    exact (ConcreteCategory.congr_hom ((φ.app j).naturality θ) s).trans
      (congrArg ((V.obj j).map θ) (ht j l s).symm)
  · ext l s
    refine hg j' l ((ht _ _ _).trans ?_)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality θ) l) _).symm
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality θ) l) s).trans
      (congrArg ((V.map θ).app l) (ht j l s).symm)
  · ext j l s
    exact ht j l s

/-- The families of objects, as families of constant simplices. -/
abbrev familiesMap : (joinFirst n).obj ((vertexPowers n).obj ((Functor.const _).obj
    (discrete.obj X.Obj))) ⟶ (joinFirst n).obj ((vertexPowers n).obj (X.curry.obj (op ⦋0⦌))) :=
  (joinFirst n).map ((vertexPowers n).map (objectsMap X))

/-- A family of objects is known by its constant simplices. -/
theorem familiesMap_injective (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    Function.Injective (((familiesMap X).app K).app l) := fun _ _ h =>
  funext fun v => constSimplex_injective _ l (congrFun h v)

/-- The vertices of the simplices of the part with a discrete space of objects are objects. -/
theorem exists_marks : ∃ ψ, ψ ≫ familiesMap X = strictPartι.app X ≫ verticesMap X :=
  exists_comp_eq_of_injective (familiesMap_injective X) fun K l s => by
    choose x hx using s.2
    exact ⟨x, funext fun v => (hx v).symm⟩

variable {X}

/-- The part with a discrete space of objects is a pull-back at every level. -/
theorem isPullback_strictPart {ψ} (h : ψ ≫ familiesMap X = strictPartι.app X ≫ verticesMap X)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsPullback ((strictPartι.app X).app K) (ψ.app K) (vertexLift X K) ((familiesMap X).app K) := by
  refine isPullback_of_forall_app (NatTrans.congr_app h K).symm (fun l s t e _ => Subtype.ext e)
    fun l s t e => ⟨⟨s, fun v => ⟨t v, congrFun e v⟩⟩, rfl, familiesMap_injective X K l ?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h K) l) _).trans e

variable (hf : HasVertexFibrations X)

include hf

/-- The levels of the part with a discrete space of objects are Kan complexes. -/
theorem kanComplex_strictPart (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((strictPart.obj X).obj K) := by
  obtain ⟨ψ, h⟩ := exists_marks X
  have := hf K
  have : Fibration (ψ.app K) := fibration_of_isPullback (isPullback_strictPart h K)
  have := discrete_kanComplex X.Obj
  have : SSet.KanComplex (((joinFirst n).obj ((vertexPowers n).obj ((Functor.const _).obj
    (discrete.obj X.Obj)))).obj K) := kanComplex_vertexPower _ (discrete.obj X.Obj)
  exact isFibrant_of_fibration (ψ.app K)

/-- The part with a discrete space of objects is a homotopy fibre product at every level. -/
theorem exists_strictPart_toHoPullback :
    ∃ κ : strictPart.obj X ⟶ hoPullbackFunctor (verticesMap X) (familiesMap X),
      ∀ K, IsWeakEquivalence (κ.app K) := by
  obtain ⟨ψ, h⟩ := exists_marks X
  refine ⟨hoPullbackFunctor.lift h.symm, fun K => ?_⟩
  have := hf K
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_strictPart h K)

/-- The part of a fold Segal space with a discrete space of objects is a fold Segal space. -/
theorem isNFoldSegal_strictPart (hX : IsNFoldSegal X) : IsNFoldSegal (strictPart.obj X) := by
  obtain ⟨κ, hκ⟩ := exists_strictPart_toHoPullback hf
  have kX := hX.kanComplex_level
  have kD := discrete_kanComplex X.Obj
  have hQ := isNFoldSegal_hoPullbackFunctor (verticesMap X) (familiesMap X) hX
    (isNFoldSegal_vertexPowers (hX.curry_obj ⦋0⦌) (fun _ => kX _)
      hX.isEssentiallyConstant_curry_zero)
    (isNFoldSegal_vertexPowers (isNFoldSegal_const n _) (fun _ => kD)
      fun _ => isWeakEquivalence_id _)
  exact (isNFoldSegal_iff_of_levelwise κ (kanComplex_strictPart hf) hQ.kanComplex_level hκ).2 hQ

omit hf in
/-- The homotopy fibres of the base change of a Kan fibration are those of the fibration. -/
theorem isWeakEquivalence_hoPullback_map_of_fibration {P E A B T : SSet.{u}} {a : P ⟶ E}
    {p : P ⟶ A} {q : E ⟶ B} {b : A ⟶ B} [Fibration q] (sq : IsPullback a p q b) (t : T ⟶ A)
    {t' : T ⟶ B} (ht : t ≫ b = 𝟙 T ≫ t') :
    IsWeakEquivalence (hoPullback.map a (𝟙 T) b sq.w.symm ht) := by
  have : Fibration p := fibration_of_isPullback sq
  obtain rfl : t' = t ≫ b := by rw [ht, Category.id_comp]
  have s := IsPullback.of_hasPullback p t
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_of_fibration_fst s) ?_
  have h := isWeakEquivalence_hoPullback_lift_of_fibration_fst (s.paste_horiz sq)
  rw [hoPullback.lift_map]
  convert h using 1
  exact hoPullback.lift_congr _ rfl (Category.comp_id _)

omit hf in
/-- A vertex in the first direction as a degenerate map. -/
theorem vertexIncl_cons (a : SimplexCategory) (k : Fin n → SimplexCategory) (v : Fin (a.len + 1)) :
    vertexIncl ((consFunctor n).obj (a, k)) v =
      (consFunctor n).map ((SimplexCategory.const ⦋0⦌ a v, 𝟙 k) : ((⦋0⦌, k) : _ × _) ⟶ (a, k)) :=
  funext fun j => Fin.cases rfl (fun _ => rfl) j

omit hf in
/-- The vertices of an edge are the values of the two vertex maps. -/
theorem map_vertexIncl_cons (a : SimplexCategory) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (v : Fin (a.len + 1)) : X.map (vertexIncl ((consFunctor n).obj (a, k.unop)) v).op =
      (X.curry.map (SimplexCategory.const ⦋0⦌ a v).op).app k :=
  congrArg (fun t => X.map (Quiver.Hom.op t)) (vertexIncl_cons a k.unop v)

omit hf in
/-- The two ends of an edge are its vertices. -/
theorem lift_vertices_app (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k =
        vertexLift X (op ((consFunctor n).obj (⦋1⦌, k.unop))) ≫
          (TangleGeneral.Values.pairIso ((X.curry.obj (op ⦋0⦌)).obj k)).inv :=
  CartesianMonoidalCategory.hom_ext _ _ (map_vertexIncl_cons ⦋1⦌ k (0 : Fin 2)).symm
    (map_vertexIncl_cons ⦋1⦌ k (1 : Fin 2)).symm

/-- The ends of the edges form a Kan fibration. -/
theorem fibration_edgeEnds (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Fibration ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k) := by
  have key {A B C : SSet.{u}} (f : A ⟶ B) (e : C ≅ B) (_ : Fibration f) :
      Fibration (f ≫ e.inv) := inferInstance
  exact lift_vertices_app k ▸ key _ (TangleGeneral.Values.pairIso _) (hf _)

omit hf in
/-- The simplices between objects of length zero are the objects. -/
theorem exists_eq_constSimplex {k : (Fin n → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y : (((strictPart.obj X).curry.obj (op ⦋0⦌)).obj k).obj l) :
    ∃ x : X.Obj, y.1 = constSimplex X _ l x := by
  obtain ⟨x, hx⟩ := y.2 (0 : Fin 1)
  have h₁ : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  have h₂ := map_vertexIncl_cons (X := X) ⦋0⦌ k 0
  rw [h₁, op_id, X.curry.map_id] at h₂
  exact ⟨x, (congrArg (fun t => t.app l y.1) h₂).symm.trans hx⟩

omit hf in
/-- The edges between objects are the edges whose ends are objects. -/
theorem isPullback_edgeEnds (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsPullback (((curryMap (strictPartι.app X)).app (op ⦋1⦌)).app k)
      ((lift ((strictPart.obj X).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((strictPart.obj X).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k)
      ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k)
      (((curryMap (strictPartι.app X)).app (op ⦋0⦌) ⊗ₘ
        (curryMap (strictPartι.app X)).app (op ⦋0⦌)).app k) := by
  refine isPullback_of_forall_app rfl (fun l s t e _ => Subtype.ext e) fun l s t e => ?_
  have e₀ := congrArg Prod.fst e
  have e₁ := congrArg Prod.snd e
  refine ⟨⟨s, (Fin.forall_fin_two).2 ⟨?_, ?_⟩⟩, rfl, Prod.ext (Subtype.ext e₀) (Subtype.ext e₁)⟩
  · obtain ⟨x, hx⟩ := exists_eq_constSimplex t.1
    exact ⟨x, (congrArg (fun f => f.app l s) (map_vertexIncl_cons ⦋1⦌ k (0 : Fin 2))).trans
      (e₀.trans hx)⟩
  · obtain ⟨x, hx⟩ := exists_eq_constSimplex t.2
    exact ⟨x, (congrArg (fun f => f.app l s) (map_vertexIncl_cons ⦋1⦌ k (1 : Fin 2))).trans
      (e₁.trans hx)⟩

/-- The part of a fold Segal space with a discrete space of objects is equivalent to it. -/
theorem isDwyerKanEquivalence_strictPartι (hX : IsNFoldSegal X) :
    IsDwyerKanEquivalence (strictPartι.app X) := by
  refine ⟨fun y => ⟨⟨y, fun v => ⟨y, ?_⟩⟩, IsEquivalentObj.refl X y⟩, fun x x' =>
    isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      (kanComplex_homSpace_obj (kanComplex_strictPart hf) _ _)
      (kanComplex_homSpace_obj hX.kanComplex_level _ _) fun k => ?_⟩
  · have h := map_constSimplex X (vertexIncl (zeroIndex (n + 1)) v).op (op ⦋0⦌) y
    rwa [constSimplex_zero] at h
  · have := fibration_edgeEnds hf k
    dsimp only [homSpaceMap, hoPullbackFunctor.map]
    exact @isWeakEquivalence_hoPullback_map_of_fibration _ _ _ _ _ _ _ _ _ this
      (isPullback_edgeEnds k) _ _ _

end FurtherProofs.CatC
