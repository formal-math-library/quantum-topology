import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.BarTransports
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.ProductRetraction
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.ProductTensor
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.StrictModel

/-!
# The sheaves on a product as the apex of the cone of its fold

For a product `P` of `A` and `B` over `S` the exterior product exhibits the sheaves on `P` as the
relative tensor product, and it is the restriction of the retraction of the cone of sheaves on the
tuples `(A, S, …, S, B)` with apex `(P)`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.exists_productTensor`
* `FieldTheoryResults.SurfaceTFT.barClassifier`: the map to the two-sided bar construction.
* `FieldTheoryResults.SurfaceTFT.exists_foldRetraction`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory InfinityCat.SemiInertOver
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)
  {A B P : PerfectOver S} {φA : P ⟶ A} {φB : P ⟶ B}

/-- The map of a perfect stack to the base is its structure map. -/
theorem toBasePoint_eq (Y : PerfectOver S) : toBasePoint hS Y = Y.obj.hom :=
  (Category.comp_id _).symm.trans (Over.w ((isTerminalBasePoint hS).from Y).hom)

/-- **Sheaves on a product over the base are the relative tensor product.** -/
theorem exists_productTensor (hprod : IsProductOver φA.hom φB.hom) :
    ∃ Q, IsExteriorProduct (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)))
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P)))
        (qcMonoidalPullback (toBasePoint hS A)) (qcMonoidalPullback (toBasePoint hS B))
        (qcMonoidalPullback ((PerfectOver.forget S).map φA))
        (qcMonoidalPullback ((PerfectOver.forget S).map φB))
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS)))) Q ∧
      IsStableRelativeTensor.{u}
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS))))
        (rightModuleOfFunctor.toAlgebra
          (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
          (qcMonoidalPullback (toBasePoint hS A)))
        (leftModuleOfFunctor.toAlgebra
          (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)))
          (qcMonoidalPullback (toBasePoint hS B))) Q := by
  have hw : φA.hom.left ≫ toBasePoint hS A = φB.hom.left ≫ toBasePoint hS B := by
    rw [toBasePoint_eq, toBasePoint_eq]
    exact (Over.w φA.hom).trans (Over.w φB.hom).symm
  refine exists_isExteriorProduct_isStableRelativeTensor A.property B.property hS hw ?_
  have key : ∀ {a : A.obj.left ⟶ S} {b : B.obj.left ⟶ S}, a = A.obj.hom → b = B.obj.hom →
      ∀ h : φA.hom.left ≫ a = φB.hom.left ≫ b,
        InfinityCat.IsEquivalenceOver P.obj.left.obj.hom (fibreProduct a b).obj.hom
          (fibreProduct.lift φA.hom.left φB.hom.left h).hom.left := by
    rintro a b rfl rfl h
    exact hprod
  exact key (toBasePoint_eq hS A) (toBasePoint_eq hS B) hw

variable (φA φB)

/-- The apex of the small cone of tuples is the constant tuple at one point. -/
theorem smallConeTuples_obj_right :
    (smallConeTuples hS φA φB).obj (Join.right 0) =
      (constantAt P).obj ((DeltaN.cut 1).obj (op (DeltaN.corolla.{u + 1} 1))) := by
  refine (coneTuples_obj_right hS φA φB 0).trans ?_
  rfl


/-- All positions of the bar construction go to the point. -/
theorem foldBarCone_map_edge_right (X : (DeltaN.{u + 2} 1)ᵒᵖ) :
    (foldBarCone.map (Join.edge X (0 : Fin 1))).hom.right = (foldBarToTop X).hom.right := by
  exact congrArg (fun g => g.hom.right) (Category.comp_id (foldBarToTop X))

/-- The map to the apex at the two ends is given by the two maps out of `P`. -/
theorem smallConeTuples_map_endCell (X : (DeltaN.{u + 1} 1)ᵒᵖ) (p : Fin 2)
    (l : Fin ((smallConeTuples hS φA φB).obj (Join.right 0)).index.card)
    (h : ((smallConeTuples hS φA φB).map (toApex (Join.left X))).index (endCell X p) = some l)
    (e₁ : ((smallConeTuples hS φA φB).obj (Join.right 0)).obj l = P)
    (e₂ : (pairTuple A B).obj p = (barSource hS φA φB X).obj (endCell X p)) :
    ((smallConeTuples hS φA φB).map (toApex (Join.left X))).map (endCell X p) l h =
      eqToHom e₁ ≫ (foldMap φA φB).map p (0 : Fin 1) rfl ≫ eqToHom e₂ := by
  let Z := (DeltaN.changeUniverse.{u + 2, u + 1} 1).obj X
  let F := foldBarCone.map (Join.edge Z (0 : Fin 1))
  have hm : (ComposableArrows.mk₁ (foldMap φA φB)).map F.hom.left = foldMap φA φB :=
    (congrArg (ComposableArrows.mk₁ (foldMap φA φB)).map
      (Subsingleton.elim F.hom.left (homOfLE (Fin.zero_le (1 : Fin 2))))).trans rfl
  have hl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst hl
  refine (insertMapEntry_eq (isTerminalBasePoint hS)
    ((ComposableArrows.mk₁ (foldMap φA φB)).map F.hom.left)
    (s := foldArrow φA φB (foldBarCone.obj (Join.left Z)))
    (s' := foldArrow φA φB (foldBarCone.obj (Join.right (0 : Fin 1))))
    ((foldBarCone.obj (Join.left Z)).property.eqToHom_comp _)
    ((foldBarCone.obj (Join.right (0 : Fin 1))).property.eqToHom_comp _)
    F.hom.right (foldArrow_naturality φA φB F) (i := p) (i' := (0 : Fin 1))
    (j := endCell X p) (j' := (0 : Fin 1)) (DeltaN.cutArrow_bar_hom _ p)
    ((congrArg (fun m : pairTuple A B ⟶ singleTuple P => m.index p) hm :).trans rfl) rfl h).trans ?_
  have key : ∀ m : pairTuple A B ⟶ singleTuple P, m = foldMap φA φB →
      ∀ hp : m.index p = some (0 : Fin 1),
        m.map p (0 : Fin 1) hp = (foldMap φA φB).map p (0 : Fin 1) rfl := by
    rintro m rfl hp
    rfl
  exact congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) (key _ hm _)

/-- **Tensoring all entries at `P` is the map of tuples to the apex.** -/
theorem mP_tensorAll (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    mP hS φA φB X ≫ (constantAt P).map ((DeltaN.cut 1).map (tensorAll.app X)) =
      (smallConeTuples hS φA φB).map (toApex (Join.left X)) ≫
        eqToHom (smallConeTuples_obj_right hS φA φB) := by
  have key : ∀ (u v : Option (Fin ((constantAt P).obj
      ((DeltaN.cut 1).obj (op (DeltaN.corolla.{u + 1} 1)))).index.card)),
      u ≠ none → v ≠ none → u = v := fun u v hu hv => by
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 hu
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 hv
    have : Subsingleton (Fin ((constantAt P).obj
        ((DeltaN.cut 1).obj (op (DeltaN.corolla.{u + 1} 1)))).index.card) :=
      inferInstanceAs (Subsingleton (Fin 1))
    exact congrArg some (Subsingleton.elim a b)
  have ends : ∀ (p : Fin 2) (φ : P ⟶ (pairTuple A B).obj p) {e : (pairTuple A B).obj p =
        (barSource hS φA φB X).obj (endCell X p)},
      (∀ l (hl : bothCells X (endCell X p) = some l),
        (mP hS φA φB X).map (endCell X p) l hl = φ ≫ eqToHom e) →
      (foldMap φA φB).map p (0 : Fin 1) rfl = φ →
      ∀ j (hf : (mP hS φA φB X ≫ (constantAt P).map
          ((DeltaN.cut 1).map (tensorAll.app X))).index (endCell X p) = some j)
        (hg : ((smallConeTuples hS φA φB).map (toApex (Join.left X)) ≫
          eqToHom (smallConeTuples_obj_right hS φA φB)).index (endCell X p) = some j),
        (mP hS φA φB X ≫ (constantAt P).map
            ((DeltaN.cut 1).map (tensorAll.app X))).map (endCell X p) j hf =
          ((smallConeTuples hS φA φB).map (toApex (Join.left X)) ≫
            eqToHom (smallConeTuples_obj_right hS φA φB)).map (endCell X p) j hg := by
    intro p φ e hP hφ j hf hg
    obtain ⟨l, hl, hl'⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨l₂, hl₂, hl₂'⟩ := Option.bind_eq_some_iff.1
      (show (((smallConeTuples hS φA φB).map (toApex (Join.left X))).index (endCell X p)).bind
        (eqToHom (smallConeTuples_obj_right hS φA φB)).index = some j from hg)
    refine ((Hom.comp_map (mP hS φA φB X) _ hl hl' hf).trans
      ((Category.id_comp _).trans (hP l hl))).trans ?_
    refine Eq.trans ?_ (Hom.comp_map _ _ hl₂ hl₂' hg).symm
    have h₀ : ∀ {T T' : PointedTuple (PerfectOver S)} (h : T = T') {Z : PerfectOver S}
        (x : Fin T.index.card) (y : Fin T'.index.card) (hxy : (eqToHom h).index x = some y)
        (g : T.obj x ⟶ Z), ∃ h' : T'.obj y = T.obj x,
          (eqToHom h).map x y hxy ≫ g = eqToHom h' ≫ g := by
      rintro T _ rfl Z x y hxy g
      obtain rfl : x = y := Option.some.inj hxy
      exact ⟨rfl, rfl⟩
    obtain ⟨h', e'⟩ := h₀ (smallConeTuples_obj_right hS φA φB) l₂ j hl₂'
      (((smallConeTuples hS φA φB).map (toApex (Join.left X))).map (endCell X p) l₂ hl₂)
    refine Eq.trans ?_ e'.symm
    refine Eq.trans ?_ (congrArg (eqToHom h' ≫ ·)
      (smallConeTuples_map_endCell hS φA φB X p l₂ hl₂ h'.symm e)).symm
    have cancel : ∀ {a b c : PerfectOver S} (h : a = b) (h' : b = a) (g : a ⟶ c),
        g = eqToHom h ≫ eqToHom h' ≫ g := by
      rintro a _ c rfl _ g
      simp
    rw [hφ]
    exact cancel h' h'.symm (φ ≫ eqToHom e)
  refine barSource_hom_ext hS φA φB ?_ (fun j hf hg => ?_) fun j hf hg => ?_
  · funext i
    refine key _ _ ?_ ?_
    · obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv (DeltaN.barTarget X.unop)).surjective i
      intro h
      refine Option.some_ne_none
        (DeltaN.cellEquiv (DeltaN.corolla.{u + 1} 1).shape fun _ => (0 : Fin 1))
        (Eq.trans (Eq.symm ?_) h)
      refine (congrFun ((DeltaN.cut.{u + 1} 1).map_comp _ _).symm _).trans ?_
      refine (DeltaN.cut_map_eq_some_iff (DeltaN.outerInterval.app X.unop ≫ barIncl X.unop) c
        fun _ => (0 : Fin 1)).2 fun l => ?_
      obtain rfl := Subsingleton.elim l 0
      exact ⟨Fin.zero_le _, Fin.le_last _⟩
    · have h₀ : ∀ {T T' : PointedTuple (PerfectOver S)} (e : T = T')
          (v : Option (Fin T.index.card)),
          v ≠ none → v.bind (eqToHom e).index ≠ none := by
        rintro T _ rfl v hv
        obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 hv
        exact Option.some_ne_none a
      refine h₀ (smallConeTuples_obj_right hS φA φB)
        (((smallConeTuples hS φA φB).map (toApex (Join.left X))).index i) ?_
      refine ne_of_eq_of_ne (congrFun (foldBarCone_map_edge_right
        ((DeltaN.changeUniverse.{u + 2, u + 1} 1).obj X)) i) ?_
      exact Option.some_ne_none _
  · exact ends 0 φA (barHom_map_zero hS φA φB _ (fun _ => φA) (fun _ => φB)) rfl j hf hg
  · exact ends 1 φB (barHom_map_one hS φA φB _ (fun _ => φA) (fun _ => φB)) rfl j hf hg

section Tuples

variable (K : Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⥤ PointedTuple (PerfectOver S))
  {Z : SSet.{u + 1}}

/-- The sheaves on a cone of tuples. -/
abbrev tuplesValues : Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⥤ CatObj.{u + 1} :=
  K ⋙ SpanDescent.catObjFunctor (sheaves S) quasicategory_sheaves

/-- An action of the sheaves on the tuples below the apex, on the values of their diagram. -/
abbrev valuesAction
    (τ : ∀ X, (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ⊗ nerve (Under X) ⟶ Z)
    (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    ((Join.inclLeft _ (Fin 1) ⋙ tuplesValues K).obj X).carrier ⊗ nerve (Under X) ⟶ Z :=
  τ X

variable {K}

/-- A natural action is natural on the values. -/
theorem valuesAction_map
    {τ : ∀ X, (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ⊗ nerve (Under X) ⟶ Z}
    (hτ : ∀ {X Y : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ Y),
      (sheaves S).map ((Join.inclLeft _ (Fin 1) ⋙ K).map f) ▷ _ ≫ τ Y =
        (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ◁ nerveMap (Under.map f) ≫ τ X)
    {X Y : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ Y) :
    (show ((Join.inclLeft _ (Fin 1) ⋙ tuplesValues K).obj X).carrier ⟶
        ((Join.inclLeft _ (Fin 1) ⋙ tuplesValues K).obj Y).carrier from
        (Join.inclLeft _ (Fin 1) ⋙ tuplesValues K).map f) ▷ nerve (Under Y) ≫
        valuesAction K τ Y =
      ((Join.inclLeft _ (Fin 1) ⋙ tuplesValues K).obj X).carrier ◁ nerveMap (Under.map f) ≫
        valuesAction K τ X :=
  hτ f

/-- The transports of a natural action on the strict diagram of the values. -/
abbrev valuesTransports {q : Z ⟶ (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1})}
    {τ : ∀ X, (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ⊗ nerve (Under X) ⟶ Z}
    (hτq : ∀ X, τ X ≫ q = snd _ _ ≫ nerveMap (Under.forget X))
    (hτ : ∀ {X Y : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ Y),
      (sheaves S).map ((Join.inclLeft _ (Fin 1) ⋙ K).map f) ▷ _ ≫ τ Y =
        (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ◁ nerveMap (Under.map f) ≫ τ X) :
    DiagramTransports (strictDiagram (Join.inclLeft _ (Fin 1) ⋙ tuplesValues K)) q :=
  strictTransports (valuesAction K τ) hτq fun h => valuesAction_map hτ h

/-- The value of the transports at an object is the action at its identity. -/
theorem vertexMap_valuesTransports {q : Z ⟶ (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1})}
    {τ : ∀ X, (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ⊗ nerve (Under X) ⟶ Z}
    (hτq : ∀ X, τ X ≫ q = snd _ _ ≫ nerveMap (Under.forget X))
    (hτ : ∀ {X Y : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ Y),
      (sheaves S).map ((Join.inclLeft _ (Fin 1) ⋙ K).map f) ▷ _ ≫ τ Y =
        (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ◁ nerveMap (Under.map f) ≫ τ X)
    (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (valuesTransports hτq hτ).vertexMap
        (nerveEquiv.symm X : (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1}) _⦋0⦌) =
      lift (𝟙 ((sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X)))
        (SSet.const (nerveEquiv.symm (Under.mk (𝟙 X)))) ≫ τ X :=
  vertexMap_strictTransports (valuesAction K τ) hτq (fun h => valuesAction_map hτ h) X

variable {T : SSet.{u + 1}} {p : T ⟶ NDelta.{u + 1} 1}
  {f : T ⟶ associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj A))}
  {g : T ⟶ associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj B))}
  (hK : K.obj (Join.right 0) = (constantAt P).obj ((DeltaN.cut 1).obj (op (DeltaN.corolla 1))))
  {τ : ∀ X, (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ⊗ nerve (Under X) ⟶
    functorBar (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
      (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))) f g}
  {q : functorBar (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
      (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))) f g ⟶
    (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1})}
  (hτq : ∀ X, τ X ≫ q = snd _ _ ≫ nerveMap (Under.forget X))
  (hτ : ∀ {X Y : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ Y),
    (sheaves S).map ((Join.inclLeft _ (Fin 1) ⋙ K).map f) ▷ _ ≫ τ Y =
      (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ◁ nerveMap (Under.map f) ≫ τ X)
  {rA : ∀ X, (Join.inclLeft _ (Fin 1) ⋙ K).obj X ⟶
    (constantAt A).obj ((DeltaN.cut 1).obj (DeltaN.addMarkedFirst.op.obj X))}
  {rB : ∀ X, (Join.inclLeft _ (Fin 1) ⋙ K).obj X ⟶
    (constantAt B).obj ((DeltaN.cut 1).obj (DeltaN.addMarked.op.obj X))}
  {rP : ∀ X, (Join.inclLeft _ (Fin 1) ⋙ K).obj X ⟶ (constantAt P).obj
    ((DeltaN.cut 1).obj ((DeltaN.addMarkedFirst.{u + 1} ⋙ DeltaN.addMarked).op.obj X))}
  (hτA : ∀ X, τ X ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.arrow _ f =
    (sheaves S).map (rA X) ▷ _ ≫ rightEdge A X)
  (hτB : ∀ X, τ X ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.arrow _ g =
    (sheaves S).map (rB X) ▷ _ ≫ leftEdge B X)
  (hA : ∀ X, rA X ≫ constantPullback φA _ = rP X ≫ (constantAt P).map ((DeltaN.cut 1).map
    (forgetLast.app (DeltaN.addMarkedFirst.op.obj X))))
  (hB : ∀ X, rB X ≫ constantPullback φB _ = rP X ≫ (constantAt P).map ((DeltaN.cut 1).map
    (DeltaN.addMarked.op.map (forgetFirst.app X))))
  (hP : ∀ {X Y : (DeltaN.{u + 1} 1)ᵒᵖ} (h : X ⟶ Y),
    (Join.inclLeft _ (Fin 1) ⋙ K).map h ≫ rP Y = rP X ≫ (constantAt P).map ((DeltaN.cut 1).map
      ((DeltaN.addMarkedFirst.{u + 1} ⋙ DeltaN.addMarked).op.map h)))
  (hPtop : ∀ X, rP X ≫ (constantAt P).map ((DeltaN.cut 1).map (tensorAll.app X)) =
    K.map (toApex (Join.left X)) ≫ eqToHom hK)

include hK hτA hτB hA hB hP hPtop in
/-- **The retraction of the sheaves on a cone of tuples restricts to the exterior product.** -/
theorem exists_tuplesRetraction [InnerFibration q]
    {Q : functorBar (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))) f g ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P))) :
        SSet.{u + 1})}
    (hQ : IsExteriorProduct _ _ (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P))) f g
      (qcMonoidalPullback ((PerfectOver.forget S).map φA))
      (qcMonoidalPullback ((PerfectOver.forget S).map φB)) p Q) :
    ∃ R : catElements (strictDiagram (tuplesValues K)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P))) :
          SSet.{u + 1}),
      InvertsTransport (strictDiagram (tuplesValues K)) R ∧
      InfinityCat.IsEquivalence (catElements.inclusion (strictDiagram (tuplesValues K))
        apexVertex.{u + 1} ≫ R) ∧
      AreNaturallyEquivalent
        (strictBarPull (tuplesValues K) ≫ R)
        ((valuesTransports hτq hτ).toFibration ≫ Q) := by
  let e : ((tuplesValues K).obj (Join.right 0)).carrier ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P))) :
        SSet.{u + 1}) :=
    (sheaves S).map (eqToHom hK) ≫ underlyingValue P
  have he : InfinityCat.IsEquivalence e := by
    have := quasicategory_sheaves (S := S) (K.obj (Join.right 0))
    let m := (sheaves S).map (eqToHom hK)
    have : IsIso m := inferInstanceAs (IsIso ((sheaves S).map (eqToIso hK).hom))
    exact (isEquivalence_of_isIso m).comp (isEquivalence_underlyingValue P)
  refine exists_productRetraction (tuplesValues K) (e := e) he (τ := valuesAction K τ) hτq
    (fun h => valuesAction_map hτ h)
    (rA := fun X => (sheaves S).map (rA X)) (rB := fun X => (sheaves S).map (rB X))
    (rP := fun X => (sheaves S).map (rP X)) hτA hτB
    (fun X => ?_) (fun X => ?_) (fun {X Y} h => ?_) (fun X => ?_) hQ
  · exact ((sheaves S).map_comp _ _).symm.trans
      ((congrArg (sheaves S).map (hA X)).trans ((sheaves S).map_comp _ _))
  · exact ((sheaves S).map_comp _ _).symm.trans
      ((congrArg (sheaves S).map (hB X)).trans ((sheaves S).map_comp _ _))
  · exact ((sheaves S).map_comp _ _).symm.trans
      ((congrArg (sheaves S).map (hP h)).trans ((sheaves S).map_comp _ _))
  · refine ((congrArg (· ≫ underlyingValue P) (((sheaves S).map_comp _ _).symm.trans
      ((congrArg (sheaves S).map (hPtop X)).trans ((sheaves S).map_comp _ _)))).trans ?_)
    exact Category.assoc _ _ _

end Tuples

/-- The projection of the bar construction of the pullbacks from the base. -/
abbrev barBase : functorBar (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
      (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)))
      (qcMonoidalPullback (toBasePoint hS A)) (qcMonoidalPullback (toBasePoint hS B)) ⟶
    (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1}) :=
  barToBase (associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS))))
      (rightModuleOfFunctor.toAlgebra
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
        (qcMonoidalPullback (toBasePoint hS A)))
      (leftModuleOfFunctor.toAlgebra
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)))
        (qcMonoidalPullback (toBasePoint hS B)))

/-- The transports of the bar construction of the pullbacks. -/
def barValueTransports :
    DiagramTransports (strictDiagram (Join.inclLeft _ (Fin 1) ⋙
      tuplesValues (smallConeTuples hS φA φB))) (barBase hS (A := A) (B := B)) :=
  valuesTransports (K := smallConeTuples hS φA φB) (τ := barAction hS φA φB)
    (barAction_proj hS φA φB) (fun f => barAction_map hS φA φB f)

/-- The projection of the bar construction is a coCartesian fibration. -/
theorem isCoCartesianFibration_barBase : IsCoCartesianFibration
    (barBase hS (A := A) (B := B)) :=
  functorBar.isCoCartesianFibration_barToBase
    (isDeltaMonoidal_qc ((PerfectOver.forget S).obj (basePoint hS))).isCoCartesianFibration
    (isDeltaMonoidal_qc ((PerfectOver.forget S).obj A)).isCoCartesianFibration
    (isDeltaMonoidal_qc ((PerfectOver.forget S).obj B)).isCoCartesianFibration
    (isMonoidalFunctor_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
      (toBasePoint hS A))
    (isMonoidalFunctor_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
      (toBasePoint hS B))

/-- The map from the sheaves on the tuples to the bar construction of the pullbacks. -/
def barClassifier : catElements (strictDiagram (barValues hS φA φB)) ⟶
    functorBar (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
      (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)))
      (qcMonoidalPullback (toBasePoint hS A)) (qcMonoidalPullback (toBasePoint hS B)) :=
  have := (isCoCartesianFibration_barBase hS (A := A) (B := B)).1
  (barValueTransports hS φA φB).toFibration

/-- **The retraction of the cone of sheaves is the exterior product.** -/
theorem exists_foldRetraction
    {Q : functorBar (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)))
        (qcMonoidalPullback (toBasePoint hS A)) (qcMonoidalPullback (toBasePoint hS B)) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P))) :
        SSet.{u + 1})}
    (hQ : IsExteriorProduct (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)))
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P)))
        (qcMonoidalPullback (toBasePoint hS A)) (qcMonoidalPullback (toBasePoint hS B))
        (qcMonoidalPullback ((PerfectOver.forget S).map φA))
        (qcMonoidalPullback ((PerfectOver.forget S).map φB))
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS)))) Q) :
    ∃ R : catElements (strictDiagram (coneValues hS φA φB)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P))) :
          SSet.{u + 1}),
      InvertsTransport (strictDiagram (coneValues hS φA φB)) R ∧
      InfinityCat.IsEquivalence
        (catElements.inclusion (strictDiagram (coneValues hS φA φB)) apexVertex.{u + 1} ≫ R) ∧
      AreNaturallyEquivalent (strictBarPull (coneValues hS φA φB) ≫ R)
        (barClassifier hS φA φB ≫ Q) := by
  have := (isCoCartesianFibration_barBase hS (A := A) (B := B)).1
  have hC : barClassifier hS φA φB = (valuesTransports (K := smallConeTuples hS φA φB)
      (τ := barAction hS φA φB) (barAction_proj hS φA φB)
      (fun f => barAction_map hS φA φB f)).toFibration := rfl
  obtain ⟨R, h₁, h₂, h₃⟩ := exists_tuplesRetraction (φA := φA) (φB := φB)
    (K := smallConeTuples hS φA φB)
    (τ := barAction hS φA φB) (hK := smallConeTuples_obj_right hS φA φB)
    (hτq := barAction_proj hS φA φB) (hτ := fun f => barAction_map hS φA φB f)
    (hτA := barAction_fst_arrow hS φA φB) (hτB := barAction_snd_arrow hS φA φB)
    (hA := fun X => (mP_forgetLast hS φA φB X).symm)
    (hB := fun X => (mP_forgetFirst hS φA φB X).symm) (hP := fun f => mP_naturality hS φA φB f)
    (hPtop := fun X => mP_tensorAll hS φA φB X) hQ
  rw [hC]
  refine ⟨R, ?_, ?_, ?_⟩
  · exact h₁
  · exact h₂
  · exact h₃

end FieldTheoryResults.SurfaceTFT
