import Canon.CobordismSingularities.Proofs.Looping.Suspension

/-!
# The strict looping of a diagram

The suspension has a right adjoint: the strict looping, at an index the arrows in the first
direction with both ends strictly at the unit.  It maps fibrant diagrams to fibrant ones, and
mapping spaces out of a suspension are mapping spaces into the strict looping.

## Main definitions

* `CobordismSingularities.Looping.loopStrict d`: the strict looping.
* `CobordismSingularities.Looping.suspAdjunction d`: the adjunction.
* `CobordismSingularities.Looping.suspMapSpaceIso A M`: the identification of mapping spaces.

## Main results

* `CobordismSingularities.Looping.isInjectivelyFibrant_loopStrict`
* `CobordismSingularities.Looping.precomp_suspMapSpaceIso`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat CobordismLow

noncomputable section

namespace CobordismSingularities.Looping

variable {d : ℕ}

/-! ### Extending by a head -/

/-- The morphism which extends the identity of the tail by a head. -/
def headArrow {X : Local.Index (d + 1)} {e : SimplexCategory} (φ : X.2.unop 0 ⟶ e) :
    (consIndex d e).obj ((tailIndex d).obj X) ⟶ X :=
  Prod.mkHom (𝟙 _) (show X.2.unop ⟶ (consFunctor d).obj (e, fun j : Fin d ↦ X.2.unop j.succ) from
    Fin.cases φ fun j ↦ 𝟙 (X.2.unop j.succ)).op

/-- A morphism after a head is one of the tails followed by the head before it. -/
theorem headArrow_comp {X X' : Local.Index (d + 1)} {e : SimplexCategory} (φ : X.2.unop 0 ⟶ e)
    (f : X ⟶ X') :
    headArrow φ ≫ f = (consIndex d e).map ((tailIndex d).map f) ≫ headArrow (f.2.unop 0 ≫ φ) :=
  Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    (Quiver.Hom.unop_inj (funext (Fin.cases (Category.comp_id _).symm
      fun j ↦ (Category.comp_id (f.2.unop j.succ)).trans (Category.id_comp _).symm)))

/-- Composing a head with a map of first entries. -/
theorem headArrow_comp_map {X : Local.Index (d + 1)} {e e' : SimplexCategory}
    (φ : X.2.unop 0 ⟶ e) (t : e ⟶ e') :
    headArrow (φ ≫ t) = (consIndexMap d t).app _ ≫ headArrow φ :=
  Prod.ext (Category.id_comp (𝟙 X.1)).symm
    (Quiver.Hom.unop_inj (funext (Fin.cases rfl fun _ ↦ (Category.id_comp _).symm)))

/-- The identity head gives the identity. -/
theorem headArrow_id (Y : Local.Index d) (e : SimplexCategory) :
    headArrow (X := (consIndex d e).obj Y) (𝟙 e) = 𝟙 _ :=
  Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.cases rfl fun _ ↦ rfl)))

/-! ### The strict looping -/

variable {A : Local.Diagram d} {M M' : Local.Diagram (d + 1)}

/-- An arrow and two cells of no labels which are strictly its ends. -/
abbrev LoopPair (M : Local.Diagram (d + 1)) (Y : Local.Index d) (l : SimplexCategoryᵒᵖ) : Type :=
  {q : (M.obj ((consIndex d ⦋1⦌).obj Y)).obj l ×
      (Fin 2 → (M.obj ((consIndex d ⦋0⦌).obj ((zeroPart d).obj Y))).obj l) //
    ∀ i, (M.map ((consIndexMap d (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).app Y)).app l q.1 =
      (M.map ((consIndex d ⦋0⦌).map ((baseLabel d).app Y))).app l (q.2 i)}

/-- The arrows with both ends strictly at the unit. -/
def loopPairs (M : Local.Diagram (d + 1)) (Y : Local.Index d) : SSet.{0} where
  obj l := LoopPair M Y l
  map {l l'} w := ↾fun q ↦ ⟨((M.obj _).map w q.1.1, fun i ↦ (M.obj _).map w (q.1.2 i)), fun i ↦ by
    refine (NatTrans.naturality_apply (M.map _) w q.1.1).trans
      ((congrArg _ (q.2 i)).trans (NatTrans.naturality_apply (M.map _) w _).symm)⟩
  map_id l := ConcreteCategory.hom_ext _ _ fun q ↦ by
    exact Subtype.ext (Prod.ext (CategoryTheory.Functor.map_id_apply (M.obj _) l _)
      (funext fun _ ↦ CategoryTheory.Functor.map_id_apply (M.obj _) l _))
  map_comp {l l' l''} w w' := ConcreteCategory.hom_ext _ _ fun q ↦ by
    exact Subtype.ext (Prod.ext (CategoryTheory.Functor.map_comp_apply (M.obj _) w w' _)
      (funext fun _ ↦ CategoryTheory.Functor.map_comp_apply (M.obj _) w w' _))

/-- Applying a composite of structure maps. -/
theorem map_map_apply (M : Local.Diagram (d + 1)) {X X' X'' : Local.Index (d + 1)} (f : X ⟶ X')
    (g : X' ⟶ X'') {l : SimplexCategoryᵒᵖ} (x : (M.obj X).obj l) :
    (M.map g).app l ((M.map f).app l x) = (M.map (f ≫ g)).app l x := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- The structure maps of the strict looping. -/
def loopPairsMap (M : Local.Diagram (d + 1)) {Y Y' : Local.Index d} (f : Y ⟶ Y') :
    loopPairs M Y ⟶ loopPairs M Y' where
  app l := ↾fun q : LoopPair M Y l ↦
    (⟨((M.map ((consIndex d ⦋1⦌).map f)).app l q.1.1,
      fun i ↦ (M.map ((consIndex d ⦋0⦌).map ((zeroPart d).map f))).app l (q.1.2 i)), fun i ↦ by
        rw [map_map_apply, map_map_apply, (consIndexMap d _).naturality, ← map_map_apply, q.2 i,
          map_map_apply, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        exact congrArg (fun t ↦ (M.map ((consIndex d ⦋0⦌).map t)).app l (q.1.2 i))
          ((baseLabel d).naturality f).symm⟩ : LoopPair M Y' l)
  naturality l l' w := ConcreteCategory.hom_ext _ _ fun q : LoopPair M Y l ↦ by
    refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
    · exact NatTrans.naturality_apply (M.map _) w q.1.1
    · exact NatTrans.naturality_apply (M.map _) w (q.1.2 i)

variable (d) in
/-- **The strict looping.** -/
def loopStrict : Local.Diagram (d + 1) ⥤ Local.Diagram d where
  obj M :=
    { obj := loopPairs M
      map := loopPairsMap M
      map_id := fun Y ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
        fun q : LoopPair M Y l ↦ by
          refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
          · show (M.map ((consIndex d ⦋1⦌).map (𝟙 Y))).app l q.1.1 = q.1.1
            simp
          · show (M.map ((consIndex d ⦋0⦌).map ((zeroPart d).map (𝟙 Y)))).app l (q.1.2 i) = q.1.2 i
            simp
      map_comp := fun {Y Y' Y''} f g ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
        fun q : LoopPair M Y l ↦ by
          refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
          · exact ((map_map_apply M _ _ q.1.1).trans
              (by rw [← CategoryTheory.Functor.map_comp]; rfl)).symm
          · exact ((map_map_apply M _ _ (q.1.2 i)).trans
              (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
                  rfl)).symm }
  map {M M'} β :=
    { app := fun Y ↦
        { app := fun l ↦ ↾fun q : LoopPair M Y l ↦
            (⟨((β.app _).app l q.1.1, fun i ↦ (β.app _).app l (q.1.2 i)), fun i ↦
              (ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality _) l) _).symm.trans
                ((congrArg _ (q.2 i)).trans (ConcreteCategory.congr_hom
                  (NatTrans.congr_app (β.naturality _) l) _))⟩ : LoopPair M' Y l)
          naturality := fun l l' w ↦ ConcreteCategory.hom_ext _ _ fun q : LoopPair M Y l ↦ by
            refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
            · exact NatTrans.naturality_apply (β.app _) w q.1.1
            · exact NatTrans.naturality_apply (β.app _) w (q.1.2 i) }
      naturality := fun Y Y' f ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
        fun q : LoopPair M Y l ↦ by
          refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
          · exact ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality _) l) q.1.1
          · exact ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality _) l) (q.1.2 i) }
  map_id _ := NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _
    fun _ ↦ rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Applying a map of suspensions after a structure map. -/
theorem app_headPairsMap (f : (arrowSusp d).obj A ⟶ M) {X X' : Local.Index (d + 1)} (g : X ⟶ X')
    {l : SimplexCategoryᵒᵖ} (p : HeadPair A X l) :
    (M.map g).app l ((f.app X).app l p) = (f.app X').app l ((headPairsMap A g).app l p) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality g) l) p).symm

/-- The pair of the identity head and a value. -/
abbrev arrowPair {Y : Local.Index d} {l : SimplexCategoryᵒᵖ} (a : (A.obj Y).obj l) :
    HeadPair A ((consIndex d ⦋1⦌).obj Y) l :=
  ⟨(𝟙 _, a), fixHead_of_not not_isConstHead_id a⟩

/-- The pair of a constant head and the base of a value. -/
abbrev endPair {Y : Local.Index d} {l : SimplexCategoryᵒᵖ} (i : Fin 2) (a : (A.obj Y).obj l) :
    HeadPair A ((consIndex d ⦋0⦌).obj ((zeroPart d).obj Y)) l :=
  ⟨(SimplexCategory.const _ _ i, (A.map ((originMap d).app Y)).app l a),
    (fixHead_of_isConstHead (isConstHead_const i) _).trans (by
      show (A.map ((zeroMap d).app ((zeroPart d).obj Y))).app l
        ((A.map ((originMap d).app Y)).app l a) = (A.map ((originMap d).app Y)).app l a
      rw [zeroMap_zeroPart, CategoryTheory.Functor.map_id]; rfl)⟩

/-- The arrow and ends of a map out of a suspension. -/
def toLoopStrict (f : (arrowSusp d).obj A ⟶ M) : A ⟶ (loopStrict d).obj M where
  app Y :=
    { app := fun l ↦ ↾fun a : (A.obj Y).obj l ↦
        (⟨((f.app ((consIndex d ⦋1⦌).obj Y)).app l (arrowPair a),
          fun i ↦ (f.app ((consIndex d ⦋0⦌).obj ((zeroPart d).obj Y))).app l (endPair i a)),
          fun i ↦ by
            rw [app_headPairsMap, app_headPairsMap]
            refine congrArg _ (Subtype.ext (Prod.ext rfl ?_))
            show fixHead A (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ((A.map (𝟙 Y)).app l a) =
              fixHead A (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
                ((A.map ((baseLabel d).app Y)).app l ((A.map ((originMap d).app Y)).app l a))
            rw [CategoryTheory.Functor.map_id, fixHead_of_isConstHead (isConstHead_const i),
              fixHead_of_isConstHead (isConstHead_const i)]
            simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← A.map_comp]
            have e : zeroMap d = originMap d ≫ baseLabel d := rfl
            rw [← e, Category.id_comp]
            exact congrArg (fun t ↦ (A.map (t.app Y)).app l a) zeroMap_zeroMap.symm⟩ :
              LoopPair M Y l)
      naturality := fun l l' w ↦ ConcreteCategory.hom_ext _ _ fun a : (A.obj Y).obj l ↦ by
        refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
        · exact (congrArg _ (Subtype.ext (Prod.ext rfl rfl))).trans
            (NatTrans.naturality_apply (f.app ((consIndex d ⦋1⦌).obj Y)) w (arrowPair a))
        · refine Eq.trans ?_ (NatTrans.naturality_apply
            (f.app ((consIndex d ⦋0⦌).obj ((zeroPart d).obj Y))) w (endPair i a))
          show (f.app _).app l' (endPair i ((A.obj Y).map w a)) = _
          refine congrArg _ (Subtype.ext (Prod.ext rfl ?_))
          exact NatTrans.naturality_apply (A.map ((originMap d).app Y)) w a }
  naturality Y Y' g := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun a : (A.obj Y).obj l ↦ by
      refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
      · refine Eq.trans ?_ (app_headPairsMap f ((consIndex d ⦋1⦌).map g) _).symm
        refine congrArg _ (Subtype.ext (Prod.ext (Category.comp_id _).symm ?_))
        exact (fixHead_of_not (fun h ↦ not_isConstHead_id
          (Category.id_comp (𝟙 (⦋1⦌ : SimplexCategory)) ▸ h)) _).symm
      · refine Eq.trans ?_
          (app_headPairsMap f ((consIndex d ⦋0⦌).map ((zeroPart d).map g)) _).symm
        refine congrArg _ (Subtype.ext (Prod.ext (Category.id_comp _).symm ?_))
        show (A.map ((originMap d).app Y')).app l ((A.map g).app l a) =
          fixHead A (𝟙 _ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
            ((A.map ((zeroPart d).map g)).app l ((A.map ((originMap d).app Y)).app l a))
        rw [fixHead_of_isConstHead ((isConstHead_const i).comp _), zeroMap_zeroPart,
          CategoryTheory.Functor.map_id]
        simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← A.map_comp]
        exact congrArg (fun t ↦ (A.map t).app l a) ((originMap d).naturality g)

/-- Equality of values of a map into the strict looping, at the ends. -/
theorem app_snd_zeroMap (g : A ⟶ (loopStrict d).obj M) {Y : Local.Index d}
    {l : SimplexCategoryᵒᵖ} (a : (A.obj Y).obj l) (i : Fin 2) :
    ((g.app Y).app l ((A.map ((zeroMap d).app Y)).app l a) : LoopPair M Y l).1.2 i =
      ((g.app Y).app l a : LoopPair M Y l).1.2 i := by
  refine (congrArg (fun q : LoopPair M Y l ↦ q.1.2 i)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality _) l) a)).trans ?_
  show (M.map ((consIndex d ⦋0⦌).map ((zeroPart d).map ((zeroMap d).app Y)))).app l
    (((g.app Y).app l a : LoopPair M Y l).1.2 i) = _
  rw [zeroPart_map_zeroMap, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- After a constant head only the ends matter. -/
theorem map_headArrow_congr {X : Local.Index (d + 1)} {φ : X.2.unop 0 ⟶ ⦋1⦌}
    (h : IsConstHead φ) {l : SimplexCategoryᵒᵖ} (q q' : LoopPair M ((tailIndex d).obj X) l)
    (e : ∀ i, q.1.2 i = q'.1.2 i) :
    (M.map (headArrow φ)).app l q.1.1 = (M.map (headArrow φ)).app l q'.1.1 := by
  obtain ⟨i, hi⟩ : ∃ i, φ = SimplexCategory.const _ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
    ⟨h.choose, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h.choose_spec))⟩
  rw [hi, headArrow_comp_map, ← map_map_apply, ← map_map_apply]
  exact congrArg _ ((q.2 i).trans ((congrArg _ (e i)).trans (q'.2 i).symm))

/-- A map out of a suspension from a map into the strict looping. -/
def ofLoopStrict (g : A ⟶ (loopStrict d).obj M) : (arrowSusp d).obj A ⟶ M where
  app X :=
    { app := fun l ↦ ↾fun p : HeadPair A X l ↦
        (M.map (headArrow p.1.1)).app l ((g.app _).app l p.1.2 : LoopPair M _ l).1.1
      naturality := fun l l' w ↦ ConcreteCategory.hom_ext _ _ fun p : HeadPair A X l ↦ by
        refine Eq.trans ?_ (NatTrans.naturality_apply (M.map (headArrow p.1.1)) w _)
        exact congrArg (fun q : LoopPair M _ l' ↦ (M.map (headArrow p.1.1)).app l' q.1.1)
          (NatTrans.naturality_apply (g.app _) w p.1.2) }
  naturality X X' f := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun p : HeadPair A X l ↦ by
      let b := (A.map ((tailIndex d).map f)).app l p.1.2
      let q : LoopPair M _ l := (g.app _).app l b
      have hr : (M.map f).app l ((M.map (headArrow p.1.1)).app l
          ((g.app _).app l p.1.2 : LoopPair M _ l).1.1) =
            (M.map (headArrow (f.2.unop 0 ≫ p.1.1))).app l q.1.1 := by
        rw [map_map_apply, headArrow_comp, ← map_map_apply]
        exact congrArg (fun t : LoopPair M _ l ↦ (M.map (headArrow _)).app l t.1.1)
          (ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality _) l) p.1.2).symm
      refine Eq.trans ?_ hr.symm
      show (M.map (headArrow (f.2.unop 0 ≫ p.1.1))).app l
        ((g.app _).app l (fixHead A (f.2.unop 0 ≫ p.1.1) b) : LoopPair M _ l).1.1 = _
      by_cases h : IsConstHead (f.2.unop 0 ≫ p.1.1)
      · rw [fixHead_of_isConstHead h]
        exact map_headArrow_congr h _ _ (app_snd_zeroMap g b)
      · rw [fixHead_of_not h]

variable (d) in
/-- **The strict looping is right adjoint to the suspension.** -/
def suspAdjunction : arrowSusp d ⊣ loopStrict d :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A M ↦
        { toFun := toLoopStrict
          invFun := ofLoopStrict
          left_inv := fun f ↦ NatTrans.ext (funext fun X ↦ SSet.hom_ext fun l ↦
            ConcreteCategory.hom_ext _ _ fun p : HeadPair A X l ↦ by
              refine (app_headPairsMap f (headArrow p.1.1) _).trans (congrArg _ (Subtype.ext ?_))
              show (p.1.1 ≫ 𝟙 _, fixHead A (p.1.1 ≫ 𝟙 _)
                ((A.map (𝟙 ((tailIndex d).obj X))).app l p.1.2)) = p.1
              rw [Category.comp_id, CategoryTheory.Functor.map_id]
              exact Prod.ext rfl p.2)
          right_inv := fun g ↦ NatTrans.ext (funext fun Y ↦ SSet.hom_ext fun l ↦
            ConcreteCategory.hom_ext _ _ fun a : (A.obj Y).obj l ↦ by
              refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
              · let q : LoopPair M Y l := (g.app Y).app l a
                exact (congrArg (fun t ↦ (M.map t).app l q.1.1) (headArrow_id Y ⦋1⦌)).trans
                  (ConcreteCategory.congr_hom (NatTrans.congr_app
                    (M.map_id ((consIndex d ⦋1⦌).obj Y)) l) q.1.1)
              · let q : LoopPair M ((zeroPart d).obj Y) l :=
                  (g.app _).app l ((A.map ((originMap d).app Y)).app l a)
                let q₀ : LoopPair M Y l := (g.app Y).app l a
                let Z : Local.Index (d + 1) := (consIndex d ⦋0⦌).obj ((zeroPart d).obj Y)
                let t := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
                show (M.map (headArrow (X := Z) t)).app l q.1.1 = q₀.1.2 i
                have hh : headArrow (X := Z) t =
                    (consIndexMap d t).app ((zeroPart d).obj Y) :=
                  Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.cases rfl fun _ ↦ rfl)))
                have hb : (baseLabel d).app ((zeroPart d).obj Y) = 𝟙 _ :=
                  Prod.ext (SegalGamma.hom_zero_ext _ _) rfl
                refine ((congrArg (fun u ↦ (M.map u).app l q.1.1) hh).trans (q.2 i)).trans ?_
                refine (congrArg (fun u ↦ (M.map ((consIndex d ⦋0⦌).map u)).app l (q.1.2 i))
                  hb).trans ?_
                refine (ConcreteCategory.congr_hom (NatTrans.congr_app
                  ((congrArg M.map ((consIndex d ⦋0⦌).map_id _)).trans (M.map_id _)) l)
                    (q.1.2 i)).trans ?_
                refine (congrArg (fun u : LoopPair M _ l ↦ u.1.2 i)
                  (ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality _) l) a)).trans ?_
                show (M.map ((consIndex d ⦋0⦌).map ((zeroPart d).map ((originMap d).app Y)))).app l
                  (q₀.1.2 i) = _
                rw [show (zeroPart d).map ((originMap d).app Y) = 𝟙 _ from Prod.ext rfl rfl]
                exact ConcreteCategory.congr_hom (NatTrans.congr_app
                  ((congrArg M.map ((consIndex d ⦋0⦌).map_id ((zeroPart d).obj Y))).trans
                    (M.map_id _)) l) (q₀.1.2 i)) }
      homEquiv_naturality_left_symm := fun f g ↦ NatTrans.ext (funext fun X ↦
        SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun p ↦ rfl)
      homEquiv_naturality_right := fun f g ↦ NatTrans.ext (funext fun Y ↦
        SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun a ↦ rfl) }

/-! ### Mapping spaces -/

/-- The strict looping of an injectively fibrant diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_loopStrict (hM : Canon.IsInjectivelyFibrant M) :
    Canon.IsInjectivelyFibrant ((loopStrict d).obj M) := fun P Q i hi hw u ↦ by
  obtain ⟨v, hv⟩ := hM ((arrowSusp d).map i) (have := hi; mono_arrowSusp_map i)
    (isWeakEquivalence_arrowSusp_map_app i hw) (((suspAdjunction d).homEquiv _ _).symm u)
  exact ⟨(suspAdjunction d).homEquiv _ _ v, ((suspAdjunction d).homEquiv _ _).symm.injective
    (((suspAdjunction d).homEquiv_naturality_left_symm _ _).trans
      ((congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)).trans hv))⟩

/-- **Mapping spaces out of a suspension** are those into the strict looping. -/
def suspMapSpaceIso (A : Local.Diagram d) (M : Local.Diagram (d + 1)) :
    Canon.mapSpace A ((loopStrict d).obj M) ≅ Canon.mapSpace ((arrowSusp d).obj A) M :=
  NatIso.ofComponents
    (fun l ↦ (((suspAdjunction d).homEquiv (A ⋙ tensorRight (SSet.stdSimplex.obj l.unop)) M).symm
      |>.trans ((arrowSuspTensorIso A _).homCongr (Iso.refl M))).toIso)
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ by
      refine NatTrans.ext (funext fun X ↦ SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _
        fun z ↦ ?_)
      rfl

/-- The identification of mapping spaces is natural in the source. -/
theorem precomp_suspMapSpaceIso {A A' : Local.Diagram d} (α : A ⟶ A')
    (M : Local.Diagram (d + 1)) :
    Canon.mapSpace.precomp α ((loopStrict d).obj M) ≫ (suspMapSpaceIso A M).hom =
      (suspMapSpaceIso A' M).hom ≫ Canon.mapSpace.precomp ((arrowSusp d).map α) M :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

end CobordismSingularities.Looping
