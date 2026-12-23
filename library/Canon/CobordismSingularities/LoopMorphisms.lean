import Canon.HigherCat.GammaSmash
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.GammaSmashSegal

/-!
# Loopings at the unit

The `i`-fold looping at the unit of a `Γ`-object `C` of n-uple simplicial spaces, `i ≤ n`, is a
`Γ`-object of (n-i)-uple simplicial spaces: at `(⟨m⟩, K)` it consists of the homotopy coherent
maps to `C(- ∧ ⟨m⟩)` out of the cell of multi-index `(1, …, 1, K)` whose looped boundary is
collapsed to the unit.  For `i < n` an object of it at `⟨1⟩` is an `i`-morphism of `C⟨1⟩` whose
faces in the looped directions are identified with the unit, and an arrow out of the unit in that
looping is an `(i + 1)`-morphism whose faces in the looped directions and whose start are so
identified.  In the homotopy coherent
setting these are the coherent maps to `C` out of a pointed cell: over `(⟨m⟩, l)` the pairs of a
morphism `φ : l ⟶ c` of multi-indices and an element of `⟨m⟩`, the element being the base point
when `φ` lies on the part of `c` that goes to the unit.

A cell of a `Γ`-object `A` with such boundary gives a strict map out of the pointed cell, and
precomposition with it evaluates symmetric monoidal functors out of `A` strictly.

## Main definitions

* `CobordismSingularities.loopingAtUnit i C`: the `i`-fold looping, a `Γ`-object.
* `CobordismSingularities.loopObjects i C`: the space of objects of the `i`-fold looping.
* `CobordismSingularities.loopUnitArrows i C`: the space of its arrows out of the unit.
* `CobordismSingularities.loopTarget i C`: the map that takes the target of such an arrow.

`UnitPart.eval` evaluates symmetric monoidal functors at cells with trivial boundary; its cases
of objects and of arrows out of the unit are in
`Canon.Lemmas.CobordismSingularities.LoopEvaluation`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace CobordismSingularities

open HigherCat

variable {n : ℕ}

/-- The multi-index of the `k`-morphisms: `1` in the first `k` directions and `0` in the
others. -/
def morphismIndex (n k : ℕ) : Fin n → SimplexCategory :=
  fun d => if d.val < k then ⦋1⦌ else ⦋0⦌

/-- In each of the first `k` directions the multi-index of the `k`-morphisms is `⦋1⦌`. -/
theorem morphismIndex_of_lt {k : ℕ} {d : Fin n} (h : d.val < k) : morphismIndex n k d = ⦋1⦌ :=
  if_pos h

/-- From the direction `k` on the multi-index of the `k`-morphisms is `⦋0⦌`. -/
theorem morphismIndex_of_le {k : ℕ} {d : Fin n} (h : k ≤ d.val) : morphismIndex n k d = ⦋0⦌ :=
  if_neg h.not_gt

/-- A part of the cell of multi-index `c` that is to go to the unit: a predicate on the morphisms
into `c` that is kept by composition on the side of the source. -/
def UnitPart (c : Fin n → SimplexCategory) : Type :=
  {B : ∀ ⦃l : Fin n → SimplexCategory⦄, (l ⟶ c) → Prop //
    ∀ ⦃l' l : Fin n → SimplexCategory⦄ (w : l' ⟶ l) ⦃φ : l ⟶ c⦄, B φ → B (w ≫ φ)}

/-- The morphisms in a part that is to go to the unit. -/
abbrev UnitPart.Mem {c : Fin n → SimplexCategory} (B : UnitPart c)
    ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ c) : Prop :=
  B.1 φ

/-- A part that is to go to the unit is kept by composition on the side of the source. -/
theorem UnitPart.comp {c : Fin n → SimplexCategory} (B : UnitPart c)
    ⦃l' l : Fin n → SimplexCategory⦄ (w : l' ⟶ l) ⦃φ : l ⟶ c⦄ (h : B.Mem φ) : B.Mem (w ≫ φ) :=
  B.2 w h

/-- The boundary of an `i`-fold looped cell of multi-index `c`: the morphisms that are constant in
one of the first `i` directions. -/
def UnitPart.looped (i : ℕ) (c : Fin n → SimplexCategory) : UnitPart c :=
  ⟨fun _ φ => ∃ d : Fin n, d.val < i ∧ ∃ a, ∀ x, (φ d).toOrderHom x = a, fun _ _ w φ h => by
    obtain ⟨d, hd, a, ha⟩ := h
    exact ⟨d, hd, a, fun x => ha ((w d).toOrderHom x)⟩⟩

/-- The part that goes to the unit in an arrow out of the unit of the `i`-fold looping: the
boundary of the looping, and the start, the morphisms that are constant at `0` in the
direction `i`. -/
def UnitPart.outOfUnit (i : Fin n) (c : Fin n → SimplexCategory) : UnitPart c :=
  ⟨fun _ φ => (UnitPart.looped i.val c).Mem φ ∨ ∀ x, (φ i).toOrderHom x = 0, fun _ _ w _ h =>
    h.elim (fun h => Or.inl ((UnitPart.looped i.val c).comp w h))
      fun h => Or.inr fun x => h ((w i).toOrderHom x)⟩

open scoped Classical in
/-- The pointed cell of multi-index `c` with the part `B` going to the unit, a diagram of sets
over pairs of an object `⟨m⟩` of Segal's category and a multi-index `l`: the pairs of a
morphism `φ : l ⟶ c` and an element of `⟨m⟩`, which is the base point when `φ` lies in `B`. -/
noncomputable def pointedCell {c : Fin n → SimplexCategory} (B : UnitPart c) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Type where
  obj X := {p : (X.2.unop ⟶ c) × Fin (Nat.succ X.1) // B.Mem p.1 → p.2 = 0}
  map {X Y} f := ↾fun p => ⟨(f.2.unop ≫ p.1.1,
      if B.Mem (f.2.unop ≫ p.1.1) then 0 else f.1.hom.toFun p.1.2), fun h => if_pos h⟩
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine Subtype.ext (Prod.ext (Category.id_comp p.1.1) ?_)
    show (if B.Mem (𝟙 X.2.unop ≫ p.1.1) then (0 : Fin (Nat.succ X.1)) else p.1.2) = p.1.2
    rw [Category.id_comp]
    split
    next h => exact (p.2 h).symm
    next h => rfl
  map_comp {X Y Z} f g := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine Subtype.ext (Prod.ext (Category.assoc _ _ p.1.1) ?_)
    show (if B.Mem ((f ≫ g).2.unop ≫ p.1.1) then (0 : Fin (Nat.succ Z.1))
        else (f ≫ g).1.hom.toFun p.1.2) =
      if B.Mem (g.2.unop ≫ f.2.unop ≫ p.1.1) then 0
        else g.1.hom.toFun (if B.Mem (f.2.unop ≫ p.1.1) then 0 else f.1.hom.toFun p.1.2)
    have e : (f ≫ g).2.unop ≫ p.1.1 = g.2.unop ≫ f.2.unop ≫ p.1.1 := Category.assoc _ _ _
    rw [e]
    split
    next h => rfl
    next h => rw [if_neg fun h' => h (B.comp g.2.unop h')]; rfl

/-- The map of pointed cells given by a map `v` of multi-indices under which exactly the morphisms
of the part `B` go into the part `B'`. -/
noncomputable def pointedCellMap {c c' : Fin n → SimplexCategory} {B : UnitPart c}
    {B' : UnitPart c'} (v : c ⟶ c')
    (h : ∀ ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ c), B'.Mem (φ ≫ v) ↔ B.Mem φ) :
    pointedCell B ⟶ pointedCell B' where
  app X := ↾fun p => ⟨(p.1.1 ≫ v, p.1.2), fun hp => p.2 ((h _).1 hp)⟩
  naturality X Y f := by
    ext p
    refine Subtype.ext (Prod.ext (Category.assoc _ _ _) ?_)
    classical
    exact if_congr ((h _).symm.trans (iff_of_eq (congrArg (fun t => B'.Mem t) (Category.assoc _ _ _))))
      rfl rfl

/-- The pointed cell as a diagram of discrete simplicial sets. -/
noncomputable abbrev pointedCellDiagram {c : Fin n → SimplexCategory} (B : UnitPart c) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  pointedCell B ⋙ uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u)

/-- The multi-index `(1, …, 1, K)` with `i` entries `1`. -/
def loopCell (i : ℕ) (K : Fin (n - i) → SimplexCategory) : Fin n → SimplexCategory :=
  fun d => if h : d.val < i then ⦋1⦌ else K ⟨d.val - i, by omega⟩

/-- The map of multi-indices `(1, …, 1, K) ⟶ (1, …, 1, K')` given by a map `K ⟶ K'`. -/
def loopCellHom (i : ℕ) {K K' : Fin (n - i) → SimplexCategory} (f : K ⟶ K') :
    loopCell (n := n) i K ⟶ loopCell i K' :=
  fun d => if h : d.val < i then
      eqToHom ((show loopCell i K d = ⦋1⦌ from dif_pos h).trans
        (show loopCell i K' d = ⦋1⦌ from dif_pos h).symm)
    else eqToHom (dif_neg h) ≫ f ⟨d.val - i, by omega⟩ ≫
      eqToHom (show loopCell i K' d = K' ⟨d.val - i, by omega⟩ from dif_neg h).symm

/-- A map of the last multi-indices keeps the looped boundary and its complement. -/
theorem looped_comp_loopCellHom (i : ℕ) {K K' : Fin (n - i) → SimplexCategory} (f : K ⟶ K')
    ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ loopCell i K) :
    (UnitPart.looped i (loopCell i K')).Mem (φ ≫ loopCellHom i f) ↔
      (UnitPart.looped i (loopCell i K)).Mem φ := by
  refine exists_congr fun d => and_congr_right fun hd => ?_
  have key : ∀ x, (((φ ≫ loopCellHom i f) d).toOrderHom x).val = ((φ d).toOrderHom x).val := by
    intro x
    show ((φ d ≫ loopCellHom i f d).toOrderHom x).val = _
    rw [loopCellHom, dif_pos hd]
    have : ∀ {a b : SimplexCategory} (e : a = b) (ψ : l d ⟶ a),
        ((ψ ≫ eqToHom e).toOrderHom x).val = (ψ.toOrderHom x).val := by
      rintro a b rfl ψ
      simp
    exact this _ _
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(φ d).toOrderHom 0, fun x => Fin.ext ((key x).symm.trans
      ((congrArg Fin.val ((ha x).trans (ha 0).symm)).trans (key 0)))⟩
  · rintro ⟨a, ha⟩
    exact ⟨((φ ≫ loopCellHom i f) d).toOrderHom 0, fun x => Fin.ext ((key x).trans
      ((congrArg Fin.val ((ha x).trans (ha 0).symm)).trans (key 0).symm))⟩

/-- The identity of the last multi-index gives the identity. -/
theorem loopCellHom_id (i : ℕ) (K : Fin (n - i) → SimplexCategory) :
    loopCellHom (n := n) i (𝟙 K) = 𝟙 _ := by
  funext d
  show loopCellHom i (𝟙 K) d = 𝟙 (loopCell i K d)
  unfold loopCellHom
  split
  · exact eqToHom_refl _ _
  · simp only [Pi.id_apply, Category.id_comp]
    exact eqToHom_trans _ _

/-- A composite of maps of the last multi-indices gives the composite. -/
theorem loopCellHom_comp (i : ℕ) {K K' K'' : Fin (n - i) → SimplexCategory} (f : K ⟶ K')
    (g : K' ⟶ K'') : loopCellHom (n := n) i (f ≫ g) = loopCellHom i f ≫ loopCellHom i g := by
  funext d
  show _ = loopCellHom i f d ≫ loopCellHom i g d
  unfold loopCellHom
  split
  · exact (eqToHom_trans _ _).symm
  · simp only [Pi.comp_apply, Category.assoc]
    congr 2
    erw [eqToHom_trans_assoc]
    rw [eqToHom_refl, Category.id_comp]

/-- The pointed cells of multi-index `(1, …, 1, K)` whose looped boundary goes to the unit, as a
functor of `K`. -/
noncomputable def loopedCells (i : ℕ) : (Fin (n - i) → SimplexCategory) ⥤
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} where
  obj K := pointedCellDiagram (UnitPart.looped i (loopCell i K))
  map f := Functor.whiskerRight
    (pointedCellMap (loopCellHom i f) (looped_comp_loopCellHom i f))
    (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u))
  map_id K := by
    ext X Δ p
    refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ rfl))
    exact (congrArg (p.down.1.1 ≫ ·) (loopCellHom_id i K)).trans (Category.comp_id _)
  map_comp f g := by
    ext X Δ p
    refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ rfl))
    exact (congrArg (p.down.1.1 ≫ ·) (loopCellHom_comp i f g)).trans (Category.assoc _ _ _).symm

/-- At `⟨1⟩` smashing is the identity, and elsewhere it is itself. -/
theorem smashUnital_obj_eq (m : ℕ) :
    SegalGamma.smashRight.obj m =
      if m = 1 then 𝟭 SegalGamma else SegalGamma.smashRight.obj m := by
  split_ifs with h
  · subst h
    exact SegalGamma.smashRight_obj_one
  · rfl

/-- Smashing on the right, `⟨m⟩ ↦ (- ∧ ⟨m⟩)`, the functor `SegalGamma.smashRight` with its value at
`⟨1⟩` written as the identity functor, which it equals, so that at `⟨1⟩` nothing needs renaming. -/
def smashUnital : SegalGamma ⥤ SegalGamma ⥤ SegalGamma :=
  SegalGamma.smashRight.copyObj
    (fun m => if (show ℕ from m) = 1 then 𝟭 SegalGamma else SegalGamma.smashRight.obj m)
    (fun m => eqToIso (smashUnital_obj_eq m))

/-- The `i`-fold looping at the unit of a `Γ`-object `C` of n-uple simplicial spaces, `i ≤ n`:
the `Γ`-object of (n-i)-uple simplicial spaces whose value at `(⟨m⟩, K)` is the simplicial set of
homotopy coherent maps to `C(- ∧ ⟨m⟩)` from the pointed cell of multi-index `(1, …, 1, K)`, with
`i` entries `1`, whose part going to the unit is what is constant in one of the first `i`
directions.  So at `⟨m⟩` it is the looping of `C⟨m⟩` in the first `i` directions at the image of
`C⟨0⟩`, the boundary being identified with it coherently.

See more: calaque-scheimbauer-infinity-n-cobordisms p.23
See more: calaque-scheimbauer-infinity-n-cobordisms p.18
See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: C is any Γ-object, the source's being symmetric monoidal complete Segal with Kan levels; there the coherent maps are the iterated homotopy fibres at 1⟨m⟩, the image of the contractible C⟨0⟩, no point of it chosen; the looped directions are the first i, in one step; C(- ∧ ⟨1⟩) is C. -/
noncomputable def loopingAtUnit (i : Fin (n + 1)) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} (n - i.val) where
  obj m :=
    { obj := fun K => coherentNat ((loopedCells i.val).obj K.unop)
        (Functor.uncurry.obj (smashUnital.obj m ⋙ C))
      map := fun f => coherentNat.precomp ((loopedCells i.val).map f.unop) _
      map_id := fun K => by rw [unop_id, CategoryTheory.Functor.map_id]; rfl
      map_comp := fun f g => by
        rw [unop_comp, CategoryTheory.Functor.map_comp]
        exact coherentNat.precomp_comp _ _ _ }
  map g :=
    { app := fun K => coherentNat.postcomp _
        (Functor.uncurry.map (Functor.whiskerRight (smashUnital.map g) C))
      naturality := fun _ _ _ => coherentNat.precomp_postcomp _ _ }
  map_id m := by
    ext K : 2
    show coherentNat.postcomp _
      (Functor.uncurry.map (Functor.whiskerRight (smashUnital.map (𝟙 m)) C)) = _
    rw [CategoryTheory.Functor.map_id, Functor.whiskerRight_id', CategoryTheory.Functor.map_id,
      coherentNat.postcomp_id]
    rfl
  map_comp g g' := by
    ext K : 2
    show coherentNat.postcomp _
      (Functor.uncurry.map (Functor.whiskerRight (smashUnital.map (g ≫ g')) C)) = _
    rw [CategoryTheory.Functor.map_comp, Functor.whiskerRight_comp,
      CategoryTheory.Functor.map_comp, coherentNat.postcomp_comp]
    rfl

/-- The space of objects of the `i`-fold looping at the unit of a `Γ`-object `C` of n-uple
simplicial spaces, `i < n`: the level `(0, …, 0)` at `⟨1⟩` of the looping, the closed
`i`-morphisms of `C`.  It is the simplicial set of homotopy coherent maps to `C` from the pointed
cell of multi-index `(1, …, 1, 0, …, 0)`, with `i` entries `1`, whose part going to the unit is
what is constant in one of the first `i` directions.  Thus a point is an `i`-morphism of `C⟨1⟩`
with coherent identifications of its faces in the looped directions with the image of `C⟨0⟩`,
the unit.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: calaque-scheimbauer-infinity-n-cobordisms p.23
See more: calaque-scheimbauer-infinity-n-cobordisms p.18
Convention: the objects, level 0 at ⟨1⟩, of `loopingAtUnit`, Lurie's closed i-morphisms as objects of Ω^i C, i = k − 1; C is any Γ-object, the source's being symmetric monoidal complete Segal with Kan levels; looped in the first i directions at the unit C⟨0⟩ → C⟨1⟩, coherently. -/
noncomputable def loopObjects (i : Fin n) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    SSet.{u} :=
  ((loopingAtUnit i.castSucc C).obj (1 : ℕ)).obj (op (zeroIndex (n - i.val)))

/-- The space of 1-morphisms out of the unit in the `i`-fold looping at the unit of a `Γ`-object
`C` of n-uple simplicial spaces, `i < n`: the `(i + 1)`-morphisms from the unit to a closed
`i`-morphism.  It is the simplicial set of homotopy coherent maps to `C` from the pointed cell
of multi-index `(1, …, 1, 0, …, 0)`, with `i + 1` entries `1`, whose part going to the unit is
what is constant in one of the first `i` directions or constant at `0` in the direction `i`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: calaque-scheimbauer-infinity-n-cobordisms p.23
Convention: the 1-morphisms 1 → h of (2), h free over all closed i-morphisms, so not one Hom(1, h), the fibre of `loopTarget`; only this space of the loopings is formed; C any Γ-object, a default outside the source; i = k − 1; direction i; the source, vertex 0, coherently identified with the unit C⟨0⟩. -/
noncomputable def loopUnitArrows (i : Fin n) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    SSet.{u} :=
  coherentNat (pointedCellDiagram (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))))
    (Functor.uncurry.obj C)

/-- The map of multi-indices that includes the `i`-morphisms as the targets of the
`(i + 1)`-morphisms: the vertex `1` in the direction `i` and the identity in the others. -/
def targetHom (i : Fin n) : morphismIndex n i.val ⟶ morphismIndex n (i.val + 1) :=
  fun d => if h : d = i then SimplexCategory.const _ _
      (Fin.cast (congrArg (fun a => a.len + 1) (morphismIndex_of_lt
        (show d.val < i.val + 1 from h ▸ Nat.lt_succ_self i.val)).symm) 1)
    else eqToHom (by
      have hne : d.val ≠ i.val := fun hd => h (Fin.ext hd)
      simp only [morphismIndex]
      split <;> split <;> first | rfl | omega)

/-- In the direction `i` the inclusion of targets takes the value `1`. -/
theorem targetHom_self_val (i : Fin n) (x) :
    ((targetHom i i).toOrderHom x).val = 1 := by
  rw [targetHom, dif_pos rfl]
  rfl

/-- In the other directions the inclusion of targets is the identity on vertices. -/
theorem targetHom_ne_val {i d : Fin n} (h : d ≠ i) (x) :
    ((targetHom i d).toOrderHom x).val = x.val := by
  have key : ∀ {a b : SimplexCategory} (e : a = b) (y : Fin (a.len + 1)),
      ((eqToHom e).toOrderHom y).val = y.val := by
    rintro a b rfl y
    rfl
  rw [targetHom, dif_neg h]
  exact key _ x

/-- A morphism followed by the inclusion of targets goes to the unit in the arrows out of the
unit exactly when it does in the objects. -/
theorem outOfUnit_comp_targetHom (i : Fin n) ⦃l : Fin n → SimplexCategory⦄
    (φ : l ⟶ morphismIndex n i.val) :
    (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).Mem (φ ≫ targetHom i) ↔
      (UnitPart.looped i.val (morphismIndex n i.val)).Mem φ := by
  constructor
  · rintro (⟨d, hd, a, ha⟩ | h)
    · refine ⟨d, hd, (φ d).toOrderHom 0, fun x => Fin.ext ?_⟩
      have hne : d ≠ i := fun e => (e ▸ hd).false
      have hx := congrArg Fin.val ((ha x).trans (ha 0).symm)
      exact (targetHom_ne_val hne _).symm.trans (hx.trans (targetHom_ne_val hne _))
    · exact absurd ((targetHom_self_val i _).symm.trans (congrArg Fin.val (h 0))) one_ne_zero
  · rintro ⟨d, hd, a, ha⟩
    exact Or.inl ⟨d, hd, (targetHom i d).toOrderHom a,
      fun x => congrArg (targetHom i d).toOrderHom (ha x)⟩

/-- The target of an arrow out of the unit in the `i`-fold looping: the map to the closed
`i`-morphisms that restricts along the vertex `1` of the direction `i`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the target is the vertex 1 of the direction i, as `CobordismProgram.unitSourceArrows` puts the source at the vertex 0. -/
noncomputable def loopTarget (i : Fin n) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    loopUnitArrows i C ⟶ loopObjects i C :=
  coherentNat.precomp
    (Functor.whiskerRight (pointedCellMap (targetHom i) (outOfUnit_comp_targetHom i))
      (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u))) _

section Evaluation

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A cell `p` of multi-index `c` of `A⟨1⟩` has trivial boundary on the part `B`: its restriction
along each morphism of `B` is the image of itself under the zero morphism of `⟨1⟩`, which is to
say of a cell of `A⟨0⟩`. -/
def UnitPart.IsTrivialOn {c : Fin n → SimplexCategory} (B : UnitPart c)
    (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌) : Prop :=
  ∀ ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ c), B.Mem φ →
    ((A.map (SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 0)).app (op l)).app _
        (((A.obj (1 : ℕ)).map φ.op).app _ p) =
      ((A.obj (1 : ℕ)).map φ.op).app _ p

/-- The map out of a discrete simplicial set given by a function into the vertices. -/
def discreteLift {S : Type u} {K : SSet.{u}} (g : S → K _⦋0⦌) :
    (SimplicialObject.const (Type u)).obj S ⟶ K where
  app Δ := ↾fun s => K.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (g s)
  naturality Δ Δ' w := ConcreteCategory.hom_ext _ _ fun s => by
    show K.map (SimplexCategory.const Δ'.unop ⦋0⦌ 0).op (g s) =
      K.map w (K.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (g s))
    rw [← CategoryTheory.Functor.map_comp_apply]
    congr 3

/-- The map from a pointed cell to a `Γ`-object given by a cell `p` with trivial boundary on its
part: the pair of a morphism `φ` and an element `j` of `⟨m⟩` goes to the restriction of `p` along
`φ`, moved by the morphism `⟨1⟩ ⟶ ⟨m⟩` that sends `1` to `j`. -/
noncomputable def UnitPart.cellNat {c : Fin n → SimplexCategory} (B : UnitPart c)
    (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌) (hp : B.IsTrivialOn p) :
    pointedCellDiagram.{u} B ⟶ Functor.uncurry.obj A where
  app X := discreteLift fun s =>
    ((A.map (SegalGamma.ofFun (m := 1) fun _ => s.down.1.2)).app X.2).app _
      (((A.obj (1 : ℕ)).map s.down.1.1.op).app _ p)
  naturality X Y f := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    change ((A.obj Y.1).obj Y.2).map _ _ = _
    rcases s with ⟨⟨⟨φ, j⟩, hj⟩⟩
    let g : @Quiver.Hom SegalGamma _ (1 : ℕ) X.1 := SegalGamma.ofFun (m := 1) fun _ => j
    let q := ((A.obj (1 : ℕ)).map (f.2.unop ≫ φ).op).app _ p
    have hmove : ((A.obj Y.1).map f.2).app (op ⦋0⦌) (((A.map f.1).app X.2).app (op ⦋0⦌)
          (((A.map g).app X.2).app _ (((A.obj (1 : ℕ)).map φ.op).app _ p))) =
        ((A.map (g ≫ f.1)).app Y.2).app _ q := by
      have hq : q = ((A.obj (1 : ℕ)).map f.2).app _ (((A.obj (1 : ℕ)).map φ.op).app _ p) := by
        show ((A.obj (1 : ℕ)).map (φ.op ≫ f.2)).app _ p = _
        rw [Functor.map_comp]
        rfl
      rw [hq]
      refine Eq.trans ?_ (congrArg
        (fun t => t.app (op ⦋0⦌) (((A.obj (1 : ℕ)).map φ.op).app _ p))
        ((A.map (g ≫ f.1)).naturality f.2)).symm
      rw [A.map_comp]
      rfl
    change _ = ((A.obj Y.1).map f.2).app Δ (((A.map f.1).app X.2).app Δ
      (((A.obj X.1).obj X.2).map _ (((A.map g).app X.2).app _ _)))
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hmove]
    refine congrArg _ ?_
    classical
    let k : Fin (Nat.succ Y.1) := if B.Mem (f.2.unop ≫ φ) then 0 else f.1.hom.toFun j
    change ((A.map (SegalGamma.ofFun (m := 1) fun _ => k)).app Y.2).app _ q = _
    by_cases hB : B.Mem (f.2.unop ≫ φ)
    · have e : SegalGamma.ofFun (m := 1) (fun _ => k) =
          SegalGamma.ofFun (m := 1) (m' := 1) (fun _ => 0) ≫ g ≫ f.1 := by
        refine SegalGamma.hom_ext fun t => ?_
        induction t using Fin.cases with
        | zero => exact (g ≫ f.1).hom.map_point.symm
        | succ t => exact (if_pos hB).trans (g ≫ f.1).hom.map_point.symm
      rw [e, A.map_comp]
      exact congrArg (fun t => ((A.map (g ≫ f.1)).app Y.2).app _ t) (hp _ hB)
    · have e : SegalGamma.ofFun (m := 1) (fun _ => k) = g ≫ f.1 := by
        refine SegalGamma.hom_ext fun t => ?_
        induction t using Fin.cases with
        | zero => exact (g ≫ f.1).hom.map_point.symm
        | succ t => exact if_neg hB
      rw [e]

/-- The unique map from a diagram to the walking cell of multi-index `(0, …, 0)`. -/
noncomputable def toPointCell (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    F ⟶ CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n) where
  app X := SSet.const (ULift.up (Quot.mk _ (toZero X.2.unop)))
  naturality X Y f := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    exact congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ => Subsingleton.elim _ _)

/-- Evaluation of symmetric monoidal functors at a cell with trivial boundary on a part `B`: the
strict map to the coherent maps out of the pointed cell, precomposition with the map that the
cell gives. -/
noncomputable def UnitPart.eval {c : Fin n → SimplexCategory} (B : UnitPart c)
    (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌) (hp : B.IsTrivialOn p)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (symmMonoidalFun A C).core ⟶
      coherentNat (pointedCellDiagram.{u} B) (Functor.uncurry.obj C) :=
  coherentNat.precomp (lift (B.cellNat p hp) (toPointCell _)) _

end Evaluation

end CobordismSingularities
