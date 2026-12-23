import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.HomotopyCoCartesian
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.CoCartesianFibration
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# Members of families of presentable quasicategories

For a family `X` and an index `i` there are a morphism to the one-member family of `X i`, the
projection, and a morphism back, which uses an arbitrary object of each other member; the second
followed by the first is the identity.  A simplex of a mapping object is determined by its
composites with the morphisms to the members of the target, and simplices between one-member
families assemble to one between families with the identity as map of pointed finite sets.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.5.

## Main definitions

* `InfinityCat.PresentableFamily.memberHom`, `InfinityCat.PresentableFamily.memberIncl`: the two
  morphisms.

## Main results

* `InfinityCat.PresentableFamily.sComp_memberHom_absorb`: absorption of the retractions.
* `InfinityCat.PresentableFamily.sHom_ext_memberHom`: extensionality by members.
* `InfinityCat.PresentableFamily.exists_sHom_of_members`: assembling simplices.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- A presentable quasicategory has an object. -/
theorem PresentableObj.nonempty (T : PresentableObj.{w, u}) : Nonempty (T.carrier _⦋0⦌) := by
  have : ∀ n, Small.{w} (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := fun n => by
    have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := ⟨fun x => x.2.elim⟩
    infer_instance
  obtain ⟨c, -⟩ := T.isPresentable.1 _ this (Subcomplex.isInitialBot.to T.carrier)
  exact ⟨coconeApex c⟩

namespace PresentableFamily

variable {X Y Z : subcategory.{w, u}.Obj}

/-- The family with one member. -/
abbrev single (C : PresentableObj.{w, u}) : subcategory.{w, u}.Obj :=
  (⟨1, fun _ => C⟩ : PresentableFamily.{w, u})

/-- The family of given members. -/
abbrev ofFn {m : ℕ} (C : Fin m → PresentableObj.{w, u}) : subcategory.{w, u}.Obj :=
  (⟨m, C⟩ : PresentableFamily.{w, u})

/-- The map of pointed finite sets that keeps one index. -/
abbrev keepIndex {n : ℕ} (i : Fin n) : Fin n → Option (Fin 1) :=
  fun j => if j = i then some (0 : Fin 1) else none

theorem keepIndex_eq_some_iff {n : ℕ} (i j : Fin n) (k : Fin 1) :
    keepIndex i j = some k ↔ j = i := by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  by_cases h : j = i
  · simp [keepIndex, h]
  · simp [keepIndex, h]

theorem bind_keepIndex_eq_some_iff {n : ℕ} (o : Option (Fin n)) (j : Fin n) (k : Fin 1) :
    o.bind (keepIndex j) = some k ↔ o = some j := by
  rcases o with - | l
  · simp
  · exact (keepIndex_eq_some_iff j l k).trans Option.some_inj.symm

/-- The morphism from a family to the one-member family of a member. -/
def memberHom (X : subcategory.{w, u}.Obj) (i : Fin X.1) : X ⟶ single (X.2 i) :=
  PrLTensor.familyHom X.2 (fun _ : Fin 1 => X.2 i) (keepIndex i)
    (fun k => piSSetProj (X := fun j : {j // keepIndex i j = some k} => (X.2 j.1).carrier)
      ⟨i, (keepIndex_eq_some_iff i i k).2 rfl⟩)
    fun k q x => by
      obtain rfl : q = ⟨i, (keepIndex_eq_some_iff i i k).2 rfl⟩ :=
        Subtype.ext ((keepIndex_eq_some_iff i q.1 k).1 q.2)
      rw [piSSetInsert_proj_self]
      exact PresentableObj.preservesSmallColimits_id _

/-- An object in every member. -/
def basepoint (C : PresentableObj.{w, u}) : C.carrier _⦋0⦌ :=
  (PresentableObj.nonempty C).some

/-- The operations of the inclusion of a member. -/
def memberInclOperation (X : subcategory.{w, u}.Obj) (i j : Fin X.1) :
    piSSet (fun _ : {q : Fin 1 // (fun _ : Fin 1 => some i) q = some j} => (X.2 i).carrier) ⟶
      (X.2 j).carrier :=
  if h : i = j then piSSetProj (X := fun _ : {q : Fin 1 // (fun _ : Fin 1 => some i) q = some j} =>
      (X.2 i).carrier) ⟨0, congrArg some h⟩ ≫ eqToHom (congrArg (fun l => (X.2 l).carrier) h)
  else SSet.const (basepoint (X.2 j))

theorem memberInclOperation_self (X : subcategory.{w, u}.Obj) (i : Fin X.1) :
    memberInclOperation X i i = piSSetProj
      (X := fun _ : {q : Fin 1 // (fun _ : Fin 1 => some i) q = some i} => (X.2 i).carrier)
      ⟨0, rfl⟩ := by
  rw [memberInclOperation, dif_pos rfl, eqToHom_refl, Category.comp_id]

/-- The morphism from the one-member family of a member to the family. -/
def memberIncl (X : subcategory.{w, u}.Obj) (i : Fin X.1) : single (X.2 i) ⟶ X :=
  PrLTensor.familyHom (fun _ : Fin 1 => X.2 i) X.2 (fun _ => some i) (memberInclOperation X i)
    fun j q x => by
      obtain ⟨q, hq⟩ := q
      obtain rfl : i = j := Option.some.inj hq
      obtain rfl : q = 0 := Subsingleton.elim _ _
      rw [memberInclOperation_self]
      exact (piSSetInsert_proj_self (X := fun q : {q : Fin 1 // some i = some i} =>
        (X.2 i).carrier) ⟨0, rfl⟩ x).symm ▸ PresentableObj.preservesSmallColimits_id _

/-- The values of a composite simplex. -/
theorem evalSimplex_sComp {d : SimplexCategoryᵒᵖ} (s : (sHom X Y).obj d) (t : (sHom Y Z).obj d)
    (k : Fin (toCatFamily Z).card) (c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
    (x : ((toCatFamily X).inputs (CatFamily.compIndex s.1.1 t.1.1) k).obj c) :
    CatFamily.evalSimplex ((CoherentNerve.sComp s t).1.2 k).1 c f x =
      CatFamily.evalSimplex (t.1.2 k).1 c f (fun p => CatFamily.evalSimplex (s.1.2 p.1).1 c f
        ((CatFamily.restrictInputs (toCatFamily X) s.1.1 t.1.1 k p).app c x)) :=
  rfl

/-- The values of the constant simplex of the morphism to a member. -/
theorem evalSimplex_memberHom (X : subcategory.{w, u}.Obj) (i : Fin X.1) (k : Fin 1)
    (d c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
    (x : ((toCatFamily X).inputs (keepIndex i) k).obj c) :
    CatFamily.evalSimplex ((CoherentNerve.constSimplex (memberHom X i) d).1.2 k).1 c f x =
      x ⟨i, (keepIndex_eq_some_iff i i k).2 rfl⟩ :=
  (evalSimplex_constSimplex (memberHom X i) k d c f x).trans
    (ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk (X := toCatFamily X)
      (Y := toCatFamily (single (X.2 i))) (keepIndex i) _ k) c) x)

/-- The values of the constant simplex of the inclusion of a member at that member. -/
theorem evalSimplex_memberIncl (X : subcategory.{w, u}.Obj) (i : Fin X.1)
    (d c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
    (x : ((toCatFamily (single (X.2 i))).inputs (fun _ => some i) i).obj c) :
    CatFamily.evalSimplex ((CoherentNerve.constSimplex (memberIncl X i) d).1.2 i).1 c f x =
      x ⟨(0 : Fin 1), rfl⟩ :=
  (evalSimplex_constSimplex (memberIncl X i) i d c f x).trans
    (ConcreteCategory.congr_hom (congr_app ((CatFamily.operation_homMk
      (X := toCatFamily (single (X.2 i))) (Y := toCatFamily X) (fun _ => some i)
      (memberInclOperation X i) i).trans (memberInclOperation_self X i)) c) x)

/-- Equal simplices have equal values. -/
theorem evalSimplex_congr {d : SimplexCategoryᵒᵖ} {s t : (sHom X Y).obj d} (h : s = t)
    (k : Fin (toCatFamily Y).card) (c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
    (x : ((toCatFamily X).inputs t.1.1 k).obj c) :
    CatFamily.evalSimplex (s.1.2 k).1 c f (fun q => x ⟨q.1, h ▸ q.2⟩) =
      CatFamily.evalSimplex (t.1.2 k).1 c f x := by
  subst h
  rfl

/-- The inclusion of a member followed by the morphism to it is the identity. -/
theorem memberIncl_comp_memberHom (X : subcategory.{w, u}.Obj) (i : Fin X.1) :
    memberIncl X i ≫ memberHom X i = 𝟙 _ := by
  have key : ∀ d, CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl X i) d)
      (CoherentNerve.constSimplex (memberHom X i) d) =
        CoherentNerve.constSimplex (𝟙 (single (X.2 i))) d := fun d => by
    have hidx : CatFamily.compIndex (fun _ : Fin 1 => some i) (keepIndex i) = fun q => some q :=
      funext fun q => (if_pos rfl : keepIndex i i = some 0).trans
        (congrArg some (Subsingleton.elim _ _))
    refine Subtype.ext (CatFamily.mapObj_ext hidx fun k c f x => ?_)
    refine (evalSimplex_sComp _ _ k c f _).trans ?_
    refine (evalSimplex_memberHom X i k d c f _).trans ?_
    refine (evalSimplex_memberIncl X i d c f _).trans ?_
    refine Eq.trans ?_ (evalSimplex_constSimplex (𝟙 (single (X.2 i))) k d c f x).symm
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app
      (CatFamily.operation_id (toCatFamily (single (X.2 i))) k) c) x).symm
    have hk : ∀ (P : Fin 1 → Prop) (β : {q // P q} → Type u) (y : ∀ q, β q)
        (q q' : {q // P q}), HEq (y q) (y q') := fun P β y q q' => by
      obtain rfl : q = q' := Subtype.ext (Subsingleton.elim _ _)
      rfl
    exact eq_of_heq (hk _ _ x _ _)
  apply (homEquiv' _ _).injective
  rw [← CoherentNerve.constSimplex_zero, ← CoherentNerve.constSimplex_zero, ← key,
    CoherentNerve.sComp_constSimplex]

/-- A simplex of which the member `jz` of the target only sees the member `jy` of the source is
absorbed by the retraction to the latter. -/
theorem sComp_memberHom_absorb {d : SimplexCategoryᵒᵖ} (w : (sHom Y Z).obj d) (jy : Fin Y.1)
    (jz : Fin Z.1) (hw : ∀ i, w.1.1 i = some jz ↔ i = jy) :
    CoherentNerve.sComp (CoherentNerve.constSimplex (memberHom Y jy ≫ memberIncl Y jy) d)
        (CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom Z jz) d)) =
      CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom Z jz) d) := by
  rw [← CoherentNerve.sComp_constSimplex, CoherentNerve.sComp_assoc]
  have hidx : CatFamily.compIndex (keepIndex jy) (CatFamily.compIndex (fun _ : Fin 1 => some jy)
      (CatFamily.compIndex w.1.1 (keepIndex jz))) = CatFamily.compIndex w.1.1 (keepIndex jz) := by
    funext i
    change (keepIndex jy i).bind (fun _ => (w.1.1 jy).bind (keepIndex jz)) =
      (w.1.1 i).bind (keepIndex jz)
    by_cases hi : i = jy
    · subst hi
      simp [keepIndex]
    · refine (congrArg (Option.bind · _) (if_neg hi)).trans
        (Option.eq_none_iff_forall_ne_some.2 fun k hk => hi ((hw i).1 ?_)).symm
      exact (bind_keepIndex_eq_some_iff (w.1.1 i) jz k).1 hk
  refine Subtype.ext (CatFamily.mapObj_ext hidx fun k c f x => ?_)
  refine (evalSimplex_sComp _ _ k c f _).trans ?_
  refine (evalSimplex_sComp _ _ k c f _).trans ?_
  refine (evalSimplex_sComp _ _ k c f _).trans ?_
  refine (evalSimplex_memberHom Z jz k d c f _).trans ?_
  refine Eq.trans ?_ ((evalSimplex_sComp _ _ k c f _).trans
    (evalSimplex_memberHom Z jz k d c f _)).symm
  refine congrArg (CatFamily.evalSimplex (w.1.2 jz).1 c f) (funext fun q => ?_)
  obtain ⟨q, hq⟩ := q
  obtain rfl : q = jy := (hw q).1 hq
  refine (evalSimplex_memberIncl Y q d c f _).trans ?_
  exact evalSimplex_memberHom Y q (0 : Fin 1) d c f (fun r => x ⟨r.1,
    (bind_keepIndex_eq_some_iff (w.1.1 r.1) jz k).2 ((hw r.1).2
      ((keepIndex_eq_some_iff q r.1 0).1 r.2))⟩)

/-- A simplex of a mapping object is determined by its composites with the morphisms to the
members of the target. -/
theorem sHom_ext_memberHom {d : SimplexCategoryᵒᵖ} (w w' : (sHom X Y).obj d)
    (h : ∀ j, CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom Y j) d) =
      CoherentNerve.sComp w' (CoherentNerve.constSimplex (memberHom Y j) d)) : w = w' := by
  have hidx : w.1.1 = w'.1.1 := funext fun i => by
    have e : ∀ j, (w.1.1 i).bind (keepIndex j) = (w'.1.1 i).bind (keepIndex j) := fun j =>
      congrFun (congrArg (fun z => z.1.1) (h j)) i
    exact Option.ext fun j => (bind_keepIndex_eq_some_iff (w.1.1 i) j 0).symm.trans
      ((Iff.of_eq (congrArg (· = some 0) (e j))).trans (bind_keepIndex_eq_some_iff (w'.1.1 i) j 0))
  refine Subtype.ext (CatFamily.mapObj_ext hidx fun j c f x => ?_)
  let x' : ((toCatFamily X).inputs (CatFamily.compIndex w'.1.1 (keepIndex j)) (0 : Fin 1)).obj c :=
    fun q => x ⟨q.1, (bind_keepIndex_eq_some_iff (w'.1.1 q.1) j 0).1 q.2⟩
  have e := evalSimplex_congr (Y := single (Y.2 j)) (h j) (0 : Fin 1) c f x'
  have e' := ((evalSimplex_sComp (Z := single (Y.2 j)) w
      (CoherentNerve.constSimplex (memberHom Y j) d) (0 : Fin 1) c f _).symm.trans e).trans
    (evalSimplex_sComp (Z := single (Y.2 j)) w'
      (CoherentNerve.constSimplex (memberHom Y j) d) (0 : Fin 1) c f x')
  exact (evalSimplex_memberHom Y j (0 : Fin 1) d c f _).symm.trans
    (e'.trans (evalSimplex_memberHom Y j (0 : Fin 1) d c f _))

/-- If `jx` is the only index that a simplex sends to `jy`, then its composite with the morphism to
the member `jy` factors through the member `jx`. -/
theorem sComp_memberHom_eq {d : SimplexCategoryᵒᵖ} (w : (sHom X Y).obj d) (jx : Fin X.1)
    (jy : Fin Y.1) (hw : ∀ i, w.1.1 i = some jy ↔ i = jx) :
    CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom Y jy) d) =
      CoherentNerve.sComp (CoherentNerve.constSimplex (memberHom X jx) d)
        (CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl X jx) d)
          (CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom Y jy) d))) := by
  rw [← CoherentNerve.sComp_assoc, CoherentNerve.sComp_constSimplex]
  exact (sComp_memberHom_absorb w jx jy hw).symm

/-- Simplices between two families with the identity as map of pointed finite sets are equal if
they agree on all members. -/
theorem sHom_ext_of_members {m : ℕ} {C D : Fin m → PresentableObj.{w, u}} {d : SimplexCategoryᵒᵖ}
    (W W' : (sHom (ofFn C) (ofFn D)).obj d) (hW : ∀ i : Fin m, W.1.1 i = some i)
    (hW' : ∀ i : Fin m, W'.1.1 i = some i)
    (h : ∀ i : Fin m, CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl (ofFn C) i) d)
        (CoherentNerve.sComp W (CoherentNerve.constSimplex (memberHom (ofFn D) i) d)) =
      CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl (ofFn C) i) d)
        (CoherentNerve.sComp W' (CoherentNerve.constSimplex (memberHom (ofFn D) i) d))) :
    W = W' :=
  sHom_ext_memberHom W W' fun j =>
    (sComp_memberHom_eq W j j fun i => by rw [hW i]; exact Option.some_inj).trans
      ((congrArg (CoherentNerve.sComp _) (h j)).trans
        (sComp_memberHom_eq W' j j fun i => by rw [hW' i]; exact Option.some_inj).symm)

/-- Simplices between one-member families assemble to a simplex between families with the
identity as map of pointed finite sets. -/
theorem exists_sHom_of_members {m : ℕ} {C D : Fin m → PresentableObj.{w, u}}
    {d : SimplexCategoryᵒᵖ} (s : ∀ i, (sHom (single (C i)) (single (D i))).obj d)
    (hs : ∀ (i : Fin m) (q : Fin 1), (s i).1.1 q = some q) :
    ∃ W : (sHom (ofFn C) (ofFn D)).obj d, (∀ i : Fin m, W.1.1 i = some i) ∧
      ∀ i, CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl (ofFn C) i) d)
          (CoherentNerve.sComp W (CoherentNerve.constSimplex (memberHom (ofFn D) i) d)) = s i := by
  let σ : ∀ i : Fin m, {q : Fin 1 // some q = some (0 : Fin 1)} → {q : Fin m // some q = some i} :=
    fun i _ => ⟨i, rfl⟩
  have hσ : ∀ i, Function.Bijective (σ i) := fun i =>
    ⟨fun a b _ => Subtype.ext (Subsingleton.elim _ _),
      fun b => ⟨⟨0, rfl⟩, Subtype.ext (Option.some.inj b.2).symm⟩⟩
  choose z hz using fun i => exists_overSpaceIncl_app_eq
    (X := single (C i)) (Y := single (D i)) (α := fun q => some q) (s i) (funext (hs i))
  choose R hR hR' using fun i => isUniversalMultilinear_reindex.{w}
    (X := fun q : {q : Fin m // some q = some i} => (C q.1).carrier) (hσ i) (D i).carrier
    (D i).hasColimitsOfShape
  let W : (overSpace (ofFn C) (ofFn D) fun q => some q).obj d := fun i =>
    (coreMap (R i)).app d (z i (0 : Fin 1))
  refine ⟨(overSpaceIncl _).app d W, fun i => rfl, fun i => ?_⟩
  rw [← hz i]
  refine Subtype.ext (CatFamily.mapObj_ext ?_ fun k c f x => ?_)
  · funext q
    exact (if_pos rfl).trans (congrArg some (Subsingleton.elim _ _))
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (evalSimplex_sComp _ _ _ c f _).trans ?_
  refine (evalSimplex_sComp _ _ _ c f _).trans ?_
  refine (evalSimplex_memberHom (ofFn D) i (0 : Fin 1) d c f _).trans ?_
  let r := piSSetLift (X := fun q => (C (σ i q).1).carrier) fun q =>
    piSSetProj (X := fun q : {q : Fin m // some q = some i} => (C q.1).carrier) (σ i q)
  have hj : ((R i).app d (z i (0 : Fin 1)).1).1 =
      ((MonoidalClosed.pre r).app (D i).carrier).app d (z i (0 : Fin 1)).1.1 :=
    congrArg (fun g => g.app d (z i (0 : Fin 1)).1) (hR i)
  refine (congrArg (fun t => CatFamily.evalSimplex t c f _) hj).trans ?_
  refine (CatFamily.evalSimplex_pre r (z i (0 : Fin 1)).1.1 c f _).trans ?_
  refine congrArg (CatFamily.evalSimplex (z i (0 : Fin 1)).1.1 c f) (funext fun q => ?_)
  refine (evalSimplex_memberIncl (ofFn C) i d c f _).trans ?_
  obtain ⟨q, hq⟩ := q
  obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

end PresentableFamily

end InfinityCat
