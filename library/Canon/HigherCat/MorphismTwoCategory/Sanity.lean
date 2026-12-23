import Canon.HigherCat.MorphismTwoCategory
import Canon.Lemmas.HigherCat.DeloopGammaHoCat
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.HigherCat.OrderedMonoidNerve

/-!
# Tests of the homotopy 2-categories of morphisms

For `j > 0` the 2-category is the homotopy 2-category of the cells of `A⟨1⟩` in which adjoints
of `j`-morphisms are taken. For `j = 0` and `n = 1` its values are the homotopy categories of the
`A⟨m⟩`. For a commutative monoid `M` as a monoidal category with one object the value at `⦋m⦌` is
the category with one object and the `m`-tuples of elements of `M`: one object, one 1-morphism and
the elements of `M` as 2-morphisms. For `M = ℕ` the values at `⦋0⦌` and `⦋1⦌` differ. For a
preordered monoid and `k = 0` they are the preorders of chains, and for a symmetric monoidal
Segal space the value at `⦋m⦌` is the tuples of the value at `⦋1⦌`.
-/

namespace HigherCat.MorphismTwoCategorySanity

universe u

open CategoryTheory Simplicial Opposite

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The entry at place `i` of the index of cells. -/
def cellEntry (j N : ℕ) (i : Fin N) : SimplexCategory × SimplexCategory ⥤ SimplexCategory :=
  if (i : ℕ) + 1 < j then (Functor.const _).obj ⦋1⦌
  else if (i : ℕ) + 1 = j then CategoryTheory.Prod.fst _ _
  else if (i : ℕ) = j then CategoryTheory.Prod.snd _ _
  else (Functor.const _).obj ⦋0⦌

/-- One degree up, the first entry of the index of cells is `⦋1⦌`. -/
theorem uncons_cellIndex_succ (j : ℕ) :
    cellIndexFunctor (j + 2) (n + 1) ⋙ unconsFunctor n =
      Functor.prod' ((Functor.const _).obj ⦋1⦌) (cellIndexFunctor (j + 1) n) := by
  have h : cellEntry (j + 2) (n + 1) =
      Fin.cases ((Functor.const _).obj ⦋1⦌) (cellEntry (j + 1) n) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [cellEntry]
    | succ i => simp [cellEntry, Fin.val_succ]
  change Functor.pi' (cellEntry (j + 2) (n + 1)) ⋙ unconsFunctor n = _
  rw [h]
  rfl

/-- For the delooping the first entry of the index of cells is the simplicial one. -/
theorem uncons_cellIndex_zero :
    cellIndexFunctor 1 (n + 1) ⋙ unconsFunctor n =
      Functor.prod' (CategoryTheory.Prod.fst _ _)
        (CategoryTheory.Prod.snd _ _ ⋙ Functor.pi' fun i : Fin n =>
          if (i : ℕ) = 0 then 𝟭 _ else (Functor.const _).obj ⦋0⦌) := by
  have h : cellEntry 1 (n + 1) = Fin.cases (CategoryTheory.Prod.fst _ _)
      fun i : Fin n => CategoryTheory.Prod.snd _ _ ⋙
        if (i : ℕ) = 0 then 𝟭 _ else (Functor.const _).obj ⦋0⦌ := by
    funext i
    induction i using Fin.cases with
    | zero => simp [cellEntry]
    | succ i =>
      simp only [cellEntry, Fin.val_succ]
      simp only [Fin.cases_succ]
      by_cases hi : (i : ℕ) = 0 <;> simp [hi] <;> rfl
  change Functor.pi' (cellEntry 1 (n + 1)) ⋙ unconsFunctor n = _
  rw [h]
  rfl

/-- The isomorphism behind the comparisons: precomposition with an index is precomposition of
the Γ-object. -/
def uncurryIndexIso {J : Type*} [Category J] (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (g : J ⥤ (Fin n → SimplexCategory)) :
    (Functor.prod' ((Functor.const J).obj ⦋1⦌) g).op ⋙ (prodOpEquiv SimplexCategory).functor ⋙
        Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ A) ≅
      g.op ⋙ A.obj (1 : ℕ) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp; rfl)

/-- For `j > 0` the 2-category is that of `(j - 1)`-, `j`- and `(j + 1)`-morphisms of `A⟨1⟩`, the
bisimplicial space in which `AdmitsAdjoints j` takes its adjoints. -/
theorem morphismTwoCategory_succ (j : Fin n)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    Nonempty ((morphismTwoCategory j.succ).obj A ≅ (A.obj (1 : ℕ)).cells (j + 1) ⋙ lineHoCat) := by
  change Nonempty (Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      (cellIndexFunctor ((j : ℕ) + 2) (n + 2) ⋙ unconsFunctor (n + 1)).op ⋙
      (prodOpEquiv SimplexCategory).functor ⋙
        Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ A)) ⋙ lineHoCat ≅ _)
  rw [uncons_cellIndex_succ]
  exact ⟨Functor.isoWhiskerRight (Functor.curry.mapIso (Functor.isoWhiskerLeft _
    (uncurryIndexIso A _))) lineHoCat⟩

/-- Maps of simplicial spaces with isomorphic ends give isomorphic homotopy categories. -/
noncomputable def hoCatIso {X Y : NUpleSimplicialSpace.{u} 1} (e : X ≅ Y) :
    Cat.of (hoCat X) ≅ Cat.of (hoCat Y) where
  hom := (hoCat.map e.hom).toCatHom
  inv := (hoCat.map e.inv).toCatHom
  hom_inv_id := (congrArg Functor.toCatHom
    ((hoCat.map_comp e.hom e.inv).symm.trans
      ((congrArg hoCat.map e.hom_inv_id).trans (hoCat.map_id X))) :)
  inv_hom_id := (congrArg Functor.toCatHom
    ((hoCat.map_comp e.inv e.hom).symm.trans
      ((congrArg hoCat.map e.inv_hom_id).trans (hoCat.map_id Y))) :)

/-- An index of length one is its only entry. -/
def oneIndexIso :
    Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙ Functor.pi' (fun i : Fin 1 =>
      if (i : ℕ) = 0 then 𝟭 SimplexCategory else (Functor.const _).obj ⦋0⦌) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun k => Pi.isoMk (C := fun _ : Fin 1 => SimplexCategory)
      fun i => Fin.cases (Iso.refl (k 0)) (fun m => m.elim0) i)
    (by intro k k' f; funext i; fin_cases i; simp; rfl)

/-- The value at `⦋a⦌` of a bisimplicial space pulled back from `A` along the delooping index. -/
noncomputable def zeroSliceIso (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (q : SimplexCategory ⥤ (Fin 1 → SimplexCategory)) (a : SimplexCategoryᵒᵖ) :
    (Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      (Functor.prod' (CategoryTheory.Prod.fst _ _) (CategoryTheory.Prod.snd _ _ ⋙ q)).op ⋙
      (prodOpEquiv SimplexCategory).functor ⋙
        Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ A))).obj a ≅
      q.op ⋙ A.obj (SegalGamma.ofSimplex.obj a) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp)

/-- For `k = -1` and a symmetric monoidal `(∞, 1)`-category the value at `⦋m⦌` is the homotopy
category of `A⟨m⟩`: one object, the objects of `A` as 1-morphisms and the classes of 1-morphisms
as 2-morphisms. -/
theorem morphismTwoCategory_zero (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (a : SimplexCategoryᵒᵖ) : Nonempty (((morphismTwoCategory 0).obj A).obj a ≅
      Cat.of (hoCat (A.obj (SegalGamma.ofSimplex.obj a)))) := by
  change Nonempty ((Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      (cellIndexFunctor 1 2 ⋙ unconsFunctor 1).op ⋙
      (prodOpEquiv SimplexCategory).functor ⋙
        Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ A)) ⋙ lineHoCat).obj a ≅ _)
  rw [uncons_cellIndex_zero]
  exact ⟨hoCatIso (lineFunctor.mapIso (zeroSliceIso A _ a) ≪≫
    Functor.isoWhiskerRight (NatIso.op oneIndexIso).symm (A.obj (SegalGamma.ofSimplex.obj a)) ≪≫
    Functor.leftUnitor _)⟩

/-- A commutative monoid `M`, as a monoidal category with one object, gives the 2-category with
one object, one 1-morphism and the elements of `M` as 2-morphisms: at `⦋m⦌` the category with one
object whose endomorphisms are the `m`-tuples. -/
theorem morphismTwoCategory_deloopGamma (M : Type u) [AddCommMonoid M] (m : ℕ) :
    Nonempty ((((morphismTwoCategory 0).obj (deloopGamma.obj (AddCommMonCat.of M))).obj
      (op ⦋m⦌) : Cat.{u, u}) ≌ SingleObj (Multiplicative (Fin m → M))) := by
  obtain ⟨e⟩ := morphismTwoCategory_zero (deloopGamma.obj (AddCommMonCat.of M)) (op ⦋m⦌)
  have := (hoCat.ofNerve_isEquivalence (SingleObj (Multiplicative (Fin m → M)))).1
  exact ⟨(Cat.equivOfIso e).trans
    (hoCat.ofNerve (SingleObj (Multiplicative (Fin m → M)))).asEquivalence⟩

/-- The single object and the category of 1-morphisms differ: for `M = ℕ` the values at `⦋0⦌`
and `⦋1⦌` are not equivalent. -/
theorem morphismTwoCategory_deloopGamma_nat :
    IsEmpty ((((morphismTwoCategory 0).obj (deloopGamma.obj (AddCommMonCat.of ℕ))).obj
        (op ⦋0⦌) : Cat.{0, 0}) ≌
      (((morphismTwoCategory 0).obj (deloopGamma.obj (AddCommMonCat.of ℕ))).obj
        (op ⦋1⦌) : Cat.{0, 0})) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e₀⟩ := morphismTwoCategory_deloopGamma ℕ 0
  obtain ⟨e₁⟩ := morphismTwoCategory_deloopGamma ℕ 1
  let E := (e₀.symm.trans e).trans e₁
  have h : Subsingleton (Multiplicative (Fin 0 → ℕ)) := inferInstance
  have h' : Function.Bijective
      (E.functor.map (X := SingleObj.star (Multiplicative (Fin 0 → ℕ))) (Y := SingleObj.star _)) :=
    E.fullyFaithfulFunctor.map_bijective _ _
  have : Subsingleton (Multiplicative (Fin 1 → ℕ)) := h'.2.subsingleton
  have := congrArg (fun f : Multiplicative (Fin 1 → ℕ) => (Multiplicative.toAdd f) 0)
    (Subsingleton.elim (Multiplicative.ofAdd fun _ : Fin 1 => 0)
      (Multiplicative.ofAdd fun _ : Fin 1 => (1 : ℕ)))
  simp at this

/-- The nerve of a preorder is the nerve of it as a category. -/
def orderNerveIso (P : Type u) [Preorder P] : orderNerve P ≅ nerve P :=
  NatIso.ofComponents (fun l =>
    { hom := ↾fun c => (show Fin (l.unop.len + 1) →o P from c).monotone.functor
      inv := ↾fun F => (⟨F.obj, fun _ _ h => leOfHom (F.map (homOfLE h))⟩ : Fin (l.unop.len + 1) →o P)
      hom_inv_id := rfl
      inv_hom_id := by
        refine ConcreteCategory.hom_ext _ _ fun (F : ComposableArrows P l.unop.len) => ?_
        exact ComposableArrows.ext (C := P) (F := (show Monotone F.obj from
          fun _ _ h => leOfHom (F.map (homOfLE h))).functor) (G := F) (fun _ => rfl)
          (fun i hi => Subsingleton.elim _ _) })
    (fun _ => rfl)

/-- The homotopy category of the nerve of a preorder is the preorder. -/
noncomputable def hoCatOrderSpace (P : Type u) [Preorder P] :
    (lineHoCat.obj (orderSpace P) : Cat.{u, u}) ≌ P :=
  have := (hoCat.ofNerve_isEquivalence P).1
  (Cat.equivOfIso (hoCatIso (discreteSpace.mapIso (orderNerveIso P)))).trans
    (hoCat.ofNerve P).asEquivalence

/-- For `k = 0` and a preordered monoid `M` as a 2-category with one object, the value at `⦋m⦌`
is the preorder of chains of `m` elements: one object, the elements of `M` as 1-morphisms and the
inequalities as 2-morphisms. -/
theorem morphismTwoCategory_one_monoidNerve (M : Type u) [Monoid M] [Preorder M] (m : ℕ) :
    Nonempty ((((morphismTwoCategory (1 : Fin 2)).obj ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)))).obj (op ⦋m⦌) :
        Cat.{u, u}) ≌ MonoidChain M m) := by
  obtain ⟨e⟩ := morphismTwoCategory_succ (0 : Fin 1) ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)))
  let c : (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)).cells 1 ≅ monoidNerve M :=
    NUpleSimplicialSpace.ofBisimplicialIso 0 1 (cellIndexFunctor 1 2)
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)) (monoidNerve M)
  exact ⟨(Cat.equivOfIso ((e.app (op ⦋m⦌)) ≪≫ lineHoCat.mapIso (c.app (op ⦋m⦌)))).trans
    (hoCatOrderSpace (MonoidChain M m))⟩

/-- For a symmetric monoidal Segal space the value at `⦋m⦌` is, up to equivalence, the `m`-tuples
of the value at `⦋1⦌`: the Segal condition of a 2-category with one object. -/
theorem morphismTwoCategory_segal (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (hA : IsSymmetricMonoidal A) (m : ℕ) :
    Nonempty ((((morphismTwoCategory 0).obj A).obj (op ⦋m⦌) : Cat.{u, u}) ≌
      (Fin m → (((morphismTwoCategory 0).obj A).obj (op ⦋1⦌) : Cat.{u, u}))) := by
  obtain ⟨e⟩ := morphismTwoCategory_zero A (op ⦋m⦌)
  obtain ⟨e₁⟩ := morphismTwoCategory_zero A (op ⦋1⦌)
  have := hA.isEquivalence_hoSegalFunctor m
  exact ⟨(Cat.equivOfIso e).trans ((hoSegalFunctor A m).asEquivalence.trans
    (Equivalence.pi fun _ => (Cat.equivOfIso e₁).symm))⟩

end HigherCat.MorphismTwoCategorySanity
