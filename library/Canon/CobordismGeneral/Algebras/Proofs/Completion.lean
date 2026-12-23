import Canon.HigherCat.GammaComplete
import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingMonoid
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Completion
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HomSpaceSegal

/-!
# Completing a symmetric monoidal fold Segal space

A symmetric monoidal fold Segal space with values that need not be complete has a completion,
value by value, that is a symmetric monoidal complete fold Segal space. The completion map is
surjective on components of objects and reflects equivalence of objects.

## Main results

* `CobordismGeneral.Algebras.exists_isSymmetricMonoidalComplete_completion`
* `CobordismGeneral.Algebras.exists_π₀_mk_objMap_eq`
* `CobordismGeneral.Algebras.isEquivalentObj_of_isDwyerKanEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace CobordismGeneral.Algebras

open NUpleSimplicialSpace

/-- A symmetric monoidal (n + 1)-fold Segal space has a value-by-value completion that is a
symmetric monoidal complete (n + 1)-fold Segal space. -/
theorem exists_isSymmetricMonoidalComplete_completion {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (i : A ⟶ B),
      IsSymmetricMonoidalComplete B ∧ ∀ m, IsCompletion (i.app m) := by
  obtain ⟨B, i, hi, hp⟩ := Bridge.exists_completion_of_isNFoldSegal A hA.1
  exact ⟨B, i, ⟨⟨fun m => (hi m).2.1.1, fun m k =>
    hp m (1 : ℕ) (Fin m) (SegalGamma.segalMorphism m) (hA.2 m) k⟩, fun m => (hi m).2.1⟩, hi⟩

/-- Every object of a completion lies in the path component of an image. -/
theorem exists_π₀_mk_objMap_eq {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} {i : X ⟶ Y}
    (hi : IsCompletion i) (y : Y.Obj) :
    ∃ x : X.Obj, SSet.π₀.mk (objMap i x) = SSet.π₀.mk y := by
  obtain ⟨c, hc⟩ := hi.surjective_mapπ₀ (zeroIndex (n + 1)) (SSet.π₀.mk y)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  exact ⟨x, hc⟩

/-- In a space whose first line is a Segal space, two composition witnesses with sides in the
same components have composites in the same component. -/
theorem π₀_mk_compComposite_eq {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (hY : IsSegalSpace Y.zeroSlice) {a b c : Y.Obj} (s t : (Y.compSpace a b c).Obj)
    (h₁ : SSet.π₀.mk (objMap (Y.compFirst a b c) s) = SSet.π₀.mk (objMap (Y.compFirst a b c) t))
    (h₂ : SSet.π₀.mk (objMap (Y.compSecond a b c) s) =
      SSet.π₀.mk (objMap (Y.compSecond a b c) t)) :
    SSet.π₀.mk (objMap (Y.compComposite a b c) s) =
      SSet.π₀.mk (objMap (Y.compComposite a b c) t) := by
  have ks : IsComposite Y.zeroSlice (x := Y.objZero a) (y := Y.objZero b) (z := Y.objZero c)
      (SSet.π₀.mk (objMap (Y.compFirst a b c) t)) (SSet.π₀.mk (objMap (Y.compSecond a b c) t))
      (SSet.π₀.mk (objMap (Y.compComposite a b c) s)) := ⟨s, h₁, h₂, rfl⟩
  have kt : IsComposite Y.zeroSlice (x := Y.objZero a) (y := Y.objZero b) (z := Y.objZero c)
      (SSet.π₀.mk (objMap (Y.compFirst a b c) t)) (SSet.π₀.mk (objMap (Y.compSecond a b c) t))
      (SSet.π₀.mk (objMap (Y.compComposite a b c) t)) := ⟨t, rfl, rfl, rfl⟩
  exact (SegalComposition.existsUnique hY _ _).unique ks kt

/-- In a space whose first line is a Segal space, two composable arrows are, up to components,
the sides of a composition witness. -/
theorem exists_compWitness {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsSegalSpace X.zeroSlice) {a b c : X.Obj} (p : (X.homSpace a b).Obj)
    (q : (X.homSpace b c).Obj) :
    ∃ t : (X.compSpace a b c).Obj, SSet.π₀.mk (objMap (X.compFirst a b c) t) = SSet.π₀.mk p ∧
      SSet.π₀.mk (objMap (X.compSecond a b c) t) = SSet.π₀.mk q := by
  obtain ⟨w, ⟨t, ht₁, ht₂, -⟩, -⟩ := SegalComposition.existsUnique hX
    (x := X.objZero a) (y := X.objZero b) (z := X.objZero c) (SSet.π₀.mk p) (SSet.π₀.mk q)
  exact ⟨t, ht₁, ht₂⟩

/-- A Dwyer–Kan equivalence from a fold Segal space to a complete one reflects equivalence of
objects. -/
theorem isEquivalentObj_of_isDwyerKanEquivalence :
    ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}, IsNFoldSegal X →
      IsCompleteNFoldSegal Y → IsDwyerKanEquivalence f →
      ∀ {x y : X.Obj}, IsEquivalentObj Y (objMap f x) (objMap f y) → IsEquivalentObj X x y := by
  intro n
  induction n with
  | zero =>
    intro X Y f _ _ hf x y h
    exact (IsWeakEquivalence.bijective_mapπ₀ hf).1 h
  | succ n ih =>
    intro X Y f hX hY hf x y h
    obtain ⟨u, v, ⟨s, hs₁, hs₂, hs₃⟩, ⟨s', hs₁', hs₂', hs₃'⟩⟩ := h
    have hc := fun a b : Y.Obj => isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hY a b)
    have qeq : ∀ {a b : Y.Obj} {p q : (Y.homSpace a b).Obj},
        Quot.mk (IsEquivalentObj (Y.homSpace a b)) p = Quot.mk _ q →
          SSet.π₀.mk p = SSet.π₀.mk q := fun {a b p q} e =>
      congrArg (Quot.lift (fun r : (Y.homSpace a b).Obj => SSet.π₀.mk r)
        fun r r' hr => (hc a b r r').1 hr) e
    have lift : ∀ (a b : X.Obj) (r : (Y.homSpace (objMap f a) (objMap f b)).Obj),
        ∃ p : (X.homSpace a b).Obj,
          SSet.π₀.mk (objMap (homSpaceMap f a b) p) = SSet.π₀.mk r := by
      intro a b r
      cases n with
      | zero =>
        obtain ⟨c, hc'⟩ := (IsWeakEquivalence.bijective_mapπ₀ (hf.2 a b)).2 (SSet.π₀.mk r)
        obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
        rw [SSet.mapπ₀_mk] at hc'
        exact ⟨p, hc'⟩
      | succ n =>
        obtain ⟨p, hp⟩ := (hf.2 a b).1 r
        exact ⟨p, (hc _ _ _ _).1 hp⟩
    have hYs : IsSegalSpace Y.zeroSlice := (isCompleteSegalSpace_zeroSlice hY).1
    have hXs : IsSegalSpace X.zeroSlice := slice_first_eq_zeroSlice X ▸ hX.1 0 _
    have half : ∀ {a b : X.Obj} {p : (X.homSpace a b).Obj} {q : (X.homSpace b a).Obj}
        (s : (Y.compSpace (objMap f a) (objMap f b) (objMap f a)).Obj),
        SSet.π₀.mk (objMap (homSpaceMap f a b) p) = SSet.π₀.mk (objMap (Y.compFirst _ _ _) s) →
        SSet.π₀.mk (objMap (homSpaceMap f b a) q) = SSet.π₀.mk (objMap (Y.compSecond _ _ _) s) →
        Quot.mk (IsEquivalentObj (Y.homSpace (objMap f a) (objMap f a)))
            (objMap (Y.compComposite _ _ _) s) = Quot.mk _ (Y.idHom (objMap f a)) →
        ∃ t : (X.compSpace a b a).Obj,
          Quot.mk (IsEquivalentObj (X.homSpace a b)) (objMap (X.compFirst a b a) t) =
              Quot.mk _ p ∧
          Quot.mk (IsEquivalentObj (X.homSpace b a)) (objMap (X.compSecond a b a) t) =
              Quot.mk _ q ∧
          Quot.mk (IsEquivalentObj (X.homSpace a a)) (objMap (X.compComposite a b a) t) =
              Quot.mk _ (X.idHom a) := by
      intro a b p q s e₁ e₂ e₃
      obtain ⟨t, ht₁, ht₂⟩ := exists_compWitness hXs p q
      refine ⟨t, hoCat.class_eq_of_π₀_mk_eq ht₁, hoCat.class_eq_of_π₀_mk_eq ht₂,
        Quot.sound (ih (hX.homSpace a a) (isCompleteNFoldSegal_homSpace hY _ _) (hf.2 a a)
          ((hc _ _ _ _).2 ?_))⟩
      let t' := objMap (compSpaceMap f a b a) t
      have c₁ : objMap (Y.compFirst _ _ _) t' =
          objMap (homSpaceMap f a b) (objMap (X.compFirst a b a) t) :=
        congrArg (fun φ => objMap φ t) (compSpaceMap_comp_compFirst f a b a)
      have c₂ : objMap (Y.compSecond _ _ _) t' =
          objMap (homSpaceMap f b a) (objMap (X.compSecond a b a) t) :=
        congrArg (fun φ => objMap φ t) (compSpaceMap_comp_compSecond f a b a)
      have c₃ : objMap (Y.compComposite _ _ _) t' =
          objMap (homSpaceMap f a a) (objMap (X.compComposite a b a) t) :=
        congrArg (fun φ => objMap φ t) (compSpaceMap_comp_compComposite f a b a)
      have u₁ : SSet.π₀.mk (objMap (Y.compFirst _ _ _) t') =
          SSet.π₀.mk (objMap (Y.compFirst _ _ _) s) :=
        (congrArg SSet.π₀.mk c₁).trans ((congrArg
          (SSet.mapπ₀ ((homSpaceMap f a b).app (op (zeroIndex n)))) ht₁).trans e₁)
      have u₂ : SSet.π₀.mk (objMap (Y.compSecond _ _ _) t') =
          SSet.π₀.mk (objMap (Y.compSecond _ _ _) s) :=
        (congrArg SSet.π₀.mk c₂).trans ((congrArg
          (SSet.mapπ₀ ((homSpaceMap f b a).app (op (zeroIndex n)))) ht₂).trans e₂)
      have u₃ : SSet.π₀.mk (objMap (Y.compComposite _ _ _) t') =
          SSet.π₀.mk (objMap (Y.compComposite _ _ _) s) :=
        π₀_mk_compComposite_eq hYs t' s u₁ u₂
      rw [← c₃, objMap_homSpaceMap_idHom f a]
      exact u₃.trans (qeq e₃)
    obtain ⟨p, hp⟩ := lift x y (objMap (Y.compFirst _ _ _) s)
    obtain ⟨q, hq⟩ := lift y x (objMap (Y.compSecond _ _ _) s)
    refine ⟨Quot.mk _ p, Quot.mk _ q, half s hp hq hs₃, half s' ?_ ?_ hs₃'⟩
    · exact hq.trans (qeq (hs₂.trans hs₁'.symm))
    · exact hp.trans (qeq (hs₁.trans hs₂'.symm))

end CobordismGeneral.Algebras
