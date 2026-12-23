import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Localization
import Canon.Lemmas.ComplementaryLemmas.LocalizationOverBase
import Canon.Lemmas.ComplementaryLemmas.SymmetricCoherence.Standard
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Underlying
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Nonempty sets in the category of operators

In the category of operators `Set^⊗` of the category of sets, a morphism out of a sequence of
nonempty sets goes to a sequence of nonempty sets. Hence if each of a class `W` of maps of sets has
a nonempty source whenever its target is nonempty, so has each edge of `W^⊗`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial SSet

noncomputable section

namespace ComplementaryLemmas.NonemptyMembers

/-- An ordered product of sets is nonempty if and only if its factors are. -/
theorem nonempty_listTensor_iff {I : Type*} {X : I → Type} (l : List I) :
    Nonempty (listTensor X l) ↔ ∀ i ∈ l, Nonempty (X i) := by
  induction l with
  | nil => exact ⟨fun _ _ h => by simp at h, fun _ => ⟨PUnit.unit⟩⟩
  | cons i l ih =>
    rw [List.forall_mem_cons, ← ih]
    exact ⟨fun ⟨x⟩ => ⟨⟨(x : X i × listTensor X l).1⟩, ⟨(x : X i × listTensor X l).2⟩⟩,
      fun ⟨⟨x⟩, ⟨y⟩⟩ => ⟨((x, y) : X i × listTensor X l)⟩⟩

/-- The category of operators of the category of sets. -/
abbrev SetOperators : Type 1 := SymmetricOperators Type

/-- All members of a sequence of sets are nonempty. -/
def AllNonempty (X : SetOperators) : Prop := ∀ i, Nonempty (X.obj i)

theorem AllNonempty.of_hom {X Y : SetOperators} (h : AllNonempty X) (f : X ⟶ Y) :
    AllNonempty Y := fun j => ((nonempty_listTensor_iff _).2 fun i _ => h i).map (f.comp j)

/-- A map from a sequence of sets to its member with number `i`. -/
def toMember {n : ℕ} (X : Fin n → Type) (i : Fin n) :
    (⟨n, X⟩ : SetOperators) ⟶ ⟨1, fun _ => X i⟩ :=
  ⟨FinPointed.proj n i, fun j => TypeCat.ofHom fun x =>
    ((nonempty_listTensor_iff _).1 ⟨x⟩ i (mem_fibreList.2 (by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact if_pos rfl))).some⟩

variable (P : ObjectProperty SetOperators)

/-- The structure map of the nerve of a full subcategory of the category of operators. -/
def proj : nerve P.FullSubcategory ⟶ finPointedNerve.{1} where
  app n := ↾fun x => ULift.up (x ⋙ P.ι ⋙ SymmetricOperators.forget Type)

variable {P}

/-- An edge of the underlying category lies over an identity: if the product of the sets that it
maps is nonempty, then all of them are. -/
theorem allNonempty_of_comp (w : (underlyingCategory (proj P)) _⦋1⦌)
    (h : ∀ j, Nonempty (fibreTensor (P.ι.map ((underlyingι (proj P)).app _ w).hom).base
      (((underlyingι (proj P)).app _ w).obj 0).obj.obj j)) :
    AllNonempty (((underlyingι (proj P)).app _ w).obj 0).obj := by
  have e := congrArg ULift.down
    (FoundationalLemmas.LocalizationFibre.app_underlyingι (proj P) w)
  generalize (underlyingι (proj P)).app _ w = a at h e
  obtain ⟨⟨⟨n, X⟩, hX⟩, ⟨⟨m, Y⟩, hY⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective a
  obtain rfl : n = 1 := congrArg (fun z : ComposableArrows FinPointed 1 => (z.obj 0 : ℕ)) e
  obtain rfl : m = 1 := congrArg (fun z : ComposableArrows FinPointed 1 => (z.obj 1 : ℕ)) e
  have hf : (P.ι.map f).base = 𝟙 (FinPointed.of 1) :=
    (Functor.congr_hom e (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).trans (by simp; rfl)
  exact fun i => (nonempty_listTensor_iff _).1 (h i) i
    (mem_fibreList.2 (congrArg (fun g => g.hom.toFun (some i)) hf))

/-- If the targets of the edges in `W` are nonempty only if the sources are, then the same holds
for the edges in `W^⊗`. -/
theorem allNonempty_source (hP : ∀ X, P X) {W : (underlyingCategory (proj P)) _⦋1⦌ → Prop}
    (hW : ∀ w, W w → ∀ j, Nonempty ((((underlyingι (proj P)).app _ w).obj 1).obj.obj j) →
      Nonempty (fibreTensor (P.ι.map ((underlyingι (proj P)).app _ w).hom).base
        (((underlyingι (proj P)).app _ w).obj 0).obj.obj j))
    {X Y : P.FullSubcategory} {f : X ⟶ Y}
    (hf : IsTensorWeakEquivalence (proj P) W (ComposableArrows.mk₁ f)) (hY : AllNonempty Y.obj) :
    AllNonempty X.obj := by
  obtain ⟨⟨n, X⟩, hX⟩ := X
  obtain ⟨m, hm, hall⟩ := hf
  obtain rfl : n = m := congrArg (fun z : finPointedNerve.{1} _⦋1⦌ => (z.down.obj 0 : ℕ)) hm
  intro i
  obtain ⟨c, c', w, σ, σ', hc, -, hcp, -, hw, hσ₂, hσ₀, hσ₂', hσ₀', hσ₁⟩ := hall i
  have obj {u v : ComposableArrows P.FullSubcategory 1} (h : u = v) (j : Fin 2) :
      u.obj j = v.obj j := congrArg (fun z => z.obj j) h
  have h₁ : AllNonempty (σ.obj 1).obj := (congrArg (fun Z => AllNonempty Z.obj) (obj hσ₂ 1)).mpr hY
  have h₂ : AllNonempty (σ'.obj 2).obj :=
    (congrArg (fun Z => AllNonempty Z.obj) (obj hσ₁ 1)).mp (h₁.of_hom (P.ι.map (σ.map' 1 2)))
  have h₃ : AllNonempty (σ'.obj 1).obj :=
    (congrArg (fun Z => AllNonempty Z.obj) (obj hσ₀' 0)).mpr
      (allNonempty_of_comp w fun j => hW w hw j
        ((congrArg (fun Z => AllNonempty Z.obj) (obj hσ₀' 1)).mp h₂ j))
  have h₄ : AllNonempty (c.obj 1).obj := (congrArg (fun Z => AllNonempty Z.obj) (obj hσ₂' 1)).mp h₃
  let t : (nerve P.FullSubcategory) _⦋1⦌ :=
    ComposableArrows.mk₁ (P.homMk (X := ⟨⟨n, X⟩, hX⟩) (Y := ⟨_, hP _⟩) (toMember X i))
  have ht : (proj P).app _ t = finStarEdge (FinPointed.proj n i) :=
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  have hs : (nerve P.FullSubcategory).δ 1 t = (nerve P.FullSubcategory).δ 1 c :=
    ComposableArrows.ext₀ (((obj hσ₂ 0).symm.trans (obj hσ₁ 0)).trans (obj hσ₂' 0))
  obtain ⟨τ, hτ₂, hτ₁, -⟩ :=
    ((FoundationalLemmas.LocalizationFibre.isCocartesianEdge_iff _ _).1 hc).exists_two_simplex
      t hs (finPointedNerve.σ 1 ((proj P).app _ c)) (δ_comp_σ_succ_apply 1 _)
      ((δ_comp_σ_self_apply 1 _).trans (hcp.trans ht.symm))
  have h₅ : AllNonempty (τ.obj 2).obj := AllNonempty.of_hom
    ((congrArg (fun Z => AllNonempty Z.obj) (obj hτ₂ 1)).mpr h₄) (P.ι.map (τ.map' 1 2))
  exact ((congrArg (fun Z => AllNonempty Z.obj) (obj hτ₁ 1)).mp h₅) (0 : Fin 1)

/-- Whether all members of a sequence of sets are nonempty, as a functor. -/
def truth : SetOperators ⥤ Type where
  obj X := PLift (AllNonempty X)
  map f := TypeCat.ofHom fun h => ⟨h.down.of_hom f⟩

/-- If the targets of the edges in `W` are nonempty only if the sources are, then the same holds
for all morphisms that a localization at `W` inverts. -/
theorem allNonempty_of_isInvertibleEdge (hP : ∀ X, P X)
    {W : (underlyingCategory (proj P)) _⦋1⦌ → Prop}
    (hW : ∀ w, W w → ∀ j, Nonempty ((((underlyingι (proj P)).app _ w).obj 1).obj.obj j) →
      Nonempty (fibreTensor (P.ι.map ((underlyingι (proj P)).app _ w).hom).base
        (((underlyingι (proj P)).app _ w).obj 0).obj.obj j))
    (L : SymmetricMonoidalLocalization (proj P) W) {X Y : P.FullSubcategory} (f : X ⟶ Y)
    (hf : L.total.IsInvertibleEdge (L.loc.app _ (ComposableArrows.mk₁ f)))
    (hY : AllNonempty Y.obj) : AllNonempty X.obj := by
  have : Quasicategory L.total :=
    quasicategory_of_innerFibrations_finPointedNerve L.proj L.isIsofibration.1
  have h := isInvertibleEdge_of_isLocalizationAt L.isLocalization (nerveMap (P.ι ⋙ truth))
    (fun e he => by
      obtain ⟨A, B, g, rfl⟩ := ComposableArrows.mk₁_surjective e
      have : IsIso ((P.ι ⋙ truth).map g) :=
        ⟨TypeCat.ofHom fun h => ⟨allNonempty_source hP hW he h.down⟩, rfl, rfl⟩
      rw [InfinityCat.nerveMap_app_mk₁]
      exact isInvertibleEdge_nerve_mk₁ _) hf
  rw [InfinityCat.nerveMap_app_mk₁] at h
  have := isIso_of_isInvertibleEdge_nerve_mk₁ _ h
  exact ((inv ((P.ι ⋙ truth).map f)) ⟨hY⟩).down

end ComplementaryLemmas.NonemptyMembers
