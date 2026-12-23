/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.CohomologyNotions.StableColimit
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Finite free modules over a sequence of rings

For a sequence of commutative rings `A n` with colimit `B`, the colimit of the categories of finite
free modules over the rings `A n`, as stable systems along the extension of scalars, is the category
of finite free modules over `B`.  The modules are given by finite bases, and the maps by matrices.

## Main definitions and results

* `CategoryTheory.StableSystemCat.extendMat`: the extension of scalars.
* `CategoryTheory.StableSystemCat.isEquivalence_lift_matColimitIso`
-/

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.StableSystemCat

section

variable {S T : Type} [CommRing S] [CommRing T]

set_option backward.isDefEq.respectTransparency.types false in
attribute [local instance] FintypeCat.fintype in
/-- The extension of scalars of finite free modules, given by matrices. -/
def extendMat (f : S →+* T) : Mat S ⥤ Mat T where
  obj X := X
  map {X Y} M := (show Matrix X Y S from M).map f
  map_id X := by
    classical
    exact Matrix.map_one f f.map_zero f.map_one
  map_comp M N := Matrix.map_mul (L := M) (M := N)

instance (f : S →+* T) : (extendMat f).Additive where
  map_add := Matrix.map_add f f.map_add _ _

/-- Extension of scalars along a composite. -/
def extendMatComp {U : Type} [CommRing U] (f : S →+* T) (g : T →+* U) (h : S →+* U)
    (e : g.comp f = h) : extendMat h ≅ extendMat f ⋙ extendMat g :=
  NatIso.ofComponents (fun X => @Iso.refl (Mat U) _ X) fun {X Y} M => by
    subst e
    exact (@Category.comp_id (Mat U) _ X Y _).trans (@Category.id_comp (Mat U) _ X Y _).symm

end

section

variable (A : ℕ ⥤ CommRingCat.{0})

/-- The extension of scalars from one ring of a sequence to the next. -/
abbrev matStep (n : ℕ) : Mat (A.obj n) ⥤ Mat (A.obj (n + 1)) :=
  extendMat (A.map (homOfLE n.le_succ)).hom

variable {A} {X Y : StableSystemCat ℤ (C := fun n => Mat (A.obj n)) (matStep A)}

/-- The extension of scalars over two steps. -/
theorem extendMat_map_extendMat_map {k m : ℕ} (h : k < m) {V W : Mat (A.obj k)} (M : V ⟶ W) :
    (extendMat (A.map (homOfLE h)).hom).map ((matStep A k).map M) =
      (extendMat (A.map (homOfLE h.le)).hom).map M := by
  have e : (A.map (homOfLE h)).hom.comp (A.map (homOfLE k.le_succ)).hom =
      (A.map (homOfLE h.le)).hom := by
    rw [← CommRingCat.hom_comp, ← A.map_comp]
    rfl
  rw [← e]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Maps of members that agree over a later ring give one map of systems. -/
theorem extendHom_eq_of_map_eq {m n : ℕ} (h : n ≤ m) (hX : StableSystem.start X ≤ n)
    (hY : StableSystem.start Y ≤ n) {M N : StableSystem.obj X n ⟶ StableSystem.obj Y n}
    (e : (extendMat (A.map (homOfLE h)).hom).map M = (extendMat (A.map (homOfLE h)).hom).map N) :
    extendHom (R := ℤ) hX hY M = extendHom hX hY N := by
  induction h using Nat.decreasingInduction with
  | self =>
    congr 1
    have h : (A.map (homOfLE (le_refl m))).hom = RingHom.id _ := congrArg _ (A.map_id m)
    rw [h] at e
    exact e
  | of_succ k hk ih =>
    rw [extendHom_succ hX hY M, extendHom_succ hX hY N]
    refine ih _ _ ?_
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      extendMat_map_extendMat_map, extendMat_map_extendMat_map, e]

variable {c : Cocone A}

variable (c) in
/-- The extension of scalars to the colimit. -/
abbrev matColimit (n : ℕ) : Mat (A.obj n) ⥤ Mat c.pt :=
  extendMat (c.ι.app n).hom

variable (c) in
/-- The extensions of scalars to the colimit are compatible. -/
def matColimitIso (n : ℕ) : matColimit c n ≅ matStep A n ⋙ matColimit c (n + 1) :=
  extendMatComp _ _ _ (congrArg CommRingCat.Hom.hom (c.w (homOfLE n.le_succ)))

/-- A matrix over a later ring in the colimit. -/
theorem matColimit_map_eq {k m : ℕ} (h : k ≤ m) {V W : Mat (A.obj k)} (M : V ⟶ W) :
    (matColimit c m).map ((extendMat (A.map (homOfLE h)).hom).map M) = (matColimit c k).map M :=
  congrArg (fun f : A.obj k →+* c.pt => (show Matrix V W _ from M).map f)
    (congrArg CommRingCat.Hom.hom (c.w (homOfLE h)))

/-- The comparison of the values at a member and the next one. -/
theorem valueIso_matColimitIso_succ (X : StableSystem (matStep A)) {k : ℕ} (hX : X.start ≤ k)
    (hX' : X.start ≤ k + 1) : valueIso (matColimitIso c) X hX' =
      valueIso (matColimitIso c) X hX ≪≫ (matColimit c (k + 1)).mapIso (X.iso k hX) :=
  (valueIso_succ _ _ hX hX').trans (congrArg (_ ≪≫ ·) (Iso.refl_trans _))

set_option backward.isDefEq.respectTransparency false in
/-- A map over the colimit that is given by a matrix over a later ring comes from a map of systems. -/
theorem exists_lift_map_eq {m n : ℕ} (h : n ≤ m) (hX : StableSystem.start X ≤ n)
    (hY : StableSystem.start Y ≤ n)
    (φ : (lift (matColimitIso c)).obj X ⟶ (lift (matColimitIso c)).obj Y)
    {K : (extendMat (A.map (homOfLE h)).hom).obj (StableSystem.obj X n) ⟶
      (extendMat (A.map (homOfLE h)).hom).obj (StableSystem.obj Y n)}
    (hK : (matColimit c m).map K = (valueIso (matColimitIso c) X hX).inv ≫ φ ≫
      (valueIso (matColimitIso c) Y hY).hom) :
    ∃ f, (lift (matColimitIso c)).map f = φ := by
  induction h using Nat.decreasingInduction with
  | self =>
    refine ⟨extendHom hX hY K, ?_⟩
    rw [lift_map_extendHom, valueMap, ← Category.assoc, Iso.comp_inv_eq]
    exact ((Iso.inv_comp_eq _).1 hK.symm).symm
  | of_succ k hk ih =>
    let a := (extendMat (A.map (homOfLE hk)).hom).map (StableSystem.iso X k hX).inv
    let b := (extendMat (A.map (homOfLE hk)).hom).map (StableSystem.iso Y k hY).hom
    refine ih (K := a ≫ K ≫ b) (hX.trans k.le_succ) (hY.trans k.le_succ) ?_
    have ha := matColimit_map_eq (c := c) hk (StableSystem.iso X k hX).inv
    have hb := matColimit_map_eq (c := c) hk (StableSystem.iso Y k hY).hom
    rw [Functor.map_comp, Functor.map_comp, hK, valueIso_matColimitIso_succ _ hX,
      valueIso_matColimitIso_succ _ hY, ha, hb]
    simp

/-- Finitely many elements of the colimit come from one late ring. -/
theorem exists_map_ι_eq (hc : IsColimit c) (n : ℕ) {V : Type} [Finite V] (M : V → c.pt) :
    ∃ (m : ℕ) (_ : n ≤ m) (K : V → A.obj m), ∀ i, c.ι.app m (K i) = M i := by
  choose k y hy using fun i => Concrete.isColimit_exists_rep A hc (M i)
  obtain ⟨m, hm⟩ := (Set.finite_range k).bddAbove
  have hk i : k i ≤ max n m := (hm ⟨i, rfl⟩).trans (le_max_right _ _)
  refine ⟨max n m, le_max_left _ _, fun i => A.map (homOfLE (hk i)) (y i), fun i => ?_⟩
  rw [← hy i, ← c.w (homOfLE (hk i))]
  rfl

/-- Finitely many elements of a ring that are equal in the colimit are equal in one late ring. -/
theorem exists_map_eq_of_ι_eq (hc : IsColimit c) {n : ℕ} {V : Type} [Finite V] {M N : V → A.obj n}
    (e : ∀ i, c.ι.app n (M i) = c.ι.app n (N i)) :
    ∃ (m : ℕ) (h : n ≤ m), ∀ i, A.map (homOfLE h) (M i) = A.map (homOfLE h) (N i) := by
  choose k f g hk using fun i => Concrete.isColimit_exists_of_rep_eq A hc _ _ (e i)
  obtain ⟨m, hm⟩ := (Set.finite_range k).bddAbove
  have hk' i : k i ≤ max n m := (hm ⟨i, rfl⟩).trans (le_max_right _ _)
  refine ⟨max n m, le_max_left _ _, fun i => ?_⟩
  have h (x : A.obj n) : A.map (homOfLE (le_max_left n m)) x =
      A.map (homOfLE (hk' i)) (A.map (f i) x) := by
    rw [← ConcreteCategory.comp_apply, ← A.map_comp]
    rfl
  rw [h, h, hk i, Subsingleton.elim (g i) (f i)]

set_option backward.isDefEq.respectTransparency false in
/-- **Finite free modules over a sequence of rings.** The colimit of the categories of finite free
modules over the rings is the category of finite free modules over their colimit. -/
theorem isEquivalence_lift_matColimitIso (hc : IsColimit c) :
    (lift (R := ℤ) (matColimitIso c)).IsEquivalence where
  faithful := ⟨fun {X Y} f f' h => by
    obtain ⟨m, hm⟩ := exists_eq_extendHom f
    obtain ⟨m', hm'⟩ := exists_eq_extendHom f'
    obtain ⟨n, hn, hn', hX, hY⟩ : ∃ n, m ≤ n ∧ m' ≤ n ∧ StableSystem.start X ≤ n ∧
      StableSystem.start Y ≤ n := ⟨m + m' + StableSystem.start X + StableSystem.start Y, by omega⟩
    obtain ⟨M, rfl⟩ := hm n hn hX hY
    obtain ⟨N, rfl⟩ := hm' n hn' hX hY
    rw [lift_map_extendHom, lift_map_extendHom, valueMap, valueMap, cancel_epi, cancel_mono] at h
    have (V : Mat (A.obj n)) : Finite V := inferInstanceAs (Finite (V : FintypeCat))
    obtain ⟨k, hk, e⟩ := exists_map_eq_of_ι_eq hc
      (V := StableSystem.obj X n × StableSystem.obj Y n)
      (M := fun i => M i.1 i.2) (N := fun i => N i.1 i.2) fun i => congrFun (congrFun h i.1) i.2
    exact extendHom_eq_of_map_eq hk hX hY (funext fun i => funext fun j => e (i, j))⟩
  full := ⟨fun {X Y} φ => by
    obtain ⟨n, hX, hY⟩ : ∃ n, StableSystem.start X ≤ n ∧ StableSystem.start Y ≤ n :=
      ⟨_, le_max_left _ _, le_max_right _ _⟩
    let M := (valueIso (matColimitIso c) X hX).inv ≫ φ ≫ (valueIso (matColimitIso c) Y hY).hom
    have (V : Mat (A.obj n)) : Finite V := inferInstanceAs (Finite (V : FintypeCat))
    obtain ⟨k, hk, K, e⟩ := exists_map_ι_eq hc n
      (V := StableSystem.obj X n × StableSystem.obj Y n) fun i => M i.1 i.2
    exact exists_lift_map_eq hk hX hY φ (K := fun i j => K (i, j))
      (funext fun i => funext fun j => e (i, j))⟩
  essSurj := ⟨fun X => ⟨(ofLevel ℤ (matStep A) 0).obj X,
    ⟨(ofLevelLift (R := ℤ) (matColimitIso c) 0).app (show Mat (A.obj 0) from X)⟩⟩⟩

end

end CategoryTheory.StableSystemCat

end
