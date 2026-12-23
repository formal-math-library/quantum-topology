/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links2.PseudoColimit.Total
import Canon.Lemmas.SatakeTheory.CohomologyNotions.StableColimit
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# Stable systems and the pseudocolimit of a sequence

The cocartesian morphisms of the total category of a sequence of categories admit a calculus of left
fractions, since any two levels lie below a third one.  A morphism of the pseudocolimit between
members of two stable systems is therefore a morphism between later members, so the category of
stable systems is the pseudocolimit.

## Main definitions and results

* `CategoryTheory.StableSystemCat.toPseudoColimit`: the functor that sends a system to its members.
* `CategoryTheory.StableSystemCat.isEquivalence_toPseudoColimit`: it is an equivalence.
-/

noncomputable section

universe w v u

open CategoryTheory Bicategory Published2 Published2.PseudoColimit Pseudofunctor.Grothendieck

namespace CategoryTheory.StableSystemCat

section Fractions

variable {F : LocallyDiscrete ℕ ⥤ᵖ Cat.{v, u}}

/-- A morphism from the source of a cocartesian one to a later level factors through it. -/
theorem exists_factor {a b c : ∫ F} {φ : a ⟶ b} (h : cocartesian (forget F) φ) (ψ : a ⟶ c)
    (hbc : b.base ≤ c.base) : ∃ χ : b ⟶ c, φ ≫ χ = ψ := by
  have : (forget F).IsStronglyCocartesian φ.base φ := h
  have : (forget F).IsHomLift ψ.base ψ := IsHomLift.map (forget F) ψ
  obtain ⟨χ, ⟨_, hχ⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property (forget F) φ.base φ
    (homOfLE hbc) ψ.base (Subsingleton.elim _ _) ψ
  exact ⟨χ, hχ⟩

/-- It does so in one way. -/
theorem factor_ext {a b c : ∫ F} {φ : a ⟶ b} (h : cocartesian (forget F) φ) {χ χ' : b ⟶ c}
    (e : φ ≫ χ = φ ≫ χ') : χ = χ' := by
  have : (forget F).IsStronglyCocartesian φ.base φ := h
  have : (forget F).IsHomLift χ.base χ := IsHomLift.map (forget F) χ
  have : (forget F).IsHomLift χ.base χ' := by
    rw [Subsingleton.elim χ.base χ'.base]
    exact IsHomLift.map (forget F) χ'
  exact Functor.IsStronglyCocartesian.ext (forget F) φ.base φ χ.base e

instance : (cocartesian (forget F)).HasLeftCalculusOfFractions where
  id_mem a := by
    have := IsHomLift.map (forget F) (𝟙 a)
    exact Functor.IsStronglyCocartesian.of_isIso (forget F) _ _
  comp_mem φ ψ hφ hψ := by
    have : (forget F).IsStronglyCocartesian ((forget F).map φ) φ := hφ
    have : (forget F).IsStronglyCocartesian ((forget F).map ψ) ψ := hψ
    change (forget F).IsStronglyCocartesian ((forget F).map (φ ≫ ψ)) (φ ≫ ψ)
    rw [Functor.map_comp]
    infer_instance
  exists_leftFraction {a b} φ := by
    let f : b.base ⟶ max φ.X'.base (max a.base b.base) := homOfLE (by simp)
    obtain ⟨χ, hχ⟩ := exists_factor φ.hs (φ.f ≫ PseudoColimit.lift f b.fiber) (by simp)
    exact ⟨⟨χ, PseudoColimit.lift f b.fiber, cocartesian_lift f b.fiber⟩, hχ.symm⟩
  ext _ _ c _ _ s hs e := ⟨c, 𝟙 c, by
    have := IsHomLift.map (forget F) (𝟙 c)
    exact Functor.IsStronglyCocartesian.of_isIso (forget F) _ _, by rw [factor_ext hs e]⟩

end Fractions

section Systems

variable (F : LocallyDiscrete ℕ ⥤ᵖ Cat.{v, u})

/-- The functor from one level of a sequence of categories to the next. -/
abbrev step (n : ℕ) : F.obj ⟨n⟩ ⥤ F.obj ⟨n + 1⟩ :=
  (F.map (homOfLE n.le_succ).toLoc).toFunctor

/-- The functor from the total category to the pseudocolimit. -/
abbrev toColimit : ∫ F ⥤ PseudoColimit F :=
  (cocartesian (forget F)).Q

instance : (toColimit F).IsLocalization (cocartesian (forget F)) :=
  inferInstanceAs ((cocartesian (forget F)).Q.IsLocalization _)

/-- The functors from the levels to the pseudocolimit are compatible. -/
def levelIso (n : ℕ) :
    inclusion F n ⋙ toColimit F ≅ step F n ⋙ inclusion F (n + 1) ⋙ toColimit F :=
  NatIso.ofComponents (fun x => @asIso _ _ _ _
      ((toColimit F).map (PseudoColimit.lift (homOfLE n.le_succ) x))
      ((cocartesian (forget F)).Q_inverts _ (cocartesian_lift _ x)))
    fun k => ((toColimit F).map_comp _ _).symm.trans
      ((congrArg (toColimit F).map (vertical_comp_lift (homOfLE n.le_succ) k)).trans
        ((toColimit F).map_comp _ _))

variable {F}

/-- The morphism of the total category given by a morphism from the image of an object. -/
def next {n : ℕ} {x : F.obj ⟨n⟩} {y : F.obj ⟨n + 1⟩} (k : (step F n).obj x ⟶ y) :
    (⟨n, x⟩ : ∫ F) ⟶ ⟨n + 1, y⟩ :=
  ⟨homOfLE n.le_succ, k⟩

theorem cocartesian_next {n : ℕ} {x : F.obj ⟨n⟩} {y : F.obj ⟨n + 1⟩} (e : (step F n).obj x ≅ y) :
    cocartesian (forget F) (next e.hom) :=
  have : IsIso (next e.hom).fiber := inferInstanceAs (IsIso e.hom)
  cocartesian_of_isIso _

theorem vertical_comp_next {n : ℕ} {x x' : F.obj ⟨n⟩} {y y' : F.obj ⟨n + 1⟩}
    {k : (step F n).obj x ⟶ y} {k' : (step F n).obj x' ⟶ y'} {f : x ⟶ x'} {g : y ⟶ y'}
    (h : (step F n).map f ≫ k' = k ≫ g) :
    vertical n f ≫ next k' = next k ≫ vertical (n + 1) g := by
  rw [← lift_comp_vertical (next k'), ← Category.assoc]
  refine (congrArg (· ≫ vertical (n + 1) k') (vertical_comp_lift (homOfLE n.le_succ) f)).trans ?_
  rw [comp_vertical, comp_vertical, comp_vertical]
  exact congrArg (Hom.mk (homOfLE n.le_succ)) ((congrArg (· ≫ k') (Category.id_comp _)).trans h)

variable {A B : StableSystem (step F)} {n : ℕ}

/-- The morphism of the total category from a member of a system to a later one. -/
def track (A : StableSystem (step F)) {n : ℕ} (hA : A.start ≤ n) {m : ℕ} (h : n ≤ m) :
    (⟨n, A.obj n⟩ : ∫ F) ⟶ ⟨m, A.obj m⟩ :=
  Nat.leRec (motive := fun m _ => (⟨n, A.obj n⟩ : ∫ F) ⟶ ⟨m, A.obj m⟩) (𝟙 _)
    (fun m h φ => φ ≫ next (A.iso m (hA.trans h)).hom) h

theorem track_self (hA : A.start ≤ n) : track A hA le_rfl = 𝟙 _ :=
  Nat.leRec_self _ _

theorem track_succ (hA : A.start ≤ n) {m : ℕ} (h : n ≤ m) :
    track A hA (h.trans m.le_succ) = track A hA h ≫ next (A.iso m (hA.trans h)).hom :=
  Nat.leRec_succ _ _ h

theorem cocartesian_track (hA : A.start ≤ n) {m : ℕ} (h : n ≤ m) :
    cocartesian (forget F) (track A hA h) := by
  induction m, h using Nat.le_induction with
  | base => rw [track_self]; exact MorphismProperty.id_mem _ _
  | succ m h ih =>
    rw [track_succ hA h]
    exact MorphismProperty.comp_mem _ _ _ ih (cocartesian_next _)

/-- The morphisms between the members are natural for compatible families. -/
theorem vertical_comp_track {f : ∀ i, A.obj i ⟶ B.obj i} (hf : A.CompatibleFrom B n f)
    (hA : A.start ≤ n) (hB : B.start ≤ n) {m : ℕ} (h : n ≤ m) :
    vertical n (f n) ≫ track B hB h = track A hA h ≫ vertical m (f m) := by
  induction m, h using Nat.le_induction with
  | base => rw [track_self, track_self, Category.comp_id, Category.id_comp]
  | succ m h ih =>
    rw [track_succ hA h, track_succ hB h, ← Category.assoc, ih, Category.assoc, Category.assoc,
      vertical_comp_next (hf m h (hA.trans h) (hB.trans h))]

set_option backward.isDefEq.respectTransparency false in
/-- The values at the members of a system are compared by the morphisms between the members. -/
theorem valueIso_comp_track (hA : A.start ≤ n) {m : ℕ} (h : n ≤ m) :
    (valueIso (levelIso F) A hA).hom ≫ (toColimit F).map (track A hA h) =
      (valueIso (levelIso F) A (hA.trans h)).hom := by
  induction m, h using Nat.le_induction with
  | base =>
    exact (congrArg (_ ≫ ·) ((congrArg (toColimit F).map (track_self hA)).trans
      ((toColimit F).map_id _))).trans (Category.comp_id _)
  | succ m h ih =>
    rw [track_succ hA h, Functor.map_comp, valueIso_succ _ _ (hA.trans h)]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ih).trans ?_)
    refine congrArg (_ ≫ ·) ?_
    rw [← lift_comp_vertical (next _), Functor.map_comp]
    rfl

variable {R : Type w} [CommRing R] [∀ n : ℕ, Preadditive (F.obj ⟨n⟩)]
  [∀ n : ℕ, Linear R (F.obj ⟨n⟩)] [∀ n, (step F n).Additive] [∀ n, (step F n).Linear R]

variable (F R) in
/-- The functor from the stable systems to the pseudocolimit. -/
abbrev toPseudoColimit : StableSystemCat R (step F) ⥤ PseudoColimit F :=
  lift (levelIso F)

set_option backward.isDefEq.respectTransparency false in
instance : (toPseudoColimit F R).Faithful where
  map_injective {A B} f f' h := by
    obtain ⟨φ, rfl⟩ := exists_germ_eq f
    obtain ⟨φ', rfl⟩ := exists_germ_eq f'
    obtain ⟨m, hm⟩ := φ.2
    obtain ⟨m', hm'⟩ := φ'.2
    obtain ⟨n, hn, hn', hA, hB⟩ : ∃ n, m ≤ n ∧ m' ≤ n ∧ StableSystem.start A ≤ n ∧
      StableSystem.start B ≤ n := ⟨m + m' + StableSystem.start A + StableSystem.start B, by omega⟩
    have hφ : StableSystem.CompatibleFrom A B n φ.1 := fun i hi => hm i (hn.trans hi)
    have hφ' : StableSystem.CompatibleFrom A B n φ'.1 := fun i hi => hm' i (hn'.trans hi)
    rw [germ_eq_extendHom hA hB hφ, germ_eq_extendHom hA hB hφ', lift_map_extendHom,
      lift_map_extendHom, valueMap, valueMap, cancel_epi, cancel_mono] at h
    obtain ⟨Z, s, hs, e⟩ := (MorphismProperty.map_eq_iff_postcomp (toColimit F)
      (cocartesian (forget F)) (vertical n (φ.1 n)) (vertical n (φ'.1 n))).1 h
    have hZ : n ≤ Z.base := leOfHom s.base
    obtain ⟨χ, hχ⟩ := exists_factor hs (track B hB hZ) le_rfl
    refine germ_eq_of_eq (hA.trans hZ) (hB.trans hZ) (fun i hi => hφ i (hZ.trans hi))
      (fun i hi => hφ' i (hZ.trans hi)) ((existsUnique_vertical _ rfl).unique rfl
        (factor_ext (cocartesian_track hA hZ) ?_))
    rw [← vertical_comp_track hφ hA hB hZ, ← vertical_comp_track hφ' hA hB hZ, ← hχ,
      reassoc_of% e]

set_option backward.isDefEq.respectTransparency false in
instance : (toPseudoColimit F R).Full where
  map_surjective {A B} φ := by
    obtain ⟨n, hA, hB⟩ : ∃ n, StableSystem.start A ≤ n ∧ StableSystem.start B ≤ n :=
      ⟨_, le_max_left _ _, le_max_right _ _⟩
    obtain ⟨ψ, hψ⟩ := Localization.exists_leftFraction (toColimit F) (cocartesian (forget F))
      ((valueIso (levelIso F) A hA).inv ≫ φ ≫ (valueIso (levelIso F) B hB).hom)
    have hn : n ≤ ψ.Y'.base := leOfHom ψ.f.base
    obtain ⟨p, hp⟩ := exists_factor (cocartesian_track hA hn) ψ.f le_rfl
    obtain ⟨q, hq⟩ := exists_factor ψ.hs (track B hB hn) le_rfl
    obtain ⟨g, hg, -⟩ := existsUnique_vertical (p ≫ q) (Subsingleton.elim _ _)
    refine ⟨extendHom (hA.trans hn) (hB.trans hn) g, ?_⟩
    rw [lift_map_extendHom, valueMap, ← Category.assoc, Iso.comp_inv_eq,
      ← valueIso_comp_track hA hn, ← valueIso_comp_track hB hn, ← hq, Functor.map_comp,
      ← Category.assoc φ, (Iso.inv_comp_eq _).1 hψ, Category.assoc, Category.assoc,
      ψ.map_comp_map_s_assoc, ← hp, Functor.map_comp, Category.assoc, ← Functor.map_comp, ← hg]
    rfl

/-- **The category of stable systems is the pseudocolimit of the sequence.** -/
theorem isEquivalence_toPseudoColimit [∀ n : ℕ, Nonempty (F.obj ⟨n⟩)] :
    (toPseudoColimit F R).IsEquivalence where
  essSurj := ⟨fun X => by
    obtain ⟨⟨n, x⟩, rfl⟩ :=
      (Localization.Construction.objEquiv (cocartesian (forget F))).surjective X
    exact ⟨_, ⟨(ofLevelLift (R := R) (levelIso F) n).app x⟩⟩⟩

end Systems

end CategoryTheory.StableSystemCat

end
