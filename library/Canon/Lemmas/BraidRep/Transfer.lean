/-
Braid group representations on morphism spaces and braiding universality along a braided
equivalence of linear categories.
-/
import Canon.BraidRep.UniversalAnyons
import Canon.Lemmas.BraidRep.Anyon
import Canon.Lemmas.BraidRep.SimpleMap

/-!
# Braiding universality along a braided equivalence

Let `F : C ⥤ D` be a `ℂ`-linear braided functor between `ℂ`-linear braided monoidal categories.

* `BraidRep.homRepEquivOfFunctor`: if `F` is full and faithful, the representations of the
  braid group on `Hom(Y, X^{⊗n})` and on `Hom(F Y, (F X)^{⊗n})` are equivalent.
* `BraidRep.isBraidingUniversal_of_map_iso`: if `F` is an equivalence and `F X` is
  isomorphic to a braiding universal object, then `X` is braiding universal.
* `BraidRep.isBraidingUniversal_of_forall_of_exists_ne_one`,
  `BraidRep.isBraidingUniversal_of_forall_closureContainsSU`: criteria for braiding
  universality, from density on the irreducible subrepresentations or on the whole spaces.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D]

/-- A full and faithful `ℂ`-linear braided functor `F` gives an equivalence between the
representations of the braid group on `Hom(Y, X^{⊗n})` and on `Hom(F Y, (F X)^{⊗n})`: apply `F`
and compose with the comparison isomorphism `F (X^{⊗n}) ≅ (F X)^{⊗n}`. -/
noncomputable def homRepEquivOfFunctor (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ]
    [F.Full] [F.Faithful] (Y X : C) (n : ℕ) :
    (homRep ℂ Y X n).Equiv (homRep ℂ (F.obj Y) (F.obj X) n) :=
  Representation.Equiv.mk
    { toFun := fun f => F.map f ≫ (tensorPowIso F X n).inv
      map_add' := fun f g => by rw [F.map_add, Preadditive.add_comp]
      map_smul' := fun c f => by
        rw [F.map_smul, Linear.smul_comp]
        rfl
      invFun := fun g => F.preimage (g ≫ (tensorPowIso F X n).hom)
      left_inv := fun f => by
        change F.preimage ((F.map f ≫ (tensorPowIso F X n).inv) ≫ (tensorPowIso F X n).hom) = f
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, F.preimage_map]
      right_inv := fun g => by
        change F.map (F.preimage (g ≫ (tensorPowIso F X n).hom)) ≫ (tensorPowIso F X n).inv = g
        rw [F.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id] }
    fun b => LinearMap.ext fun f => by
      change F.map (f ≫ (rep X n b).hom) ≫ (tensorPowIso F X n).inv =
        (F.map f ≫ (tensorPowIso F X n).inv) ≫ (rep (F.obj X) n b).hom
      rw [← mapAutTensorPow_rep F X n b, mapAutTensorPow_hom, F.map_comp, Category.assoc,
        Category.assoc, Iso.inv_hom_id_assoc]

variable (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]

/-- Along a `ℂ`-linear braided equivalence `F`, irreducible subrepresentations other than lines
occur for arbitrarily large numbers of strands in the spaces `Hom(Y, (F X)^{⊗n})`, `Y` simple,
exactly when they do in the spaces `Hom(Y, X^{⊗n})`. -/
theorem exists_isIrreducible_finrank_ne_one_map_iff (X : C) :
    (∀ m : ℕ, ∃ n : ℕ, ∃ Y : D, Simple Y ∧
      ∃ W : Subrepresentation (homRep ℂ Y (F.obj X) (m + n)),
        W.toRepresentation.IsIrreducible ∧ Module.finrank ℂ W.toSubmodule ≠ 1) ↔
      ∀ m : ℕ, ∃ n : ℕ, ∃ Y : C, Simple Y ∧
        ∃ W : Subrepresentation (homRep ℂ Y X (m + n)),
          W.toRepresentation.IsIrreducible ∧ Module.finrank ℂ W.toSubmodule ≠ 1 := by
  constructor
  · intro h m
    obtain ⟨n, Y, hY, hex⟩ := h m
    let e : F.obj (F.objPreimage Y) ≅ Y := F.objObjPreimageIso Y
    have hY' : Simple (F.objPreimage Y) :=
      (simple_map_iff F _).1 ((Simple.iff_of_iso e).2 hY)
    exact ⟨n, F.objPreimage Y, hY', JonesRep.exists_isIrreducible_finrank_ne_one_of_equiv
      (homRepEquivOfFunctor F (F.objPreimage Y) X (m + n)).symm
      (JonesRep.exists_isIrreducible_finrank_ne_one_of_equiv
        (homRepEquivOfIsoLeft e (F.obj X) (m + n)).symm hex)⟩
  · intro h m
    obtain ⟨n, Y, hY, hex⟩ := h m
    exact ⟨n, F.obj Y, (simple_map_iff F Y).2 hY,
      JonesRep.exists_isIrreducible_finrank_ne_one_of_equiv
        (homRepEquivOfFunctor F Y X (m + n)) hex⟩

omit [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] in
/-- An object is braiding universal as soon as, from `n₀` strands on, the closed image of the
braid group contains the special unitary group of every irreducible subrepresentation of its
spaces `Hom(Y, X^{⊗n})`, `Y` simple, and one of these subrepresentations, for some `n ≥ n₀`, is
not a line: its dimension is then greater than one. -/
theorem isBraidingUniversal_of_forall_of_exists_ne_one {X : C} {n₀ : ℕ}
    (h1 : ∀ n : ℕ, n₀ ≤ n → ∀ Y : C, Simple Y → ∀ W : Subrepresentation (homRep ℂ Y X n),
      W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation)
    (h2 : ∃ n : ℕ, n₀ ≤ n ∧ ∃ Y : C, Simple Y ∧ ∃ W : Subrepresentation (homRep ℂ Y X n),
      W.toRepresentation.IsIrreducible ∧ Module.finrank ℂ W.toSubmodule ≠ 1) :
    IsBraidingUniversal X := by
  obtain ⟨n, hn, Y, hY, W, hW, hne⟩ := h2
  exact ⟨n₀, h1, n, hn, Y, hY, W, hW,
    JonesRep.one_lt_finrank_of_closureContainsSU_of_ne_one W hW (h1 n hn Y hY W hW) hne⟩

omit [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] in
/-- An object is braiding universal as soon as, from `n₀` strands on, the closed image of the
braid group on every nonzero space `Hom(Y, X^{⊗n})`, `Y` simple, contains the special unitary
group of the space, and one of these spaces has dimension at least two: such a space is
irreducible. -/
theorem isBraidingUniversal_of_forall_closureContainsSU {X : C} {n₀ : ℕ}
    (h1 : ∀ n : ℕ, n₀ ≤ n → ∀ Y : C, Simple Y →
      Subsingleton (Y ⟶ tensorPow X n) ∨ JonesRep.ClosureContainsSU (homRep ℂ Y X n))
    (h2 : ∃ n : ℕ, n₀ ≤ n ∧ ∃ Y : C, Simple Y ∧ 2 ≤ Module.finrank ℂ (Y ⟶ tensorPow X n)) :
    IsBraidingUniversal X := by
  obtain ⟨n, hn, Y, hY, h2⟩ := h2
  refine isBraidingUniversal_of_forall_of_exists_ne_one (fun n hn Y hY W hW => ?_)
    ⟨n, hn, Y, hY, ?_⟩
  · rcases h1 n hn Y hY with hsub | hc
    · exact absurd (Subsingleton.elim _ _) (JonesRep.toSubmodule_ne_bot_of_isIrreducible W hW)
    · exact JonesRep.closureContainsSU_subrepresentation hc W hW
  · rcases h1 n hn Y hY with hsub | hc
    · rw [Module.finrank_zero_of_subsingleton] at h2
      omega
    · exact JonesRep.exists_isIrreducible_finrank_ne_one_of_closureContainsSU hc h2

/-- Along a `ℂ`-linear braided equivalence `F`, the object `F X` is braiding universal exactly
when `X` is. -/
theorem isBraidingUniversal_map_iff (X : C) :
    IsBraidingUniversal (F.obj X) ↔ IsBraidingUniversal X := by
  constructor
  · rintro ⟨n₀, h1, n, hn, Y, hY, hex⟩
    let e : F.obj (F.objPreimage Y) ≅ Y := F.objObjPreimageIso Y
    refine ⟨n₀, fun n hn Y hY W hW => ?_, n, hn, F.objPreimage Y,
      (simple_map_iff F _).1 ((Simple.iff_of_iso e).2 hY),
      JonesRep.exists_isIrreducible_one_lt_finrank_of_equiv
        (homRepEquivOfFunctor F (F.objPreimage Y) X n).symm
        (JonesRep.exists_isIrreducible_one_lt_finrank_of_equiv
          (homRepEquivOfIsoLeft e (F.obj X) n).symm hex)⟩
    exact JonesRep.closureContainsSU_subrepresentation_of_equiv
      (homRepEquivOfFunctor F Y X n).symm
      (h1 n hn (F.obj Y) ((simple_map_iff F Y).2 hY)) W hW
  · rintro ⟨n₀, h1, n, hn, Y, hY, hex⟩
    refine ⟨n₀, fun n hn Y hY W hW => ?_, n, hn, F.obj Y, (simple_map_iff F Y).2 hY,
      JonesRep.exists_isIrreducible_one_lt_finrank_of_equiv (homRepEquivOfFunctor F Y X n) hex⟩
    let e : F.obj (F.objPreimage Y) ≅ Y := F.objObjPreimageIso Y
    have hY' : Simple (F.objPreimage Y) :=
      (simple_map_iff F _).1 ((Simple.iff_of_iso e).2 hY)
    exact JonesRep.closureContainsSU_subrepresentation_of_equiv
      (homRepEquivOfIsoLeft e (F.obj X) n)
      (JonesRep.closureContainsSU_subrepresentation_of_equiv
        (homRepEquivOfFunctor F (F.objPreimage Y) X n) (h1 n hn _ hY')) W hW

omit [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] in
/-- Isomorphic objects are braiding universal together. -/
theorem isBraidingUniversal_of_iso {X X' : C} (e : X ≅ X') (h : IsBraidingUniversal X) :
    IsBraidingUniversal X' := by
  obtain ⟨n₀, h1, n, hn, Y, hY, hex⟩ := h
  exact ⟨n₀, fun n hn Y hY W hW =>
    JonesRep.closureContainsSU_subrepresentation_of_equiv (homRepEquivOfIso Y e n)
      (h1 n hn Y hY) W hW, n, hn, Y, hY,
    JonesRep.exists_isIrreducible_one_lt_finrank_of_equiv (homRepEquivOfIso Y e n) hex⟩

/-- **Transfer of braiding universality.** Let `F` be a `ℂ`-linear braided equivalence and let
`F X` be isomorphic to a braiding universal object `X'`. Then `X` is braiding universal. -/
theorem isBraidingUniversal_of_map_iso {X : C} {X' : D} (e : F.obj X ≅ X')
    (h : IsBraidingUniversal X') : IsBraidingUniversal X :=
  (isBraidingUniversal_map_iff F X).1 (isBraidingUniversal_of_iso e.symm h)

omit [F.IsEquivalence] in
/-- **Transfer of density.** Let `F` be a full and faithful `ℂ`-linear braided functor and let
`F X` be isomorphic to `X'`. If the closure of the image of the braid group on
`Hom(F Y, X'^{⊗n})` contains the special unitary group, so does the closure of its image on
`Hom(Y, X^{⊗n})`. -/
theorem closureContainsSU_homRep_of_map_iso [F.Full] [F.Faithful] {X : C} {X' : D}
    (e : F.obj X ≅ X') (Y : C) (n : ℕ)
    (h : JonesRep.ClosureContainsSU (homRep ℂ (F.obj Y) X' n)) :
    JonesRep.ClosureContainsSU (homRep ℂ Y X n) :=
  JonesRep.ClosureContainsSU.of_equiv
    ((homRepEquivOfFunctor F Y X n).trans (homRepEquivOfIso (F.obj Y) e n)).symm h

end BraidRep
