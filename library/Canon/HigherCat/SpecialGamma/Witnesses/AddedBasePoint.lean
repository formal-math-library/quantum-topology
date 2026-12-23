/-
Support for the tests of Segal's special Γ-condition: the finite pointed sets written with an
added base point.
-/
import Canon.HigherCat.SpecialGamma
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.SSet.KanHomotopy
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The finite pointed sets with an added base point

The category `CategoryTheory.FinPointed` has the pointed sets `{∗, 1, …, m}`, written as
`Option (Fin m)`, for objects, where `HigherCat.SegalGamma` has the pointed sets `{0, …, m}`.
The two categories are isomorphic, by the bijections that send `0` to the added point and
`i + 1` to `i`, and the isomorphism matches the collapse maps of the two. The weak equivalences
`SSet.weakEquivalences` are the weak homotopy equivalences.
-/

namespace HigherCat

namespace SpecialGammaSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

/-- Two maps into a Kan complex with the same homotopy class are homotopic. -/
theorem nonempty_homotopy_of_mk_eq {K W : SSet.{u}} [SSet.KanComplex W] {g g' : K ⟶ W}
    (h : HomotopyClass.mk g = HomotopyClass.mk g') : Nonempty (SSet.Homotopy g g') := by
  have key : ∀ a b : K ⟶ W,
      Relation.EqvGen (fun a b : K ⟶ W => Nonempty (SSet.Homotopy a b)) a b →
        Nonempty (SSet.Homotopy a b) := by
    intro a b hab
    induction hab with
    | rel _ _ h => exact h
    | refl a => exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
    | symm _ _ _ ih => exact SSet.KanHomotopy.homotopy_symm ih
    | trans _ _ _ _ _ ih ih' => exact SSet.KanHomotopy.homotopy_trans ih ih'
  exact key g g' (HomotopyClass.mk_eq_mk_iff.1 h)

/-- The weak equivalences `SSet.weakEquivalences`, stated with single homotopies into Kan
complexes, are the weak homotopy equivalences. -/
theorem weakEquivalences_iff_isWeakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.weakEquivalences f ↔ IsWeakEquivalence f := by
  constructor
  · intro hf W _
    obtain ⟨hs, hi⟩ := hf W inferInstance
    refine ⟨fun c c' h => ?_, fun c => ?_⟩
    · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
      obtain ⟨g', rfl⟩ := HomotopyClass.mk_surjective c'
      rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk] at h
      exact HomotopyClass.mk_eq_of_homotopy (hi g g' (nonempty_homotopy_of_mk_eq h)).some
    · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
      obtain ⟨k, ⟨H⟩⟩ := hs g
      exact ⟨HomotopyClass.mk k,
        (HomotopyClass.precomp_mk f k).trans (HomotopyClass.mk_eq_of_homotopy H)⟩
  · intro hf W hW
    obtain ⟨hi, hs⟩ := hf W
    refine ⟨fun g => ?_, fun k k' ⟨H⟩ => ?_⟩
    · obtain ⟨c, hc⟩ := hs (HomotopyClass.mk g)
      obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
      rw [HomotopyClass.precomp_mk] at hc
      exact ⟨k, nonempty_homotopy_of_mk_eq hc⟩
    · refine nonempty_homotopy_of_mk_eq (hi ?_)
      rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk]
      exact HomotopyClass.mk_eq_of_homotopy H

/-- A map into the product of two simplicial sets formed as a limit is a weak equivalence in
the sense of `SSet.weakEquivalences` exactly when the same map into their cartesian product is a
weak homotopy equivalence. -/
theorem weakEquivalences_prod_lift_iff {A B C : SSet.{u}} (f : A ⟶ B) (g : A ⟶ C) :
    SSet.weakEquivalences (prod.lift f g) ↔ IsWeakEquivalence (lift f g) := by
  have e : IsIso (prod.lift (fst B C) (snd B C)) :=
    ⟨lift prod.fst prod.snd, by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Limits.prod.lift_fst,
          Category.id_comp]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Limits.prod.lift_snd,
          Category.id_comp], by
      apply Limits.prod.hom_ext
      · rw [Category.assoc, Limits.prod.lift_fst, CartesianMonoidalCategory.lift_fst,
          Category.id_comp]
      · rw [Category.assoc, Limits.prod.lift_snd, CartesianMonoidalCategory.lift_snd,
          Category.id_comp]⟩
  have h : prod.lift f g = lift f g ≫ prod.lift (fst B C) (snd B C) := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_fst,
        CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, Limits.prod.lift_snd, Limits.prod.lift_snd,
        CartesianMonoidalCategory.lift_snd]
  rw [weakEquivalences_iff_isWeakEquivalence, h]
  exact ⟨IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _),
    fun h' => h'.comp (isWeakEquivalence_of_isIso _)⟩

/-- The map from a simplicial set to the standard `0`-simplex is a weak equivalence in the sense
of `SSet.weakEquivalences` exactly when the map to the unit of the cartesian product is a weak
homotopy equivalence. -/
theorem weakEquivalences_from_iff (A : SSet.{u}) :
    SSet.weakEquivalences (SSet.stdSimplex.isTerminalObj₀.from A) ↔
      IsWeakEquivalence (toUnit A) := by
  have h : SSet.stdSimplex.isTerminalObj₀.from A = toUnit A ≫
      (isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).hom :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [weakEquivalences_iff_isWeakEquivalence, h]
  exact ⟨IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _),
    fun h' => h'.comp (isWeakEquivalence_of_isIso _)⟩

/-! ### The two categories of finite pointed sets -/

/-- The functor from the category of the pointed sets `{0, …, m}` to the category of the pointed
sets `{∗, 1, …, m}` written with an added base point: the identity on objects, and on maps the
conjugation by the bijections that send `0` to the added point and `i + 1` to `i`. -/
def toFinPointed : SegalGamma ⥤ FinPointed where
  obj m := m
  map {m k} f := InducedCategory.homMk
    { toFun := fun x => finSuccEquiv k (f.hom.toFun ((finSuccEquiv m).symm x))
      map_point := by
        change finSuccEquiv k (f.hom.toFun ((finSuccEquiv m).symm none)) = none
        rw [finSuccEquiv_symm_none]
        exact (congrArg (finSuccEquiv k) f.hom.map_point).trans finSuccEquiv_zero }
  map_id m := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    exact (finSuccEquiv m).apply_symm_apply x
  map_comp {m k l} f g := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    change finSuccEquiv l (g.hom.toFun (f.hom.toFun ((finSuccEquiv m).symm x))) =
      finSuccEquiv l (g.hom.toFun ((finSuccEquiv k).symm
        (finSuccEquiv k (f.hom.toFun ((finSuccEquiv m).symm x)))))
    rw [Equiv.symm_apply_apply]

/-- The functor from the category of the pointed sets `{∗, 1, …, m}` written with an added base
point to the category of the pointed sets `{0, …, m}`, inverse to `toFinPointed`. -/
def ofFinPointed : FinPointed ⥤ SegalGamma where
  obj m := m
  map {m k} φ := InducedCategory.homMk
    { toFun := fun x => (finSuccEquiv k).symm (φ.hom.toFun (finSuccEquiv m x))
      map_point := by
        change (finSuccEquiv k).symm (φ.hom.toFun (finSuccEquiv m 0)) = 0
        rw [finSuccEquiv_zero]
        exact (congrArg (finSuccEquiv k).symm φ.hom.map_point).trans finSuccEquiv_symm_none }
  map_id m := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    exact (finSuccEquiv m).symm_apply_apply x
  map_comp {m k l} φ ψ := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    change (finSuccEquiv l).symm (ψ.hom.toFun (φ.hom.toFun (finSuccEquiv m x))) =
      (finSuccEquiv l).symm (ψ.hom.toFun (finSuccEquiv k
        ((finSuccEquiv k).symm (φ.hom.toFun (finSuccEquiv m x)))))
    rw [Equiv.apply_symm_apply]

/-- The two categories of finite pointed sets are isomorphic: `ofFinPointed` after
`toFinPointed` is the identity. -/
theorem toFinPointed_comp_ofFinPointed : toFinPointed ⋙ ofFinPointed = 𝟭 SegalGamma := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun m k f => heq_of_eq ?_
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  exact ((finSuccEquiv k).symm_apply_apply _).trans
    (congrArg f.hom.toFun ((finSuccEquiv m).symm_apply_apply x))

/-- The two categories of finite pointed sets are isomorphic: `toFinPointed` after
`ofFinPointed` is the identity. -/
theorem ofFinPointed_comp_toFinPointed : ofFinPointed ⋙ toFinPointed = 𝟭 FinPointed := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun m k φ => heq_of_eq ?_
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  exact ((finSuccEquiv k).apply_symm_apply _).trans
    (congrArg φ.hom.toFun ((finSuccEquiv m).apply_symm_apply x))

/-- The map collapsing `{0, …, k + l}` onto its first `k` elements is the map
`CategoryTheory.FinPointed.collapseLeft` of the pointed sets with an added base point. -/
theorem toFinPointed_map_collapseLeft (k l : ℕ) :
    toFinPointed.map (SegalGamma.collapseLeft k l) = FinPointed.collapseLeft k l := by
  have key : ∀ x : Option (Fin (k + l)),
      finSuccEquiv k ((SegalGamma.collapseLeft k l).hom.toFun ((finSuccEquiv (k + l)).symm x)) =
        x.bind (Fin.addCases some fun _ => none) := by
    rintro (_ | j)
    · rfl
    · rw [finSuccEquiv_symm_some]
      change finSuccEquiv k (if h : (j.succ).val ≤ k then ⟨(j.succ).val, Nat.lt_succ_of_le h⟩
        else 0) = Fin.addCases some (fun _ => none) j
      induction j using Fin.addCases with
      | left i =>
        rw [Fin.addCases_left, dif_pos (by simp only [Fin.val_succ, Fin.val_castAdd]; omega)]
        exact finSuccEquiv_succ i
      | right i =>
        rw [Fin.addCases_right, dif_neg (by simp only [Fin.val_succ, Fin.val_natAdd]; omega)]
        exact finSuccEquiv_zero
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  exact key x

/-- The map collapsing `{0, …, k + l}` onto its last `l` elements is the map
`CategoryTheory.FinPointed.collapseRight` of the pointed sets with an added base point. -/
theorem toFinPointed_map_collapseRight (k l : ℕ) :
    toFinPointed.map (SegalGamma.collapseRight k l) = FinPointed.collapseRight k l := by
  have key : ∀ x : Option (Fin (k + l)),
      finSuccEquiv l ((SegalGamma.collapseRight k l).hom.toFun ((finSuccEquiv (k + l)).symm x)) =
        x.bind (Fin.addCases (fun _ => none) some) := by
    rintro (_ | j)
    · rfl
    · rw [finSuccEquiv_symm_some]
      change finSuccEquiv l ((SegalGamma.collapseRight k l).hom.toFun j.succ) =
        Fin.addCases (fun _ => none) some j
      induction j using Fin.addCases with
      | left i =>
        have h : (SegalGamma.collapseRight k l).hom.toFun (Fin.castAdd l i).succ = 0 :=
          if_neg (by simp only [Fin.val_succ, Fin.val_castAdd]; omega)
        rw [Fin.addCases_left, h]
        exact finSuccEquiv_zero
      | right i =>
        have h : (SegalGamma.collapseRight k l).hom.toFun (Fin.natAdd k i).succ = i.succ :=
          (if_pos (by simp only [Fin.val_succ, Fin.val_natAdd]; omega)).trans
            (Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd]; omega))
        rw [Fin.addCases_right, h]
        exact finSuccEquiv_succ i
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  exact key x

end SpecialGammaSanity

end HigherCat
