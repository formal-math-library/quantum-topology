import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.AlgebraicTopology.Spectrum.GammaSpace
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

universe u

open CategoryTheory Limits Opposite FinBasedSet GammaSpace

noncomputable section

namespace FinBasedSet

/-- Every object of `FinBasedSet` has finitely many points. -/
theorem finite_obj (A : FinBasedSet) : Finite A.obj.X := A.property

/-- The natural numbers based at `0` are not based-isomorphic to any finite based set. -/
theorem not_exists_iso_nat : ¬ ∃ A : FinBasedSet, Nonempty (A.obj ≅ Pointed.of (0 : ℕ)) := by
  rintro ⟨A, ⟨e⟩⟩
  have hA : Finite A.obj.X := A.property
  have hN : Finite ℕ := Finite.of_equiv _ ((forget Pointed).mapIso e).toEquiv
  exact not_finite ℕ

/-- The underlying set of an object of `FinBasedSet` is not in bijection with the natural
numbers. -/
theorem not_nonempty_equiv_nat (A : FinBasedSet) : ¬ Nonempty (A.obj.X ≃ ℕ) := fun ⟨e⟩ =>
  haveI : _root_.Finite A.obj.X := A.property
  haveI : _root_.Finite ℕ := Finite.of_equiv _ e
  not_finite ℕ

/-- Finiteness cannot be weakened to countability: the countable based sets do not all have this
property, as the natural numbers based at `0` are a countable based set. -/
theorem not_forall_countable_not_nonempty_equiv_nat :
    ¬ ∀ A : ObjectProperty.FullSubcategory fun X : Pointed.{0} => Countable X,
      ¬ Nonempty (A.obj.X ≃ ℕ) := fun h =>
  h ⟨Pointed.of (0 : ℕ), (inferInstance : Countable ℕ)⟩ ⟨Equiv.refl ℕ⟩

/-- Based maps `m₊ → A` are `m`-tuples of points of `A`: the values at the points `1, …, m`. -/
def homPlusEquiv (m : ℕ) (A : FinBasedSet) : (plus m ⟶ A) ≃ (Fin m → A.obj.X) where
  toFun f i := f.hom.toFun (some i)
  invFun g := ObjectProperty.homMk ⟨fun o => o.elim A.obj.point g, rfl⟩
  left_inv f := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    cases o with
    | none => exact f.hom.map_point.symm
    | some _ => rfl))
  right_inv _ := rfl

/-- The based set `n₊` has `n + 1` points. -/
theorem card_plus (n : ℕ) : Nat.card (FinBasedSet.plus n).obj.X = n + 1 := by
  change Nat.card (Option (Fin n)) = n + 1
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- There are `(n + 1) ^ m` based maps `m₊ → n₊`: every map of sets that preserves the base point
is a morphism. -/
theorem card_hom_plus (m n : ℕ) :
    Nat.card (FinBasedSet.plus m ⟶ FinBasedSet.plus n) = (n + 1) ^ m := by
  rw [Nat.card_congr (homPlusEquiv m (plus n)), Nat.card_fun, card_plus,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `0₊` is a zero object of `FinBasedSet`: initial and terminal. -/
theorem isZero_plus_zero : IsZero (FinBasedSet.plus 0) := by
  refine ⟨fun A => ⟨⟨⟨ObjectProperty.homMk ⟨fun _ => A.obj.point, rfl⟩⟩, fun f => ?_⟩⟩,
    fun A => ⟨⟨⟨ObjectProperty.homMk ⟨fun _ => none, rfl⟩⟩, fun f => ?_⟩⟩⟩
  · refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
    cases o with
    | none => exact f.hom.map_point
    | some i => exact i.elim0
  · refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun a => ?_))
    cases h : f.hom.toFun a with
    | none => rfl
    | some i => exact i.elim0

/-- No `n₊` with `n ≥ 1` is a zero object: its identity is not the constant map. -/
theorem not_isZero_plus_succ (n : ℕ) : ¬ IsZero (FinBasedSet.plus (n + 1)) := fun h =>
  Option.some_ne_none (0 : Fin (n + 1)) (congrArg (fun f => f.hom.toFun (some 0))
    (h.eq_of_src (𝟙 _) (ObjectProperty.homMk ⟨fun _ => none, rfl⟩ : plus (n + 1) ⟶ plus (n + 1))))

/-- `1₊` is a right unit of the smash product: `A ∧ 1₊ ≅ A` by `[a, 1] ↦ a`, naturally in `A`. -/
def smashPlusOneIso : Prod.sectL FinBasedSet (plus 1) ⋙ smash ≅ 𝟭 FinBasedSet :=
  NatIso.ofComponents
    (fun A => ObjectProperty.isoMk _ (Pointed.Iso.mk
      { toFun := Quot.lift (fun p : A.obj.X × Option (Fin 1) => p.2.elim A.obj.point fun _ => p.1)
          (by
            rintro ⟨a, _ | i⟩ ⟨b, _ | j⟩ ⟨h, h'⟩
            · rfl
            · exact (h'.resolve_right (Option.some_ne_none j)).symm
            · exact h.resolve_right (Option.some_ne_none i)
            · exact (h.resolve_right (Option.some_ne_none i)).trans
                (h'.resolve_right (Option.some_ne_none j)).symm)
        invFun := fun a => Quot.mk _ (a, some 0)
        left_inv := fun x => Quot.inductionOn x (by
          rintro ⟨a, _ | i⟩
          · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩
          · exact congrArg (fun j => Quot.mk _ (a, some j)) (Subsingleton.elim 0 i))
        right_inv := fun _ => rfl } rfl))
    (fun f => InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => Quot.inductionOn x (by
      rintro ⟨a, _ | i⟩
      · exact f.hom.map_point.symm
      · rfl))))

/-- The right unit isomorphism sends `[a, 1]` to `a`. -/
theorem smashPlusOneIso_hom_app_mk (A : FinBasedSet) (a : A.obj.X) :
    (smashPlusOneIso.hom.app A).hom.toFun (Quot.mk _ (a, some 0)) = a := rfl

/-- `1₊` is a left unit of the smash product: `1₊ ∧ A ≅ A` by `[1, a] ↦ a`, naturally in `A`. -/
def plusOneSmashIso : Prod.sectR (plus 1) FinBasedSet ⋙ smash ≅ 𝟭 FinBasedSet :=
  NatIso.ofComponents
    (fun A => ObjectProperty.isoMk _ (Pointed.Iso.mk
      { toFun := Quot.lift (fun p : Option (Fin 1) × A.obj.X => p.1.elim A.obj.point fun _ => p.2)
          (by
            rintro ⟨_ | i, a⟩ ⟨_ | j, b⟩ ⟨h, h'⟩
            · rfl
            · exact (h'.resolve_left (Option.some_ne_none j)).symm
            · exact h.resolve_left (Option.some_ne_none i)
            · exact (h.resolve_left (Option.some_ne_none i)).trans
                (h'.resolve_left (Option.some_ne_none j)).symm)
        invFun := fun a => Quot.mk _ (some 0, a)
        left_inv := fun x => Quot.inductionOn x (by
          rintro ⟨_ | i, a⟩
          · exact Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩
          · exact congrArg (fun j => Quot.mk _ (some j, a)) (Subsingleton.elim 0 i))
        right_inv := fun _ => rfl } rfl))
    (fun f => InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => Quot.inductionOn x (by
      rintro ⟨_ | i, a⟩
      · exact f.hom.map_point.symm
      · rfl))))

/-- The left unit isomorphism sends `[1, a]` to `a`. -/
theorem plusOneSmashIso_hom_app_mk (A : FinBasedSet) (a : A.obj.X) :
    (plusOneSmashIso.hom.app A).hom.toFun (Quot.mk _ (some 0, a)) = a := rfl

/-- `m₊ ∧ n₊ ≅ (mn)₊`: the non-base points `[i, j]` of the smash product, taken in lexicographic
order, are numbered by `finProdFinEquiv`, that is `[i, j] ↦ i · n + j` (counting from `0`). -/
def smashPlusIso (m n : ℕ) : smash.obj (plus m, plus n) ≅ plus (m * n) :=
  ObjectProperty.isoMk _ (Pointed.Iso.mk
    { toFun := Quot.lift (fun p : Option (Fin m) × Option (Fin n) =>
          p.1.bind fun i => p.2.map fun j => finProdFinEquiv (i, j))
        (by
          have key : ∀ (a : Option (Fin m)) (b : Option (Fin n)), a = none ∨ b = none →
              (a.bind fun i => b.map fun j => finProdFinEquiv (i, j)) = none := by
            rintro (_ | i) (_ | j) h
            · rfl
            · rfl
            · rfl
            · exact absurd h (by simp)
          rintro ⟨a, b⟩ ⟨c, d⟩ ⟨h, h'⟩
          exact (key a b h).trans (key c d h').symm)
      invFun := fun o => o.elim (Quot.mk _ (none, none)) fun k =>
        Quot.mk _ (some (finProdFinEquiv.symm k).1, some (finProdFinEquiv.symm k).2)
      left_inv := fun x => Quot.inductionOn x (by
        rintro ⟨_ | i, _ | j⟩
        · rfl
        · exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩
        · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩
        · change Quot.mk _ (some (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1,
            some (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = _
          rw [Equiv.symm_apply_apply])
      right_inv := fun o => by
        cases o with
        | none => rfl
        | some k => exact congrArg some (finProdFinEquiv.apply_symm_apply k) } rfl)

/-- The isomorphism `m₊ ∧ n₊ ≅ (mn)₊` sends `[i, j]` to the point numbered `i · n + j`. -/
theorem smashPlusIso_hom_mk (m n : ℕ) (i : Fin m) (j : Fin n) :
    (smashPlusIso m n).hom.hom.toFun (Quot.mk _ (some i, some j)) =
      some (finProdFinEquiv (i, j)) := rfl

/-- `m₊ ∧ n₊` has `mn + 1` points; so `1₊`, and no other `k₊`, is a unit for the smash product. -/
theorem card_smash_plus (m n : ℕ) :
    Nat.card (smash.obj (FinBasedSet.plus m, FinBasedSet.plus n)).obj.X = m * n + 1 := by
  have e : (smash.obj (plus m, plus n)).obj.X ≃ Option (Fin (m * n)) :=
    (((ObjectProperty.ι _ : FinBasedSet ⥤ Pointed) ⋙ forget Pointed).mapIso
      (smashPlusIso m n)).toEquiv
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- The number of points of a finite based set other than its basepoint. -/
def rank (X : FinBasedSet) : ℕ := Nat.card {x : X.obj.X // x ≠ X.obj.point}

/-- A finite based set has one point more than its rank. -/
theorem card_eq_rank_add_one (X : FinBasedSet) : Nat.card X.obj.X = X.rank + 1 := by
  classical
  have : Finite X.obj.X := X.property
  rw [rank, ← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe X.obj.point)]

/-- The bijection `X ≃ Option (Fin n)`, `n` the rank of `X`, that sends the basepoint to `none`
and numbers the other points by `Finite.equivFin`. -/
def equivPlus (X : FinBasedSet) : X.obj.X ≃ Option (Fin X.rank) :=
  haveI : Finite X.obj.X := X.property
  haveI : DecidableEq X.obj.X := Classical.decEq _
  (Equiv.optionSubtypeNe X.obj.point).symm.trans (Equiv.optionCongr (Finite.equivFin _))

/-- The based isomorphism `X ≅ n₊`, `n` the rank of `X`, given by `equivPlus`. -/
def isoPlusRank (X : FinBasedSet) : X ≅ plus X.rank :=
  ObjectProperty.isoMk _ (Pointed.Iso.mk X.equivPlus (by
    classical
    change Option.map _ ((Equiv.optionSubtypeNe X.obj.point).symm X.obj.point) = none
    rw [Equiv.optionSubtypeNe_symm_self]
    rfl))

/-- The inclusion of the category of the based sets `⟨n⟩` (`CategoryTheory.FinPointed`) in the
category of all finite based sets, `⟨n⟩ ↦ n₊`. -/
def ofFinPointed : FinPointed ⥤ FinBasedSet where
  obj n := plus n
  map f := ObjectProperty.homMk f.hom

/-- The category of finite based sets is equivalent to the category of the based sets `⟨n⟩`: the
latter is a skeleton of it. -/
theorem isEquivalence_ofFinPointed : ofFinPointed.IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h => InducedCategory.hom_ext
    (congrArg (fun t : ofFinPointed.obj _ ⟶ ofFinPointed.obj _ => t.hom) h)⟩
  full := ⟨fun g => ⟨InducedCategory.homMk g.hom, rfl⟩⟩
  essSurj := ⟨fun X => ⟨FinPointed.of X.rank, ⟨X.isoPlusRank.symm⟩⟩⟩

/-- Isomorphic finite based sets have the same number of points. -/
theorem card_eq_of_iso {X Y : FinBasedSet} (e : X ≅ Y) : Nat.card X.obj.X = Nat.card Y.obj.X :=
  Nat.card_congr
    ((((ObjectProperty.ι _ : FinBasedSet ⥤ Pointed) ⋙ forget Pointed).mapIso e).toEquiv)

/-- A finite based set `X` is based-isomorphic to `n₊` exactly when it has `n + 1` points. -/
theorem nonempty_iso_plus_iff (X : FinBasedSet) (n : ℕ) :
    Nonempty (X ≅ FinBasedSet.plus n) ↔ Nat.card X.obj.X = n + 1 := by
  constructor
  · rintro ⟨e⟩
    exact (card_eq_of_iso e).trans (card_plus n)
  · intro h
    rw [card_eq_rank_add_one] at h
    obtain rfl : X.rank = n := by omega
    exact ⟨X.isoPlusRank⟩

/-- Every finite based set is based-isomorphic to `n₊` for exactly one `n`. -/
theorem existsUnique_iso_plus (X : FinBasedSet) :
    ∃! n : ℕ, Nonempty (X ≅ FinBasedSet.plus n) :=
  ⟨X.rank, ⟨X.isoPlusRank⟩, fun n hn => by
    have h := (nonempty_iso_plus_iff X n).1 hn
    rw [card_eq_rank_add_one] at h
    omega⟩

/-- The objects `n₊` are pairwise non-isomorphic: `n₊ ≅ m₊` forces `n = m`. -/
theorem eq_of_iso_plus {n m : ℕ} (e : FinBasedSet.plus n ≅ FinBasedSet.plus m) : n = m := by
  have h := card_eq_of_iso e
  rw [card_plus, card_plus] at h
  omega

/-- `FinBasedSet` itself is not skeletal: the two-point set based at either of its points gives
two isomorphic objects that are not equal. -/
theorem not_skeletal : ¬ Skeletal FinBasedSet := fun h => by
  let B : FinBasedSet :=
    ⟨Pointed.of (some 0 : Option (Fin 1)), (inferInstance : Finite (Option (Fin 1)))⟩
  have e : plus 1 ≅ B := ObjectProperty.isoMk _ (Pointed.Iso.mk
    { toFun := fun o => o.elim (some 0) fun _ => none
      invFun := fun o => o.elim (some 0) fun _ => none
      left_inv := fun o => by
        cases o with
        | none => rfl
        | some i => exact congrArg some (Subsingleton.elim 0 i)
      right_inv := fun o => by
        cases o with
        | none => rfl
        | some i => exact congrArg some (Subsingleton.elim 0 i) } rfl)
  have h1 : (plus 1).obj = B.obj := congrArg (fun A : FinBasedSet => A.obj) (h ⟨e⟩)
  exact Option.some_ne_none (0 : Fin 1) (eq_of_heq ((Pointed.mk.injEq _ _ _ _).mp h1).2).symm

/-- `Skel`, with its inclusion `n ↦ n₊`, is a skeleton of `FinBasedSet`: it is skeletal, and the
inclusion is fully faithful and essentially surjective. -/
theorem skel_isSkeletonOf : IsSkeletonOf FinBasedSet FinBasedSet.Skel (inducedFunctor _) where
  skel := fun _ _ ⟨e⟩ => eq_of_iso_plus ((inducedFunctor plus).mapIso e)
  eqv :=
    haveI : (inducedFunctor plus).EssSurj := ⟨fun X => ⟨X.rank, ⟨X.isoPlusRank.symm⟩⟩⟩
    { }

/-- The object `n` of `Skel` is a based set with `n + 1` points. -/
theorem card_skel_obj (n : ℕ) :
    Nat.card ((inducedFunctor _ : FinBasedSet.Skel ⥤ FinBasedSet).obj n).obj.X = n + 1 :=
  card_plus n

/-- The object `0` of `Skel` is a one-point set. -/
theorem card_skel_obj_zero :
    Nat.card ((inducedFunctor _ : FinBasedSet.Skel ⥤ FinBasedSet).obj (0 : ℕ)).obj.X = 1 :=
  card_plus 0

/-- In `Skel` there are `(n + 1) ^ m` morphisms from `m` to `n`: all based maps `m₊ → n₊`. -/
theorem card_hom_skel (m n : ℕ) :
    Nat.card ((show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from n)) = (n + 1) ^ m := by
  rw [Nat.card_congr InducedCategory.homEquiv]
  exact card_hom_plus m n

/-- The equivalence `Skel ≌ FinBasedSet` whose functor is the inclusion of the objects `n₊`. -/
def skelEquivalence : Skel ≌ FinBasedSet :=
  haveI := skel_isSkeletonOf.eqv
  (inducedFunctor plus).asEquivalence

/-- The functor of `skelEquivalence` is the inclusion of `Skel`. -/
theorem skelEquivalence_functor : skelEquivalence.functor = inducedFunctor plus := rfl

/-- The based set `n₊ = {0, 1, …, n}` as the pages print it: `Fin (n + 1)` based at `0`. -/
def printedPlus (n : ℕ) : FinBasedSet :=
  ⟨Pointed.of (0 : Fin (n + 1)), (inferInstance : Finite (Fin (n + 1)))⟩

/-- The printed `n₊` is `Fin (n + 1)` based at `0`. -/
theorem printedPlus_obj (n : ℕ) : (printedPlus n).obj = Pointed.of (0 : Fin (n + 1)) := rfl

/-- The category `Γ` as the pages print it: an object is a natural number `n`, standing for
`n₊ = {0, 1, …, n}` based at `0`; the morphisms `m₊ → n₊` are all based maps. -/
abbrev PrintedGamma : Type := InducedCategory FinBasedSet printedPlus

/-- The inclusion of the printed `Γ` into `FinBasedSet`. -/
abbrev printedIncl : PrintedGamma ⥤ FinBasedSet := inducedFunctor printedPlus

/-- The printed `n₊ = Fin (n + 1)` (based at `0`) is based-isomorphic to `plus n = Option (Fin n)`
(based at `none`), by `finSuccEquiv`. -/
def printedPlusIso (n : ℕ) : printedPlus n ≅ plus n :=
  ObjectProperty.isoMk _ (Pointed.Iso.mk (finSuccEquiv n) (finSuccEquiv_zero))

/-- The based bijection `printedPlusIso n` sends the printed base point `0` to `none`. -/
theorem printedPlusIso_hom_zero (n : ℕ) :
    (printedPlusIso n).hom.hom.toFun (0 : Fin (n + 1)) = none :=
  finSuccEquiv_zero

/-- The based bijection `printedPlusIso n` sends the printed point `i + 1` of `n₊` (that is,
`Fin.succ i` in `Fin (n + 1)`) to `some i` in `Option (Fin n)`. -/
theorem printedPlusIso_hom_succ (n : ℕ) (i : Fin n) :
    (printedPlusIso n).hom.hom.toFun (Fin.succ i) = some i :=
  finSuccEquiv_succ i

/-- The printed `Γ` is a skeleton of `FinBasedSet`: it is skeletal, and its inclusion is fully
faithful and essentially surjective. -/
theorem printed_isSkeletonOf : IsSkeletonOf FinBasedSet PrintedGamma printedIncl where
  skel := fun n m ⟨e⟩ =>
    eq_of_iso_plus ((printedPlusIso n).symm ≪≫ printedIncl.mapIso e ≪≫ printedPlusIso m)
  eqv :=
    haveI : printedIncl.EssSurj :=
      ⟨fun X => ⟨X.rank, ⟨printedPlusIso X.rank ≪≫ X.isoPlusRank.symm⟩⟩⟩
    { }

/-- The equivalence `PrintedGamma ≌ FinBasedSet` whose functor is the inclusion of the printed
`Γ`. -/
def printedEquivalence : PrintedGamma ≌ FinBasedSet :=
  haveI := printed_isSkeletonOf.eqv
  printedIncl.asEquivalence

/-- The functor of `printedEquivalence` is the inclusion of the printed `Γ`. -/
theorem printedEquivalence_functor : printedEquivalence.functor = printedIncl := rfl

/-- The equivalence of categories between the printed `Γ` and `Skel`: the identity on objects
(`n ↦ n`) in both directions, and on morphisms conjugation by the based bijections
`printedPlusIso`. -/
def printedSkelEquivalence : PrintedGamma ≌ FinBasedSet.Skel where
  functor :=
    { obj := fun n => n
      map := fun {m n} f => InducedCategory.homMk
        ((printedPlusIso m).inv ≫ f.hom ≫ (printedPlusIso n).hom)
      map_id := fun n => InducedCategory.hom_ext (by simp)
      map_comp := fun f g => InducedCategory.hom_ext (by simp) }
  inverse :=
    { obj := fun n => n
      map := fun {m n} f => InducedCategory.homMk
        ((printedPlusIso m).hom ≫ f.hom ≫ (printedPlusIso n).inv)
      map_id := fun n => InducedCategory.hom_ext (by simp)
      map_comp := fun f g => InducedCategory.hom_ext (by simp) }
  unitIso := NatIso.ofComponents (fun n => Iso.refl _) (fun f => InducedCategory.hom_ext (by simp))
  counitIso := NatIso.ofComponents (fun n => Iso.refl _)
    (fun f => InducedCategory.hom_ext (by simp))

/-- The equivalence of the printed `Γ` with `Skel` is the identity on objects. -/
theorem printedSkelEquivalence_functor_obj (n : ℕ) :
    printedSkelEquivalence.functor.obj n = n := rfl

end FinBasedSet

namespace GammaSpace.Sanity

/-- The constant functor at a one-point space. -/
def pointFunctor : FinBasedSet ⥤ TopCat.{u} where
  obj _ := TopCat.of PUnit
  map _ := 𝟙 _

/-- The constant Γ-space at a point. -/
def point : GammaSpace.{u} := ⟨pointFunctor, ⟨(inferInstance : Unique PUnit)⟩⟩

/-- `X(A)` is a point whenever `A` is a one-point based set (`A ≅ 0₊`). -/
theorem nonempty_unique_obj (X : GammaSpace.{u}) {A : FinBasedSet} (hA : Subsingleton A.obj.X) :
    Nonempty (Unique (X.obj.obj A)) := by
  obtain ⟨h⟩ := X.property
  let i : plus 0 ⟶ A := ObjectProperty.homMk ⟨fun _ => A.obj.point, rfl⟩
  let r : A ⟶ plus 0 := ObjectProperty.homMk ⟨fun _ => none, rfl⟩
  have hri : r ≫ i = 𝟙 A := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ => hA.elim _ _))
  refine ⟨⟨⟨X.obj.map i default⟩, fun x => ?_⟩⟩
  have e := ConcreteCategory.congr_hom (X.obj.map_comp r i) x
  rw [hri, X.obj.map_id] at e
  exact e.trans (congrArg (X.obj.map i) (h.uniq _))

/-- `A ∧ B` is a point when `A` is (e.g. `S¹_0 ∧ B`). -/
theorem subsingleton_smash_of_left (A B : FinBasedSet) (h : Subsingleton A.obj.X) :
    Subsingleton (smash.obj (A, B)).obj.X :=
  ⟨fun x y => Quot.inductionOn x fun _ => Quot.inductionOn y fun _ =>
    Quot.sound ⟨Or.inl (h.elim _ _), Or.inl (h.elim _ _)⟩⟩

/-- Every point of a coend of spaces lies in the image of some coprojection. -/
theorem coend_ι_jointly_surjective {J : Type} [SmallCategory J]
    (F : Jᵒᵖ ⥤ J ⥤ TopCat.{u}) (x : (coend F : TopCat.{u})) : ∃ j y, coend.ι F j y = x := by
  obtain ⟨k, y, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget TopCat) (colimit.isColimit (multispanIndexCoend F).multispan)) x
  rcases k with a | b
  · exact ⟨_, (multispanIndexCoend F).fst a y, congrArg (fun f => (forget TopCat).map f y)
      (colimit.w (multispanIndexCoend F).multispan (WalkingMultispan.Hom.fst a))⟩
  · exact ⟨b, y, rfl⟩

/-- The realization of a simplicial space all of whose levels are one-point spaces is a
point. -/
theorem nonempty_unique_geometricRealization (Z : SimplicialObject TopCat.{u})
    (h : ∀ k, Nonempty (Unique (Z.obj k))) :
    Nonempty (Unique (SimplicialObject.geometricRealization.obj Z)) := by
  have key : ∀ x : SimplicialObject.geometricRealization.obj Z,
      x = SimplicialObject.realizationιZero Z (h _).some.default := by
    intro x
    obtain ⟨n, ⟨z, t⟩, rfl⟩ := coend_ι_jointly_surjective _ x
    have hc := ConcreteCategory.congr_hom
      (coend.condition ((SimplexCategory.realizationBifunctor (𝟭 _)).obj Z)
        (SimplexCategory.isTerminalZero.from n)) ((h (op (SimplexCategory.mk 0))).some.default, t)
    let F := (SimplexCategory.realizationBifunctor (𝟭 _)).obj Z
    have e1 : (coend.ι F n) (z, t) = (coend.ι F n) (Z.map (SimplexCategory.isTerminalZero.from n).op
        (h (op (SimplexCategory.mk 0))).some.default, t) :=
      congrArg (coend.ι F n) (Prod.ext (((h _).some.uniq _).trans ((h _).some.uniq _).symm) rfl)
    refine e1.trans (hc.trans ?_)
    exact congrArg (coend.ι F (SimplexCategory.mk 0)) (Prod.ext rfl
      (Subsingleton.elim (α := SimplexCategory.toTop.{u}.obj (SimplexCategory.mk 0)) _ _))
  exact ⟨⟨⟨_⟩, key⟩⟩

/-- The homotopy pullback of a cospan of one-point spaces is a point. -/
theorem nonempty_unique_homotopyPullbackFunctor_obj (F : WalkingCospan ⥤ TopCat.{u})
    (h : ∀ j, Nonempty (Unique (F.obj j))) :
    Nonempty (Unique (TopCat.homotopyPullbackFunctor.obj F)) := by
  obtain ⟨h₀⟩ := h WalkingCospan.one
  obtain ⟨h₁⟩ := h WalkingCospan.left
  obtain ⟨h₂⟩ := h WalkingCospan.right
  exact ⟨⟨⟨⟨(ContinuousMap.const _ default, default, default),
    (h₀.uniq _).trans (h₀.uniq _).symm, (h₀.uniq _).trans (h₀.uniq _).symm⟩⟩,
    fun x => Subtype.ext (Prod.ext
      (ContinuousMap.ext fun _ => h₀.uniq _) (Prod.ext (h₁.uniq _) (h₂.uniq _)))⟩⟩

/-- The constant functor at a one-point space is a Γ-space. -/
theorem exists_const_point : ∃ X : GammaSpace.{u}, X.obj = pointFunctor := ⟨point, rfl⟩

/-- Non-instance: the constant functor at a two-point space is not a Γ-space. -/
theorem not_const_bool : ¬ ∃ X : GammaSpace.{0}, ∀ A, X.obj.obj A = TopCat.of Bool := by
  rintro ⟨X, hX⟩
  obtain ⟨h⟩ := X.property
  rw [hX] at h
  have e : Unique Bool := h
  exact absurd ((e.uniq false).trans (e.uniq true).symm) Bool.false_ne_true

/-- Degenerate: every value `X(A)` is nonempty (it contains the basepoint, image of `X(0₊)`). -/
theorem nonempty_obj (X : GammaSpace.{u}) (A : FinBasedSet) : Nonempty (X.obj.obj A) := by
  obtain ⟨h⟩ := X.property
  exact ⟨X.obj.map (ObjectProperty.homMk ⟨fun _ => A.obj.point, rfl⟩ : plus 0 ⟶ A)
    h.toInhabited.default⟩

/-- Degenerate: for the point Γ-space, every realization `|[k] ↦ X(K_k ∧ A)|` is a point. -/
theorem realization_smash_point_subsingleton (K : SimplexCategoryᵒᵖ ⥤ FinBasedSet)
    (A : FinBasedSet) : Subsingleton (((Functor.curry.obj (K.prod (𝟭 _) ⋙ smash ⋙
      point.{u}.obj)).flip ⋙ SimplicialObject.geometricRealization).obj A) := by
  obtain ⟨h⟩ := nonempty_unique_geometricRealization
    ((Functor.curry.obj (K.prod (𝟭 _) ⋙ smash ⋙ point.{u}.obj)).flip.obj A)
    fun _ => ⟨(inferInstance : Unique PUnit)⟩
  exact @Unique.instSubsingleton _ h

/-- Characterisation: `X(S⁰ ∧ A)` is realized from the constant simplicial space
`[k] ↦ X(1₊ ∧ A)`: all its face and degeneracy maps are identities. -/
theorem smash_sphere_zero_map (X : GammaSpace.{u}) (A : FinBasedSet) {k l : SimplexCategoryᵒᵖ}
    (θ : k ⟶ l) :
    ((Functor.curry.obj ((sphere 0).prod (𝟭 _) ⋙ smash ⋙ X.obj)).flip.obj A).map θ = 𝟙 _ := by
  change X.obj.map (smash.map (Prod.mkHom (𝟙 (plus 1)) (𝟙 A))) = 𝟙 _
  rw [show Prod.mkHom (𝟙 (plus 1)) (𝟙 A) = 𝟙 ((plus 1, A) : FinBasedSet × FinBasedSet) from rfl,
    smash.map_id, X.obj.map_id]

/-- Degenerate: `X[0](A)` is the basepoint alone. -/
theorem supportFiltration_zero (X : GammaSpace.{u}) (A : FinBasedSet) (x y : X.obj.obj A)
    (hx : x ∈ (X.supportFiltration 0).obj A) (hy : y ∈ (X.supportFiltration 0).obj A) :
    x = y := by
  obtain ⟨h⟩ := X.property
  obtain ⟨α, a, rfl⟩ := Set.mem_iUnion.1 hx
  obtain ⟨β, b, rfl⟩ := Set.mem_iUnion.1 hy
  have hαβ : α = β := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    cases o with
    | none => exact α.hom.map_point.trans β.hom.map_point.symm
    | some i => exact i.elim0))
  rw [hαβ, h.uniq a, h.uniq b]

/-- Characterisation: `X[m]` contains `X(m₊)`, i.e. `X[m](m₊) = X(m₊)`. -/
theorem mem_supportFiltration_self (X : GammaSpace.{u}) (m : ℕ) (x : X.obj.obj (plus m)) :
    x ∈ (X.supportFiltration m).obj (plus m) :=
  Set.mem_iUnion.2 ⟨𝟙 _, x, by simp only [CategoryTheory.Functor.map_id, TopCat.id_app]⟩

/-- `Γ^m` has finite filtration, `Γ^m = Γ^m[m]`. -/
theorem representable_hasFiniteFiltration (m : ℕ) : (representable.{u} m).HasFiniteFiltration :=
  ⟨m, eq_top_iff.2 fun _ x _ => Set.mem_iUnion.2 ⟨x.down, ULift.up (𝟙 _), rfl⟩⟩

/-- `Γ²(1₊) = (1₊)²` has four points. -/
theorem card_representable_two : Nat.card ((representable.{0} 2).obj.obj (plus 1)) = 4 := by
  rw [show Nat.card ((representable.{0} 2).obj.obj (plus 1)) = Nat.card (plus 2 ⟶ plus 1) from
    Nat.card_congr Equiv.ulift, Nat.card_congr (homPlusEquiv 2 (plus 1))]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_option, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Nat.reduceAdd, Nat.reducePow]

/-- Characterisation: the transposition in `Σ₂` acts nontrivially on `Γ²(1₊)`. -/
theorem representablePerm_swap_ne : ∃ x : (representable.{0} 2).obj.obj (plus 1),
    (representablePerm 2 (Equiv.swap 0 1)).hom.app (plus 1) x ≠ x := by
  refine ⟨ULift.up ((homPlusEquiv 2 (plus 1)).symm ![some 0, none]), fun h => ?_⟩
  have h0 := congrArg (fun y : ULift (plus 2 ⟶ plus 1) => y.down.hom.toFun (some 0)) h
  change (none : Option (Fin 1)) = some 0 at h0
  exact Option.some_ne_none 0 h0.symm

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SSet.IsWeakEquivalence f := by
  intro K _
  have key : ∀ a b : X ⟶ K, Relation.EqvGen (fun a b => Nonempty (SSet.Homotopy a b)) a b →
      Relation.EqvGen (fun a b : Y ⟶ K => Nonempty (SSet.Homotopy a b)) (inv f ≫ a)
        (inv f ≫ b) := by
    intro a b hab
    induction hab with
    | rel a b H => exact .rel _ _ ⟨H.some.precomp (SSet.RelativeMorphism.botEquiv.symm (inv f))
        (SSet.Subcomplex.isInitialBot.hom_ext _ _)⟩
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact ⟨fun g => ⟨inv f ≫ g, by
      simpa only [IsIso.hom_inv_id_assoc] using Relation.EqvGen.refl g⟩,
    fun h h' hh => by simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh⟩

/-- The constant Γ-space at a point is special. -/
theorem point_isSpecial : (point.{u}).IsSpecial := by
  intro A B
  have : IsIso (point.{u}.segalMap A B) :=
    ⟨⟨Limits.prod.fst, TopCat.isTerminalPUnit.hom_ext _ _,
      prod.hom_ext (TopCat.isTerminalPUnit.hom_ext _ _) (TopCat.isTerminalPUnit.hom_ext _ _)⟩⟩
  exact isWeakEquivalence_of_isIso _

open TypeCat in
/-- The functor of Segal's Γ-space of the commutative monoid `(Bool, ∨)`: `A` goes to the
discrete space of subsets of `A ∖ {∗}` (`f : A → Bool` with `f ∗ = false`), and `α_* S = α(S) ∖ {∗}`
(the pushforward `b ↦ ⋁_{α(a) = b} f(a)` by fibrewise disjunction). -/
def segalBoolFunctor : FinBasedSet ⥤ TopCat.{0} where
  obj A := TopCat.discrete.obj {S : Set A.obj.X // A.obj.point ∉ S}
  map f := TopCat.discrete.map (↾fun S : {S : Set _ // _} =>
    (⟨f.hom.toFun '' S.1 \ {_}, fun h => h.2 rfl⟩ : {S : Set _ // _ ∉ S}))
  map_id A := by
    ext S
    refine Subtype.ext (Set.ext fun a => ⟨fun h => ?_, fun h => ⟨⟨a, h, rfl⟩, ?_⟩⟩)
    · obtain ⟨⟨b, hb, rfl⟩, -⟩ := h
      exact hb
    · rintro rfl
      exact S.2 h
  map_comp f g := by
    ext S
    refine Subtype.ext (Set.ext fun c => ⟨fun h => ?_, fun h => ?_⟩)
    · obtain ⟨⟨a, ha, rfl⟩, hc⟩ := h
      refine ⟨⟨f.hom.toFun a, ⟨⟨a, ha, rfl⟩, fun e => hc ?_⟩, rfl⟩, hc⟩
      change g.hom.toFun (f.hom.toFun a) = _
      rw [Set.mem_singleton_iff.1 e]
      exact g.hom.map_point
    · obtain ⟨⟨b, ⟨⟨a, ha, rfl⟩, -⟩, rfl⟩, hc⟩ := h
      exact ⟨⟨a, ha, rfl⟩, hc⟩

/-- Segal's Γ-space of the commutative monoid `(Bool, ∨)`, reduced since `0₊ ∖ {∗} = ∅`. -/
def segalBool : GammaSpace.{0} :=
  ⟨segalBoolFunctor, ⟨⟨⟨⟨∅, Set.notMem_empty _⟩⟩, fun S => Subtype.ext (Set.ext fun o => by
    cases o with
    | none => exact iff_of_false S.2 (Set.notMem_empty _)
    | some i => exact i.elim0)⟩⟩⟩

/-- A subset `S ⊆ (A ∨ B) ∖ {∗}` is recovered from its pushforwards `p_A* S`, `p_B* S`. -/
theorem mem_segalBool_iff {A B : FinBasedSet} (S : segalBool.obj.obj (wedge A B))
    (p : (wedge A B).obj.X) : p ∈ S.1 ↔
      (p.1.1 ∈ (segalBool.obj.map (wedgeFst A B) S).1 ∧ p.1.2 = B.obj.point) ∨
        (p.1.2 ∈ (segalBool.obj.map (wedgeSnd A B) S).1 ∧ p.1.1 = A.obj.point) := by
  have hpt : ∀ q : (wedge A B).obj.X, q.1.1 = A.obj.point → q.1.2 = B.obj.point → q ∉ S.1 :=
    fun q h₁ h₂ hq => S.2 (by
      rwa [show q = (wedge A B).obj.point from Subtype.ext (Prod.ext h₁ h₂)] at hq)
  constructor
  · intro hp
    rcases p.2 with h | h
    · exact Or.inr ⟨⟨⟨p, hp, rfl⟩, fun e => hpt p h e hp⟩, h⟩
    · exact Or.inl ⟨⟨⟨p, hp, rfl⟩, fun e => hpt p e h hp⟩, h⟩
  · rintro (⟨⟨⟨q, hq, e⟩, hne⟩, h⟩ | ⟨⟨⟨q, hq, e⟩, hne⟩, h⟩)
    · have e : q.1.1 = p.1.1 := e
      have hq2 : q.1.2 = B.obj.point := q.2.resolve_left fun h' => hne (e ▸ h')
      rwa [show p = q from Subtype.ext (Prod.ext e.symm (h.trans hq2.symm))]
    · have e : q.1.2 = p.1.2 := e
      have hq1 : q.1.1 = A.obj.point := q.2.resolve_right fun h' => hne (e ▸ h')
      rwa [show p = q from Subtype.ext (Prod.ext (h.trans hq1.symm) e.symm)]

/-- Segal's Γ-space of a commutative monoid, here `(Bool, ∨)`, is special: its Segal map
`S ↦ (p_A* S, p_B* S)` is a bijection of discrete spaces. -/
theorem segalBool_isSpecial : segalBool.IsSpecial := by
  intro A B
  have (C : FinBasedSet) : DiscreteTopology (segalBool.obj.obj C) :=
    inferInstanceAs (DiscreteTopology (TopCat.discrete.obj _))
  have hv : ∀ S, (segalBool.segalMap A B ≫ (TopCat.prodIsoProd _ _).hom) S =
      (segalBool.obj.map (wedgeFst A B) S, segalBool.obj.map (wedgeSnd A B) S) := fun S =>
    Prod.ext (ConcreteCategory.congr_hom (prod.lift_fst _ _) S)
      (ConcreteCategory.congr_hom (prod.lift_snd _ _) S)
  have hiso : IsIso (segalBool.segalMap A B ≫ (TopCat.prodIsoProd _ _).hom) := by
    refine TopCat.isIso_of_bijective_of_isOpenMap _ ⟨fun S T h => ?_, fun ST => ?_⟩
      fun _ _ => isOpen_discrete _
    · rw [hv, hv] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Subtype.ext (Set.ext fun p => ?_)
      rw [mem_segalBool_iff, mem_segalBool_iff, h1, h2]
    · refine ⟨⟨{p | (p.1.1 ∈ ST.1.1 ∧ p.1.2 = B.obj.point) ∨
          (p.1.2 ∈ ST.2.1 ∧ p.1.1 = A.obj.point)}, ?_⟩, ?_⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        exacts [ST.1.2 h, ST.2.2 h]
      · refine (hv _).trans (Prod.ext (Subtype.ext (Set.ext fun a => ⟨?_, fun ha => ?_⟩))
          (Subtype.ext (Set.ext fun b => ⟨?_, fun hb => ?_⟩)))
        · rintro ⟨⟨q, hq | hq, rfl⟩, hne⟩
          exacts [hq.1, absurd hq.2 hne]
        · exact ⟨⟨⟨(a, B.obj.point), Or.inr rfl⟩, Or.inl ⟨ha, rfl⟩, rfl⟩,
            fun e => ST.1.2 (e ▸ ha)⟩
        · rintro ⟨⟨q, hq | hq, rfl⟩, hne⟩
          exacts [absurd hq.2 hne, hq.1]
        · exact ⟨⟨⟨(A.obj.point, b), Or.inl rfl⟩, Or.inr ⟨hb, rfl⟩, rfl⟩,
            fun e => ST.2.2 (e ▸ hb)⟩
  have : IsIso (segalBool.segalMap A B) :=
    IsIso.of_isIso_comp_right _ (TopCat.prodIsoProd _ _).hom
  exact isWeakEquivalence_of_isIso _

/-- Characterisation: on `Γ¹` the Segal map at `1₊, 1₊` is the inclusion `1₊ ∨ 1₊ ⊆ 1₊ × 1₊`,
hence injective. -/
theorem segalMap_representable_one_injective :
    Function.Injective ((representable.{0} 1).segalMap (plus 1) (plus 1)) := by
  intro x y h
  have h1 : (representable.{0} 1).obj.map (wedgeFst _ _) x =
      (representable.{0} 1).obj.map (wedgeFst _ _) y := by
    have := congrArg (Limits.prod.fst : _ ⨯ _ ⟶ (representable.{0} 1).obj.obj (plus 1)) h
    simpa only [← ConcreteCategory.comp_apply, segalMap, prod.lift_fst] using this
  have h2 : (representable.{0} 1).obj.map (wedgeSnd _ _) x =
      (representable.{0} 1).obj.map (wedgeSnd _ _) y := by
    have := congrArg (Limits.prod.snd : _ ⨯ _ ⟶ (representable.{0} 1).obj.obj (plus 1)) h
    simpa only [← ConcreteCategory.comp_apply, segalMap, prod.lift_snd] using this
  obtain ⟨g⟩ := x
  obtain ⟨g'⟩ := y
  refine ULift.ext _ _ (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o =>
    Subtype.ext (Prod.ext ?_ ?_))))
  · exact congrArg (fun z : ULift (plus 1 ⟶ plus 1) => z.down.hom.toFun o) h1
  · exact congrArg (fun z : ULift (plus 1 ⟶ plus 1) => z.down.hom.toFun o) h2

/-- Degenerate: `S¹_0 = Δ[1]_0/∂Δ[1]_0` is a single point. -/
theorem circle_zero_subsingleton :
    Subsingleton (circle.obj (op (SimplexCategory.mk 0))).obj.X :=
  ⟨fun x y => Quot.inductionOn x fun f => Quot.inductionOn y fun g =>
    Quot.sound ⟨⟨_, SimplexCategory.eq_const_of_zero f⟩, ⟨_, SimplexCategory.eq_const_of_zero g⟩⟩⟩

/-- Characterisation: `S¹_1` has a point other than the basepoint (the nondegenerate 1-simplex). -/
theorem circle_one_nontrivial : ¬ Subsingleton (circle.obj (op (SimplexCategory.mk 1))).obj.X := by
  intro h
  have e := h.elim (Quot.mk _ (𝟙 _)) (Quot.mk _ (SimplexCategory.const _ _ 0))
  obtain ⟨i, hi⟩ : ∃ i, 𝟙 (SimplexCategory.mk 1) = SimplexCategory.const _ _ i :=
    (congrArg (Quot.lift (fun f => ∃ i, f = SimplexCategory.const _ _ i)
      fun _ _ h => propext ⟨fun _ => h.2, fun _ => h.1⟩) e).mpr ⟨0, rfl⟩
  have h01 : (0 : Fin 2) = 1 := (SimplexCategory.congr_toOrderHom_apply hi 0).trans
    (SimplexCategory.congr_toOrderHom_apply hi 1).symm
  exact absurd h01 (by decide)

/-- Degenerate: `S⁰ = 1₊` has two points. -/
theorem sphere_zero_card (k : SimplexCategoryᵒᵖ) : Nat.card ((sphere 0).obj k).obj.X = 2 := by
  show Nat.card (Option (Fin 1)) = 2
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- Degenerate: `S¹ = S⁰ ∧ S¹` is a single point in simplicial degree `0`. -/
theorem sphere_one_zero_subsingleton :
    Subsingleton ((sphere 1).obj (op (SimplexCategory.mk 0))).obj.X := by
  have := circle_zero_subsingleton
  exact ⟨fun x y => Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => Quot.sound
    ⟨Or.inr (Subsingleton.elim (α := (circle.obj (op (SimplexCategory.mk 0))).obj.X) _ _),
      Or.inr (Subsingleton.elim (α := (circle.obj (op (SimplexCategory.mk 0))).obj.X) _ _)⟩⟩

/-- Characterisation: `sh_0 X(A)` is the realization of the constant simplicial space at
`X(S⁰ ∧ A) = X(1₊ ∧ A)` (the simplicial space realized by `sh_0 X` has identity face and
degeneracy maps). -/
theorem shift_zero_obj_eq (X : GammaSpace.{u}) (A : FinBasedSet) :
    (shift 0 X).obj.obj A = SimplicialObject.geometricRealization.obj
      ((Functor.const _).obj (X.obj.obj (smash.obj (plus 1, A)))) := by
  change SimplicialObject.geometricRealization.obj _ = _
  congr 1
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ θ => ?_
  simp only [Functor.const_obj_map]
  exact smash_sphere_zero_map X A θ

/-- `sh_n` of the point Γ-space is the point Γ-space. -/
theorem shift_point_subsingleton (n : ℕ) (A : FinBasedSet) :
    Subsingleton ((shift n point.{u}).obj.obj A) :=
  realization_smash_point_subsingleton _ A

/-- Characterisation: `sh_1 X(A)` is realized from `[k] ↦ X(S¹_k ∧ A)` (`S¹ = S⁰ ∧ S¹`), which is
`X` of a point in simplicial degree `0`. -/
theorem shift_one_level_zero_unique (X : GammaSpace.{u}) (A : FinBasedSet) :
    Nonempty (Unique (X.obj.obj (smash.obj ((sphere 1).obj (op (SimplexCategory.mk 0)), A)))) :=
  nonempty_unique_obj X (subsingleton_smash_of_left _ _ sphere_one_zero_subsingleton)

/-- Characterisation: the two copies of `Δ[1]` are based at different vertices (`0` and `1`). -/
theorem simplexOne_points_ne (k : SimplexCategoryᵒᵖ) :
    ((simplexOne 0).obj k).obj.point ≠ ((simplexOne 1).obj k).obj.point := fun h => by
  have h01 := SimplexCategory.congr_toOrderHom_apply h 0
  change (0 : Fin 2) = 1 at h01
  exact absurd h01 (by decide)

/-- Characterisation: `Δ[1] → S¹` sends the far vertex `1` of `(Δ[1], 0)` to the basepoint too. -/
theorem simplexOneToCircle_vertex_one (k : SimplexCategoryᵒᵖ) :
    ((simplexOneToCircle 0).app k).hom.toFun (SimplexCategory.const _ _ 1) =
      (circle.obj k).obj.point :=
  Quot.sound ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩

/-- Characterisation: in the cospan for `P_0(1₊)`, the class of `(0, 1)` is the basepoint of the
left source `(Δ[1]_0, 0) ∧ 1₊`. -/
theorem hatCospan_left_vertex_zero :
    (Quot.mk _ (SimplexCategory.const _ _ 0, some 0) :
      ((FinBasedSet.hatCospan.obj (op (SimplexCategory.mk 0), plus 1)).obj
        WalkingCospan.left).obj.X) =
      ((FinBasedSet.hatCospan.obj (op (SimplexCategory.mk 0), plus 1)).obj
        WalkingCospan.left).obj.point :=
  Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

/-- Characterisation: in the cospan for `P_0(1₊)`, the class of `(0, 1)` is not the basepoint of
the right source `(Δ[1]_0, 1) ∧ 1₊` (the right copy of `Δ[1]` is based at `1`). -/
theorem hatCospan_right_vertex_zero_ne :
    (Quot.mk _ (SimplexCategory.const _ _ 0, some 0) :
      ((FinBasedSet.hatCospan.obj (op (SimplexCategory.mk 0), plus 1)).obj
        WalkingCospan.right).obj.X) ≠
      ((FinBasedSet.hatCospan.obj (op (SimplexCategory.mk 0), plus 1)).obj
        WalkingCospan.right).obj.point := fun h => by
  have h' := congrArg (Quot.lift (fun p : (SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1) ×
      Option (Fin 1) => p.1 = SimplexCategory.const _ _ 1 ∨ p.2 = none)
    fun _ _ r => propext ⟨fun _ => r.2, fun _ => r.1⟩) h
  obtain h01 | h01 := (show _ ∨ _ from h'.mpr (Or.inl rfl))
  · exact absurd (SimplexCategory.congr_toOrderHom_apply h01 0) (by decide)
  · exact Option.some_ne_none 0 h01

/-- `X̂` of the point Γ-space is the point Γ-space. -/
theorem hat_point_subsingleton (A : FinBasedSet) : Subsingleton ((hat point.{u}).obj.obj A) := by
  obtain ⟨h⟩ := nonempty_unique_geometricRealization
    ((Functor.curry.obj (point.{u}.hatCospan ⋙ TopCat.homotopyPullbackFunctor)).flip.obj A)
    fun _ => nonempty_unique_homotopyPullbackFunctor_obj _ fun _ =>
      ⟨(inferInstance : Unique PUnit)⟩
  exact @Unique.instSubsingleton _ h

/-- Characterisation: for `Γ¹` at `1₊`, the `x₀`-component of `toHatZero` at `x = 𝟙 1₊` is not the
basepoint of `Γ¹((Δ[1]_0, 0) ∧ 1₊)` (the image of `Γ¹(0₊)`): the comparison `f` sends `x` to the
copy of `x` at the vertex `1`, not to the basepoint vertex. -/
theorem toHatZero_representable_one_ne (y : (representable.{0} 1).obj.obj (plus 0)) :
    ((toHatZero (representable.{0} 1)).app (plus 1) (ULift.up (𝟙 (plus 1)))).1.2.1 ≠
      (representable.{0} 1).obj.map (ObjectProperty.homMk ⟨fun _ => Pointed.point _, rfl⟩ :
        plus 0 ⟶ (FinBasedSet.hatCospan.obj (op (SimplexCategory.mk 0), plus 1)).obj
          WalkingCospan.left) y := fun h => by
  have h0 := congrArg (fun z : ULift (plus 1 ⟶ (FinBasedSet.hatCospan.obj
    (op (SimplexCategory.mk 0), plus 1)).obj WalkingCospan.left) => z.down.hom.toFun (some 0)) h
  have h' := congrArg (Quot.lift (fun p : (SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1) ×
      Option (Fin 1) => p.1 = SimplexCategory.const _ _ 0 ∨ p.2 = none)
    fun _ _ r => propext ⟨fun _ => r.2, fun _ => r.1⟩) h0
  obtain h01 | h01 := (show _ ∨ _ from h'.mpr (Or.inl rfl))
  · exact absurd (SimplexCategory.congr_toOrderHom_apply h01 0) (by decide)
  · exact Option.some_ne_none 0 h01

/-- For `Γ¹` at `1₊`, the right component `x₁` of `toHatZero` at `x = 𝟙 1₊` is the
basepoint of `Γ¹((Δ[1]_0, 1) ∧ 1₊)` (the image of `Γ¹(0₊)`): one factor, not the diagonal,
whose right component is the copy of `x` at the vertex `0`. -/
theorem toHatZero_representable_one_right_basepoint
    (y : (representable.{0} 1).obj.obj (plus 0)) :
    ((toHatZero (representable.{0} 1)).app (plus 1) (ULift.up (𝟙 (plus 1)))).1.2.2 =
      (representable.{0} 1).obj.map (ObjectProperty.homMk ⟨fun _ => Pointed.point _, rfl⟩ :
        plus 0 ⟶ (FinBasedSet.hatCospan.obj (op (SimplexCategory.mk 0), plus 1)).obj
          WalkingCospan.right) y :=
  ULift.ext _ _ (InducedCategory.hom_ext (Pointed.Hom.ext rfl))

end GammaSpace.Sanity
