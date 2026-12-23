import Canon.AlgebraicTopology.Quasicategory.Algebra.ModuleOperad
import Canon.AlgebraicTopology.Quasicategory.Operad.Bimodule
import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# Modules over an algebra in an ∞-operad

This file prepares three kinds of categories of modules from Lurie's Higher Algebra.

* Finite pointed sets with only the inert maps between them form `CategoryTheory.FinPointed.Triv`.
  The smash product lifts to a functor `Assoc × Triv → Assoc`, called `CategoryTheory.Ass.wedge`,
  and `CategoryTheory.LM.toTriv` remembers of a word of colours only its set of module letters.
  Their nerves give `SSet.wedgeNerveMap` and `SSet.tauNerveMap`, from which
  `ModuleCategory.OverAlgebra` builds the left modules over an algebra and the right modules
  among them.
* Functors on the semi-inert arrows out of a colour which preserve inert edges form the space
  `SSet.operadPremodules`. Restricting them to the null arrows
  (`SSet.operadSemiInertArrowsToOne.null`) and taking the fibre over an algebra gives
  `SSet.operadModules`. For the associative operad these are the modules over an associative
  algebra treated in `ModuleCategory.Associative`.
-/

universe u

open CategoryTheory Limits
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Simplicial Opposite

noncomputable section

namespace CategoryTheory

/-! ### Inert maps and their preimages -/

/-- Finite pointed sets with the inert maps as morphisms; an object is recorded by how many
elements it has besides the base point. -/
def FinPointed.Triv : Type := ℕ

namespace FinPointed.Triv

/-- The identity map is inert. -/
theorem inert_id (n : ℕ) : FinPointed.inert (𝟙 (FinPointed.of n)) := by
  intro j
  exact ⟨some j, rfl, fun _ h => h⟩

/-- Inert maps are closed under composition. -/
theorem inert_comp {k m n : ℕ} {α : FinPointed.of k ⟶ FinPointed.of m}
    {β : FinPointed.of m ⟶ FinPointed.of n} (hα : FinPointed.inert α)
    (hβ : FinPointed.inert β) : FinPointed.inert (α ≫ β) := by
  intro l
  rcases hβ l with ⟨_ | y, hy, hyuniq⟩
  · have bad := β.hom.map_point.symm.trans hy
    cases bad
  · rcases hα y with ⟨x, hx, hxuniq⟩
    exact ⟨x, (congrArg β.hom.toFun hx).trans hy, fun w hw => hxuniq w (hyuniq _ hw)⟩

instance : Category Triv where
  Hom m n := {φ : FinPointed.of m ⟶ FinPointed.of n // FinPointed.inert φ}
  id m := ⟨𝟙 _, inert_id m⟩
  comp φ ψ := ⟨φ.1 ≫ ψ.1, inert_comp φ.2 ψ.2⟩
  id_comp φ := Subtype.ext (Category.id_comp φ.1)
  comp_id φ := Subtype.ext (Category.comp_id φ.1)
  assoc φ ψ χ := Subtype.ext (Category.assoc φ.1 ψ.1 χ.1)

/-- What an inert map sends to an element is never the base point. -/
theorem pre_ne_none {S T : Triv} (φ : S ⟶ T) (t : Fin (T : ℕ)) :
    Classical.choose (φ.2 t) ≠ none := by
  intro h
  have ht := (congrArg φ.1.hom.toFun h).symm.trans (Classical.choose_spec (φ.2 t)).1
  have bad := φ.1.hom.map_point.symm.trans ht
  cases bad

/-- The preimage of an element under an inert map, as an element of the source. -/
def pre {S T : Triv} (g : S ⟶ T) (t : Fin (T : ℕ)) : Fin (S : ℕ) :=
  (Classical.choose (g.2 t)).get <|
    Option.ne_none_iff_isSome.mp (pre_ne_none g t)

/-- The element `pre φ t` does lie over `t`. -/
theorem map_pre {S T : Triv} (φ : S ⟶ T) (t : Fin (T : ℕ)) :
    φ.1.hom.toFun (some (pre φ t)) = some t := by
  refine Eq.trans ?_ (Classical.choose_spec (φ.2 t)).1
  exact congrArg φ.1.hom.toFun (Option.some_get _)

/-- Any element lying over `j` equals `pre φ j`. -/
theorem eq_pre {S T : Triv} (φ : S ⟶ T) {j : Fin (T : ℕ)} {i : Fin (S : ℕ)}
    (hij : φ.1.hom.toFun (some i) = some j) : i = pre φ j := by
  have hu := (φ.2 j).unique hij (map_pre φ j)
  exact Option.some.inj hu

/-- Under the identity, each element is its own preimage. -/
theorem pre_id (S : Triv) (t : Fin (S : ℕ)) : pre (𝟙 S) t = t :=
  (eq_pre (𝟙 S) (j := t) (i := t) rfl).symm

/-- The preimage under a composite is found by taking preimages one map at a time. -/
theorem pre_comp {R S T : Triv} (φ : R ⟶ S) (ψ : S ⟶ T) (t : Fin (T : ℕ)) :
    pre (φ ≫ ψ) t = pre φ (pre ψ t) := by
  refine Eq.symm (eq_pre (φ ≫ ψ) ?_)
  exact (congrArg ψ.1.hom.toFun (map_pre φ (pre ψ t))).trans (map_pre ψ t)

end FinPointed.Triv

open FinPointed in
/-- The smash product, lifted to associative operations. Sizes are multiplied, and over `(k, l)`
the fibre of `f ∧ g` consists of the pairs `(i, pre g l)`, where `i` runs through the fibre of `f`
over `k` in its given order.

See more: lurie-ha p.551 -/
def Ass.wedge : Assoc × Triv ⥤ Assoc where
  obj P := Nat.mul (P.1 : ℕ) (P.2 : ℕ)
  map {P Q} f :=
    { toFinPointed := smash.map (X := (FinPointed.of P.1, FinPointed.of P.2))
        (Y := (FinPointed.of Q.1, FinPointed.of Q.2)) (f.1.toFinPointed, f.2.1)
      fibre := fun c => (f.1.fibre (finProdFinEquiv.symm c).1).map fun e =>
        finProdFinEquiv (e, Triv.pre f.2 (finProdFinEquiv.symm c).2)
      nodup := fun c => by
        refine (f.1.nodup _).map ?_
        intro _ _ h
        exact (Prod.mk.inj (finProdFinEquiv.injective h)).1
      mem_fibre := fun e c => by
        obtain ⟨⟨c₁, c₂⟩, rfl⟩ := finProdFinEquiv.surjective c
        refine Iff.symm ?_
        change ((f.1.toFinPointed.hom.toFun (some (finProdFinEquiv.symm e).1)).bind fun a =>
          (f.2.1.hom.toFun (some (finProdFinEquiv.symm e).2)).map fun b =>
            finProdFinEquiv (a, b)) = some (finProdFinEquiv (c₁, c₂)) ↔ _
        obtain ⟨⟨e₁, e₂⟩, rfl⟩ := finProdFinEquiv.surjective e
        simp only [List.mem_map, Option.bind_eq_some_iff, Option.map_eq_some_iff,
          Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
        constructor
        · rintro ⟨a, ha, b, hb, rfl, rfl⟩
          exact ⟨e₁, (f.1.mem_fibre _ _).2 ha, rfl, (Triv.eq_pre f.2 hb).symm⟩
        · rintro ⟨a, ha, rfl, rfl⟩
          exact ⟨c₁, (f.1.mem_fibre _ _).1 ha, c₂, Triv.map_pre f.2 c₂, rfl, rfl⟩ }
  map_id P := by
    refine Ass.Hom.ext (smash.map_id (FinPointed.of P.1, FinPointed.of P.2)) ?_
    funext c
    obtain ⟨⟨c₁, c₂⟩, rfl⟩ := finProdFinEquiv.surjective c
    change List.map _ [_] = [_]
    simp only [Equiv.symm_apply_apply, List.map_cons, List.map_nil]
    exact congrArg (fun z => [finProdFinEquiv (c₁, z)]) (Triv.pre_id P.2 c₂)
  map_comp {P Q R} φ ψ := by
    refine Ass.Hom.ext (smash.map_comp (X := (FinPointed.of P.1, FinPointed.of P.2))
      (Y := (FinPointed.of Q.1, FinPointed.of Q.2)) (Z := (FinPointed.of R.1, FinPointed.of R.2))
      (φ.1.toFinPointed, φ.2.1) (ψ.1.toFinPointed, ψ.2.1)) ?_
    funext c
    change List.map _ ((ψ.1.fibre _).flatMap φ.1.fibre) =
      (List.map _ (ψ.1.fibre _)).flatMap fun _ => List.map _ (φ.1.fibre _)
    simp only [Equiv.symm_apply_apply, List.flatMap_map, List.map_flatMap]
    have hsnd : (φ ≫ ψ).2 = φ.2 ≫ ψ.2 := rfl
    rw [hsnd, Triv.pre_comp]

/-! ### The module letters of a word of colours -/

namespace LM

/-- The list of positions in a word that carry a module letter, from left to right. -/
def modSupport (V : LM) : List (Fin V.n) :=
  (List.finRange V.n).filter fun p => V.col p = .m

/-- A position is listed exactly when its colour is `m`. -/
theorem mem_modSupport {V : LM} {p : Fin V.n} :
    p ∈ V.modSupport ↔ V.col p = .m := by
  unfold modSupport
  simp

/-- The list of module letters has no repetitions. -/
theorem nodup_modSupport (V : LM) : V.modSupport.Nodup :=
  (List.nodup_finRange V.n).filter _

/-- Where a given module letter stands among all module letters. -/
def modIndex {V : LM} (p : Fin V.n) (hp : V.col p = .m) : Fin V.modSupport.length :=
  ⟨V.modSupport.idxOf p,
    List.idxOf_lt_length_of_mem (mem_modSupport.mpr hp)⟩

/-- Looking up the place of `p` returns `p`. -/
theorem get_modIndex {V : LM} (p : Fin V.n) (hp : V.col p = .m) :
    V.modSupport.get (modIndex p hp) = p := by
  exact List.idxOf_get _

/-- The letter found at place `s` has place `s`. -/
theorem modIndex_get {V : LM} (s : Fin V.modSupport.length)
    (hs : V.col (V.modSupport.get s) = .m) : modIndex (V.modSupport.get s) hs = s := by
  apply Fin.ext
  exact List.get_idxOf (nodup_modSupport V) s

/-- The letters in the list are of colour `m`. -/
theorem col_get_modSupport {V : LM} (s : Fin V.modSupport.length) :
    V.col (V.modSupport.get s) = .m := by
  have hmem : V.modSupport.get s ∈ V.modSupport := List.get_mem _ _
  exact mem_modSupport.1 hmem

/-- If a map of words does not send a module letter to the base point, it sends it to a module
letter. -/
theorem col_of_map {V W : LM} (φ : V ⟶ W) {p : Fin V.n} {r : Fin W.n}
    (hp : V.col p = .m)
    (hpr : (LM.Hom.toAss φ).toFinPointed.hom.toFun (some p) = some r) :
    W.col r = .m := by
  obtain ⟨N, hN⟩ := φ.coloring r
  have hmem : LM.Color.m ∈ ((LM.Hom.toAss φ).fibre r).map V.col :=
    List.mem_map.2 ⟨p, ((LM.Hom.toAss φ).mem_fibre p r).2 hpr, hp⟩
  rw [hN] at hmem
  cases hc : W.col r with
  | m => rfl
  | a =>
    rw [hc] at hmem
    simp at hmem

/-- Two module letters with the same letter as image are equal. -/
theorem eq_of_col {V W : LM} (φ : V ⟶ W) {p p' : Fin V.n} {r : Fin W.n}
    (hp : V.col p = .m) (hp' : V.col p' = .m)
    (hpr : (LM.Hom.toAss φ).toFinPointed.hom.toFun (some p) = some r)
    (hpr' : (LM.Hom.toAss φ).toFinPointed.hom.toFun (some p') = some r) :
    p = p' := by
  obtain ⟨N, hN⟩ := φ.coloring r
  have hcomp : (fun a => decide (V.col a = LM.Color.m)) =
      (fun c => decide (c = LM.Color.m)) ∘ V.col := rfl
  have hcard : (((LM.Hom.toAss φ).fibre r).filter fun a => V.col a = .m).length = 1 := by
    rw [← List.countP_eq_length_filter, hcomp, ← List.countP_map, hN, col_of_map φ hp hpr]
    simp
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.1 hcard
  have only : ∀ b, V.col b = .m → (LM.Hom.toAss φ).toFinPointed.hom.toFun (some b) = some r →
      b = w := fun b hb hφb => List.mem_singleton.1
    (hw ▸ List.mem_filter.2 ⟨((LM.Hom.toAss φ).mem_fibre b r).2 hφb, by simp [hb]⟩)
  exact (only p hp hpr).trans (only p' hp' hpr').symm

/-- The partial map between module letters underlying a map of words. -/
def toTrivFun {V W : LM} (φ : V ⟶ W) (s : Fin V.modSupport.length) :
    Option (Fin W.modSupport.length) :=
  ((LM.Hom.toAss φ).toFinPointed.hom.toFun (some (V.modSupport.get s))).bind fun r =>
    if hr : W.col r = .m then some (modIndex r hr) else none

/-- If the letter at `s` goes to the letter `j`, then `toTrivFun` gives the place of `j`. -/
theorem toTrivFun_eq {V W : LM} (φ : V ⟶ W) (s : Fin V.modSupport.length) {j : Fin W.n}
    (hj : (LM.Hom.toAss φ).toFinPointed.hom.toFun (some (V.modSupport.get s)) = some j) :
    toTrivFun φ s = some (modIndex j (col_of_map φ (col_get_modSupport s) hj)) := by
  have hc := col_of_map φ (col_get_modSupport s) hj
  simp only [toTrivFun, hj, Option.bind_some, dif_pos hc]

/-- If the letter at `s` goes to the base point, then `toTrivFun` is undefined there. -/
theorem toTrivFun_none {V W : LM} (φ : V ⟶ W) (s : Fin V.modSupport.length)
    (hs : (LM.Hom.toAss φ).toFinPointed.hom.toFun (some (V.modSupport.get s)) = none) :
    toTrivFun φ s = none := by
  unfold toTrivFun
  simp only [hs, Option.bind_none]

/-- Over each module letter of the target lies exactly one module letter of the source, so the
induced map is inert. -/
theorem toTrivFun_inert {V W : LM} (φ : V ⟶ W) :
    FinPointed.inert (FinPointed.ofPartial (toTrivFun φ)) := by
  intro s
  obtain ⟨N, hN⟩ := φ.coloring (W.modSupport.get s)
  have hmem : LM.Color.m ∈ ((LM.Hom.toAss φ).fibre (W.modSupport.get s)).map V.col := by
    rw [hN, col_get_modSupport s]
    refine List.mem_append_right _ ?_
    exact List.mem_singleton.mpr rfl
  obtain ⟨p, hp, hcol⟩ := List.mem_map.1 hmem
  have hps := ((LM.Hom.toAss φ).mem_fibre _ _).1 hp
  have hval : toTrivFun φ (modIndex p hcol) = some s := by
    have hstep := toTrivFun_eq φ (modIndex p hcol) (j := W.modSupport.get s)
      (by rw [get_modIndex]; exact hps)
    exact hstep.trans (congrArg some (modIndex_get s _))
  refine ⟨some (modIndex p hcol), hval, ?_⟩
  rintro (_ | q) hq
  · have bad := (FinPointed.ofPartial (toTrivFun φ)).hom.map_point.symm.trans hq
    cases bad
  · change toTrivFun φ q = some s at hq
    rcases himg : (LM.Hom.toAss φ).toFinPointed.hom.toFun (some (V.modSupport.get q)) with _ | r
    · cases (toTrivFun_none φ q himg).symm.trans hq
    · rw [toTrivFun_eq φ q himg, Option.some_inj] at hq
      obtain rfl : r = W.modSupport.get s := by rw [← hq, get_modIndex]
      rw [← modIndex_get q (col_get_modSupport q)]
      simp only [eq_of_col φ (col_get_modSupport q) hcol himg hps]

/-- Forgetting all but the module letters, as a functor from words to pointed sets and inert
maps. -/
def toTriv :
    LM ⥤ FinPointed.Triv where
  obj V := V.modSupport.length
  map φ := ⟨FinPointed.ofPartial (toTrivFun φ), toTrivFun_inert φ⟩
  map_id V := by
    refine Subtype.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext ?_)))
    rintro (_ | s)
    · rfl
    · exact (toTrivFun_eq (𝟙 V) s (j := V.modSupport.get s) rfl).trans
        (congrArg some (modIndex_get s _))
  map_comp {U V W} φ ψ := by
    refine Subtype.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext ?_)))
    rintro (_ | s)
    · rfl
    · change toTrivFun (φ ≫ ψ) s = (toTrivFun φ s).bind (toTrivFun ψ)
      rcases himg : (LM.Hom.toAss φ).toFinPointed.hom.toFun (some (U.modSupport.get s)) with _ | r
      · rw [toTrivFun_none φ s himg, Option.bind_none]
        exact toTrivFun_none _ _
          ((congrArg (LM.Hom.toAss ψ).toFinPointed.hom.toFun himg).trans
            (LM.Hom.toAss ψ).toFinPointed.hom.map_point)
      · rw [toTrivFun_eq φ s himg, Option.bind_some]
        simp only [get_modIndex, toTrivFun]
        change ((LM.Hom.toAss ψ).toFinPointed.hom.toFun
          ((LM.Hom.toAss φ).toFinPointed.hom.toFun _)).bind _ = _
        rw [himg]

end LM

end CategoryTheory

namespace SSet

/-! ### The nerves of the smash product and of the module letters -/

variable {C O : SSet.{u}}

/-- The simplicial set of strings of inert maps: the nerve of `FinPointed.Triv`. -/
abbrev trivNerve : SSet.{u} :=
  uliftFunctor.obj <| nerve FinPointed.Triv

/-- The map from the nerve of the right module operad that keeps only the module letters of each
word. -/
def tauNerveMap :
    rmNerve.{u} ⟶ trivNerve.{u} :=
  uliftFunctor.map <| nerveMap <| RM.reverse ⋙ LM.toTriv

/-- The map of nerves that `Ass.wedge` induces. -/
def wedgeNerveMap :
    assNerve.{u} ⊗ trivNerve.{u} ⟶ assNerve.{u} where
  app _ := TypeCat.ofHom fun τ => ULift.up (τ.1.down.prod' τ.2.down ⋙ Ass.wedge)
  naturality _ _ _ := rfl

/-! ### Right modules -/

/-- The right modules over an algebra `A` in a fibration `r`, whose base operad is the target of
a map `μ` from the left module operad. -/
abbrev operadRightModules (t : O ⟶ finPointedNerve.{u}) (μ : lmNerve.{u} ⟶ O)
    (r : C ⟶ O) (A : assNerve.{u} ⟶ C) : SSet.{u} :=
  fiber
    ((edgePreservingFunctors μ r (IsInertOver lmProj) (IsInertOver (r ≫ t))).ι ≫
      pullback.fst _ _ ≫
        (pre (assReverse ≫ assToLM)).app C)
    (yonedaEquiv (curry (fst assNerve.{u} Δ[0] ≫ A)))

/-! ### Modules over an algebra over a general operad -/

variable
  (pO : O ⟶ finPointedNerve.{u})

/-- The category of semi-inert arrows whose source is the colour `c`, that is, the fibre over `c`
of evaluation at the source. -/
abbrev operadSemiInertArrowsToOne (c : O _⦋0⦌) : SSet.{u} :=
  fiber (semiInertArrowCategory.eval pO 0) c

/-- Evaluation at the target, on the semi-inert arrows with source `c`. -/
def operadSemiInertArrowsToOne.target (c : O _⦋0⦌) :
    operadSemiInertArrowsToOne pO c ⟶ O :=
  CategoryStruct.comp (pullback.fst _ _) (semiInertArrowCategory.eval pO 1)

/-- The part of the semi-inert arrows with source `c` that consists of null arrows. -/
def operadSemiInertArrowsToOne.null (c : O _⦋0⦌) :
    (operadSemiInertArrowsToOne pO c).Subcomplex :=
  nullArrows pO |>.preimage (pullback.fst _ _)

/-- Functors to `C` over `O`, defined on the semi-inert arrows with source `c`, that take edges
with inert target to inert edges. Such a functor is a module over an algebra when it agrees with
that algebra on the null arrows. -/
def operadPremodules (c : O _⦋0⦌) (q : C ⟶ O) :
    (relativeFunctorSpace (operadSemiInertArrowsToOne.target pO c) q).Subcomplex :=
  edgePreservingFunctors _ q
    (fun edge => IsInertOver pO ((operadSemiInertArrowsToOne.target pO c).app _ edge))
    (IsInertOver (q ≫ pO))

/-- Modules over the algebra `A`: those points of `operadPremodules` whose restriction to the
null arrows is `A` applied to the target, taken as a fibre of the restriction map. -/
abbrev operadModules (c : O _⦋0⦌) (q : C ⟶ O) (A : O ⟶ C) : SSet.{u} :=
  fiber
    ((operadPremodules pO c q).ι ≫ pullback.fst _ _ ≫
      (pre (operadSemiInertArrowsToOne.null pO c).ι).app C)
    (yonedaEquiv (curry
      (fst _ Δ[0] ≫ (operadSemiInertArrowsToOne.null pO c).ι ≫
        operadSemiInertArrowsToOne.target pO c ≫ A)))

end SSet
