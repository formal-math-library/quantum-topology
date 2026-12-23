import Canon.Lemmas.Bicategory.GradedWords.Deloop
import Canon.Lemmas.Bicategory.GradedWords.Dual
import Canon.Lemmas.Bicategory.GradedWords.Semisimple
import Canon.Lemmas.Bicategory.Presemisimple.Unfold
import Canon.Lemmas.CategoryTheory.Bicategory.DeloopVect

/-!
# The 2-category of words of graded finite sets is finite presemisimple

The only object of the 2-category of words of graded finite sets is simple: a fully faithful
word has exactly one multi-index, so it is invertible.  For a finite group the 2-category is a
linear 2-category and is presemisimple.

## Main results

* `GradedWords.exists_Ix_eq_singleton_of_isFullyFaithful`: a fully faithful word has exactly
  one multi-index.
* `GradedWords.isSimple_deloop`: the object of the 2-category of words is simple.
* `GradedWords.isPresemisimple_deloop`, `GradedWords.locallyLinear_deloop`: the 2-category of
  words is presemisimple and linear.
-/

universe u v

open CategoryTheory Bicategory Limits

namespace GradedWords

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The matrix with the entry `1` at the multi-indices `x` and `y` and `0` elsewhere. -/
def unitHom (S T : Word G k) {x y : List (G × ℕ)} (hx : x ∈ Ix S.letters)
    (hy : y ∈ Ix T.letters) (hdeg : deg x = deg y) : S ⟶ T where
  toFun u v := if u = x ∧ v = y then 1 else 0
  supp u v h := by
    have h' : u = x ∧ v = y := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨hx, hy, hdeg⟩

/-- The row at `x` of the matrix with the entry `1` at `x` and `y` is the basis vector of `y`. -/
theorem unitHom_toFun_self (S T : Word G k) {x y : List (G × ℕ)} (hx : x ∈ Ix S.letters)
    (hy : y ∈ Ix T.letters) (hdeg : deg x = deg y) :
    (unitHom S T hx hy hdeg).toFun x = Pi.single y 1 := by
  funext v
  simp only [unitHom, true_and, Pi.single_apply]

/-- Two words with exactly one multi-index each, of the same degree, are isomorphic. -/
def isoOfIxEqSingleton {S T : Word G k} {x y : List (G × ℕ)} (hS : Ix S.letters = {x})
    (hT : Ix T.letters = {y}) (hdeg : deg x = deg y) : S ≅ T where
  hom := unitHom S T (hS ▸ Finset.mem_singleton_self x) (hT ▸ Finset.mem_singleton_self y) hdeg
  inv := unitHom T S (hT ▸ Finset.mem_singleton_self y) (hS ▸ Finset.mem_singleton_self x)
    hdeg.symm
  hom_inv_id := by
    apply hom_ext_row
    intro u hu
    rw [hS, Finset.mem_singleton] at hu
    subst hu
    rw [comp_toFun_eq_app, unitHom_toFun_self, app_single, unitHom_toFun_self,
      id_toFun_eq_single (hS ▸ Finset.mem_singleton_self u)]
  inv_hom_id := by
    apply hom_ext_row
    intro u hu
    rw [hT, Finset.mem_singleton] at hu
    subst hu
    rw [comp_toFun_eq_app, unitHom_toFun_self, app_single, unitHom_toFun_self,
      id_toFun_eq_single (hT ▸ Finset.mem_singleton_self u)]

omit [AddCommGroup G] in
/-- If two lists of letters have one multi-index each, their concatenation has one multi-index, the
concatenation of the two. -/
theorem Ix_append_eq_singleton {l l' : List (Finset (G × ℕ))} {x y : List (G × ℕ)}
    (hl : Ix l = {x}) (hl' : Ix l' = {y}) : Ix (l ++ l') = {x ++ y} := by
  ext u
  rw [mem_Ix_append, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [hl, Finset.mem_singleton] at ha
    rw [hl', Finset.mem_singleton] at hb
    rw [ha, hb]
  · rintro rfl
    exact ⟨x, hl ▸ Finset.mem_singleton_self x, y, hl' ▸ Finset.mem_singleton_self y, rfl⟩

omit [AddCommGroup G] [Field k] in
/-- The multi-indices of the line of degree `g` form the set of the one list `[(g, 0)]`. -/
theorem Ix_line (g : G) : Ix (line g : Word G k).letters = {[(g, 0)]} := by
  ext u
  rw [mem_Ix_line, Finset.mem_singleton]

omit [AddCommGroup G] in
/-- The multi-indices of the empty list of letters form the set of the empty list. -/
theorem Ix_nil_eq : Ix ([] : List (Finset (G × ℕ))) = {[]} :=
  rfl

/-- The empty word is simple: it is isomorphic to the line of degree `0`. -/
theorem simple_nil : Simple (Word.nil : Word G k) :=
  haveI := simple_line (k := k) (0 : G)
  Simple.of_iso (isoOfIxEqSingleton (S := (Word.nil : Word G k)) (T := line 0) Ix_nil_eq
    (Ix_line 0) (by simp))

/-- A fully faithful 1-morphism of the 2-category of words has exactly one multi-index. -/
theorem exists_Ix_eq_singleton_of_isFullyFaithful {A X : Deloop G k} (V : A ⟶ X)
    (hV : IsFullyFaithful V) : ∃ x : List (G × ℕ), Ix (V : Word G k).letters = {x} := by
  obtain ⟨hfull, hfaith⟩ := hV (MonoidalSingleObj.star _)
  have hmap : ∀ (φ : (Word.nil : Word G k) ⟶ Word.nil) (u v : List (G × ℕ)),
      ((postcomp (MonoidalSingleObj.star _) V).map φ).toFun u v =
        φ.toFun [] [] * (if u = v ∧ u ∈ Ix (V : Word G k).letters then 1 else 0) :=
    fun φ u v => by
    change (tensorHom φ (𝟙 (V : Word G k))).toFun u v = _
    rw [tensorHom_toFun]
    rfl
  have hne : (Ix (V : Word G k).letters).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 : (postcomp (MonoidalSingleObj.star _) V).map (𝟙 (Word.nil : Word G k)) =
        (postcomp (MonoidalSingleObj.star _) V).map 0 := by
      apply hom_ext_valid
      intro u hu
      change u ∈ Ix (V : Word G k).letters at hu
      rw [hempty] at hu
      exact absurd hu (Finset.notMem_empty u)
    have h2 := congrArg (fun φ : (Word.nil : Word G k) ⟶ Word.nil => φ.toFun [] [])
      ((postcomp (MonoidalSingleObj.star _) V).map_injective h1)
    simp only [id_toFun, Word.letters_nil, mem_Ix_nil, and_self, if_true, zero_toFun] at h2
    exact one_ne_zero h2
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩⟩
  by_contra hyx
  obtain ⟨φ, hφ⟩ := (postcomp (MonoidalSingleObj.star _) V).map_surjective
    (X := (Word.nil : Word G k)) (Y := (Word.nil : Word G k))
    (unitHom (V : Word G k) (V : Word G k) hx hx rfl)
  have h1 := hmap φ x x
  have h2 := hmap φ y y
  rw [hφ] at h1 h2
  simp only [unitHom, and_self, if_true, hx, hy, mul_one, hyx, if_false] at h1 h2
  rw [← h1] at h2
  exact zero_ne_one h2

/-- The object of the 2-category of words is simple. -/
theorem isSimple_deloop (X : Deloop G k) : IsSimple X := by
  refine ⟨fun h => ?_, fun A V hV => Or.inr ?_⟩
  · have := simple_nil (G := G) (k := k)
    exact Simple.not_isZero (Word.nil : Word G k) (h.isZero (𝟙 X))
  · obtain ⟨x, hx⟩ := exists_Ix_eq_singleton_of_isFullyFaithful V hV
    have e₁ : (Word.nil : Word G k) ≅ (V : Word G k).append (line (-deg x)) :=
      isoOfIxEqSingleton Ix_nil_eq (Ix_append_eq_singleton hx (Ix_line _)) (by simp)
    have e₂ : (line (-deg x) : Word G k).append V ≅ Word.nil :=
      isoOfIxEqSingleton (Ix_append_eq_singleton (Ix_line _) hx) Ix_nil_eq (by simp)
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (a := A) (b := X) (f := V)
      (g := (line (-deg x) : Word G k)) e₁ e₂, ⟨Iso.refl _⟩⟩

variable (G k)

/-- The 2-category of words of graded finite sets is a linear 2-category. -/
theorem locallyLinear_deloop : LocallyLinear k (Deloop G k) :=
  MonoidalSingleObj.locallyLinear k (Word G k) fun _ _ => inferInstance

/-- The 2-category of words of graded finite sets over a countable group is presemisimple. -/
theorem isPresemisimple_deloop [Countable G] :
    letI := locallyLinear_deloop G k
    Presemisimple k (Deloop G k) :=
  letI := locallyLinear_deloop G k
  haveI := MonoidalSingleObj.isLocallyAdditive (Word G k)
  Presemisimple.mk_of_isLocallySemisimple (MonoidalSingleObj.isLocallySemisimple (Word G k))
    (fun f => MonoidalSingleObj.isLeftAdjoint_of_hasRightDual (C := Word G k) f)
    (fun f => MonoidalSingleObj.isRightAdjoint_of_hasLeftDual (C := Word G k) f)
    (fun X => exists_isDirectSum_of_isSimple (isSimple_deloop X))
    fun _ => simple_nil

/-- The categories of 1-morphisms of the 2-category of words of graded finite sets over a
finite group are finite semisimple. -/
theorem isFiniteSemisimpleCategory_deloop [Fintype G] (A X : Deloop G k) :
    IsFiniteSemisimpleCategory (A ⟶ X) k :=
  inferInstanceAs (IsFiniteSemisimpleCategory (Word G k) k)

/-- The simple objects of the 2-category of words fall into finitely many classes. -/
theorem finite_simple_deloop :
    Finite (Quot fun X Y : {X : Deloop G k // IsSimple X} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) :=
  haveI : Finite (Deloop G k) := inferInstanceAs (Finite Unit)
  Finite.of_surjective _ Quot.mk_surjective

end GradedWords
