import Canon.CobordismGeneral.ClassifyingSpace.Proofs.SignGroupoid
import Canon.Lemmas.HigherCat.GammaOfFun
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Reading a field theory in signs

A homotopy coherent map into the sign Picard groupoid gives, for each object of each level, the
parities of the letters of its value, for each path its signs and for each map of indices the signs
by which it fails to commute with that map.  This file records the laws that these numbers satisfy
and derives the laws for 1-morphisms and for unions of two.

## Main definitions

* `CobordismGeneral.Rotation.signCocycle f g p`: the sign by which recolouring along `f` and
  then `g` differs from recolouring along the composite, on words with parities `p`.
* `CobordismGeneral.Rotation.SignReading A`: the numbers read from a theory, with their laws.
* `CobordismGeneral.Rotation.SignReading.cellSign`: the sign of a 1-morphism.
* `CobordismGeneral.Rotation.SignReading.pairDefect`: the defect of the union of a pair.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismGeneral.Rotation

section Cocycle

variable {m k l : ℕ}

/-- A word with given parities. -/
def wordOfParity (p : Fin m → ZMod 2) : SignWord m :=
  ⟨(List.finRange m).filter fun c => p c = 1⟩

/-- The parities of that word are the given ones. -/
theorem parityVec_wordOfParity (p : Fin m → ZMod 2) :
    parityVec (wordOfParity p).letters = p := by
  funext β
  have hz : ∀ x : ZMod 2, (if x = 1 then 1 else 0) = x := by decide
  rw [wordOfParity, parityVec, ← List.sum_toFinset _ ((List.nodup_finRange m).filter _)]
  simp [hz]

/-- The difference between recolouring along the composite and recolouring in two steps, for
words with the parities `p`. -/
def signCocycle (f : Fin (m + 1) → Fin (k + 1)) (g : Fin (k + 1) → Fin (l + 1))
    (p : Fin m → ZMod 2) (t : Fin l) : ZMod 2 :=
  (wordOfParity p).inversions (g ∘ f) t + ((wordOfParity p).recolour f).inversions g t +
    gammaPush g ((wordOfParity p).inversions f) t

/-- For a word with parities `p` the difference is the cocycle at `p`. -/
theorem signCocycle_eq (f : Fin (m + 1) → Fin (k + 1)) (g : Fin (k + 1) → Fin (l + 1))
    (hg : g 0 = 0) {w : SignWord m} {p : Fin m → ZMod 2} (h : parityVec w.letters = p) :
    signCocycle f g p = fun t => w.inversions (g ∘ f) t + (w.recolour f).inversions g t +
      gammaPush g (w.inversions f) t :=
  funext fun t => SignWord.inversions_comp_congr f g hg
    ((parityVec_wordOfParity p).trans h.symm) t

end Cocycle

variable {Q : Type} [Category.{0} Q]

/-- The numbers read from a theory with values in the sign groupoids: parities of the values on
objects, signs of the values on paths, and the signs of the comparisons along maps of colours and
along maps of indices, each taken with the inversions of the source word added. -/
structure SignReading (A : SegalGamma ⥤ Q ⥤ SSet.{0}) where
  /-- The parities of the value on an object. -/
  parity {m : ℕ} {K : Q} (x : ((A.obj m).obj K) _⦋0⦌) : Fin m → ZMod 2
  /-- The signs of the value on a path. -/
  val {m : ℕ} {K : Q} (e : ((A.obj m).obj K) _⦋1⦌) : Fin m → ZMod 2
  /-- The signs of the comparison along a map of colours. -/
  gammaTurn {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) {K : Q}
    (x : ((A.obj m).obj K) _⦋0⦌) : Fin k → ZMod 2
  /-- The signs of the comparison along a map of indices. -/
  indexTurn {m : ℕ} {K K' : Q} (u : K ⟶ K') (x : ((A.obj m).obj K) _⦋0⦌) : Fin m → ZMod 2
  parity_gamma {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) {K : Q}
    (x : ((A.obj m).obj K) _⦋0⦌) :
    parity (((A.map f).app K).app _ x) = gammaPush f.hom.toFun (parity x)
  parity_index {m : ℕ} {K K' : Q} (u : K ⟶ K') (x : ((A.obj m).obj K) _⦋0⦌) :
    parity (((A.obj m).map u).app _ x) = parity x
  parity_edge {m : ℕ} {K : Q} (e : ((A.obj m).obj K) _⦋1⦌) :
    parity (((A.obj m).obj K).δ 1 e) = parity (((A.obj m).obj K).δ 0 e)
  val_degenerate {m : ℕ} {K : Q} (x : ((A.obj m).obj K) _⦋0⦌) :
    val (((A.obj m).obj K).σ 0 x) = 0
  val_triangle {m : ℕ} {K : Q} (σ : ((A.obj m).obj K) _⦋2⦌) :
    val (((A.obj m).obj K).δ 1 σ) =
      val (((A.obj m).obj K).δ 2 σ) + val (((A.obj m).obj K).δ 0 σ)
  val_gamma {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) {K : Q}
    (e : ((A.obj m).obj K) _⦋1⦌) :
    val (((A.map f).app K).app _ e) = gammaPush f.hom.toFun (val e) +
      gammaTurn f (((A.obj m).obj K).δ 1 e) + gammaTurn f (((A.obj m).obj K).δ 0 e)
  val_index {m : ℕ} {K K' : Q} (u : K ⟶ K') (e : ((A.obj m).obj K) _⦋1⦌) :
    val (((A.obj m).map u).app _ e) = val e +
      indexTurn u (((A.obj m).obj K).δ 1 e) + indexTurn u (((A.obj m).obj K).δ 0 e)
  gammaTurn_comp {m k l : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (g : @Quiver.Hom SegalGamma _ k l) {K : Q} (x : ((A.obj m).obj K) _⦋0⦌) :
    gammaTurn (f ≫ g) x = gammaPush g.hom.toFun (gammaTurn f x) +
      gammaTurn g (((A.map f).app K).app _ x) +
      signCocycle f.hom.toFun g.hom.toFun (parity x)
  gammaTurn_id {m : ℕ} {K : Q} (x : ((A.obj m).obj K) _⦋0⦌) :
    gammaTurn (@CategoryStruct.id SegalGamma _ m) x = 0
  indexTurn_comp {m : ℕ} {K K' K'' : Q} (u : K ⟶ K') (v : K' ⟶ K'')
    (x : ((A.obj m).obj K) _⦋0⦌) :
    indexTurn (u ≫ v) x = indexTurn u x + indexTurn v (((A.obj m).map u).app _ x)
  turn_comm {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) {K K' : Q} (u : K ⟶ K')
    (x : ((A.obj m).obj K) _⦋0⦌) :
    gammaTurn f x + indexTurn u (((A.map f).app K).app _ x) =
      gammaPush f.hom.toFun (indexTurn u x) + gammaTurn f (((A.obj m).map u).app _ x)

namespace SignReading

variable {A : SegalGamma ⥤ Q ⥤ SSet.{0}} (R : SignReading A)

/-- The sign of a 1-morphism `h` with source map `s` and target map `t`. -/
def cellSign {m : ℕ} {L L' : Q} (s t : L ⟶ L') (h : ((A.obj m).obj L) _⦋0⦌) : Fin m → ZMod 2 :=
  R.indexTurn s h + R.indexTurn t h

/-- The signs of the three edges of a composable pair add to zero. -/
theorem cellSign_triangle {m : ℕ} {L₂ L₁ L₀ : Q} (d₀ d₁ d₂ : L₂ ⟶ L₁) (s t : L₁ ⟶ L₀)
    (h₀ : d₂ ≫ s = d₁ ≫ s) (h₁ : d₂ ≫ t = d₀ ≫ s) (h₂ : d₀ ≫ t = d₁ ≫ t)
    (K : ((A.obj m).obj L₂) _⦋0⦌) :
    R.cellSign s t (((A.obj m).map d₁).app _ K) =
      R.cellSign s t (((A.obj m).map d₂).app _ K) + R.cellSign s t (((A.obj m).map d₀).app _ K) := by
  funext c
  have e : ∀ {u u' : L₂ ⟶ L₁} {v v' : L₁ ⟶ L₀}, u ≫ v = u' ≫ v' →
      R.indexTurn u K c + R.indexTurn v (((A.obj m).map u).app _ K) c =
        R.indexTurn u' K c + R.indexTurn v' (((A.obj m).map u').app _ K) c := fun {u u' v v'} h => by
    rw [← Pi.add_apply, ← R.indexTurn_comp, h, R.indexTurn_comp, Pi.add_apply]
  have g₀ := e h₀
  have g₁ := e h₁
  have g₂ := e h₂
  simp only [cellSign, Pi.add_apply] at g₀ g₁ g₂ ⊢
  grind

/-- The signs of the sides of a square add to zero. -/
theorem cellSign_square {m : ℕ} {S L L' L₀ : Q} (a b : S ⟶ L) (a' b' : S ⟶ L') (s t : L ⟶ L₀)
    (s' t' : L' ⟶ L₀) (h₀ : a ≫ s = a' ≫ s') (h₁ : a ≫ t = b' ≫ s') (h₂ : b ≫ s = a' ≫ t')
    (h₃ : b ≫ t = b' ≫ t') (D : ((A.obj m).obj S) _⦋0⦌) :
    R.cellSign s t (((A.obj m).map a).app _ D) + R.cellSign s t (((A.obj m).map b).app _ D) =
      R.cellSign s' t' (((A.obj m).map a').app _ D) +
        R.cellSign s' t' (((A.obj m).map b').app _ D) := by
  funext c
  have e : ∀ {P P' : Q} {u : S ⟶ P} {v : P ⟶ L₀} {u' : S ⟶ P'} {v' : P' ⟶ L₀}, u ≫ v = u' ≫ v' →
      R.indexTurn u D c + R.indexTurn v (((A.obj m).map u).app _ D) c =
        R.indexTurn u' D c + R.indexTurn v' (((A.obj m).map u').app _ D) c :=
    fun {P P' u v u' v'} h => by
      rw [← Pi.add_apply, ← R.indexTurn_comp, h, R.indexTurn_comp, Pi.add_apply]
  have g₀ := e h₀
  have g₁ := e h₁
  have g₂ := e h₂
  have g₃ := e h₃
  simp only [cellSign, Pi.add_apply] at g₀ g₁ g₂ g₃ ⊢
  grind

/-- Along a path of 1-morphisms the signs change by those of the paths of their ends. -/
theorem cellSign_edge {m : ℕ} {L L' : Q} (s t : L ⟶ L') (e : ((A.obj m).obj L) _⦋1⦌) :
    R.cellSign s t (((A.obj m).obj L).δ 1 e) + R.cellSign s t (((A.obj m).obj L).δ 0 e) =
      R.val (((A.obj m).map s).app _ e) + R.val (((A.obj m).map t).app _ e) := by
  funext c
  simp only [cellSign, R.val_index, Pi.add_apply]
  grind

/-- The sign of the image of a 1-morphism along a map of colours. -/
theorem cellSign_gamma {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) {L L' : Q} (s t : L ⟶ L')
    (h : ((A.obj m).obj L) _⦋0⦌) :
    R.cellSign s t (((A.map f).app L).app _ h) = gammaPush f.hom.toFun (R.cellSign s t h) +
      R.gammaTurn f (((A.obj m).map s).app _ h) + R.gammaTurn f (((A.obj m).map t).app _ h) := by
  funext c
  have hs := congrFun (R.turn_comm f s h) c
  have ht := congrFun (R.turn_comm f t h) c
  simp only [cellSign, gammaPush, Pi.add_apply] at hs ht ⊢
  simp only [ite_add_zero, Finset.sum_add_distrib]
  grind

/-- The parities of a 1-morphism are those of its source and of its target. -/
theorem parity_source_eq_target {m : ℕ} {L L' : Q} (s t : L ⟶ L')
    (h : ((A.obj m).obj L) _⦋0⦌) :
    R.parity (((A.obj m).map s).app _ h) = R.parity (((A.obj m).map t).app _ h) :=
  (R.parity_index s h).trans (R.parity_index t h).symm

/-- The defect of the union of a pair of objects: its comparison along the fold, compared with
those along the two projections. -/
def pairDefect {K : Q} (x : ((A.obj (2 : ℕ)).obj K) _⦋0⦌) : ZMod 2 :=
  R.gammaTurn SegalGamma.fold x 0 + R.gammaTurn (SegalGamma.segalMorphism 2 0) x 0 +
    R.gammaTurn (SegalGamma.segalMorphism 2 1) x 0

/-- The sign of the union of a pair of paths. -/
theorem val_fold {K : Q} (e : ((A.obj (2 : ℕ)).obj K) _⦋1⦌) :
    R.val (((A.map SegalGamma.fold).app K).app _ e) 0 =
      R.val (((A.map (SegalGamma.segalMorphism 2 0)).app K).app _ e) 0 +
        R.val (((A.map (SegalGamma.segalMorphism 2 1)).app K).app _ e) 0 +
        R.pairDefect (((A.obj (2 : ℕ)).obj K).δ 1 e) +
        R.pairDefect (((A.obj (2 : ℕ)).obj K).δ 0 e) := by
  simp [R.val_gamma, pairDefect, gammaPush, SegalGamma.fold, SegalGamma.segalMorphism,
    Fin.sum_univ_two]
  grind

/-- The sign of the union of a pair of 1-morphisms. -/
theorem cellSign_fold {L L' : Q} (s t : L ⟶ L') (h : ((A.obj (2 : ℕ)).obj L) _⦋0⦌) :
    R.cellSign s t (((A.map SegalGamma.fold).app L).app _ h) 0 =
      R.cellSign s t (((A.map (SegalGamma.segalMorphism 2 0)).app L).app _ h) 0 +
        R.cellSign s t (((A.map (SegalGamma.segalMorphism 2 1)).app L).app _ h) 0 +
        R.pairDefect (((A.obj (2 : ℕ)).map s).app _ h) +
        R.pairDefect (((A.obj (2 : ℕ)).map t).app _ h) := by
  simp [R.cellSign_gamma, pairDefect, gammaPush, SegalGamma.fold, SegalGamma.segalMorphism,
    Fin.sum_univ_two]
  grind

/-- The parity of the union of a pair is the sum of the parities. -/
theorem parity_fold {K : Q} (x : ((A.obj (2 : ℕ)).obj K) _⦋0⦌) :
    R.parity (((A.map SegalGamma.fold).app K).app _ x) 0 =
      R.parity (((A.map (SegalGamma.segalMorphism 2 0)).app K).app _ x) 0 +
        R.parity (((A.map (SegalGamma.segalMorphism 2 1)).app K).app _ x) 0 := by
  simp [R.parity_gamma, gammaPush, SegalGamma.fold, SegalGamma.segalMorphism, Fin.sum_univ_two]

/-- The unit correction of an index: the comparison along `⟨0⟩ ⟶ ⟨1⟩`. -/
def unitDefect {K : Q} (x : ((A.obj (0 : ℕ)).obj K) _⦋0⦌) : ZMod 2 :=
  R.gammaTurn SegalGamma.fromZero x 0

/-- The empty union is even. -/
theorem parity_fromZero {K : Q} (x : ((A.obj (0 : ℕ)).obj K) _⦋0⦌) :
    R.parity (((A.map SegalGamma.fromZero).app K).app _ x) 0 = 0 := by
  simp [R.parity_gamma, gammaPush]

/-- A constant path of empty unions has sign zero. -/
theorem val_fromZero {K : Q} (e : ((A.obj (0 : ℕ)).obj K) _⦋1⦌) :
    R.val (((A.map SegalGamma.fromZero).app K).app _ e) 0 =
      R.unitDefect (((A.obj (0 : ℕ)).obj K).δ 1 e) +
        R.unitDefect (((A.obj (0 : ℕ)).obj K).δ 0 e) := by
  simp [R.val_gamma, unitDefect, gammaPush]

/-- The sign of an empty 1-morphism. -/
theorem cellSign_fromZero {L L' : Q} (s t : L ⟶ L') (h : ((A.obj (0 : ℕ)).obj L) _⦋0⦌) :
    R.cellSign s t (((A.map SegalGamma.fromZero).app L).app _ h) 0 =
      R.unitDefect (((A.obj (0 : ℕ)).map s).app _ h) +
        R.unitDefect (((A.obj (0 : ℕ)).map t).app _ h) := by
  simp [R.cellSign_gamma, unitDefect, gammaPush]

end SignReading

end CobordismGeneral.Rotation
