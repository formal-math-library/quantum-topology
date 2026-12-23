/-
Total spaces of cosimplicial spaces with an extra codegeneracy.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.Obstruction
import Canon.Lemmas.ComplementaryLemmas.TotTower.Spectrum
import Canon.Lemmas.StableHomotopy.LevelHomotopy
import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# Cosimplicial objects with an extra codegeneracy

A coaugmentation `X → Y` with an extra codegeneracy makes the total space of the cosimplicial space
`Y` homotopy equivalent to `X`. More precisely, forgetting at least the last level of a family of
maps `Δᵏ → Yᵏ` is homotopic to a map that factors through `X`.

## Main definitions and statements

* `ComplementaryLemmas.ExtraCodegeneracy`: an extra codegeneracy.
* `ComplementaryLemmas.ExtraCodegeneracy.contract`: the homotopy.
* `ComplementaryLemmas.ExtraCodegeneracy.homotopyGroupMap_totSpectrumMap`: its effect on the homotopy
  groups of the total spectra of a cosimplicial spectrum.
-/

universe v' u' v u

open CategoryTheory Opposite
open scoped Simplicial unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- An extra codegeneracy of a coaugmented cosimplicial object `X → Y`: maps `Y⁰ → X` and
`Yᵏ⁺¹ → Yᵏ` that behave like a codegeneracy before the first one. -/
structure ExtraCodegeneracy {C : Type u} [Category.{v} C] {X : C} {Y : CosimplicialObject C}
    (ε : (CosimplicialObject.const C).obj X ⟶ Y) where
  /-- The map `Y⁰ → X`. -/
  first : Y.obj ⦋0⦌ ⟶ X
  /-- The map `Yᵏ⁺¹ → Yᵏ`. -/
  shift (k : ℕ) : Y.obj ⦋k + 1⦌ ⟶ Y.obj ⦋k⦌
  app_first : ε.app ⦋0⦌ ≫ first = 𝟙 X
  δ_one_shift : Y.δ (n := 0) 1 ≫ shift 0 = first ≫ ε.app ⦋0⦌
  δ_zero_shift (k : ℕ) : Y.δ (n := k) 0 ≫ shift k = 𝟙 _
  δ_succ_shift (k : ℕ) (i : Fin (k + 2)) :
    Y.δ (n := k + 1) i.succ ≫ shift (k + 1) = shift k ≫ Y.δ (n := k) i

section Simplex

variable {k : ℕ}

/-- The point of `Δᵏ⁺¹` that divides the segment from a point `z` of the face opposite to the vertex
`0` to this vertex in the ratio `t`. -/
def towardZero (t : I) (z : stdSimplex ℝ (Fin (k + 1))) : stdSimplex ℝ (Fin (k + 2)) :=
  ⟨Fin.cons (t : ℝ) fun i => (1 - t : ℝ) * z i, fun i => by
    induction i using Fin.cases with
    | zero => exact t.2.1
    | succ i => exact mul_nonneg (sub_nonneg.2 t.2.2) (z.2.1 i), by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
    rw [show ∑ i, z i = 1 from z.2.2]
    ring⟩

theorem continuous_towardZero :
    Continuous fun p : I × stdSimplex ℝ (Fin (k + 1)) => towardZero p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  induction i using Fin.cases with
  | zero => exact continuous_subtype_val.comp continuous_fst
  | succ i =>
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

theorem towardZero_zero (z : stdSimplex ℝ (Fin (k + 1))) :
    towardZero 0 z = stdSimplex.map (Fin.succAbove 0) z := by
  refine stdSimplex.ext (funext fun j => ?_)
  induction j using Fin.cases with
  | zero => exact (map_succAbove_self 0 z).symm
  | succ j =>
    refine Eq.trans ?_ (map_succAbove_apply 0 z j).symm
    exact (congrArg (· * z j) (sub_zero (1 : ℝ))).trans (one_mul _)

theorem towardZero_map (t : I) (i : Fin (k + 2)) (z : stdSimplex ℝ (Fin (k + 1))) :
    towardZero t (stdSimplex.map i.succAbove z) =
      stdSimplex.map i.succ.succAbove (towardZero t z) := by
  refine stdSimplex.ext (funext fun j => ?_)
  induction j using Fin.cases with
  | zero => exact (map_succAbove_apply i.succ (towardZero t z) 0).symm
  | succ j =>
    change (1 - t : ℝ) * stdSimplex.map i.succAbove z j = _
    induction j using i.succAboveCases with
    | x => rw [map_succAbove_self, map_succAbove_self, mul_zero]
    | p j =>
      rw [map_succAbove_apply, ← Fin.succ_succAbove_succ, map_succAbove_apply]
      rfl

theorem towardZero_one (z z' : stdSimplex ℝ (Fin (k + 1))) : towardZero 1 z = towardZero 1 z' := by
  refine stdSimplex.ext (funext fun j => ?_)
  induction j using Fin.cases with
  | zero => rfl
  | succ j =>
    change (1 - 1 : ℝ) * z j = (1 - 1 : ℝ) * z' j
    rw [sub_self, zero_mul, zero_mul]

theorem towardZero_one_point (z : stdSimplex ℝ (Fin 1)) :
    towardZero 1 z = stdSimplex.map (Fin.succAbove 1) z := by
  refine stdSimplex.ext (funext fun j => ?_)
  induction j using (1 : Fin 2).succAboveCases with
  | x =>
    rw [map_succAbove_self]
    change (1 - 1 : ℝ) * z 0 = 0
    rw [sub_self, zero_mul]
  | p j =>
    rw [map_succAbove_apply, Subsingleton.elim j 0]
    have h : z 0 = 1 := (Fin.sum_univ_one _).symm.trans z.2.2
    exact h.symm

end Simplex

/-- The value at the level `0` of a family of maps `Δᵏ → Yᵏ`. -/
def TotFamily.head {Y : CosimplicialObject TopCat.{u}} {M : ℕ∞} (hM : ((0 : ℕ) : ℕ∞) < M) :
    C(TotFamily Y M, Y.obj ⦋0⦌) :=
  ⟨fun f => f.1 ⟨0, hM⟩ (stdSimplex.vertex 0), (continuous_eval_const _).comp
    ((continuous_apply (A := fun k : {k : ℕ // (k : ℕ∞) < M} =>
      C(stdSimplex ℝ (Fin (k.1 + 1)), Y.obj ⦋k.1⦌)) ⟨0, hM⟩).comp continuous_subtype_val)⟩

namespace ExtraCodegeneracy

section Map

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {X : C}
  {Y : CosimplicialObject C} {ε : (CosimplicialObject.const C).obj X ⟶ Y}

/-- The image of an extra codegeneracy under a functor. -/
def map (e : ExtraCodegeneracy ε) (F : C ⥤ D) :
    ExtraCodegeneracy (Y := ((CosimplicialObject.whiskering C D).obj F).obj Y)
      ((Functor.constComp _ X F).inv ≫ Functor.whiskerRight ε F) where
  first := F.map e.first
  shift k := F.map (e.shift k)
  app_first := (congrArg (· ≫ F.map e.first) (Category.id_comp _)).trans
    ((F.map_comp _ _).symm.trans ((congrArg F.map e.app_first).trans (F.map_id X)))
  δ_one_shift := (F.map_comp _ _).symm.trans ((congrArg F.map e.δ_one_shift).trans
    ((F.map_comp _ _).trans (congrArg (F.map e.first ≫ ·) (Category.id_comp _).symm)))
  δ_zero_shift k := (F.map_comp _ _).symm.trans
    ((congrArg F.map (e.δ_zero_shift k)).trans (F.map_id _))
  δ_succ_shift k i := (F.map_comp _ _).symm.trans ((congrArg F.map (e.δ_succ_shift k i)).trans
    (F.map_comp _ _))

/-- An extra degeneracy of an augmented simplicial object is an extra codegeneracy of the
coaugmented cosimplicial object in the opposite category. -/
def ofExtraDegeneracy {A : SimplicialObject.Augmented C} (e : A.ExtraDegeneracy) :
    ExtraCodegeneracy A.rightOp.hom where
  first := e.s'.op
  shift k := (e.s k).op
  app_first := congrArg Quiver.Hom.op e.s'_comp_ε
  δ_one_shift := congrArg Quiver.Hom.op e.s₀_comp_δ₁
  δ_zero_shift k := congrArg Quiver.Hom.op (e.s_comp_δ₀ k)
  δ_succ_shift k i := congrArg Quiver.Hom.op (e.s_comp_δ k i)

/-- The extra codegeneracy of a constant cosimplicial object. -/
def const (X : C) : ExtraCodegeneracy (𝟙 ((CosimplicialObject.const C).obj X)) where
  first := 𝟙 X
  shift _ := 𝟙 X
  app_first := Category.comp_id _
  δ_one_shift := rfl
  δ_zero_shift _ := Category.comp_id _
  δ_succ_shift _ _ := rfl

end Map

section Spaces

variable {X : TopCat.{u}} {Y : CosimplicialObject TopCat.{u}}
  {ε : (CosimplicialObject.const TopCat).obj X ⟶ Y} (e : ExtraCodegeneracy ε) {M N : ℕ∞}
  (h : N + 1 ≤ M)

theorem succ_lt (h : N + 1 ≤ M) {k : ℕ} (hk : (k : ℕ∞) < N) : ((k + 1 : ℕ) : ℕ∞) < M := by
  refine lt_of_lt_of_le ?_ h
  rw [Nat.cast_add, Nat.cast_one]
  exact (ENat.add_lt_add_iff_right ENat.one_ne_top).2 hk

/-- The homotopy that moves the maps `f_k` of a family towards the value of `f_0`: at time `t` the
`k`-th map sends `z` to the image under the extra codegeneracy of the value of `f_{k+1}` at the
point of ratio `t` between `z` and the vertex `0`. -/
def contract : C(TotFamily Y M × I, TotFamily Y N) where
  toFun p := ⟨fun k => ⟨fun z =>
        (e.shift k.1).hom (p.1.1 ⟨k.1 + 1, succ_lt h k.2⟩ (towardZero p.2 z)),
      (e.shift k.1).hom.continuous.comp ((p.1.1 _).continuous.comp
        (continuous_towardZero.comp (continuous_const.prodMk continuous_id)))⟩, fun k hk i z => by
    have h1 := p.1.2 (k + 1) (succ_lt h hk) i.succ (towardZero p.2 z)
    have h2 := ConcreteCategory.congr_hom (e.δ_succ_shift k i)
      (p.1.1 ⟨k + 1, succ_lt h ((Nat.cast_lt.2 k.lt_succ_self).trans hk)⟩ (towardZero p.2 z))
    change (e.shift (k + 1)).hom (p.1.1 ⟨k + 1 + 1, succ_lt h hk⟩
      (towardZero p.2 (stdSimplex.map i.succAbove z))) = _
    rw [towardZero_map, h1]
    exact h2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine (e.shift k.1).hom.continuous.comp (continuous_eval.comp
      ((((continuous_apply _).comp continuous_subtype_val).comp
        (continuous_fst.comp continuous_fst)).prodMk (continuous_towardZero.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

theorem contract_zero (f : TotFamily Y M) :
    e.contract h (f, 0) = TotFamily.restrict (le_self_add.trans h) f := by
  refine Subtype.ext (funext fun k => ContinuousMap.ext fun z => ?_)
  change (e.shift k.1).hom (f.1 ⟨k.1 + 1, succ_lt h k.2⟩ (towardZero 0 z)) =
    f.1 ⟨k.1, k.2.trans_le (le_self_add.trans h)⟩ z
  rw [towardZero_zero, f.2 k.1 (succ_lt h k.2) 0 z]
  exact ConcreteCategory.congr_hom (e.δ_zero_shift k.1) _

theorem contract_one (f : TotFamily Y M) (h0 : ((0 : ℕ) : ℕ∞) < M)
    (k : {k : ℕ // (k : ℕ∞) < N}) (z : stdSimplex ℝ (Fin (k.1 + 1)))
    (w : stdSimplex ℝ (Fin (0 + 1))) :
    (e.contract h (f, 1)).1 k z = (ε.app ⦋k.1⦌).hom (e.first.hom (f.1 ⟨0, h0⟩ w)) := by
  obtain ⟨k, hk⟩ := k
  change (e.shift k).hom (f.1 ⟨k + 1, succ_lt h hk⟩ (towardZero 1 z)) = _
  induction k with
  | zero =>
    obtain rfl : z = w := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
    rw [towardZero_one_point, f.2 0 (succ_lt h hk) 1 z]
    exact ConcreteCategory.congr_hom e.δ_one_shift _
  | succ k ih =>
    have hk' : (k : ℕ∞) < N := (Nat.cast_lt.2 k.lt_succ_self).trans hk
    let z' : stdSimplex ℝ (Fin (k + 1)) := Classical.arbitrary _
    rw [towardZero_one z (stdSimplex.map (Fin.succAbove 0) z'), towardZero_map,
      f.2 (k + 1) (succ_lt h hk) (Fin.succ 0) (towardZero 1 z')]
    refine (ConcreteCategory.congr_hom (e.δ_succ_shift k 0) _).trans ?_
    refine (congrArg (Y.δ 0).hom (ih hk' z')).trans ?_
    exact (ConcreteCategory.congr_hom (ε.naturality (SimplexCategory.δ (n := k) 0)) _).symm

end Spaces

section Spectra

open SequentialSpectrum

variable {X : SequentialSpectrum.{u}} {Y : CosimplicialObject SequentialSpectrum.{u}}
  {ε : (CosimplicialObject.const SequentialSpectrum).obj X ⟶ Y} (e : ExtraCodegeneracy ε) {M N : ℕ∞}

/-- The map from the total spectrum to `X` that an extra codegeneracy defines: a family of maps goes
to the image of its value at the level `0`. -/
def retract (hM : ((0 : ℕ) : ℕ∞) < M) : totSpectrum Y M ⟶ X where
  app n := (Hom.app e.first n).comp (TotFamily.head hM)
  app_base n := e.first.app_base n
  app_structMap n t _ := e.first.app_structMap n t _

theorem toTotSpectrum_retract (hM : ((0 : ℕ) : ℕ∞) < M) :
    toTotSpectrum ε M ≫ e.retract hM = 𝟙 X :=
  SequentialSpectrum.hom_ext fun n x => congrArg (fun g => Hom.app g n x) e.app_first

/-- On homotopy groups, forgetting at least the last level of the families is the composite of the
map to `X` with the map that sends a point to the constant family at its images. -/
theorem homotopyGroupMap_totSpectrumMap (h : N + 1 ≤ M) (hM : ((0 : ℕ) : ℕ∞) < M) (p : ℤ) :
    (totSpectrumMap Y (le_self_add.trans h)).homotopyGroupMap p =
      (e.retract hM ≫ toTotSpectrum ε N).homotopyGroupMap p := by
  refine homotopyGroupMap_eq_of_levelHomotopy
    (fun n => (e.map (spectrumLevel n)).contract h) (fun n f => ?_) (fun n f => ?_)
    (fun n t => ?_) p
  · exact (e.map (spectrumLevel n)).contract_zero h f
  · exact Subtype.ext (funext fun k => ContinuousMap.ext fun z =>
      (e.map (spectrumLevel n)).contract_one h f hM k z _)
  · exact Subtype.ext (funext fun k => ContinuousMap.ext fun z => (e.shift k.1).app_base n)

end Spectra

end ExtraCodegeneracy

end ComplementaryLemmas
