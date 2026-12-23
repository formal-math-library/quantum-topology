import Canon.AlgebraicGeometry.RanSpace.FactorizationModule
import Canon.Lemmas.ComplementaryLemmas.DoldKanGroupoid
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.CircleExtension
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.Embedding.TruncLE
import Mathlib.Algebra.Homology.Monoidal

/-!
# Points of a shifted line over a square-zero extension

A complex `V` of `k`-modules has points over each simplicial commutative `k`-algebra `A`: the space
of the complex `V ⊗ A`.  Let `V` be `k` in cohomological degree one.  Over ordinary algebras it has
one point only, as the zero complex has.  But its points over the square-zero extension of `k` by
the circle, `A = k ⊕ k[1]`, are the elements of `k`.

## Main results

* `ComplementaryLemmas.SquareZero.chainsIso`: the normalised chains of the square-zero extension are `k` in
  degrees zero and one, without differential.
* `ComplementaryLemmas.SquareZero.pointsIso`: the points of `k[-1]` over it are the discrete set `k`.
* `ComplementaryLemmas.SquareZero.ordinaryIso`, `ComplementaryLemmas.SquareZero.zeroIso`: over an ordinary algebra
  `k[-1]` has one point, and so has the zero complex over every algebra.
-/

universe u

open CategoryTheory Limits Simplicial AlgebraicTopology MonoidalCategory
open DerivedGeometry.CircleExtension

noncomputable section

namespace ComplementaryLemmas.SquareZero

section Cocycles

variable {k : Type u} [CommRing k] {ι κ : Type}

theorem cocycle_self (c : cocycles k ι) (a : ι) : c.1 a a = 0 := by
  simpa using c.2 a a a

/-- A cocycle is determined by its values at one point. -/
theorem cocycle_ext (o : ι) {c c' : cocycles k ι} (h : ∀ a, c.1 o a = c'.1 o a) : c = c' := by
  ext a b
  have h₁ := c.2 o a b
  have h₂ := c'.2 o a b
  rw [h a, h b] at h₁
  exact add_left_cancel (h₁.trans h₂.symm)

instance subsingleton_cocycles : Subsingleton (cocycles k (Fin 1)) :=
  ⟨fun c c' => cocycle_ext 0 fun a => by
    obtain rfl := Subsingleton.elim a 0
    rw [cocycle_self, cocycle_self]⟩

theorem levelMap_eq_zero_iff (f : ι → κ) (s : Level k κ) :
    levelMap f s = 0 ↔ s.fst = 0 ∧ ∀ a b, s.snd.1 (f a) (f b) = 0 := by
  rw [levelMap, TrivSqZeroExt.ext_iff]
  refine and_congr (by simp) ?_
  rw [TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_zero, Subtype.ext_iff]
  exact ⟨fun h a b => congrFun (congrFun h a) b, fun h => funext fun a => funext fun b => h a b⟩

theorem levelMap_point (f : Fin 1 → κ) (c : cocycles k κ) :
    levelMap f (TrivSqZeroExt.inr c) = 0 :=
  (levelMap_eq_zero_iff f _).2 ⟨rfl, fun a b => by
    obtain rfl := Subsingleton.elim a b
    exact cocycle_self _ _⟩

variable (k) in
/-- The cocycle on the segment with a given value. -/
def segmentCocycle : k →ₗ[k] cocycles k (Fin 2) where
  toFun a := ⟨fun i j => a * ((j : ℕ) - (i : ℕ)), fun i j l => by ring⟩
  map_add' a b := by ext; simp [add_mul]
  map_smul' a b := by ext; simp [mul_assoc]

theorem segmentCocycle_apply (a : k) : (segmentCocycle k a).1 0 1 = a := by
  simp [segmentCocycle]

end Cocycles

section Chains

variable (k : Type u) [CommRing k]

/-- The simplicial module of the square-zero extension by the circle. -/
abbrev circleModule : SimplicialObject (ModuleCat.{u} k) :=
  ((SimplicialObject.whiskering _ _).obj (forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
    forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))).obj (circleAlgebra k)

/-- The complex with the ground ring in degrees zero and one, without differential. -/
def chains : ChainComplex (ModuleCat.{u} k) ℕ where
  X n := match n with
    | 0 => ModuleCat.of k k
    | 1 => ModuleCat.of k k
    | _ + 2 => ModuleCat.of k PUnit
  d _ _ := 0

/-- The embedding of the chains in the square-zero extension. -/
def chainsMap : ∀ n, (chains k).X n ⟶ (circleModule k) _⦋n⦌
  | 0 => ModuleCat.ofHom (TrivSqZeroExt.inlAlgHom k k (cocycles k (Fin 1))).toLinearMap
  | 1 => ModuleCat.ofHom (TrivSqZeroExt.inrHom k (cocycles k (Fin 2)) ∘ₗ segmentCocycle k)
  | _ + 2 => 0

/-- The normalised chains of the square-zero extension by the circle. -/
def chainsIso : chains k ≅ (normalizedMooreComplex (ModuleCat.{u} k)).obj (circleModule k) := by
  refine normalizedIso (chainsMap k) ?_ ?_ ?_ ?_ ?_
  · rintro (_ | _ | n)
    · exact TrivSqZeroExt.inl_injective
    · refine TrivSqZeroExt.inr_injective.comp fun a b h => ?_
      have := congrArg (fun c : cocycles k (Fin 2) => c.1 0 1) h
      exact (segmentCocycle_apply (k := k) a).symm.trans
        (this.trans (segmentCocycle_apply (k := k) b))
    · exact fun _ _ _ => rfl
  · exact fun s : Level k (Fin 1) => ⟨s.fst, TrivSqZeroExt.ext rfl
      (Subsingleton.elim (α := cocycles k (Fin 1)) _ _)⟩
  · rintro (_ | n) l
    · ext
      exact levelMap_point _ (segmentCocycle k 1)
    · exact zero_comp
  · rintro (_ | n) s hs
    · replace hs := (levelMap_eq_zero_iff (k := k) (Fin.succAbove (1 : Fin 2)) s).1 (hs 0)
      refine ⟨(TrivSqZeroExt.snd (R := k) (M := cocycles k (Fin 2)) s).1 0 1,
        TrivSqZeroExt.ext hs.1.symm (cocycle_ext (0 : Fin 2) fun a => ?_)⟩
      fin_cases a
      · exact (cocycle_self _ _).trans (cocycle_self _ _).symm
      · exact segmentCocycle_apply _
    · replace hs (l : Fin (n + 2)) :=
        (levelMap_eq_zero_iff (k := k) (Fin.succAbove l.succ) s).1 (hs l)
      refine ⟨0, TrivSqZeroExt.ext (hs 0).1.symm (cocycle_ext (0 : Fin (n + 3)) fun a => ?_)⟩
      obtain ⟨l, hl⟩ : ∃ l : Fin (n + 2), a ≠ l.succ := by
        by_cases h : a = Fin.succ 0
        · exact ⟨1, fun h' => zero_ne_one (Fin.succ_injective _ (h.symm.trans h'))⟩
        · exact ⟨0, h⟩
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hl
      exact ((hs l).2 0 b).symm
  · rintro (_ | n)
    · refine Eq.trans ?_ zero_comp.symm
      ext
      exact levelMap_point (Fin.succAbove (0 : Fin 2)) (segmentCocycle k 1)
    · exact zero_comp.trans zero_comp.symm

variable {k} in
/-- A complex in degree zero gives a discrete space. -/
def discreteIso {C : ChainComplex (ModuleCat.{u} k) ℕ} (h : ∀ n, IsZero (C.X (n + 1))) :
    (SSet.doldKan k).obj C ≅ (Functor.const _).obj (C.X 0 : Type u) := by
  let X : SimplicialObject (ModuleCat.{u} k) := (Functor.const _).obj (C.X 0)
  let f : ∀ n, C.X n ⟶ X _⦋n⦌ := fun n => match n with
    | 0 => 𝟙 _
    | n + 1 => 0
  refine ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (forget (ModuleCat k))).mapIso
    (inverseIso (X := X) f ?_ (fun a => ⟨a, rfl⟩) (fun n l => zero_comp) ?_
      fun n => (h n).eq_of_src _ _)
  · rintro (_ | n)
    · exact fun a b h => h
    · have := (ModuleCat.isZero_iff_subsingleton (M := C.X (n + 1))).1 (h n)
      exact Function.injective_of_subsingleton _
  · exact fun n s hs => ⟨0, (map_zero _).trans (hs 0).symm⟩

/-- The space of a complex of modules. -/
abbrev space : CochainComplex (ModuleCat.{u} k) ℤ ⥤ SSet.{u} :=
  ComplexShape.embeddingDownNat.truncLE'Functor (ModuleCat.{u} k) ⋙ SSet.doldKan k

variable {k}

/-- In negative degrees the truncated complex is the complex itself. -/
def truncSuccIso (W : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℕ) :
    (W.truncLE' ComplexShape.embeddingDownNat).X (n + 1) ≅ W.X (-(n + 1 : ℕ)) :=
  HomologicalComplex.truncLE'XIso _ _ rfl
    (ComplexShape.Embedding.not_boundaryLE_prev _ (j := n) rfl)

/-- In degree zero the truncated complex consists of the cycles. -/
def truncZeroIso (W : CochainComplex (ModuleCat.{u} k) ℤ) :
    (W.truncLE' ComplexShape.embeddingDownNat).X 0 ≅ W.cycles 0 :=
  HomologicalComplex.truncLE'XIsoCycles _ _ (by simp)
    (ComplexShape.Embedding.boundaryLE _ (k' := 1) (by simp) (by simp; omega))

/-- A complex without terms in degrees at most zero has one point. -/
def pointIso {W : CochainComplex (ModuleCat.{u} k) ℤ} (h : ∀ n ≤ 0, IsZero (W.X n)) :
    (space k).obj W ≅ (Functor.const _).obj PUnit := by
  have := (ModuleCat.isZero_iff_subsingleton
    (M := (W.truncLE' ComplexShape.embeddingDownNat).X 0)).1
    ((IsZero.of_mono (W.iCycles 0) (h 0 le_rfl)).of_iso (truncZeroIso W))
  let e : (W.truncLE' ComplexShape.embeddingDownNat).X 0 ≃ PUnit.{u + 1} :=
    ⟨fun _ => PUnit.unit, fun _ => 0, fun _ => this.elim _ _, fun _ => rfl⟩
  exact discreteIso (fun n => (h _ (by omega)).of_iso (truncSuccIso W n)) ≪≫
    (Functor.const _).mapIso e.toIso

/-- The zero complex has one point over each algebra. -/
def zeroIso {V : CochainComplex (ModuleCat.{u} k) ℤ} (h : IsZero V)
    (U : CochainComplex (ModuleCat.{u} k) ℤ) :
    (space k).obj (V ⊗ U) ≅ (Functor.const _).obj PUnit :=
  pointIso fun _ _ => (IsZero.iff_id_eq_zero _).2 <| HomologicalComplex.mapBifunctor.hom_ext
    fun i j _ => IsZero.eq_of_src (((curriedTensor (ModuleCat.{u} k)).flip.obj (U.X j)).map_isZero
      ((HomologicalComplex.eval _ _ i).map_isZero h)) _ _

variable (k) in
/-- The ground ring in cohomological degree one. -/
abbrev shiftedLine : CochainComplex (ModuleCat.{u} k) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat.{u} k) 1).obj (𝟙_ (ModuleCat.{u} k))

/-- Tensoring with the ground ring in degree one shifts a complex. -/
def tensorIso (U : CochainComplex (ModuleCat.{u} k) ℤ) : shiftedLine k ⊗ U ≅ U⟦(-1 : ℤ)⟧ :=
  whiskerRightIso (((CochainComplex.singleFunctors (ModuleCat.{u} k)).shiftIso (-1) 1 0
    (by omega)).app (𝟙_ (ModuleCat.{u} k))).symm U ≪≫
    CochainComplex.mapBifunctorShift₁Iso (𝟙_ (CochainComplex (ModuleCat.{u} k) ℤ)) U
      (curriedTensor _) (-1) ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso (λ_ U)

/-- The ground ring in degree one has one point over an algebra without terms in negative degrees,
such as an ordinary algebra. -/
def ordinaryIso {U : CochainComplex (ModuleCat.{u} k) ℤ} (h : ∀ n < 0, IsZero (U.X n)) :
    (space k).obj (shiftedLine k ⊗ U) ≅ (Functor.const _).obj PUnit :=
  (space k).mapIso (tensorIso U) ≪≫ pointIso fun n hn => h (n + -1) (by omega)

variable (k)

/-- The chains of the square-zero extension, shifted to cohomological degrees one and zero. -/
abbrev shiftedChains : CochainComplex (ModuleCat.{u} k) ℤ :=
  ((chains k).extend ComplexShape.embeddingDownNat)⟦(-1 : ℤ)⟧

theorem shiftedChains_d (i j : ℤ) : (shiftedChains k).d i j = 0 := by
  have : ((chains k).extend ComplexShape.embeddingDownNat).d (i + -1) (j + -1) = 0 := by
    by_cases hi : ∃ a, ComplexShape.embeddingDownNat.f a = i + -1
    · obtain ⟨a, ha⟩ := hi
      by_cases hj : ∃ b, ComplexShape.embeddingDownNat.f b = j + -1
      · obtain ⟨b, hb⟩ := hj
        rw [HomologicalComplex.extend_d_eq _ _ ha hb]
        exact (congrArg (_ ≫ ·) zero_comp).trans comp_zero
      · exact (HomologicalComplex.isZero_extend_X _ _ _ fun b hb => hj ⟨b, hb⟩).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_extend_X _ _ _ fun b hb => hi ⟨b, hb⟩).eq_of_src _ _
  rw [CochainComplex.shiftFunctor_obj_d', this]
  exact smul_zero (A := _ ⟶ _) _

/-- The points of the ground ring in degree one over the square-zero extension by the circle are the
elements of the ground ring. -/
def pointsIso :
    (space k).obj (shiftedLine k ⊗ (ComplexShape.embeddingDownNat.extendFunctor _).obj
      (Abelian.DoldKan.N.obj (circleModule k))) ≅ (Functor.const _).obj k :=
  (space k).mapIso (tensorIso _ ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso
    ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} k)).mapIso
      (chainsIso k).symm)) ≪≫
    discreteIso (fun n => ((ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit)).of_iso
      ((chains k).extendXIso ComplexShape.embeddingDownNat (i := n + 2) (by simp; omega))).of_iso
        (truncSuccIso (shiftedChains k) n)) ≪≫
    (Functor.const _).mapIso ((forget (ModuleCat.{u} k)).mapIso (truncZeroIso (shiftedChains k) ≪≫
      (shiftedChains k).iCyclesIso _ _ rfl (shiftedChains_d k _ _) ≪≫
      (chains k).extendXIso ComplexShape.embeddingDownNat (i := 1) rfl))

end Chains

end ComplementaryLemmas.SquareZero
