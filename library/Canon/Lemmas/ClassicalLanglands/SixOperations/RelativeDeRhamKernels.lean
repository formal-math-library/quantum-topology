import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Data.Fin.Basic

/-!
# The common kernel of commuting endomorphisms of a complex

Let commuting endomorphisms `a` of a complex `L` of abelian groups be, in every degree, each
surjective on the common kernel of those before it, let `L` have cohomology in degree `0` only,
and let the endomorphisms form a regular sequence there. Then the common kernel of the `d`
endomorphisms has cohomology in degree `d` only. With no regularity its cohomology in degree `d`
is still the quotient of `H⁰(L)` by their images, and higher cohomology vanishes. With `L`
the stalk of an injective resolution and `a` some derivations, the common kernel computes the
homomorphisms out of a transfer module, and this is its relative de Rham description.

## Main results

* `KernelTower.homology_eq_zero`, `KernelTower.topMap_surjective`, `KernelTower.ker_topMap`.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace ClassicalLanglands.SixOperations

/-- Complexes of abelian groups, each the kernel of one of `d` commuting endomorphisms acting
surjectively on the one before. -/
structure KernelTower (d : ℕ) where
  /-- The kernel of the first `j` endomorphisms. -/
  cplx : ℕ → CochainComplex AddCommGrpCat.{u} ℤ
  /-- The endomorphisms. -/
  endo : Fin d → ∀ j, cplx j ⟶ cplx j
  /-- The inclusions. -/
  incl : ∀ j, cplx (j + 1) ⟶ cplx j
  endo_incl : ∀ i j, endo i (j + 1) ≫ incl j = incl j ≫ endo i j
  endo_comm : ∀ i i' j, endo i j ≫ endo i' j = endo i' j ≫ endo i j
  incl_endo_self : ∀ i : Fin d, incl i ≫ endo i i = 0
  shortExact : ∀ i : Fin d, (ShortComplex.mk (incl i) (endo i i) (incl_endo_self i)).ShortExact

namespace KernelTower

variable {d : ℕ} (T : KernelTower.{u} d)

/-- The iterated connecting map. -/
def topMap : ∀ j, j ≤ d → ((T.cplx 0).homology 0 ⟶ (T.cplx j).homology (j : ℤ))
  | 0, _ => 𝟙 _
  | j + 1, h => topMap j (Nat.le_of_succ_le h) ≫
      (T.shortExact ⟨j, h⟩).δ (j : ℤ) ((j + 1 : ℕ) : ℤ) (by simp)

/-- The connecting maps commute with the endomorphisms. -/
theorem endo_topMap (i : Fin d) : ∀ (j : ℕ) (hj : j ≤ d),
    HomologicalComplex.homologyMap (T.endo i 0) 0 ≫ T.topMap j hj =
      T.topMap j hj ≫ HomologicalComplex.homologyMap (T.endo i j) j
  | 0, _ => by simp [topMap]
  | j + 1, hj => by
    have nat := HomologicalComplex.HomologySequence.δ_naturality
      (S₁ := ShortComplex.mk _ _ (T.incl_endo_self ⟨j, hj⟩))
      (S₂ := ShortComplex.mk _ _ (T.incl_endo_self ⟨j, hj⟩))
      { τ₁ := T.endo i (j + 1)
        τ₂ := T.endo i j
        τ₃ := T.endo i j
        comm₁₂ := T.endo_incl i j
        comm₂₃ := T.endo_comm i ⟨j, hj⟩ j }
      (T.shortExact ⟨j, hj⟩) (T.shortExact ⟨j, hj⟩) (j : ℤ) ((j + 1 : ℕ) : ℤ) (by simp)
    rw [topMap, ← Category.assoc, endo_topMap i j, Category.assoc, Category.assoc, ← nat]

/-- The images of the first `j` endomorphisms on the cohomology in degree `0`. -/
def relations (j : ℕ) : AddSubgroup ((T.cplx 0).homology 0) :=
  ⨆ i : {i : Fin d // i.1 < j}, (HomologicalComplex.homologyMap (T.endo i 0) 0).hom.range

theorem relations_succ (i : Fin d) : T.relations (i + 1) =
    T.relations i ⊔ (HomologicalComplex.homologyMap (T.endo i 0) 0).hom.range := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 l.2 with h | h
    · exact le_sup_of_le_left (le_iSup_of_le ⟨l.1, h⟩ le_rfl)
    · rw [Fin.ext h]
      exact le_sup_right
  · exact le_iSup_of_le ⟨l.1, l.2.trans (Nat.lt_succ_self _)⟩ le_rfl
  · exact le_iSup_of_le ⟨i, Nat.lt_succ_self _⟩ le_rfl

/-- The endomorphisms form a regular sequence on the cohomology in degree `0`. -/
def IsRegular : Prop :=
  ∀ (i : Fin d) (m : (T.cplx 0).homology 0),
    HomologicalComplex.homologyMap (T.endo i 0) 0 m ∈ T.relations i → m ∈ T.relations i

theorem homology_top (h0 : ∀ q : ℤ, q ≠ 0 → ∀ x : (T.cplx 0).homology q, x = 0) :
    ∀ (j : ℕ) (hj : j ≤ d),
    (∀ q : ℤ, j < q → ∀ x : (T.cplx j).homology q, x = 0) ∧
      Function.Surjective (T.topMap j hj) ∧ (T.topMap j hj).hom.ker = T.relations j
  | 0, hj => by
    refine ⟨fun q hq => h0 q (ne_of_gt (by simpa using hq)), fun x => ⟨x, rfl⟩, ?_⟩
    rw [relations, iSup_eq_bot.2 fun i : {i : Fin d // i.1 < 0} => absurd i.2 (Nat.not_lt_zero _)]
    exact (AddMonoidHom.ker_eq_bot_iff _).2 fun _ _ h => h
  | j + 1, hj => by
    obtain ⟨hvan, hsurj, hker⟩ := homology_top h0 j (Nat.le_of_succ_le hj)
    let i : Fin d := ⟨j, hj⟩
    have hS := T.shortExact i
    have hsucc : (ComplexShape.up ℤ).Rel (j : ℤ) ((j + 1 : ℕ) : ℤ) := by simp
    have htop : ∀ m, T.topMap (j + 1) hj m =
        hS.δ (j : ℤ) ((j + 1 : ℕ) : ℤ) hsucc (T.topMap j (Nat.le_of_succ_le hj) m) :=
      fun m => rfl
    have hendo : ∀ m, HomologicalComplex.homologyMap (T.endo i j) j
        (T.topMap j (Nat.le_of_succ_le hj) m) =
          T.topMap j (Nat.le_of_succ_le hj) (HomologicalComplex.homologyMap (T.endo i 0) 0 m) :=
      fun m => (ConcreteCategory.congr_hom (T.endo_topMap i j (Nat.le_of_succ_le hj)) m).symm
    refine ⟨fun q hq x => ?_, fun x => ?_, le_antisymm (fun m hm => ?_) ?_⟩
    · obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1
        (hS.homology_exact₁ (q - 1) q (by simp)) x (hvan q (by omega) _)
      rw [← hy, hvan (q - 1) (by omega) y, map_zero]
    · obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1 (hS.homology_exact₁ _ _ hsucc) x
        (hvan _ (by omega) _)
      obtain ⟨m, rfl⟩ := hsurj y
      exact ⟨m, hy⟩
    · obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1 (hS.homology_exact₃ _ _ hsucc)
        (T.topMap j (Nat.le_of_succ_le hj) m) hm
      obtain ⟨g, rfl⟩ := hsurj y
      refine (T.relations_succ i).ge ?_
      rw [← sub_add_cancel m (HomologicalComplex.homologyMap (T.endo i 0) 0 g)]
      refine AddSubgroup.add_mem_sup ?_ ⟨g, rfl⟩
      rw [← hker, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
      exact (hy.symm.trans (hendo g))
    · refine (T.relations_succ i).le.trans (sup_le (hker.ge.trans fun m hm => ?_) ?_)
      · rw [AddMonoidHom.mem_ker] at hm ⊢
        exact (htop m).trans ((congrArg _ hm).trans (map_zero _))
      · rintro _ ⟨g, rfl⟩
        refine (htop _).trans ?_
        rw [← hendo]
        exact ConcreteCategory.congr_hom (hS.comp_δ _ _ hsucc) _

theorem homology_tower (h0 : ∀ q : ℤ, q ≠ 0 → ∀ x : (T.cplx 0).homology q, x = 0)
    (hreg : T.IsRegular) : ∀ (j : ℕ) (_ : j ≤ d) (q : ℤ), q ≠ j →
      ∀ x : (T.cplx j).homology q, x = 0
  | 0, _ => fun q hq => h0 q (by simpa using hq)
  | j + 1, hj => fun q hq x => by
    have hvan := homology_tower h0 hreg j (Nat.le_of_succ_le hj)
    obtain ⟨-, hsurj, hker⟩ := T.homology_top h0 j (Nat.le_of_succ_le hj)
    let i : Fin d := ⟨j, hj⟩
    have hS := T.shortExact i
    have hendo : ∀ m, HomologicalComplex.homologyMap (T.endo i j) j
        (T.topMap j (Nat.le_of_succ_le hj) m) =
          T.topMap j (Nat.le_of_succ_le hj) (HomologicalComplex.homologyMap (T.endo i 0) 0 m) :=
      fun m => (ConcreteCategory.congr_hom (T.endo_topMap i j (Nat.le_of_succ_le hj)) m).symm
    have hx : HomologicalComplex.homologyMap (T.incl j) q x = 0 := by
      by_cases hqj : q = j
      · subst hqj
        obtain ⟨m, hm⟩ := hsurj (HomologicalComplex.homologyMap (T.incl j) j x)
        have h : HomologicalComplex.homologyMap (T.endo i j) j
            (HomologicalComplex.homologyMap (T.incl j) j x) = 0 := by
          rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
            show T.incl j ≫ T.endo i j = 0 from T.incl_endo_self i,
            HomologicalComplex.homologyMap_zero]
          rfl
        rw [← hm, hendo] at h
        rw [← hm]
        have hm' : m ∈ (T.topMap j (Nat.le_of_succ_le hj)).hom.ker := by
          rw [hker]
          exact hreg i m (hker ▸ h)
        exact hm'
      · exact hvan q hqj _
    obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1
      (hS.homology_exact₁ (q - 1) q (by simp)) x hx
    rw [← hy, hvan (q - 1) (by omega) y, map_zero]

/-- The common kernel has no cohomology away from degree `d`. -/
theorem homology_eq_zero (h0 : ∀ q : ℤ, q ≠ 0 → ∀ x : (T.cplx 0).homology q, x = 0)
    (hreg : T.IsRegular) {q : ℤ} (hq : q ≠ d) (x : (T.cplx d).homology q) : x = 0 :=
  T.homology_tower h0 hreg d le_rfl q hq x

/-- The cohomology in degree `d` receives `H⁰(L)`, with no regularity. -/
theorem topMap_surjective (h0 : ∀ q : ℤ, q ≠ 0 → ∀ x : (T.cplx 0).homology q, x = 0) :
    Function.Surjective (T.topMap d le_rfl) :=
  (T.homology_top h0 d le_rfl).2.1

/-- The kernel is spanned by the images of the endomorphisms. -/
theorem ker_topMap (h0 : ∀ q : ℤ, q ≠ 0 → ∀ x : (T.cplx 0).homology q, x = 0) :
    (T.topMap d le_rfl).hom.ker = T.relations d :=
  (T.homology_top h0 d le_rfl).2.2

/-- The iterated connecting maps are natural in the tower. -/
theorem topMap_natural (T' : KernelTower.{u} d) (φ : ∀ j, T.cplx j ⟶ T'.cplx j)
    (hincl : ∀ j, T.incl j ≫ φ j = φ (j + 1) ≫ T'.incl j)
    (hendo : ∀ (i : Fin d) j, T.endo i j ≫ φ j = φ j ≫ T'.endo i j) : ∀ (j : ℕ) (hj : j ≤ d),
    HomologicalComplex.homologyMap (φ 0) 0 ≫ T'.topMap j hj =
      T.topMap j hj ≫ HomologicalComplex.homologyMap (φ j) j
  | 0, _ => by simp [topMap]
  | j + 1, hj => by
    have nat := HomologicalComplex.HomologySequence.δ_naturality
      (S₁ := ShortComplex.mk _ _ (T.incl_endo_self ⟨j, hj⟩))
      (S₂ := ShortComplex.mk _ _ (T'.incl_endo_self ⟨j, hj⟩))
      { τ₁ := φ (j + 1)
        τ₂ := φ j
        τ₃ := φ j
        comm₁₂ := (hincl j).symm
        comm₂₃ := (hendo ⟨j, hj⟩ j).symm }
      (T.shortExact ⟨j, hj⟩) (T'.shortExact ⟨j, hj⟩) (j : ℤ) ((j + 1 : ℕ) : ℤ) (by simp)
    rw [topMap, topMap, ← Category.assoc, topMap_natural T' φ hincl hendo j, Category.assoc,
      Category.assoc, ← nat]

end KernelTower

end ClassicalLanglands.SixOperations

end
