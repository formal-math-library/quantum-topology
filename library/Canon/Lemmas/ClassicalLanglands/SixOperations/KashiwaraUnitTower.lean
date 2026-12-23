import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamKernels

/-!
# Kernel towers with surjective endomorphisms in degree zero

Let the endomorphisms of a kernel tower be, on the cohomology in degree `0` of the bottom complex,
each surjective on the common kernel of those before it, and let the bottom complex have cohomology
in degree `0` only. Then so has every complex of the tower, and there it is the common kernel. This
is the situation dual to a regular sequence, met for functions acting on a module supported on
their zero locus.

## Main results

* `KernelTower.IsCoregular`.
* `KernelTower.homology_eq_zero_of_isCoregular`, `KernelTower.injective_bottomMap`,
  `KernelTower.range_bottomMap`.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace ClassicalLanglands.SixOperations.KernelTower

variable {d : ℕ} (T : KernelTower.{u} d)

/-- The composite of the inclusions down to the bottom complex. -/
def inclTo : ∀ j, T.cplx j ⟶ T.cplx 0
  | 0 => 𝟙 _
  | j + 1 => T.incl j ≫ inclTo j

theorem endo_inclTo (i : Fin d) : ∀ j, T.endo i j ≫ T.inclTo j = T.inclTo j ≫ T.endo i 0
  | 0 => by rw [inclTo, Category.comp_id, Category.id_comp]
  | j + 1 => by
    rw [inclTo, ← Category.assoc, T.endo_incl, Category.assoc, endo_inclTo i j, Category.assoc]

/-- The inclusions in degree `0` of cohomology. -/
def bottomMap (j : ℕ) : (T.cplx j).homology 0 ⟶ (T.cplx 0).homology 0 :=
  HomologicalComplex.homologyMap (T.inclTo j) 0

theorem endo_bottomMap (i : Fin d) (j : ℕ) :
    HomologicalComplex.homologyMap (T.endo i j) 0 ≫ T.bottomMap j =
      T.bottomMap j ≫ HomologicalComplex.homologyMap (T.endo i 0) 0 := by
  rw [bottomMap, ← HomologicalComplex.homologyMap_comp, T.endo_inclTo,
    HomologicalComplex.homologyMap_comp]

/-- Each endomorphism is surjective, in degree `0` of cohomology, on the common kernel of those
before it. -/
def IsCoregular : Prop :=
  ∀ (i : Fin d) (m : (T.cplx 0).homology 0),
    (∀ l : Fin d, l.1 < i.1 → HomologicalComplex.homologyMap (T.endo l 0) 0 m = 0) →
      ∃ m' : (T.cplx 0).homology 0,
        (∀ l : Fin d, l.1 < i.1 → HomologicalComplex.homologyMap (T.endo l 0) 0 m' = 0) ∧
          HomologicalComplex.homologyMap (T.endo i 0) 0 m' = m

theorem bottom_tower (h0 : ∀ q : ℤ, q ≠ 0 → ∀ x : (T.cplx 0).homology q, x = 0)
    (hco : T.IsCoregular) : ∀ (j : ℕ), j ≤ d →
    (∀ q : ℤ, q ≠ 0 → ∀ x : (T.cplx j).homology q, x = 0) ∧
      Function.Injective (T.bottomMap j) ∧
        ∀ m, m ∈ Set.range (T.bottomMap j) ↔
          ∀ l : Fin d, l.1 < j → HomologicalComplex.homologyMap (T.endo l 0) 0 m = 0
  | 0, _ => by
    have h : T.bottomMap 0 = 𝟙 _ := by
      rw [bottomMap, inclTo, HomologicalComplex.homologyMap_id]
    rw [h]
    exact ⟨h0, fun _ _ h ↦ h, fun m ↦ ⟨fun _ l hl ↦ absurd hl (Nat.not_lt_zero _),
      fun _ ↦ ⟨m, rfl⟩⟩⟩
  | j + 1, hj => by
    obtain ⟨hvan, hinj, hrange⟩ := bottom_tower h0 hco j (Nat.le_of_succ_le hj)
    let i : Fin d := ⟨j, hj⟩
    have hS := T.shortExact i
    have hcomp : ∀ y, T.bottomMap (j + 1) y =
        T.bottomMap j (HomologicalComplex.homologyMap (T.incl j) 0 y) := fun y ↦ by
      rw [← ConcreteCategory.comp_apply, bottomMap, bottomMap,
        ← HomologicalComplex.homologyMap_comp]
      rfl
    have hendo : ∀ m, T.bottomMap j (HomologicalComplex.homologyMap (T.endo i j) 0 m) =
        HomologicalComplex.homologyMap (T.endo i 0) 0 (T.bottomMap j m) :=
      fun m ↦ ConcreteCategory.congr_hom (T.endo_bottomMap i j) m
    have hker : ∀ y, HomologicalComplex.homologyMap (T.endo i j) 0
        (HomologicalComplex.homologyMap (T.incl j) 0 y) = 0 := fun y ↦ by
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
        show T.incl j ≫ T.endo i j = 0 from T.incl_endo_self i,
        HomologicalComplex.homologyMap_zero]
      rfl
    refine ⟨fun q hq x ↦ ?_, fun y y' h ↦ ?_, fun m ↦ ⟨?_, fun hm ↦ ?_⟩⟩
    · obtain ⟨y, rfl⟩ := (ShortComplex.ab_exact_iff _).1
        (hS.homology_exact₁ (q - 1) q (by simp)) x (hvan q hq _)
      by_cases hq1 : q - 1 = 0
      · obtain rfl : q = 1 := by omega
        obtain ⟨m', hm', hm⟩ := hco i (T.bottomMap j y) ((hrange _).1 ⟨y, rfl⟩)
        obtain ⟨y', rfl⟩ := (hrange m').2 hm'
        rw [← hendo] at hm
        rw [← hinj hm]
        exact ConcreteCategory.congr_hom (hS.comp_δ ((1 : ℤ) - 1) 1 (by simp)) y'
      · rw [hvan (q - 1) hq1 y, map_zero]
    · rw [hcomp, hcomp] at h
      have h' : HomologicalComplex.homologyMap (T.incl j) 0 (y - y') = 0 := by
        rw [map_sub, hinj h, sub_self]
      obtain ⟨z, hz⟩ := (ShortComplex.ab_exact_iff _).1
        (hS.homology_exact₁ (-1) 0 (by simp)) _ h'
      rw [← sub_eq_zero, ← hz, hvan (-1) (by omega) z, map_zero]
    · rintro ⟨y, rfl⟩ l hl
      rw [hcomp]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
      · exact (hrange _).1 ⟨_, rfl⟩ l h
      · obtain rfl : l = i := Fin.ext h
        rw [← hendo, hker, map_zero]
    · obtain ⟨z, rfl⟩ := (hrange m).2 fun l hl ↦ hm l (hl.trans j.lt_succ_self)
      have hz : HomologicalComplex.homologyMap (T.endo i j) 0 z = 0 :=
        hinj (by rw [hendo, map_zero, hm i j.lt_succ_self])
      obtain ⟨y, rfl⟩ := (ShortComplex.ab_exact_iff _).1 (hS.homology_exact₂ 0) z hz
      exact ⟨y, hcomp y⟩

/-- The complexes of the tower have cohomology in degree `0` only. -/
theorem homology_eq_zero_of_isCoregular
    (h0 : ∀ q : ℤ, q ≠ 0 → ∀ x : (T.cplx 0).homology q, x = 0) (hco : T.IsCoregular) {j : ℕ}
    (hj : j ≤ d) {q : ℤ} (hq : q ≠ 0) (x : (T.cplx j).homology q) : x = 0 :=
  (T.bottom_tower h0 hco j hj).1 q hq x

/-- In degree `0` the cohomology of a complex of the tower injects into that of the bottom one. -/
theorem injective_bottomMap (h0 : ∀ q : ℤ, q ≠ 0 → ∀ x : (T.cplx 0).homology q, x = 0)
    (hco : T.IsCoregular) {j : ℕ} (hj : j ≤ d) : Function.Injective (T.bottomMap j) :=
  (T.bottom_tower h0 hco j hj).2.1

/-- Its image is the common kernel of the first endomorphisms. -/
theorem range_bottomMap (h0 : ∀ q : ℤ, q ≠ 0 → ∀ x : (T.cplx 0).homology q, x = 0)
    (hco : T.IsCoregular) {j : ℕ} (hj : j ≤ d) (m : (T.cplx 0).homology 0) :
    m ∈ Set.range (T.bottomMap j) ↔
      ∀ l : Fin d, l.1 < j → HomologicalComplex.homologyMap (T.endo l 0) 0 m = 0 :=
  (T.bottom_tower h0 hco j hj).2.2 m

end ClassicalLanglands.SixOperations.KernelTower

end
