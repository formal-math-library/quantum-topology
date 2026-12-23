import Canon.Lemmas.DerivedGeometry.DGModule.HeartObstruction
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse

/-!
# Base change of connective modules

Along a map of dg algebras without negative degrees the base change of a semifree module without
homology in negative degrees has none: the identity is homotopic to a map killing the elements of
negative degree, and so is the identity of the base change.

## Main results

* `DerivedGeometry.SemifreeModule.homologyVanishes_baseChange_of_neg`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

open DGModule

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} {M : SemifreeModule A}

/-- The base change of a module without homology in negative degrees has none. -/
theorem homologyVanishes_baseChange_of_neg (hA : ∀ m < 0, A.deg m = ⊥) (hB : ∀ m < 0, B.deg m = ⊥)
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m) (φ : A ⟶ B) {n : ℤ} (hn : n < 0) :
    (M.baseChange φ).toDGModule.HomologyVanishes n := by
  obtain ⟨s, hs, ⟨h, hh, hd⟩, hkill⟩ := exists_truncation hA hM
  rw [zero_add] at hh hd
  have hd' : homD M.toDGModule M.toDGModule 1 (-h) =
      s.comp (AddMonoidHom.id _) - AddMonoidHom.id _ := by
    rw [map_neg, hd, neg_sub, AddMonoidHom.comp_id]
  have hzero : ∀ {m : ℤ}, m < 0 → ∀ x ∈ (M.baseChange φ).degSubgroup m,
      (homBaseChange (F := M) (G := M) φ 0 s : (M.basis →₀ B.carrier) →+ _) x = 0 := by
    intro m hm x hx
    induction x using Finsupp.induction with
    | zero => exact map_zero _
    | @single_add i c x hi hc ih =>
      have hdeg : ∀ j, (Finsupp.single i c + x : M.basis →₀ B.carrier) j ∈
          B.deg (m - M.degree j) := hx
      have hci : c ∈ B.deg (m - M.degree i) := by
        have := hdeg i
        rwa [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.1 hi,
          add_zero] at this
      have hx' : x ∈ (M.baseChange φ).degSubgroup m := fun j => by
        by_cases hj : i = j
        · subst hj
          rw [Finsupp.notMem_support_iff.1 hi]
          exact zero_mem _
        · have := hdeg j
          rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hj), zero_add] at this
      have hdegi : M.degree i < 0 := lt_of_le_of_lt (le_of_not_gt fun h' => hc
        ((Submodule.mem_bot k).1 (hB (m - M.degree i) (by omega) ▸ hci))) hm
      let S : (M.basis →₀ B.carrier) →+ (M.basis →₀ B.carrier) :=
        homBaseChange (F := M) (G := M) φ 0 s
      have hsi : s (Finsupp.single i (1 : A.carrier) : M.basis →₀ A.carrier) = 0 :=
        hkill _ hdegi _ (M.gen i).mem
      refine (map_add S (Finsupp.single i c) x).trans ((congrArg₂ (· + ·) ?_ (ih hx')).trans
        (add_zero 0))
      refine (homBaseChange_single (F := M) (G := M) i c).trans ?_
      refine (congrArg (fun v : M.basis →₀ A.carrier =>
        Twist.twistPow B 0 c • M.toBaseChange φ v) hsi).trans ?_
      exact (congrArg (Twist.twistPow B 0 c • ·)
        (Finsupp.mapRange_zero (hf := map_zero φ.toAlgHom))).trans (smul_zero _)
  intro z hz
  let H : (M.baseChange φ).toDGModule.carrier →+ (M.baseChange φ).toDGModule.carrier :=
    homBaseChange (F := M) (G := M) φ 1 (-h)
  have hI : homBaseChange (F := M) (G := M) φ 0 (AddMonoidHom.id M.toDGModule.carrier) ∈
      gradedHom (M.baseChange φ).toDGModule (M.baseChange φ).toDGModule 0 :=
    homBaseChange_mem ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩
  have hIz := hI.1 hz.1
  rw [add_zero] at hIz
  have key : -z = (M.baseChange φ).toDGModule.d (H z) -
      ((1 : ℤ).negOnePow : ℤ) • H ((M.baseChange φ).toDGModule.d z) := by
    refine Eq.trans ?_ (homBaseChange_comp_sub_id φ hs (neg_mem hh) hd' z)
    exact (zero_sub z).symm.trans (congrArg (· - z) (hzero hn _ hIz).symm)
  rw [show (M.baseChange φ).toDGModule.d z = 0 from hz.2, map_zero, smul_zero, sub_zero] at key
  exact ⟨-H z, neg_mem ((homBaseChange_mem (φ := φ) (neg_mem hh)).1 hz.1),
    by rw [map_neg, ← key, neg_neg]⟩

end DerivedGeometry.SemifreeModule
