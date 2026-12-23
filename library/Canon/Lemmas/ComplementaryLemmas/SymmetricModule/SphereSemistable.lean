import Canon.Lemmas.ComplementaryLemmas.SymmetricModule.Semistable

/-!
# The sphere spectrum is semistable

An even permutation of the coordinates of a sphere is homotopic to the identity, so injections fix
all naive homotopy classes of the sphere spectrum.

## Main results

* `ComplementaryLemmas.isSemistable_sphere`
-/

open CategoryTheory OnePoint SymmetricRingSpectrum SymmetricSpectrum
open FurtherTheory.StableConjugation
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas

open SymmetricProducts

namespace SphereSemistable

/-- The boundary of a cube is stable under permutations of the coordinates. -/
theorem comp_mem_boundary {d : ℕ} (s : Equiv.Perm (Fin d)) {t : Fin d → I}
    (ht : t ∈ Cube.boundary (Fin d)) : t ∘ s.symm ∈ Cube.boundary (Fin d) := by
  obtain ⟨i, hi⟩ := ht
  refine ⟨s i, ?_⟩
  rwa [Function.comp_apply, Equiv.symm_apply_apply]

/-- The collapse `I^{d+1} → S^{d+1}`. -/
def collapse (d : ℕ) : GenLoop (Fin (d + 1)) (sphere (d + 1)) ∞ :=
  ⟨cubeToSphere d, fun _ ht => (cubeToSphere_eq_infty_iff _ _).2 ht⟩

/-- A loop after a permutation of the coordinates. -/
def permLoop {Z : Type} [TopologicalSpace Z] {z : Z} {d : ℕ} (s : Equiv.Perm (Fin d))
    (p : GenLoop (Fin d) Z z) : GenLoop (Fin d) Z z :=
  ⟨p.1.comp ⟨fun t => t ∘ s.symm, by fun_prop⟩, fun _ ht => p.2 _ (comp_mem_boundary s ht)⟩

/-- **An even permutation** of the coordinates of a sphere is homotopic to the identity. -/
theorem exists_homotopy_sphereAct {d : ℕ} (s : Equiv.Perm (Fin (d + 2)))
    (hs : Equiv.Perm.sign s = 1) : ∃ g : C(I × sphere (d + 2), sphere (d + 2)),
      (∀ x, g (0, x) = x) ∧ (∀ x, g (1, x) = sphereAct (d + 2) s x) ∧ ∀ r, g (r, ∞) = ∞ := by
  have h := mk_comp_perm s.symm (collapse (d + 1)) (permLoop s (collapse (d + 1))) fun _ => rfl
  rw [Equiv.Perm.sign_symm, hs, Units.val_one, zpow_one] at h
  obtain ⟨G⟩ : GenLoop.Homotopic (collapse (d + 1)) (permLoop s (collapse (d + 1))) :=
    Quotient.exact h.symm
  have hq := isQuotientMap_cubeToSphere (d + 1)
  have hG (r : I) (t) : G (r, Function.surjInv hq.surjective (cubeToSphere (d + 1) t)) =
      G (r, t) := by
    rcases eq_or_mem_boundary (Function.surjInv_eq hq.surjective (cubeToSphere (d + 1) t)) with
      e | ⟨e, e'⟩
    · rw [e]
    · exact ((G.eq_fst r e).trans ((collapse (d + 1)).2 _ e)).trans
        ((G.eq_fst r e').trans ((collapse (d + 1)).2 _ e')).symm
  have hg : Continuous fun r : I × sphere (d + 2) => G (r.1, Function.surjInv hq.surjective r.2) :=
    hq.continuous_lift_prod_right (by simp only [hG]; exact G.continuous)
  refine ⟨⟨_, hg⟩, fun x => ?_, fun x => ?_, fun r => ?_⟩
  · obtain ⟨t, rfl⟩ := hq.surjective x
    exact (hG 0 t).trans (G.apply_zero t)
  · obtain ⟨t, rfl⟩ := hq.surjective x
    exact ((hG 1 t).trans (G.apply_one t)).trans (sphereAct_cubeSphere s t).symm
  · obtain ⟨t, ht⟩ := hq.surjective ∞
    have hb := (cubeToSphere_eq_infty_iff _ _).1 ht
    exact (congrArg (fun x => G (r, Function.surjInv hq.surjective x)) ht.symm).trans
      ((hG r t).trans ((G.eq_fst r hb).trans ht))

/-- **Injections fix the naive homotopy classes** of the sphere spectrum. -/
theorem injectionRep_sphere (k : ℤ) (f : InjectionMonoid)
    (x : (forgetToSpectrum.obj sphereSpectrum).naiveHomotopyGroup k) :
    injectionRep _ k f x = x := by
  obtain ⟨p, -, -, rfl⟩ := LoopRep.exists_cls_eq x
  obtain ⟨m, g, hg⟩ := LoopRep.exists_agrees f p.level
  -- an even permutation that agrees with the injection
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin 2), Equiv.Perm.sign e = Equiv.Perm.sign g := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
    · exact ⟨1, h.symm⟩
    · exact ⟨Equiv.swap 0 1, h.symm⟩
  let s : Equiv.Perm (Fin (p.level + m + 2)) := Equiv.Perm.blockSum (p.level + m) 2 (g, e)
  have hs : Equiv.Perm.sign s = 1 := by
    rw [sign_blockSum, he, Int.units_mul_self]
  obtain ⟨G, h₀, h₁, hb⟩ := exists_homotopy_sphereAct s hs
  have h := injectionRep_cls f p (m + 2) s fun j =>
    (FoundationalLemmas.SymmetricRing.blockSum_val (p.level + m) 2 g e _).trans
      ((dif_pos (j.2.trans_le (Nat.le_add_right _ m))).trans (hg _ j.2))
  rw [hs, Units.val_one, one_smul] at h
  refine h.trans (Eq.trans (Eq.symm ?_) (LoopRep.cls_stab p (m + 2)))
  exact LoopRep.cls_eq_of_homotopic ⟨((p.stab (m + 2)).perm s).loop, ⟨{
    toFun := fun r => G (r.1, (p.stab (m + 2)).loop r.2)
    continuous_toFun := G.continuous.comp (continuous_fst.prodMk
      ((p.stab (m + 2)).loop.1.continuous.comp continuous_snd))
    map_zero_left := fun t => h₀ _
    map_one_left := fun t => h₁ _
    prop' := fun r t ht => by
      have e := (p.stab (m + 2)).loop.2 t ht
      exact (congrArg (fun x => G (r, x)) e).trans ((hb r).trans e.symm) }⟩, rfl⟩

end SphereSemistable

/-- **The sphere spectrum is semistable.** -/
theorem isSemistable_sphere : (forgetToSpectrum.obj sphereSpectrum).IsSemistable :=
  isSemistable_of_injectionRep SphereSemistable.injectionRep_sphere

end ComplementaryLemmas
