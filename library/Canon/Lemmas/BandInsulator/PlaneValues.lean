import Canon.Lemmas.BandInsulator.ClassGroups
import Canon.Lemmas.BandInsulator.SystemRelations
import Canon.Lemmas.FreeFermion.Table
import Canon.Lemmas.KTheory.GradedKaroubi

/-!
# Karoubi's group over the torus of dimension two

Over the Brillouin torus of a plane Karoubi's group sees more than the groups of its points: the
Chern number of a band in class A, and the invariant of quantum spin Hall insulators in class AII.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.karoubiK_plane_A`: `ℤ × ℤ` for class A.
* `AltlandZirnbauer.LatticeSymmetry.karoubiK_plane_AII`: `ℤ × ℤ/2` for class AII.
* `AltlandZirnbauer.LatticeSymmetry.moduleClasses_plane_A`,
  `AltlandZirnbauer.LatticeSymmetry.moduleClasses_plane_AII`: the same for the group of graded
  bundles.
-/

noncomputable section

open KTheory FreeFermion

-- the degrees are read in `ZMod n` as a commutative ring, also when `n` is prime
attribute [local instance 2000] ZMod.commRing CommRing.toRing CommSemiring.toSemiring
  CommRing.toCommSemiring

namespace AltlandZirnbauer.LatticeSymmetry

/-- One group in degree zero, none in degree one and one in degree two. -/
theorem nonempty_planeGroups {G : Fin 3 → Type*} [∀ j, AddCommGroup (G j)] {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (a : Nonempty (G 0 ≃+ A)) (h : Subsingleton (G 1))
    (b : Nonempty (G 2 ≃+ B)) :
    Nonempty (((j : Fin 3) → Fin (Nat.choose 2 j) → G j) ≃+ A × B) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun f => (a (f 0 ⟨0, Nat.one_pos⟩), b (f 2 ⟨0, Nat.one_pos⟩)))
    fun f g => Prod.ext (map_add a _ _) (map_add b _ _)) ⟨fun f g hfg => ?_, fun p => ?_⟩⟩
  · obtain ⟨h₀, h₂⟩ := Prod.ext_iff.1 hfg
    funext j k
    fin_cases j
    · obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.fin_one_eq_zero _
      exact a.injective h₀
    · exact h.elim _ _
    · obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.fin_one_eq_zero _
      exact b.injective h₂
  · refine ⟨Fin.cons (fun _ => a.symm p.1) (Fin.cons 0 (Fin.cons (fun _ => b.symm p.2)
      fun j => j.elim0)), Prod.ext (a.apply_symm_apply _) (b.apply_symm_apply _)⟩

/-- **Chern insulators**: over the torus of dimension two Karoubi's group of class A is `ℤ × ℤ`,
the rank and the Chern number. -/
theorem karoubiK_plane_A {σ : LatticeSymmetry 2} (h : σ.IsProductWithClass .A) :
    Nonempty (KaroubiK σ.twist ≃+ ℤ × ℤ) := by
  obtain ⟨-, ⟨b⟩, -⟩ := karoubiK_classGroups_complex h (s := 0) rfl
  obtain ⟨e⟩ := nonempty_planeGroups (G := fun j : Fin 3 =>
      higherK ((0 : ZMod 2) - ((j : ℕ) : ZMod 2)).val PUnit.{1} ∅)
    ((nonempty_higherK_point _).elim fun e => ((pointPhases_complexClass _).1 rfl).map e.trans)
    ((nonempty_higherK_point _).elim fun e => by
      have := (pointPhases_complexClass
        (((0 : ZMod 2) - (((1 : Fin 3) : ℕ) : ZMod 2)).val : ZMod 2)).2 rfl
      exact e.toEquiv.subsingleton)
    ((nonempty_higherK_point _).elim fun e => ((pointPhases_complexClass _).1 rfl).map e.trans)
  exact ⟨b.trans e⟩

/-- **Quantum spin Hall insulators**: over the torus of dimension two Karoubi's group of class AII
is `ℤ × ℤ/2`. -/
theorem karoubiK_plane_AII {σ : LatticeSymmetry 2} (h : σ.IsProductWithClass (.real .AII)) :
    Nonempty (KaroubiK σ.twist ≃+ ℤ × ZMod 2) := by
  obtain ⟨-, ⟨b⟩, -⟩ := karoubiK_classGroups_real h (s := 4) rfl
  obtain ⟨e⟩ := nonempty_planeGroups (G := fun j : Fin 3 =>
      higherKR ((4 : ZMod 8) - ((j : ℕ) : ZMod 8)).val RealSpace.point ∅ (Set.mapsTo_empty _ _))
    ((nonempty_higherKR_point _).elim fun e =>
      ((pointPhases_realClass _).1 (Or.inr rfl)).map e.trans)
    ((nonempty_higherKR_point _).elim fun e => by
      have := (pointPhases_realClass
        (((4 : ZMod 8) - (((1 : Fin 3) : ℕ) : ZMod 8)).val : ZMod 8)).2.2 (Or.inl rfl)
      exact e.toEquiv.subsingleton)
    ((nonempty_higherKR_point _).elim fun e =>
      ((pointPhases_realClass _).2.1 (Or.inr rfl)).map e.trans)
  exact ⟨b.trans e⟩

/-- The group of graded bundles is Karoubi's for a product with a class without odd elements. -/
theorem nonempty_moduleClasses_equiv {d : ℕ} {σ : LatticeSymmetry d} {L : CartanLabel}
    (h : σ.IsProductWithClass L) (hL : L.symmetries ≤ hamiltonianSign.ker) :
    Nonempty (ModuleClasses σ.twist ≃+ KaroubiK σ.twist) := by
  obtain ⟨p, -, -, -, -, hp, -⟩ := h
  obtain ⟨e, -⟩ := GradedTwistedBundle.exists_addEquiv_karoubiK (τ := σ.twist)
    (MonoidHom.ext fun g => (hp g).trans (hL (p g).2))
  exact ⟨e⟩

/-- **Chern insulators** in the group of graded bundles. -/
theorem moduleClasses_plane_A {σ : LatticeSymmetry 2} (h : σ.IsProductWithClass .A) :
    Nonempty (ModuleClasses σ.twist ≃+ ℤ × ℤ) := by
  obtain ⟨e⟩ := nonempty_moduleClasses_equiv h bot_le
  exact (karoubiK_plane_A h).map e.trans

/-- **Quantum spin Hall insulators** in the group of graded bundles. -/
theorem moduleClasses_plane_AII {σ : LatticeSymmetry 2} (h : σ.IsProductWithClass (.real .AII)) :
    Nonempty (ModuleClasses σ.twist ≃+ ℤ × ZMod 2) := by
  obtain ⟨e⟩ := nonempty_moduleClasses_equiv h (Subgroup.zpowers_le.2 (by decide))
  exact (karoubiK_plane_AII h).map e.trans

end AltlandZirnbauer.LatticeSymmetry

end
