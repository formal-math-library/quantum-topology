import Canon.DerivedGeometry.DG.HomComplex
import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.Lemmas.DerivedGeometry.DGModule.Component

/-!
# The number of elements of a finite dg module

If a finite dg module has the homology of a module `M` in degree zero, then its number of elements
is that of `M` times a square.  Hence `M` has no semifree resolution on finitely many generators
over a finite algebra, if the number of elements is a square for the algebra and is not for `M`.

## Main results

* `DerivedGeometry.DGModule.card_eq_card_mul_sq`: the number of elements.
* `DerivedGeometry.DGModule.infinite_basis_of_card`: modules without finite resolutions.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {F M : DGModule A}

/-- A subgroup that holds the homogeneous parts of an element holds the element. -/
theorem mem_of_component_mem {H : AddSubgroup M.carrier} {x : M.carrier}
    (h : ∀ n, M.component n x ∈ H) : x ∈ H := by
  classical
  let _ := M.isInternal.chooseDecomposition
  rw [← DirectSum.sum_support_decompose M.deg x]
  exact sum_mem fun n _ => h n

/-- The homogeneous parts of the image under a map of degree zero. -/
theorem component_apply {f : F.carrier →+ M.carrier} (hf : f ∈ gradedHom F M 0) (n : ℤ)
    (x : F.carrier) : M.component n (f x) = f (F.component n x) := by
  induction x using F.induction_on with
  | h₀ => simp
  | hmem m y hy =>
    have hfy : f y ∈ M.deg m := by simpa using hf.1 hy
    by_cases hm : m = n
    · subst hm
      rw [component_of_mem hy, component_of_mem hfy]
    · rw [component_of_mem_ne hy hm, component_of_mem_ne hfy hm, map_zero]
  | hadd y z hy hz => simp only [map_add, hy, hz]

/-- If a finite dg module has the homology of a module `M` in degree zero, then its number of
elements is that of `M` times the square of the number of boundaries. -/
theorem card_eq_card_mul_sq (hM : ∀ n ≠ 0, M.deg n = ⊥) {f : F.carrier →+ M.carrier}
    (hf : f ∈ homCycles F M 0)
    (h₀ : ∀ y ∈ M.cycles 0, ∃ x ∈ F.cycles 0, f x - y ∈ M.boundaries 0)
    (h : ∀ n, ∀ x ∈ F.cycles n, f x ∈ M.boundaries n → x ∈ F.boundaries n) :
    Nat.card F.carrier = Nat.card M.carrier * Nat.card F.d.range ^ 2 := by
  have hdeg (y : M.carrier) : y ∈ M.deg 0 := mem_of_component_mem fun n => by
    by_cases hn : n = 0
    · exact hn ▸ M.component_mem n y
    · have := M.component_mem n y
      rw [hM n hn, AddSubgroup.mem_bot] at this
      exact this ▸ zero_mem _
  have hd (y : M.carrier) : M.d y = 0 := by
    have := M.d_mem (hdeg y)
    rwa [hM _ (by lia), AddSubgroup.mem_bot] at this
  have hfd (x : F.carrier) : f (F.d x) = 0 := by
    have := DFunLike.congr_fun (show homD F M 0 f = 0 from hf.2) x
    simpa [hd] using this
  let g : F.d.ker →+ M.carrier := f.comp F.d.ker.subtype
  have hsurj : Function.Surjective g := fun y => by
    obtain ⟨x, hx, w, -, hw⟩ := h₀ y ⟨hdeg y, hd y⟩
    exact ⟨⟨x, hx.2⟩, sub_eq_zero.1 (hw.symm.trans (hd w))⟩
  have hker : g.ker.map F.d.ker.subtype = F.d.range := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine mem_of_component_mem fun n => ?_
      have hdx := F.component_d (n - 1) x.1
      rw [sub_add_cancel, show F.d x.1 = 0 from x.2, map_zero] at hdx
      have hfx : f (F.component n x.1) = 0 := by
        rw [← component_apply hf.1, show f x.1 = 0 from hx, map_zero]
      obtain ⟨w, -, hw⟩ := h n _ ⟨F.component_mem n x.1, hdx.symm⟩ (hfx ▸ zero_mem _)
      exact ⟨w, hw⟩
    · rintro ⟨w, rfl⟩
      exact ⟨⟨F.d w, F.d_d w⟩, hfd w, rfl⟩
  rw [← F.d.ker.card_mul_index, AddSubgroup.index_ker, ← g.ker.card_mul_index,
    AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top, ← hker,
    AddSubgroup.card_map_of_injective F.d.ker.subtype_injective]
  ring

/-- A semifree module over a finite algebra whose number of elements is a square has infinitely many
generators, if its homology is a module in degree zero whose number of elements is not a square. -/
theorem infinite_basis_of_card {Q : SemifreeModule A} [Finite A.carrier]
    (hA : IsSquare (Nat.card A.carrier)) (hM : ∀ n ≠ 0, M.deg n = ⊥)
    (hsq : ¬ IsSquare (Nat.card M.carrier)) {f : Q.toDGModule.carrier →+ M.carrier}
    (hf : f ∈ homCycles Q.toDGModule M 0)
    (h₀ : ∀ y ∈ M.cycles 0, ∃ x ∈ Q.toDGModule.cycles 0, f x - y ∈ M.boundaries 0)
    (h : ∀ n, ∀ x ∈ Q.toDGModule.cycles n, f x ∈ M.boundaries n → x ∈ Q.toDGModule.boundaries n) :
    Infinite Q.basis := by
  refine not_finite_iff_infinite.1 fun _ => hsq ?_
  have : Fintype Q.basis := Fintype.ofFinite _
  have e : Nat.card Q.toDGModule.carrier = Nat.card A.carrier ^ Nat.card Q.basis :=
    (Nat.card_congr (Finsupp.equivFunOnFinite (α := Q.basis) (M := A.carrier))).trans Nat.card_fun
  rw [card_eq_card_mul_sq hM hf h₀ h] at e
  have hb : Nat.card Q.toDGModule.d.range ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero, mul_zero] at e
    exact pow_ne_zero _ Nat.card_pos.ne' e.symm
  obtain ⟨c, hc⟩ := hA.pow (Nat.card Q.basis)
  rw [hc, ← sq] at e
  obtain ⟨d, rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).1 (Dvd.intro_left _ e)
  exact ⟨d, Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hb) 2) (by rw [e]; ring)⟩

end DerivedGeometry.DGModule
