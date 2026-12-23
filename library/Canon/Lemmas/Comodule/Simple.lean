/-
Simple comodules: a criterion through the action of linear functionals, simple quotients, and
finite length.
-/
import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.Comodule.FunctionalAction
import Canon.Lemmas.Grothendieck.SimpleSpan

/-!
# Simple comodules and finite length

Let `A` be a coalgebra over a field `k`.

* `FDComod.simple_of_forall_act_stable`: a finite-dimensional comodule that is not zero is
  simple as soon as the zero subspace and the whole space are its only subspaces stable under
  the action of all linear functionals on `A`.
* `FDComod.exists_simple_quotient`: a comodule that is not zero has a simple quotient.
* `FDComod.hasFiniteLength`: every finite-dimensional comodule has finite length.
* `FDComod.span_simpleClasses`: for a bialgebra `A`, the classes of the simple comodules span
  the Grothendieck ring of the finite-dimensional comodules, and the class of every comodule is
  a sum of such classes (`FDComod.mk_mem_closure_simpleClasses`).
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v

namespace FDComod

section Coalgebra

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The image of a comodule map is stable under the action of every linear functional. -/
theorem act_mem_range {M N : FDComod k A} (f : M ⟶ N) (φ : A →ₗ[k] k) {w : N}
    (hw : w ∈ LinearMap.range (Hom.toLinearMap f)) :
    act φ N w ∈ LinearMap.range (Hom.toLinearMap f) := by
  obtain ⟨m, rfl⟩ := hw
  exact ⟨act φ M m, LinearMap.congr_fun (act_comm φ f) m⟩

/-- A comodule that is not zero, and in which the only subspaces stable under the action of all
linear functionals on the coalgebra are the zero subspace and the whole space, is a simple
object. -/
theorem simple_of_forall_act_stable (M : FDComod k A) [Nontrivial M]
    (h : ∀ W : Submodule k M, (∀ φ : A →ₗ[k] k, ∀ w ∈ W, act φ M w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Simple M := by
  refine ⟨fun {Y} f _ => ⟨fun hf hf0 => ?_, fun hf0 => ?_⟩⟩
  · have hsurj := ((isIso_iff_bijective_toLinearMap f).1 hf).2
    obtain ⟨v, w, hvw⟩ := exists_pair_ne M
    obtain ⟨y, rfl⟩ := hsurj v
    obtain ⟨z, rfl⟩ := hsurj w
    rw [hf0] at hvw
    exact hvw rfl
  · have hinj := injective_of_mono f
    rcases h (LinearMap.range (Hom.toLinearMap f)) (fun φ w hw => act_mem_range f φ hw) with
      hbot | htop
    · exact absurd (hom_ext (LinearMap.range_eq_bot.1 hbot)) hf0
    · exact (isIso_iff_bijective_toLinearMap f).2 ⟨hinj, LinearMap.range_eq_top.1 htop⟩

/-- A comodule of dimension zero is a zero object. -/
theorem isZero_of_finrank_eq_zero (M : FDComod k A) (h : Module.finrank k M = 0) :
    Limits.IsZero M := by
  have hsub : Subsingleton M := (Module.finrank_eq_zero_iff_of_free k M).1 h
  rw [Limits.IsZero.iff_id_eq_zero]
  exact hom_ext (LinearMap.ext fun v => Subsingleton.elim _ _)

/-- A simple comodule is not of dimension zero. -/
theorem finrank_ne_zero_of_simple (M : FDComod k A) [Simple M] : Module.finrank k M ≠ 0 :=
  fun h => Simple.not_isZero M (isZero_of_finrank_eq_zero M h)

/-- A comodule that is not zero has a simple quotient: a quotient of the least dimension among
the quotients that are not zero is simple. -/
theorem exists_simple_quotient (M : FDComod k A) (hM : Module.finrank k M ≠ 0) :
    ∃ (Z : FDComod k A) (p : M ⟶ Z), Simple Z ∧ Function.Surjective (Hom.toLinearMap p) := by
  classical
  have hex : ∃ d : ℕ, ∃ (Z : FDComod k A) (p : M ⟶ Z),
      Function.Surjective (Hom.toLinearMap p) ∧ Module.finrank k Z = d ∧ d ≠ 0 :=
    ⟨_, M, 𝟙 M, Function.surjective_id, rfl, hM⟩
  obtain ⟨Z, p, hp, hd, hd0⟩ := Nat.find_spec hex
  have hmin := fun m => Nat.find_min hex (m := m)
  refine ⟨Z, p, ?_, hp⟩
  have hZ : Nontrivial Z := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  refine ⟨fun {Y} f _ => ⟨fun hf hf0 => ?_, fun hf0 => ?_⟩⟩
  · have hsurj := ((isIso_iff_bijective_toLinearMap f).1 hf).2
    obtain ⟨v, w, hvw⟩ := exists_pair_ne Z
    obtain ⟨y, rfl⟩ := hsurj v
    obtain ⟨z, rfl⟩ := hsurj w
    rw [hf0] at hvw
    exact hvw rfl
  · have hinj := injective_of_mono f
    by_contra hiso
    have hY : Module.finrank k Y ≠ 0 := by
      intro h0
      have hsub : Subsingleton Y := (Module.finrank_eq_zero_iff_of_free k Y).1 h0
      exact hf0 (hom_ext (LinearMap.ext fun y => by
        rw [Subsingleton.elim y 0, map_zero, map_zero]))
    have hadd := finrank_of_shortExact (shortExact_cokernelπ f hinj)
    change Module.finrank k Z = Module.finrank k Y + Module.finrank k (cokernel f) at hadd
    have hQ : Module.finrank k (cokernel f) ≠ 0 := by
      intro h0
      have heq : Module.finrank k Y = Module.finrank k Z := by omega
      exact hiso ((isIso_iff_bijective_toLinearMap f).2
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩)
    refine hmin (Module.finrank k (cokernel f)) (by omega)
      ⟨cokernel f, p ≫ cokernelπ f, ?_, rfl, hQ⟩
    exact (cokernelπ_surjective f).comp hp

/-- Every finite-dimensional comodule has finite length: it is built from the zero comodule by
finitely many extensions with simple quotients. -/
theorem hasFiniteLength (M : FDComod k A) : TensorCat.HasFiniteLength M := by
  induction hn : Module.finrank k M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases h0 : Module.finrank k M = 0
    · exact TensorCat.HasFiniteLength.zero M (isZero_of_finrank_eq_zero M h0)
    · obtain ⟨Z, p, hZ, hp⟩ := exists_simple_quotient M h0
      have hadd := finrank_of_shortExact (shortExact_kernelι p hp)
      change Module.finrank k M = Module.finrank k (kernel p) + Module.finrank k Z at hadd
      have hZ0 := finrank_ne_zero_of_simple Z
      have hepi := epi_of_surjective hp
      exact TensorCat.HasFiniteLength.step (kernelι p) p (kernelι_comp p)
        (mono_of_injective (kernelι_injective p))
        ⟨Abelian.epiIsCokernelOfKernel _ (kernelIsLimit p)⟩
        (ih _ (by omega) (kernel p) rfl) hZ

end Coalgebra

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A]

/-- The class of a finite-dimensional comodule over a bialgebra is a sum of classes of simple
comodules. -/
theorem mk_mem_closure_simpleClasses (M : FDComod k A) :
    (TensorCat.GrothendieckRing.mk M : TensorCat.GrothendieckRing (FDComod k A)) ∈
      AddSubmonoid.closure (TensorCat.GrothendieckRing.simpleClasses (FDComod k A)) :=
  TensorCat.GrothendieckRing.mk_mem_closure_simpleClasses (hasFiniteLength M)

/-- The classes of the simple comodules span the Grothendieck ring of the finite-dimensional
comodules over a bialgebra. -/
theorem span_simpleClasses :
    Submodule.span ℤ (TensorCat.GrothendieckRing.simpleClasses (FDComod k A)) = ⊤ :=
  TensorCat.GrothendieckRing.span_simpleClasses hasFiniteLength

end Bialgebra

end FDComod
