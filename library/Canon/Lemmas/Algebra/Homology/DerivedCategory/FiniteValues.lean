import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finitely generated values of a homological functor

Let a homological functor on the derived category of a noetherian ring be zero at all modules
shifted far enough to the left. If its values at the shifts of the ring are finitely generated, then
so are those at the shifts of every finitely generated module.

## Main results

* `CategoryTheory.Functor.finite_obj_pi`: additive functors at free modules of finite rank.
* `DerivedCategory.finite_homologicalFunctor`: homological functors at finitely generated modules.
-/

noncomputable section

universe u

open CategoryTheory DerivedCategory Pretriangulated

variable {B : Type u} [CommRing B]

/-- An additive functor with a finitely generated value at the ring has finitely generated values at
the free modules of finite rank. -/
theorem CategoryTheory.Functor.finite_obj_pi (G : ModuleCat.{u} B ⥤ ModuleCat.{u} B) [G.Additive]
    (hG : Module.Finite B (G.obj (ModuleCat.of B B))) (n : ℕ) :
    Module.Finite B (G.obj (ModuleCat.of B (Fin n → B))) := by
  let f (j : Fin n) : ModuleCat.of B B ⟶ ModuleCat.of B (Fin n → B) :=
    ModuleCat.ofHom (LinearMap.single B (fun _ ↦ B) j)
  let g (j : Fin n) : ModuleCat.of B (Fin n → B) ⟶ ModuleCat.of B B :=
    ModuleCat.ofHom (LinearMap.proj j)
  have h : ∑ j, g j ≫ f j = 𝟙 _ := by
    apply ModuleCat.hom_ext
    ext x j
    simp [f, g, Finset.sum_apply, Pi.single_apply]
  refine Module.Finite.of_surjective
    (LinearMap.lsum B (fun _ : Fin n ↦ G.obj (ModuleCat.of B B)) B fun j ↦ (G.map (f j)).hom)
    fun x ↦ ⟨fun j ↦ (G.map (g j)).hom x, ?_⟩
  have h' := congrArg G.map h
  rw [G.map_sum, G.map_id] at h'
  simpa using congrArg (fun k ↦ k.hom x) h'

/-- Let a homological functor be zero at all modules shifted far enough to the left. If its values
at the shifts of a noetherian ring are finitely generated, then so are those at the shifts of every
finitely generated module. -/
theorem DerivedCategory.finite_homologicalFunctor [IsNoetherianRing B]
    [HasDerivedCategory.{u} (ModuleCat.{u} B)]
    (H : DerivedCategory (ModuleCat.{u} B) ⥤ ModuleCat.{u} B) [H.Additive] [H.IsHomological] {C : ℤ}
    (hC : ∀ i > C, ∀ N : ModuleCat.{u} B,
      Limits.IsZero (H.obj (((singleFunctor _ 0).obj N)⟦i⟧)))
    (hB : ∀ i : ℤ, Module.Finite B (H.obj (((singleFunctor _ 0).obj (ModuleCat.of B B))⟦i⟧)))
    (i : ℤ) (N : ModuleCat.{u} B) [Module.Finite B N] :
    Module.Finite B (H.obj (((singleFunctor _ 0).obj N)⟦i⟧)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, C < i + k := ⟨(C - i + 1).toNat, by omega⟩
  induction k generalizing i N with
  | zero =>
    have := ModuleCat.subsingleton_of_isZero (hC i (by simpa using hk) N)
    infer_instance
  | succ k ih =>
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' B N
    have : Module.Finite B (H.obj (((singleFunctor _ 0).obj (ModuleCat.of B (Fin n → B)))⟦i⟧)) :=
      (singleFunctor (ModuleCat.{u} B) 0 ⋙ shiftFunctor _ i ⋙ H).finite_obj_pi (hB i) n
    have h₁ := isNoetherian_of_isNoetherianRing_of_finite B
      (H.obj (((singleFunctor _ 0).obj (ModuleCat.of B (Fin n → B)))⟦i⟧))
    have := ih (i + 1) (ModuleCat.of B (LinearMap.ker f)) (by push_cast at hk; lia)
    have h₃ := isNoetherian_of_isNoetherianRing_of_finite B
      (H.obj (((singleFunctor _ 0).obj (ModuleCat.of B (LinearMap.ker f)))⟦i + 1⟧))
    let := Functor.ShiftSequence.tautological H ℤ
    have hT := (H.homologySequence_exact₃ _ (LinearMap.shortExact_shortComplexKer
      hf).singleTriangle_distinguished i (i + 1) rfl).moduleCat_range_eq_ker
    have : IsNoetherian B (H.obj (((singleFunctor _ 0).obj N)⟦i⟧)) :=
      @isNoetherian_of_range_eq_ker _ _ _ _ _ _ _ _ _ _ _ h₁ h₃ _ _ hT
    infer_instance
