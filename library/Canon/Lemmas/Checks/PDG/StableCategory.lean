/-
Quasi-isomorphisms and the stable category of graded H-modules.
-/
import Canon.Lemmas.Checks.PDG.AbelianCategory
import Canon.Lemmas.Checks.PDG.DerivedIsomorphisms
import Canon.Lemmas.Checks.PDG.NullHomotopic
import Canon.Lemmas.PDG.Derived.ShortExact
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Quasi-isomorphisms and the stable category of graded H-modules

Over a field `k` the p-complexes are the graded modules over `H = k[∂]/(∂ᵖ)`, and the modules
`H ⊗ M` are projective. So the null-homotopic morphisms of p-complexes are those that factor through
a projective graded `H`-module, and a morphism of p-DG modules is a quasi-isomorphism exactly when
it becomes invertible in the stable category of graded `H`-modules.

## Main definitions

* `Checks.PDGStable.stable`: two morphisms whose difference factors through a projective object.

## Main results

* `Checks.PDGStable.isNullHomotopic_iff_exists_projective`: the null-homotopic morphisms.
* `Checks.PDGStable.isQuasiIso_iff_isIso_stable`: the quasi-isomorphisms.
-/

noncomputable section

open CategoryTheory TensorProduct PDG Checks.PComplexHopf

namespace Checks.PDGStable

universe u

section General

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {M N : Mod A}

/-- A morphism out of `H ⊗ M` is determined by its values at the elements `1 ⊗ m`. -/
theorem hull_hom_ext {f g : hull M ⟶ N}
    (h : ∀ m : M.carrier, f.toLinearMap ((1 : H k p) ⊗ₜ[k] m) =
      g.toLinearMap ((1 : H k p) ⊗ₜ[k] m)) : f = g := by
  let φ : H k p ⊗[k] M.carrier →ₗ[k] N.carrier := Mod.Hom.base f
  let ψ : H k p ⊗[k] M.carrier →ₗ[k] N.carrier := Mod.Hom.base g
  have hφψ : φ = ψ := by
    refine TensorProduct.ext' fun x m => ?_
    induction x using induction_on with
    | hpow i =>
      exact (apply_pow_tmul (g := φ) (fun x m => f.map_d (x ⊗ₜ[k] m))
        (h := ψ ∘ₗ TensorProduct.mk k (H k p) M.carrier 1) (fun m => (h m).symm) i m).trans
          (apply_pow_tmul (g := ψ) (fun x m => g.map_d (x ⊗ₜ[k] m)) (fun m => rfl) i m).symm
    | hadd x y hx hy => rw [add_tmul, map_add, map_add, hx, hy]
    | hsmul c x hx => rw [← smul_tmul', map_smul, map_smul, hx]
  exact Mod.hom_ext fun m => LinearMap.congr_fun hφψ m

/-- The value at `1 ⊗ m` of the morphism out of `H ⊗ M` given by `h` is `h m`. -/
theorem desc_one_tmul (h : M.carrier →ₗ[A.carrier] N.carrier) (hh) (m : M.carrier) :
    (desc h hh).toLinearMap ((1 : H k p) ⊗ₜ[k] m) = h m := by
  change homAction M N 1 (h.restrictScalars k) m = h m
  rw [map_one]
  rfl

/-- The element `1 ⊗ m` of `H{2-2p} ⊗ M` has the degree of `m` less `(p-1)δ`. -/
theorem one_tmul_mem {i : ℤ} {m : M.carrier} (hm : m ∈ M.grading i) :
    (1 : H k p) ⊗ₜ[k] m ∈ (hull M).grading (i - ((p : ℤ) - 1) * δ) := by
  have h := Submodule.tmul_mem_tensorGrading (del_pow_mem (k := k) (p := p) δ 0) hm
  rw [pow_zero, Nat.cast_zero, zero_mul, zero_add] at h
  change _ ∈ Submodule.tensorGrading (piece k p δ) M.grading
    (i - ((p : ℤ) - 1) * δ - -(((p : ℤ) - 1) * δ))
  rwa [sub_neg_eq_add, sub_add_cancel]

/-- Every p-DG module is a quotient of one with null-homotopic identity. -/
theorem exists_epi_of_contractible (P : Mod A) :
    ∃ (C : Mod A) (e : C ⟶ P), Epi e ∧ IsNullHomotopic A.carrier (M := C) (N := C) fun x => x := by
  have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  let X : Mod A := P.shift (((p : ℤ) - 1) * δ)
  let i : X.carrier →ₗ[A.carrier] P.carrier := LinearMap.id
  refine ⟨Mod.cone (𝟙 X), Mod.coneDesc (𝟙 X) 0 i (fun _ _ hm => hm) fun m => ?_,
    (Checks.ModuleHom.epi_iff_surjective _).2 fun m => ?_, Mod.isNullHomotopic_cone_id X⟩
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun j hj => ?_ :
      ∑ _j ∈ Finset.range p, (P.d ^ (p - 1)) m = Mod.homotopySum i m)
    · rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero,
        zero_smul]
      rfl
    · have hj' : p - 1 = j + (p - 1 - j) := by have := Finset.mem_range.1 hj; omega
      exact congrArg (fun φ : Module.End k P.carrier => φ m)
        ((congrArg (P.d ^ ·) hj').trans (pow_add P.d _ _))
  · let x : Fin (p - 1) → X.carrier := Pi.single ⟨0, hp⟩ m
    refine ⟨(0, x), ?_⟩
    change (0 : P.carrier) + Mod.coneSum i x = m
    rw [zero_add, Mod.coneSum, LinearMap.sum_apply, Finset.sum_eq_single ⟨0, hp⟩]
    · exact congrArg i (Pi.single_eq_same (M := fun _ => X.carrier) (⟨0, hp⟩ : Fin (p - 1)) m)
    · intro j _ hj
      rw [LinearMap.comp_apply, LinearMap.proj_apply, show x j = 0 from Pi.single_eq_of_ne hj _,
        map_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- A morphism that factors through a projective p-DG module is null-homotopic. -/
theorem isNullHomotopic_of_projective {P : Mod A} [Projective P] (a : M ⟶ P) (b : P ⟶ N) :
    IsNullHomotopic A.carrier (M := M) (N := N) (a ≫ b).toLinearMap := by
  obtain ⟨C, e, he, hC⟩ := exists_epi_of_contractible P
  let s : M ⟶ C := a ≫ Projective.factorThru (𝟙 P) e
  have hs : s ≫ e ≫ b = a ≫ b := by simp [s]
  exact hs ▸ (hC.comp_right s.toLinearMap s.map_mem s.map_d).comp_left (e ≫ b).toLinearMap
    (e ≫ b).map_mem (e ≫ b).map_d

end General

section Stable

variable (C : Type*) [Category* C] [Preadditive C]

/-- Two morphisms agree in the stable category when their difference factors through a projective
object. -/
def stable : HomRel C := fun M N f g =>
  ∃ (P : C) (_ : Projective P) (a : M ⟶ P) (b : P ⟶ N), f - g = a ≫ b

end Stable

section Field

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {M N : Mod A}

/-- Over the ground field the module `H ⊗ M` is projective. -/
theorem projective_hull (hA : Function.Bijective (algebraMap k A.carrier)) (M : Mod A) :
    Projective (hull M) where
  factors {E X} f e he := by
    obtain ⟨-, σ, -, hσ, -, heσ, -⟩ := Mod.exists_graded_splitting (Mod.kerι_injective e)
      ((Checks.ModuleHom.epi_iff_surjective e).1 he) fun y => (Mod.exists_kerι_eq_iff e y).symm
    let h : M.carrier →ₗ[k] E.carrier :=
      σ ∘ₗ Mod.Hom.base f ∘ₗ TensorProduct.mk k (H k p) M.carrier 1
    exact ⟨desc (Ground.toLinear hA h) fun i m hm => hσ _ _ (f.map_mem _ _ (one_tmul_mem hm)),
      hull_hom_ext fun m => (congrArg e.toLinearMap (desc_one_tmul _ _ m)).trans (heσ _)⟩

/-- **The null-homotopic morphisms of graded `H`-modules are those that factor through a projective
module.** -/
theorem isNullHomotopic_iff_exists_projective (hA : Function.Bijective (algebraMap k A.carrier))
    (f : M ⟶ N) :
    IsNullHomotopic A.carrier ⇑f.toLinearMap ↔
      ∃ (P : Mod A) (_ : Projective P) (a : M ⟶ P) (b : P ⟶ N), f = a ≫ b := by
  refine ⟨fun hf => ?_, fun ⟨P, _, a, b, h⟩ => h ▸ isNullHomotopic_of_projective a b⟩
  obtain ⟨g, hg⟩ := (isNullHomotopic_iff_exists_embed_comp f).1 hf
  exact ⟨hull M, projective_hull hA M, embed M, g, hg.symm⟩

/-- The homotopy category of graded `H`-modules is their stable category. -/
theorem homotopic_eq_stable (hA : Function.Bijective (algebraMap k A.carrier)) :
    homotopic A = stable (Mod A) :=
  funext fun _ => funext fun _ => funext fun f => funext fun g =>
    propext (isNullHomotopic_iff_exists_projective hA (f - g))

/-- **A morphism of p-DG modules is a quasi-isomorphism exactly when it becomes invertible in the
stable category of graded `H`-modules.** -/
theorem isQuasiIso_iff_isIso_stable (f : M ⟶ N) :
    IsQuasiIso f ↔ IsIso ((Quotient.functor (stable (Mod (Ground.alg k p δ)))).map
      ((restrictMod (Ground.unitHom A)).map f)) := by
  rw [← homotopic_eq_stable (Ground.bijective_algebraMap k p δ)]
  refine ⟨fun hf => ?_, Checks.PDGDerived.isQuasiIso_of_isIso_restrict⟩
  obtain ⟨g, hg, hfg⟩ := quasiIso_restrict (Ground.unitHom A) _ ⟨f, hf, rfl⟩
  exact hfg ▸ Ground.isIso_map (Ground.bijective_algebraMap k p δ) hg

end Field

end Checks.PDGStable
