/-
Direct sums of simple objects in categories of modules and of finite-dimensional vector spaces.
-/
import Canon.Lemmas.CategoryTheory.SemisimpleFGModuleCat
import Canon.Lemmas.PrOperad.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Direct sums of simple modules

Facts about direct sums of simple objects in the category of all vector spaces over a field, in
the category of finite-dimensional vector spaces and in the category of abelian groups.

## Main results

* `FGModuleCat.not_isLocallyPresentable`: the finite-dimensional vector spaces over a field do
  not form a locally presentable category.
* `ModuleCat.exists_cofan_simple_of_field`: every vector space over a field is the direct sum
  of a family of simple vector spaces, by the existence of bases.
* `ModuleCat.not_exists_iso_biproduct_simple_finsupp`: the space of finitely supported
  sequences is not a finite direct sum of simple vector spaces.
* `ModuleCat.not_exists_simple_retract_int`: no simple abelian group is a direct summand of the
  group of integers.
-/

open CategoryTheory Limits

universe u

/-- The finite-dimensional vector spaces over a field do not form a locally presentable
category: a direct sum of infinitely many copies of the line would have infinitely many
independent linear forms. -/
theorem FGModuleCat.not_isLocallyPresentable (k : Type) [Field k] :
    ¬IsLocallyPresentable.{0} (FGModuleCat.{0} k) := by
  intro h
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (FGModuleCat.{0} k)
  have : HasColimitsOfSize.{0, 0} (FGModuleCat.{0} k) := h'.toHasColimitsOfSize
  let L : FGModuleCat.{0} k := FGModuleCat.of k k
  let P : FGModuleCat.{0} k := ∐ fun _ : ℕ => L
  let φ : (ℕ →₀ k) →ₗ[k] (P ⟶ L) :=
    { toFun := fun f => Sigma.desc fun n => f n • 𝟙 L
      map_add' := fun f g => by
        refine Sigma.hom_ext _ _ fun n => ?_
        simp [add_smul]
      map_smul' := fun a f => by
        refine Sigma.hom_ext _ _ fun n => ?_
        simp [mul_smul] }
  have hφ : Function.Injective φ := fun f g hfg => by
    ext n
    have h1 := congrArg (fun t => Sigma.ι (fun _ : ℕ => L) n ≫ t) hfg
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Sigma.ι_desc] at h1
    have h2 : (f n - g n) • 𝟙 L = 0 := by rw [sub_smul, h1, sub_self]
    have h3 : 𝟙 L ≠ 0 := by
      have := FGModuleCat.simple_self k
      exact id_nonzero L
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h3)
  have : Module.Finite k (ℕ →₀ k) := Module.Finite.of_injective φ hφ
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))
  exact not_finite ℕ

namespace ModuleCat

/-- Every vector space over a field is a direct sum of simple vector spaces: a basis makes it
the coproduct of a family of copies of the line. -/
theorem exists_cofan_simple_of_field (k : Type) [Field k] (X : ModuleCat.{0} k) :
    ∃ (ι : Type) (S : ι → ModuleCat.{0} k) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  classical
  let b := Module.Basis.ofVectorSpace k X
  have hS : Simple (ModuleCat.of k k) := simple_of_finrank_eq_one (Module.finrank_self k)
  let S : Module.Basis.ofVectorSpaceIndex k X → ModuleCat.{0} k := fun _ => ModuleCat.of k k
  refine ⟨Module.Basis.ofVectorSpaceIndex k X, S, Cofan.mk (∐ S) (Sigma.ι S), fun _ => hS,
    ⟨coproductIsCoproduct S⟩, ⟨?_⟩⟩
  exact (b.repr.trans (finsuppLEquivDirectSum k k _)).toModuleIso ≪≫
    (ModuleCat.coprodIsoDirectSum fun _ : Module.Basis.ofVectorSpaceIndex k X =>
      ModuleCat.of k k).symm

/-- The space of finitely supported sequences over a field is not a finite direct sum of simple
vector spaces: such a sum is finite-dimensional. -/
theorem not_exists_iso_biproduct_simple_finsupp (k : Type) [Field k] :
    ¬∃ (n : ℕ) (S : Fin n → ModuleCat.{0} k),
      (∀ i, Simple (S i)) ∧ Nonempty (ModuleCat.of k (ℕ →₀ k) ≅ ⨁ S) := by
  classical
  rintro ⟨n, S, hS, ⟨e⟩⟩
  have hfin : ∀ i, Module.Finite k (S i) := fun i => by
    have h1 : Module.finrank k (S i) = 1 :=
      isSimpleModule_iff_finrank_eq_one.1 ((simple_iff_isSimpleModule' (S i)).1 (hS i))
    exact Module.finite_of_finrank_eq_succ h1
  have e' : (ℕ →₀ k) ≃ₗ[k] ((i : Fin n) → S i) :=
    (e ≪≫ ModuleCat.biproductIsoPi S).toLinearEquiv
  have : Module.Finite k (ℕ →₀ k) := Module.Finite.equiv e'.symm
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))
  exact not_finite ℕ

/-- No simple abelian group is a direct summand of `ℤ`: a nonzero subgroup of `ℤ` contains a
smaller nonzero subgroup. -/
theorem not_exists_simple_retract_int :
    ¬∃ (S : ModuleCat.{0} ℤ) (_ : Simple S) (ι : S ⟶ ModuleCat.of ℤ ℤ)
      (π : ModuleCat.of ℤ ℤ ⟶ S), ι ≫ π = 𝟙 S := by
  rintro ⟨S, hS, ι, π, hιπ⟩
  have := IsSimpleModule.nontrivial ℤ S
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  have hinj : Function.Injective ι.hom := fun a b hab => by
    have ha := congrArg (fun f : S ⟶ S => f.hom a) hιπ
    have hb := congrArg (fun f : S ⟶ S => f.hom b) hιπ
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      at ha hb
    rw [← ha, ← hb, hab]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ι.hom x := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := fun h0 => hx (hinj ((hm.symm.trans h0).trans (map_zero _).symm))
  have h2x : x + x ≠ 0 := fun h0 => by
    have h3 : m + m = 0 := by
      have := congrArg ι.hom h0
      rwa [map_add, map_zero, ← hm] at this
    omega
  have htop : Submodule.span ℤ {x + x} = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left fun hbot =>
      h2x ((Submodule.span_singleton_eq_bot).1 hbot)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (htop ▸ Submodule.mem_top : x ∈ _)
  have h1 : c * (m + m) = m := by
    have := congrArg ι.hom hc
    rwa [ι.hom.map_smul, map_add, ← hm] at this
  have h2 : (2 * c - 1) * m = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h | h
  · omega
  · exact hm0 h

/-- The abelian group `ℤ` is not a zero object. -/
theorem not_isZero_int : ¬IsZero (ModuleCat.of ℤ ℤ) := fun hz => by
  have h1 : (1 : ℤ) = 0 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1)
    ((IsZero.iff_id_eq_zero _).1 hz)
  exact one_ne_zero h1

end ModuleCat
