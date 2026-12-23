import Canon.Lemmas.Semisimple.SplitDimension
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Morphisms that factor through a fixed simple object

Let `C` be a linear category over a field `k` and `S : I → C` a Hom-orthogonal family of nonzero
objects all of whose endomorphisms are scalars.  For objects `A` and `B` that are finite direct
sums of members of the family and an object `E` isomorphic to a member `S i₀`, composition
through `E` is a linear map

`(A ⟶ E) ⊗ (E ⟶ B) → (A ⟶ B)`.

* `CategoryTheory.Semisimple.compThrough_injective`: this map is injective.
* `CategoryTheory.Semisimple.compThrough_surjective`: it is surjective when `S i₀` is the only
  member of the family occurring in both `A` and `B`.

In a fusion category this is applied to `E = 𝟙`, `A` in a fusion subcategory and `B` in a
second one that meets the first in the multiples of the unit object: every morphism from `A`
to `B` then factors through a sum of copies of the unit.  This is the semisimple input of the
tensor product decomposition of Müger (*From subfactors to categories and topology II*,
Proposition 7.7) and of Drinfeld–Gelaki–Nikshych–Ostrik (*On braided fusion categories I*,
Lemma 2.12).
-/

open TensorProduct

namespace TensorProduct

/-- A linear map `φ` out of a tensor product `V ⊗ W` is injective as soon as `V` and `W` are
spanned by finite families `p` and `q` such that the images `φ (p s ⊗ₜ q s')` are linearly
independent. -/
theorem injective_of_span_of_linearIndependent_tmul
    {k V W U : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → V) (q : κ → W) (φ : V ⊗[k] W →ₗ[k] U)
    (hp : ∀ v, ∃ c : ι → k, v = ∑ s, c s • p s) (hq : ∀ w, ∃ c : κ → k, w = ∑ s, c s • q s)
    (hφ : ∀ c : ι → κ → k, ∑ s, ∑ s', c s s' • φ (p s ⊗ₜ[k] q s') = 0 → ∀ s s', c s s' = 0) :
    Function.Injective φ := by
  have key : ∀ t : V ⊗[k] W, ∃ c : ι → κ → k, t = ∑ s, ∑ s', c s s' • (p s ⊗ₜ[k] q s') := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul v w =>
      obtain ⟨a, rfl⟩ := hp v
      obtain ⟨b, rfl⟩ := hq w
      refine ⟨fun s s' => a s * b s', ?_⟩
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun s' _ => by rw [TensorProduct.smul_tmul_smul]
    | add x y hx hy =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨c', rfl⟩ := hy
      refine ⟨c + c', ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨c, rfl⟩ := key t
  simp only [map_sum, map_smul] at ht
  have h0 := hφ c ht
  simp [h0]

end TensorProduct

namespace CategoryTheory.Semisimple

universe v u w

section

variable (k : Type*) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Composition of morphisms through a fixed object `E`, as a linear map on the tensor product
of the two spaces of morphisms. -/
def compThrough (A E B : C) : (A ⟶ E) ⊗[k] (E ⟶ B) →ₗ[k] (A ⟶ B) :=
  TensorProduct.lift (Linear.comp A E B)

variable {k}

/-- The composition map sends a pure tensor to the composite. -/
@[simp]
theorem compThrough_tmul {A E B : C} (a : A ⟶ E) (b : E ⟶ B) :
    compThrough k A E B (a ⊗ₜ[k] b) = a ≫ b :=
  rfl

end

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {S : I → C} {A B E : C}

/-- If `A` and `B` are finite direct sums of members of a Hom-orthogonal family and `S i₀` is
the only member that occurs in both, every morphism `A ⟶ B` is a sum of composites
`A ⟶ E ⟶ B` through an object `E` isomorphic to `S i₀`. -/
theorem compThrough_surjective (DA : Decomposition S A) (DB : Decomposition S B)
    (o : HomOrthogonal S) {i₀ : I} (e : S i₀ ≅ E)
    (h : ∀ j j', DA.idx j = DB.idx j' → DA.idx j = i₀) :
    Function.Surjective (compThrough k A E B) := by
  intro f
  have hf : f = ∑ j, ∑ j', DA.π j ≫ (DA.ι j ≫ f ≫ DB.π j') ≫ DB.ι j' := by
    conv_lhs => rw [← DA.total_comp f]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← DB.comp_total (DA.ι j ≫ f), Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j' _ => by simp only [Category.assoc]
  rw [← LinearMap.mem_range, hf]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun j' _ => ?_
  by_cases hjj : DA.idx j = DB.idx j'
  · have h1 : DA.idx j = i₀ := h j j' hjj
    have h2 : DB.idx j' = i₀ := hjj.symm.trans h1
    refine ⟨(DA.π j ≫ (DA.ι j ≫ f ≫ DB.π j') ≫ eqToHom (congrArg S h2) ≫ e.hom) ⊗ₜ[k]
      (e.inv ≫ eqToHom (congrArg S h2.symm) ≫ DB.ι j'), ?_⟩
    simp
  · rw [o.eq_zero hjj (DA.ι j ≫ f ≫ DB.π j'), Limits.zero_comp, Limits.comp_zero]
    exact Submodule.zero_mem _

/-- If `A` and `B` are finite direct sums of members of a Hom-orthogonal family of nonzero
objects with scalar endomorphisms and `E` is isomorphic to a member of the family, composition
through `E` is injective on `(A ⟶ E) ⊗ (E ⟶ B)`. -/
theorem compThrough_injective (DA : Decomposition S A) (DB : Decomposition S B)
    (o : HomOrthogonal S) (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (h0 : ∀ i, 𝟙 (S i) ≠ 0) {i₀ : I} (e : S i₀ ≅ E) :
    Function.Injective (compThrough k A E B) := by
  classical
  refine TensorProduct.injective_of_span_of_linearIndependent_tmul
    (fun t : {j : Fin DA.n // DA.idx j = i₀} => DA.proj i₀ t ≫ e.hom)
    (fun t : {j : Fin DB.n // DB.idx j = i₀} => e.inv ≫ DB.incl i₀ t) _ ?_ ?_ ?_
  · intro a
    obtain ⟨c, hc⟩ := DA.exists_eq_sum_smul_proj o hs (a ≫ e.inv)
    refine ⟨c, ?_⟩
    calc a = (a ≫ e.inv) ≫ e.hom := by simp
      _ = ∑ t, c t • DA.proj i₀ t ≫ e.hom := by
        rw [hc, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun t _ => by rw [Linear.smul_comp]
  · intro b
    obtain ⟨c, hc⟩ := DB.exists_eq_sum_smul_incl o hs (e.hom ≫ b)
    refine ⟨c, ?_⟩
    calc b = e.inv ≫ e.hom ≫ b := by simp
      _ = ∑ t, c t • e.inv ≫ DB.incl i₀ t := by
        rw [hc, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun t _ => by rw [Linear.comp_smul]
  · intro c hc t t'
    have h := congrArg (fun f => DA.incl i₀ t ≫ f ≫ DB.proj i₀ t') hc
    simp only [compThrough_tmul, Category.assoc, Iso.hom_inv_id_assoc, Preadditive.sum_comp,
      Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, Limits.zero_comp,
      Limits.comp_zero] at h
    rw [Finset.sum_eq_single t, Finset.sum_eq_single t'] at h
    · rw [DB.incl_proj, if_pos rfl, Category.comp_id, DA.incl_proj, if_pos rfl] at h
      exact (smul_eq_zero.mp h).resolve_right (h0 i₀)
    · intro s' _ hs'
      rw [DB.incl_proj, if_neg hs', Limits.comp_zero, Limits.comp_zero, smul_zero]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
    · intro s _ hs'
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [← Category.assoc, DA.incl_proj, if_neg (Ne.symm hs'), Limits.zero_comp, smul_zero]
    · intro h'
      exact absurd (Finset.mem_univ _) h'

/-- **Factorization through a simple object.**  Let `A` and `B` be finite direct sums of
members of a Hom-orthogonal family `S` of nonzero objects with scalar endomorphisms, and let
`S i₀` be the only member that occurs in both.  For an object `E` isomorphic to `S i₀`,
composition `(A ⟶ E) ⊗ (E ⟶ B) → (A ⟶ B)` is bijective. -/
theorem compThrough_bijective (DA : Decomposition S A) (DB : Decomposition S B)
    (o : HomOrthogonal S) (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (h0 : ∀ i, 𝟙 (S i) ≠ 0) {i₀ : I} (e : S i₀ ≅ E)
    (h : ∀ j j', DA.idx j = DB.idx j' → DA.idx j = i₀) :
    Function.Bijective (compThrough k A E B) :=
  ⟨compThrough_injective DA DB o hs h0 e, compThrough_surjective DA DB o e h⟩

end CategoryTheory.Semisimple
