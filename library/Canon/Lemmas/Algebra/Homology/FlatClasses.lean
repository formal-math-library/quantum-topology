/-
Classes of homogeneous cycles over a flat ring of coefficients.
-/
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.RingTheory.Flat.Basic

/-!
# Classes of cycles over a flat ring of coefficients

Let `f : A → B` and `g : B → C` be maps of modules with parts `Q` of `A` and `P` of `B`, and let a
map `c` on the cycles in `P` vanish exactly on the images of `Q`.  After a flat extension of the
coefficients the cycles in `P` modulo the images of `Q` are the image of `c`, extended, and they are
spanned by the classes of the cycles over the first ring.

## Main results

* `FlatClasses.span_tmul_eq_top`: the cycles are spanned by the old ones.
* `FlatClasses.hom_ext`: maps that agree on the old classes are equal.
* `FlatClasses.exists_equiv`: the classes are the values of `c`, extended.
-/

open TensorProduct

noncomputable section

namespace FlatClasses

set_option maxSynthPendingDepth 3

variable {R S A B C H : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup H] [Module R H] {f : A →ₗ[R] B} {g : B →ₗ[R] C} {Q : Submodule R A}
  {P : Submodule R B}

/-- A cycle in the part stays one. -/
theorem tmul_mem {x : B} (hx : x ∈ P ⊓ LinearMap.ker g) (s : S) :
    s ⊗ₜ[R] x ∈ P.baseChange S ⊓ LinearMap.ker (g.baseChange S) :=
  ⟨Submodule.tmul_mem_baseChange_of_mem s hx.1, show s ⊗ₜ[R] g x = 0 by
    rw [LinearMap.mem_ker.1 hx.2, tmul_zero]⟩

variable (S g P) in
/-- The cycles in the part, extended. -/
def extend : S ⊗[R] ↥(P ⊓ LinearMap.ker g) →ₗ[S]
    ↥(P.baseChange S ⊓ LinearMap.ker (g.baseChange S)) :=
  LinearMap.codRestrict _ ((P ⊓ LinearMap.ker g).subtype.baseChange S) fun t => by
    induction t with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | tmul s x => exact tmul_mem x.2 s

variable [Module.Flat R S]

variable (S g P) in
/-- The cycles over a flat ring are the old ones, extended. -/
def extendEquiv : S ⊗[R] ↥(P ⊓ LinearMap.ker g) ≃ₗ[S]
    ↥(P.baseChange S ⊓ LinearMap.ker (g.baseChange S)) :=
  LinearEquiv.ofBijective (extend S g P) <| by
    constructor
    · intro a b h
      exact Module.Flat.lTensor_preserves_injective_linearMap (M := S) _
        (P ⊓ LinearMap.ker g).injective_subtype (congrArg Subtype.val h)
    · rintro ⟨y, ⟨t, rfl⟩, hy⟩
      have hex : Function.Exact (Submodule.inclusion (inf_le_left : P ⊓ LinearMap.ker g ≤ P))
          (g ∘ₗ P.subtype) := fun x =>
        ⟨fun h => ⟨⟨x.1, x.2, h⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.2.2⟩
      obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact S hex t).1
        ((LinearMap.lTensor_comp_apply S g P.subtype t).trans hy)
      refine ⟨z, Subtype.ext ?_⟩
      show (P ⊓ LinearMap.ker g).subtype.baseChange S z = P.subtype.baseChange S t
      rw [← hz]
      exact LinearMap.congr_fun (LinearMap.lTensor_comp S P.subtype (Submodule.inclusion _)) z

theorem extendEquiv_tmul (s : S) (x : ↥(P ⊓ LinearMap.ker g)) :
    extendEquiv S g P (s ⊗ₜ x) = ⟨s ⊗ₜ x.1, tmul_mem x.2 s⟩ :=
  rfl

/-- **The cycles over a flat ring** are spanned by those over the first one. -/
theorem span_tmul_eq_top : Submodule.span S (Set.range fun x : ↥(P ⊓ LinearMap.ker g) =>
    (⟨1 ⊗ₜ[R] x.1, tmul_mem x.2 1⟩ : ↥(P.baseChange S ⊓ LinearMap.ker (g.baseChange S)))) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨t, rfl⟩ := (extendEquiv S g P).surjective y
  induction t with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | tmul s x =>
    have e : s ⊗ₜ[R] x = s • ((1 : S) ⊗ₜ[R] x) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul]
    exact Submodule.smul_mem _ s (Submodule.subset_span ⟨x, rfl⟩)

/-- Linear maps on classes over a flat ring that agree on those of the old cycles are equal. -/
theorem hom_ext {W : Type*} [AddCommGroup W] [Module S W]
    {N : Submodule S ↥(P.baseChange S ⊓ LinearMap.ker (g.baseChange S))}
    {φ ψ : (↥(P.baseChange S ⊓ LinearMap.ker (g.baseChange S)) ⧸ N) →ₗ[S] W}
    (h : ∀ x : ↥(P ⊓ LinearMap.ker g),
      φ (Submodule.Quotient.mk ⟨1 ⊗ₜ[R] x.1, tmul_mem x.2 1⟩) =
        ψ (Submodule.Quotient.mk ⟨1 ⊗ₜ[R] x.1, tmul_mem x.2 1⟩)) : φ = ψ :=
  Submodule.linearMap_qext _ (LinearMap.ext_on_range span_tmul_eq_top h)

/-- **The classes over a flat ring** are the values of a map that vanishes exactly on the
boundaries, with coefficients extended. -/
theorem exists_equiv (c : ↥(P ⊓ LinearMap.ker g) →ₗ[R] H) (hf : ∀ a ∈ Q, f a ∈ P ⊓ LinearMap.ker g)
    (hc : ∀ x, c x = 0 ↔ x.1 ∈ Q.map f) :
    ∃ ρ : (↥(P.baseChange S ⊓ LinearMap.ker (g.baseChange S)) ⧸
        ((Q.baseChange S).map (f.baseChange S)).comap
          (P.baseChange S ⊓ LinearMap.ker (g.baseChange S)).subtype) ≃ₗ[S]
          ↥((LinearMap.range c).baseChange S),
      ∀ x : ↥(P ⊓ LinearMap.ker g), (ρ (Submodule.Quotient.mk ⟨1 ⊗ₜ[R] x.1, tmul_mem x.2 1⟩) :
        S ⊗[R] H) = 1 ⊗ₜ[R] c x := by
  have hrange : LinearMap.range (c.baseChange S) = (LinearMap.range c).baseChange S := by
    have h : (LinearMap.range c).subtype.baseChange S ∘ₗ c.rangeRestrict.baseChange S =
        c.baseChange S := (LinearMap.baseChange_comp _ _).symm
    have hs : Function.Surjective (c.rangeRestrict.baseChange S) :=
      LinearMap.lTensor_surjective S c.surjective_rangeRestrict
    rw [← h, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hs)]
    rfl
  have hker : (LinearMap.ker (c.baseChange S)).map (extendEquiv S g P).toLinearMap =
      ((Q.baseChange S).map (f.baseChange S)).comap
        (P.baseChange S ⊓ LinearMap.ker (g.baseChange S)).subtype := by
    let j : Q →ₗ[R] ↥(P ⊓ LinearMap.ker g) := LinearMap.codRestrict _ (f ∘ₗ Q.subtype) fun a =>
      hf a a.2
    have hex : Function.Exact j c := fun x =>
      (hc x).trans ⟨fun ⟨a, ha, e⟩ => ⟨⟨a, ha⟩, Subtype.ext e⟩, fun ⟨a, e⟩ =>
        ⟨a, a.2, congrArg Subtype.val e⟩⟩
    have hj : ∀ u : S ⊗[R] Q, (extendEquiv S g P (j.lTensor S u) : S ⊗[R] B) =
        f.baseChange S (Q.subtype.baseChange S u) := fun u =>
      (LinearMap.lTensor_comp_apply S (P ⊓ LinearMap.ker g).subtype j u).symm.trans
        (LinearMap.lTensor_comp_apply S f Q.subtype u)
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨u, rfl⟩ := (Module.Flat.lTensor_exact S hex t).1 ht
      exact ⟨_, ⟨u, rfl⟩, (hj u).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, hu⟩
      exact ⟨j.lTensor S u, (Module.Flat.lTensor_exact S hex _).2 ⟨u, rfl⟩,
        Subtype.ext ((hj u).trans hu)⟩
  refine ⟨(Submodule.Quotient.equiv _ _ (extendEquiv S g P) hker).symm ≪≫ₗ
    (c.baseChange S).quotKerEquivRange ≪≫ₗ LinearEquiv.ofEq _ _ hrange, fun x => ?_⟩
  have e : (Submodule.Quotient.equiv _ _ (extendEquiv S g P) hker).symm
      (Submodule.Quotient.mk ⟨1 ⊗ₜ[R] x.1, tmul_mem x.2 1⟩) =
        Submodule.Quotient.mk ((1 : S) ⊗ₜ[R] x) :=
    (Submodule.Quotient.equiv _ _ (extendEquiv S g P) hker).symm_apply_apply
      (Submodule.Quotient.mk ((1 : S) ⊗ₜ[R] x))
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, e]
  rfl

end FlatClasses

end
