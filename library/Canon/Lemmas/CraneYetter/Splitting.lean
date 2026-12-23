/-
The splittings of the basis vectors exist for simple objects of semisimple categories.
-/
import Canon.CraneYetter.FifteenJ
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Dual vectors of a basis of morphisms into a simple object

Let `S` be a simple object whose endomorphisms are the scalars and `X` a direct sum of
finitely many simple objects. Composition pairs the morphisms `S ⟶ X` with the morphisms
`X ⟶ S` perfectly, so every basis of the space of morphisms `X ⟶ S` has a dual family: for
each basis vector one morphism `S ⟶ X`, and only one, that composes to the identity with
it and to zero with the others. So the splitting `CraneYetter.fifteenJ.splitting` of a basis
vector is this morphism, and not its default `0`.

* `CraneYetter.existsUnique_comp_basis`: the dual vector of a basis vector exists and is
  unique.
-/

namespace CraneYetter

open CategoryTheory CategoryTheory.Limits

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasKernels C]

/-- Let `S` be a simple object whose endomorphisms form a space of dimension one and `X` a
direct sum of finitely many simple objects, in the form of an isomorphism with the point of
a bilimit bicone. For every basis `b` of the space of morphisms `X ⟶ S` and every index `i`
there is one morphism `s : S ⟶ X`, and only one, with `s ≫ b i = 𝟙 S` and `s ≫ b j = 0` for
the other indices `j`. -/
theorem existsUnique_comp_basis {X S : C} [Simple S] (hS : Module.finrank k (S ⟶ S) = 1)
    {n : ℕ} {T : Fin n → C} (c : Bicone T) (hT : ∀ m, Simple (T m)) (hc : c.IsBilimit)
    (e : X ≅ c.pt) {ι : Type*} [DecidableEq ι] (b : Module.Basis ι k (X ⟶ S)) (i : ι) :
    ∃! s : S ⟶ X, ∀ j, s ≫ b j = if j = i then 𝟙 S else 0 := by
  classical
  have hend : ∀ f : S ⟶ S, ∃ a : k, a • 𝟙 S = f :=
    (finrank_eq_one_iff_of_nonzero' (𝟙 S) (id_nonzero S)).1 hS
  -- the projections and the inclusions of the summands of `X`
  obtain ⟨p, q, hpq⟩ : ∃ (p : ∀ m, X ⟶ T m) (q : ∀ m, T m ⟶ X), ∑ m, p m ≫ q m = 𝟙 X := by
    refine ⟨fun m => e.hom ≫ c.π m, fun m => c.ι m ≫ e.inv, ?_⟩
    have h1 : ∑ m, (e.hom ≫ c.π m) ≫ c.ι m ≫ e.inv =
        e.hom ≫ (∑ m, c.π m ≫ c.ι m) ≫ e.inv := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun m _ => by simp only [Category.assoc]
    rw [h1, IsBilimit.total hc, Category.id_comp, Iso.hom_inv_id]
  -- a morphism from `S` that every morphism to `S` kills is zero
  have hinj : ∀ d : S ⟶ X, (∀ f : X ⟶ S, d ≫ f = 0) → d = 0 := by
    intro d hd
    have hm : ∀ m, d ≫ p m = 0 := by
      intro m
      by_contra hne
      have := hT m
      have : IsIso (d ≫ p m) := isIso_of_hom_simple hne
      have h1 := hd (p m ≫ inv (d ≫ p m))
      rw [← Category.assoc, IsIso.hom_inv_id] at h1
      exact id_nonzero S h1
    calc d = d ≫ ∑ m, p m ≫ q m := by rw [hpq, Category.comp_id]
      _ = ∑ m, (d ≫ p m) ≫ q m := by
        rw [Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun m _ => (Category.assoc _ _ _).symm
      _ = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [hm m, zero_comp]
  -- for each summand a morphism to `S` and a morphism back that carry all morphisms to `S`
  have hg : ∀ m, ∃ (g : T m ⟶ S) (g' : S ⟶ T m), ∀ f : T m ⟶ S,
      ∃ a : k, f = a • g ∧ g' ≫ f = a • 𝟙 S := by
    intro m
    have := hT m
    by_cases h : ∃ g : T m ⟶ S, g ≠ 0
    · obtain ⟨g, hg0⟩ := h
      have : IsIso g := isIso_of_hom_simple hg0
      refine ⟨g, inv g, fun f => ?_⟩
      obtain ⟨a, ha⟩ := hend (inv g ≫ f)
      refine ⟨a, ?_, ha.symm⟩
      rw [← Category.comp_id g, ← Linear.comp_smul, ha, IsIso.hom_inv_id_assoc]
    · refine ⟨0, 0, fun f => ⟨0, ?_, ?_⟩⟩
      · rw [zero_smul]
        by_contra hf
        exact h ⟨f, hf⟩
      · rw [zero_comp, zero_smul]
  choose g g' hgf using hg
  choose a ha using hgf
  -- the morphism that pairs with every `f` to the coordinate of `f`
  obtain ⟨s, hs⟩ : ∃ s : S ⟶ X, ∀ f : X ⟶ S, s ≫ f = b.coord i f • 𝟙 S := by
    refine ⟨∑ m, b.coord i (p m ≫ g m) • (g' m ≫ q m), fun f => ?_⟩
    have hf : f = ∑ m, a m (q m ≫ f) • (p m ≫ g m) := by
      calc f = (∑ m, p m ≫ q m) ≫ f := by rw [hpq, Category.id_comp]
        _ = ∑ m, p m ≫ (q m ≫ f) := by
          rw [Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun m _ => Category.assoc _ _ _
        _ = ∑ m, a m (q m ≫ f) • (p m ≫ g m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          conv_lhs => rw [(ha m (q m ≫ f)).1]
          rw [Linear.comp_smul]
    have h1 : (∑ m, b.coord i (p m ≫ g m) • (g' m ≫ q m)) ≫ f =
        ∑ m, (b.coord i (p m ≫ g m) * a m (q m ≫ f)) • 𝟙 S := by
      rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Linear.smul_comp, Category.assoc (g' m), (ha m (q m ≫ f)).2, smul_smul]
    have h2 : b.coord i f = ∑ m, b.coord i (p m ≫ g m) * a m (q m ≫ f) := by
      conv_lhs => rw [hf]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [h1, h2, Finset.sum_smul]
  refine ⟨s, fun j => ?_, fun s' hs' => ?_⟩
  · rw [hs, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : j = i
    · rw [if_pos h, if_pos h, one_smul]
    · rw [if_neg h, if_neg h, zero_smul]
  · have hd : ∀ f : X ⟶ S, (s' - s) ≫ f = 0 := by
      have hL : Linear.leftComp k S (s' - s) = 0 := by
        refine b.ext fun j => ?_
        rw [Linear.leftComp_apply, LinearMap.zero_apply, Preadditive.sub_comp, hs' j, hs,
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases h : j = i
        · rw [if_pos h, if_pos h, one_smul, sub_self]
        · rw [if_neg h, if_neg h, zero_smul, sub_self]
      intro f
      have := congrArg (fun L => L f) hL
      simpa using this
    exact sub_eq_zero.1 (hinj _ hd)

end CraneYetter
