import Canon.Lemmas.BraidRep.HomRep
import Canon.Lemmas.TensorCat.Unitary.NormSq

/-!
# The braid group acts by unitary maps in a unitary braided fusion category

In a unitary braided fusion category the braiding isomorphisms are unitary, so the automorphism
of `X^{⊗n}` attached to a braid is unitary: its dagger is its inverse. The morphisms from the
unit object to an object `Y` carry the Hermitian form `⟨g, f⟩`, the scalar of `f ≫ g†`; it has no
isotropic vectors, hence it is definite and satisfies the Cauchy–Schwarz inequality, and the
braid group acts on the morphisms `𝟙 ⟶ X^{⊗n}` by isometries of it.

## Main results

* `BraidRep.dagger_rep_hom`: the dagger of the automorphism of a braid is its inverse.
* `BraidRep.homRep_comp_dagger_homRep`: the action of a braid preserves the Hermitian form.
* `TensorCat.normSq_endScalar_comp_dagger_le`: the Cauchy–Schwarz inequality.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

variable [IsUnitaryFusion C]

/-- **The Cauchy–Schwarz inequality** for the Hermitian form on the morphisms out of a simple
object of a unitary fusion category: the squared absolute value of the scalar of `f ≫ g†` is at
most the product of the squared norms of `f` and `g`. -/
theorem normSq_endScalar_comp_dagger_le {A Y : C} [Simple A] (f g : A ⟶ Y) :
    Complex.normSq (endScalar ℂ (f ≫ dagger g)) ≤ daggerNormSq f * daggerNormSq g := by
  have hA := IsLocallyFinite.bijective_algebraMap_end ℂ A
  by_cases hg : g = 0
  · subst hg
    rw [map_zero, Limits.comp_zero, endScalar_zero, daggerNormSq_zero, mul_zero, map_zero]
  set c := endScalar ℂ (f ≫ dagger g) with hc
  set b := daggerNormSq g with hb
  have hb0 : b ≠ 0 := fun h => hg ((daggerNormSq_eq_zero_iff g).1 h)
  have hfg : f ≫ dagger g = c • 𝟙 A := (endScalar_smul_id_eq hA _).symm
  have hgf : g ≫ dagger f = starRingEnd ℂ c • 𝟙 A := by
    have h := congrArg (dagger (C := C)) hfg
    rw [dagger_comp, dagger_dagger, dagger_smul, dagger_id] at h
    exact h
  -- the component of `f` orthogonal to `g`
  set t : ℂ := c / (b : ℂ) with ht
  have hN : daggerNormSq (f - t • g) = daggerNormSq f - Complex.normSq c / b := by
    apply daggerNormSq_eq_of_comp_dagger_self
    rw [map_sub, dagger_smul]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul]
    rw [comp_dagger_self_eq_daggerNormSq_smul f, comp_dagger_self_eq_daggerNormSq_smul g, hfg,
      hgf]
    simp only [smul_smul, ← sub_smul]
    congr 1
    have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0
    have hconj : starRingEnd ℂ t = starRingEnd ℂ c / (b : ℂ) := by
      rw [ht, map_div₀, Complex.conj_ofReal]
    have hn : ((Complex.normSq c : ℝ) : ℂ) = c * starRingEnd ℂ c := (Complex.mul_conj c).symm
    rw [hconj]
    push_cast
    rw [hn]
    field_simp
    ring
  by_cases hf : f - t • g = 0
  · have h0 : daggerNormSq (f - t • g) = 0 := by rw [hf, daggerNormSq_zero]
    rw [hN] at h0
    have h1 : daggerNormSq f = Complex.normSq c / b := by linarith
    rw [h1, div_mul_cancel₀ _ hb0]
  · have hpos := daggerNormSq_mul_pos hf hg
    rw [hN] at hpos
    have h2 : (daggerNormSq f - Complex.normSq c / b) * b =
        daggerNormSq f * b - Complex.normSq c := by
      field_simp
    linarith

end TensorCat

namespace BraidRep

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]

/-- The braiding of the first two factors of `X ⊗ (X ⊗ Y)` is unitary. -/
theorem dagger_braidFirst_hom (X Y : C) :
    dagger (braidFirst X Y).hom = (braidFirst X Y).inv := by
  have h : (braidFirst X Y).inv =
      (α_ X X Y).inv ≫ (β_ X X).inv ▷ Y ≫ (α_ X X Y).hom := by
    simp [braidFirst]
  rw [h, braidFirst_hom, dagger_comp, dagger_comp, IsUnitaryFusion.dagger_associator,
    IsUnitaryFusion.dagger_associator_inv, IsUnitaryFusion.dagger_whiskerRight,
    IsUnitaryBraidedFusion.dagger_braiding, Category.assoc]

/-- The automorphism of `X^{⊗(n+1)}` that braids two adjacent factors is unitary. -/
theorem dagger_gen_hom (X : C) : ∀ (n : ℕ) (i : Fin n),
    dagger (gen X n i).hom = (gen X n i).inv
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact dagger_braidFirst_hom X _
    | succ j =>
      change dagger (X ◁ (gen X n j).hom) = X ◁ (gen X n j).inv
      rw [IsUnitaryFusion.dagger_whiskerLeft, dagger_gen_hom X n j]

/-- **The braid group acts by unitary automorphisms**: in a unitary braided fusion category the
dagger of the automorphism of `X^{⊗n}` attached to a braid is its inverse. -/
theorem dagger_rep_hom (X : C) (n : ℕ) (b : Braid.BraidGroup n) :
    dagger (rep X n b).hom = (rep X n b).inv := by
  cases n with
  | zero =>
    change dagger (𝟙 (tensorPow X 0)) = 𝟙 (tensorPow X 0)
    exact dagger_id _
  | succ n =>
    have hcl : b ∈ Subgroup.closure
        (Set.range (Braid.BraidGroup.σ : Fin (n + 1 - 1) → Braid.BraidGroup (n + 1))) := by
      rw [Braid.BraidGroup.closure_range_σ]
      exact Subgroup.mem_top b
    induction hcl using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [rep_σ X n i]
      exact dagger_gen_hom X n i
    | one =>
      rw [map_one]
      exact dagger_id _
    | mul x y _ _ hx hy =>
      rw [map_mul]
      change dagger ((rep X (n + 1) y).hom ≫ (rep X (n + 1) x).hom) =
        (rep X (n + 1) x).inv ≫ (rep X (n + 1) y).inv
      rw [dagger_comp, hx, hy]
    | inv x _ hx =>
      rw [map_inv]
      change dagger (rep X (n + 1) x).inv = (rep X (n + 1) x).hom
      exact dagger_inv_of_dagger_hom _ hx

/-- **The braid group acts by isometries**: for two morphisms `f, g : A ⟶ X^{⊗n}` of a unitary
braided fusion category and a braid `b`, the composite of `b f` with the dagger of `b g` is the
composite of `f` with the dagger of `g`. -/
theorem homRep_comp_dagger_homRep (A X : C) (n : ℕ) (b : Braid.BraidGroup n)
    (f g : A ⟶ tensorPow X n) :
    homRep ℂ A X n b f ≫ dagger (homRep ℂ A X n b g) = f ≫ dagger g := by
  have h : (rep X n b).hom ≫ (rep X n b).inv ≫ dagger g = dagger g :=
    Iso.hom_inv_id_assoc (rep X n b) (dagger g)
  rw [homRep_apply, homRep_apply, dagger_comp, dagger_rep_hom, Category.assoc, h]

end BraidRep
