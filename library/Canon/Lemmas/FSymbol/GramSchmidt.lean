/-
Orthonormal decompositions exist: in a linear monoidal category with a positive dagger, every
decomposition of an object along a realisation of fusion rules can be replaced by an
orthonormal one over the same index family.
-/
import Canon.Lemmas.FSymbol.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal decompositions exist

Let `R` be a realisation of fusion rules in a `ℂ`-linear monoidal category `C` with a dagger
for which `f ≫ f†` is a positive multiple of the identity for every non-zero morphism `f` out
of an object with scalar endomorphisms.

* `FSymbol.Realization.Decomp.homEquiv`: the morphisms from `X s` to an object decomposed
  along `R` are the families of scalars indexed by the copies of `X s`.
* `FSymbol.Realization.homInnerCore`: the morphisms from `X s` to `Y` form an inner product
  space, with `⟪f, g⟫` the scalar of `g ≫ f†`.
* `FSymbol.Realization.Decomp.exists_isOrthonormal`: an object with a decomposition along `R`
  has an orthonormal decomposition over the same index family.
-/

namespace FSymbol

open CategoryTheory MonoidalCategory TensorCat TensorCat.DaggerCategory

universe w v u uS

section HomEquiv

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  {R : Realization k C N} {I : S → Type uS} [∀ s, Fintype (I s)] {Y : C}

namespace Realization.Decomp

/-- A morphism from `X s` to a decomposed object is the combination of the inclusions of the
copies of `X s` with its coefficients. -/
theorem sum_coeff_smul_ι (d : R.Decomp I Y) {s : S} (f : R.X s ⟶ Y) :
    ∑ i, R.coeff s (f ≫ d.π s i) • d.ι s i = f := by
  have h : f = ∑ t, ∑ j, (f ≫ d.π t j) ≫ d.ι t j := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    rw [d.sum_π_ι, Category.comp_id]
  conv_rhs => rw [h]
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [R.eq_coeff_smul s (f ≫ d.π s j), Linear.smul_comp, Category.id_comp]
  · intro t _ ht
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [R.hom_eq_zero s t (Ne.symm ht) (f ≫ d.π t j), Limits.zero_comp]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- The morphisms from `X s` to a decomposed object are the families of scalars indexed by the
copies of `X s`: a morphism is sent to its coefficients. -/
def homEquiv (d : R.Decomp I Y) (s : S) : (R.X s ⟶ Y) ≃ₗ[k] (I s → k) where
  toFun f i := R.coeff s (f ≫ d.π s i)
  map_add' f g := by
    funext i
    simp only [Preadditive.add_comp, R.coeff_add, Pi.add_apply]
  map_smul' c f := by
    funext i
    simp only [Linear.smul_comp, R.coeff_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
  invFun c := ∑ i, c i • d.ι s i
  left_inv f := d.sum_coeff_smul_ι f
  right_inv c := by
    classical
    funext j
    simp only [Preadditive.sum_comp, Linear.smul_comp, R.coeff_sum, R.coeff_smul, d.coeff_ι_π]
    simp

end Realization.Decomp

end HomEquiv

section GramSchmidt

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization ℂ C N) {I : S → Type uS} [∀ s, Fintype (I s)] {Y : C}

namespace Realization

/-- The inner product on the morphisms from an object of a realisation to an object `Y` of a
category with a positive dagger: `⟪f, g⟫` is the scalar by which `g ≫ f†` acts. -/
@[instance_reducible]
noncomputable def homInnerCore
    (hpos : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (c : ℂ), f ≠ 0 → f ≫ dagger f = c • 𝟙 X →
      ∃ r : ℝ, 0 < r ∧ c = r) (s : S) (Y : C) :
    InnerProductSpace.Core ℂ (R.X s ⟶ Y) where
  inner f g := R.coeff s (g ≫ dagger f)
  conj_inner_symm f g := by
    change starRingEnd ℂ (R.coeff s (f ≫ dagger g)) = R.coeff s (g ≫ dagger f)
    rw [← R.coeff_dagger, dagger_comp, dagger_dagger]
  re_inner_nonneg f := by
    by_cases hf : f = 0
    · rw [hf, Limits.zero_comp, R.coeff_zero, map_zero]
    · obtain ⟨r, hr, e⟩ := hpos f _ hf (R.eq_coeff_smul s (f ≫ dagger f))
      rw [e]
      exact hr.le
  add_left f g h := by
    change R.coeff s (h ≫ dagger (f + g)) =
      R.coeff s (h ≫ dagger f) + R.coeff s (h ≫ dagger g)
    rw [map_add, Preadditive.comp_add, R.coeff_add]
  smul_left f g c := by
    change R.coeff s (g ≫ dagger (c • f)) = starRingEnd ℂ c * R.coeff s (g ≫ dagger f)
    rw [dagger_smul, Linear.comp_smul, R.coeff_smul]
  definite f h := by
    change R.coeff s (f ≫ dagger f) = 0 at h
    by_contra hf
    obtain ⟨r, hr, e⟩ := hpos f _ hf (R.eq_coeff_smul s (f ≫ dagger f))
    rw [h] at e
    exact hr.ne' (Complex.ofReal_eq_zero.1 e.symm)

/-- In a category with a positive dagger, the morphisms from an object `X s` of a realisation
to a decomposed object have an orthonormal basis indexed by the copies of `X s`. -/
theorem Decomp.exists_orthonormal_family
    (hpos : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (c : ℂ), f ≠ 0 → f ≫ dagger f = c • 𝟙 X →
      ∃ r : ℝ, 0 < r ∧ c = r) (d : R.Decomp I Y) (s : S) :
    ∃ b : I s → (R.X s ⟶ Y), (∀ i, b i ≫ dagger (b i) = 𝟙 (R.X s)) ∧
      (∀ i j, i ≠ j → b i ≫ dagger (b j) = 0) ∧
      ∀ f : R.X s ⟶ Y, ∑ i, (f ≫ dagger (b i)) ≫ b i = f := by
  classical
  let core : InnerProductSpace.Core ℂ (R.X s ⟶ Y) := R.homInnerCore hpos s Y
  let _ : NormedAddCommGroup (R.X s ⟶ Y) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ (R.X s ⟶ Y) _ _ _ core
  let _ : InnerProductSpace ℂ (R.X s ⟶ Y) := InnerProductSpace.ofCore _
  have : Module.Finite ℂ (R.X s ⟶ Y) := Module.Finite.equiv (d.homEquiv s).symm
  have hrank : Module.finrank ℂ (R.X s ⟶ Y) = Fintype.card (I s) := by
    rw [(d.homEquiv s).finrank_eq, Module.finrank_fintype_fun_eq_card]
  let b : OrthonormalBasis (I s) ℂ (R.X s ⟶ Y) :=
    (stdOrthonormalBasis ℂ (R.X s ⟶ Y)).reindex
      (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hrank]))
  have hb : ∀ i j, R.coeff s (b j ≫ dagger (b i)) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.1 b.orthonormal
  refine ⟨fun i => b i, fun i => ?_, fun i j hij => ?_, fun f => ?_⟩
  · rw [R.eq_coeff_smul s (b i ≫ dagger (b i)), hb i i, if_pos rfl, one_smul]
  · rw [R.eq_coeff_smul s (b i ≫ dagger (b j)), hb j i, if_neg (Ne.symm hij), zero_smul]
  · have h := b.sum_repr' f
    have h2 : ∀ i, (f ≫ dagger (b i)) ≫ b i = R.coeff s (f ≫ dagger (b i)) • b i := by
      intro i
      conv_lhs => rw [R.eq_coeff_smul s (f ≫ dagger (b i)), Linear.smul_comp, Category.id_comp]
    simp only [h2]
    exact h

/-- In a category with a positive dagger, an object with a decomposition along a realisation
has an orthonormal decomposition over the same index family. -/
theorem Decomp.exists_isOrthonormal
    (hpos : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (c : ℂ), f ≠ 0 → f ≫ dagger f = c • 𝟙 X →
      ∃ r : ℝ, 0 < r ∧ c = r) (d : R.Decomp I Y) :
    ∃ d' : R.Decomp I Y, d'.IsOrthonormal := by
  choose b hb1 hb2 hb3 using fun s => d.exists_orthonormal_family R hpos s
  have hsum : ∑ s, ∑ i, dagger (b s i) ≫ b s i = 𝟙 Y := by
    have h1 : ∀ (t : S) (j : I t), d.ι t j ≫ ∑ s, ∑ i, dagger (b s i) ≫ b s i = d.ι t j := by
      intro t j
      rw [Preadditive.comp_sum, Finset.sum_eq_single t]
      · rw [Preadditive.comp_sum]
        simp only [← Category.assoc]
        exact hb3 t (d.ι t j)
      · intro s _ hs
        rw [Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Category.assoc, R.hom_eq_zero t s (Ne.symm hs) (d.ι t j ≫ dagger (b s i)),
          Limits.zero_comp]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    conv_lhs => rw [← Category.id_comp (∑ s, ∑ i, dagger (b s i) ≫ b s i), ← d.sum_π_ι]
    simp only [Preadditive.sum_comp, Category.assoc, h1]
    exact d.sum_π_ι
  exact ⟨{ ι := b
           π := fun s i => dagger (b s i)
           ι_π := hb1
           ι_π_of_ne := hb2
           sum_π_ι := hsum }, fun s i => rfl⟩

end Realization

end GramSchmidt

end FSymbol
