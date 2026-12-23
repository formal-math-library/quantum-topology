/-
The direct sum of copies of the category of finite-dimensional Hilbert spaces.
-/
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStar
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Published3.TensorCat.Hilb
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Direct sums of copies of the category of Hilbert spaces

An object of the direct sum is a family of finite-dimensional Hilbert spaces, almost all of them
zero, and a morphism is a family of linear maps; composition and adjoints are taken in each place.
The direct sum is a semisimple C*-category.

## Main definitions and results

* `Checks.HilbSum I`: the direct sum of copies of the category of finite-dimensional Hilbert
  spaces, one for each element of `I`.
* `Checks.HilbSum.isSemisimpleCStarCategory`: it is a semisimple C*-category.
-/

open CategoryTheory CategoryTheory.Limits TensorCat

noncomputable section

universe w

namespace Checks

/-- An object of the **direct sum of copies of the category of finite-dimensional Hilbert spaces**,
one copy for each element of `I`: a family of such spaces of which only finitely many are not
zero. -/
structure HilbSum (I : Type w) where
  /-- The Hilbert space in each place. -/
  space : I → Published3.Hilb
  /-- Almost all spaces are zero. -/
  finite_nontrivial : {i | Nontrivial (space i).space}.Finite

namespace HilbSum

variable {I : Type w}

/-- A morphism is a family of linear maps. -/
instance : Category (HilbSum I) where
  Hom X Y := ∀ i, X.space i ⟶ Y.space i
  id X i := 𝟙 (X.space i)
  comp f g i := f i ≫ g i

instance : Preadditive (HilbSum I) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X.space i ⟶ Y.space i))
  add_comp _ _ _ f g h := funext fun i => Preadditive.add_comp _ _ _ (f i) (g i) (h i)
  comp_add _ _ _ f g h := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (h i)

/-- Sums are taken in each place. -/
theorem add_apply {X Y : HilbSum I} (f g : X ⟶ Y) (i : I) : (f + g) i = f i + g i :=
  rfl

instance : Linear ℂ (HilbSum I) where
  homModule X Y := inferInstanceAs (Module ℂ (∀ i, X.space i ⟶ Y.space i))
  smul_comp _ _ _ c f g := funext fun i => Linear.smul_comp _ _ _ c (f i) (g i)
  comp_smul _ _ _ f c g := funext fun i => Linear.comp_smul _ _ _ (f i) c (g i)

/-- Multiples are taken in each place. -/
theorem smul_apply {X Y : HilbSum I} (c : ℂ) (f : X ⟶ Y) (i : I) : (c • f) i = c • f i :=
  rfl

/-- The dagger is the adjoint in each place. -/
instance : DaggerCategory (HilbSum I) where
  dagger {X Y} :=
    { toFun := fun f i => Published3.Hilb.adjoint.dagger (f i)
      map_add' := fun f g => funext fun i => by
        rw [add_apply, add_apply, map_add]
      map_smul' := fun c f => funext fun i => by
        rw [smul_apply, smul_apply, map_smulₛₗ] }
  dagger_comp f g := funext fun i => Published3.Hilb.adjoint.dagger_comp (f i) (g i)
  dagger_dagger f := funext fun i => Published3.Hilb.adjoint.dagger_dagger (f i)

/-- The morphism in one place, as a linear map. -/
def toLin {X Y : HilbSum I} (f : X ⟶ Y) (i : I) : (X.space i).space →ₗ[ℂ] (Y.space i).space :=
  f i

/-- The dagger is proper. -/
theorem eq_zero_of_dagger_comp_self {X Y : HilbSum I} (f : X ⟶ Y)
    (h : DaggerCategory.dagger f ≫ f = 0) : f = 0 := by
  refine funext fun i => ?_
  have h0 : toLin f i ∘ₗ LinearMap.adjoint (toLin f i) = 0 := congrFun h i
  have h1 : LinearMap.adjoint (toLin f i) = 0 := LinearMap.ext fun y => by
    have h2 := LinearMap.adjoint_inner_right (toLin f i) (LinearMap.adjoint (toLin f i) y) y
    rw [← LinearMap.comp_apply, h0, LinearMap.zero_apply, inner_zero_left] at h2
    exact inner_self_eq_zero.1 h2
  have h3 := LinearMap.adjoint_adjoint (toLin f i)
  rw [h1, map_zero] at h3
  exact h3.symm

/-- The spaces of morphisms have finite dimension. -/
theorem finite_hom (X Y : HilbSum I) : Module.Finite ℂ (X ⟶ Y) := by
  have := X.finite_nontrivial.to_subtype
  let r : (X ⟶ Y) →ₗ[ℂ] ∀ i : {i | Nontrivial (X.space i).space},
      (X.space i).space →ₗ[ℂ] (Y.space i).space :=
    { toFun := fun f i => toLin f i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective r fun f g h => funext fun i => ?_
  by_cases hi : Nontrivial (X.space i).space
  · exact congrFun h ⟨i, hi⟩
  · have := not_nontrivial_iff_subsingleton.1 hi
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- Idempotents split, by the ranges of the linear maps. -/
instance : IsIdempotentComplete (HilbSum I) := by
  refine ⟨fun X e he => ?_⟩
  have hee : ∀ i x, toLin e i (toLin e i x) = toLin e i x := fun i x =>
    LinearMap.congr_fun (congrFun he i) x
  refine ⟨⟨fun i => ⟨LinearMap.range (toLin e i)⟩, X.finite_nontrivial.subset fun i hi => ?_⟩,
    fun i => (LinearMap.range (toLin e i)).subtype, fun i => (toLin e i).rangeRestrict, ?_, ?_⟩
  · have : Nontrivial (LinearMap.range (toLin e i)) := hi
    exact (Submodule.subtype_injective (LinearMap.range (toLin e i))).nontrivial
  · refine funext fun i => LinearMap.ext ?_
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (hee i x)
  · exact funext fun i => LinearMap.ext fun x => rfl

/-- The dagger is positive: into a space of the same dimension, the range of a linear map embeds
isometrically into the source. -/
theorem isCStarPositive : IsCStarPositive (HilbSum I) := by
  intro X Y f
  have h : ∀ i, ∃ g : (X.space i).space →ₗ[ℂ] (X.space i).space,
      LinearMap.adjoint (toLin f i) ∘ₗ toLin f i = LinearMap.adjoint g ∘ₗ g := fun i => by
    have hmn : Module.finrank ℂ (LinearMap.range (toLin f i)) ≤
        Module.finrank ℂ (X.space i).space := LinearMap.finrank_range_le _
    let b := stdOrthonormalBasis ℂ (LinearMap.range (toLin f i))
    let c := stdOrthonormalBasis ℂ (X.space i).space
    let L : LinearMap.range (toLin f i) →ₗᵢ[ℂ] (X.space i).space :=
      (b.toBasis.constr ℂ (c ∘ Fin.castLE hmn)).isometryOfOrthonormal
        (v := b.toBasis) (by simp [b.orthonormal]) (by
          have : (b.toBasis.constr ℂ (c ∘ Fin.castLE hmn)) ∘ b.toBasis = c ∘ Fin.castLE hmn :=
            funext fun k => b.toBasis.constr_basis ℂ _ k
          rw [this]
          exact c.orthonormal.comp _ (Fin.castLE_injective hmn))
    refine ⟨L.toLinearMap ∘ₗ (toLin f i).rangeRestrict, ?_⟩
    refine LinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_left]
    exact (L.inner_map_map ((toLin f i).rangeRestrict x) ((toLin f i).rangeRestrict y)).symm
  choose g hg using h
  exact ⟨g, funext fun i => hg i⟩

/-- The morphism in one place, as an additive map. -/
def evalHom (X Y : HilbSum I) (i : I) :
    (X ⟶ Y) →+ ((X.space i).space →ₗ[ℂ] (Y.space i).space) where
  toFun f := toLin f i
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The direct sum of a finite family is taken in each place. -/
instance : HasFiniteBiproducts (HilbSum I) := by
  refine ⟨fun n => ⟨fun F => ?_⟩⟩
  let P : HilbSum I := ⟨fun i => ⟨PiLp 2 fun k => ((F k).space i).space⟩,
    (Set.finite_iUnion fun k => (F k).finite_nontrivial).subset fun i hi => by
      by_contra h
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists,
        not_nontrivial_iff_subsingleton] at h
      have : Subsingleton (PiLp 2 fun k => ((F k).space i).space) :=
        ⟨fun x y => PiLp.ext fun k => (h k).elim _ _⟩
      exact not_nontrivial_iff_subsingleton.2 this hi⟩
  let b : Bicone F :=
    { pt := P
      π := fun k i => PiLp.projₗ 2 (fun k => ((F k).space i).space) k
      ι := fun k i => (WithLp.linearEquiv 2 ℂ (∀ k, ((F k).space i).space)).symm.toLinearMap ∘ₗ
        LinearMap.single ℂ (fun k => ((F k).space i).space) k
      ι_π := fun j k => by
        split_ifs with h
        · subst h
          exact funext fun i => LinearMap.ext fun x =>
            Pi.single_eq_same (M := fun k => ((F k).space i).space) j x
        · exact funext fun i => LinearMap.ext fun x =>
            Pi.single_eq_of_ne (M := fun k => ((F k).space i).space) (Ne.symm h) x }
  refine hasBiproduct_of_total b (funext fun i => ?_)
  refine (map_sum (evalHom P P i) (fun j => b.π j ≫ b.ι j) Finset.univ).trans ?_
  refine LinearMap.ext fun x => PiLp.ext fun k => ?_
  rw [LinearMap.sum_apply]
  have h : ∀ j, evalHom P P i (b.π j ≫ b.ι j) x =
      WithLp.toLp 2 (Pi.single (M := fun k => ((F k).space i).space) j (x j)) := fun j => rfl
  rw [Finset.sum_congr rfl fun j _ => h j, ← WithLp.toLp_sum, Finset.univ_sum_single]
  rfl

/-- **Direct sums of copies of the category of Hilbert spaces are semisimple C*-categories.** -/
theorem isSemisimpleCStarCategory : IsSemisimpleCStarCategory (HilbSum I) := by
  have hreg : ∀ {X Y : HilbSum I} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f := fun f =>
    exists_regular_of_proper_dagger (fun _ _ f h => eq_zero_of_dagger_comp_self f h)
      (fun X => finite_hom X X) f
  have := SemisimpleAbelian.isLocallyFinite_of_regular ℂ hreg finite_hom
  have := SemisimpleAbelian.isSemisimple_of_regular ℂ hreg fun X => finite_hom X X
  have : IsCStarCat (HilbSum I) := ⟨fun f h => eq_zero_of_dagger_comp_self f h, isCStarPositive⟩
  exact IsSemisimpleCStarCategory.of_isCStarCat _

end HilbSum

end Checks

end
