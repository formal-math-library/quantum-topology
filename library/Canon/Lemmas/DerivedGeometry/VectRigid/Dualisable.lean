import Canon.Lemmas.CategoryTheory.ExactPairingBiproduct
import Canon.Lemmas.DerivedGeometry.VectRigid.Splitting
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Complexes of finite total homology are dualisable

Over a field, a complex with finitely many non-zero homology spaces, all of finite dimension, is
in the homotopy category a finite direct sum of complexes `k` concentrated in one degree.  Under a
preadditive monoidal structure in which these lines have duals it is therefore dualisable.

## Main results

* `DerivedGeometry.exists_line_decomposition`: the decomposition into lines.
* `DerivedGeometry.nonempty_hasRightDual_of_finite`: right duals.
* `DerivedGeometry.nonempty_hasLeftDual_of_finite`: left duals.
-/

universe u w

open CategoryTheory Limits MonoidalCategory

namespace DerivedGeometry

variable {k : Type u} [Field k] {ι : Type w} (c : ComplexShape ι)

variable (k) in
/-- The line concentrated in one degree, in the homotopy category. -/
noncomputable abbrev line [DecidableEq ι] (i : ι) : HomotopyCategory (ModuleCat.{u} k) c :=
  (HomotopyCategory.quotient _ c).obj
    ((HomologicalComplex.single (ModuleCat.{u} k) c i).obj (ModuleCat.of k k))

variable {c}

/-- A complex of finite total homology is a finite direct sum of lines. -/
theorem exists_line_decomposition [DecidableEq ι] (K : HomotopyCategory (ModuleCat.{u} k) c)
    (h : {i | Nontrivial ((HomotopyCategory.homologyFunctor (ModuleCat.{u} k) c i).obj K)}.Finite)
    (hf : ∀ i, FiniteDimensional k ((HomotopyCategory.homologyFunctor (ModuleCat.{u} k) c i).obj K)) :
    ∃ (n : ℕ) (l : Fin n → ι) (ι' : ∀ m, line k c (l m) ⟶ K) (π : ∀ m, K ⟶ line k c (l m)),
      (∀ m, ι' m ≫ π m = 𝟙 (line k c (l m))) ∧ (∀ m m', m ≠ m' → ι' m ≫ π m' = 0) ∧
        ∑ m, π m ≫ ι' m = 𝟙 K := by
  classical
  let H := fun i => HomotopyCategory.homologyFunctor (ModuleCat.{u} k) c i
  have : ∀ i, Module.Finite k ((H i).obj K) := hf
  let b := fun i => Module.Free.chooseBasis k ((H i).obj K)
  let J := Σ i : h.toFinset, Module.Free.ChooseBasisIndex k ((H i.1).obj K)
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let p : ∀ i, (H i).obj (line k c i) ≅ ModuleCat.of k k := fun i =>
    (HomotopyCategory.homologyFunctorFactors _ c i).app _ ≪≫
      (HomologicalComplex.homologyFunctorSingleIso _ c i).app _
  have hz : ∀ i i', i' ≠ i → IsZero ((H i').obj (line k c i)) := fun i i' hi =>
    IsZero.of_iso (((HomologicalComplex.exactAt_single_obj c i _ i') hi).isZero_homology)
      ((HomotopyCategory.homologyFunctorFactors _ c i').app _)
  have hfaith : ∀ {X Y : HomotopyCategory (ModuleCat.{u} k) c} (f g : X ⟶ Y),
      (∀ i, (H i).map f = (H i).map g) → f = g := fun f g hfg =>
    (HomotopyCategory.gradedHomology _ c).map_injective (funext hfg)
  have hfull : ∀ {X Y : HomotopyCategory (ModuleCat.{u} k) c}
      (φ : ∀ i, (H i).obj X ⟶ (H i).obj Y), ∃ f : X ⟶ Y, ∀ i, (H i).map f = φ i := fun φ =>
    let ⟨f, hf⟩ := (HomotopyCategory.gradedHomology _ c).map_surjective φ
    ⟨f, fun i => congrFun hf i⟩
  have hι : ∀ m : J, ∃ f : line k c m.1.1 ⟶ K,
      (H m.1.1).map f = (p m.1.1).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (b _ m.2)) := by
    rintro ⟨⟨i, hi⟩, j⟩
    obtain ⟨f, hf⟩ := hfull (X := line k c i) (Y := K) fun i' => if hii : i = i' then
      hii ▸ ((p i).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (b i j))) else 0
    exact ⟨f, (hf i).trans (dif_pos rfl)⟩
  have hπ : ∀ m : J, ∃ f : K ⟶ line k c m.1.1,
      (H m.1.1).map f = ModuleCat.ofHom ((b _).coord m.2) ≫ (p m.1.1).inv := by
    rintro ⟨⟨i, hi⟩, j⟩
    obtain ⟨f, hf⟩ := hfull (X := K) (Y := line k c i) fun i' => if hii : i = i' then
      hii ▸ (ModuleCat.ofHom ((b i).coord j) ≫ (p i).inv) else 0
    exact ⟨f, (hf i).trans (dif_pos rfl)⟩
  choose fι hι using hι
  choose fπ hπ using hπ
  have hself : ∀ a, fι a ≫ fπ a = 𝟙 (line k c a.1.1) := by
    intro a
    refine hfaith _ _ fun i' => ?_
    by_cases hi : i' = a.1.1
    · subst hi
      rw [Functor.map_comp, hι, hπ, CategoryTheory.Functor.map_id, Category.assoc]
      have : ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (b _ a.2)) ≫
          ModuleCat.ofHom ((b _).coord a.2) = 𝟙 (ModuleCat.of k k) := by
        ext; simp
      rw [reassoc_of% this, Iso.hom_inv_id]
    · exact (hz _ _ hi).eq_of_src _ _
  have hne : ∀ a a', a ≠ a' → fι a ≫ fπ a' = 0 := by
    intro a a' hne'
    refine hfaith _ _ fun i' => ?_
    by_cases hi : i' = a.1.1
    · subst hi
      by_cases hi' : a.1 = a'.1
      · obtain ⟨i, j⟩ := a
        obtain ⟨i₁, j₁⟩ := a'
        obtain rfl : i = i₁ := hi'
        have hj : j ≠ j₁ := fun hj => hne' (by rw [hj])
        rw [Functor.map_comp, hι ⟨i, j⟩, hπ ⟨i, j₁⟩, Functor.map_zero, Category.assoc]
        have : ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (b _ j)) ≫
            ModuleCat.ofHom ((b i.1).coord j₁) = 0 := by
          ext; simp [hj.symm]
        rw [reassoc_of% this, zero_comp, comp_zero]
      · exact (hz _ _ fun he => hi' (Subtype.ext he)).eq_of_tgt _ _
    · exact (hz _ _ hi).eq_of_src _ _
  have hterm : ∀ a, (H a.1.1).map (fπ a ≫ fι a) = ModuleCat.ofHom ((b _).coord a.2) ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (b _ a.2)) := fun a => by
    rw [Functor.map_comp, hι, hπ, Category.assoc, Iso.inv_hom_id_assoc]
  refine ⟨Fintype.card J, fun m => (e.symm m).1.1, fun m => fι (e.symm m), fun m => fπ (e.symm m),
    fun m => hself _, fun m m' h => hne _ _ fun he => h (e.symm.injective he), ?_⟩
  · rw [Fintype.sum_equiv e.symm (fun m => fπ (e.symm m) ≫ fι (e.symm m))
      (fun a => fπ a ≫ fι a) fun _ => rfl]
    refine hfaith _ _ fun i => ?_
    rw [Functor.map_sum, CategoryTheory.Functor.map_id, Fintype.sum_sigma]
    by_cases hi : i ∈ h.toFinset
    · rw [Fintype.sum_eq_single ⟨i, hi⟩]
      · rw [Finset.sum_congr rfl fun j _ => hterm ⟨⟨i, hi⟩, j⟩]
        ext x
        simp only [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply, ModuleCat.hom_comp,
          ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
          Module.Basis.coord_apply, ModuleCat.hom_id, LinearMap.id_apply]
        exact (b i).sum_repr x
      · intro a ha
        refine Finset.sum_eq_zero fun j _ => ?_
        have hia : i ≠ a.1 := fun he => ha (Subtype.ext he.symm)
        rw [Functor.map_comp, (hz _ _ hia).eq_of_src ((H i).map (fι ⟨a, j⟩)) 0, comp_zero]
    · have : Subsingleton ((H i).obj K) := not_nontrivial_iff_subsingleton.1 fun hn =>
        hi (h.mem_toFinset.2 hn)
      exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _

section Dual

variable [DecidableEq ι] [MonoidalCategory (HomotopyCategory (ModuleCat.{u} k) c)]
  [MonoidalPreadditive (HomotopyCategory (ModuleCat.{u} k) c)]
  [HasFiniteBiproducts (HomotopyCategory (ModuleCat.{u} k) c)]
  (K : HomotopyCategory (ModuleCat.{u} k) c)
  (h : {i | Nontrivial ((HomotopyCategory.homologyFunctor (ModuleCat.{u} k) c i).obj K)}.Finite)
  (hf : ∀ i, FiniteDimensional k ((HomotopyCategory.homologyFunctor (ModuleCat.{u} k) c i).obj K))
include h hf

/-- If the lines have right duals, so has every complex of finite total homology. -/
theorem nonempty_hasRightDual_of_finite (hl : ∀ i, Nonempty (HasRightDual (line k c i))) :
    Nonempty (HasRightDual K) := by
  obtain ⟨_, l, a, b, h₁, h₂, h₃⟩ := exists_line_decomposition K h hf
  exact nonempty_hasRightDual_of_decomposition (fun m => hl (l m)) a b h₁ h₂ h₃

/-- If the lines have left duals, so has every complex of finite total homology. -/
theorem nonempty_hasLeftDual_of_finite (hl : ∀ i, Nonempty (HasLeftDual (line k c i))) :
    Nonempty (HasLeftDual K) := by
  obtain ⟨_, l, a, b, h₁, h₂, h₃⟩ := exists_line_decomposition K h hf
  exact nonempty_hasLeftDual_of_decomposition (fun m => hl (l m)) a b h₁ h₂ h₃

end Dual

end DerivedGeometry
