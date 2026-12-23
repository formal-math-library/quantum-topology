/-
The Krull–Schmidt theorem for objects with local endomorphism rings.
-/
import Canon.Lemmas.TensorCat.KrullSchmidt
import Mathlib.RingTheory.LocalRing.Basic

/-!
# The Krull–Schmidt theorem for objects with local endomorphism rings

The theorem of Krull, Schmidt and Azumaya in an additive category, without chain conditions and
without kernels: a decomposition of an object into finitely many objects with local endomorphism
rings is unique up to order and isomorphism.  Direct sums are bilimit bicones over families
indexed by `Fin n`, as in `Canon.Lemmas.TensorCat.KrullSchmidt`, which treats objects of finite
length in an abelian category.

## Main results

* `CategoryTheory.exists_isIso_of_isIso_sum_of_isLocalRing`: if a finite sum of endomorphisms of
  an object with a local endomorphism ring is an isomorphism, one of the summands is.
* `CategoryTheory.isIso_of_comp_eq_id_of_isLocalRing`: a split monomorphism from a non-zero
  object to an object with a local endomorphism ring is an isomorphism.
* `CategoryTheory.exists_equiv_of_bicone_of_isLocalRing`: uniqueness of a decomposition into
  objects with local endomorphism rings.
-/

namespace CategoryTheory

open Limits

universe v u

section Local

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An object with a local endomorphism ring is not a zero object. -/
theorem not_isZero_of_isLocalRing_end {X : C} (hX : IsLocalRing (End X)) : ¬ IsZero X := by
  intro h0
  have : Nontrivial (End X) := hX.toNontrivial
  exact (one_ne_zero : (1 : End X) ≠ 0) (h0.eq_of_src _ _)

/-- If a finite sum of endomorphisms of an object with a local endomorphism ring is an
isomorphism, one of the summands is. -/
theorem exists_isIso_of_isIso_sum_of_isLocalRing {X : C} (hX : IsLocalRing (End X))
    {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ X)) (h : IsIso (∑ i ∈ s, f i)) :
    ∃ i ∈ s, IsIso (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    rw [Finset.sum_empty] at h
    refine not_isZero_of_isLocalRing_end hX ((IsZero.iff_id_eq_zero X).2 ?_)
    rw [← IsIso.hom_inv_id (0 : X ⟶ X), zero_comp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    have hu : IsUnit ((show End X from f a) + (show End X from ∑ i ∈ s, f i)) :=
      (isUnit_iff_isIso _).2 h
    rcases hX.isUnit_or_isUnit_of_isUnit_add hu with h1 | h1
    · exact ⟨a, Finset.mem_insert_self a s, (isUnit_iff_isIso _).1 h1⟩
    · obtain ⟨i, hi, hi'⟩ := ih ((isUnit_iff_isIso _).1 h1)
      exact ⟨i, Finset.mem_insert_of_mem hi, hi'⟩

/-- A split monomorphism from a non-zero object to an object with a local endomorphism ring is
an isomorphism: the idempotent it defines on the target is the identity. -/
theorem isIso_of_comp_eq_id_of_isLocalRing {A Y : C} (hY : IsLocalRing (End Y))
    (hA : ¬ IsZero A) (a : A ⟶ Y) (r : Y ⟶ A) (h : a ≫ r = 𝟙 A) : IsIso a := by
  have hee : (r ≫ a) ≫ (r ≫ a) = r ≫ a := by
    rw [Category.assoc, reassoc_of% h]
  have hu : IsUnit ((show End Y from r ≫ a) + (show End Y from 𝟙 Y - r ≫ a)) := by
    have h1 : (show End Y from r ≫ a) + (show End Y from 𝟙 Y - r ≫ a) = 1 :=
      add_sub_cancel (r ≫ a) (𝟙 Y)
    rw [h1]
    exact isUnit_one
  rcases hY.isUnit_or_isUnit_of_isUnit_add hu with h1 | h1
  · have : IsIso (r ≫ a) := (isUnit_iff_isIso _).1 h1
    have h2 : r ≫ a = 𝟙 Y := by
      rw [← cancel_epi (r ≫ a), hee, Category.comp_id]
    exact ⟨⟨r, h, h2⟩⟩
  · exfalso
    have : IsIso (𝟙 Y - r ≫ a) := (isUnit_iff_isIso _).1 h1
    have h2 : r ≫ a = 0 := by
      rw [← cancel_epi (𝟙 Y - r ≫ a), Preadditive.sub_comp, Category.id_comp, hee, sub_self,
        comp_zero]
    refine hA ((IsZero.iff_id_eq_zero A).2 ?_)
    calc 𝟙 A = a ≫ (r ≫ a) ≫ r := by rw [Category.assoc, h, Category.comp_id, h]
      _ = 0 := by rw [h2, zero_comp, comp_zero]

/-- **Uniqueness in the Krull–Schmidt theorem** (Azumaya).  In an additive category, if two
finite families of objects with local endomorphism rings have isomorphic direct sums, the
families agree up to a bijection of the indices and isomorphism of the members. -/
theorem exists_equiv_of_bicone_of_isLocalRing [HasFiniteBiproducts C] {m n : ℕ}
    {S : Fin m → C} {T : Fin n → C} (b : Bicone S) (c : Bicone T) (hb : b.IsBilimit)
    (hc : c.IsBilimit) (φ : b.pt ≅ c.pt) (hS : ∀ i, IsLocalRing (End (S i)))
    (hT : ∀ j, IsLocalRing (End (T j))) : ∃ e : Fin m ≃ Fin n, ∀ i, Nonempty (S i ≅ T (e i)) := by
  induction m generalizing n with
  | zero =>
    have hb0 : IsZero b.pt := by
      rw [IsZero.iff_id_eq_zero, ← IsBilimit.total hb]
      simp
    have hc0 : IsZero c.pt := hb0.of_iso φ.symm
    rcases n with _ | n
    · exact ⟨Equiv.refl _, fun i => i.elim0⟩
    · exfalso
      refine not_isZero_of_isLocalRing_end (hT 0) ((IsZero.iff_id_eq_zero _).2 ?_)
      rw [← bicone_ι_π_self c 0, hc0.eq_of_tgt (c.ι 0) 0, zero_comp]
  | succ m ih =>
    classical
    have hsum : ∑ j : Fin n, (b.ι 0 ≫ φ.hom ≫ c.π j) ≫ (c.ι j ≫ φ.inv ≫ b.π 0) =
        𝟙 (S 0) := by
      calc ∑ j : Fin n, (b.ι 0 ≫ φ.hom ≫ c.π j) ≫ (c.ι j ≫ φ.inv ≫ b.π 0)
          = b.ι 0 ≫ φ.hom ≫ (∑ j : Fin n, c.π j ≫ c.ι j) ≫ φ.inv ≫ b.π 0 := by
            simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = 𝟙 (S 0) := by rw [IsBilimit.total hc]; simp
    obtain ⟨j₀, -, hj₀⟩ := exists_isIso_of_isIso_sum_of_isLocalRing (hS 0) Finset.univ
      (fun j => (b.ι 0 ≫ φ.hom ≫ c.π j) ≫ (c.ι j ≫ φ.inv ≫ b.π 0))
      (by rw [hsum]; infer_instance)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := j₀.pos; omega⟩
    -- the component `S 0 ⟶ T j₀` is a split monomorphism, hence an isomorphism
    have ha : IsIso (b.ι 0 ≫ φ.hom ≫ c.π j₀) :=
      isIso_of_comp_eq_id_of_isLocalRing (hT j₀) (not_isZero_of_isLocalRing_end (hS 0)) _
        ((c.ι j₀ ≫ φ.inv ≫ b.π 0) ≫ inv ((b.ι 0 ≫ φ.hom ≫ c.π j₀) ≫ (c.ι j₀ ≫ φ.inv ≫ b.π 0)))
        (by rw [← Category.assoc, IsIso.hom_inv_id])
    -- the remaining summands have isomorphic direct sums
    have hA' : biproduct.desc (fun i : Fin m => b.ι i.succ ≫ φ.hom) ≫
        biproduct.lift (fun i : Fin m => φ.inv ≫ b.π i.succ) =
        𝟙 (⨁ fun i : Fin m => S i.succ) := by
      ext i j
      simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π,
        Iso.hom_inv_id_assoc, Category.id_comp]
      by_cases h : j = i
      · subst h
        rw [bicone_ι_π_self, biproduct.ι_π_self]
      · rw [bicone_ι_π_ne b (fun h' => h (Fin.succ_injective _ h')), biproduct.ι_π_ne _ h]
    have hAA' : (b.ι 0 ≫ φ.hom) ≫ biproduct.lift (fun i : Fin m => φ.inv ≫ b.π i.succ) = 0 := by
      ext j
      simp only [Category.assoc, biproduct.lift_π, Iso.hom_inv_id_assoc, zero_comp]
      exact bicone_ι_π_ne b (Fin.succ_ne_zero j).symm
    have totA : (φ.inv ≫ b.π 0) ≫ (b.ι 0 ≫ φ.hom) +
        biproduct.lift (fun i : Fin m => φ.inv ≫ b.π i.succ) ≫
          biproduct.desc (fun i : Fin m => b.ι i.succ ≫ φ.hom) = 𝟙 c.pt := by
      rw [biproduct.lift_desc]
      calc (φ.inv ≫ b.π 0) ≫ (b.ι 0 ≫ φ.hom) +
            ∑ i : Fin m, (φ.inv ≫ b.π i.succ) ≫ (b.ι i.succ ≫ φ.hom)
          = φ.inv ≫ (∑ i : Fin (m + 1), b.π i ≫ b.ι i) ≫ φ.hom := by
            rw [Fin.sum_univ_succ]
            simp [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.add_comp,
              Preadditive.comp_add]
        _ = 𝟙 c.pt := by rw [IsBilimit.total hb]; simp
    have hB' : biproduct.desc (fun j : Fin n' => c.ι (j₀.succAbove j)) ≫
        biproduct.lift (fun j : Fin n' => c.π (j₀.succAbove j)) =
        𝟙 (⨁ fun j : Fin n' => T (j₀.succAbove j)) := by
      ext i j
      simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
      by_cases h : j = i
      · subst h
        rw [bicone_ι_π_self, biproduct.ι_π_self]
      · rw [bicone_ι_π_ne c (fun h' => h (Fin.succAbove_right_injective h')),
          biproduct.ι_π_ne _ h]
    have hB'B : biproduct.desc (fun j : Fin n' => c.ι (j₀.succAbove j)) ≫ c.π j₀ = 0 := by
      ext j
      simp only [biproduct.ι_desc_assoc, comp_zero]
      exact bicone_ι_π_ne c (Fin.succAbove_ne j₀ j)
    have totB : c.π j₀ ≫ c.ι j₀ +
        biproduct.lift (fun j : Fin n' => c.π (j₀.succAbove j)) ≫
          biproduct.desc (fun j : Fin n' => c.ι (j₀.succAbove j)) = 𝟙 c.pt := by
      rw [biproduct.lift_desc, ← IsBilimit.total hc, Fin.sum_univ_succAbove _ j₀]
    have ha' : IsIso ((b.ι 0 ≫ φ.hom) ≫ c.π j₀) := by
      rw [Category.assoc]
      exact ha
    obtain ⟨ψ⟩ := TensorCat.nonempty_iso_of_isIso_component (b.ι 0 ≫ φ.hom) (φ.inv ≫ b.π 0) _ _
      (c.ι j₀) (c.π j₀) _ _ hA' hAA' totA hB' hB'B totB ha'
    obtain ⟨e', he'⟩ := ih (biproduct.bicone fun i : Fin m => S i.succ)
      (biproduct.bicone fun j : Fin n' => T (j₀.succAbove j)) (biproduct.isBilimit _)
      (biproduct.isBilimit _) ψ (fun i => hS i.succ) (fun j => hT (j₀.succAbove j))
    refine ⟨(finSuccEquiv' 0).trans ((Equiv.optionCongr e').trans (finSuccEquiv' j₀).symm), ?_⟩
    intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simpa using ⟨asIso (b.ι 0 ≫ φ.hom ≫ c.π j₀)⟩
    · simpa [finSuccEquiv'_zero] using he' i'

end Local

end CategoryTheory
