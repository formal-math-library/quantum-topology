/-
Objects with local endomorphism rings in a completion by sums and idempotents.
-/
import Canon.Lemmas.CategoryTheory.KrullSchmidt.LocalEnd
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# An object with local endomorphisms is cut out of one summand

In the completion of a preadditive category by formal sums and images of idempotents, an object
with local endomorphism ring is cut out of one of the summands of its formal sum: some entry
through this summand is an idempotent `e` whose corner is isomorphic to the endomorphism ring.

* `CategoryTheory.exists_isLocal_idempotent_of_isLocalRing_end`.
-/

namespace CategoryTheory

open Idempotents

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An object with local endomorphisms is isomorphic to the image of an idempotent of one
summand, and the endomorphisms of the latter are local. -/
theorem exists_isLocal_idempotent_of_isLocalRing_end (P : Karoubi (Mat_ C))
    (hP : IsLocalRing (End P)) :
    ∃ (j : P.X.ι) (e : P.X.X j ⟶ P.X.X j) (he : e ≫ e = e), e ≠ 0 ∧
      (∀ x : P.X.X j ⟶ P.X.X j, e ≫ x ≫ e = x →
        (∃ y, e ≫ y ≫ e = y ∧ x ≫ y = e ∧ y ≫ x = e) ∨
          ∃ y, e ≫ y ≫ e = y ∧ (e - x) ≫ y = e ∧ y ≫ (e - x) = e) ∧
      Nonempty (P ≅ (⟨(Mat_.embedding C).obj (P.X.X j), (Mat_.embedding C).map e, by
        rw [← Functor.map_comp, he]⟩ : Karoubi (Mat_ C))) := by
  classical
  let E : C ⥤ Karoubi (Mat_ C) := Mat_.embedding C ⋙ toKaroubi _
  let ρ : ∀ j, P.X ⟶ (Mat_.embedding C).obj (P.X.X j) := fun j i _ =>
    if h : i = j then eqToHom (congrArg P.X.X h) else 0
  let ι : ∀ j, (Mat_.embedding C).obj (P.X.X j) ⟶ P.X := fun j _ i =>
    if h : j = i then eqToHom (congrArg P.X.X h) else 0
  have hρι : ∑ j, ρ j ≫ ι j = 𝟙 P.X := by
    ext a b
    rw [Mat_.id_apply]
    let ev : (P.X ⟶ P.X) →+ (P.X.X a ⟶ P.X.X b) :=
      { toFun := fun f => f a b, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine (map_sum ev _ _).trans ?_
    rw [Finset.sum_eq_single a
      (fun j _ hj => by
        show (ρ j ≫ ι j) a b = 0
        rw [Mat_.comp_apply]
        exact Finset.sum_eq_zero fun _ _ => by
          simp only [ρ, dif_neg (Ne.symm hj), Limits.zero_comp])
      (fun hne => (hne (Finset.mem_univ _)).elim)]
    show (ρ a ≫ ι a) a b = _
    rw [Mat_.comp_apply]
    refine (Finset.sum_eq_single PUnit.unit (fun _ _ hne => (hne rfl).elim)
      fun hne => (hne (Finset.mem_univ _)).elim).trans ?_
    simp only [ρ, ι, dif_pos rfl]
    exact Category.id_comp _
  let r : ∀ j : P.X.ι, P ⟶ E.obj (P.X.X j) := fun j =>
    ⟨P.p ≫ ρ j, by simp [E, P.idem_assoc]⟩
  let s : ∀ j : P.X.ι, E.obj (P.X.X j) ⟶ P := fun j =>
    ⟨ι j ≫ P.p, by simp [E, P.idem]⟩
  have hsum : ∑ j, r j ≫ s j = 𝟙 P := by
    ext1
    rw [Karoubi.sum_hom, Karoubi.id_f]
    simp only [r, s, Karoubi.comp_f, Category.assoc]
    rw [← Preadditive.comp_sum, Finset.sum_congr rfl fun j _ =>
      (Category.assoc (ρ j) (ι j) P.p).symm, ← Preadditive.sum_comp, hρι, Category.id_comp, P.idem]
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (show End P from r j ≫ s j) := by
    by_contra hne
    push Not at hne
    have : ∀ t : Finset P.X.ι, (show End P from ∑ j ∈ t, r j ≫ s j) ∈ nonunits (End P) := by
      intro t
      induction t using Finset.induction_on with
      | empty => exact zero_mem_nonunits.2 zero_ne_one
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact IsLocalRing.nonunits_add (hne a) ih
    exact this Finset.univ (by rw [hsum]; exact isUnit_one)
  obtain ⟨u, hu⟩ := hj
  obtain ⟨σ, τ, hστ⟩ : ∃ (σ : P ⟶ E.obj (P.X.X j)) (τ : E.obj (P.X.X j) ⟶ P), σ ≫ τ = 𝟙 P := by
    refine ⟨r j, s j ≫ (show P ⟶ P from (↑u⁻¹ : End P)), ?_⟩
    have h : (↑u⁻¹ : End P) * (u : End P) = 1 := u.inv_mul
    rw [hu] at h
    rw [← Category.assoc]
    exact h
  obtain ⟨e, he⟩ : ∃ e : P.X.X j ⟶ P.X.X j, E.map e = τ ≫ σ :=
    ⟨(τ ≫ σ).f PUnit.unit PUnit.unit, by ext ⟨⟩ ⟨⟩; rfl⟩
  have hinj : ∀ {x y : P.X.X j ⟶ P.X.X j}, E.map x = E.map y → x = y := fun h =>
    congrFun (congrFun (congrArg Karoubi.Hom.f h) PUnit.unit) PUnit.unit
  have hee : e ≫ e = e := hinj (by
    rw [E.map_comp, he, Category.assoc, reassoc_of% hστ])
  refine ⟨j, e, hee, fun h0 => ?_, fun x hx => ?_, ?_⟩
  · have h1 : σ ≫ E.map e ≫ τ = 𝟙 P := by rw [he, Category.assoc, hστ, Category.comp_id, hστ]
    rw [h0, E.map_zero, Limits.zero_comp, Limits.comp_zero] at h1
    exact one_ne_zero (α := End P) h1.symm
  · -- the corner of `e` is the endomorphism ring
    have back : ∀ a : P ⟶ P, ∃ y : P.X.X j ⟶ P.X.X j, E.map y = τ ≫ a ≫ σ :=
      fun a => ⟨(τ ≫ a ≫ σ).f PUnit.unit PUnit.unit, by ext ⟨⟩ ⟨⟩; rfl⟩
    have inv : ∀ z : P.X.X j ⟶ P.X.X j, e ≫ z ≫ e = z →
        IsUnit (show End P from σ ≫ E.map z ≫ τ) →
          ∃ y, e ≫ y ≫ e = y ∧ z ≫ y = e ∧ y ≫ z = e := by
      rintro z hz ⟨v, hv⟩
      obtain ⟨y, hy⟩ := back (show P ⟶ P from (↑v⁻¹ : End P))
      have h1 : (σ ≫ E.map z ≫ τ) ≫ (show P ⟶ P from (↑v⁻¹ : End P)) = 𝟙 P := by
        have h := v.inv_mul
        rw [hv] at h
        exact h
      have h2 : (show P ⟶ P from (↑v⁻¹ : End P)) ≫ σ ≫ E.map z ≫ τ = 𝟙 P := by
        have h := v.mul_inv
        rw [hv] at h
        exact h
      have hzc : τ ≫ (σ ≫ E.map z ≫ τ) ≫ σ = E.map z := by
        conv_rhs => rw [← hz, E.map_comp, E.map_comp, he]
        simp only [Category.assoc]
      refine ⟨y, hinj ?_, hinj ?_, hinj ?_⟩
      · rw [E.map_comp, E.map_comp, hy, he]
        simp only [Category.assoc, reassoc_of% hστ]
      · rw [E.map_comp, hy, he, ← hzc]
        calc (τ ≫ (σ ≫ E.map z ≫ τ) ≫ σ) ≫ τ ≫ (show P ⟶ P from (↑v⁻¹ : End P)) ≫ σ
            = τ ≫ ((σ ≫ E.map z ≫ τ) ≫ (show P ⟶ P from (↑v⁻¹ : End P))) ≫ σ := by
              simp only [Category.assoc, reassoc_of% hστ]
          _ = τ ≫ σ := by rw [h1, Category.id_comp]
      · rw [E.map_comp, hy, he, ← hzc]
        simp only [Category.assoc, reassoc_of% hστ]
        rw [reassoc_of% h2]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one
        (a := (show End P from σ ≫ E.map x ≫ τ))
        (b := (show End P from σ ≫ E.map (e - x) ≫ τ)) (by
      show σ ≫ E.map x ≫ τ + σ ≫ E.map (e - x) ≫ τ = 𝟙 P
      rw [← Preadditive.comp_add, ← Preadditive.add_comp, ← E.map_add, add_sub_cancel, he,
        Category.assoc, hστ, Category.comp_id, hστ]) with h | h
    · exact Or.inl (inv x hx h)
    · exact Or.inr (inv (e - x) (by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, hx, hee, hee]) h)
  · refine ⟨⟨⟨σ.f, ?_⟩, ⟨τ.f, ?_⟩, ?_, ?_⟩⟩
    · have h : σ ≫ E.map e = σ := by rw [he, ← Category.assoc, hστ, Category.id_comp]
      have h' := congrArg Karoubi.Hom.f h
      have hp := σ.comm
      simp only [E, Karoubi.comp_f, Functor.comp_map, toKaroubi_map_f] at h'
      have hq : P.p ≫ σ.f = σ.f := Karoubi.p_comp σ
      show P.p ≫ σ.f ≫ (Mat_.embedding C).map e = σ.f
      rw [h', hq]
    · have h : E.map e ≫ τ = τ := by rw [he, Category.assoc, hστ, Category.comp_id]
      have h' := congrArg Karoubi.Hom.f h
      simp only [E, Karoubi.comp_f, Functor.comp_map, toKaroubi_map_f] at h'
      show (Mat_.embedding C).map e ≫ τ.f ≫ P.p = τ.f
      rw [Karoubi.comp_p τ, h']
    · ext1
      exact congrArg Karoubi.Hom.f hστ
    · ext1
      exact (congrArg Karoubi.Hom.f he).symm

end CategoryTheory
