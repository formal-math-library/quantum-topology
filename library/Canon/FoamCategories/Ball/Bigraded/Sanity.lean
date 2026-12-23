/-
Tests for the category of bigraded modules.
-/
import Canon.FoamCategories.Ball.Bigraded
import Mathlib.CategoryTheory.GradedObject
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Tests for bigraded modules

* On the bigraded module with one copy of `ℚ` in every bidegree, the shift by `(1, -2)` is a map;
  the sum of the identity and that shift is not, nor is any map that fixes one part and shifts
  another.
* Over the integers any family of abelian groups indexed by bidegrees is an object, finitely
  generated or not, and every homogeneous additive map of two such is a map.
* Identities and composition are those of linear maps, degrees add, and twice the identity differs
  from the identity.
* The maps of bidegree zero are those of Mathlib's graded objects.
-/

namespace FoamCat.BigradedModule.Sanity

open CategoryTheory DirectSum

noncomputable section

/-- One copy of the rationals in every bidegree. -/
abbrev line : BigradedModule ℚ := ⟨fun _ => ModuleCat.of ℚ ℚ⟩

/-- The inclusion of one bidegree. -/
abbrev incl (p : ℤ × ℤ) : ℚ →ₗ[ℚ] ⨁ q, line.part q :=
  DirectSum.lof ℚ (ℤ × ℤ) (fun q => line.part q) p

/-- The shift of every bidegree by `d`. -/
def shift (d : ℤ × ℤ) : line ⟶ line :=
  ⟨DirectSum.toModule ℚ (ℤ × ℤ) _ fun p => incl (p + d), d, fun p x => ⟨x, by
    exact DirectSum.toModule_lof (R := ℚ) (φ := fun p => incl (p + d)) p x⟩⟩

/-- The shift carries each bidegree to the shifted one. -/
theorem shift_incl (d p : ℤ × ℤ) (x : ℚ) :
    (shift d).toLinearMap (incl p x) = incl (p + d) x :=
  DirectSum.toModule_lof (R := ℚ) (φ := fun p => incl (p + d)) p x

/-- The coordinate of one bidegree. -/
abbrev coord (q : ℤ × ℤ) : (⨁ p, line.part p) →ₗ[ℚ] ℚ :=
  DirectSum.component ℚ (ℤ × ℤ) (fun p => line.part p) q

/-- The coordinates of an inclusion. -/
theorem coord_incl (p q : ℤ × ℤ) (x : ℚ) : coord q (incl p x) = if p = q then x else 0 := by
  by_cases h : p = q
  · subst h
    simp [DirectSum.component.lof_self]
  · rw [if_neg h]
    simp [DirectSum.component.of, h]

/-- Some map raises the homological degree by one and lowers the quantum degree by two. -/
theorem exists_map_raising_degree :
    ∃ f : (⟨fun _ => ModuleCat.of ℚ ℚ⟩ : BigradedModule ℚ) ⟶ ⟨fun _ => ModuleCat.of ℚ ℚ⟩,
      f.toLinearMap (DirectSum.lof ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) 0 (1 : ℚ)) =
        DirectSum.lof ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) (1, -2) (1 : ℚ) :=
  ⟨shift (1, -2), by
    have := shift_incl (1, -2) 0 1
    rwa [zero_add] at this⟩

/-- No map carries one bidegree to two bidegrees at once. -/
theorem not_map_two_degrees :
    ¬ ∃ f : (⟨fun _ => ModuleCat.of ℚ ℚ⟩ : BigradedModule ℚ) ⟶ ⟨fun _ => ModuleCat.of ℚ ℚ⟩,
      f.toLinearMap (DirectSum.lof ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) 0 (1 : ℚ)) =
        DirectSum.lof ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) 0 (1 : ℚ) +
          DirectSum.lof ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) (1, -2) (1 : ℚ) := by
  rintro ⟨f, hf⟩
  obtain ⟨d, hd⟩ := f.exists_degree'
  obtain ⟨y, hy⟩ := hd 0 (1 : ℚ)
  have e : incl 0 1 + incl (1, -2) 1 = incl (0 + d) y := hf.symm.trans hy
  rw [zero_add] at e
  have h0 := congrArg (coord 0) e
  have h1 := congrArg (coord (1, -2)) e
  rw [map_add, coord_incl, coord_incl, coord_incl, if_pos rfl, if_neg (by decide)] at h0
  rw [map_add, coord_incl, coord_incl, coord_incl, if_neg (by decide), if_pos rfl] at h1
  by_cases h : d = 0
  · rw [if_neg (by rw [h]; decide)] at h1
    norm_num at h1
  · rw [if_neg h] at h0
    norm_num at h0

/-- All bidegrees are shifted alike: no map fixes one part and shifts another. -/
theorem not_map_unequal_shifts :
    ¬ ∃ f : (⟨fun _ => ModuleCat.of ℚ ℚ⟩ : BigradedModule ℚ) ⟶ ⟨fun _ => ModuleCat.of ℚ ℚ⟩,
      f.toLinearMap (DirectSum.lof ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) 0 (1 : ℚ)) =
          DirectSum.lof ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) 0 (1 : ℚ) ∧
        f.toLinearMap (DirectSum.lof ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) (1, 0) (1 : ℚ)) =
          DirectSum.lof ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) (2, 0) (1 : ℚ) := by
  rintro ⟨f, h0, h1⟩
  obtain ⟨d, hd⟩ := f.exists_degree'
  obtain ⟨y, hy⟩ := hd 0 (1 : ℚ)
  obtain ⟨z, hz⟩ := hd (1, 0) (1 : ℚ)
  have e0 : incl 0 1 = incl (0 + d) y := h0.symm.trans hy
  have e1 : incl (2, 0) 1 = incl ((1, 0) + d) z := h1.symm.trans hz
  have c0 := congrArg (coord 0) e0
  have c1 := congrArg (coord (2, 0)) e1
  rw [coord_incl, coord_incl, if_pos rfl, zero_add] at c0
  rw [coord_incl, coord_incl, if_pos rfl] at c1
  by_cases h : d = 0
  · rw [if_neg (by rw [h]; decide)] at c1
    norm_num at c1
  · rw [if_neg h] at c0
    norm_num at c0

/-- The identity is the identity linear map. -/
theorem toLinearMap_id (M : BigradedModule ℚ) : (𝟙 M : M ⟶ M).toLinearMap = LinearMap.id :=
  rfl

/-- Composition is composition of linear maps, the first map first. -/
theorem toLinearMap_comp {M N P : BigradedModule ℚ} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap :=
  rfl

/-- The bidegree of a composite of shifts is the sum. -/
theorem shift_comp_shift (d e p : ℤ × ℤ) (x : ℚ) :
    (shift d ≫ shift e).toLinearMap (incl p x) = incl (p + d + e) x := by
  rw [toLinearMap_comp, LinearMap.comp_apply, shift_incl, shift_incl]

/-- Twice a map is another map. -/
theorem exists_two_id : ∃ f : line ⟶ line,
    f.toLinearMap = LinearMap.id + LinearMap.id ∧ f ≠ 𝟙 line := by
  refine ⟨⟨LinearMap.id + LinearMap.id, 0, fun p x => ⟨x + x, ?_⟩⟩, rfl, fun h => ?_⟩
  · rw [add_zero, LinearMap.add_apply, LinearMap.id_apply, map_add]
  · have h' := congrArg (coord 0) (DFunLike.congr_fun (congrArg Hom.toLinearMap h) (incl 0 1))
    rw [toLinearMap_id, LinearMap.add_apply, LinearMap.id_apply, map_add, coord_incl,
      if_pos rfl] at h'
    norm_num at h'

/-- The zero map is a map. -/
theorem exists_zero (M N : BigradedModule ℚ) : ∃ f : M ⟶ N, f.toLinearMap = 0 :=
  ⟨⟨0, 0, fun _ _ => ⟨0, by simp⟩⟩, rfl⟩

/-- Over the integers the objects are the families of abelian groups indexed by bidegrees: every
family, also one of groups that are not finitely generated, is one. -/
theorem exists_of_groups : ∀ A : ℤ × ℤ → AddCommGrpCat.{0},
    ∃ M : BigradedModule.{0} ℤ, ∀ p, Nonempty (M.part p ≃+ A p) := fun A =>
  ⟨⟨fun p => ModuleCat.of ℤ (A p)⟩, fun _ => ⟨AddEquiv.refl _⟩⟩

/-- An additive map of modules over the integers is linear, whatever the two module structures. -/
theorem exists_linearMap_int {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℤ A]
    [Module ℤ B] (f : A →+ B) : ∃ g : A →ₗ[ℤ] B, ∀ x, g x = f x :=
  ⟨⟨f.toAddHom, fun c x => by simpa using map_intCast_smul f ℤ ℤ c x⟩, fun _ => rfl⟩

/-- Over the integers every additive map that moves all bidegrees by one shift is a map. -/
theorem exists_of_addMonoidHom : ∀ (M N : BigradedModule.{0} ℤ) (d : ℤ × ℤ)
    (f : (⨁ p, M.part p) →+ ⨁ p, N.part p),
    (∀ p (x : M.part p), ∃ y, f (DirectSum.lof ℤ _ _ p x) = DirectSum.lof ℤ _ _ (p + d) y) →
      ∃ g : M ⟶ N, ∀ x, g.toLinearMap x = f x := fun M N d f h => by
  obtain ⟨g, hg⟩ := @exists_linearMap_int (⨁ p, M.part p) (⨁ p, N.part p) _ _
    DirectSum.instModule DirectSum.instModule f
  exact ⟨⟨g, d, fun p x => (h p x).imp fun _ hy => (hg _).trans hy⟩, hg⟩

universe u in
/-- The linear maps of bidegree zero are the sums of linear maps of the parts. -/
theorem isHomogeneous_zero_iff {k : Type u} [CommRing k] {M N : ℤ × ℤ → ModuleCat.{u} k}
    (g : (⨁ p, M p) →ₗ[k] ⨁ p, N p) :
    GradedModule.IsHomogeneous g 0 ↔ ∃ f : ∀ p, M p →ₗ[k] N p, DirectSum.lmap f = g := by
  refine ⟨fun h => ⟨fun p => DirectSum.component k _ (fun p => N p) p ∘ₗ g ∘ₗ
    DirectSum.lof k _ (fun p => M p) p,
      DirectSum.linearMap_ext _ fun p => LinearMap.ext fun x => ?_⟩, ?_⟩
  · have hx := h p x
    rw [add_zero] at hx
    obtain ⟨y, hy⟩ := hx
    simp [hy, DirectSum.component.lof_self]
  · rintro ⟨f, rfl⟩ p x
    rw [add_zero]
    exact ⟨f p x, DirectSum.lmap_lof f p x⟩

universe u in
/-- The graded objects of Mathlib with bidegrees as index set are the bigraded modules, with the
maps of bidegree zero. -/
theorem exists_functor_gradedObject (k : Type u) [CommRing k] :
    ∃ F : GradedObject (ℤ × ℤ) (ModuleCat.{u} k) ⥤ BigradedModule k,
      (∀ X, (F.obj X).part = X) ∧ Function.Bijective F.obj ∧ F.Faithful ∧
        ∀ (X Y : GradedObject (ℤ × ℤ) (ModuleCat.{u} k)) (g : F.obj X ⟶ F.obj Y),
          (∃ f, F.map f = g) ↔ GradedModule.IsHomogeneous g.toLinearMap 0 := by
  refine ⟨{ obj := fun X => ⟨X⟩
            map := fun f => ⟨DirectSum.lmap fun p => (f p).hom, 0,
              (isHomogeneous_zero_iff _).2 ⟨_, rfl⟩⟩
            map_id := fun X => Hom.ext DirectSum.lmap_id
            map_comp := fun f g => Hom.ext (DirectSum.lmap_comp _ _) },
    fun X => rfl, ⟨fun X Y h => congrArg part h, fun M => ⟨M.part, rfl⟩⟩,
    ⟨fun {X Y f g} h => GradedObject.hom_ext _ _ fun p => ModuleCat.hom_ext <|
      LinearMap.ext fun x => DirectSum.of_injective (β := fun p => Y p) p ?_⟩,
    fun X Y g => (isHomogeneous_zero_iff _).trans
      ⟨fun ⟨f, hf⟩ => ⟨fun p => ModuleCat.ofHom (f p), Hom.ext hf⟩, ?_⟩ |>.symm⟩
  · have h' : DirectSum.lmap (fun p => (f p).hom) = DirectSum.lmap fun p => (g p).hom :=
      congrArg Hom.toLinearMap h
    simpa only [DirectSum.lmap_of] using DFunLike.congr_fun h' (DirectSum.of (fun p => X p) p x)
  · rintro ⟨f, rfl⟩
    exact ⟨_, rfl⟩

end

end FoamCat.BigradedModule.Sanity
