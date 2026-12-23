import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Connectivity

/-!
# Homotopy inverses of quasi-isomorphisms into semifree algebras

A map `φ : B → A` that is bijective on homology has an acyclic kernel of the end point of its
mapping paths. Hence the identity of a semifree `A` lifts to the mapping paths: this is a map
`g : A → B` together with a path from `φ g` to the identity.

* `DerivedGeometry.exists_homotopy_inverse`: the map and the path.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open Connectivity PathForms

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k} (GA : FreeGenerators A)

include GA in
/-- **Homotopy inverse.** A quasi-isomorphism into a semifree algebra has a right inverse up to a
path. -/
theorem exists_homotopy_inverse (φ : B ⟶ A)
    (hinj : ∀ (m : ℤ), ∀ b ∈ B.obj.deg m, B.obj.d b = 0 → ∀ a ∈ A.obj.deg (m + 1),
      φ.hom.toAlgHom b = A.obj.d a → ∃ c ∈ B.obj.deg (m + 1), B.obj.d c = b)
    (hsurj : ∀ (m : ℤ), ∀ a ∈ A.obj.deg m, A.obj.d a = 0 →
      ∃ b ∈ B.obj.deg m, B.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg (m + 1),
        a = φ.hom.toAlgHom b + A.obj.d c) :
    ∃ (g : A ⟶ B) (H : A ⟶ PathForms.obj A), H ≫ eval A 0 = g ≫ φ ∧ H ≫ eval A 1 = 𝟙 A := by
  obtain ⟨f, hf⟩ := GA.exists_lift (J := PUnit.{1}) (B := mappingPath φ)
    (fun _ => endpoint φ) (fun _ => 𝟙 A)
    (fun i => ⟨ofPath φ _ (eval_mul_coord (GA.gen i)),
      ofPath_mem φ _ (mul_coord_mem (GA.gen_mem i)),
      fun _ => by
        rw [endpoint_apply, ofPath, fibreSnd_mk, map_mul, eval_const, eval_coord, if_pos rfl,
          mul_one]
        rfl⟩)
    fun m z hz hπz hdz => by
      obtain ⟨b, hb, hdb, a, ha, hba, w₀, hw₀, hπw₀, rfl⟩ :=
        exists_pair_add_boundary φ hz (hπz ⟨⟩) hdz
      rw [sub_add_cancel] at ha hw₀
      obtain ⟨e, he, rfl⟩ := hinj _ b hb hdb a (by rwa [sub_add_cancel]) hba
      rw [sub_add_cancel] at he
      obtain ⟨b', hb', hdb', c, hc, hac⟩ := hsurj _ (a - φ.hom.toAlgHom e)
        (sub_mem ha (φ.hom.map_mem he))
        (by rw [map_sub, ← hba, ← φ.hom.map_d, sub_self])
      obtain ⟨w, hw, hπw, hdw⟩ := exists_primitive_pair_boundary φ (add_mem he hb') (c := c) hc
      refine ⟨w + w₀, add_mem hw hw₀, fun _ => by rw [map_add, hπw, hπw₀, add_zero], ?_⟩
      rw [map_add, hdw, map_add, hdb', add_zero, map_add, add_assoc, ← hac, add_sub_cancel]
  refine ⟨f ≫ fibreFst φ (eval A 0), f ≫ fibreSnd φ (eval A 0), ?_,
    (Category.assoc _ _ _).trans (hf ⟨⟩)⟩
  refine GA.hom_ext fun i => ?_
  exact (f.hom.toAlgHom (GA.gen i)).2.symm

end DerivedGeometry
