import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Canon.Lemmas.DerivedGeometry.Postnikov.Truncation

/-!
# Homology in degree zero along the Postnikov tower

A surjective map with acyclic kernel is bijective on `H₀`. So semifree resolutions keep `H₀`, and
so do the maps of a connective algebra to its Postnikov stages, the steps between them, and the
maps of their resolutions.

## Main results

* `CommDGAlgCat.bijective_homologyZeroMap_of_acyclic`: the criterion.
* `DerivedGeometry.bijective_homologyZeroMap_postnikovMap`, `_postnikovStep`: the tower.
* `DerivedGeometry.bijective_homologyZeroMap_resolutionMap`: resolutions of such maps.
-/

universe u

open CategoryTheory DirectSum

namespace CommDGAlgCat

open DerivedGeometry

variable {k : Type u} [CommRing k] {A B C : CommDGAlgCat.{u} k}

/-- A map is bijective on `H₀` when every cycle of degree zero of the target is that of one of the
source up to a boundary and a cycle sent to a boundary is a boundary. -/
theorem bijective_homologyZeroMap (f : A ⟶ B)
    (hs : ∀ b : zeroCycles B, ∃ a : zeroCycles A,
      f.hom.toAlgHom a.1 - b.1 ∈ homogeneousBoundaries B 0)
    (hi : ∀ a : zeroCycles A, f.hom.toAlgHom a.1 ∈ homogeneousBoundaries B 0 →
      a.1 ∈ homogeneousBoundaries A 0) :
    Function.Bijective (homologyZeroMap f) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := zeroCycleClass_surjective x
    rw [homologyZeroMap_zeroCycleClass] at hx
    refine Subtype.ext ((homologyClass_eq_zero_iff (homogeneousOfZero a)).2 (hi a ?_))
    exact (homologyClass_eq_zero_iff (homogeneousOfZero (zeroCyclesMap f a))).1
      (congrArg Subtype.val hx)
  · obtain ⟨b, rfl⟩ := zeroCycleClass_surjective y
    obtain ⟨a, ha⟩ := hs b
    refine ⟨zeroCycleClass A a, sub_eq_zero.1 ?_⟩
    rw [homologyZeroMap_zeroCycleClass, ← map_sub]
    exact Subtype.ext ((homologyClass_eq_zero_iff (homogeneousOfZero (zeroCyclesMap f a - b))).2 ha)

/-- A surjective map with acyclic kernel is bijective on `H₀`. -/
theorem bijective_homologyZeroMap_of_acyclic (f : A ⟶ B)
    (hf : Function.Surjective f.hom.toAlgHom)
    (hker : ∀ a, f.hom.toAlgHom a = 0 → A.obj.d a = 0 →
      ∃ c, f.hom.toAlgHom c = 0 ∧ A.obj.d c = a) :
    Function.Bijective (homologyZeroMap f) := by
  -- preimages and primitives can be taken homogeneous
  have hlift : ∀ {m : ℤ} {b : B.obj.carrier}, b ∈ B.obj.deg m →
      ∃ a ∈ A.obj.deg m, f.hom.toAlgHom a = b := fun {m b} hb => by
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨_, (decompose A.obj.deg a m).2, by rw [map_decompose, decompose_of_mem_same _ hb]⟩
  have hprim : ∀ {m : ℤ} {a : A.obj.carrier}, a ∈ A.obj.deg m → f.hom.toAlgHom a = 0 →
      A.obj.d a = 0 → ∃ c ∈ A.obj.deg (m + 1), f.hom.toAlgHom c = 0 ∧ A.obj.d c = a :=
    fun {m a} ha hfa hda => by
      obtain ⟨c, hc, hdc⟩ := hker a hfa hda
      refine ⟨_, (decompose A.obj.deg c (m + 1)).2, ?_, ?_⟩
      · rw [map_decompose, hc, decompose_zero]
        rfl
      · rw [d_decompose, hdc, add_sub_cancel_right, decompose_of_mem_same _ ha]
  refine bijective_homologyZeroMap f (fun b => ?_) fun a ha => ?_
  · obtain ⟨a, ha, hab⟩ := hlift b.2.1
    obtain ⟨c, hc, hfc, hdc⟩ := hprim (A.obj.d_mem ha)
      (by rw [f.hom.map_d, hab, b.2.2]) (A.obj.d_d a)
    refine ⟨⟨a - c, sub_mem ha (by simpa using hc), ?_⟩, ?_⟩
    · show A.obj.d (a - c) = 0
      rw [map_sub, hdc, sub_self]
    · show f.hom.toAlgHom (a - c) - b.1 ∈ _
      rw [map_sub, hab, hfc, sub_zero, sub_self]
      exact zero_mem _
  · obtain ⟨w, hw, hdw⟩ := ha
    obtain ⟨w', hw', hfw⟩ := hlift hw
    obtain ⟨c, hc, -, hdc⟩ := hprim (sub_mem a.2.1 (by simpa using A.obj.d_mem hw'))
      (by rw [map_sub, f.hom.map_d, hfw, hdw, sub_self])
      (by rw [map_sub, a.2.2, A.obj.d_d, sub_zero])
    exact ⟨w' + c, add_mem hw' hc, by rw [map_add, hdc, add_sub_cancel]⟩

/-- Bijectivity on `H₀` descends along a map that is bijective on `H₀`. -/
theorem bijective_homologyZeroMap_of_comp (f : A ⟶ B) (g : B ⟶ C)
    (hf : Function.Bijective (homologyZeroMap f))
    (hfg : Function.Bijective (homologyZeroMap (f ≫ g))) :
    Function.Bijective (homologyZeroMap g) := by
  refine (Function.Bijective.of_comp_iff (homologyZeroMap g) hf).1 ?_
  convert hfg using 1
  funext x
  obtain ⟨c, rfl⟩ := zeroCycleClass_surjective x
  rfl

end CommDGAlgCat

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥)

/-- The map to a Postnikov stage is bijective on `H₀`. -/
theorem bijective_homologyZeroMap_postnikovMap (n : ℕ) :
    Function.Bijective (homologyZeroMap (postnikovMap hA n)) := by
  refine bijective_homologyZeroMap _ (fun b => ?_) fun a ha => ?_
  · obtain ⟨a, ha, hab⟩ := exists_eq_postnikovMap hA b.2.1
    refine ⟨⟨a, ha, eq_zero_of_connective hA (by omega) (A.obj.d_mem ha)⟩, ?_⟩
    show (postnikovMap hA n).hom.toAlgHom a - b.1 ∈ _
    rw [hab, sub_self]
    exact zero_mem _
  · obtain ⟨w, hw, hdw⟩ := ha
    obtain ⟨w', hw', rfl⟩ := exists_eq_postnikovMap hA hw
    have h : (postnikovMap hA n).hom.toAlgHom (a.1 - A.obj.d w') = 0 := by
      rw [map_sub, (postnikovMap hA n).hom.map_d, hdw, sub_self]
    have hd : A.obj.d w' ∈ A.obj.deg 0 := by simpa using A.obj.d_mem hw'
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := (postnikovMap_eq_zero_iff hA (sub_mem a.2.1 hd)).1 h
      rw [show postnikovDeg A 0 0 = _ from postnikovDeg_self 0] at this
      obtain ⟨c, hc, hdc⟩ := this
      exact ⟨w' + c, add_mem hw' (by simpa using hc), by rw [map_add, hdc, add_sub_cancel]⟩
    · have := eq_zero_of_mem_postnikovDeg (by simpa using hn)
        ((postnikovMap_eq_zero_iff hA (sub_mem a.2.1 hd)).1 h)
      exact ⟨w', hw', (sub_eq_zero.1 this).symm⟩

/-- The steps of the tower are bijective on `H₀`. -/
theorem bijective_homologyZeroMap_postnikovStep (n : ℕ) :
    Function.Bijective (homologyZeroMap (postnikovStep hA n)) :=
  bijective_homologyZeroMap_of_comp _ _ (bijective_homologyZeroMap_postnikovMap hA (n + 1))
    ((postnikovMap_step hA n).symm ▸ bijective_homologyZeroMap_postnikovMap hA n)

variable [Algebra ℚ k]

/-- The resolution of a connective algebra keeps `H₀`. -/
theorem bijective_homologyZeroMap_resolutionProj (hB : ∀ i < 0, B.obj.deg i = ⊥) :
    Function.Bijective (homologyZeroMap (resolutionProj B)) :=
  bijective_homologyZeroMap_of_acyclic _
    (surjective_resolutionProj B fun _ hm _ hx => eq_zero_of_connective hB hm hx)
    (resolutionProj_exists_primitive B)

/-- A map of connective algebras that is bijective on `H₀` gives such a map of resolutions. -/
theorem bijective_homologyZeroMap_resolutionMap (hB : ∀ i < 0, B.obj.deg i = ⊥) {f : A ⟶ B}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hf : Function.Bijective (homologyZeroMap f)) :
    Function.Bijective (homologyZeroMap (resolutionMap f)) := by
  have hc : ∀ x, homologyZeroMap (resolutionProj B) (homologyZeroMap (resolutionMap f) x) =
      homologyZeroMap f (homologyZeroMap (resolutionProj A) x) := fun x => by
    obtain ⟨c, rfl⟩ := zeroCycleClass_surjective x
    simp only [homologyZeroMap_zeroCycleClass]
    exact congrArg (zeroCycleClass B) (Subtype.ext
      (congrArg (fun t : _ ⟶ B => t.hom.toAlgHom c.1) (resolutionMap_proj f)))
  refine (Function.Bijective.of_comp_iff'
    (bijective_homologyZeroMap_resolutionProj hB) (homologyZeroMap (resolutionMap f))).1 ?_
  rw [show _ ∘ _ = _ ∘ _ from funext hc]
  exact hf.comp (bijective_homologyZeroMap_resolutionProj hA)

end DerivedGeometry
