import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Commutative algebras along a fully faithful functor

Let `G : 𝒞 ⥤ V` be a fully faithful symmetric monoidal functor. An algebra structure on `G A` is an
algebra structure on `A`, and its laws may be checked in `V`. A map `𝟙 ⟶ G A` of `V` is a map
`𝟙 ⟶ A` of `𝒞`.

## Main definitions

* `ComplementaryLemmas.Spectral.Reflection.monObj`: the algebra `A`.
* `ComplementaryLemmas.Spectral.Reflection.ofUnit`: the map `𝟙 ⟶ A`.
-/

open CategoryTheory MonoidalCategory MonObj

noncomputable section

namespace ComplementaryLemmas.Spectral.Reflection

variable {𝒞 V : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [Category* V] [MonoidalCategory V]
  (G : 𝒞 ⥤ V) [G.Full] [G.Faithful] {A B P : 𝒞}

section

variable [G.Monoidal]

/-- The algebra structure on an object, for an algebra structure on its image. -/
abbrev monObj (A : 𝒞) [MonObj (G.obj A)] : MonObj A :=
  (Functor.FullyFaithful.ofFullyFaithful G).monObj A

variable [MonObj (G.obj A)]

/-- The product of the image. -/
theorem map_mul :
    letI := monObj G A
    G.map μ[A] = Functor.OplaxMonoidal.δ G A A ≫ μ[G.obj A] :=
  G.map_preimage _

/-- The unit of the image. -/
theorem map_one :
    letI := monObj G A
    G.map η[A] = Functor.OplaxMonoidal.η G ≫ η[G.obj A] :=
  G.map_preimage _

/-- The unit is invertible if the unit of the image is. -/
theorem isIso_one (h : IsIso η[G.obj A]) :
    letI := monObj G A
    IsIso η[A] := by
  let := monObj G A
  suffices IsIso (G.map η[A]) from isIso_of_reflects_iso _ G
  rw [map_one]
  infer_instance

/-- A map is a map of algebras if its image is. -/
theorem isMonHom [MonObj (G.obj B)] {f : A ⟶ B} (h : IsMonHom (G.map f)) :
    letI := monObj G A
    letI := monObj G B
    IsMonHom f :=
  letI := monObj G A
  letI := monObj G B
  ⟨G.map_injective (by simp), G.map_injective (by simp)⟩

omit [MonObj (G.obj A)] in
/-- The product of two maps of algebras is invertible if this is so for the images. -/
theorem isIso_exterior [MonObj (G.obj P)] {f : A ⟶ P} {g : B ⟶ P}
    (h : IsIso ((G.map f ⊗ₘ G.map g) ≫ μ)) :
    letI := monObj G P
    IsIso ((f ⊗ₘ g) ≫ μ) := by
  let := monObj G P
  suffices IsIso (G.map ((f ⊗ₘ g) ≫ μ)) from isIso_of_reflects_iso _ G
  rw [G.map_comp, Functor.Monoidal.map_tensor, map_mul, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  infer_instance

end

section

variable [G.Monoidal]

omit [G.Faithful]

/-- The map from the unit, for such a map of the images. -/
def ofUnit (φ : 𝟙_ V ⟶ G.obj A) : 𝟙_ 𝒞 ⟶ A :=
  G.preimage (Functor.OplaxMonoidal.η G ≫ φ)

/-- The image of the map from the unit. -/
theorem map_ofUnit (φ : 𝟙_ V ⟶ G.obj A) : G.map (ofUnit G φ) = Functor.OplaxMonoidal.η G ≫ φ :=
  G.map_preimage _

variable [G.Faithful]

/-- The maps from the unit are those of the image. -/
theorem ofUnit_bijective : Function.Bijective (ofUnit G (A := A)) := by
  refine ⟨fun φ ψ h => ?_, fun f => ⟨Functor.LaxMonoidal.ε G ≫ G.map f, G.map_injective ?_⟩⟩
  · exact (cancel_epi (Functor.OplaxMonoidal.η G)).1
      ((map_ofUnit G φ).symm.trans ((congrArg G.map h).trans (map_ofUnit G ψ)))
  · rw [map_ofUnit, Functor.Monoidal.η_ε_assoc]

/-- Composites with maps from the unit. -/
theorem ofUnit_comp (φ : 𝟙_ V ⟶ G.obj A) (f : A ⟶ B) :
    ofUnit G (φ ≫ G.map f) = ofUnit G φ ≫ f :=
  G.map_injective (by rw [G.map_comp, map_ofUnit, map_ofUnit, Category.assoc])

variable [MonObj (G.obj A)]

/-- The unit as a map from the unit. -/
theorem ofUnit_one :
    letI := monObj G A
    ofUnit G η[G.obj A] = η[A] :=
  G.map_injective ((map_ofUnit G _).trans (map_one G).symm)

/-- Products of maps from the unit. -/
theorem ofUnit_mul (φ ψ : 𝟙_ V ⟶ G.obj A) :
    letI := monObj G A
    ofUnit G ((λ_ _).inv ≫ (φ ⊗ₘ ψ) ≫ μ) = (λ_ _).inv ≫ (ofUnit G φ ⊗ₘ ofUnit G ψ) ≫ μ := by
  apply G.map_injective
  have h : Functor.LaxMonoidal.ε G ▷ G.obj (𝟙_ _) ≫ (Functor.OplaxMonoidal.η G ≫ φ ⊗ₘ
      Functor.OplaxMonoidal.η G ≫ ψ) = 𝟙_ V ◁ Functor.OplaxMonoidal.η G ≫ (φ ⊗ₘ ψ) := by
    rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  rw [map_ofUnit, G.map_comp, G.map_comp, Functor.Monoidal.map_leftUnitor_inv,
    Functor.Monoidal.map_tensor, map_ofUnit, map_ofUnit, map_mul]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, reassoc_of% h]
  rw [leftUnitor_inv_naturality_assoc]

end

/-- An algebra is commutative if its image is. -/
theorem isCommMonObj [SymmetricCategory 𝒞] [SymmetricCategory V] [G.Braided]
    [MonObj (G.obj A)] [IsCommMonObj (G.obj A)] :
    letI := monObj G A
    IsCommMonObj A :=
  letI := monObj G A
  ⟨G.map_injective (by simp [Functor.map_braiding])⟩

end ComplementaryLemmas.Spectral.Reflection
