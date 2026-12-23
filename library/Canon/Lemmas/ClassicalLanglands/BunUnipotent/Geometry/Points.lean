/-
Objects and maps over affine schemes of a category presented by double cosets.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Presentation
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts

/-!
# Objects over affine schemes in a presented category

Every object over an affine scheme is the restriction of the object of a point along an
isomorphism, and every map between objects of points is given by a unique arrow.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Functor.IsFiberedInGroupoids

namespace BunUnipotent.Cospan

variable {k : Type u} [Field k] {d : Cospan k} {A B : CommAlgCat.{u} k}

/-- The unit is an arrow from every point to itself. -/
theorem carries_one (g : d.M.obj A) : d.Carries g g 1 := by
  simp [Carries]

/-- Two arrows with one source give an arrow between their targets. -/
theorem Carries.mul_inv {g a b : d.M.obj A} {q₁ q₂ : d.L.obj A × d.R.obj A}
    (h₁ : d.Carries g a q₁) (h₂ : d.Carries g b q₂) : d.Carries a b (q₂ * q₁⁻¹) := by
  unfold Carries at *
  have h₁' : g * (d.right.app A q₁.2)⁻¹ = (d.left.app A q₁.1)⁻¹ * a := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← h₁, inv_mul_cancel_left]
  rw [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, map_mul, map_mul, map_inv, map_inv,
    mul_assoc, ← h₁', ← mul_assoc, h₂, mul_assoc]

/-- Every scheme over `k` with an affine underlying scheme is a spectrum. -/
theorem exists_iso_affineBase (T : Over (Spec (CommRingCat.of k))) [IsAffine T.left] :
    ∃ A : CommAlgCat.{u} k, Nonempty (affineBase A ≅ T) := by
  let φ := Spec.preimage (T.left.isoSpec.inv ≫ T.hom)
  let _ := φ.hom.toAlgebra
  refine ⟨CommAlgCat.of k Γ(T.left, ⊤), ⟨Over.isoMk T.left.isoSpec.symm ?_⟩⟩
  exact (Spec.map_preimage _).symm

/-- The map of spectra of a map of algebras determines it. -/
theorem affineMap_injective {f f' : A ⟶ B} (h : affineMap f = affineMap f') : f = f' :=
  Quiver.Hom.op_inj (algSpec.fullyFaithful.map_injective h)

/-- Every map of spectra over `k` comes from a map of algebras. -/
theorem exists_affineMap_eq (v : affineBase B ⟶ affineBase A) : ∃ f : A ⟶ B, affineMap f = v := by
  refine ⟨(algSpec.fullyFaithful.preimage v).unop, ?_⟩
  exact algSpec.fullyFaithful.map_preimage v

/-- Maps of spectra compose. -/
theorem affineMap_comp {C : CommAlgCat.{u} k} (f : A ⟶ B) (f' : B ⟶ C) :
    affineMap (f ≫ f') = affineMap f' ≫ affineMap f :=
  (algSpec (CommRingCat.of k)).map_comp f'.op f.op

namespace Presentation

variable {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))}
  (π : Presentation p d)

/-- The object of a point lies over an affine scheme. -/
theorem isAffine_obj (g : d.M.obj A) : IsAffine (p.obj (π.obj A g)).left := by
  rw [π.obj_base]
  exact inferInstanceAs (IsAffine (Spec _))

/-- Every map between objects of points is given by an arrow. -/
theorem exists_arrow_eq {g : d.M.obj A} {g' : d.M.obj B} (φ : π.obj B g' ⟶ π.obj A g) :
    ∃ (f : A ⟶ B) (q : d.L.obj B × d.R.obj B) (h : d.Carries g' (d.M.map f g) q),
      π.arrow f q h = φ := by
  obtain ⟨f, hf⟩ := exists_affineMap_eq
    (eqToHom (π.obj_base B g').symm ≫ p.map φ ≫ eqToHom (π.obj_base A g))
  exact ⟨f, π.exists_arrow f φ (by simp [hf])⟩

/-- The map of bases of an arrow determines the map of algebras. -/
theorem eq_of_map_arrow_eq {g₁ : d.M.obj A} {g₂ : d.M.obj A} {g' : d.M.obj B} {f₁ f₂ : A ⟶ B}
    {q₁ q₂ : d.L.obj B × d.R.obj B} {h₁ : d.Carries g' (d.M.map f₁ g₁) q₁}
    {h₂ : d.Carries g' (d.M.map f₂ g₂) q₂}
    (e : p.map (π.arrow f₁ q₁ h₁) ≫ eqToHom (π.obj_base A g₁) =
      p.map (π.arrow f₂ q₂ h₂) ≫ eqToHom (π.obj_base A g₂)) : f₁ = f₂ := by
  rw [π.map_arrow, π.map_arrow] at e
  exact affineMap_injective ((cancel_epi (eqToHom (π.obj_base B g'))).mp (by simpa using e))

/-- An arrow is determined by its map of algebras and its pair. -/
theorem arrow_congr {g : d.M.obj A} {g' : d.M.obj B} {f₁ f₂ : A ⟶ B}
    {q₁ q₂ : d.L.obj B × d.R.obj B} (h₁ : d.Carries g' (d.M.map f₁ g) q₁)
    (h₂ : d.Carries g' (d.M.map f₂ g) q₂) (hf : f₁ = f₂) (hq : q₁ = q₂) :
    π.arrow f₁ q₁ h₁ = π.arrow f₂ q₂ h₂ := by
  subst hf hq
  rfl

/-- An arrow determines its map of algebras and its pair. -/
theorem arrow_inj {g : d.M.obj A} {g' : d.M.obj B} {f₁ f₂ : A ⟶ B}
    {q₁ q₂ : d.L.obj B × d.R.obj B} {h₁ : d.Carries g' (d.M.map f₁ g) q₁}
    {h₂ : d.Carries g' (d.M.map f₂ g) q₂} (e : π.arrow f₁ q₁ h₁ = π.arrow f₂ q₂ h₂) :
    f₁ = f₂ ∧ q₁ = q₂ := by
  have hf : f₁ = f₂ := π.eq_of_map_arrow_eq (h₁ := h₁) (h₂ := h₂) (by rw [e])
  subst hf
  exact ⟨rfl, π.arrow_injective f₁ q₁ q₂ h₁ h₂ e⟩

/-- Every object is, over a given identification of its base with a spectrum, the object of a
point. -/
theorem exists_point [p.IsFiberedInGroupoids] {x : 𝒳} (e : affineBase A ≅ p.obj x) :
    ∃ (g : d.M.obj A) (φ : π.obj A g ⟶ x),
      p.map φ = eqToHom (π.obj_base A g) ≫ e.hom ∧ IsIso φ := by
  obtain ⟨y, ν, hy, hν⟩ := exists_restrict p x e.hom
  have : IsIso (p.map ν) := hν ▸ inferInstance
  have := isIso_of_isIso_map (p := p) ν
  obtain ⟨g, ψ, hψ⟩ := π.exists_obj A y hy
  have : IsIso (p.map ψ) := hψ ▸ inferInstance
  have := isIso_of_isIso_map (p := p) ψ
  refine ⟨g, CategoryTheory.inv ψ ≫ ν, ?_, inferInstance⟩
  rw [Functor.map_comp, Functor.map_inv, IsIso.inv_comp_eq, hψ, hν]
  simp

/-- Every object over an affine scheme is isomorphic to the object of a point. -/
theorem exists_point_of_isAffine [p.IsFiberedInGroupoids] (x : 𝒳) [IsAffine (p.obj x).left] :
    ∃ (A : CommAlgCat.{u} k) (g : d.M.obj A) (φ : π.obj A g ⟶ x), IsIso φ := by
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_affineBase (p.obj x)
  obtain ⟨g, φ, -, hφ⟩ := π.exists_point e
  exact ⟨A, g, φ, hφ⟩

end Presentation

end BunUnipotent.Cospan
