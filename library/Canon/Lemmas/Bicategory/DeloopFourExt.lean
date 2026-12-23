/-
Homomorphism data of the double delooping of `ℤ/4` are determined by the values of their
2-cells.
-/
import Canon.Lemmas.Bicategory.DeloopFour
import Mathlib.Tactic.Ring

/-!
# Extensionality in the double delooping of `ℤ/4`

In `Deloop` there is one object and one 1-cell, so that homomorphisms, transformations,
equivalences and homomorphism data are equal as soon as their 2-cells have the same values:
`pseudofunctor_ext`, `strongTrans_ext`, `equivalence_ext`, `monoidalHomomorphismData_ext`,
`braidedMonoidalHomomorphismData_ext`, `syllepticMonoidalHomomorphismData_ext`. Multiplications
compose by `scale_comp`, and `scale_one` is the identity.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- Homomorphisms into `Deloop` are equal as soon as they have the same values on 2-cells and
the same constraint cells. -/
theorem pseudofunctor_ext {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hI : ∀ a : C, val (F.mapId a).hom = val (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) : F = G := by
  obtain ⟨⟨⟨⟨obj, map⟩, map₂⟩, _, _⟩, mapId, mapComp, _, _, _, _, _⟩ := F
  obtain ⟨⟨⟨⟨obj', map'⟩, map₂'⟩, _, _⟩, mapId', mapComp', _, _, _, _, _⟩ := G
  obtain rfl : obj = obj' := funext fun _ => rfl
  obtain rfl : @map = @map' := by
    funext a b f
    rfl
  obtain rfl : @map₂ = @map₂' := by
    funext a b f g η
    exact h₂ η
  obtain rfl : mapId = mapId' := by
    funext a
    exact Iso.ext (hI a)
  obtain rfl : @mapComp = @mapComp' := by
    funext a b c f g
    exact Iso.ext (hC f g)
  rfl

/-- The composite of multiplication by `k` and multiplication by `k₂` is multiplication by
`k₂k`. -/
theorem scale_comp (k k₂ : ZMod 4) : (scale k).comp (scale k₂) = scale (k₂ * k) :=
  pseudofunctor_ext _ _ (fun η => (mul_assoc k₂ k (val η)).symm)
    (fun a => by
      cases a
      revert k k₂
      decide +kernel)
    fun {a b c} f g => by
      cases a; cases b; cases c; cases f; cases g
      revert k k₂
      decide +kernel

/-- Multiplication by `1` is the identity homomorphism of `Deloop`. -/
theorem scale_one : scale 1 = Pseudofunctor.id Deloop :=
  pseudofunctor_ext _ _ (fun η => one_mul (val η)) (fun _ => rfl) fun _ _ => rfl

/-- Strong transformations between homomorphisms into `Deloop` are equal as soon as their
naturality cells have the same values. -/
theorem strongTrans_ext {C : Type} [Bicategory.{0, 0} C] {F G : C ⥤ᵖ Deloop} (η θ : F ⟶ G)
    (h : ∀ {a b : C} (f : a ⟶ b), val (η.naturality f).hom = val (θ.naturality f).hom) :
    η = θ := by
  obtain ⟨app, nat, _, _, _⟩ := η
  obtain ⟨app', nat', _, _, _⟩ := θ
  obtain rfl : app = app' := funext fun _ => rfl
  obtain rfl : @nat = @nat' := by
    funext a b f
    exact Iso.ext (h f)
  rfl

/-- Adjoint equivalences between homomorphisms into `Deloop` are equal as soon as the
naturality cells of their two transformations and the components of their units and counits
have the same values. -/
theorem equivalence_ext {C : Type} [Bicategory.{0, 0} C] {F G : C ⥤ᵖ Deloop}
    (e e' : Bicategory.Equivalence F G)
    (hhom : ∀ {a b : C} (f : a ⟶ b),
      val (e.hom.naturality f).hom = val (e'.hom.naturality f).hom)
    (hinv : ∀ {a b : C} (f : a ⟶ b),
      val (e.inv.naturality f).hom = val (e'.inv.naturality f).hom)
    (hunit : ∀ a : C, val (e.unit.hom.as.app a) = val (e'.unit.hom.as.app a))
    (hcounit : ∀ a : C, val (e.counit.hom.as.app a) = val (e'.counit.hom.as.app a)) :
    e = e' := by
  obtain ⟨hom, inv, unit, counit, _⟩ := e
  obtain ⟨hom', inv', unit', counit', _⟩ := e'
  obtain rfl : hom = hom' := strongTrans_ext _ _ hhom
  obtain rfl : inv = inv' := strongTrans_ext _ _ hinv
  obtain rfl : unit = unit' := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext hunit)
  obtain rfl : counit = counit' := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext hcounit)
  rfl

/-- Adjoint equivalences between objects of `Deloop` are equal as soon as their units and
counits have the same values. -/
theorem equivalence_ext_pt {a b : Deloop} (e e' : Bicategory.Equivalence a b)
    (hunit : val e.unit.hom = val e'.unit.hom) (hcounit : val e.counit.hom = val e'.counit.hom) :
    e = e' := by
  obtain ⟨hom, inv, unit, counit, _⟩ := e
  obtain ⟨hom', inv', unit', counit', _⟩ := e'
  obtain rfl : hom = hom' := rfl
  obtain rfl : inv = inv' := rfl
  obtain rfl : unit = unit' := Iso.ext hunit
  obtain rfl : counit = counit' := Iso.ext hcounit
  rfl

/-- Monoidal homomorphism data of `Deloop` are equal as soon as they have the same
homomorphism and the same values of all their cells: those of `χ`, of `ι`, and `ω`, `γ`,
`δ`. -/
theorem monoidalHomomorphismData_ext (H H' : MonoidalHomomorphismData tensorUnit tensorUnit)
    (hF : H.toPseudofunctor = H'.toPseudofunctor)
    (hχ₁ : ∀ {a b : Deloop × Deloop} (f : a ⟶ b),
      val (H.χ.hom.naturality f).hom = val (H'.χ.hom.naturality f).hom)
    (hχ₂ : ∀ {a b : Deloop × Deloop} (f : a ⟶ b),
      val (H.χ.inv.naturality f).hom = val (H'.χ.inv.naturality f).hom)
    (hχ₃ : ∀ a : Deloop × Deloop, val (H.χ.unit.hom.as.app a) = val (H'.χ.unit.hom.as.app a))
    (hχ₄ : ∀ a : Deloop × Deloop,
      val (H.χ.counit.hom.as.app a) = val (H'.χ.counit.hom.as.app a))
    (hι₁ : val H.ι.unit.hom = val H'.ι.unit.hom)
    (hι₂ : val H.ι.counit.hom = val H'.ι.counit.hom)
    (hω : ∀ A B C : Deloop, val (H.ω A B C).hom = val (H'.ω A B C).hom)
    (hγ : ∀ A : Deloop, val (H.γ A).hom = val (H'.γ A).hom)
    (hδ : ∀ A : Deloop, val (H.δ A).hom = val (H'.δ A).hom) : H = H' := by
  obtain ⟨F, χ, ι, ω, _, γ, _, δ, _⟩ := H
  obtain ⟨F', χ', ι', ω', _, γ', _, δ', _⟩ := H'
  obtain rfl : F = F' := hF
  obtain rfl : χ = χ' := equivalence_ext _ _ hχ₁ hχ₂ hχ₃ hχ₄
  obtain rfl : ι = ι' := equivalence_ext_pt _ _ hι₁ hι₂
  obtain rfl : ω = ω' := by
    funext A B C
    exact Iso.ext (hω A B C)
  obtain rfl : γ = γ' := by
    funext A
    exact Iso.ext (hγ A)
  obtain rfl : δ = δ' := by
    funext A
    exact Iso.ext (hδ A)
  rfl

/-- Braided monoidal homomorphism data of `Deloop` are equal as soon as their monoidal data
are equal and their cells `u` have the same values. -/
theorem braidedMonoidalHomomorphismData_ext {π π' : Pentagonator tensorAssociator}
    {hπ : π.Associahedron} {hπ' : π'.Associahedron} {ν ν' : TwoUnitors tensorUnit}
    {Br : BraidedMonoidalBicategory tensorAssociator π hπ tensorUnit ν}
    {Br' : BraidedMonoidalBicategory tensorAssociator π' hπ' tensorUnit ν'}
    (H H' : BraidedMonoidalHomomorphismData Br Br')
    (h : H.toMonoidalHomomorphismData = H'.toMonoidalHomomorphismData)
    (hu : ∀ A B : Deloop, val (H.u A B).hom = val (H'.u A B).hom) : H = H' := by
  obtain ⟨H₀, u, _⟩ := H
  obtain ⟨H₀', u', _⟩ := H'
  obtain rfl : H₀ = H₀' := h
  obtain rfl : u = u' := by
    funext A B
    exact Iso.ext (hu A B)
  rfl

/-- Sylleptic monoidal homomorphism data of `Deloop` are equal as soon as their braided data
are. -/
theorem syllepticMonoidalHomomorphismData_ext {π π' : Pentagonator tensorAssociator}
    {hπ : π.Associahedron} {hπ' : π'.Associahedron} {ν ν' : TwoUnitors tensorUnit}
    {Sy : SyllepticMonoidalBicategory tensorAssociator π hπ tensorUnit ν}
    {Sy' : SyllepticMonoidalBicategory tensorAssociator π' hπ' tensorUnit ν'}
    (H H' : SyllepticMonoidalHomomorphismData Sy Sy')
    (h : H.toBraidedMonoidalHomomorphismData = H'.toBraidedMonoidalHomomorphismData) :
    H = H' := by
  obtain ⟨H₀, _⟩ := H
  obtain ⟨H₀', _⟩ := H'
  obtain rfl : H₀ = H₀' := h
  rfl

/-- The cells of `χ` and `ι` of `homData` are zero. -/
theorem homData_χ_ι_val (k w g d : ZMod 4) :
    val ((homData k w g d).χ.hom.naturality (𝟙 (pt, pt))).hom = 0 ∧
      val ((homData k w g d).χ.inv.naturality (𝟙 (pt, pt))).hom = 0 ∧
      val ((homData k w g d).χ.unit.hom.as.app (pt, pt)) = 0 ∧
      val ((homData k w g d).χ.counit.hom.as.app (pt, pt)) = 0 ∧
      val (homData k w g d).ι.unit.hom = 0 ∧ val (homData k w g d).ι.counit.hom = 0 :=
  have core : ∀ k : ZMod 4,
      val ((homData k 0 0 0).χ.hom.naturality (𝟙 (pt, pt))).hom = 0 ∧
        val ((homData k 0 0 0).χ.inv.naturality (𝟙 (pt, pt))).hom = 0 ∧
        val ((homData k 0 0 0).χ.unit.hom.as.app (pt, pt)) = 0 ∧
        val ((homData k 0 0 0).χ.counit.hom.as.app (pt, pt)) = 0 ∧
        val (homData k 0 0 0).ι.unit.hom = 0 ∧ val (homData k 0 0 0).ι.counit.hom = 0 := by
    decide +kernel
  core k

/-- The condition (SHA1) on the cells `u` of two members of `syllepticData` gives the one on
the cell `k₂u + u₂` of their composite. -/
theorem sha1_comp {p y p' y' p'' y'' k v k₂ v₂ : ZMod 4}
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) (h₂ : 2 * v₂ = 2 * (k₂ * (p' + y') + p'' + y'')) :
    2 * (k₂ * v + v₂) = 2 * (k₂ * k * (p + y) + p'' + y'') := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  calc 2 * (k₂ * v + v₂) = k₂ * (2 * v) + 2 * v₂ := by ring
    _ = k₂ * (2 * (k * (p + y) + p' + y')) + 2 * (k₂ * (p' + y') + p'' + y'') := by rw [h, h₂]
    _ = 2 * (k₂ * k * (p + y) + p'' + y'') + 4 * (k₂ * (p' + y')) := by ring
    _ = 2 * (k₂ * k * (p + y) + p'' + y'') := by rw [h4, zero_mul, add_zero]

end CategoryTheory.Bicategory.DeloopFour
