import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.TwoRealizations
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Complexes with an action of the Koszul complex, in terms of cochains

The action of a vector `x` on a complex is a cochain of degree `-1` whose differential is the
multiplication by `ρ(x)`. In these terms complexes with an action, and their morphisms, are built
from cochains.
-/

open CategoryTheory Limits CochainComplex CochainComplex.HomComplex

namespace ComplementaryLemmas.Koszul

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-- Natural endomorphisms of the identity commute with maps of complexes. -/
theorem natEnd_naturality (a : 𝟭 C ⟶ 𝟭 C) {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    CochainComplex.natEnd a K ≫ f = f ≫ CochainComplex.natEnd a L := by
  ext n
  exact (a.naturality (f.f n)).symm

variable {ρ : V →ₗ[k] (𝟭 C ⟶ 𝟭 C)}

/-- The action of a vector as a cochain of degree `-1`. -/
def act (F : KoszulModule ρ) (x : V) : Cochain F.complex F.complex (-1) :=
  Cochain.ofHomotopy (F.ι x)

/-- The differential of the action of a vector `x` is `ρ(x)`. -/
theorem δ_act (F : KoszulModule ρ) (x : V) :
    δ (-1) 0 (act F x) = Cochain.ofHom (CochainComplex.natEnd (ρ x) F.complex) := by
  rw [act, δ_ofHomotopy, Cochain.ofHom_zero, sub_zero]

/-- The action is additive in the vector. -/
theorem act_add (F : KoszulModule ρ) (x y : V) : act F (x + y) = act F x + act F y := by
  ext p q h
  exact F.ι_add x y p q

/-- The action is homogeneous in the vector. -/
theorem act_smul (F : KoszulModule ρ) (c : k) (x : V) : act F (c • x) = c • act F x := by
  ext p q h
  exact F.ι_smul c x p q

/-- The action of a vector has square zero. -/
theorem act_comp_act (F : KoszulModule ρ) (x : V) :
    (act F x).comp (act F x) (by lia : (-1 : ℤ) + (-1) = -2) = 0 := by
  ext p q h
  rw [Cochain.comp_v _ _ _ p (p - 1) q (by lia) (by lia)]
  exact F.ι_comp_self x p (p - 1) q

section

variable {K L : CochainComplex C ℤ} {φ : K ⟶ L} (z : Cochain K L (-1))
  (hz : δ (-1) 0 z = Cochain.ofHom φ)

/-- A null-homotopy given by a cochain. -/
def nullHomotopy : Homotopy φ 0 :=
  (Cochain.equivHomotopy _ _).symm ⟨z, by rw [hz, Cochain.ofHom_zero, add_zero]⟩

/-- The components of degree `-1` of a null-homotopy are those of its cochain. -/
theorem nullHomotopy_hom {i j : ℤ} (h : i + (-1) = j) : (nullHomotopy z hz).hom i j = z.v i j h :=
  dif_pos h

/-- The other components of a null-homotopy are zero. -/
theorem nullHomotopy_hom_of_ne {i j : ℤ} (h : i + (-1) ≠ j) : (nullHomotopy z hz).hom i j = 0 :=
  dif_neg h

end

/-- A complex with an action, given by cochains. -/
def ofCochain (K : CochainComplex C ℤ) (J : V → Cochain K K (-1))
    (hδ : ∀ x, δ (-1) 0 (J x) = Cochain.ofHom (CochainComplex.natEnd (ρ x) K))
    (hadd : ∀ x y, J (x + y) = J x + J y) (hsmul : ∀ (c : k) x, J (c • x) = c • J x)
    (hsq : ∀ x, (J x).comp (J x) (by lia : (-1 : ℤ) + (-1) = -2) = 0) : KoszulModule ρ where
  complex := K
  ι x := nullHomotopy (J x) (hδ x)
  ι_add x y i j := by
    by_cases h : i + (-1) = j
    · rw [nullHomotopy_hom _ _ h, nullHomotopy_hom _ _ h, nullHomotopy_hom _ _ h, hadd]
      rfl
    · rw [nullHomotopy_hom_of_ne _ _ h, nullHomotopy_hom_of_ne _ _ h,
        nullHomotopy_hom_of_ne _ _ h, add_zero]
  ι_smul c x i j := by
    by_cases h : i + (-1) = j
    · rw [nullHomotopy_hom _ _ h, nullHomotopy_hom _ _ h, hsmul]
      rfl
    · rw [nullHomotopy_hom_of_ne _ _ h, nullHomotopy_hom_of_ne _ _ h, smul_zero]
  ι_comp_self x i j l := by
    by_cases h : i + (-1) = j
    · by_cases h' : j + (-1) = l
      · rw [nullHomotopy_hom _ _ h, nullHomotopy_hom _ _ h',
          ← Cochain.comp_v _ _ (by lia : (-1 : ℤ) + (-1) = -2), hsq]
        rfl
      · rw [nullHomotopy_hom_of_ne _ _ h', comp_zero]
    · rw [nullHomotopy_hom_of_ne _ _ h, zero_comp]

/-- The action on a complex whose action is given by cochains. -/
theorem act_ofCochain (K : CochainComplex C ℤ) (J : V → Cochain K K (-1))
    (hδ : ∀ x, δ (-1) 0 (J x) = Cochain.ofHom (CochainComplex.natEnd (ρ x) K))
    (hadd : ∀ x y, J (x + y) = J x + J y) (hsmul : ∀ (c : k) x, J (c • x) = c • J x)
    (hsq : ∀ x, (J x).comp (J x) (by lia : (-1 : ℤ) + (-1) = -2) = 0) (x : V) :
    act (ofCochain K J hδ hadd hsmul hsq) x = J x := by
  ext p q h
  exact nullHomotopy_hom (J x) (hδ x) h

/-- A map of complexes that commutes with the actions. -/
def homMk {F G : KoszulModule ρ} (f : F.complex ⟶ G.complex)
    (h : ∀ x, (act F x).comp (Cochain.ofHom f) (add_zero (-1)) =
      (Cochain.ofHom f).comp (act G x) (zero_add (-1))) : F ⟶ G :=
  ⟨f, fun x i j => by
    by_cases hij : i + (-1) = j
    · have := Cochain.congr_v (h x) i j hij
      rwa [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
        Cochain.ofHom_v] at this
    · have h' : ¬ (ComplexShape.up ℤ).Rel j i := fun h : j + 1 = i => hij (by lia)
      rw [(F.ι x).zero i j h', (G.ι x).zero i j h', zero_comp, comp_zero]⟩

/-- The morphisms commute with the actions. -/
theorem act_comp_hom {F G : KoszulModule ρ} (f : F ⟶ G) (x : V) :
    (act F x).comp (Cochain.ofHom f.1) (add_zero (-1)) =
      (Cochain.ofHom f.1).comp (act G x) (zero_add (-1)) := by
  ext p q h
  rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.ofHom_v]
  exact f.2 x p q

end ComplementaryLemmas.Koszul
