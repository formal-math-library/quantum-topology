import Canon.AlgebraicGeometry.Stack.FormalGroups
import Canon.RingTheory.FormalGroup.UniversalStrictIsomorphism
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.AtPrime.Basic

noncomputable section

universe u

open CategoryTheory

namespace HopfAlgebroid

variable {B : CommRingCat.{u}} (K : HopfAlgebroid B)

def Point (_ : HopfAlgebroid B) (S : CommRingCat.{u}) : Type u := B ⟶ S

instance instGroupoidPoint (S : CommRingCat.{u}) : Groupoid (K.Point S) where
  Hom x y := {k : K.Λ ⟶ S // K.ηL ≫ k = x ∧ K.ηR ≫ k = y}
  id x := ⟨K.ε ≫ x,
    by
      have e := congrArg (· ≫ (x : B ⟶ S)) K.ηL_ε
      exact (Category.assoc _ _ _).symm.trans (e.trans (Category.id_comp _)),
    by
      have e := congrArg (· ≫ (x : B ⟶ S)) K.ηR_ε
      exact (Category.assoc _ _ _).symm.trans (e.trans (Category.id_comp _))⟩
  comp a b := ⟨K.Δ ≫ K.isPushout.desc a.1 b.1 (a.2.2.trans b.2.1.symm),
    by
      rw [reassoc_of% K.ηL_Δ, K.isPushout.inl_desc]
      exact a.2.1,
    by
      rw [reassoc_of% K.ηR_Δ, K.isPushout.inr_desc]
      exact b.2.2⟩
  id_comp := by
    rintro _ _ ⟨k, rfl, rfl⟩
    have unit := congrArg (· ≫ k) K.counit_left
    simp only [Category.assoc, Category.id_comp] at unit
    refine Subtype.ext (Eq.trans ?_ unit)
    refine congrArg (fun d : K.T ⟶ S ↦ K.Δ ≫ d) (K.isPushout.hom_ext ?_ ?_)
    · simp only [IsPushout.inl_desc, IsPushout.inl_desc_assoc, Category.assoc]
    · simp only [IsPushout.inr_desc, IsPushout.inr_desc_assoc, Category.id_comp]
  comp_id := by
    rintro _ _ ⟨k, rfl, rfl⟩
    have unit := congrArg (· ≫ k) K.counit_right
    simp only [Category.assoc, Category.id_comp] at unit
    refine Subtype.ext (Eq.trans ?_ unit)
    refine congrArg (fun d : K.T ⟶ S ↦ K.Δ ≫ d) (K.isPushout.hom_ext ?_ ?_)
    · simp only [IsPushout.inl_desc, IsPushout.inl_desc_assoc, Category.id_comp]
    · simp only [IsPushout.inr_desc, IsPushout.inr_desc_assoc, Category.assoc]
  assoc a b c := by
    refine Subtype.ext ?_
    exact K.coassoc S a.1 b.1 c.1 (a.2.2.trans b.2.1.symm) (b.2.2.trans c.2.1.symm)
  inv a := ⟨K.c ≫ a.1,
    by
      rw [reassoc_of% K.ηL_c]
      exact a.2.2,
    by
      rw [reassoc_of% K.ηR_c]
      exact a.2.1⟩
  inv_comp := by
    rintro _ _ ⟨k, rfl, rfl⟩
    have cancel := congrArg (· ≫ k) K.antipode_left
    simp only [Category.assoc] at cancel
    refine Subtype.ext (Eq.trans ?_ cancel)
    refine congrArg (fun d : K.T ⟶ S ↦ K.Δ ≫ d) (K.isPushout.hom_ext ?_ ?_)
    · simp only [IsPushout.inl_desc, IsPushout.inl_desc_assoc]
    · simp only [IsPushout.inr_desc, IsPushout.inr_desc_assoc, Category.id_comp]
  comp_inv := by
    rintro _ _ ⟨k, rfl, rfl⟩
    have cancel := congrArg (· ≫ k) K.antipode_right
    simp only [Category.assoc] at cancel
    refine Subtype.ext (Eq.trans ?_ cancel)
    refine congrArg (fun d : K.T ⟶ S ↦ K.Δ ≫ d) (K.isPushout.hom_ext ?_ ?_)
    · simp only [IsPushout.inl_desc, IsPushout.inl_desc_assoc, Category.id_comp]
    · simp only [IsPushout.inr_desc, IsPushout.inr_desc_assoc]

def pointsFunctor :
    CommRingCat.{u} ⥤ Grpd.{u, u} where
  obj S := Grpd.of (K.Point S)
  map {_ S} φ :=
    { obj := fun x ↦ (x ≫ φ : B ⟶ S)
      map := fun k ↦ ⟨k.1 ≫ φ,
        by rw [← Category.assoc, k.2.1],
        by rw [← Category.assoc, k.2.2]⟩
      map_id _ := Subtype.ext <| Category.assoc _ _ _
      map_comp := fun _ _ ↦ by
        refine Subtype.ext ((Category.assoc _ _ _).trans
          (congrArg (fun d : K.T ⟶ S ↦ K.Δ ≫ d) (K.isPushout.hom_ext ?_ ?_)))
        · simp only [IsPushout.inl_desc_assoc, IsPushout.inl_desc]
        · simp only [IsPushout.inr_desc_assoc, IsPushout.inr_desc] }
  map_id _ := rfl
  map_comp _ _ := rfl

end HopfAlgebroid

namespace FormalGroup

variable (p : ℕ) [Fact p.Prime]

set_option hygiene false in
local notation "ℤ₍ₚ₎" =>
  Localization.AtPrime (Ideal.span {(p : ℤ)})

abbrev FGL.pTypicalFunctor :
    CommAlgCat.{u} ℤ₍ₚ₎ ⥤ Type u where
  obj B := {E : FGL B // E.IsHazewinkelPTypical p}
  map g := TypeCat.ofHom fun E ↦ ⟨(FGL.baseChange g.hom.toRingHom).obj E.1, by
    obtain ⟨ψ, e⟩ := E.2
    refine ⟨g.hom.toRingHom.comp ψ, ?_⟩
    exact congrArg (FGL.baseChange g.hom.toRingHom).obj e⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def FGL.strictIsos (S : Type*) [CommRing S] : Subgroupoid (FGL S) :=
  have linear (a b : PowerSeries S) (hb : b.constantCoeff = 0) :
      PowerSeries.coeff 1 (a.subst b) = PowerSeries.coeff 1 a * PowerSeries.coeff 1 b := by
    obtain ⟨q, rfl⟩ : PowerSeries.X ∣ b := PowerSeries.X_dvd_iff.mpr hb
    have sub := PowerSeries.HasSubst.of_constantCoeff_zero' hb
    rw [PowerSeries.coeff_subst' sub, finsum_eq_single _ 1]
    · simp only [pow_one, smul_eq_mul]
    · rintro (_ | _ | m) hm
      · simp only [pow_zero, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, smul_eq_mul,
          mul_zero, PowerSeries.coeff_zero_eq_constantCoeff]
      · exact (hm rfl).elim
      · simp only [smul_eq_mul, mul_zero, mul_pow, PowerSeries.coeff_X_pow_mul', ↓reduceIte,
          add_le_iff_nonpos_left, nonpos_iff_eq_zero, Nat.add_eq_zero_iff, and_false,
          one_ne_zero]
  { arrows _ _ := {ρ | PowerSeries.coeff 1 (Iso.hom ρ) = 1}
    inv {_ _ ρ} hρ := by
      have lead : PowerSeries.coeff 1 (Iso.hom ρ) = 1 := hρ
      have e := congrArg (PowerSeries.coeff 1) (Iso.inv_subst_hom ρ)
      rw [linear _ _ (Iso.constantCoeff_hom ρ), lead, mul_one, PowerSeries.coeff_one_X] at e
      exact e
    mul {_ _ _ ρ} hρ {σ} hσ := by
      have leadρ : PowerSeries.coeff 1 (Iso.hom ρ) = 1 := hρ
      have leadσ : PowerSeries.coeff 1 (Iso.hom σ) = 1 := hσ
      change PowerSeries.coeff 1 ((Iso.hom σ).subst (Iso.hom ρ)) = 1
      rw [linear _ _ (Iso.constantCoeff_hom ρ), leadρ, leadσ, mul_one] }

abbrev FGL.pTypicalStrictIsoFunctor :
    CommAlgCat.{u} ℤ₍ₚ₎ ⥤ Type u where
  obj B := Σ D E : (FGL.pTypicalFunctor p).obj B, (FGL.strictIsos B).arrows D.1 E.1
  map g := TypeCat.ofHom fun s ↦ ⟨(FGL.pTypicalFunctor p).map g s.1,
    (FGL.pTypicalFunctor p).map g s.2.1, (FGL.baseChange g.hom.toRingHom).map s.2.2.1, by
      change PowerSeries.coeff 1 (PowerSeries.map _ (Iso.hom s.2.2.1)) = 1
      have lead : PowerSeries.coeff 1 (Iso.hom s.2.2.1) = 1 := s.2.2.2
      rw [PowerSeries.coeff_map, lead, map_one]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev FGL.pTypicalComposableFunctor :
    CommAlgCat.{u} ℤ₍ₚ₎ ⥤ Type u where
  obj B := Σ C D E : (FGL.pTypicalFunctor p).obj B,
    (FGL.strictIsos B).arrows C.1 D.1 × (FGL.strictIsos B).arrows D.1 E.1
  map g := TypeCat.ofHom fun s ↦
    ⟨(FGL.pTypicalFunctor p).map g s.1,
      (FGL.pTypicalFunctor p).map g s.2.1,
      (FGL.pTypicalFunctor p).map g s.2.2.1,
      ((FGL.pTypicalStrictIsoFunctor p).map g ⟨s.1, s.2.1, s.2.2.2.1⟩).2.2,
      ((FGL.pTypicalStrictIsoFunctor p).map g ⟨s.2.1, s.2.2.1, s.2.2.2.2⟩).2.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def FGL.pTypicalSource :
    FGL.pTypicalStrictIsoFunctor.{u} p ⟶ FGL.pTypicalFunctor p where
  app _ := TypeCat.ofHom fun s ↦ s.1
  naturality _ _ _ := rfl

def FGL.pTypicalTarget :
    FGL.pTypicalStrictIsoFunctor.{u} p ⟶ FGL.pTypicalFunctor p where
  app _ := TypeCat.ofHom fun s ↦ s.2.1
  naturality _ _ _ := rfl

def FGL.pTypicalConj :
    FGL.pTypicalStrictIsoFunctor.{u} p ⟶ FGL.pTypicalStrictIsoFunctor p where
  app B := TypeCat.ofHom fun s ↦
    ⟨s.2.1, s.1, Groupoid.inv s.2.2.1, (FGL.strictIsos B).inv s.2.2.2⟩
  naturality _ _ _ := rfl

def FGL.pTypicalComp :
    FGL.pTypicalComposableFunctor.{u} p ⟶ FGL.pTypicalStrictIsoFunctor p where
  app B := TypeCat.ofHom fun s ↦
    ⟨s.1, s.2.2.1, s.2.2.2.1.1 ≫ s.2.2.2.2.1,
      (FGL.strictIsos B).mul s.2.2.2.1.2 s.2.2.2.2.2⟩
  naturality _ _ g := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (Subtype.ext
          ((FGL.baseChange g.hom.toRingHom).map_comp s.2.2.2.1.1 s.2.2.2.2.1).symm)

def hazewinkelVBar (k : ℕ+) : MvPolynomial (ℕ+ ⊕ ℕ+) ℤ :=
  FormalAModule.universalIsoCoeff ℚ (p : ℤ) p (Fact.out : p.Prime).one_lt k

def hazewinkelRightUnit :
    MvPolynomial ℕ+ ℤ →+* MvPolynomial (ℕ+ ⊕ ℕ+) ℤ :=
  MvPolynomial.aeval (hazewinkelVBar p) |>.toRingHom

def hazewinkelLeftUnit :
    MvPolynomial ℕ+ ℤ →+* MvPolynomial (ℕ+ ⊕ ℕ+) ℤ :=
  MvPolynomial.rename Sum.inl |>.toRingHom

@[simp]
theorem hazewinkelRightUnit_X (k : ℕ+) :
    hazewinkelRightUnit p (MvPolynomial.X k) = hazewinkelVBar p k := by
  exact MvPolynomial.aeval_X (hazewinkelVBar p) k

def bpLeftUnit :
    MvPolynomial ℕ+ ℤ₍ₚ₎ →ₐ[ℤ₍ₚ₎] MvPolynomial (ℕ+ ⊕ ℕ+) ℤ₍ₚ₎ :=
  MvPolynomial.rename Sum.inl

def bpRightUnit :
    MvPolynomial ℕ+ ℤ₍ₚ₎ →ₐ[ℤ₍ₚ₎] MvPolynomial (ℕ+ ⊕ ℕ+) ℤ₍ₚ₎ :=
  MvPolynomial.aeval fun j ↦ MvPolynomial.map (Int.castRingHom ℤ₍ₚ₎) (hazewinkelVBar p j)

def hazewinkelConjCoeffFrac (m : ℕ) : MvPolynomial (ℕ+ ⊕ ℕ+) ℚ :=
  MvPolynomial.rename Sum.inl
      (PowerSeries.coeff (p ^ m) (FormalAModule.aTypicalLogV
        (algebraMap ℤ ℚ (p : ℤ)) p (Fact.out : p.Prime).one_lt)) -
    MvPolynomial.aeval
      (Sum.elim
        (fun j : ℕ+ ↦ FormalAModule.universalIsoCoeffFrac
          (algebraMap ℤ ℚ (p : ℤ)) p (Fact.out : p.Prime).one_lt j)
        fun j : ℕ+ ↦ if hj : (j : ℕ) < m then hazewinkelConjCoeffFrac j else 0)
      (PowerSeries.coeff (p ^ m) (FormalAModule.aTypicalLogVT
        (algebraMap ℤ ℚ (p : ℤ)) p (Fact.out : p.Prime).one_lt))
termination_by m
decreasing_by exact hj

def hazewinkelConjCoeff (m : ℕ+) : MvPolynomial (ℕ+ ⊕ ℕ+) ℤ :=
  Classical.epsilon fun Q ↦ MvPolynomial.map (algebraMap ℤ ℚ) Q = hazewinkelConjCoeffFrac p m

def bpConj :
    MvPolynomial (ℕ+ ⊕ ℕ+) ℤ₍ₚ₎ →ₐ[ℤ₍ₚ₎] MvPolynomial (ℕ+ ⊕ ℕ+) ℤ₍ₚ₎ :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.map (Int.castRingHom ℤ₍ₚ₎)
    (Sum.elim (hazewinkelVBar p) (hazewinkelConjCoeff p) i)

def hazewinkelComulCoeffFrac (m : ℕ) : MvPolynomial (ℕ+ ⊕ ℕ+ ⊕ ℕ+) ℚ :=
  MvPolynomial.aeval
      (Sum.elim
        (fun j : ℕ+ ↦ MvPolynomial.rename (Sum.map id Sum.inl)
          (FormalAModule.universalIsoCoeffFrac
            (algebraMap ℤ ℚ (p : ℤ)) p (Fact.out : p.Prime).one_lt j))
        fun j ↦ MvPolynomial.X (Sum.inr (Sum.inr j)))
      (PowerSeries.coeff (p ^ m) (FormalAModule.aTypicalLogVT
        (algebraMap ℤ ℚ (p : ℤ)) p (Fact.out : p.Prime).one_lt)) -
    MvPolynomial.aeval
      (Sum.elim (fun j ↦ MvPolynomial.X (Sum.inl j))
        fun j : ℕ+ ↦ if hj : (j : ℕ) < m then hazewinkelComulCoeffFrac j else 0)
      (PowerSeries.coeff (p ^ m) (FormalAModule.aTypicalLogVT
        (algebraMap ℤ ℚ (p : ℤ)) p (Fact.out : p.Prime).one_lt))
termination_by m
decreasing_by exact hj

def hazewinkelComulCoeff (m : ℕ+) : MvPolynomial (ℕ+ ⊕ ℕ+ ⊕ ℕ+) ℤ :=
  Classical.epsilon fun Q ↦ MvPolynomial.map (algebraMap ℤ ℚ) Q = hazewinkelComulCoeffFrac p m

def bpComul :
    CommRingCat.of (MvPolynomial (ℕ+ ⊕ ℕ+) ℤ₍ₚ₎) ⟶
      Limits.pushout (CommRingCat.ofHom <| (bpRightUnit p).toRingHom)
        (CommRingCat.ofHom <| (bpLeftUnit p).toRingHom) :=
  let inL := (Limits.pushout.inl (CommRingCat.ofHom <| (bpRightUnit p).toRingHom)
    (CommRingCat.ofHom <| (bpLeftUnit p).toRingHom)).hom
  let inR := (Limits.pushout.inr (CommRingCat.ofHom <| (bpRightUnit p).toRingHom)
    (CommRingCat.ofHom <| (bpLeftUnit p).toRingHom)).hom
  let ev : MvPolynomial (ℕ+ ⊕ ℕ+ ⊕ ℕ+) ℤ →+* _ := MvPolynomial.eval₂Hom (Int.castRingHom _)
    (Sum.elim (fun j ↦ inL (.X (.inl j)))
      (Sum.elim (fun j ↦ inL (.X (.inr j))) fun j ↦ inR (.X (.inr j))))
  CommRingCat.ofHom <| MvPolynomial.eval₂Hom (inL.comp MvPolynomial.C)
    fun i ↦ ev (Sum.elim (fun j ↦ .X (.inl j)) (hazewinkelComulCoeff p) i)

end FormalGroup
