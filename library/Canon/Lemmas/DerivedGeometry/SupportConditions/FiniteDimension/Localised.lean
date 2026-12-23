/-
An admissible nerve at a minimal prime of its objects.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Admissible
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.MarkedNerve
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# An admissible nerve at a minimal prime

When the objects form a reduced ring, localising an admissible nerve at every vertex outside a
minimal prime gives the restricted groupoid: its objects form a field of characteristic zero,
essentially of finite type over a field fixed by the arrows, and its arrows form a reduced ring
with the same stable generators.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} (p : Ideal (U.obj point)) [p.IsPrime]

/-- The objects of the localisation at a prime are the local ring at that prime. -/
theorem isLocalization_localizedNerve_point :
    IsLocalization.AtPrime (Localization (vertexSubmonoid U p.primeCompl point)) p := by
  have h : IsLocalization (vertexSubmonoid U p.primeCompl point)
      (Localization (vertexSubmonoid U p.primeCompl point)) := inferInstance
  unfold IsLocalization.AtPrime
  exact (congrArg (fun S ↦ IsLocalization S (Localization (vertexSubmonoid U p.primeCompl point)))
    (vertexSubmonoid_point U p.primeCompl)).mp h

/-- Over a reduced ring the local ring at a minimal prime is a field. -/
theorem isField_localizedNerve_point [IsReduced (U.obj point)]
    (hp : p ∈ minimalPrimes (U.obj point)) :
    IsField ((localizedNerve U p.primeCompl).obj point) := by
  let R := Localization (vertexSubmonoid U p.primeCompl point)
  have := isLocalization_localizedNerve_point (U := U) p
  have : Ring.KrullDimLE 0 R := .of_isLocalization _ hp _
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R p
  exact (Ring.KrullDimLE.isField_of_isReduced : IsField R)

variable {d : ℕ} (h : IsAdmissible U d)
include h

/-- The restricted groupoid has the same stable generators. -/
theorem IsAdmissible.hasStableGenerators_localizedNerve :
    HasStableGenerators (localizedNerve U p.primeCompl) d := by
  refine h.generators.map (localizedProj U p.primeCompl) (eq_top_iff.2 fun x _ ↦ ?_)
  let P := p.primeCompl
  let two : FintypeCat.{0} := of (Fin 2)
  let C := Subring.closure
    (Set.range ((localizedNerve U P).map (vertex (0 : two))).hom ∪
      Set.range ((localizedNerve U P).map (vertex (1 : two))).hom ∪
        Set.range ((localizedProj U P).app two).hom)
  change x ∈ C
  let L := Localization (vertexSubmonoid U P two)
  -- inverses of the denominators
  have hinv : ∀ m ∈ vertexSubmonoid U P two, ∃ y : L, y ∈ C ∧ algebraMap _ L m * y = 1 := by
    intro m hm
    refine Submonoid.iSup_induction (fun t : two ↦ P.map (U.map (vertex t)).hom)
      (motive := fun m ↦ ∃ y : L, y ∈ C ∧ algebraMap _ L m * y = 1) hm
      (fun t m hm ↦ ?_) ⟨1, Subring.one_mem C, by rw [map_one, one_mul]⟩ ?_
    · obtain ⟨a, ha, rfl⟩ := hm
      have hu : IsUnit (((localizedProj U P).app point).hom a) :=
        IsLocalization.map_units (Localization (vertexSubmonoid U P point))
          (⟨a, (vertexSubmonoid_point U P).symm ▸ ha⟩ : vertexSubmonoid U P point)
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      refine ⟨((localizedNerve U P).map (vertex t)).hom b, ?_, ?_⟩
      · obtain rfl | rfl : t = (0 : Fin 2) ∨ t = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨t, rfl⟩
        · exact Subring.subset_closure (Or.inl (Or.inl ⟨b, rfl⟩))
        · exact Subring.subset_closure (Or.inl (Or.inr ⟨b, rfl⟩))
      · refine (congrArg (· * _) congr($((localizedProj U P).naturality (vertex t)) a)).trans ?_
        refine (map_mul ((localizedNerve U P).map (vertex t)).hom _ _).symm.trans ?_
        exact (congrArg _ hb).trans (map_one _)
    · rintro m m' ⟨y, hy, hmy⟩ ⟨y', hy', hmy'⟩
      refine ⟨y * y', Subring.mul_mem C hy hy', ?_⟩
      rw [map_mul, mul_mul_mul_comm, hmy, hmy', mul_one]
  obtain ⟨a, m, rfl⟩ := IsLocalization.exists_mk'_eq (M := vertexSubmonoid U P two) (S := L) x
  obtain ⟨y, hy, hmy⟩ := hinv m m.2
  rw [show IsLocalization.mk' L a m = algebraMap _ L a * y by
    rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, mul_comm y, hmy, mul_one]]
  exact Subring.mul_mem C (Subring.subset_closure (Or.inr ⟨a, rfl⟩)) hy

/-- The objects of the restricted groupoid have characteristic zero and are essentially of finite
type over a field fixed by the arrows. -/
theorem IsAdmissible.base_localizedNerve :
    ∃ (k : Type u) (_ : Field k) (_ : CharZero k)
      (f : k →+* (localizedNerve U p.primeCompl).obj point), f.EssFiniteType ∧
      ((localizedNerve U p.primeCompl).map (vertex (0 : of (Fin 2)))).hom.comp f =
        ((localizedNerve U p.primeCompl).map (vertex (1 : of (Fin 2)))).hom.comp f := by
  obtain ⟨k, hk, hk₀, f, hf, he⟩ := h.base
  let q := (localizedProj U p.primeCompl).app point
  refine ⟨k, hk, hk₀, q.hom.comp f, ?_, RingHom.ext fun x ↦ ?_⟩
  · let _ : Algebra k (U.obj point) := f.toAlgebra
    have : Algebra.FiniteType k (U.obj point) := hf
    let R := Localization (vertexSubmonoid U p.primeCompl point)
    change ((algebraMap (U.obj point) R).comp f).EssFiniteType
    have hR : (algebraMap k R).EssFiniteType :=
      RingHom.essFiniteType_algebraMap.2 (inferInstance : Algebra.EssFiniteType k R)
    rwa [IsScalarTower.algebraMap_eq k (U.obj point) R] at hR
  · refine (congr($((localizedProj U p.primeCompl).naturality (vertex (0 : of (Fin 2))))
      (f x))).symm.trans (Eq.trans ?_
        (congr($((localizedProj U p.primeCompl).naturality (vertex (1 : of (Fin 2)))) (f x))))
    exact congrArg ((localizedProj U p.primeCompl).app (of (Fin 2))).hom (RingHom.congr_fun he x)

/-- The restricted groupoid has objects of characteristic zero. -/
theorem IsAdmissible.charZero_localizedNerve :
    CharZero ((localizedNerve U p.primeCompl).obj point) := by
  obtain ⟨k, _, _, f, -, -⟩ := h.base_localizedNerve p
  have := isLocalization_localizedNerve_point (U := U) p
  have : Nontrivial ((localizedNerve U p.primeCompl).obj point) :=
    (IsLocalization.AtPrime.isLocalRing (Localization (vertexSubmonoid U p.primeCompl point))
      p).toNontrivial
  exact (RingHom.charZero_iff f.injective).1 inferInstance

/-- The arrows of the restricted groupoid form a reduced ring. -/
theorem IsAdmissible.isReduced_localizedNerve
    (hL : IsField ((localizedNerve U p.primeCompl).obj point)) :
    _root_.IsReduced ((localizedNerve U p.primeCompl).obj (of (Fin 2))) := by
  let P := p.primeCompl
  let q := localizedProj U P
  let π : U.obj point ⟶ (localizedNerve U P).obj point := q.app point
  have hC := IsPushout.of_hasPushout (U.map (vertex (1 : of (Fin 2)))) π
  have hfrac : ∀ x : (localizedNerve U P).obj point, ∃ a b, π b ≠ 0 ∧ x * π b = π a := fun x ↦ by
    obtain ⟨a, m, rfl⟩ := IsLocalization.exists_mk'_eq (M := vertexSubmonoid U P point)
      (S := Localization (vertexSubmonoid U P point)) x
    have : Nontrivial (Localization (vertexSubmonoid U P point)) := hL.nontrivial
    refine ⟨a, m, ?_, ?_⟩
    · exact (IsLocalization.map_units (Localization (vertexSubmonoid U P point)) m).ne_zero
    · exact IsLocalization.mk'_spec (Localization (vertexSubmonoid U P point)) a m
  have hred := h.fibres π _ _ hL hfrac hC
  -- the arrows receive the fibre
  have hw : U.map (vertex (1 : of (Fin 2))) ≫ q.app (of (Fin 2)) =
      π ≫ (localizedNerve U P).map (vertex (1 : of (Fin 2))) := q.naturality _
  let R := Localization (vertexSubmonoid U P (of (Fin 2)))
  refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨a, m, rfl⟩ :=
    IsLocalization.exists_mk'_eq (M := vertexSubmonoid U P (of (Fin 2))) (S := R) x
  obtain ⟨c, hc⟩ : ∃ c : vertexSubmonoid U P (of (Fin 2)), (c : U.obj (of (Fin 2))) * a ^ n = 0 := by
    refine (IsLocalization.map_eq_zero_iff (vertexSubmonoid U P (of (Fin 2))) R (a ^ n)).1 ?_
    rw [map_pow, ← IsLocalization.mk'_spec R a m, mul_pow]
    exact mul_eq_zero_of_left hn _
  have hnil : IsNilpotent ((c : U.obj (of (Fin 2))) * a) := by
    refine ⟨n + 1, ?_⟩
    calc ((c : U.obj (of (Fin 2))) * a) ^ (n + 1)
        = ((c : U.obj (of (Fin 2))) ^ n * a) * (c * a ^ n) := by ring
      _ = 0 := by rw [hc, mul_zero]
  have h₀ := (hnil.map (pushout.inl (U.map (vertex (1 : of (Fin 2)))) π).hom).eq_zero
  have h₁ : algebraMap _ R ((c : U.obj (of (Fin 2))) * a) = 0 :=
    (congr($(hC.inl_desc _ _ hw) ((c : U.obj (of (Fin 2))) * a))).symm.trans
      ((congrArg (hC.desc _ _ hw).hom h₀).trans (map_zero _))
  rw [map_mul] at h₁
  rw [IsLocalization.mk'_eq_mul_mk'_one,
    (IsLocalization.map_units R c).mul_right_eq_zero.1 h₁]
  exact zero_mul _

end DerivedGeometry.SupportConditions
