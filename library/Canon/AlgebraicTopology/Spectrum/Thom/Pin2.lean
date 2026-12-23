import Canon.RepresentationTheory.Pin2
import Canon.AlgebraicTopology.HomotopyColimit.Borel
import Canon.AlgebraicTopology.Spectrum.CellDiagram
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Algebra.Category.Grp.Abelian

universe w v u
open CategoryTheory Limits Pretriangulated

noncomputable section
namespace Quaternion
def unitSphereH (n : ℕ) : Action TopCat.{0} pin2 where
  V := TopCat.of {x : Fin n → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1}
  ρ :=
    { toFun q := TopCat.ofHom ⟨fun x => ⟨fun i => (q : ℍ[ℝ]) * x.1 i, by
          simpa only [norm_mul, CStarRing.norm_coe_unitary, one_mul] using x.2⟩,
        Continuous.subtype_mk (continuous_pi fun i => (continuous_const.mul
          ((continuous_apply i).comp continuous_subtype_val) : Continuous fun y :
            {y : Fin n → ℍ[ℝ] // ∑ i, ‖y i‖ ^ 2 = 1} => (q : ℍ[ℝ]) * y.1 i)) _⟩
      map_one' := TopCat.ext fun x => Subtype.ext (funext fun i => one_mul (x.1 i))
      map_mul' q r := TopCat.ext fun x => Subtype.ext (funext fun i => mul_assoc _ _ (x.1 i)) }

def unitSphereHIncl (n : ℕ) : unitSphereH n ⟶ unitSphereH (n + 1) where
  hom := TopCat.ofHom ⟨fun x => (⟨Fin.snoc x.1 0, by
      simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using x.2⟩ :
      {y : Fin (n + 1) → ℍ[ℝ] // ∑ i, ‖y i‖ ^ 2 = 1}),
    Continuous.subtype_mk (continuous_pi fun i => by
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact continuous_const
      | cast j =>
        simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_subtype_val)
      fun x => by
        simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using x.2⟩
  comm q := by
    have key (y : Fin n → ℍ[ℝ]) (i : Fin (n + 1)) : (Fin.snoc (fun j => (q : ℍ[ℝ]) * y j) 0 :
        Fin (n + 1) → ℍ[ℝ]) i = (q : ℍ[ℝ]) * (Fin.snoc y 0 : Fin (n + 1) → ℍ[ℝ]) i := by
      induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, mul_zero]
    ext x
    exact Subtype.ext (funext fun i => key x.1 i)

def pin2UniversalSpace : Action TopCat.{0} pin2 := colimit (Functor.ofSequence unitSphereHIncl)

def pin2ClassifyingSpace : TopCat.{0} := Action.orbitSpace.obj pin2UniversalSpace

def pin2UniversalProj : pin2UniversalSpace.V ⟶ pin2ClassifyingSpace :=
  TopCat.ofHom ⟨Quot.mk _, continuous_quot_mk⟩

def pin2SignSpace : Action TopCat.{0} pin2 where
  V := TopCat.of ℝ
  ρ :=
    { toFun q := TopCat.ofHom ⟨pin2Sign q, (pin2Sign q).continuous_of_finiteDimensional⟩
      map_one' := TopCat.ext fun x => by
        change pin2Sign 1 x = x; simp only [map_one, Module.End.one_apply]
      map_mul' q r := TopCat.ext fun x => by
        change pin2Sign (q * r) x = pin2Sign q (pin2Sign r x)
        simp only [map_mul, Module.End.mul_apply] }

def pin2LineBundle : TopCat.{0} := Action.balancedProduct pin2UniversalSpace pin2SignSpace

def pin2LineBundleProj : pin2LineBundle ⟶ pin2ClassifyingSpace :=
  Action.orbitSpace.map
    { hom := CartesianMonoidalCategory.fst _ _
      comm g := by rw [Action.tensor_ρ]; exact CartesianMonoidalCategory.tensorHom_fst _ _ }

def pin2LineBundleSMul (c : ℝ) : pin2LineBundle ⟶ pin2LineBundle :=
  TopCat.ofHom ⟨Quot.map (fun a : pin2UniversalSpace.V × ℝ => (a.1, c * a.2))
      fun a b ⟨q, h⟩ => ⟨q, by rw [← h]; exact Prod.ext rfl ((pin2Sign q).map_smul c a.2)⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd :
        Continuous fun a : pin2UniversalSpace.V × ℝ => c * a.2)))⟩

def pin2LineBundleZero : pin2ClassifyingSpace ⟶ pin2LineBundle :=
  TopCat.ofHom ⟨Quot.map (fun x => (x, (0 : ℝ))) fun x y ⟨q, h⟩ => ⟨q, by
      rw [← h]; exact Prod.ext rfl (map_zero (pin2Sign q))⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_id.prodMk continuous_const))⟩

def pin2LineBundleAdd (p p' : pin2LineBundle)
    (h : pin2LineBundleProj p = pin2LineBundleProj p') : pin2LineBundle :=
  have e : ∃ q : pin2, (pin2UniversalSpace.ρ q).hom (Quot.out p').1 = (Quot.out p).1 := by
    have hm (g k : pin2) (x : pin2UniversalSpace.V) : (pin2UniversalSpace.ρ (g * k)).hom x =
        (pin2UniversalSpace.ρ g).hom ((pin2UniversalSpace.ρ k).hom x) := by
      rw [map_mul]; rfl
    have h1 (x : pin2UniversalSpace.V) : (pin2UniversalSpace.ρ 1).hom x = x := by
      rw [map_one]; rfl
    have eqv : Equivalence fun x y : pin2UniversalSpace.V =>
        ∃ g : pin2, (pin2UniversalSpace.ρ g).hom x = y :=
      ⟨fun x => ⟨1, h1 x⟩, fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← hm, inv_mul_cancel, h1]⟩,
        fun ⟨g, hg⟩ ⟨k, hk⟩ => ⟨k * g, by rw [hm, hg, hk]⟩⟩
    rw [← Quot.out_eq p, ← Quot.out_eq p'] at h
    exact eqv.eqvGen_iff.1 (Quot.eqvGen_exact h.symm)
  Quot.mk _ ((Quot.out p).1, (show ℝ from (Quot.out p).2) +
    (show ℝ from (pin2SignSpace.ρ e.choose).hom (Quot.out p').2))

def pin2Circle : Subgroup pin2 where
  carrier := {q | ((q : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ = 0 ∧ ((q : unitary ℍ[ℝ]) : ℍ[ℝ]).imK = 0}
  mul_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Submonoid.coe_mul, imJ_mul, h3, mul_zero, h4,
      sub_self, h1, zero_mul, add_zero, h2, imK_mul, and_self]
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq, InvMemClass.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star,
      imJ_star, h1, neg_zero, imK_star, h2, and_self]

instance pin2Circle_normal : pin2Circle.Normal where
  conj_mem n hn g := by
    obtain ⟨h1, h2⟩ := hn
    change (((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * ((n : unitary ℍ[ℝ]) : ℍ[ℝ]) *
        star ((g : unitary ℍ[ℝ]) : ℍ[ℝ])).imJ = 0 ∧ (((g : unitary ℍ[ℝ]) : ℍ[ℝ]) *
        ((n : unitary ℍ[ℝ]) : ℍ[ℝ]) * star ((g : unitary ℍ[ℝ]) : ℍ[ℝ])).imK = 0
    simp only [imJ_mul, imK_mul, re_mul, imI_mul, imJ_star, imK_star, re_star, imI_star, h1, h2]
    rcases g.2 with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> simp only [g1, g2] <;> constructor <;> ring

def pin2CircleClassifyingSpace : TopCat.{0} :=
  Action.orbitSpace.obj ((Action.res TopCat.{0} pin2Circle.subtype).obj pin2UniversalSpace)

def pin2CircleToClassifyingSpace : pin2CircleClassifyingSpace ⟶ pin2ClassifyingSpace :=
  TopCat.ofHom ⟨Quot.map id fun _ _ ⟨g, h⟩ => ⟨g.1, h⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)⟩

def pin2CircleResidualAction : Action TopCat.{0} (pin2 ⧸ pin2Circle) where
  V := pin2CircleClassifyingSpace
  ρ := QuotientGroup.lift pin2Circle
    { toFun q := TopCat.ofHom ⟨Quot.map (pin2UniversalSpace.ρ q).hom fun x y ⟨s, h⟩ =>
          ⟨⟨q * s * q⁻¹, pin2Circle_normal.conj_mem _ s.2 q⟩, by
            have e a b z : (pin2UniversalSpace.ρ (a * b)).hom z =
                (pin2UniversalSpace.ρ a).hom ((pin2UniversalSpace.ρ b).hom z) := by
              rw [map_mul]; rfl
            rw [← h]
            exact (e _ q x).symm.trans ((congrArg (fun g => (pin2UniversalSpace.ρ g).hom x)
              (inv_mul_cancel_right (q * s) q)).trans (e q s x))⟩,
        continuous_quot_lift _ (continuous_quot_mk.comp (pin2UniversalSpace.ρ q).hom.continuous)⟩
      map_one' := TopCat.ext (Quot.ind fun x => congrArg (Quot.mk _) (by rw [map_one]; rfl))
      map_mul' q r := TopCat.ext (Quot.ind fun x => congrArg (Quot.mk _) (by rw [map_mul]; rfl)) }
    fun s hs => TopCat.ext (Quot.ind fun x => (Quot.sound ⟨⟨s, hs⟩, rfl⟩).symm)

def pin2ThomCellDim (m l : ℤ) : Prop := -m ≤ l ∧ (l + m) % 4 ≠ 3

variable (D : Type u) [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable {D} {H : ℤ → D ⥤ AddCommGrpCat.{w}} {S : TopCat.{0} ⥤ D}

def cellShiftStep (n : ℕ) : WithTop ℤ → WithTop ℤ
  | ⊤ => ⊤
  | (l : ℤ) => if (l + n) % 4 = 0 ∨ (l + n) % 4 = 3 then ((l - 1 : ℤ) : WithTop ℤ) else l

def cellShift : ℕ → ℕ → WithTop ℤ → WithTop ℤ
  | 0, _, l => l
  | m + 1, n, l => if n ≤ m then cellShift m n (cellShiftStep (m + 1) l) else l

def firstLockDim (k : ℕ) : ℤ := 8 * k - 5

def secondLockDim (k : ℕ) : ℤ := 8 * k - 1

end Quaternion
