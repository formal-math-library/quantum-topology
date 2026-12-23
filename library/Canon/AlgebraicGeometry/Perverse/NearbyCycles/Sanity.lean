import Canon.AlgebraicGeometry.Perverse.NearbyCycles
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.Data.Set.Lattice.Image
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Canon.Models.KummerTower

universe w v u

open CategoryTheory Limits Pretriangulated IsLocalRing ZeroObject

noncomputable section

namespace AlgebraicGeometry.Scheme

namespace PullPushFormalism

abbrev discrete : PullPushFormalism.{u, u, u} where
  D X := Set X
  pull f := (Set.preimage_kernImage (f := ⇑f)).monotone_l.functor
  push f := (Set.preimage_kernImage (f := ⇑f)).monotone_u.functor
  adj f := (Set.preimage_kernImage (f := ⇑f)).adjunction
  pullId X := NatIso.ofComponents (fun K => eqToIso (Set.ext fun x =>
    show (𝟙 X : X ⟶ X) x ∈ K ↔ x ∈ K by simp)) fun _ => Subsingleton.elim _ _
  pullComp f g := NatIso.ofComponents (fun K => eqToIso (Set.ext fun x =>
    show (f ≫ g) x ∈ K ↔ g (f x) ∈ K by rw [Scheme.Hom.comp_apply])) fun _ =>
      Subsingleton.elim _ _

abbrev constant (C : Type w) [Category.{v} C] : PullPushFormalism.{w, v, u} where
  D _ := C
  pull _ := 𝟭 C
  push _ := 𝟭 C
  adj _ := Adjunction.id
  pullId _ := Iso.refl _
  pullComp _ _ := (Functor.leftUnitor _).symm

theorem discrete_not_isIso_unit :
    ¬ IsIso ((discrete.adj (emptyTo (Spec (.of ℤ)))).unit.app (∅ : Set (Spec (.of ℤ)))) := by
  intro h
  have hle := leOfHom (inv ((discrete.adj (emptyTo (Spec (.of ℤ)))).unit.app ∅))
  let p : Spec (.of ℤ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ)
  exact hle (show p ∈ _ from fun x _ => isEmptyElim x)

theorem exists_not_isIso_unit : ∃ (F : PullPushFormalism.{0, 0, 0}) (X Y : Scheme.{0})
    (f : X ⟶ Y) (K : F.D Y), ¬ IsIso ((F.adj f).unit.app K) :=
  ⟨{ D := fun X => Set X
     pull := fun f => (Set.preimage_kernImage (f := ⇑f)).monotone_l.functor
     push := fun f => (Set.preimage_kernImage (f := ⇑f)).monotone_u.functor
     adj := fun f => (Set.preimage_kernImage (f := ⇑f)).adjunction
     pullId := discrete.pullId
     pullComp := discrete.pullComp },
    _, _, emptyTo (Spec (.of ℤ)), (∅ : Set (Spec (.of ℤ))), discrete_not_isIso_unit⟩

theorem discrete_push_pull_id {X : Scheme.{u}} (K : Set X) :
    (discrete.pull (𝟙 X) ⋙ discrete.push (𝟙 X)).obj K = K :=
  Set.ext fun x => ⟨fun h => h rfl, fun hx y hy => by
    change (𝟙 X : X ⟶ X) y ∈ K
    rw [hy]
    exact hx⟩

end PullPushFormalism

namespace StrictSpecialization

variable {S : Scheme.{u}}

def trivial (A : CommRingCat.{u}) [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (g : Spec A ⟶ S) : StrictSpecialization S where
  A := A
  toBase := g
  Ω := ResidueField A
  generic := IsLocalRing.residue A

theorem exists_ker_generic_eq_maximalIdeal (A : CommRingCat.{u}) [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] (g : Spec A ⟶ S) :
    ∃ sp : StrictSpecialization S, RingHom.ker sp.generic = maximalIdeal sp.A :=
  ⟨{ A := A, toBase := g, Ω := ResidueField A, generic := IsLocalRing.residue A },
    IsLocalRing.ker_residue⟩

theorem special_asIdeal (sp : StrictSpecialization S) (x : Spec (.of (ResidueField sp.A))) :
    (sp.special x : PrimeSpectrum sp.A).asIdeal = maximalIdeal sp.A := by
  change Ideal.comap (IsLocalRing.residue sp.A) (x : PrimeSpectrum (ResidueField sp.A)).asIdeal = _
  rw [Ideal.eq_bot_of_prime _ (h := PrimeSpectrum.isPrime x), ← RingHom.ker_eq_comap_bot,
    IsLocalRing.ker_residue]

theorem point_asIdeal (sp : StrictSpecialization S) (x : Spec (.of sp.Ω)) :
    (sp.point x : PrimeSpectrum sp.A).asIdeal = RingHom.ker sp.generic := by
  change Ideal.comap sp.generic (x : PrimeSpectrum sp.Ω).asIdeal = _
  rw [Ideal.eq_bot_of_prime _ (h := PrimeSpectrum.isPrime x), ← RingHom.ker_eq_comap_bot]

end StrictSpecialization

namespace PullPushFormalism

variable {X S : Scheme.{u}}

theorem discrete_mem_nearbyCycles (f : X ⟶ S) (sp : StrictSpecialization S) (K : Set X)
    (z : ↥(pullback (pullback.snd f sp.toBase) sp.special)) :
    z ∈ (discrete.nearbyCycles f sp).obj K ↔
      ∀ w : ↥(pullback (pullback.snd f sp.toBase) sp.point),
        pullback.fst _ sp.point w = pullback.fst (pullback.snd f sp.toBase) sp.special z →
          pullback.fst f sp.toBase (pullback.fst _ sp.point w) ∈ K :=
  Iff.rfl

theorem discrete_nearbyCycles_eq_univ (f : X ⟶ S) (sp : StrictSpecialization S)
    (h : RingHom.ker sp.generic ≠ maximalIdeal sp.A) (K : Set X) :
    (discrete.nearbyCycles f sp).obj K = Set.univ := by
  refine Set.eq_univ_of_forall fun z w hw => (h ?_).elim
  have c₁ : (pullback.fst _ sp.point ≫ pullback.snd f sp.toBase) w =
      (pullback.snd _ sp.point ≫ sp.point) w := by rw [pullback.condition]
  have c₂ : (pullback.fst _ sp.special ≫ pullback.snd f sp.toBase) z =
      (pullback.snd _ sp.special ≫ sp.special) z := by rw [pullback.condition]
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at c₁ c₂
  rw [hw] at c₁
  have e := congrArg (fun p : PrimeSpectrum sp.A => p.asIdeal) (c₁.symm.trans c₂)
  simpa only [StrictSpecialization.point_asIdeal, StrictSpecialization.special_asIdeal] using e

theorem discrete_nearbyCycles_trivial (f : X ⟶ S) (A : CommRingCat.{u}) [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] (g : Spec A ⟶ S) (K : Set X) :
    (discrete.nearbyCycles f (StrictSpecialization.trivial A g)).obj K =
      (discrete.pull (pullback.fst f g) ⋙ discrete.pull (pullback.fst (pullback.snd f g)
        (StrictSpecialization.trivial A g).special)).obj K :=
  Set.ext fun _ => ⟨fun h => h rfl, fun hz _ hw =>
    (congrArg (· ∈ K) (congrArg (⇑(pullback.fst f g)) hw)).mpr hz⟩

theorem constant_specializationMap_app (C : Type w) [Category.{v} C] (f : X ⟶ S)
    (sp : StrictSpecialization S) (K : C) :
    IsIso (((constant.{w, v, u} C).specializationMap f sp).app K) := by
  change IsIso (𝟙 K)
  infer_instance

theorem discrete_isIso_specializationMap_trivial (f : X ⟶ S) (A : CommRingCat.{u})
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)] (g : Spec A ⟶ S) (K : Set X) :
    IsIso ((discrete.specializationMap f (StrictSpecialization.trivial A g)).app K) :=
  ⟨⟨homOfLE (discrete_nearbyCycles_trivial f A g K).le, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩

theorem discrete_isUniversallyLocallyAcyclic_univ (f : X ⟶ S) :
    discrete.IsUniversallyLocallyAcyclic f Set.univ := fun _ =>
  ⟨⟨homOfLE fun _ _ => True.intro, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

theorem discrete_not_isUniversallyLocallyAcyclic_empty (f : X ⟶ S)
    (sp : StrictSpecialization S) (h : RingHom.ker sp.generic ≠ maximalIdeal sp.A)
    (z : ↥(pullback (pullback.snd f sp.toBase) sp.special)) :
    ¬ discrete.IsUniversallyLocallyAcyclic f ∅ := by
  intro hU
  have := hU sp
  have hle := leOfHom (inv ((discrete.specializationMap f sp).app ∅))
  have hz : z ∈ (discrete.nearbyCycles f sp).obj ∅ := by
    rw [discrete_nearbyCycles_eq_univ f sp h]; exact Set.mem_univ z
  exact hle hz

theorem constant_isUniversallyLocallyAcyclic (C : Type w) [Category.{v} C] (f : X ⟶ S) (K : C) :
    (constant.{w, v, u} C).IsUniversallyLocallyAcyclic f K := fun sp =>
  constant_specializationMap_app C f sp K

section Triangulated

variable (F : PullPushFormalism.{w, v, u}) [∀ X, Preadditive (F.D X)]
  [∀ X, HasZeroObject (F.D X)] [∀ X, HasShift (F.D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (F.D X) n).Additive] [∀ X, Pretriangulated (F.D X)]

theorem VanishingCycles.isZero_iff {f : X ⟶ S} {sp : StrictSpecialization S}
    (V : F.VanishingCycles f sp) (K : F.D X) :
    IsZero (V.functor.obj K) ↔ IsIso ((F.specializationMap f sp).app K) :=
  Triangle.isZero₃_iff_isIso₁ _ (V.distinguished K)

theorem isZero_vanishingCycles_of_isUniversallyLocallyAcyclic {f : X ⟶ S} {K : F.D X}
    (hK : F.IsUniversallyLocallyAcyclic f K) (sp : StrictSpecialization S)
    (V : F.VanishingCycles f sp) : IsZero (V.functor.obj K) :=
  (V.isZero_iff F K).mpr (hK sp)

variable (C : Type w) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

def constantVanishingCycles (f : X ⟶ S) (sp : StrictSpecialization S) :
    (constant.{w, v, u} C).VanishingCycles f sp where
  functor := (Functor.const _).obj 0
  can := { app := fun _ => 0 }
  δ := { app := fun _ => 0 }
  distinguished K := contractible_distinguished K

theorem constant_vanishingCycles (f : X ⟶ S) (sp : StrictSpecialization S) :
    Nonempty ((constant.{w, v, u} C).VanishingCycles f sp) ∧
      ∀ (V : (constant.{w, v, u} C).VanishingCycles f sp) (K : C), IsZero (V.functor.obj K) :=
  ⟨⟨constantVanishingCycles C f sp⟩, fun V K =>
    (V.isZero_iff _ K).mpr (constant_specializationMap_app C f sp K)⟩

end Triangulated

section Trait

variable (F : PullPushFormalism.{w, v, u})

def pullEquiv {Y Z : Scheme.{u}} (e : Y ≅ Z) : F.D Z ≌ F.D Y :=
  CategoryTheory.Equivalence.mk (F.pull e.hom) (F.pull e.inv)
    ((F.pullId Z).symm ≪≫ eqToIso (congrArg F.pull e.inv_hom_id.symm) ≪≫
      F.pullComp e.inv e.hom)
    ((F.pullComp e.hom e.inv).symm ≪≫ eqToIso (congrArg F.pull e.hom_inv_id) ≪≫ F.pullId Y)

def pullPushIso {W X a b : Scheme.{u}} (π : W ≅ X) (j : a ⟶ W) (j₀ : b ⟶ X) (α : a ≅ b)
    (h : α.hom ≫ j₀ = j ≫ π.hom) :
    F.pull π.hom ⋙ F.pull j ⋙ F.push j ≅ F.pull j₀ ⋙ F.push j₀ ⋙ F.pull π.hom :=
  have h' : α.inv ≫ j = j₀ ≫ π.inv := by
    rw [← cancel_epi α.hom, Iso.hom_inv_id_assoc, reassoc_of% h, Iso.hom_inv_id,
      Category.comp_id]
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((F.pullComp j π.hom).symm ≪≫ eqToIso (congrArg F.pull h.symm) ≪≫
      F.pullComp α.hom j₀) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((((F.adj j).comp (F.pullEquiv α).symm.toAdjunction).ofNatIsoLeft
      ((F.pullComp α.inv j).symm ≪≫ eqToIso (congrArg F.pull h') ≪≫
        F.pullComp j₀ π.inv)).rightAdjointUniq
        ((F.pullEquiv π).symm.toAdjunction.comp (F.adj j₀)))

theorem trait_nearbyCycles {X : Scheme.{u}} (A : CommRingCat.{u}) [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] [IsDomain A] [IsDiscreteValuationRing A]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (g : A →+* Ω) (_hg : Function.Injective g)
    (f : X ⟶ Spec A) :
    let sp : StrictSpecialization (Spec A) :=
      { A := A, toBase := 𝟙 _, Ω := Ω, generic := g }
    ∃ e : pullback (pullback.snd f sp.toBase) sp.special ≅ pullback f sp.special,
      Nonempty (F.nearbyCycles f sp ≅
        F.pull (pullback.fst f sp.point) ⋙ F.push (pullback.fst f sp.point) ⋙
          F.pull (pullback.fst f sp.special) ⋙ F.pull e.hom) := by
  intro sp
  let pb {Q : Scheme.{u}} (q : Q ⟶ Spec A) :
      pullback (pullback.snd f (𝟙 (Spec A))) q ≅ pullback f q :=
    { hom := pullback.lift (pullback.fst _ q ≫ pullback.fst f (𝟙 _)) (pullback.snd _ q) (by
        rw [Category.assoc, pullback.condition, Category.comp_id, pullback.condition])
      inv := pullback.lift (pullback.lift (pullback.fst f q) (pullback.fst f q ≫ f) (by simp))
        (pullback.snd f q) (by rw [pullback.lift_snd, pullback.condition])
      hom_inv_id := by
        refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;>
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
            pullback.lift_fst_assoc, Category.id_comp]
        rw [pullback.condition, Category.comp_id]
      inv_hom_id := by
        refine pullback.hom_ext ?_ ?_ <;>
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
            pullback.lift_fst_assoc, Category.id_comp] }
  have hpb {Q : Scheme.{u}} (q : Q ⟶ Spec A) :
      (pb q).hom ≫ pullback.fst f q = pullback.fst _ q ≫ pullback.fst f (𝟙 _) :=
    pullback.lift_fst _ _ _
  let π := asIso (pullback.fst f (𝟙 (Spec A)))
  refine ⟨pb sp.special, ⟨Functor.isoWhiskerRight (F.pullPushIso π _ _ (pb sp.point)
    (hpb sp.point)) _ ≪≫ Functor.isoWhiskerLeft (F.pull (pullback.fst f sp.point) ⋙
      F.push (pullback.fst f sp.point)) ((F.pullComp _ π.hom).symm ≪≫
        eqToIso (congrArg F.pull (hpb sp.special).symm) ≪≫ F.pullComp _ _)⟩⟩

end Trait

end PullPushFormalism

namespace TameTraitExtension

variable {ℓ : ℕ} (E : TameTraitExtension.{u} ℓ)

theorem exists_root_not_mem :
    (∃ x : E.L, x ^ ℓ = algebraMap E.R E.L E.ϖ) ∧ ¬ ∃ r : E.R, r ^ ℓ = E.ϖ := by
  refine ⟨by simpa using E.exists_pow_eq 1, ?_⟩
  rintro ⟨r, hr⟩
  have hℓ := E.prime.two_le
  have hϖ : E.ϖ = r * r ^ (ℓ - 1) := by
    rw [← hr, ← pow_succ']; congr 1; omega
  rcases E.irreducible.isUnit_or_isUnit hϖ with h | h
  · exact E.irreducible.not_isUnit (hr ▸ h.pow ℓ)
  · exact E.irreducible.not_isUnit (hr ▸ ((isUnit_pow_iff (by omega)).mp h).pow ℓ)

theorem exists_pow_eq_mem_integralClosure (n : ℕ) :
    ∃ x ∈ integralClosure E.R E.L, x ^ ℓ ^ n = algebraMap E.R E.L E.ϖ := by
  obtain ⟨x, hx⟩ := E.exists_pow_eq n
  refine ⟨x, (mem_integralClosure_iff E.R E.L).mpr ⟨Polynomial.X ^ ℓ ^ n - Polynomial.C E.ϖ,
    Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ E.prime.ne_zero), ?_⟩, hx⟩
  simp [hx]

end TameTraitExtension

namespace PullPushFormalism

local notation "ι[" E "]" => Spec.map (CommRingCat.ofHom (algebraMap (TameTraitExtension.R E)
  (integralClosure (TameTraitExtension.R E) (TameTraitExtension.L E))))
local notation "η[" E "]" => Spec.map (CommRingCat.ofHom (algebraMap
  (integralClosure (TameTraitExtension.R E) (TameTraitExtension.L E)) (TameTraitExtension.L E)))
local notation "σ[" E "]" =>
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue (TameTraitExtension.R E)))

variable {ℓ : ℕ} (E : TameTraitExtension.{u} ℓ) {X : Scheme.{u}} (f : X ⟶ Spec E.R)

theorem discrete_generalizedNearbyCycles_of_isEmpty
    (h : IsEmpty ↥(pullback (pullback.snd f ι[E]) η[E]))
    (K : Set ↥(pullback (pullback.snd f ι[E]) η[E])) :
    (discrete.generalizedNearbyCycles E f).obj K = Set.univ :=
  Set.eq_univ_of_forall fun _ w _ => isEmptyElim w

end PullPushFormalism

namespace WittTrait

abbrev k : Type := AlgebraicClosure (ZMod 2)

abbrev W : Type := WittVector 2 k

example : PerfectRing k 2 := inferInstance

theorem maximalIdeal_W : maximalIdeal W = Ideal.span {(2 : W)} := by
  have := (IsDiscreteValuationRing.irreducible_iff_uniformizer (2 : W)).mp
    (by exact_mod_cast WittVector.irreducible 2)
  exact this

instance : IsAdicComplete (maximalIdeal W) W := by
  rw [maximalIdeal_W]
  exact_mod_cast WittVector.isAdicCompleteIdealSpanP

instance : HenselianLocalRing W where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian (I := maximalIdeal W) f hf a₀ h₁ (h₂.map _)

def residueEquiv : ResidueField W ≃+* k :=
  (Ideal.quotEquivOfEq (by rw [maximalIdeal_W]; rfl)).trans (WittVector.quotientPEquiv (p := 2))

instance : IsAlgClosed (ResidueField W) := IsAlgClosed.of_ringEquiv _ _ residueEquiv.symm

example : IsSepClosed (ResidueField W) := inferInstance

abbrev L : Type := AlgebraicClosure (FractionRing W)

instance : Algebra.IsAlgebraic W (FractionRing W) :=
  IsLocalization.isAlgebraic _ (nonZeroDivisors W)

instance : Algebra.IsAlgebraic W L := Algebra.IsAlgebraic.trans W (FractionRing W) L

theorem injective_algebraMap_L : Function.Injective (algebraMap W L) := by
  rw [IsScalarTower.algebraMap_eq W (FractionRing W) L]
  exact (algebraMap (FractionRing W) L).injective.comp (IsFractionRing.injective W _)

theorem three_ne_zero_residueField : ((3 : ℕ) : ResidueField W) ≠ 0 := by
  intro h
  have h' := congrArg residueEquiv h
  rw [map_natCast, map_zero] at h'
  have : ((3 : ℕ) : k) = 1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add, CharP.cast_eq_zero, zero_add, Nat.cast_one]
  exact one_ne_zero (this ▸ h')

def tameTraitExtension : TameTraitExtension 3 where
  R := .of W
  L := L
  injective := injective_algebraMap_L
  isAlgebraic := inferInstance
  prime := Nat.prime_three
  ne_zero := three_ne_zero_residueField
  ϖ := 2
  irreducible := by exact_mod_cast WittVector.irreducible 2
  exists_pow_eq n := IsAlgClosed.exists_pow_nat_eq _ (pow_pos (by norm_num) n)
  isSeparable := by
    let _ : FaithfulSMul W L :=
      (faithfulSMul_iff_algebraMap_injective W L).mpr injective_algebraMap_L
    let _ := FractionRing.liftAlgebra W L
    have : Algebra.IsAlgebraic (FractionRing W) L :=
      Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective W (FractionRing W))
    have two_ne_zero_W : (2 : W) ≠ 0 :=
      (show Irreducible (2 : W) by exact_mod_cast WittVector.irreducible 2).ne_zero
    have : CharZero W := charZero_of_inj_zero fun n hn => by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        have h2 : (2 : ℕ) ∣ n := by
          have h := congrArg (fun x => residueEquiv (IsLocalRing.residue W x)) hn
          simp only [map_natCast, map_zero] at h
          exact (CharP.cast_eq_zero_iff k 2 n).mp h
        obtain ⟨m, rfl⟩ := h2
        have hm : (m : W) = 0 := by
          rw [Nat.cast_mul] at hn
          exact (mul_eq_zero.mp hn).resolve_left (by exact_mod_cast two_ne_zero_W)
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h]
        · exact absurd (ih m (by omega) hm) (by omega)
    have := IsFractionRing.charZero W
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField

abbrev Coeff : Type 1 := HomotopyCategory (ModuleCat.{0} (ZMod 3)) (ComplexShape.up ℤ)

open Classical in
def idOrZero (p : Prop) : Coeff ⥤ Coeff := if p then 𝟭 Coeff else (Functor.const Coeff).obj 0

def zeroAdjunction : (Functor.const Coeff).obj (0 : Coeff) ⊣ (Functor.const Coeff).obj 0 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun _ => 0
          invFun := fun _ => 0
          left_inv := fun _ => isZero_zero _ |>.eq_of_src _ _
          right_inv := fun _ => isZero_zero _ |>.eq_of_tgt _ _ }
      homEquiv_naturality_left_symm := fun _ _ => isZero_zero _ |>.eq_of_src _ _
      homEquiv_naturality_right := fun _ _ => isZero_zero _ |>.eq_of_tgt _ _ }

def idOrZeroAdjunction (p : Prop) : idOrZero p ⊣ idOrZero p := by
  unfold idOrZero
  split
  · exact Adjunction.id
  · exact zeroAdjunction

theorem idOrZero_pos {p : Prop} (h : p) (K : Coeff) : (idOrZero p).obj K = K := by
  classical
  simp [idOrZero, h]

theorem isZero_idOrZero_neg {p : Prop} (h : ¬ p) (K : Coeff) : IsZero ((idOrZero p).obj K) := by
  classical
  simp only [idOrZero, h, if_false]
  exact isZero_zero _

theorem isZero_idOrZero {p : Prop} {K : Coeff} (hK : IsZero K) : IsZero ((idOrZero p).obj K) := by
  by_cases h : p
  · rw [idOrZero_pos h]; exact hK
  · exact isZero_idOrZero_neg h K

def idOrZeroCompIso {p q r : Prop} (h : r ↔ q ∧ p) : idOrZero r ≅ idOrZero q ⋙ idOrZero p := by
  classical
  by_cases hr : r
  · exact eqToIso (by
      simp only [idOrZero, if_pos hr, if_pos (h.mp hr).1, if_pos (h.mp hr).2]; rfl)
  · have hz (K : Coeff) : IsZero ((idOrZero q ⋙ idOrZero p).obj K) := by
      by_cases hq : q
      · exact isZero_idOrZero_neg (fun hp => hr (h.mpr ⟨hq, hp⟩)) _
      · exact isZero_idOrZero (isZero_idOrZero_neg hq K)
    exact NatIso.ofComponents (fun K => (isZero_idOrZero_neg hr K).iso (hz K))
      fun _ => (isZero_idOrZero_neg hr _).eq_of_src _ _

abbrev pointFormalism : PullPushFormalism.{1, 0, 0} where
  D _ := Coeff
  pull {X Y} _ := idOrZero (Nonempty Y → Nonempty X)
  push {X Y} _ := idOrZero (Nonempty Y → Nonempty X)
  adj {X Y} _ := idOrZeroAdjunction (Nonempty Y → Nonempty X)
  pullId _ := eqToIso (by simp [idOrZero])
  pullComp f g := idOrZeroCompIso ⟨fun h => ⟨fun hZ => (h hZ).map f, fun hY => h (hY.map g)⟩,
    fun h hZ => h.2 (h.1 hZ)⟩

def specialization : StrictSpecialization (Spec (.of W)) where
  A := .of W
  toBase := 𝟙 _
  Ω := L
  generic := algebraMap W L

theorem ker_generic_ne_maximalIdeal :
    RingHom.ker specialization.generic ≠ maximalIdeal specialization.A := by
  change RingHom.ker (algebraMap W L) ≠ maximalIdeal W
  rw [(RingHom.injective_iff_ker_eq_bot _).mp injective_algebraMap_L, ne_comm, ne_eq,
    ← IsLocalRing.isField_iff_maximalIdeal_eq]
  exact IsDiscreteValuationRing.not_isField W

abbrev closedPoint := specialization.special

theorem snd_apply_eq (y : ↥(pullback closedPoint specialization.toBase)) :
    pullback.snd closedPoint specialization.toBase y =
      closedPoint (pullback.fst closedPoint specialization.toBase y) := by
  have h : pullback.fst closedPoint specialization.toBase ≫ closedPoint =
      pullback.snd closedPoint specialization.toBase :=
    pullback.condition.trans (Category.comp_id _)
  rw [← h, Scheme.Hom.comp_apply]

theorem isEmpty_genericFiber :
    IsEmpty ↥(pullback (pullback.snd closedPoint specialization.toBase) specialization.point) := by
  refine ⟨fun w => ker_generic_ne_maximalIdeal ?_⟩
  have c₁ : (pullback.fst _ specialization.point ≫
      pullback.snd closedPoint specialization.toBase) w =
      (pullback.snd _ specialization.point ≫ specialization.point) w := by
    rw [pullback.condition]
  have c₂ := snd_apply_eq (pullback.fst _ specialization.point w)
  simp only [Scheme.Hom.comp_apply] at c₁
  rw [c₁] at c₂
  have e := congrArg (fun p : PrimeSpectrum W => p.asIdeal) c₂
  simp only [StrictSpecialization.point_asIdeal, StrictSpecialization.special_asIdeal] at e
  exact e

theorem nonempty_baseChange : Nonempty ↥(pullback closedPoint specialization.toBase) := by
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum (ResidueField W)) := inferInstance
  obtain ⟨z, -⟩ := Pullback.exists_preimage_pullback (f := closedPoint)
    (g := specialization.toBase) x (closedPoint x) rfl
  exact ⟨z⟩

theorem nonempty_specialFiber :
    Nonempty ↥(pullback (pullback.snd closedPoint specialization.toBase)
      specialization.special) := by
  obtain ⟨z⟩ := nonempty_baseChange
  obtain ⟨w, -⟩ := Pullback.exists_preimage_pullback
    (f := pullback.snd closedPoint specialization.toBase) (g := specialization.special) z
    (pullback.fst closedPoint specialization.toBase z) (snd_apply_eq z)
  exact ⟨w⟩

def vanishingCycles :
    PullPushFormalism.VanishingCycles pointFormalism closedPoint specialization where
  functor := pointFormalism.pull (pullback.fst closedPoint specialization.toBase) ⋙
    pointFormalism.pull (pullback.fst (pullback.snd closedPoint specialization.toBase)
      specialization.special) ⋙ shiftFunctor Coeff (1 : ℤ)
  can := 0
  δ := 𝟙 _
  distinguished K := by
    rw [Triangle.distinguished_iff_of_isZero₂]
    · change IsIso (𝟙 _); infer_instance
    · exact isZero_idOrZero (isZero_idOrZero_neg
      (fun h => isEmpty_genericFiber.false (h nonempty_baseChange).some) _)

theorem nonempty_vanishingCycles :
    Nonempty (PullPushFormalism.VanishingCycles pointFormalism closedPoint specialization) :=
  ⟨vanishingCycles⟩

def unitComplex : Coeff :=
  (HomotopyCategory.quotient _ _).obj
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of (ZMod 3) (ZMod 3)))

theorem not_isZero_unitComplex : ¬ IsZero unitComplex := by
  intro h
  have h₁ := (HomotopyCategory.homologyFunctor _ (ComplexShape.up ℤ) 0).map_isZero h
  have h₂ := (h₁.of_iso ((HomotopyCategory.homologyFunctorFactors _ _ 0).app _).symm).of_iso
    (HomologicalComplex.singleObjHomologySelfIso _ _ _).symm
  have := ModuleCat.isZero_iff_subsingleton.mp h₂
  exact zero_ne_one (Subsingleton.elim (0 : ZMod 3) 1)

theorem not_isZero_vanishingCycles_unitComplex :
    ¬ IsZero (vanishingCycles.functor.obj unitComplex) := by
  intro h
  change IsZero ((shiftFunctor Coeff (1 : ℤ)).obj ((idOrZero _).obj ((idOrZero _).obj
    unitComplex))) at h
  rw [idOrZero_pos fun _ => nonempty_baseChange, idOrZero_pos fun _ => nonempty_specialFiber] at h
  exact not_isZero_unitComplex (((shiftFunctor Coeff (-1 : ℤ)).map_isZero h).of_iso
    ((shiftFunctorCompIsoId Coeff (1 : ℤ) (-1) (by norm_num)).app _).symm)

theorem not_isUniversallyLocallyAcyclic :
    ¬ pointFormalism.IsUniversallyLocallyAcyclic closedPoint unitComplex := fun h =>
  not_isZero_vanishingCycles_unitComplex
    ((vanishingCycles.isZero_iff _ unitComplex).mpr (h specialization))

theorem nonempty_tameTraitExtension : Nonempty (TameTraitExtension.{0} 3) :=
  ⟨tameTraitExtension⟩

end WittTrait

namespace StrictHenselSpecialization

theorem isStrictHenselization_id (A : CommRingCat.{u}) [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] (B : CommRingCat.{u}) [HenselianLocalRing B]
    [IsSepClosed (ResidueField B)] (g : Spec B ⟶ Spec A)
    (e : Spec (.of (ResidueField B)) ⟶ Spec (.of (ResidueField A)))
    (hg : Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)) ≫ g =
      e ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ 𝟙 _) :
    ∃! h : Spec B ⟶ Spec A, h ≫ 𝟙 _ = g ∧
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)) ≫ h =
        e ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) := by
  refine ⟨g, ⟨Category.comp_id g, by rw [hg, Category.comp_id]⟩, fun h hh => ?_⟩
  rw [← hh.1, Category.comp_id]

theorem eq_id_of_comp_toBase : ∀ (S : Scheme.{0}) (sp : StrictHenselSpecialization S)
    (φ : sp.A ⟶ sp.A), Spec.map φ ≫ sp.toBase = sp.toBase →
      sp.special ≫ Spec.map φ = sp.special → φ = 𝟙 sp.A := by
  intro S sp φ h₁ h₂
  obtain ⟨h, -, hu⟩ := sp.isStrictHenselization sp.A sp.toBase (𝟙 _) (Category.id_comp _).symm
  have e₁ := hu (Spec.map φ) ⟨h₁, by rw [Category.id_comp]; exact h₂⟩
  have e₂ := hu (𝟙 _) ⟨Category.id_comp _, (Category.comp_id _).trans (Category.id_comp _).symm⟩
  exact Spec.map_inj.mp (by rw [Spec.map_id, e₁, ← e₂])

def wittTrait : StrictHenselSpecialization (Spec (.of WittTrait.W)) where
  toStrictSpecialization := WittTrait.specialization
  isStrictHenselization B _ _ g e hg := isStrictHenselization_id (.of WittTrait.W) B g e hg

theorem wittTrait_ker_generic_ne_maximalIdeal :
    RingHom.ker wittTrait.generic ≠ maximalIdeal wittTrait.A :=
  WittTrait.ker_generic_ne_maximalIdeal

end StrictHenselSpecialization

namespace PullPushFormalism

variable {X S : Scheme.{u}}

theorem trait_nearbyCyclesAt (F : PullPushFormalism.{w, v, u}) {X : Scheme.{u}}
    (A : CommRingCat.{u}) [HenselianLocalRing A] [IsSepClosed (ResidueField A)] [IsDomain A]
    [IsDiscreteValuationRing A] (Ω : Type u) [Field Ω] [IsSepClosed Ω] (g : A →+* Ω)
    (hg : Function.Injective g) (f : X ⟶ Spec A) :
    let sp : StrictHenselSpecialization (Spec A) :=
      { A := A, toBase := 𝟙 _, Ω := Ω, generic := g,
        isStrictHenselization := fun B _ _ g' e h =>
          StrictHenselSpecialization.isStrictHenselization_id A B g' e h }
    ∃ e : pullback (pullback.snd f sp.toBase) sp.special ≅ pullback f sp.special,
      Nonempty (F.nearbyCyclesAt f sp ≅
        F.pull (pullback.fst f sp.point) ⋙ F.push (pullback.fst f sp.point) ⋙
          F.pull (pullback.fst f sp.special) ⋙ F.pull e.hom) :=
  F.trait_nearbyCycles A Ω g hg f

theorem discrete_isIso_specializationMapAt_trivial (A : CommRingCat.{u}) [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] (f : X ⟶ Spec A) (K : Set X) :
    IsIso ((discrete.specializationMapAt f
      { A := A, toBase := 𝟙 _, Ω := ResidueField A, generic := IsLocalRing.residue A,
        isStrictHenselization := fun B _ _ g' e h =>
          StrictHenselSpecialization.isStrictHenselization_id A B g' e h }).app K) :=
  discrete_isIso_specializationMap_trivial f A (𝟙 _) K

theorem exists_vanishingCyclesAt_not_isZero :
    ∃ V : WittTrait.pointFormalism.VanishingCyclesAt WittTrait.closedPoint
      StrictHenselSpecialization.wittTrait, ¬ IsZero (V.functor.obj WittTrait.unitComplex) :=
  ⟨WittTrait.vanishingCycles, WittTrait.not_isZero_vanishingCycles_unitComplex⟩

end PullPushFormalism

open Polynomial in
theorem TameTraitExtension.sq_ne_of_charP_two : ∀ (E : TameTraitExtension.{0} 3) (x : E.L),
    CharP E.L 2 → x ^ 2 ≠ algebraMap E.R E.L E.ϖ := by
  intro E x hc hx
  let _ : FaithfulSMul E.R E.L := (faithfulSMul_iff_algebraMap_injective E.R E.L).mpr E.injective
  let _ := FractionRing.liftAlgebra E.R E.L
  have hsep : Algebra.IsSeparable (FractionRing E.R) E.L := E.isSeparable
  have hK : CharP (FractionRing E.R) 2 :=
    (algebraMap (FractionRing E.R) E.L).charP (algebraMap (FractionRing E.R) E.L).injective 2
  set c : FractionRing E.R := algebraMap E.R (FractionRing E.R) E.ϖ with hc_def
  have hxc : x ^ 2 = algebraMap (FractionRing E.R) E.L c := by
    rw [hx, hc_def, ← IsScalarTower.algebraMap_apply]
  have hroot : aeval x (X ^ 2 - C c) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hxc, sub_self]
  have hq : (X ^ 2 - C c : (FractionRing E.R)[X]).Monic := monic_X_pow_sub_C c two_ne_zero
  have hqdeg : (X ^ 2 - C c : (FractionRing E.R)[X]).natDegree = 2 := natDegree_X_pow_sub_C
  have hint : _root_.IsIntegral (FractionRing E.R) x := ⟨_, hq, hroot⟩
  have hdvd := minpoly.dvd (FractionRing E.R) x hroot
  have hle : (minpoly (FractionRing E.R) x).natDegree ≤ 2 :=
    hqdeg ▸ natDegree_le_of_dvd hdvd hq.ne_zero
  have hpos := minpoly.natDegree_pos hint
  rcases (by omega : (minpoly (FractionRing E.R) x).natDegree = 1 ∨
      (minpoly (FractionRing E.R) x).natDegree = 2) with h1 | h2
  · obtain ⟨y, hy⟩ := (minpoly.natDegree_eq_one_iff).mp h1
    have hy2 : y ^ 2 = c := (algebraMap (FractionRing E.R) E.L).injective (by
      rw [map_pow, hy, hxc])
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := E.R) y
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hab : a ^ 2 = E.ϖ * b ^ 2 := IsFractionRing.injective E.R (FractionRing E.R) (by
      have hbK : algebraMap E.R (FractionRing E.R) b ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hbK)] at hy2
      rw [map_pow, map_mul, map_pow, hy2])
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, eq_comm, mul_eq_zero] at hab
      exact hab.elim E.irreducible.ne_zero (pow_ne_zero 2 hb0)
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 E.irreducible
    obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 E.irreducible
    have := IsDiscreteValuationRing.unit_mul_pow_congr_pow E.irreducible E.irreducible
      (u ^ 2) (v ^ 2) (2 * m) (2 * n + 1) (by
        have hu2 : (u : E.R) ^ 2 * E.ϖ ^ (2 * m) = a ^ 2 := by rw [hu]; ring
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu2, hab, hv]
        ring)
    omega
  · have heq : X ^ 2 - C c = minpoly (FractionRing E.R) x :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq hdvd (by rw [hqdeg, h2])
    have hs := (Algebra.IsSeparable.isSeparable (FractionRing E.R) x)
    rw [IsSeparable, ← heq] at hs
    have hder : derivative (X ^ 2 - C c : (FractionRing E.R)[X]) = 0 := by
      rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow,
        CharP.cast_eq_zero (FractionRing E.R) 2, C_0, zero_mul]
    rw [Separable, hder] at hs
    have hu := isCoprime_zero_right.mp hs
    have := natDegree_eq_zero_of_isUnit hu
    omega

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

namespace PullPushFormalism

abbrev constantPUnit : PullPushFormalism.{0, 0, 0} := constant (Discrete PUnit)

theorem discrete_identification {X Y : Scheme.{u}} (f : X ⟶ Y) (K : Set Y) (M : Set X) :
    (discrete.pull f).obj K = ⇑f ⁻¹' K ∧ (discrete.push f).obj M = Set.kernImage (⇑f) M :=
  ⟨rfl, rfl⟩

theorem discrete_separation :
    (∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (K : constantPUnit.D Y),
      IsIso ((constantPUnit.adj f).unit.app K)) ∧
    ¬ IsIso ((discrete.adj (emptyTo (Spec (.of ℤ)))).unit.app (∅ : Set (Spec (.of ℤ)))) :=
  ⟨fun _ _ => ⟨⟨𝟙 _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩, discrete_not_isIso_unit⟩

end PullPushFormalism

namespace WittTrait

open PullPushFormalism

def trivialSp : StrictSpecialization (Spec (.of W)) :=
  StrictSpecialization.trivial (.of W) (𝟙 _)

theorem specialization_identification (x : Spec (.of specialization.Ω)) :
    specialization.A = .of W ∧ specialization.toBase = 𝟙 _ ∧
      (specialization.point x : PrimeSpectrum specialization.A).asIdeal = ⊥ := by
  refine ⟨rfl, rfl, ?_⟩
  rw [StrictSpecialization.point_asIdeal]
  exact (RingHom.injective_iff_ker_eq_bot _).mp injective_algebraMap_L

theorem specialization_nearbyCycles (F : PullPushFormalism.{w, v, 0}) {X : Scheme.{0}}
    (f : X ⟶ Spec (.of W)) :
    ∃ e : pullback (pullback.snd f specialization.toBase) specialization.special ≅
        pullback f specialization.special,
      Nonempty (F.nearbyCycles f specialization ≅
        F.pull (pullback.fst f specialization.point) ⋙ F.push (pullback.fst f specialization.point)
          ⋙ F.pull (pullback.fst f specialization.special) ⋙ F.pull e.hom) :=
  F.trait_nearbyCycles (.of W) L (algebraMap W L) injective_algebraMap_L f

theorem specialization_separation :
    RingHom.ker specialization.generic ≠ maximalIdeal specialization.A ∧
      RingHom.ker trivialSp.generic = maximalIdeal trivialSp.A :=
  ⟨ker_generic_ne_maximalIdeal, IsLocalRing.ker_residue⟩

theorem specialization_not_isIso :
    ¬ IsIso ((pointFormalism.specializationMap closedPoint specialization).app unitComplex) :=
  fun h => not_isZero_vanishingCycles_unitComplex ((vanishingCycles.isZero_iff _ _).mpr h)

def zeroVanishingCycles :
    PullPushFormalism.VanishingCycles (constant.{1, 0, 0} Coeff) closedPoint specialization :=
  constantVanishingCycles Coeff closedPoint specialization

theorem vanishingCycles_identification (K : Coeff) :
    vanishingCycles.functor.obj K = (shiftFunctor Coeff (1 : ℤ)).obj K := by
  change (shiftFunctor Coeff (1 : ℤ)).obj ((idOrZero _).obj ((idOrZero _).obj K)) = _
  rw [idOrZero_pos fun _ => nonempty_baseChange, idOrZero_pos fun _ => nonempty_specialFiber]

theorem vanishingCycles_isZero_iff (K : Coeff) :
    IsZero (vanishingCycles.functor.obj K) ↔
      IsIso ((pointFormalism.specializationMap closedPoint specialization).app K) :=
  vanishingCycles.isZero_iff _ K

theorem vanishingCycles_separation :
    ¬ IsZero (vanishingCycles.functor.obj unitComplex) ∧
      IsZero (zeroVanishingCycles.functor.obj unitComplex) :=
  ⟨not_isZero_vanishingCycles_unitComplex, isZero_zero _⟩

abbrev towerField : IntermediateField (FractionRing W) L :=
  TameKummerTower.tower W (by norm_num : 0 < 3) (2 : W)

theorem irreducible_two : Irreducible (2 : W) := by exact_mod_cast WittVector.irreducible 2

theorem charZero_W : CharZero W := charZero_of_inj_zero fun n hn => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h2 : (2 : ℕ) ∣ n := by
      have h := congrArg (fun x => residueEquiv (IsLocalRing.residue W x)) hn
      simp only [map_natCast, map_zero] at h
      exact (CharP.cast_eq_zero_iff k 2 n).mp h
    obtain ⟨m, rfl⟩ := h2
    have hm : (m : W) = 0 := by
      rw [Nat.cast_mul] at hn
      exact (mul_eq_zero.mp hn).resolve_left (by exact_mod_cast irreducible_two.ne_zero)
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h]
    · exact absurd (ih m (by omega) hm) (by omega)

def kummerTower : TameTraitExtension 3 where
  R := .of W
  L := towerField
  injective _ _ h := injective_algebraMap_L (congrArg Subtype.val h)
  isAlgebraic := Algebra.IsAlgebraic.trans W (FractionRing W) towerField
  isSeparable := by
    have : Algebra.IsAlgebraic W towerField :=
      Algebra.IsAlgebraic.trans W (FractionRing W) towerField
    let _ : FaithfulSMul W towerField := (faithfulSMul_iff_algebraMap_injective W towerField).mpr
      fun _ _ h => injective_algebraMap_L (congrArg Subtype.val h)
    let _ := FractionRing.liftAlgebra W towerField
    have : Algebra.IsAlgebraic (FractionRing W) towerField :=
      Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective W (FractionRing W))
    have := charZero_W
    have := IsFractionRing.charZero W
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  prime := Nat.prime_three
  ne_zero := three_ne_zero_residueField
  ϖ := 2
  irreducible := irreducible_two
  exists_pow_eq n := ⟨⟨_, TameKummerTower.rootSeq_mem_tower W _ _ n⟩,
    Subtype.ext (TameKummerTower.rootSeq_pow W _ _ n)⟩

theorem kummerTower_identification (n : ℕ) :
    kummerTower.L = towerField ∧
      TameKummerTower.rootSeq W (by norm_num : 0 < 3) (2 : W) n ∈ towerField ∧
      TameKummerTower.rootSeq W (by norm_num : 0 < 3) (2 : W) n ^ 3 ^ n = algebraMap W L 2 :=
  ⟨rfl, TameKummerTower.rootSeq_mem_tower W _ _ n, TameKummerTower.rootSeq_pow W _ _ n⟩

theorem kummerTower_ramified (n : ℕ) :
    ((∃ x : kummerTower.L, x ^ 3 = algebraMap kummerTower.R kummerTower.L kummerTower.ϖ) ∧
      ¬ ∃ r : kummerTower.R, r ^ 3 = kummerTower.ϖ) ∧
    ∃ x ∈ integralClosure kummerTower.R kummerTower.L,
      x ^ 3 ^ n = algebraMap kummerTower.R kummerTower.L kummerTower.ϖ :=
  ⟨kummerTower.exists_root_not_mem, kummerTower.exists_pow_eq_mem_integralClosure n⟩

theorem kummerTower_separation :
    (∃ y : tameTraitExtension.L,
      y ^ 2 = algebraMap tameTraitExtension.R tameTraitExtension.L tameTraitExtension.ϖ) ∧
    ¬ ∃ y : kummerTower.L, y ^ 2 = algebraMap kummerTower.R kummerTower.L kummerTower.ϖ :=
  ⟨IsAlgClosed.exists_pow_nat_eq (k := L) _ (by norm_num), fun ⟨y, hy⟩ =>
    TameKummerTower.sq_not_mem_tower _ irreducible_two Nat.prime_three (by norm_num) y.1
      (congrArg Subtype.val hy) y.2⟩

open IntermediateField in
theorem kummerTower_finrank (x : kummerTower.L) :
    ∃ m, Module.finrank (FractionRing W)
      (FractionRing W)⟮((show towerField from x) : L)⟯ = 3 ^ m := by
  obtain ⟨n, hn⟩ := TameKummerTower.exists_mem_adjoin W _ _ (show towerField from x).2
  have hdvd := IntermediateField.finrank_dvd_of_le_right
    (IntermediateField.adjoin_simple_le_iff.mpr hn)
  rw [TameKummerTower.finrank_adjoin _ irreducible_two Nat.prime_three (by norm_num)] at hdvd
  exact (Nat.dvd_prime_pow Nat.prime_three).mp hdvd |>.imp fun _ h => h.2

def dbl : Coeff ⥤ Coeff where
  obj K := K ⊞ K
  map f := biprod.map f f
  map_id _ := by
    ext <;> simp only [biprod.inl_map, biprod.inr_map, Category.id_comp, Category.comp_id,
    BinaryBicone.inl_fst, BinaryBicone.inl_snd, BinaryBicone.inr_fst, BinaryBicone.inr_snd]
  map_comp _ _ := by
    ext <;> simp only [biprod.inl_map, biprod.inr_map, biprod.inl_map_assoc, biprod.inr_map_assoc,
    Category.comp_id, Category.assoc, BinaryBicone.inl_fst, BinaryBicone.inl_snd,
    BinaryBicone.inr_fst, BinaryBicone.inr_snd, comp_zero]

def dblAdj : dbl ⊣ dbl :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K M =>
        { toFun := fun (φ : K ⊞ K ⟶ M) => biprod.lift (biprod.inl ≫ φ) (biprod.inr ≫ φ)
          invFun := fun (ψ : K ⟶ M ⊞ M) => biprod.desc (ψ ≫ biprod.fst) (ψ ≫ biprod.snd)
          left_inv := fun _ => biprod.hom_ext' _ _ (by simp only [biprod.lift_fst, biprod.inl_desc])
            (by simp only [biprod.lift_snd, biprod.inr_desc])
          right_inv := fun _ => biprod.hom_ext _ _ (by simp only [biprod.inl_desc, biprod.lift_fst])
            (by simp only [biprod.inr_desc, biprod.lift_snd]) }
      homEquiv_naturality_left_symm := fun f g => by
        change biprod.desc ((f ≫ g) ≫ biprod.fst) ((f ≫ g) ≫ biprod.snd) =
          biprod.map f f ≫ biprod.desc (g ≫ biprod.fst) (g ≫ biprod.snd)
        ext <;> simp only [biprod.inl_desc, biprod.inr_desc, biprod.inl_map_assoc,
          biprod.inr_map_assoc] <;> exact Category.assoc _ _ _
      homEquiv_naturality_right := fun f g => by
        change biprod.lift (biprod.inl ≫ f ≫ g) (biprod.inr ≫ f ≫ g) =
          biprod.lift (biprod.inl ≫ f) (biprod.inr ≫ f) ≫ biprod.map g g
        ext <;> simp only [biprod.lift_fst, biprod.lift_snd, Category.assoc, biprod.map_fst,
          biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc] <;>
          exact (Category.assoc _ _ _).symm }

def iteF (p : Prop) [Decidable p] (A : Coeff ⥤ Coeff) : Coeff ⥤ Coeff :=
  if p then A else 𝟭 Coeff

def iteAdj (p : Prop) [d : Decidable p] {A B : Coeff ⥤ Coeff} (adj : A ⊣ B) :
    iteF p A ⊣ iteF p B :=
  match d with
  | isTrue _ => adj
  | isFalse _ => Adjunction.id

def iteFIsoId {p : Prop} [d : Decidable p] (h : ¬ p) (A : Coeff ⥤ Coeff) : iteF p A ≅ 𝟭 Coeff :=
  match d with
  | isTrue hp => absurd hp h
  | isFalse _ => Iso.refl _

def iteCompIso {p q r : Prop} [dp : Decidable p] [dq : Decidable q] [dr : Decidable r]
    (A : Coeff ⥤ Coeff) (h : r ↔ q ∨ p) (h' : ¬ (q ∧ p)) : iteF r A ≅ iteF q A ⋙ iteF p A :=
  match dr, dq, dp with
  | isTrue _, isTrue hq, isTrue hp => absurd ⟨hq, hp⟩ h'
  | isTrue _, isTrue _, isFalse _ => (Functor.rightUnitor A).symm
  | isTrue _, isFalse _, isTrue _ => (Functor.leftUnitor A).symm
  | isTrue hr, isFalse hq, isFalse hp => absurd (h.mp hr) (by tauto)
  | isFalse hr, isTrue hq, _ => absurd (h.mpr (Or.inl hq)) hr
  | isFalse hr, _, isTrue hp => absurd (h.mpr (Or.inr hp)) hr
  | isFalse _, isFalse _, isFalse _ => (Functor.leftUnitor _).symm

def HasTwoPoint (X : Scheme.{0}) : Prop :=
  ∃ x : X, (2 : ℤ) ∈ (specZIsTerminal.from X x : PrimeSpectrum ℤ).asIdeal

theorem HasTwoPoint.map {X Y : Scheme.{0}} (f : X ⟶ Y) (h : HasTwoPoint X) : HasTwoPoint Y := by
  obtain ⟨x, hx⟩ := h
  refine ⟨f x, ?_⟩
  rwa [← Scheme.Hom.comp_apply, specZIsTerminal.hom_ext (f ≫ _) (specZIsTerminal.from X)]

def Jumps {X Y : Scheme.{0}} (_ : X ⟶ Y) : Prop := ¬ HasTwoPoint X ∧ HasTwoPoint Y

theorem jumps_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Jumps (f ≫ g) ↔ Jumps g ∨ Jumps f) ∧ ¬ (Jumps g ∧ Jumps f) := by
  have hf := HasTwoPoint.map f
  have hg := HasTwoPoint.map g
  unfold Jumps
  tauto

theorem not_jumps_id (X : Scheme.{0}) : ¬ Jumps (𝟙 X) := fun h => h.1 h.2

open Classical in
abbrev jumpFormalism : PullPushFormalism.{1, 0, 0} where
  D _ := Coeff
  pull f := iteF (Jumps f) dbl
  push f := iteF (Jumps f) dbl
  adj f := iteAdj (Jumps f) dblAdj
  pullId X := iteFIsoId (not_jumps_id X) dbl
  pullComp f g := iteCompIso dbl (jumps_comp f g).1 (jumps_comp f g).2

def cpl : Coeff ⥤ Coeff where
  obj K := (K ⊞ K) ⊞ K
  map f := biprod.map (biprod.map f f) f
  map_id _ := by
    ext <;> simp only [biprod.inl_map, biprod.inr_map, biprod.inl_map_assoc, biprod.inr_map_assoc,
    Category.id_comp, Category.comp_id, Category.assoc, BinaryBicone.inl_fst, BinaryBicone.inl_snd,
    BinaryBicone.inr_fst, BinaryBicone.inr_snd, comp_zero, zero_comp]
  map_comp _ _ := by
    ext <;> simp only [biprod.inl_map, biprod.inr_map, biprod.inl_map_assoc, biprod.inr_map_assoc,
    Category.comp_id, Category.assoc, BinaryBicone.inl_fst, BinaryBicone.inl_snd,
    BinaryBicone.inr_fst, BinaryBicone.inr_snd, comp_zero, zero_comp]

def canMap (K : Coeff) : (K ⊞ K) ⊞ (K ⊞ K) ⟶ (K ⊞ K) ⊞ K :=
  biprod.lift (biprod.lift (biprod.fst ≫ biprod.snd) (biprod.snd ≫ biprod.fst))
    (biprod.snd ≫ biprod.snd - biprod.fst ≫ biprod.fst)

def canBase : dbl ⋙ dbl ⟶ cpl where
  app K := canMap K
  naturality X Y f := by
    change biprod.map (biprod.map f f) (biprod.map f f) ≫ canMap Y =
      canMap X ≫ biprod.map (biprod.map f f) f
    ext <;> simp [canMap]

def splitIso (K : Coeff) : (K ⊞ K) ⊞ (K ⊞ K) ≅ K ⊞ ((K ⊞ K) ⊞ K) where
  hom := biprod.lift (biprod.fst ≫ biprod.fst) (canMap K)
  inv := biprod.lift (biprod.lift biprod.fst (biprod.snd ≫ biprod.fst ≫ biprod.fst))
    (biprod.lift (biprod.snd ≫ biprod.fst ≫ biprod.snd) (biprod.snd ≫ biprod.snd + biprod.fst))
  hom_inv_id := by ext <;> simp [canMap]
  inv_hom_id := by ext <;> simp [canMap]

theorem base_distinguished (K : Coeff) :
    Triangle.mk (dblAdj.unit.app K) (canBase.app K) (0 : cpl.obj K ⟶ K⟦(1 : ℤ)⟧) ∈
      distTriang Coeff :=
  isomorphic_distinguished _ (binaryBiproductTriangle_distinguished K (cpl.obj K)) _
    (Triangle.isoMk _ _ (Iso.refl _) (splitIso K) (Iso.refl _)
      (by
        change biprod.lift (biprod.inl ≫ 𝟙 _) (biprod.inr ≫ 𝟙 _) ≫ (splitIso K).hom =
          𝟙 K ≫ (biprod.inl : K ⟶ K ⊞ ((K ⊞ K) ⊞ K))
        ext <;> simp [splitIso, canMap])
      (by
        change canMap K ≫ 𝟙 _ = (splitIso K).hom ≫ (biprod.snd : K ⊞ ((K ⊞ K) ⊞ K) ⟶ _)
        simp [splitIso])
      (by exact zero_comp.trans comp_zero.symm))

def canG (a b c : Prop) [da : Decidable a] [db : Decidable b] [dc : Decidable c]
    (ha : ¬ a) (hb : b) (hc : ¬ c) :
    iteF a dbl ⋙ iteF b dbl ⋙ iteF b dbl ⋙ iteF c dbl ⟶ cpl :=
  match da, db, dc with
  | isFalse _, isTrue _, isFalse _ => canBase
  | isTrue h, _, _ => absurd h ha
  | _, isFalse h, _ => absurd hb h
  | _, _, isTrue h => absurd h hc

theorem distG (a b c : Prop) [da : Decidable a] [db : Decidable b] [dc : Decidable c]
    (ha : ¬ a) (hb : b) (hc : ¬ c) (K : Coeff) :
    Triangle.mk ((iteF c dbl).map ((iteAdj b dblAdj).unit.app ((iteF a dbl).obj K)))
      ((canG a b c ha hb hc).app K)
      (0 : cpl.obj K ⟶ ((iteF a dbl ⋙ iteF c dbl).obj K)⟦(1 : ℤ)⟧) ∈ distTriang Coeff := by
  match da, db, dc with
  | isFalse _, isTrue _, isFalse _ => exact base_distinguished K
  | isTrue h, _, _ => exact absurd h ha
  | _, isFalse h, _ => exact absurd hb h
  | _, _, isTrue h => exact absurd h hc

theorem two_eq_zero_residueField : (2 : ResidueField W) = 0 := by
  apply residueEquiv.injective
  rw [map_ofNat, map_zero]
  have := CharP.cast_eq_zero k 2
  rwa [Nat.cast_ofNat] at this

theorem asIdeal_specZ_from_spec (R : CommRingCat.{0}) (y : Spec R) :
    (specZIsTerminal.from (Spec R) y : PrimeSpectrum ℤ).asIdeal =
      Ideal.comap (Int.castRingHom R) (y : PrimeSpectrum R).asIdeal := by
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from (Spec R))
    (Spec.map (CommRingCat.ofHom (Int.castRingHom R)))]
  rfl

theorem hasTwoPoint_spec (R : CommRingCat.{0}) (y : Spec R)
    (h : (2 : R) ∈ (y : PrimeSpectrum R).asIdeal) : HasTwoPoint (Spec R) :=
  ⟨y, by rw [asIdeal_specZ_from_spec, Ideal.mem_comap, map_ofNat]; exact h⟩

theorem hasTwoPoint_residueField : HasTwoPoint (Spec (.of (ResidueField W))) :=
  hasTwoPoint_spec _ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ResidueField W)) (by
    show (2 : ResidueField W) ∈ (⊥ : Ideal (ResidueField W))
    rw [two_eq_zero_residueField]
    exact Ideal.zero_mem _)

theorem not_hasTwoPoint_L : ¬ HasTwoPoint (Spec (.of L)) := by
  rintro ⟨y, hy⟩
  rw [asIdeal_specZ_from_spec, Ideal.mem_comap,
    Ideal.eq_bot_of_prime _ (h := PrimeSpectrum.isPrime y), Ideal.mem_bot, map_ofNat] at hy
  exact irreducible_two.ne_zero (injective_algebraMap_L (by rwa [map_ofNat, map_zero]))

def baseChangeLift : Spec specialization.A ⟶ pullback (𝟙 (Spec (.of W))) specialization.toBase :=
  pullback.lift (𝟙 _) (𝟙 _) rfl

theorem baseChangeLift_snd :
    baseChangeLift ≫ pullback.snd (𝟙 (Spec (.of W))) specialization.toBase = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem hasTwoPoint_baseChange :
    HasTwoPoint (pullback (𝟙 (Spec (.of W))) specialization.toBase) :=
  (hasTwoPoint_residueField.map specialization.special).map baseChangeLift

theorem hasTwoPoint_specialFiber :
    HasTwoPoint (pullback (pullback.snd (𝟙 (Spec (.of W))) specialization.toBase)
      specialization.special) :=
  hasTwoPoint_residueField.map (pullback.lift (specialization.special ≫ baseChangeLift) (𝟙 _)
    (by rw [Category.assoc, baseChangeLift_snd, Category.comp_id, Category.id_comp]))

theorem not_jumps_baseChange :
    ¬ Jumps (pullback.fst (𝟙 (Spec (.of W))) specialization.toBase) :=
  fun h => h.1 hasTwoPoint_baseChange

theorem jumps_generic :
    Jumps (pullback.fst (pullback.snd (𝟙 (Spec (.of W))) specialization.toBase)
      specialization.point) :=
  ⟨fun h => not_hasTwoPoint_L (h.map (pullback.snd _ specialization.point)),
    hasTwoPoint_baseChange⟩

theorem not_jumps_special :
    ¬ Jumps (pullback.fst (pullback.snd (𝟙 (Spec (.of W))) specialization.toBase)
      specialization.special) :=
  fun h => h.1 hasTwoPoint_specialFiber

open Classical in
def jumpVanishingCycles :
    PullPushFormalism.VanishingCycles jumpFormalism (𝟙 (Spec (.of W))) specialization where
  functor := cpl
  can := canG _ _ _ not_jumps_baseChange jumps_generic not_jumps_special
  δ := 0
  distinguished K := distG _ _ _ not_jumps_baseChange jumps_generic not_jumps_special K

theorem jumpVanishingCycles_identification (K : Coeff) :
    jumpVanishingCycles.functor.obj K = ((K ⊞ K) ⊞ K) ∧
      ¬ Jumps (pullback.fst (𝟙 (Spec (.of W))) specialization.toBase) ∧
      Jumps (pullback.fst (pullback.snd (𝟙 (Spec (.of W))) specialization.toBase)
        specialization.point) ∧
      ¬ Jumps (pullback.fst (pullback.snd (𝟙 (Spec (.of W))) specialization.toBase)
        specialization.special) :=
  ⟨rfl, not_jumps_baseChange, jumps_generic, not_jumps_special⟩

theorem not_isZero_jumpVanishingCycles_unitComplex :
    ¬ IsZero (jumpVanishingCycles.functor.obj unitComplex) := fun h =>
  not_isZero_unitComplex (IsZero.of_mono (biprod.inr : unitComplex ⟶ _) h)

theorem jump_not_isIso_specializationMap :
    ¬ IsIso ((jumpFormalism.specializationMap (𝟙 (Spec (.of W))) specialization).app
      unitComplex) := fun h =>
  not_isZero_jumpVanishingCycles_unitComplex
    ((jumpVanishingCycles.isZero_iff _ unitComplex).mpr h)

theorem jump_not_isZero_nearbyCycles :
    ¬ IsZero ((jumpFormalism.nearbyCycles (𝟙 (Spec (.of W))) specialization).obj
      unitComplex) := by
  intro h
  have : IsIso (jumpVanishingCycles.δ.app unitComplex) :=
    (Triangle.isZero₂_iff_isIso₃ _ (jumpVanishingCycles.distinguished unitComplex)).mp h
  refine not_isZero_jumpVanishingCycles_unitComplex ((IsZero.iff_id_eq_zero _).mpr ?_)
  rw [← IsIso.hom_inv_id (jumpVanishingCycles.δ.app unitComplex)]
  exact zero_comp

theorem jumpVanishingCycles_separation :
    (¬ IsZero ((jumpFormalism.nearbyCycles (𝟙 (Spec (.of W))) specialization).obj
        unitComplex) ∧ ¬ IsZero (jumpVanishingCycles.functor.obj unitComplex)) ∧
      IsZero ((pointFormalism.nearbyCycles closedPoint specialization).obj unitComplex) :=
  ⟨⟨jump_not_isZero_nearbyCycles, not_isZero_jumpVanishingCycles_unitComplex⟩,
    isZero_idOrZero (isZero_idOrZero_neg
      (fun h => isEmpty_genericFiber.false (h nonempty_baseChange).some) _)⟩

end WittTrait

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

namespace TameTraitExtension

variable {ℓ : ℕ} (E : TameTraitExtension.{u} ℓ)

theorem root_not_mem_span : ∃ x : integralClosure E.R E.L,
    x ^ ℓ = algebraMap E.R (integralClosure E.R E.L) E.ϖ ∧
      x ∉ Ideal.span {algebraMap E.R (integralClosure E.R E.L) E.ϖ} := by
  obtain ⟨x, hx⟩ := E.exists_pow_eq 1
  rw [pow_one] at hx
  have hint : x ∈ integralClosure E.R E.L :=
    (mem_integralClosure_iff E.R E.L).mpr ⟨Polynomial.X ^ ℓ - Polynomial.C E.ϖ,
      Polynomial.monic_X_pow_sub_C _ E.prime.ne_zero, by simp [hx]⟩
  have hpow : (⟨x, hint⟩ : integralClosure E.R E.L) ^ ℓ =
      algebraMap E.R (integralClosure E.R E.L) E.ϖ := Subtype.ext (by simpa using hx)
  refine ⟨⟨x, hint⟩, hpow, fun hmem => ?_⟩
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hmem
  set ϖ' := algebraMap E.R (integralClosure E.R E.L) E.ϖ
  have hℓ := E.prime.two_le
  have hϖ0 : ϖ' ≠ 0 := by
    intro h
    have h2 : algebraMap E.R E.L E.ϖ = 0 := congrArg Subtype.val h
    exact E.irreducible.ne_zero (E.injective (by simpa using h2))
  have hunit : IsUnit ϖ' := by
    have h1 : ϖ' * 1 = ϖ' * (y ^ ℓ * ϖ' ^ (ℓ - 1)) := by
      calc ϖ' * 1 = (y * ϖ') ^ ℓ := by rw [mul_one, hy, hpow]
        _ = ϖ' * (y ^ ℓ * ϖ' ^ (ℓ - 1)) := by
          rw [mul_pow, ← mul_assoc, mul_comm ϖ' (y ^ ℓ), mul_assoc, ← pow_succ']
          congr 2; omega
    have h2 := mul_left_cancel₀ hϖ0 h1
    refine isUnit_iff_exists_inv.mpr ⟨y ^ ℓ * ϖ' ^ (ℓ - 2), ?_⟩
    rw [h2]
    calc ϖ' * (y ^ ℓ * ϖ' ^ (ℓ - 2)) = y ^ ℓ * ϖ' ^ (ℓ - 2 + 1) := by ring
      _ = y ^ ℓ * ϖ' ^ (ℓ - 1) := by congr 2; omega
  have hker : RingHom.ker (algebraMap E.R (integralClosure E.R E.L)) ≤ maximalIdeal E.R := by
    intro r hr
    have : algebraMap E.R E.L r = 0 := congrArg Subtype.val hr
    rw [E.injective (this.trans (map_zero _).symm)]
    exact zero_mem _
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (maximalIdeal E.R)
    (⊥ : Ideal (integralClosure E.R E.L)) (by rw [← RingHom.ker_eq_comap_bot]; exact hker)
  have hm : E.ϖ ∈ maximalIdeal E.R := (mem_maximalIdeal _).mpr E.irreducible.not_isUnit
  rw [← hQc] at hm
  exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.mp hm) hunit)

end TameTraitExtension

theorem TameTraitExtension.exists_nilpotent_ne_zero {ℓ : ℕ} (E : TameTraitExtension.{u} ℓ) :
    ∃ x : integralClosure E.R E.L ⧸ Ideal.span {algebraMap E.R (integralClosure E.R E.L) E.ϖ},
      x ≠ 0 ∧ IsNilpotent x := by
  obtain ⟨x, hpow, hx⟩ := E.root_not_mem_span
  refine ⟨Ideal.Quotient.mk _ x, fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mp h), ℓ, ?_⟩
  rw [← map_pow, hpow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem PullPushFormalism.isReduced_generalizedNearbyCycles_id (F : PullPushFormalism.{w, v, u})
    {ℓ : ℕ} (E : TameTraitExtension.{u} ℓ) :
    (fun {C : Type w} [Category.{v} C] {T : Scheme.{u}} (_ : C ⥤ F.D T) => IsReduced T)
      (F.generalizedNearbyCycles E (𝟙 (Spec E.R))) := by
  have : _root_.IsReduced (integralClosure E.R E.L ⧸ Ideal.radical (Ideal.map
      (algebraMap E.R (integralClosure E.R E.L)) (maximalIdeal E.R))) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  exact isReduced_of_isOpenImmersion (pullback.snd _ _)

theorem exists_reduced_psi_fibre :
    ∃ E : TameTraitExtension.{0} 3, ∀ F : PullPushFormalism.{0, 0, 0},
      (fun {C : Type} [Category.{0} C] {T : Scheme.{0}} (_ : C ⥤ F.D T) => IsReduced T)
        (F.generalizedNearbyCycles E (𝟙 (Spec E.R))) :=
  ⟨WittTrait.kummerTower, fun F => PullPushFormalism.isReduced_generalizedNearbyCycles_id F _⟩

namespace PullPushFormalism

local notation "ι[" E "]" => Spec.map (CommRingCat.ofHom (algebraMap (TameTraitExtension.R E)
  (integralClosure (TameTraitExtension.R E) (TameTraitExtension.L E))))
local notation "η[" E "]" => Spec.map (CommRingCat.ofHom (algebraMap
  (integralClosure (TameTraitExtension.R E) (TameTraitExtension.L E)) (TameTraitExtension.L E)))
local notation "σ'[" E "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.radical
  (Ideal.map (algebraMap (TameTraitExtension.R E) (integralClosure (TameTraitExtension.R E)
    (TameTraitExtension.L E))) (IsLocalRing.maximalIdeal (TameTraitExtension.R E))))))

variable {ℓ : ℕ} (E : TameTraitExtension.{u} ℓ) {X : Scheme.{u}} (f : X ⟶ Spec E.R)

theorem discrete_mem_generalizedNearbyCycles_reducedFibre
    (K : Set ↥(pullback (pullback.snd f ι[E]) η[E]))
    (z : ↥(pullback (pullback.snd f ι[E]) σ'[E])) :
    z ∈ (discrete.generalizedNearbyCycles E f).obj K ↔
      ∀ w : ↥(pullback (pullback.snd f ι[E]) η[E]),
        pullback.fst (pullback.snd f ι[E]) η[E] w = pullback.fst (pullback.snd f ι[E]) σ'[E] z →
          w ∈ K :=
  Iff.rfl

end PullPushFormalism

end AlgebraicGeometry.Scheme
