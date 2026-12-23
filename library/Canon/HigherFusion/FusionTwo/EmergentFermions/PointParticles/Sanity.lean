import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric.Sanity
import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.HigherFusion.FusionTwo.PointParticles.Sanity
import Canon.HigherFusion.FusionTwo.Supergroup
import Canon.HigherFusion.BraidedDelooping
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.Bicategory.Presemisimple.ThinZero
import Canon.Lemmas.FurtherTheory.FusionTwo.DeloopingPoints
import Canon.Lemmas.FurtherTheory.FusionTwo.TransparentTannakian
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingRep
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.PointParticles
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule
import Canon.Lemmas.HigherFusion.FusionTwo.RestrictScalars
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwapChoice
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSymmetry
import Canon.Lemmas.FurtherNotions.FusionTwo.GaugeTheory
import Canon.Lemmas.FurtherNotions.ReverseBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EmergentFermions
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.Fermionic
import Canon.TensorCat.SlightlyDegenerate.Sanity
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for point particles of a finite supergroup

Point particles are Tannakian exactly when they are those of some supergroup with `ε = 1`, so
they are then not fermionic; those of some supergroup with `ε ≠ 1` are super-Tannakian.  The delooping of
`Rep(G, ε)` has point particles `Rep(G, ε)`, and for fermion parity alone these are fermionic and
not those of the point.  The zero 2-category has no fermionic point particles, and those it has are
given by no supergroup.

For every braided fusion category `B` there is a fusion 2-category with the point particles `B`. It
has emergent fermions exactly when the Müger centre of `B` is super-Tannakian and not Tannakian. So
every fermionic supergroup gives a fusion 2-category with emergent fermions, and only the transparent
point particles count. Twisted graded 2-vector spaces have no emergent fermions, and neither has a
2-category with fermionic point particles that is not linear.
-/

namespace HigherFusion

open CategoryTheory Bicategory MonoidalCategory TensorProduct

universe w w' v u

/-- For `ε = 1` the signed flip is the flip. -/
theorem superBraiding_one {k : Type w} [Field k] [NeZero (2 : k)] {G : Type w} [Group G]
    (h : (1 : G) ∈ Subgroup.center G) (X Y : FDRep k G) :
    FDRep.superBraiding 1 h X Y = (β_ X Y).hom := by
  have hp : ∀ Z : FDRep k G, FDRep.parity 1 h Z = 𝟙 Z := fun Z =>
    Action.Hom.ext (map_one (Action.ρ Z))
  rw [FDRep.superBraiding, hp, hp, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp,
    add_sub_cancel_right, Preadditive.add_comp, Category.id_comp, ← two_smul k, smul_smul,
    inv_mul_cancel₀ (two_ne_zero (α := k)), one_smul]

variable (k : Type w) [Field k] [NeZero (2 : k)] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] (MB : MonoidalBicategory B)

/-- Point particles of a supergroup with `ε = 1` are Tannakian. -/
theorem hasTannakianPointParticles_of_parity_eq_one {S : FiniteSupergroup.{w}}
    (hS : S.parity = 1) (h : HasPointParticles k MB S) : HasTannakianPointParticles k MB := by
  obtain ⟨θ, e, _, hl, hb⟩ := h
  refine (PointParticlesSanity.iff_isTannakian θ
    (UnitBraiding.endSwapBraided_braiding MB.tensorUnit θ)).2 ⟨S.carrier, S.group, S.finite, ?_⟩
  let _ := UnitBraiding.endSwapBraided MB.tensorUnit θ
  have hb' : ∀ X Y, Functor.LaxMonoidal.μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
      (β_ (e.functor.obj X) (e.functor.obj Y)).hom ≫ Functor.LaxMonoidal.μ e.functor Y X := by
    intro X Y
    have h1 := hb X Y
    have h2 : ∀ (u : S.carrier) (hu : u ∈ Subgroup.center S.carrier) (Z W : FDRep k S.carrier),
        u = 1 → FDRep.superBraiding u hu Z W = (β_ Z W).hom := by
      intro u hu Z W e1
      subst e1
      exact superBraiding_one hu Z W
    rw [h2 _ _ _ _ hS] at h1
    exact h1
  exact ⟨e, { braided := fun X Y => hb' X Y }, hl⟩

/-- Tannakian point particles are those of a supergroup with `ε = 1`. -/
theorem exists_hasPointParticles_of_tannakian (h : HasTannakianPointParticles k MB) :
    ∃ S : FiniteSupergroup.{w}, S.parity = 1 ∧ HasPointParticles k MB S := by
  let _ := UnitBraiding.endSwapBraided MB.tensorUnit MB.twoUnitors.unitorsIso
  obtain ⟨G, _, _, e, he, hl⟩ :=
    (AdditionalLemmas.EndUnit.hasTannakianPointParticles_iff MB.twoUnitors.unitorsIso).1 h
  let S : FiniteSupergroup.{w} :=
    { carrier := G, parity := 1, parity_mem_center := Subgroup.one_mem _,
      parity_mul_self := one_mul 1 }
  refine ⟨S, rfl, MB.twoUnitors.unitorsIso, e, inferInstance, hl, fun X Y => ?_⟩
  rw [superBraiding_one]
  exact Functor.LaxBraided.braided X Y

/-- Point particles of a supergroup braid symmetrically. -/
theorem endSwap_symm_of_hasPointParticles {S : FiniteSupergroup.{w}}
    (h : HasPointParticles k MB S) :
    ∃ θ, ∀ f g : EndMonoidal MB.tensorUnit.unit,
      (MB.tensorUnit.endSwap θ f g).hom ≫ (MB.tensorUnit.endSwap θ g f).hom = 𝟙 _ := by
  obtain ⟨θ, e, _, hl, hb⟩ := h
  have : Fact (S.parity ∈ Subgroup.center S.carrier) := ⟨S.parity_mem_center⟩
  have : Fact (S.parity ^ 2 = 1) := ⟨(pow_two _).trans S.parity_mul_self⟩
  refine ⟨θ, fun f g => e.functor.map_injective ?_⟩
  rw [← cancel_epi (Functor.LaxMonoidal.μ e.functor f g), Functor.map_comp, ← Category.assoc,
    hb f g, Category.assoc, hb g f, ← Category.assoc]
  erw [SymmetricCategory.symmetry (C := FDRep.Super k S.carrier S.parity) (e.functor.obj f)
    (e.functor.obj g)]
  erw [Category.id_comp, e.functor.map_id, Category.comp_id]

/-- They braid symmetrically for every identification of the two unitors, as every one gives the
same braiding. -/
theorem endSwap_symm_forall_of_hasPointParticles {S : FiniteSupergroup.{w}}
    (h : HasPointParticles k MB S)
    (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit)
    (f g : EndMonoidal MB.tensorUnit.unit) :
    (MB.tensorUnit.endSwap θ f g).hom ≫ (MB.tensorUnit.endSwap θ g f).hom = 𝟙 _ := by
  obtain ⟨θ', h'⟩ := endSwap_symm_of_hasPointParticles k MB h
  rw [UnitBraiding.endSwap_eq_endSwap MB.tensorUnit θ' θ f g,
    UnitBraiding.endSwap_eq_endSwap MB.tensorUnit θ' θ g f]
  exact h' f g

/-- The choice of `θ` is harmless: one identification of the unitors exhibits the point particles
exactly when every one does, provided that there is one. -/
theorem hasPointParticles_iff_forall {S : FiniteSupergroup.{w}}
    (θ₀ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit) :
    letI : Preadditive (EndMonoidal MB.tensorUnit.unit) :=
      inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
    letI : Linear k (EndMonoidal MB.tensorUnit.unit) :=
      inferInstanceAs (Linear k (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
    HasPointParticles k MB S ↔
      ∀ θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit,
        ∃ (e : EndMonoidal MB.tensorUnit.unit ≌ FDRep k S.carrier) (_ : e.functor.Monoidal),
          e.functor.Linear k ∧ ∀ X Y : EndMonoidal MB.tensorUnit.unit,
            Functor.LaxMonoidal.μ e.functor X Y ≫
                e.functor.map (MB.tensorUnit.endSwap θ X Y).hom =
              FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj X)
                  (e.functor.obj Y) ≫ Functor.LaxMonoidal.μ e.functor Y X := by
  refine ⟨?_, fun h => ⟨θ₀, h θ₀⟩⟩
  rintro ⟨θ', e, he, hl, hb⟩ θ
  exact ⟨e, he, hl, fun X Y => by
    rw [UnitBraiding.endSwap_eq_endSwap MB.tensorUnit θ' θ X Y]
    exact hb X Y⟩

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- In a braided monoidal 2-category every point particle is transparent: the Müger centre of
`ΩB` is all of `ΩB`, so asking `Rep(G, ε)` of it or of `ΩB` is the same. -/
theorem mugerCenter_eq_top_of_braiding (β : Braiding MB.toTensorAssociator)
    (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit) :
    letI := UnitBraiding.endSwapBraided MB.tensorUnit θ
    TensorCat.mugerCenter (C := EndMonoidal MB.tensorUnit.unit) = ⊤ := by
  let _ := UnitBraiding.endSwapSymmetric MB.tensorUnit β θ
  refine top_le_iff.1 fun X _ => ?_
  intro Y _
  exact SymmetricCategory.symmetry X Y

/-- Point particles of some supergroup with `ε ≠ 1` are super-Tannakian point particles. -/
theorem exists_hasPointParticles_iff_isSuperTannakian :
    (∃ S : FiniteSupergroup.{w}, S.IsFermionic ∧ HasPointParticles k MB S) ↔
      ∃ θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit,
        @IsSuperTannakian k _ (EndMonoidal MB.tensorUnit.unit) _
          (inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit)))
          (inferInstanceAs (Linear k (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))) _
          (UnitBraiding.endSwapBraided MB.tensorUnit θ) := by
  constructor
  · rintro ⟨S, hS, θ, e, he, hl, hb⟩
    exact ⟨θ, S.carrier, S.group, S.finite, S.parity, S.parity_mem_center,
      orderOf_eq_prime ((pow_two _).trans S.parity_mul_self) hS, e, he, hl, hb⟩
  · rintro ⟨θ, G, hG, hF, u, hu, hu2, e, he, hl, hb⟩
    exact ⟨{ carrier := G, parity := u, parity_mem_center := hu,
             parity_mul_self := (pow_two u).symm.trans (hu2 ▸ pow_orderOf_eq_one u) },
      fun (h1 : u = 1) => by simp [h1] at hu2, θ, e, he, hl, hb⟩

/-- The choices in the definition are harmless: one identification of the two unitors exhibits the
point particles as fermionic exactly when every one does. -/
theorem hasFermionicPointParticles_iff_endSwapBraided
    (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit) :
    letI : Preadditive (EndMonoidal MB.tensorUnit.unit) :=
      inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
    letI : Linear k (EndMonoidal MB.tensorUnit.unit) :=
      inferInstanceAs (Linear k (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
    letI := UnitBraiding.endSwapBraided MB.tensorUnit θ
    HasFermionicPointParticles k MB ↔
      IsSuperTannakian k (TensorCat.mugerCenter (EndMonoidal MB.tensorUnit.unit)).FullSubcategory ∧
      ¬ IsTannakian k (TensorCat.mugerCenter (EndMonoidal MB.tensorUnit.unit)).FullSubcategory := by
  constructor
  · rintro ⟨θ', b, hb, h⟩
    obtain rfl := FurtherTheory.eq_endSwapBraided MB.tensorUnit θ' θ b hb
    exact h
  · exact fun h => ⟨θ, UnitBraiding.endSwapBraided MB.tensorUnit θ, fun _ _ => rfl, h⟩

/-- When the point particles braid symmetrically, they are fermionic exactly when they are
`Rep(G, ε)` for some supergroup and are not Tannakian. -/
theorem hasFermionicPointParticles_iff_of_symm
    (θ₀ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit)
    (h : ∀ f g : EndMonoidal MB.tensorUnit.unit,
      (MB.tensorUnit.endSwap θ₀ f g).hom ≫ (MB.tensorUnit.endSwap θ₀ g f).hom = 𝟙 _) :
    HasFermionicPointParticles k MB ↔
      (∃ S : FiniteSupergroup.{w}, HasPointParticles k MB S) ∧
        ¬ HasTannakianPointParticles k MB := by
  let _ : Preadditive (EndMonoidal MB.tensorUnit.unit) :=
    inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
  let _ : Linear k (EndMonoidal MB.tensorUnit.unit) :=
    inferInstanceAs (Linear k (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
  have ht : ∀ X : EndMonoidal MB.tensorUnit.unit,
      letI := UnitBraiding.endSwapBraided MB.tensorUnit θ₀
      TensorCat.mugerCenter _ X := fun X Y _ => h X Y
  have hS : (∃ S : FiniteSupergroup.{w}, HasPointParticles k MB S) ∧
      ¬ HasTannakianPointParticles k MB ↔
        (∃ S : FiniteSupergroup.{w}, S.IsFermionic ∧ HasPointParticles k MB S) ∧
          ¬ HasTannakianPointParticles k MB :=
    and_congr_left fun hn => exists_congr fun S => (and_iff_right_of_imp fun hp h1 =>
      hn (hasTannakianPointParticles_of_parity_eq_one k MB h1 hp)).symm
  rw [hS, exists_hasPointParticles_iff_isSuperTannakian,
    hasFermionicPointParticles_iff_endSwapBraided k MB θ₀]
  let _ := UnitBraiding.endSwapBraided MB.tensorUnit θ₀
  refine and_congr ((FurtherTheory.isSuperTannakian_mugerCenter_iff k ht).trans
    ⟨fun h => ⟨θ₀, h⟩, fun ⟨θ, h⟩ => ?_⟩) (not_congr
      ((FurtherTheory.isTannakian_mugerCenter_iff k ht).trans
        (PointParticlesSanity.iff_isTannakian θ₀
          (UnitBraiding.endSwapBraided_braiding MB.tensorUnit θ₀)).symm))
  rw [FurtherTheory.eq_endSwapBraided MB.tensorUnit θ θ₀
    (UnitBraiding.endSwapBraided MB.tensorUnit θ) fun _ _ => rfl] at h
  exact h

/-- In a braided monoidal 2-category, such as that of a topological order, the point particles are
fermionic exactly when they are `Rep(G, ε)` for some supergroup and are not Tannakian. -/
theorem hasFermionicPointParticles_iff_of_braiding (β : Braiding MB.toTensorAssociator)
    (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit) :
    HasFermionicPointParticles k MB ↔
      (∃ S : FiniteSupergroup.{w}, HasPointParticles k MB S) ∧
        ¬ HasTannakianPointParticles k MB :=
  hasFermionicPointParticles_iff_of_symm k MB θ fun f g =>
    UnitBraiding.endSwap_endSwap MB.tensorUnit β θ f g

/-- Point particles of a supergroup are fermionic exactly when they are not Tannakian. -/
theorem hasFermionicPointParticles_iff_not_tannakian {S : FiniteSupergroup.{w}}
    (h : HasPointParticles k MB S) :
    HasFermionicPointParticles k MB ↔ ¬ HasTannakianPointParticles k MB := by
  obtain ⟨θ, hθ⟩ := endSwap_symm_of_hasPointParticles k MB h
  exact (hasFermionicPointParticles_iff_of_symm k MB θ hθ).trans (and_iff_right ⟨S, h⟩)

/-- Point particles of a supergroup with `ε = 1` are not fermionic. -/
theorem not_hasFermionicPointParticles_of_parity_eq_one {S : FiniteSupergroup.{w}}
    (hS : ¬ S.IsFermionic) (h : HasPointParticles k MB S) : ¬ HasFermionicPointParticles k MB :=
  fun hf => (hasFermionicPointParticles_iff_not_tannakian k MB h).1 hf
    (hasTannakianPointParticles_of_parity_eq_one k MB (not_not.1 hS) h)

/-- Tannakian point particles are not fermionic. -/
theorem not_hasFermionicPointParticles_of_tannakian (h : HasTannakianPointParticles k MB) :
    ¬ HasFermionicPointParticles k MB := by
  obtain ⟨S, hS, hp⟩ := exists_hasPointParticles_of_tannakian k MB h
  exact not_hasFermionicPointParticles_of_parity_eq_one k MB (not_not.2 hS) hp

/-- Point particles of a supergroup that are not fermionic are those of one with `ε = 1`. -/
theorem not_hasFermionicPointParticles_iff {T : FiniteSupergroup.{w}}
    (hT : HasPointParticles k MB T) :
    ¬ HasFermionicPointParticles k MB ↔
      ∃ S : FiniteSupergroup.{w}, ¬ S.IsFermionic ∧ HasPointParticles k MB S := by
  refine ⟨fun h => ?_, fun ⟨_, hS, h⟩ => not_hasFermionicPointParticles_of_parity_eq_one k MB hS h⟩
  obtain ⟨S, hS, h'⟩ := exists_hasPointParticles_of_tannakian k MB
    (not_not.1 (mt (hasFermionicPointParticles_iff_not_tannakian k MB hT).2 h))
  exact ⟨S, not_not.2 hS, h'⟩

/-- The sign representation of `{1, -1}`. -/
noncomputable def signRep : FDRep ℂ FiniteSupergroup.fermionParity.carrier :=
  FDRep.of (V := ℂ)
    ({ toFun := fun u : ℤˣ => (((u : ℤ) : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ)
       map_one' := by simp [Module.End.one_eq_id]
       map_mul' := fun a b => by
         ext
         simp [mul_comm] } : ℤˣ →* (ℂ →ₗ[ℂ] ℂ))

/-- On the sign representation `ε` is `-1`. -/
theorem parity_signRep :
    FDRep.parity FiniteSupergroup.fermionParity.parity
      FiniteSupergroup.fermionParity.parity_mem_center signRep = -𝟙 signRep := by
  ext : 3
  show (((-1 : ℤˣ) : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) _ = _
  simp
  rfl

/-- The flip of the sign representation with itself is the identity. -/
theorem braiding_signRep : (β_ signRep signRep).hom = 𝟙 (signRep ⊗ signRep) := by
  ext : 2
  refine TensorProduct.ext' fun (x : ℂ) (y : ℂ) => ?_
  show (y ⊗ₜ[ℂ] x : ℂ ⊗[ℂ] ℂ) = x ⊗ₜ y
  have hy : y = y • (1 : ℂ) := by simp
  have hx : x = x • (1 : ℂ) := by simp
  rw [hy, hx, smul_tmul_smul, smul_tmul_smul, mul_comm]

section

variable {B : Type u} [Bicategory.{0, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear ℂ (a ⟶ b)] (MB : MonoidalBicategory B)

/-- Point particles of fermion parity alone are fermionic: super vector spaces are not Tannakian. -/
theorem hasFermionicPointParticles_of_fermionParity
    (h : HasPointParticles ℂ MB FiniteSupergroup.fermionParity) : HasFermionicPointParticles ℂ MB := by
  refine (hasFermionicPointParticles_iff_not_tannakian ℂ MB h).2 fun ht => ?_
  obtain ⟨θ, e, _, hl, hb⟩ := h
  obtain ⟨G, _, _, d, hd, hl'⟩ := (PointParticlesSanity.iff_isTannakian θ
    (UnitBraiding.endSwapBraided_braiding MB.tensorUnit θ)).1 ht
  let A := e.inverse.obj signRep
  let i : e.functor.obj A ≅ signRep := e.counitIso.app signRep
  let Z := e.functor.obj A
  have hp : FDRep.parity _ FiniteSupergroup.fermionParity.parity_mem_center Z = -𝟙 Z := by
    have hn : FDRep.parity _ FiniteSupergroup.fermionParity.parity_mem_center Z ≫ i.hom =
        i.hom ≫ FDRep.parity _ FiniteSupergroup.fermionParity.parity_mem_center signRep :=
      Action.Hom.ext (i.hom.comm _)
    rw [parity_signRep, Preadditive.comp_neg, Category.comp_id] at hn
    rw [← cancel_mono i.hom, hn, Preadditive.neg_comp, Category.id_comp]
  have hβ : (β_ Z Z).hom = 𝟙 (Z ⊗ Z) := by
    rw [← cancel_mono (i.hom ⊗ₘ i.hom), ← BraidedCategory.braiding_naturality, braiding_signRep,
      Category.comp_id, Category.id_comp]
  have hs : FDRep.superBraiding _ FiniteSupergroup.fermionParity.parity_mem_center Z Z =
      -𝟙 (Z ⊗ Z) := by
    rw [FDRep.superBraiding, hp, hβ, Category.comp_id]
    have h1 : (-𝟙 Z) ▷ Z = -𝟙 (Z ⊗ Z) := by
      rw [← neg_one_smul ℂ (𝟙 Z), MonoidalLinear.smul_whiskerRight,
        MonoidalCategory.id_whiskerRight, neg_one_smul]
    have h2 : Z ◁ (-𝟙 Z) = -𝟙 (Z ⊗ Z) := by
      rw [← neg_one_smul ℂ (𝟙 Z), MonoidalLinear.whiskerLeft_smul,
        MonoidalCategory.whiskerLeft_id, neg_one_smul]
    rw [h1, h2, Preadditive.neg_comp_neg, Category.comp_id]
    match_scalars
    norm_num
  let _ : Preadditive (EndMonoidal MB.tensorUnit.unit) :=
    inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
  let _ : Linear ℂ (EndMonoidal MB.tensorUnit.unit) :=
    inferInstanceAs (Linear ℂ (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
  have hswap : (MB.tensorUnit.endSwap θ A A).hom = (-1 : ℂ) • 𝟙 (A ⊗ A) := by
    refine e.functor.map_injective ?_
    rw [← cancel_epi (Functor.LaxMonoidal.μ e.functor A A), hb A A, hs, Functor.map_smul]
    erw [e.functor.map_id]
    rw [Preadditive.neg_comp, Category.id_comp, Linear.comp_smul]
    erw [Category.comp_id]
    rw [neg_one_smul]
  let _ := UnitBraiding.endSwapBraided MB.tensorUnit θ
  have hb' : Functor.LaxMonoidal.μ d.functor A A ≫
      d.functor.map (MB.tensorUnit.endSwap θ A A).hom =
        (β_ (d.functor.obj A) (d.functor.obj A)).hom ≫ Functor.LaxMonoidal.μ d.functor A A :=
    Functor.LaxBraided.braided A A
  rw [hswap, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul,
    Category.comp_id, ← Category.id_comp (Functor.LaxMonoidal.μ d.functor A A),
    ← Linear.smul_comp, ← Category.assoc, cancel_mono, Category.comp_id] at hb'
  have hzero : ∀ y : (d.functor.obj A).V, y = 0 := by
    intro y
    have h2 : (y ⊗ₜ[ℂ] y : (d.functor.obj A).V ⊗[ℂ] (d.functor.obj A).V) =
        (-1 : ℂ) • (y ⊗ₜ y) :=
      (congr($(hb').hom.hom (y ⊗ₜ[ℂ] y))).symm
    by_contra hy
    obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ y).1 hy)
    have h3 := congrArg (fun t => (TensorProduct.lid ℂ ℂ) (TensorProduct.map φ φ t)) h2
    simp at h3
    have h4 : φ y * φ y = 0 := by linear_combination h3 / 2
    exact hφ (mul_self_eq_zero.1 h4)
  have hA : 𝟙 A = 0 := by
    refine d.functor.map_injective ?_
    have h1 : 𝟙 (d.functor.obj A) = 0 := by
      ext y
      exact (hzero _).trans (hzero _).symm
    rw [← zero_smul ℂ (𝟙 A), Functor.map_smul, zero_smul, d.functor.map_id, h1]
  have hX : 𝟙 signRep = 0 := by
    have h1 : 𝟙 Z = 0 := by
      rw [← e.functor.map_id, hA, ← zero_smul ℂ (𝟙 A), Functor.map_smul, zero_smul]
    rw [← i.inv_hom_id, ← Category.comp_id i.inv, h1, Limits.comp_zero, Limits.zero_comp]
  have h1 : (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = 0 :=
    congrArg (fun f : signRep ⟶ signRep => f.hom.hom.hom) hX
  exact one_ne_zero (LinearMap.congr_fun h1 1)

/-- The point and fermion parity alone never give the same point particles. -/
theorem not_hasPointParticles_point
    (h : HasPointParticles ℂ MB FiniteSupergroup.fermionParity) :
    ¬ HasPointParticles ℂ MB FiniteSupergroup.point := fun hp =>
  not_hasFermionicPointParticles_of_parity_eq_one ℂ MB (not_not.2 rfl) hp
    (hasFermionicPointParticles_of_fermionParity MB h)

omit [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear ℂ (a ⟶ b)] in
/-- Every identification of the two unitors gives the same point particles. -/
theorem hasPointParticles_theta_harmless
    (θ θ' : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit)
    (X Y : EndMonoidal MB.tensorUnit.unit) :
    (MB.tensorUnit.endSwap θ' X Y).hom = (MB.tensorUnit.endSwap θ X Y).hom :=
  congrArg Iso.hom (UnitBraiding.endSwap_eq_endSwap MB.tensorUnit θ θ' X Y)

end

section Delooping

variable (S : FiniteSupergroup.{0})

attribute [local instance] DeloopingRep.fact_parity_mem DeloopingRep.fact_parity_sq
  MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The delooping of `Rep(G, ε)` has point particles `Rep(G, ε)`. -/
theorem hasPointParticles_delooping :
    HasPointParticles ℂ (braidedDelooping (FDRep.Super ℂ S.carrier S.parity)) S := by
  have h : braidedDelooping (FDRep.Super ℂ S.carrier S.parity) =
      interchangeDelooping (FDRep.Super ℂ S.carrier S.parity) :=
    congrArg (@interchangeDelooping (FDRep.Super ℂ S.carrier S.parity) _ _)
      (SymmetricCategory.reverseBraiding_eq _)
  exact h ▸ DeloopingRep.exists_repEquivalence S

/-- With `ε = 1` the point particles of the delooping of `Rep(G, ε)` are Tannakian. -/
theorem hasTannakianPointParticles_delooping (hS : S.parity = 1) :
    HasTannakianPointParticles ℂ (braidedDelooping (FDRep.Super ℂ S.carrier S.parity)) :=
  hasTannakianPointParticles_of_parity_eq_one ℂ _ hS (hasPointParticles_delooping S)

/-- The delooping of super vector spaces has fermionic point particles. -/
theorem hasFermionicPointParticles_delooping (hS : S = FiniteSupergroup.fermionParity) :
    HasFermionicPointParticles ℂ (braidedDelooping (FDRep.Super ℂ S.carrier S.parity)) :=
  hasFermionicPointParticles_of_fermionParity _ (by
    have h := hasPointParticles_delooping S
    revert h
    generalize (braidedDelooping (FDRep.Super ℂ S.carrier S.parity)) = MB
    subst hS
    exact id)

/-- The point particles of the delooping of super vector spaces are not those of the point. -/
theorem not_hasPointParticles_delooping_point (hS : S = FiniteSupergroup.fermionParity) :
    ¬ HasPointParticles ℂ (braidedDelooping (FDRep.Super ℂ S.carrier S.parity))
      FiniteSupergroup.point :=
  not_hasPointParticles_point _ (by
    have h := hasPointParticles_delooping S
    revert h
    generalize (braidedDelooping (FDRep.Super ℂ S.carrier S.parity)) = MB
    subst hS
    exact id)

end Delooping

section MugerCentre

open TensorCat VecG groupCohomology

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- Reversing the braiding changes neither the transparent objects nor their braiding. -/
theorem fermionic_mugerCenter_reverse (k : Type w) [Field k] [NeZero (2 : k)] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    (letI := reverseBraiding C;
      IsSuperTannakian k (mugerCenter C).FullSubcategory ∧
        ¬ IsTannakian k (mugerCenter C).FullSubcategory) ↔
      IsSuperTannakian k (mugerCenter C).FullSubcategory ∧
        ¬ IsTannakian k (mugerCenter C).FullSubcategory := by
  have h : ∀ (P Q : ObjectProperty C) [P.IsMonoidal] [Q.IsMonoidal]
      (b : BraidedCategory P.FullSubcategory) (b' : BraidedCategory Q.FullSubcategory), P = Q →
      (∀ X Y hX hY hX' hY', (b.braiding ⟨X, hX⟩ ⟨Y, hY⟩).hom.hom =
        (b'.braiding ⟨X, hX'⟩ ⟨Y, hY'⟩).hom.hom) →
      (IsSuperTannakian k P.FullSubcategory ∧ ¬ IsTannakian k P.FullSubcategory ↔
        IsSuperTannakian k Q.FullSubcategory ∧ ¬ IsTannakian k Q.FullSubcategory) := by
    rintro P _ _ _ ⟨b⟩ ⟨b'⟩ rfl hb
    obtain rfl : b = b' := funext fun X => funext fun Y =>
      Iso.ext (ObjectProperty.hom_ext _ (hb _ _ X.2 Y.2 X.2 Y.2))
    rfl
  refine h _ _ _ _ FurtherNotions.ReverseBraiding.mugerCenter_reverse fun X Y _ _ hX hY => ?_
  exact ((Iso.comp_hom_eq_id _).1 (hX Y trivial)).symm

/-- The delooping of a braided category has fermionic point particles exactly when the Müger centre
of the category is super-Tannakian and not Tannakian. -/
theorem hasFermionicPointParticles_delooping_iff (k : Type w) [Field k] [NeZero (2 : k)] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    HasFermionicPointParticles k (braidedDelooping C) ↔
      IsSuperTannakian k (mugerCenter C).FullSubcategory ∧
        ¬ IsTannakian k (mugerCenter C).FullSubcategory := by
  refine Iff.trans ?_ (fermionic_mugerCenter_reverse k C)
  let _ := reverseBraiding C
  have h := fun θ =>
    letI : BraidedCategory (DeloopingPoints.Pts C) :=
      UnitBraiding.endSwapBraided (interchangeDelooping C).tensorUnit θ
    FurtherTheory.fermionic_mugerCenter_congr k
      (FurtherTheory.isBraidedEquivalent_deloopingPoints k C θ)
  exact (hasFermionicPointParticles_iff_endSwapBraided k (interchangeDelooping C) deloopTheta).trans
    (h deloopTheta)

/-- The delooping of a slightly degenerate braided fusion category has fermionic point
particles. -/
theorem hasFermionicPointParticles_delooping_of_isSlightlyDegenerate {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C]
    (h : IsSlightlyDegenerate ℂ C) : HasFermionicPointParticles ℂ (braidedDelooping C) := by
  refine (hasFermionicPointParticles_delooping_iff ℂ C).2 ⟨(FurtherTheory.isSuperTannakian_congr ℂ
    (SlightlyDegenerateSanity.isSlightlyDegenerate_iff_sVec.1 h)).2
      FurtherTheory.isSuperTannakian_sVec, fun ht => ?_⟩
  obtain ⟨X, hX, hs, hβ, -⟩ := h.exists_simple_fermion
  have h0 := TannakianSanity.id_eq_zero_of_braiding_eq_neg ht ⟨X, hX⟩
    (ObjectProperty.hom_ext _ (hβ.trans (neg_one_smul ℂ _).symm))
  exact id_nonzero X (congrArg (fun f => f.hom) h0)

/-- Only the transparent point particles count: those of the delooping of the product of super
vector spaces and the toric code are fermionic, though they do not all braid symmetrically and are
those of no supergroup. -/
theorem hasFermionicPointParticles_delooping_sVecToric :
    HasFermionicPointParticles ℂ (braidedDelooping
        (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)))) ∧
      ∀ S : FiniteSupergroup.{0}, ¬ HasPointParticles ℂ (braidedDelooping
        (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)))) S := by
  refine ⟨hasFermionicPointParticles_delooping_of_isSlightlyDegenerate
    (SlightlyDegenerateSanity.isSlightlyDegenerate_sVecToric ℂ two_ne_zero), fun S h => ?_⟩
  obtain ⟨θ, hθ⟩ := endSwap_symm_of_hasPointParticles ℂ _ h
  refine not_mugerCenter_sVecToric_single ℂ two_ne_zero fun Y _ => ?_
  let X := VecG.single ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ))
    (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2))
  have h1 : (β_ Y X).inv ≫ (β_ X Y).inv = 𝟙 (X ⊗ Y) :=
    (congrArg₂ (fun a b => a ≫ b) (@endSwap_deloop _ _ _ (reverseBraiding _) θ X Y)
      (@endSwap_deloop _ _ _ (reverseBraiding _) θ Y X)).symm.trans (hθ X Y)
  exact (congrArg (_ ≫ ·) ((Iso.inv_comp_eq_id _).1 h1).symm).trans (Iso.hom_inv_id (β_ X Y))

end MugerCentre

/-- Twisted graded 2-vector spaces have no emergent fermions, and never the point particles of
fermion parity. -/
theorem gradedTwoVect_no_emergentFermions {G : Type v} [Group G] (ω : (Fin 4 → G) → ℂˣ)
    (hω : IsNormalizedCocycle ω) :
    ¬ HasEmergentFermions ℂ (GradedTwoVect.monoidal ω hω) ∧
      ¬ HasPointParticles ℂ (GradedTwoVect.monoidal ω hω) FiniteSupergroup.fermionParity ∧
      ∃ S : FiniteSupergroup.{0}, ¬ S.IsFermionic ∧
        HasPointParticles ℂ (GradedTwoVect.monoidal ω hω) S := by
  have h : ¬ HasFermionicPointParticles ℂ (GradedTwoVect.monoidal ω hω) :=
    not_hasFermionicPointParticles_of_tannakian ℂ _ (GradedTwoVect.hasTannakianPointParticles ω hω)
  obtain ⟨S, hS, hp⟩ :=
    exists_hasPointParticles_of_tannakian ℂ _ (GradedTwoVect.hasTannakianPointParticles ω hω)
  exact ⟨fun hf => h hf.2, fun hp => h (hasFermionicPointParticles_of_fermionParity _ hp),
    (not_hasFermionicPointParticles_iff ℂ _ hp).1 h⟩

section Fusion

open TensorCat VecG groupCohomology FurtherProofs.EmergentFermions

/-- A fusion 2-category has emergent fermions when its point particles are fermionic. -/
theorem hasEmergentFermions_iff_of_isFusionTwoCategory (hB : IsFusionTwoCategory k MB) :
    HasEmergentFermions k MB ↔ HasFermionicPointParticles k MB :=
  and_iff_right (.inl hB)

/-- A Drinfeld centre of a fusion 2-category has emergent fermions when its point particles are
fermionic. -/
theorem hasEmergentFermions_iff_of_isLinearDrinfeldCentre [IsAlgClosed k] [CharZero k]
    {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors}
    {C : Type u} [Bicategory.{w', v} C] [∀ a b : C, Preadditive (a ⟶ b)]
    [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C} (hC : IsFusionTwoCategory k MC)
    (h : IsLinearDrinfeldCentre Br k MC) :
    HasEmergentFermions k MB ↔ HasFermionicPointParticles k MB :=
  and_iff_right (.inr ⟨‹_›, ‹_›, Br, C, _, _, _, MC, hC, h⟩)

/-- **Nothing but fusion 2-categories**: over an algebraically closed field of characteristic zero,
emergent fermions are fermionic point particles of a fusion 2-category, also when the 2-category is
given as a Drinfeld centre. -/
theorem hasEmergentFermions_iff_isFusionTwoCategory_and [IsAlgClosed k] [CharZero k] :
    HasEmergentFermions k MB ↔ IsFusionTwoCategory k MB ∧ HasFermionicPointParticles k MB :=
  hasEmergentFermions_iff MB

/-- Tannakian point particles are no emergent fermions. -/
theorem not_hasEmergentFermions_of_tannakian (h : HasTannakianPointParticles k MB) :
    ¬ HasEmergentFermions k MB :=
  fun hf => not_hasFermionicPointParticles_of_tannakian k MB h hf.2

/-- **Suspensions**: every braided fusion category `B` is that of the point particles of a fusion
2-category, which has emergent fermions exactly when the Müger centre of `B` is super-Tannakian and
not Tannakian. -/
theorem exists_hasEmergentFermions_iff (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (B : Type u) [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] [IsFusion k B] :
    ∃ (C : Type (w + 1)) (_ : Bicategory.{w, w} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
      (_ : ∀ a b : C, Linear k (a ⟶ b)) (MC : MonoidalBicategory C)
      (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit),
      IsFusionTwoCategory k MC ∧
      (letI := UnitBraiding.endSwapBraided MC.tensorUnit θ;
        IsBraidedEquivalent k (EndMonoidal MC.tensorUnit.unit) B) ∧
      (HasEmergentFermions k MC ↔ IsSuperTannakian k (mugerCenter B).FullSubcategory ∧
        ¬ IsTannakian k (mugerCenter B).FullSubcategory) := by
  obtain ⟨B', _, _, _, _, _, _, hB'⟩ := exists_isBraidedEquivalent_small k B
  obtain ⟨C, _, _, _, MC, hC, -, Φ, _, _, hΦ, hβ⟩ := exists_connected_of_isFusion k B'
  obtain ⟨θ⟩ := nonempty_unitorsIso MC
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  have h : IsBraidedEquivalent k B' (EndMonoidal MC.tensorUnit.unit) :=
    ⟨Φ, { toMonoidal := ‹_›, braided := hβ θ }, hΦ, ‹_›⟩
  exact ⟨C, _, _, _, MC, θ, hC, h.symm.trans hB',
    (hasEmergentFermions_iff_of_isFusionTwoCategory k MC hC).trans
      ((hasFermionicPointParticles_iff_endSwapBraided k MC θ).trans
        (FurtherTheory.fermionic_mugerCenter_congr k (h.symm.trans hB')))⟩

/-- **Fermionic supergroups**: for every finite supergroup there is a fusion 2-category with its
representations as point particles, and this has emergent fermions for `ε ≠ 1`. -/
theorem exists_hasPointParticles_hasEmergentFermions_iff (S : FiniteSupergroup.{0}) :
    ∃ (C : Type 1) (_ : Bicategory.{0, 0} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
      (_ : ∀ a b : C, Linear ℂ (a ⟶ b)) (MC : MonoidalBicategory C),
      IsFusionTwoCategory ℂ MC ∧ HasPointParticles ℂ MC S ∧
        (HasEmergentFermions ℂ MC ↔ S.IsFermionic) := by
  obtain ⟨C, _, _, _, MC, hC, -, hS⟩ :=
    FurtherNotions.FusionTwo.exists_connected_hasPointParticles ℂ S
  exact ⟨C, _, _, _, MC, hC, hS, (hasEmergentFermions_iff_of_isFusionTwoCategory ℂ MC hC).trans
    (hasFermionicPointParticles_iff_isFermionic hS)⟩

/-- **Only the transparent point particles count**: with the product of super vector spaces and the
toric code as point particles, which are those of no supergroup, a fusion 2-category has emergent
fermions. -/
theorem exists_hasEmergentFermions_not_hasPointParticles :
    ∃ (C : Type 1) (_ : Bicategory.{0, 0} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
      (_ : ∀ a b : C, Linear ℂ (a ⟶ b)) (MC : MonoidalBicategory C),
      IsFusionTwoCategory ℂ MC ∧ HasEmergentFermions ℂ MC ∧
        ∀ S : FiniteSupergroup.{0}, ¬ HasPointParticles ℂ MC S := by
  let ω := mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)
  obtain ⟨C, _, _, _, MC, θ, hC, ⟨F, _, _, _⟩, h⟩ := exists_hasEmergentFermions_iff ℂ (VecG ℂ ω)
  refine ⟨C, _, _, _, MC, hC, h.2 ((hasFermionicPointParticles_delooping_iff ℂ _).1
    (hasFermionicPointParticles_delooping_of_isSlightlyDegenerate
      (SlightlyDegenerateSanity.isSlightlyDegenerate_sVecToric ℂ two_ne_zero))), fun S hS => ?_⟩
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  let X := single ℂ ω (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2))
  exact not_mugerCenter_sVecToric_single ℂ two_ne_zero ((mugerCenter _).prop_of_iso
    (F.objObjPreimageIso X) (mugerCenter_map_of_essSurj F fun Y _ =>
      endSwap_symm_forall_of_hasPointParticles ℂ MC hS θ _ Y))

/-- **The 2-category must be linear**: with scalars of `ℂ` that act through conjugation on some
2-morphisms away from the unit, fermionic point particles are no emergent fermions. -/
theorem exists_hasFermionicPointParticles_not_hasEmergentFermions :
    ∃ (C : Type 1) (_ : Bicategory.{0, 0} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
      (_ : ∀ a b : C, Linear ℂ (a ⟶ b)) (MC : MonoidalBicategory C),
      HasFermionicPointParticles ℂ MC ∧ ¬ HasEmergentFermions ℂ MC := by
  classical
  obtain ⟨C, _, _, _, MC, hC, -, hS⟩ :=
    FurtherNotions.FusionTwo.exists_connected_hasPointParticles ℂ FiniteSupergroup.fermionParity
  have := hC.isLinear.toLocallyLinear
  have := hC.simple_unit
  let X := MC.tensorUnit.unit
  obtain ⟨P⟩ := hC.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums.nonempty_binaryDirectSum X X
  have h₀ : ¬ Limits.IsZero (𝟙 X) := Simple.not_isZero _
  have hP : P.pt ≠ X := fun h => or_self_iff.not.2 h₀ (isZero_or_isZero_of_directSum ℂ (X := X) P
    (by rw [h]; exact .id X))
  let σ : C → C → ℂ →+* ℂ := fun a _ => if a = X then RingHom.id ℂ else starRingEnd ℂ
  have hX : σ X X = RingHom.id ℂ := if_pos rfl
  refine ⟨C, _, _, restrictLinear σ, MC, ?_, ?_⟩
  · have h := hasFermionicPointParticles_of_fermionParity MC hS
    unfold HasFermionicPointParticles at h ⊢
    rw [restrictLinear_eq hX]
    exact h
  · rintro ⟨hf, -⟩
    have hl : (letI := restrictLinear σ; MC.IsLinear ℂ) := by
      obtain ⟨h, -⟩ | ⟨-, -, _, _, _, _, _, _, _, h, -⟩ := hf <;> exact h
    have h₁ : P.π₁ ◁ (σ X X Complex.I • 𝟙 (𝟙 X)) = σ P.pt X Complex.I • P.π₁ ◁ 𝟙 (𝟙 X) :=
      hl.whiskerLeft_smul P.π₁ Complex.I (𝟙 (𝟙 X))
    have hY : σ P.pt X = starRingEnd ℂ := if_neg hP
    rw [hX, hY, LocallyLinear.whiskerLeft_smul, Bicategory.whiskerLeft_id, ← sub_eq_zero,
      ← sub_smul, RingHom.id_apply, Complex.conj_I, sub_neg_eq_add, ← two_mul] at h₁
    exact h₀ ((isZero_comp_right ℂ P.ι₁ ((Limits.IsZero.iff_id_eq_zero _).2
      ((smul_eq_zero_iff_right (by simp)).1 h₁))).of_iso
        (P.ιπ₁.symm ≪≫ Bicategory.whiskerLeftIso P.ι₁ (Bicategory.rightUnitor P.π₁).symm))

end Fusion

section Zero

open CategoryTheory.LocallyDiscrete

attribute [local instance] unique2Hom preadditiveHomPUnit linearHomPUnit

/-- The zero 2-category has neither the point particles of a supergroup nor fermionic ones. -/
theorem not_hasFermionicPointParticles_zero :
    (∀ S : FiniteSupergroup.{0},
      ¬ HasPointParticles ℂ (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})) S) ∧
      ¬ HasFermionicPointParticles ℂ (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})) := by
  constructor
  · rintro S ⟨θ, e, he, hl, -⟩
    exact FDRep.not_isZero_tensorUnit (k := ℂ) (G := S.carrier)
      ((e.functor.map_isZero (isZero_hom _)).of_iso (Functor.Monoidal.εIso e.functor))
  · rintro ⟨θ, b, -, ⟨G, _, _, u, hu, hu2, e, he, hl, -⟩, -⟩
    exact FDRep.not_isZero_tensorUnit (k := ℂ) (G := G)
      ((e.functor.map_isZero ((Limits.IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _
        ((Limits.IsZero.iff_id_eq_zero _).1 (isZero_hom _))))).of_iso
          (Functor.Monoidal.εIso e.functor))

end Zero

end HigherFusion
