import Canon.Lemmas.ClassicalLanglands.Connection.SeesawBundle
import Canon.Lemmas.ClassicalLanglands.Connection.StableIdeal
import Canon.Lemmas.ClassicalLanglands.Connection.StalkTranslation
import Canon.Lemmas.ClassicalLanglands.Connection.TrivialLocus
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Local triviality of the seesaw bundle at a rational point

Let `A` be a proper group scheme with only constant functions over a field `k` of characteristic
zero, `K` an extension of `k`, and `L` a line bundle on `A × Spec K` invariant under infinitesimal
translation, as one with a connection along `A` is. If
translation by a `K`-point `z` of `A` fixes `L`, then the seesaw bundle is trivial over the local
ring at `z`: the ideal of the locus where it is trivial is stable under the invariant derivations,
hence zero.

## Main results

* `ClassicalLanglands.nonempty_seesawBundle_stalkPoint`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry TrivSqZeroExt Limits

open scoped DualNumber

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
  {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsProper A.hom]

set_option maxHeartbeats 4000000 in
-- morphisms into products are slow to unify
/-- If the seesaw bundle of a tangent-invariant line bundle is trivial at a rational point it is
trivial over the local ring at that point. -/
theorem nonempty_seesawBundle_stalkPoint (hA : Function.Bijective A.hom.appTop)
    {L : (A ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left.Modules}
    (hL : Scheme.Modules.IsInvertible L) (hC : IsTangentInvariant L)
    {z : (A ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left}
    (s : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶
      A ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)))
    (hs : s ≫ snd _ _ = 𝟙 _) (hz : s.left (IsLocalRing.closedPoint K) = z)
    (htriv : Nonempty ((Scheme.Modules.pullback (A ◁ s).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ _).left.ringCatSheaf)) :
    Nonempty ((Scheme.Modules.pullback (A ◁ stalkPoint _ z).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ _).left.ringCatSheaf) := by
  classical
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))
  let R := stalkRing (A ⊗ T) z
  let p := stalkPoint (A ⊗ T) z
  have hflat : Flat A.hom := inferInstance
  have : IsProper (snd A T).left :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback A.hom T.hom)
      inferInstance
  have : IsLocallyNoetherian T.left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of K)))
  have : IsLocallyNoetherian (A ⊗ T).left :=
    LocallyOfFiniteType.isLocallyNoetherian (snd A T).left
  have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing ((A ⊗ T).left.presheaf.stalk z))
  let Y : CommAlgCat.{u} k → Over (Spec (CommRingCat.of k)) := fun S =>
    (algSpec (CommRingCat.of k)).obj (op S)
  let f : (A ⊗ Y R).left ⟶ Spec (CommRingCat.of R) := (snd A (Y R)).left
  have : IsProper f :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback A.hom (Y R).hom)
      inferInstance
  have : Flat f :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback A.hom (Y R).hom) hflat
  let M := (Scheme.Modules.pullback (A ◁ p).left).obj (seesawBundle L)
  have hM : Scheme.Modules.IsInvertible M := (isInvertible_seesawBundle hL).pullback _
  -- triviality over an algebra over the local ring, read on the bundle of the product
  have hread : ∀ (S : CommAlgCat.{u} k) (φ : R →ₐ[k] S),
      Nonempty ((Scheme.Modules.pullback (A ◁ specMap φ).left).obj M ≅
          SheafOfModules.unit (A ⊗ Y S).left.ringCatSheaf) ↔
        Nonempty ((Scheme.Modules.pullback (A ◁ (specMap φ ≫ p)).left).obj (seesawBundle L) ≅
          SheafOfModules.unit (A ⊗ Y S).left.ringCatSheaf) := fun S φ => by
    let e := Scheme.Modules.pullbackPullbackIso
      (show (A ◁ specMap φ).left ≫ (A ◁ p).left = (A ◁ (specMap φ ≫ p)).left by
        rw [← Over.comp_left, whiskerLeft_comp]) (seesawBundle L)
    exact ⟨fun ⟨a⟩ => ⟨e.symm ≪≫ a⟩, fun ⟨a⟩ => ⟨e ≪≫ a⟩⟩
  -- the closed fibre
  let κ : CommAlgCat.{u} k := CommAlgCat.of k (IsLocalRing.ResidueField R)
  let r : R →ₐ[k] κ := IsScalarTower.toAlgHom k R (IsLocalRing.ResidueField R)
  obtain ⟨π, hπloc, hπ⟩ := exists_stalkPoint_factor (z := z) (S := CommAlgCat.of k K) s hz
  obtain ⟨c, hc⟩ := (algSpec.fullyFaithful.map_bijective _ _).2 (p ≫ snd A T)
  have hπc : π.comp c.unop.hom = AlgHom.id k K := by
    refine specMap_injective ?_
    rw [specMap_comp]
    change specMap π ≫ (algSpec (CommRingCat.of k)).map c = _
    rw [hc, ← Category.assoc, hπ, hs]
    exact ((algSpec (CommRingCat.of k)).map_id _).symm
  have hr : (r.comp c.unop.hom).comp π = r := AlgHom.ext fun a => by
    refine Eq.symm (sub_eq_zero.1 ?_)
    change IsLocalRing.residue R a - IsLocalRing.residue R (c.unop.hom (π a)) = 0
    rw [← map_sub, IsLocalRing.residue_eq_zero_iff]
    intro hu
    refine (hu.map π).ne_zero ?_
    rw [map_sub, show π (c.unop.hom (π a)) = π a from DFunLike.congr_fun hπc (π a), sub_self]
  have htriv₀ : Nonempty ((Scheme.Modules.pullback (A ◁ specMap r).left).obj M ≅
      SheafOfModules.unit (A ⊗ Y κ).left.ringCatSheaf) := by
    rw [hread, ← hr, specMap_comp, Category.assoc, hπ]
    exact nonempty_seesawBundle_comp _ _ htriv
  -- the ideal of the trivial locus
  obtain ⟨I, hIm, hI₁, hI₂⟩ := Scheme.Modules.exists_trivialLocus (R := CommRingCat.of R)
    (M := M) (f := f) hM (Scheme.Modules.isFlatOverSpec_of_isInvertible f hM)
    (isPullback_whiskerLeft_left (A := A) (specMap r)) htriv₀
    (bijective_baseToSections_snd hA κ)
  let mkI : R →ₐ[k] R ⧸ I := Ideal.Quotient.mkₐ k I
  have htrivI : Nonempty ((Scheme.Modules.pullback (A ◁ (specMap mkI ≫ p)).left).obj
      (seesawBundle L) ≅ SheafOfModules.unit (A ⊗ Y (CommAlgCat.of k (R ⧸ I))).left.ringCatSheaf) :=
    (hread (CommAlgCat.of k (R ⧸ I)) mkI).1
      (hI₁ _ _ _ (isPullback_whiskerLeft_left (A := A) (specMap mkI)))
  -- it is stable under the translations, which detect the cotangent space
  obtain ⟨n, v, hv⟩ := exists_tangent_detecting s hs hz
  choose D hD using fun i => exists_derivation_tangentTranslate z (v i)
  have hIne : I ≠ ⊤ := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hIm))
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hIne
  have : IsLocalRing (R ⧸ I) :=
    .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := DualNumber.isLocalRing_of_isLocalRing (R ⧸ I)
  have hstable : ∀ i, ∀ a ∈ I, D i a ∈ I := by
    intro i a ha
    let Φ : R →ₐ[k] (R ⧸ I)[ε] := (dualNumberMap mkI).comp (derivationLift (A := R) (D i))
    have hΦ : ∀ b, (Φ b).fst = mkI b ∧ (Φ b).snd = mkI (D i b) := fun b => by
      simp [Φ, dualNumberMap, derivationLift]; rfl
    have htrivΦ : Nonempty ((Scheme.Modules.pullback (A ◁ (specMap Φ ≫ p)).left).obj
        (seesawBundle L) ≅
          SheafOfModules.unit (A ⊗ Y (CommAlgCat.of k (R ⧸ I)[ε])).left.ringCatSheaf) := by
      have e : (dualNumberMap mkI).comp (inlAlgHom k R R) =
          (inlAlgHom k (R ⧸ I) (R ⧸ I)).comp mkI :=
        AlgHom.ext fun b => TrivSqZeroExt.ext (by simp [dualNumberMap]) (by simp [dualNumberMap])
      rw [specMap_comp, Category.assoc, hD i, stalkTranslate, comp_tangentTranslate]
      refine nonempty_seesawBundle_tangentTranslate hL hC _ _ _ ?_
      rw [← Category.assoc, ← specMap_comp, e, specMap_comp, Category.assoc]
      exact nonempty_seesawBundle_comp _ _ htrivI
    let : Algebra R (R ⧸ I)[ε] := Φ.toRingHom.toAlgebra
    have hker := hI₂ (CommRingCat.of (R ⧸ I)[ε]) _ _ _
      (isPullback_whiskerLeft_left (A := A) (specMap Φ))
      (bijective_baseToSections_snd hA (CommAlgCat.of k (R ⧸ I)[ε])).1
      ((hread (CommAlgCat.of k (R ⧸ I)[ε]) Φ).2 htrivΦ) ha
    rw [RingHom.mem_ker] at hker
    have h0 : (Φ a).snd = 0 := congrArg TrivSqZeroExt.snd hker
    rw [(hΦ a).2] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.1 h0
  have hbot : I = ⊥ := IsLocalRing.eq_bot_of_stable_of_detecting
    (fun m hm => by
      have h := (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hm.ne' : (m : k) ≠ 0)).map
        (algebraMap k R)
      rwa [map_natCast] at h) D (hv D hD) hIne hstable
  subst hbot
  let e : (R ⧸ (⊥ : Ideal R)) ≃ₐ[k] R :=
    AlgEquiv.ofBijective mkI ⟨fun a b h => by
      simpa [mkI, Ideal.Quotient.eq, sub_eq_zero] using h, Ideal.Quotient.mkₐ_surjective k _⟩ |>.symm
  have he : specMap e.toAlgHom ≫ specMap mkI ≫ p = p := by
    rw [← Category.assoc, ← specMap_comp,
      show e.toAlgHom.comp mkI = AlgHom.id k R from AlgHom.ext fun a => e.symm.left_inv a]
    exact ((congrArg (· ≫ p) ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp _))
  have h := nonempty_seesawBundle_comp (specMap e.toAlgHom) _ htrivI
  rw [he] at h
  exact h

end ClassicalLanglands

end
