import Canon.Lemmas.EtaleDuality.Engine.AcyclicVanishing
import Canon.Lemmas.EtaleDuality.Engine.FirstDerived
import Canon.Lemmas.EtaleDuality.Engine.PuncturedClasses
import Canon.Lemmas.EtaleDuality.Engine.SeparablyClosed
import Canon.Lemmas.EtaleDuality.Engine.UnitPull
import Canon.Lemmas.EtaleDuality.Engine.Vanishing
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.StrictLocalization
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The first cohomology of the punctured line

Let `κ` be a finite field of characteristic `ℓ`, and `t` the projection from the punctured line over
a separably closed field over `k`, where `k` is algebraically closed and `ℓ` is invertible in `k`.
The first higher direct image along `t` of the sheaf of the maps to the units is not larger than the
direct image.

## Main results

* `EtaleDuality.exists_surjective_punctured`: the first cohomology is a quotient of the group of the
  additive maps from `κ` to the integers modulo `ℓ`.
* `EtaleDuality.isIso_of_mono_punctured`: comparison with the direct image.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Opposite LaurentPolynomial
open StatementNotions StatementNotions.EtaleCohomology ComplementaryLemmas.CohomologicalFunctor

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

section Class

variable {κ : Type u} [CommRing κ] {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (ZMod ℓ) κ]

/-- If the differential of `v` generates the classes of degree one, then the additive maps from `κ`
to the cocycles are, up to coboundaries, the multiples of this differential by the additive maps
from `κ` to the integers modulo `ℓ`. -/
theorem exists_cocycles {A B B' : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup B']
    {d : A →+ B} {d' : B →+ B'} (hd : ∀ a, d' (d a) = 0) {v : A} (hv : ℓ • d v = 0)
    (h : ∀ x, ℓ • x = 0 → d' x = 0 → ∃ (m : ℤ) (y : A), ℓ • y = 0 ∧ d (y + m • v) = x) :
    ∃ τ : (κ →+ ZMod ℓ) → HomModule κ B, (∀ s, HomModule.map κ d' (τ s) = 0) ∧
      ∀ z, HomModule.map κ d' z = 0 → ∃ s y, τ s + HomModule.map κ d y = z := by
  let t : ZMod ℓ →+ B := ZMod.lift ℓ ⟨zmultiplesHom B (d v), by simpa using hv⟩
  have ht (m : ℤ) : t m = m • d v := by simp [t]
  refine ⟨t.comp, fun s ↦ HomModule.ext fun a ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := ZMod.intCast_surjective (s a)
    change d' (t (s a)) = 0
    rw [← hm, ht, ← map_zsmul, hd]
  · obtain ⟨y, hy⟩ := exists_addMonoidHom_comp_eq (ℓ := ℓ) (t.coprod d) (z : κ →+ B) fun a ↦ by
      obtain ⟨m, y, hy, hx⟩ := h (z a) (z.nsmul_apply ℓ a)
        (congrArg (fun w : HomModule κ B' ↦ w a) hz)
      refine ⟨(m, y), Prod.ext (by simp) hy, ?_⟩
      rw [AddMonoidHom.coprod_apply, ht]
      exact (add_comm _ _).trans ((congrArg (_ + ·) (map_zsmul d m v).symm).trans
        ((map_add d _ _).symm.trans hx))
    exact ⟨(AddMonoidHom.fst _ _).comp y, (AddMonoidHom.snd _ _).comp y,
      HomModule.ext fun a ↦ DFunLike.congr_fun hy a⟩

end Class

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)

include hℓ

/-- The additive maps from `κ` to the units of a nonempty scheme over `k` contain the additive maps
from `κ` to the integers modulo `ℓ`. -/
theorem exists_injective_unitFunctor (κ : Type u) [CommRing κ] {W : Scheme.{u}} [Nonempty W]
    (b : W ⟶ Spec (.of k)) :
    ∃ j : (κ →+ ZMod ℓ) → (unitFunctor κ).obj Γ(W, ⊤), Function.Injective j := by
  have : NeZero (ℓ : k) := ⟨hℓ⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k ℓ
  have hζ' := hζ.isUnit_unit (Fact.out : ℓ.Prime).ne_zero
  let i : ZMod ℓ →+ Additive kˣ :=
    (Subgroup.subtype _).toAdditive.comp hζ'.zmodEquivZPowers.toAddMonoidHom
  have hi : Function.Injective i := Subtype.val_injective.comp hζ'.zmodEquivZPowers.injective
  exact ⟨fun s ↦ unitConst κ b (i.comp s : κ →+ _), (injective_unitConst κ b).comp fun s s' h ↦
    AddMonoidHom.ext fun a ↦ hi (congrArg (fun z : HomModule κ (Additive kˣ) ↦ z a) h)⟩

variable (κ Ω : Type u) [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ] [Field Ω] [IsSepClosed Ω]
  [Algebra k Ω]

/-- The first cohomology of the punctured line over a separably closed field is a quotient of the
group of the additive maps from `κ` to the integers modulo `ℓ`. -/
theorem exists_surjective_punctured : ∃ σ : (κ →+ ZMod ℓ) →
    (ComplementaryLemmas.EtalePoint.sections (Spec (.of Ω)) κ).obj ((derivedFunctor
      (EtaleSheaf.push κ (specMap Ω (Ω ⊗[k] k[T;T⁻¹]))) 1).obj (unitSheaf κ _)),
        Function.Surjective σ := by
  obtain ⟨J₀⟩ := exists_unitsResolution k
  let J := J₀.restrictScalars Ω
  let C := Ω ⊗[k] k[T;T⁻¹]
  let e := Scheme.AffineEtale.sheafEquiv (Spec (.of C)) (ModuleCat.{u} κ)
  let K := (affineResolution (specMap Ω C) κ J
    (by simpa using hℓ.isUnit.map (algebraMap k Ω))).map e.functor
  let F := EtaleSheaf.push κ (specMap Ω C)
  let G := ComplementaryLemmas.EtalePoint.sections (Spec (.of Ω)) κ
  have hK : IsPushAcyclic (EtaleSheaf.pull κ (specMap Ω C)) (affineFreeSheaves κ _) 0 (K.X 0) :=
    .of_eq_zero (by
      rintro _ ⟨V⟩ n x
      exact ext_pull_freeSheaf_eq_zero V (hasRetractions_flasqueSheaf _ κ J.toFlasqueComplex 0) x)
  let T : (Spec (.of Ω)).AffineEtale := .mk (𝟙 _)
  let B := AffineEtale.ring T
  let := functionAlgebra (𝟙 _) T
  have : IsLocalRing B := inferInstanceAs (IsLocalRing Ω)
  have : HasEtaleSections B := inferInstanceAs (HasEtaleSections Ω)
  obtain ⟨v, hv, h⟩ := exists_kummerClass_punctured (Ω := Ω) J₀ hℓ B
  obtain ⟨τ, hτ, hτ'⟩ := exists_cocycles (κ := κ) (J.d_d 0) hv h
  let E (n : ℕ) : G.obj (F.obj (K.X n)) ≅ .of κ (HomModule κ (J.obj n (B ⊗[Ω] C))) :=
    ((sheafToPresheaf _ _).mapIso (pushFlasqueIso κ C J.toFlasqueComplex n)).app (op T)
  have hE (n : ℕ) : G.map (F.map (K.d n)) ≫ (E (n + 1)).hom =
      (E n).hom ≫ ModuleCat.ofHom (HomModule.map κ (J.d n (B ⊗[Ω] C))) :=
    congr(($(map_flasqueDifferential_comp_pushFlasqueIso κ C J.toFlasqueComplex n)).hom.app (op T))
  have hE' (n : ℕ) (x) : (E (n + 1)).hom (G.map (F.map (K.d n)) x) =
      HomModule.map κ (J.d n (B ⊗[Ω] C)) ((E n).hom x) := ConcreteCategory.congr_hom (hE n) x
  have hi (n : ℕ) : Function.Injective (E n).hom :=
    (ModuleCat.mono_iff_injective (E n).hom).1 inferInstance
  have h₁ (s) : G.map (F.map (K.d 1)) ((E 1).inv (τ s)) = 0 := hi 2 (by
    rw [hE', map_zero, ← ModuleCat.comp_apply, Iso.inv_hom_id]
    exact hτ s)
  have h₂ (z) (hz : G.map (F.map (K.d 1)) z = 0) :
      ∃ s y, (E 1).inv (τ s) + G.map (F.map (K.d 0)) y = z := by
    obtain ⟨s, y, hs⟩ := hτ' ((E 1).hom z) ((hE' 1 z).symm.trans (by rw [hz, map_zero]))
    refine ⟨s, (E 0).inv y, hi 1 ?_⟩
    rw [map_add, hE', ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, Iso.inv_hom_id,
      Iso.inv_hom_id]
    exact hs
  obtain ⟨σ, hσ⟩ := K.exists_surjective_derivedFunctor_one
    (hK.isZero_derivedFunctor (EtaleSheaf.pullPushAdj κ _) isSeparating_affineFreeSheaves
      Nat.zero_lt_one) G _ h₁ h₂
  let i := G.mapIso ((derivedFunctor F 1).mapIso (e.counitIso.app (unitSheaf κ _)))
  exact ⟨i.hom ∘ σ, ((ModuleCat.epi_iff_surjective i.hom).1 inferInstance).comp hσ⟩

variable {κ Ω}

/-- On the punctured line over a separably closed field, every monomorphism from the direct image of
the sheaf of the maps to the units to the first higher direct image is an isomorphism. -/
theorem isIso_of_mono_punctured
    (φ : (EtaleSheaf.push κ (specMap Ω (Ω ⊗[k] k[T;T⁻¹]))).obj (unitSheaf κ _) ⟶
      (derivedFunctor (EtaleSheaf.push κ (specMap Ω (Ω ⊗[k] k[T;T⁻¹]))) 1).obj (unitSheaf κ _))
    [Mono φ] : IsIso φ := by
  let G := ComplementaryLemmas.EtalePoint.sections (Spec (.of Ω)) κ
  let t := specMap Ω (Ω ⊗[k] k[T;T⁻¹])
  obtain ⟨σ, hσ⟩ := exists_surjective_punctured hℓ κ Ω
  have : Nonempty ↥(pullback (𝟙 (Spec (.of Ω))) t) :=
    ⟨inv (pullback.snd _ t) (Nonempty.some inferInstance)⟩
  obtain ⟨j, hj⟩ := exists_injective_unitFunctor hℓ κ
    (pullback.fst (𝟙 (Spec (.of Ω))) t ≫ specMap k Ω)
  have hφ : Function.Injective (G.map φ) := (ModuleCat.mono_iff_injective _).1 inferInstance
  have : Finite (κ →+ ZMod ℓ) := .of_injective _ DFunLike.coe_injective
  have := Finite.of_surjective σ hσ
  have := Finite.of_injective _ hφ
  have : IsIso (G.map φ) := (ConcreteCategory.isIso_iff_bijective _).2
    (hφ.bijective_of_nat_card_le ((Nat.card_le_card_of_surjective σ hσ).trans
      (Nat.card_le_card_of_injective j hj)))
  exact isIso_of_reflects_iso φ G

end EtaleDuality
