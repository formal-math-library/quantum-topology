import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.FactorizationHomology.Finality.BaseChange
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Factorisation
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting

/-!
# Base change along left fibrations

Left fibrations lift homotopies from the end `0`, so base change along a left fibration carries
right anodyne maps to right anodyne maps, and hence cofinal maps to weak homotopy equivalences.

See more: Lurie, *Higher topos theory*, Propositions 4.1.2.10 and 4.1.2.15.

## Main results

* `SSet.leftFibrations.preservesRightAnodyne`
* `SSet.leftFibrations.isWeakEquivalence_baseChange_snd`: the base change of a cofinal map along
  a left fibration is a weak equivalence.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

namespace SSet

variable {T W : SSet.{u}} {ω : W ⟶ T}

/-- Base change along a left fibration carries right anodyne maps to right anodyne maps. -/
theorem leftFibrations.preservesRightAnodyne (hω : leftFibrations ω) :
    baseChange.PreservesRightAnodyne ω := by
  intro B B' i π π' h hi
  refine rightAnodyne_baseChange_map (fun n j hj σ ↦ ?_) hi h
  refine baseChange.rightAnodyne_map_of_preimage ω Λ[n + 1, j] σ ?_
  let E := baseChange.complex ω σ
  let pr : (E : SSet.{u}) ⟶ Δ[n + 1] := E.ι ≫ fst _ _
  have hbot : ∀ {Z : SSet.{u}} (f g : ((⊥ : (E : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ Z),
      f = g := fun f g ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.1.2.elim
  have hv : (E.ι ≫ snd _ _) ≫ ω = ι₀ ≫ pr ▷ Δ[1] ≫ hornPush j ≫ σ := by
    rw [ι₀_comp_assoc, reassoc_of% (ι₀_hornPush.{u} j)]
    exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.symm
  let u₀ : ((⊥ : (E : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ W :=
    fst _ _ ≫ (⊥ : (E : SSet.{u}).Subcomplex).ι ≫ E.ι ≫ snd _ _
  obtain ⟨Φ, hΦ, -, hΦ₀⟩ := hω.exists_homotopy_lift (⊥ : (E : SSet.{u}).Subcomplex).ι
    (pr ▷ Δ[1] ≫ hornPush j ≫ σ) u₀ (E.ι ≫ snd _ _) (hbot _ _) hv
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.elim)
  refine rightAnodyne_of_deformation _
    (Subcomplex.lift (lift (pr ▷ Δ[1] ≫ hornPush j) Φ) (by
      rintro m - ⟨z, rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ m) z).symm)) ?_ ?_
  · rw [← cancel_mono E.ι, Category.assoc]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.id_comp]
      change ι₀ ≫ pr ▷ Δ[1] ≫ hornPush j = pr
      rw [ι₀_comp_assoc, ι₀_hornPush, Category.comp_id]
    · rw [Category.assoc, Category.assoc, Category.id_comp]
      exact hΦ₀
  · rintro m ⟨z, e⟩ hz
    refine horn_unionProd_le_preimage_hornPush hj m
      (a := ((pr.app m z, e) : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).obj m)) ?_
    rcases hz with ⟨-, he⟩ | ⟨hz, -⟩
    exacts [Or.inl ⟨trivial, he⟩, Or.inr ⟨hz, trivial⟩]

/-- The base change of a cofinal map along a left fibration is a weak equivalence to the source of
the fibration. -/
theorem leftFibrations.isWeakEquivalence_baseChange_snd (hω : leftFibrations ω) {S : SSet.{u}}
    {v : S ⟶ T} (hv : InfinityCat.IsCofinal v) :
    Canon.IsWeakEquivalence ((baseChange.complex ω v).ι ≫ snd S W) := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := ((Export.isCofinal_iff_o v).1 hv).exists_factorisation
  have hi' := Canon.IsWeakEquivalence.of_anodyne
    (anodyneExtensions_of_rightAnodyne (hω.preservesRightAnodyne i v q hiq hi))
  have ht' := Canon.IsWeakEquivalence.of_anodyne
    (anodyneExtensions_of_rightAnodyne (hω.preservesRightAnodyne t (𝟙 T) q htq ht))
  have : IsIso ((baseChange.complex ω (𝟙 T)).ι ≫ snd T W) :=
    (baseChange.isPullback ω (𝟙 T)).isIso_fst_of_isIso
  have hmap : ∀ {B B' : SSet.{u}} {π : B ⟶ T} {π' : B' ⟶ T} (g : B ⟶ B') (h : g ≫ π' = π),
      baseChange.map ω g h ≫ (baseChange.complex ω π').ι ≫ snd B' W =
        (baseChange.complex ω π).ι ≫ snd B W := fun g h ↦
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have hid := (Canon.IsWeakEquivalence.of_isIso ((baseChange.complex ω (𝟙 T)).ι ≫ snd T W))
  rw [← hmap t htq] at hid
  rw [← hmap i hiq]
  exact hi'.comp ((Canon.IsWeakEquivalence.comp_iff_right ht').1 hid)

end SSet
