/-
Sifted simplicial sets: products, retracts and full subcomplexes.
-/
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Factorisation
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FullSubcomplexFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedTransfer

/-!
# Sifted shapes

Cofinal maps are closed under products, as right anodyne maps are.  So finite products of sifted
simplicial sets are sifted.  The inclusion of a full subcomplex which meets every equivalence
class of a quasicategory is right anodyne.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.3 and Definition 5.5.8.1.

## Main results

* `SSet.IsCofinal.tensorHom`
* `SSet.IsSifted_o.tensor`, `SSet.IsSifted_o.pi`
* `SSet.rightAnodyne_piMap`
* `SSet.rightAnodyne_fullSubcomplex_ι`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

namespace SSet

variable {S S' T T' K K' : SSet.{u}}

/-- A product of two cofinal maps is cofinal. -/
theorem IsCofinal.tensorHom {f : S ⟶ T} (hf : IsCofinal f) {g : S' ⟶ T'} (hg : IsCofinal g) :
    IsCofinal (f ⊗ₘ g) := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := hf.exists_factorisation
  obtain ⟨Z', i', q', t', hi', ht', hiq', htq'⟩ := hg.exists_factorisation
  have hq : IsCofinal (q ⊗ₘ q') :=
    (isCofinal_of_rightAnodyne (rightAnodyne_tensorHom ht ht')).of_comp (by
      rw [tensorHom_comp_tensorHom, htq, htq', id_tensorHom_id]
      exact isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _))
  have h := (isCofinal_of_rightAnodyne (rightAnodyne_tensorHom hi hi')).comp hq
  rwa [tensorHom_comp_tensorHom, hiq, hiq'] at h

/-- A simplicial set isomorphic to a sifted one is sifted. -/
theorem IsSifted_o.of_isIso (hK : IsSifted_o K) (f : K ⟶ K') [IsIso f] : IsSifted_o K' :=
  .of_rightAnodyne (rightAnodyne.of_isIso f) hK

/-- The product of two sifted simplicial sets is sifted. -/
theorem IsSifted_o.tensor (hK : IsSifted_o K) (hK' : IsSifted_o K') : IsSifted_o (K ⊗ K') := by
  refine ⟨⟨(hK.1.some, hK'.1.some)⟩, ?_⟩
  let σ : (K ⊗ K) ⊗ (K' ⊗ K') ⟶ (K ⊗ K') ⊗ (K ⊗ K') :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _))
      (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _))
  let σ' : (K ⊗ K') ⊗ (K ⊗ K') ⟶ (K ⊗ K) ⊗ (K' ⊗ K') :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _))
      (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _))
  have : IsIso σ := ⟨σ', SSet.hom_ext fun _ ↦ rfl, SSet.hom_ext fun _ ↦ rfl⟩
  have e : lift (𝟙 (K ⊗ K')) (𝟙 _) = (lift (𝟙 K) (𝟙 K) ⊗ₘ lift (𝟙 K') (𝟙 K')) ≫ σ :=
    SSet.hom_ext fun _ ↦ rfl
  rw [e]
  exact (hK.2.tensorHom hK'.2).comp (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso σ))

/-- The point is sifted. -/
theorem isSifted_of_isTerminal (hK : IsTerminal K) : IsSifted_o K := by
  refine ⟨⟨(hK.from (Δ[0] : SSet.{u})).app _ (yonedaEquiv (𝟙 _))⟩, ?_⟩
  have : IsIso (lift (𝟙 K) (𝟙 K)) := ⟨fst K K, CartesianMonoidalCategory.lift_fst _ _,
    CartesianMonoidalCategory.hom_ext _ _ (hK.hom_ext _ _) (hK.hom_ext _ _)⟩
  exact isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _)

/-- A product of `n + 1` simplicial sets is that of the first and the product of the others. -/
theorem isIso_pi_lift_cases {n : ℕ} (L : Fin (n + 1) → SSet.{u}) :
    IsIso (Pi.lift (Fin.cases (fst _ _) fun i ↦ snd _ _ ≫ Pi.π (fun i : Fin n ↦ L i.succ) i) :
      L 0 ⊗ ∏ᶜ (fun i : Fin n ↦ L i.succ) ⟶ ∏ᶜ L) := by
  refine ⟨lift (Pi.π L 0) (Pi.lift fun i ↦ Pi.π L i.succ), ?_, Pi.hom_ext _ _ fun i ↦ ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · rw [Category.id_comp, Category.assoc, CartesianMonoidalCategory.lift_snd]
      exact Pi.hom_ext _ _ fun i ↦ by simp
  · cases i using Fin.cases with
    | zero => simp
    | succ i => simp

/-- A finite product of sifted simplicial sets is sifted. -/
theorem IsSifted_o.pi : ∀ {n : ℕ} (L : Fin n → SSet.{u}), (∀ i, IsSifted_o (L i)) →
    IsSifted_o (∏ᶜ L) := by
  intro n
  induction n with
  | zero =>
    intro L _
    exact isSifted_of_isTerminal
      (IsTerminal.ofUniqueHom (fun X ↦ Pi.lift fun i ↦ i.elim0) fun _ _ ↦
        Pi.hom_ext _ _ fun i ↦ i.elim0)
  | succ n ih =>
    intro L hL
    have := isIso_pi_lift_cases L
    exact ((hL 0).tensor (ih _ fun i ↦ hL i.succ)).of_isIso
      (Pi.lift (Fin.cases (fst _ _) fun i ↦ snd _ _ ≫ Pi.π (fun i : Fin n ↦ L i.succ) i))

/-- A finite product of right anodyne maps is right anodyne. -/
theorem rightAnodyne_piMap : ∀ {n : ℕ} {L L' : Fin n → SSet.{u}} (g : ∀ i, L i ⟶ L' i),
    (∀ i, rightAnodyne (g i)) → rightAnodyne (Limits.Pi.map g) := by
  intro n
  induction n with
  | zero =>
    intro L L' g _
    have : IsIso (Limits.Pi.map g) := ⟨Pi.lift fun i ↦ i.elim0, Pi.hom_ext _ _ fun i ↦ i.elim0,
      Pi.hom_ext _ _ fun i ↦ i.elim0⟩
    exact rightAnodyne.of_isIso _
  | succ n ih =>
    intro L L' g hg
    have := isIso_pi_lift_cases L
    have := isIso_pi_lift_cases L'
    let φ := fun M : Fin (n + 1) → SSet.{u} ↦ (Pi.lift
      (Fin.cases (fst _ _) fun i ↦ snd _ _ ≫ Pi.π (fun i : Fin n ↦ M i.succ) i) :
      M 0 ⊗ ∏ᶜ (fun i : Fin n ↦ M i.succ) ⟶ ∏ᶜ M)
    have e : φ L ≫ Limits.Pi.map g =
        (g 0 ⊗ₘ Limits.Pi.map fun i : Fin n ↦ g i.succ) ≫ φ L' := by
      refine Pi.hom_ext _ _ fun i ↦ ?_
      cases i using Fin.cases with
      | zero => simp [φ]
      | succ i => simp [φ]
    rw [show Limits.Pi.map g = inv (φ L) ≫ φ L ≫ Limits.Pi.map g by simp, e]
    exact rightAnodyne.comp_mem _ _ (rightAnodyne.of_isIso _)
      (rightAnodyne.comp_mem _ _ (rightAnodyne_tensorHom (hg 0) (ih _ fun i ↦ hg i.succ))
        (rightAnodyne.of_isIso _))

variable {P : K _⦋0⦌ → Prop}

/-- The inclusion of a full subcomplex with a vertex equivalent to every vertex is right
anodyne. -/
theorem rightAnodyne_fullSubcomplex_ι [Quasicategory K]
    (hP : ∀ v, ∃ (w : K _⦋0⦌) (e : Edge v w), P w ∧ IsEquivalenceEdge_o e) :
    rightAnodyne (K.fullSubcomplex_o P).ι := by
  obtain ⟨r, r₀, hr⟩ := exists_deformation_fullSubcomplex hP
  exact rightAnodyne_of_deformation _ r r₀ hr

end SSet
