/-
Kirby-coloured Khovanov homology and skein lasagna modules: the proof.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.ColouredValues
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Invariant.Assembly
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Discharge
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.SatelliteDegrees
import Canon.FoamCategories.Kirby.LasagnaModule.Statements
import Canon.Lemmas.KhovanovStudies.SkeinClasses

/-!
# Kirby-coloured homology and the skein lasagna module of a 2-handlebody: the proof

Colouring by halves gives cabled homology, which the two-handle formula carries onto the part of
the module of its class; turning pairs of parallels moves that class by even vectors and shifts the
degrees by half the difference of the linking forms.

## Main results

* `FoamCat.KirbyColour.kirbyColouredKhR_eq_skeinModule_proved`: the theorem.
-/

open AlgebraicTopology CategoryTheory Lasagna
open scoped Manifold ContDiff Matrix
open Metric

noncomputable section

namespace FoamCat.KirbyColour

/-- Kirby-coloured Khovanov homology is the skein lasagna module, class by class.

Route: the source's argument.  The functorial `gl₂` homology of links in `S³` that it cites is
`KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra`; the properties of its values and maps that
the argument uses are `Lasagna.GlTwo.isKhRTwo_of_isFoamKhRAlgebra`.  That the braid group acts on
the homology of a cable through the symmetric group (Grigsby, Licata and Wehrli) is
`Lasagna.Theory.IsKhRTwo.factorsThroughSymmetricGroups`.  The homology of a framed link in given
colours is `exists_isColouredKhR`.  The Manolescu–Neithalath two-handle formula is
`IsHandleMaps.exists_isHandleCoordinates_equiv_of_isKhRTwo`; the colimit at halves of the Kirby
colour is compared with cabled homology in `IsColouredKhR.nonempty_equiv_cabled`, through shells on
cables; the classes outside `{0, 1}ⁿ`, only remarked on in the source, follow from
`hasPeriodicity_isKhRTwo`. -/
theorem kirbyColouredKhR_eq_skeinModule_proved (k : Type) [Field k] [CharZero k] :
    (∃ A : Theory.{0} k 2, IsFoamKhRAlgebra A) ∧
    ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (∃ (T : Knot.Tube L.toLink) (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
          (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
          (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
          (η : Fin n → ℂ × ℂ → W),
          L.IsFramedBy T ∧ IsHandleMaps o T g η) ∧
      ∀ A : Theory.{0} k 2, IsFoamKhRAlgebra A →
      (∃ H, IsColouredKhR A L (fun _ => kirbyColour k) H) ∧
      (∀ a : Fin n → Fin 2, ∃ H, IsColouredKhR A L (fun i => kirbyColourPart k (a i).val) H) ∧
      ∀ (T : Knot.Tube L.toLink) (W : Type) [TopologicalSpace W] [T2Space W]
        [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
        (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
        (η : Fin n → ℂ × ℂ → W),
        L.IsFramedBy T → IsHandleMaps o T g η →
        ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin n → ℤ),
          IsHandleCoordinates o g η T κ ∧
          let S : (Fin n → ℤ) → ℤ × ℤ → Submodule k _ := fun x p =>
            SkeinModule.classPiece o A (κ.symm x) ⊓
              SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p
          let w : (Fin n → ℤ) → ℤ := fun x => x ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ x)
          (iSupIndep (fun x : (Fin n → ℤ) × (ℤ × ℤ) => S x.1 x.2) ∧
            (⨆ x : (Fin n → ℤ) × (ℤ × ℤ), S x.1 x.2) = ⊤) ∧
          (∀ (a : Fin n → Fin 2) (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)),
            IsColouredKhR A L (fun i => kirbyColourPart k (a i).val) H →
            ∀ p, Nonempty (H p ≃ₗ[k] ↥(S (fun i => (a i).val) p))) ∧
          (∀ H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
            IsColouredKhR A L (fun _ => kirbyColour k) H →
            ∀ p, Nonempty (H p ≃ₗ[k] ((a : Fin n → Fin 2) → ↥(S (fun i => (a i).val) p)))) ∧
          ∃ s : (Fin n → ℤ) → ℤ, (∀ x, 2 * s x = w x - w fun i => x i % 2) ∧
            (∀ x h q, Nonempty (↥(S x (h, q)) ≃ₗ[k]
              ↥(S (fun i => x i % 2) (h + s x, q - s x)))) ∧
            ∀ H : (Fin n → ℤ) → GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
              (∀ x, IsColouredKhR A L (fun i => kirbyColourPart k (x i % 2).toNat) (H x)) →
              ∀ h q, Nonempty
                (↥(SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) (h, q)) ≃ₗ[k]
                  DirectSum (Fin n → ℤ) fun x => H x (h + s x, q - s x)) := by
  refine ⟨KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra le_rfl, fun n L => ?_⟩
  obtain ⟨T₀, -, hT₀⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨W₀, _, _, _, _, o₀, g₀, η₀, h₀⟩ := exists_isHandleMaps T₀
  refine ⟨⟨T₀, W₀, _, inferInstance, _, inferInstance, o₀, g₀, η₀, hT₀, h₀⟩, fun A hA =>
    ⟨exists_isColouredKhR hA L _, fun a => exists_isColouredKhR hA L _, ?_⟩⟩
  intro T W _ _ _ _ o g η hT h
  have values : A.IsKhRTwo := GlTwo.isKhRTwo_of_isFoamKhRAlgebra hA
  have core : HasCoreEquiv A T o g η := h.exists_isHandleCoordinates_equiv_of_isKhRTwo values
  obtain ⟨κ, hκ, -⟩ := id core
  refine ⟨κ, hκ, ?_⟩
  intro S w
  have parities : ∀ (a : Fin n → Fin 2) (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)),
      IsColouredKhR A L (fun i => kirbyColourPart k (a i).val) H →
      ∀ p, Nonempty (H p ≃ₗ[k] ↥(S (fun i => ((a i).val : ℤ)) p)) := fun a H hH p => by
    obtain ⟨cable⟩ := hH.nonempty_equiv_cabled hT p
    obtain ⟨handle⟩ := nonempty_equiv_gradedPiece core.hasTwoHandleEquiv hκ
      (fun i => ((a i).val : ℤ)) p
    exact ⟨cable.trans handle⟩
  have hι : Function.Injective fun x : (Fin n → ℤ) × (ℤ × ℤ) => (κ.symm x.1, x.2) :=
    κ.symm.injective.prodMap Function.injective_id
  have span : (⨆ x : (Fin n → ℤ) × (ℤ × ℤ), S x.1 x.2) = ⊤ := by
    refine le_antisymm le_top (SkeinModule.iSup_classPiece_inf_gradedPiece.ge.trans
      (iSup_le fun z => le_iSup_of_le (κ z.1, z.2) ?_))
    simp only [S, LinearEquiv.symm_apply_apply, le_refl]
  have indep : iSupIndep (fun x : (Fin n → ℤ) × (ℤ × ℤ) => S x.1 x.2) := by
    have all := (SkeinModule.iSupIndep_classPiece_inf_gradedPiece (o := o) (A := A)).comp hι
    rw [Function.comp_def] at all
    exact all
  have hmod : ∀ (x : Fin n → ℤ) i, (2 : ℤ) ∣ x i - x i % 2 := fun x i => Int.dvd_self_sub_emod
  choose s hs using fun x => two_dvd_form_sub (L := L) (hmod x)
  have hform : ∀ x : Fin n → ℤ,
      formDegree L x = formDegree L (fun i => x i % 2) + (s x, -s x) := fun x => by
    have e : x ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ x) = w (fun i => x i % 2) + s x * 2 := by
      linarith [hs x]
    simp only [formDegree, e, Int.add_mul_ediv_right _ _ two_ne_zero, w, Prod.mk_add_mk, neg_add]
  have turns : ∀ x h q, Nonempty (↥(S x (h, q)) ≃ₗ[k]
      ↥(S (fun i => x i % 2) (h + s x, q - s x))) := fun x h q => by
    obtain ⟨turn⟩ := hasPeriodicity_isKhRTwo values L T hT x (fun i => x i % 2) (hmod x)
      ((h, q) + formDegree L x)
    obtain ⟨handle⟩ := nonempty_equiv_gradedPiece core.hasTwoHandleEquiv hκ x (h, q)
    obtain ⟨handle'⟩ := nonempty_equiv_gradedPiece core.hasTwoHandleEquiv hκ
      (fun i => x i % 2) (h + s x, q - s x)
    refine ⟨handle.symm.trans ((LinearEquiv.ofEq _ _ (by rw [add_sub_cancel_right])).trans
      (turn.trans ((LinearEquiv.ofEq _ _ (congrArg _ ?_)).trans handle')))⟩
    rw [hform x, ← add_assoc, add_right_comm, add_sub_cancel_right, Prod.mk_add_mk,
      ← sub_eq_add_neg]
  refine ⟨⟨indep, span⟩, parities, fun H hH p => ?_, s, fun x => (hs x).symm, turns,
    fun H hH h q => ?_⟩
  · obtain ⟨G, hG, sum⟩ := hH.exists_halves
    obtain ⟨e⟩ := sum p
    exact ⟨e.trans (LinearEquiv.piCongrRight fun a => (parities a (G a) (hG a) p).some)⟩
  · obtain ⟨e⟩ := KhovanovStudies.nonempty_gradedPiece_equiv_classes (A := A) (o := o)
      κ.symm.toEquiv (h, q)
    have part : ∀ x, Nonempty (↥(S x (h, q)) ≃ₗ[k] H x (h + s x, q - s x)) := fun x => by
      have hx : ∀ i, ((x i % 2).toNat : ℤ) = x i % 2 := fun i =>
        Int.toNat_of_nonneg (Int.emod_nonneg _ two_ne_zero)
      obtain ⟨e'⟩ := parities
        (fun i => ⟨(x i % 2).toNat, by have := Int.emod_lt_of_pos (x i) two_pos; omega⟩) (H x)
        (hH x) (h + s x, q - s x)
      obtain ⟨t⟩ := turns x h q
      exact ⟨t.trans ((LinearEquiv.ofEq _ _ (by simp only [hx])).trans e'.symm)⟩
    exact ⟨e.trans (DFinsupp.mapRange.linearEquiv fun x => (part x).some)⟩

end FoamCat.KirbyColour

end
