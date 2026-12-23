/-
Descent along diagrams of embeddings over a B-manifold.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.EmbeddedDiagram
import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.RightFibrationCylinders

/-!
# Descent along diagrams of embeddings

For a functor left Kan extended from disks, a diagram of objects over a `B`-manifold by
embeddings, with a member around each finite set of points and weakly contractible sets of
members around a common set of points, has colimit the value at the manifold.

## Main results

* `BManifold.isColimitCocone_of_isByEmbeddings`

See more: Ayala, Francis, Tanaka, *Factorization homology of stratified spaces*, Lemma 2.25.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet Topology InfinityCat Set
open TopologicalSpace (Opens)
open Limits (terminal)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]
  {F : mfldTensor B P ⟶ V} [IsManifoldProperty P] [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (SimplicialCategory.sHom X Y)]
  [∀ X Y : ConicallySmoothStratifiedSpace, KanComplex (embeddingSpace X Y)]
  {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌} {T : Type 1} [Category.{1} T]

/-- **Descent along a diagram of embeddings.** -/
theorem isColimitCocone_of_isByEmbeddings (hF : F ≫ q = mfldTensor.proj B P)
    (hlan : IsLeftKanExtendedFromDisks B q F)
    (d : nerve T ⟶ altSliceOver (SSet.yonedaEquiv.symm M))
    (hd : IsByEmbeddings B ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
      (underlying (mfldTensor.proj B P)).ι))
    (hcov : ∀ A : Set (Points M), A.Finite →
      ∃ t : T, A ⊆ overRange M (d.app _ (nerveEquiv.symm t)))
    (hcontr : ∀ A : Set (Points M), (∃ t : T, A ⊆ overRange M (d.app _ (nerveEquiv.symm t))) →
      Canon.IsWeakEquivalence (terminal.from (CategoryTheory.nerve
        (ObjectProperty.FullSubcategory fun t : T =>
          A ⊆ overRange M (d.app _ (nerveEquiv.symm t)))))) :
    IsColimitCocone ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ underlyingMap F hF)
      ((underlyingMap F hF).app _ M) := by
  have := quasicategory_underlying B P
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q _
  have hπ := underlyingMember_isRightFibration B P
  obtain ⟨W, hW, hcone⟩ := exists_models_of_isByEmbeddings d hd
  obtain ⟨Φ, hΦM, hΦ⟩ := RightFibrationCover.exists_lift_chains (C := SnglrInfty) hπ
    (Model.diagram (memberObj M)) Model.le_self M (underlyingMember_eq_objectVertex M)
  let G := underlyingMap F hF
  let U : T → Opens (memberObj M).space.carrier := fun t => (W.obj t).image
  let ℬ : Set (Model (memberObj M)) := Model.diskModels (range U)
  have hcyl : IsColimitCylinder
      (coneChain W (Model.self (memberObj M)) (fun t => Model.le_self (W.obj t)) ≫ Φ ≫ G)
      ((Φ ≫ G).app _ (elementVertex (Model.self (memberObj M)))) := by
    refine (isColimitCylinder_coneChain_iff (f := W) (B := ℬ) (fun t => Model.le_self _)
      (fun b _ => Model.le_self b) (Φ ≫ G) (fun t => ?_) ?_).2 ?_
    · have e : {b | b ∈ ℬ ∧ b ≤ W.obj t} = Model.diskModels {U t} := by
        ext b
        constructor
        · rintro ⟨⟨c, ⟨hc, -⟩, rfl⟩, hle⟩
          exact ⟨c, ⟨hc, U t, rfl, Model.ofOpens_le.1 hle⟩, rfl⟩
        · rintro ⟨c, ⟨hc, _, rfl, hcU⟩, rfl⟩
          exact ⟨⟨c, ⟨hc, U t, mem_range_self t, hcU⟩, rfl⟩, Model.ofOpens_le.2 hcU⟩
      have h' := isColimitCylinder_diskModels hF hlan hΦ (W.obj t) {U t}
        (fun U' hU => (mem_singleton_iff.1 hU).le) fun A _ hA => ⟨U t, rfl, hA⟩
      have aux : ∀ (S : Set (Model (memberObj M))) (hS : ∀ b ∈ S, b ≤ W.obj t),
          S = Model.diskModels {U t} → IsColimitCylinder
            (coneChain (partIncl S) (W.obj t) (fun b : S => hS b.1 b.2) ≫ Φ ≫ G)
            ((Φ ≫ G).app _ (elementVertex (W.obj t))) := fun S hS hS' => by
        subst hS'
        exact h'
      exact aux _ (fun b hb => hb.2) e
    · rintro b ⟨c, ⟨-, _, ⟨t₀, rfl⟩, hct⟩, rfl⟩
      have e : (fun t : T => Model.ofOpens c ≤ W.obj t) = fun t =>
          memberPoint M '' (c : Set (memberObj M).space.carrier) ⊆
            overRange M (d.app _ (nerveEquiv.symm t)) := by
        refine funext fun t => propext ⟨fun h => ?_, fun h => ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          exact (hW t x).2 (Model.ofOpens_le.1 h hx)
        · exact Model.ofOpens_le.2 fun x hx => (hW t x).1 (h (mem_image_of_mem _ hx))
      rw [e]
      refine hcontr _ ⟨t₀, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (hW t₀ x).2 (hct hx)
    · refine isColimitCylinder_diskModels hF hlan hΦ (Model.self _) (range U)
        (fun U' _ => Model.image_self (M := memberObj M) ▸ le_top) fun A hA _ => ?_
      obtain ⟨t, ht⟩ := hcov _ (hA.image (memberPoint M))
      exact ⟨_, ⟨t, rfl⟩, fun x hx => (hW t x).1 (ht (mem_image_of_mem _ hx))⟩
  have hπ' : InfinityCat.IsRightFibration (underlyingMember B P) :=
    (Export.isRightFibration_iff_o _).2 hπ
  let K : nerve T ⊗ Δ[1] ⟶ (underlying (mfldTensor.proj B P) : SSet.{1}) :=
    coneChain W (Model.self (memberObj M)) (fun t => Model.le_self (W.obj t)) ≫ Φ
  let K' : nerve T ⊗ Δ[1] ⟶ (underlying (mfldTensor.proj B P) : SSet.{1}) :=
    (d ▷ Δ[1]) ≫ altSliceOver.cocone M
  have hKK : K ≫ underlyingMember B P = K' ≫ underlyingMember B P :=
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun p =>
      (hΦ m _).trans (ConcreteCategory.congr_hom (congr_app hcone m) p).symm
  have hK : ι₁ ≫ K = SSet.const M := by
    rw [ι₁_coneChain_comp, hΦM]
  have hK' : ι₁ ≫ K' = SSet.const M := by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, SSet.comp_const]
  have hKcol : IsColimitCylinder (K ≫ G) (G.app _ M) := by
    rw [NatTrans.comp_app, CategoryTheory.comp_apply, hΦM] at hcyl
    simpa only [K, Category.assoc] using hcyl
  refine isColimitCocone_iff_isColimitCylinder.2 ?_
  have h' := (SSet.IsColimitCylinder.comp_iff_of_rightFibration hπ' hKK hK hK' G).1 hKcol
  simpa only [K', Category.assoc] using h'

end BManifold

end
