/-
Maps extended from a full part form families that extend from it.
-/
import Canon.Bridge.Proofs.InfinityCat.BalancedRestriction.FullPart
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ExtendedColimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Restriction
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ExtendedFamilies

/-!
# Families extend from a full part by colimits

Let `P` be a property of the vertices of a quasicategory `X`.  Families of maps on the full part
on `P` whose diagrams on the slices have colimits extend to families of maps on `X` that are
pointwise left extended from the part, given extensions being kept (Lurie, *Higher topos theory*,
4.3.2.15).

## Main results

* `FieldTheoryResults.DefectTriple.isExtendedAt_of_invertible`: invariance under invertible homotopies.
* `FieldTheoryResults.DefectTriple.extends_fullSubcomplex`: the extensions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat
open SSet (homOfVertex diagramVertex)
open InfinityCat.KanExtensions (IsExtendedAt HasColimitsAlong sliceProj sliceCylinder)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X E : SSet.{u}} [Quasicategory E] (P : X _⦋0⦌ → Prop)

/-- Extension at a vertex passes along homotopies with invertible components. -/
theorem isExtendedAt_of_invertible (H : X ⊗ Δ[1] ⟶ E) {x : X _⦋0⦌}
    (h : IsExtendedAt P (ι₀ ≫ H) x)
    (hH : ∀ y, E.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H))) :
    IsExtendedAt P (ι₁ ≫ H) x :=
  isColimitCocone_iff_isColimitCylinder.1
    ((isColimitCocone_comp_iff_of_areNaturallyEquivalent
      ⟨H, rfl, rfl, fun y => (isInvertibleEdge_iff_edge (Edge.mk' _)).2 (hH y)⟩
      (KanExtensions.ι₁_sliceCylinder P x)).1 (isColimitCocone_iff_isColimitCylinder.2 h))

variable [Quasicategory X]

/-- **Families extend from a full part** by pointwise colimits. -/
theorem extends_fullSubcomplex :
    ExtendsFamilies (SSet.fullSubcomplex_o X P).ι (fun G : X ⟶ E => ∀ x, IsExtendedAt P G x)
      (fun F => HasColimitsAlong (SSet.fullSubcomplex_o X P).ι F) := by
  intro T₀ T i _ f₀ f₁ hc h₀ h₁
  let U := (SSet.fullSubcomplex_o X P : SSet.{u})
  let j : U ⟶ X := (SSet.fullSubcomplex_o X P).ι
  have : Quasicategory U := FullPart.quasicategory P
  let Q : Set (((ihom X).obj E) _⦋0⦌) := {v | ∀ x, IsExtendedAt P (homOfVertex v) x}
  let Q' : Set (((ihom U).obj E) _⦋0⦌) := {v | HasColimitsAlong j (homOfVertex v)}
  have hff : InfinityCat.IsFullyFaithful j := FullPart.isFullyFaithful_ι P
  obtain ⟨R, hR, hRe⟩ := exists_isEquivalence_restriction_of_extended j Q Q'
    (fun v hv => by
      rw [Set.mem_ofPred_eq, SSet.homOfVertex_pre_app_vertex, FullPart.hasColimitsAlong_iff]
      exact fun x => ⟨_, _, by
        rw [← Category.assoc, KanExtensions.ι₀_sliceCylinder, Category.assoc], hv x⟩)
    (fun v hv => hv) (fun K hK => KanExtensions.isInvertibleTransformation_toBase hff K hK)
    (fun K hK _ x => by
      rw [SSet.homOfVertex_diagramVertex_eq]
      exact (FullPart.isExtendedAt_iff_commaCone P _ x).2
        (KanExtensions.isColimitCylinder_commaCone_comp hff K hK x))
    (fun v hv x => (FullPart.isExtendedAt_collage_iff P _ x).2 (hv x))
  have hpre := isIsofibration_pre (Y := E) j
  have : InnerFibration ((InfinityCat.fullSubcomplex _ Q).ι ≫ (pre j).app E) :=
    (innerFibration_iff _).2 (innerFibrations.comp_mem _ _
      ((innerFibration_iff _).1 (innerFibration_fullSubcomplex_ι _))
      ((innerFibration_iff _).1 hpre.2.2.1))
  have : InnerFibration R := by
    have : InnerFibration (R ≫ (InfinityCat.fullSubcomplex _ Q').ι) := by rw [hR]; infer_instance
    exact innerFibration_of_comp_mono R (InfinityCat.fullSubcomplex _ Q').ι
  have hlift : ∀ (w : (InfinityCat.fullSubcomplex ((ihom X).obj E) Q : SSet.{u}) _⦋0⦌)
      (e : (InfinityCat.fullSubcomplex ((ihom U).obj E) Q' : SSet.{u}) _⦋1⦌),
      (InfinityCat.fullSubcomplex ((ihom U).obj E) Q' : SSet.{u}).δ 1 e = R.app _ w →
      (InfinityCat.fullSubcomplex ((ihom U).obj E) Q' : SSet.{u}).IsInvertibleEdge e →
      ∃ e' : (InfinityCat.fullSubcomplex ((ihom X).obj E) Q : SSet.{u}) _⦋1⦌,
        (InfinityCat.fullSubcomplex ((ihom X).obj E) Q : SSet.{u}).δ 1 e' = w ∧
          R.app _ e' = e := fun w e he ⟨I⟩ => by
    have hval := fun {d : SimplexCategoryᵒᵖ} z =>
      ConcreteCategory.congr_hom (NatTrans.congr_app hR d) z
    let e' := Edge.mk (x₀ := ((pre j).app E).app _ w.1) e.1
      ((congrArg Subtype.val he).trans (hval w)) rfl
    obtain ⟨v, e₁, hinv, he₁⟩ := hpre.2.2.2 w.1 _ e'
      ⟨((I.map (InfinityCat.fullSubcomplex _ Q').ι).ofEq rfl)⟩
    have hv : v ∈ Q := fun x => by
      obtain ⟨I₁⟩ := hinv
      let H : X ⊗ Δ[1] ⟶ E := uncurry (SSet.yonedaEquiv.symm e₁.edge)
      have hend : ∀ (k : Fin 2) (u : ((ihom X).obj E) _⦋0⦌),
          ((ihom X).obj E).δ k.rev e₁.edge = u →
          lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ H = homOfVertex u := by
        intro k u hu
        subst hu
        rw [SSet.homOfVertex, ← yonedaEquiv_symm_δ, uncurry_natural_left,
          lift_whiskerLeft_assoc]
        refine congrArg (fun f => lift (𝟙 X) f ≫ H) ?_
        refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
        refine SSet.stdSimplex.ext _ _ fun _ => ?_
        fin_cases k <;> rfl
      have hw := (vertex_mem_fullSubcomplex_iff _).1 w.2 x
      rw [← hend 0 w.1 e₁.src_eq] at hw
      have := isExtendedAt_of_invertible P H hw fun y => by
        rw [component_uncurry]
        exact LocalizationExistence.isInvertibleEdge_app _ ⟨I₁.ofEq rfl⟩
      rwa [← hend 1 v e₁.tgt_eq]
    refine ⟨⟨e₁.edge, mem_fullSubcomplex_of_edge e₁
      ((vertex_mem_fullSubcomplex_iff _).1 w.2) hv⟩, ?_, ?_⟩
    · exact Subtype.ext e₁.src_eq
    · exact Subtype.ext ((hval _).trans he₁)
  have hRt : SSet.trivialFibrations R := by
    rw [SSet.trivialFibrations, rlp_monomorphisms]
    intro A B f hf
    obtain ⟨n⟩ := hf
    refine ⟨fun {a τ} sq => ?_⟩
    obtain ⟨σ, hσ, hστ⟩ := hRe.exists_lift_boundary hlift a τ sq.w
    exact ⟨⟨⟨σ, hσ, hστ⟩⟩⟩
  -- the lift
  have hmem : ∀ {W A : SSet.{u}} (S : Set (((ihom A).obj E) _⦋0⦌)) (g : A ⊗ W ⟶ E),
      (∀ t, diagramVertex (lift (𝟙 A) (SSet.const t) ≫ g) ∈ S) →
      Subcomplex.range (curry g) ≤ InfinityCat.fullSubcomplex _ S := fun S g hg =>
    range_le_fullSubcomplex _ fun t => by
      have e : homOfVertex ((curry g).app _ t) = lift (𝟙 _) (SSet.const t) ≫ g :=
        homOfVertex_curry_app g t
      have := hg t
      rwa [← e, SSet.diagramVertex_homOfVertex_eq] at this
  let a := Subcomplex.lift (curry f₀) (hmem Q f₀ fun t x => by
    rw [SSet.homOfVertex_diagramVertex_eq]; exact h₀ t x)
  let b := Subcomplex.lift (curry f₁) (hmem Q' f₁ fun t => by
    rw [Set.mem_ofPred_eq, SSet.homOfVertex_diagramVertex_eq]; exact h₁ t)
  have sq : CommSq a i R b := ⟨by
    rw [← cancel_mono (InfinityCat.fullSubcomplex _ Q').ι, Category.assoc, Category.assoc, hR,
      Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, hc, uncurry_natural_left, uncurry_curry]⟩
  have := hRt i (MorphismProperty.monomorphisms.infer_property _)
  let g : X ⊗ T ⟶ E := uncurry (sq.lift ≫ (InfinityCat.fullSubcomplex _ Q).ι)
  refine ⟨g, ?_, ?_, fun t => ?_⟩
  · rw [← uncurry_pre_app, Category.assoc, ← hR, reassoc_of% sq.fac_right, Subcomplex.lift_ι,
      uncurry_curry]
  · rw [← uncurry_natural_left, reassoc_of% sq.fac_left, Subcomplex.lift_ι, uncurry_curry]
  · have hg : lift (𝟙 X) (SSet.const t) ≫ g = homOfVertex ((sq.lift.app _ t).1) := by
      refine (homOfVertex_curry_app g t).symm.trans ?_
      rw [curry_uncurry]
      rfl
    intro x
    rw [hg]
    exact (vertex_mem_fullSubcomplex_iff _).1 (sq.lift.app _ t).2 x

end FieldTheoryResults.DefectTriple

end
