import Canon.DerivedGeometry.SimplicialQCoh
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration

/-!
# Sheaves along identities, on empty prestacks and at points of affine prestacks

Pullback along an identity is the identity on sheaves, the sheaves on a prestack without points
form a point, every prestack receives a map from one without points, and the spectrum of a
simplicial algebra has a simplicial point with that algebra.

## Main results

* `DerivedGeometry.Prestack.fibreMap_qcPullback_id`.
* `DerivedGeometry.Prestack.nonempty_isTerminal_QC_of_isEmpty`, with `exists_hom_of_isEmpty`.
* `DerivedGeometry.Prestack.Spec.exists_simplicialPoint`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  Limits

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Pullback along an identity is the identity on sheaves. -/
theorem fibreMap_qcPullback_id (Y : Prestack k) :
    fibreMap (qcPullback (𝟙 Y)) (qcPullback_proj (𝟙 Y)) (NFin.pt.{u + 1} 1) = 𝟙 _ := by
  rw [← cancel_mono (QC Y).ι, ← cancel_mono (QCTensor Y).ι]
  refine Eq.trans (b := (QC Y).ι ≫ qcPullback (𝟙 Y) ≫ (QCTensor Y).ι) rfl ?_
  rw [show qcPullback (𝟙 Y) ≫ (QCTensor Y).ι = (QCTensor Y).ι ≫
      (MonoidalClosed.pre (simplicialPointsMap (𝟙 Y))).app (simplicialModuleFamily k) ▷
        NFin.{u + 1} from rfl,
    show simplicialPointsMap (𝟙 Y) = 𝟙 _ from rfl, MonoidalClosed.pre_id, NatTrans.id_app,
    MonoidalCategory.id_whiskerRight, Category.comp_id, Category.id_comp]

/-- The sheaves on a prestack without points form a point. -/
theorem nonempty_isTerminal_QC_of_isEmpty (X : Prestack k) (hX : ∀ n, IsEmpty (X.points _⦋n⦌)) :
    Nonempty (IsTerminal (QC X : SSet.{u + 1})) := by
  have huniq : ∀ a b : (QC X : SSet.{u + 1}) ⟶ (QC X : SSet.{u + 1}), a = b := by
    intro a b
    refine (cancel_mono (QC X).ι).1 (coCartesianFamilies_hom_ext ?_ ?_)
    · exact SSet.hom_ext fun d => by ext x; exact (hX d.unop.len).elim x.1.1.1
    · have h : ∀ c : (QC X : SSet.{u + 1}) ⟶ (QC X : SSet.{u + 1}),
          (c ≫ (QC X).ι) ≫ qcProj X = SSet.const (NFin.pt 1) := fun c =>
        (Category.assoc _ _ _).trans
          ((congrArg (c ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
      exact (h a).trans (h b).symm
  let O := SimplicialModuleTuple.freeSheaf PUnit.{u + 1} X
  refine ⟨IsTerminal.ofUniqueHom (fun Z => SSet.const O) fun Z m => ?_⟩
  have h : (𝟙 (QC X : SSet.{u + 1})) = SSet.const O := huniq _ _
  calc m = m ≫ 𝟙 _ := (Category.comp_id m).symm
    _ = SSet.const O := by rw [h, comp_const]

/-- Every prestack receives a map from one without points. -/
theorem exists_hom_of_isEmpty (S : Prestack k) :
    ∃ (X : Prestack k) (_ : X ⟶ S), ∀ n, IsEmpty (X.points _⦋n⦌) := by
  let B : Over (animatedAlgebras k) := Over.mk (⊥ : (animatedAlgebras k).Subcomplex).ι
  have hB : ∀ d, IsEmpty (B.left.obj d) := fun d => ⟨fun x => x.2.elim⟩
  let g : B ⟶ S.obj := Over.homMk
    { app := fun d => ↾fun x => (hB d).elim x
      naturality := fun d _ _ => by ext x; exact (hB d).elim x }
    (SSet.hom_ext fun d => by ext x; exact (hB d).elim x)
  refine ⟨⟨B, ?_⟩, ObjectProperty.homMk g, fun n => hB _⟩
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {f h} sq => ?_⟩
  have v : (Λ[_, i] : SSet.{u + 1}).obj (op ⦋0⦌) :=
    ⟨stdSimplex.obj₀Equiv.symm i, by
      rw [mem_horn_iff]
      intro h
      obtain ⟨j, hj⟩ := exists_ne i
      have := Set.eq_univ_iff_forall.1 h j
      simp [hj] at this
      exact hj this.symm⟩
  exact (f.app _ v).2.elim

/-- The spectrum of a simplicial algebra has a simplicial point with that algebra. -/
theorem Spec.exists_simplicialPoint (B : SimplicialObject (CommAlgCat.{u} k)) :
    ∃ y : (simplicialPointsOf (Spec ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm B))) : SSet.{u + 1}) _⦋0⦌,
      (simplicialPointsOf.algebra _).app _ y = nerveEquiv.symm B :=
  ⟨⟨(Spec.identityPoint _, nerveEquiv.symm B), Spec.proj_identityPoint _⟩, rfl⟩

end DerivedGeometry.Prestack

end
