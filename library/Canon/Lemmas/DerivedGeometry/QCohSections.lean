import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.FinPointedQuasicategory
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Quasi-coherent sheaves as sections of the modules over the points

The modules over the points of a prestack are the base change of the module family along the
algebras of the points at `⟨1⟩`, and quasi-coherent sheaves are their coCartesian sections,
compatibly with the evaluations.  So any equivalence of an infinity-category with these sections,
natural at each point, gives one with quasi-coherent sheaves.

## Main results

* `InfinityCat.exists_isIso_coCartesianSections_fibre`: sections over a parameter are a fibre.
* `DerivedGeometry.Prestack.isPullback_modulesOverPoints`: the base change.
* `DerivedGeometry.Prestack.exists_isEquivalence_qcoh_of_sections`: transfer to sheaves.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace InfinityCat

variable {X B T K : SSet.{u}}

/-- The coCartesian sections over one parameter are the fibre of all coCartesian sections at it,
compatibly with evaluation. -/
theorem exists_isIso_coCartesianSections_fibre (q : X ⟶ B) (g : K ⊗ T ⟶ B) (v : T _⦋0⦌) :
    ∃ χ : (coCartesianSections q (K ◁ SSet.const v ≫ g : K ⊗ (Δ[0] : SSet.{u}) ⟶ B) : SSet.{u}) ⟶
        (fibre (coCartesianSectionsProj q g) v : SSet.{u}),
      IsIso χ ∧ ∀ k, χ ≫ (fibre _ v).ι ≫ coCartesianSectionsEval q g k =
        coCartesianSectionsEval q (K ◁ SSet.const v ≫ g) k := by
  let c : (Δ[0] : SSet.{u}) ⟶ T := SSet.const v
  let f := (coCartesianSections q (K ◁ c ≫ g)).ι ≫ (ihom K).obj X ◁ c
  have hr : Subcomplex.range f ≤ coCartesianSections q g := by
    rintro d _ ⟨x, rfl⟩
    refine ⟨?_, fun w e => x.2.2 w e⟩
    have h := x.2.1
    rw [MonoidalClosed.curry_natural_left] at h
    exact h
  have hf : Subcomplex.range (Subcomplex.lift f hr) ≤ fibre (coCartesianSectionsProj q g) v :=
    range_le_fibre _ v _ (by
      rw [coCartesianSectionsProj, Subcomplex.lift_ι_assoc, Category.assoc, whiskerLeft_snd,
        ← Category.assoc, comp_const])
  refine ⟨Subcomplex.lift (Subcomplex.lift f hr) hf, ?_, fun k => ?_⟩
  · suffices ∀ d, Function.Bijective ((Subcomplex.lift (Subcomplex.lift f hr) hf).app d) by
      have : ∀ d, IsIso ((Subcomplex.lift (Subcomplex.lift f hr) hf).app d) := fun d =>
        (isIso_iff_bijective _).2 (this d)
      exact NatIso.isIso_of_isIso_app _
    intro d
    refine ⟨fun a b h => Subtype.ext (Prod.ext (congrArg (fun z => z.1.1.1) h :)
      (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))), fun b => ?_⟩
    let z : (Δ[0] : SSet.{u}).obj d := (SSet.stdSimplex.isTerminalObj₀.from _).app d b
    have hb : b.1.1.2 = c.app d z :=
      congrArg (fun φ : (fibre (coCartesianSectionsProj q g) v : SSet.{u}) ⟶ T => φ.app d b)
        ((fibre_ι_comp _ v).trans (comp_const (SSet.stdSimplex.isTerminalObj₀.from _) v).symm)
    refine ⟨⟨(b.1.1.1, z), ?_, fun w e => b.1.2.2 w e⟩,
      Subtype.ext (Subtype.ext (Prod.ext rfl hb.symm))⟩
    rw [MonoidalClosed.curry_natural_left]
    have h := b.1.2.1
    exact h.trans (congrArg ((MonoidalClosed.curry g).app d) hb)
  · rw [coCartesianSectionsEval, ← Category.assoc, comp_lift_const_assoc,
      ← MonoidalClosed.uncurry_natural_left, Category.assoc, Subcomplex.lift_ι_assoc,
      Subcomplex.lift_ι_assoc, Category.assoc, whiskerLeft_fst]
    rfl

end InfinityCat

namespace DerivedGeometry.Prestack

open InfinityCat

variable {k : Type u} [CommRing k]

/-- The modules over the points are the base change of the module family. -/
theorem isPullback_modulesOverPoints (Y : Prestack k) :
    IsPullback (modulesOverPoints.module Y) (modulesOverPoints.proj Y) (moduleFamilyProj k)
      (lift (dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1))) := by
  refine IsPullback.mk' ?_ (fun C a b h₁ h₂ => ?_) fun C a b w => ?_
  · rw [moduleFamilyProj, comp_lift, comp_lift, comp_const]
    congr 1
    · ext d ⟨x, hx⟩
      exact hx.1.symm
    · ext d ⟨x, hx⟩
      exact congrArg (fun φ : (fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶
        NFin.{u + 1} => φ.app d ⟨_, hx.2⟩) (fibre_ι_comp _ _)
  · exact (cancel_mono (modulesOverPoints Y).ι).1 (CartesianMonoidalCategory.hom_ext _ _
      (by simpa only [Category.assoc] using h₂) (by simpa only [Category.assoc] using h₁))
  · have w₁ := w =≫ fst _ _
    have w₂ := w =≫ snd _ _
    rw [moduleFamilyProj, Category.assoc, Category.assoc, lift_fst, lift_fst] at w₁
    rw [moduleFamilyProj, Category.assoc, Category.assoc, lift_snd, lift_snd, comp_const] at w₂
    have hr : Subcomplex.range (lift b a) ≤ modulesOverPoints Y := by
      rintro d _ ⟨x, rfl⟩
      exact ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app w₁ d) x).symm,
        range_le_fibre _ _ a w₂ d ⟨x, rfl⟩⟩
    exact ⟨Subcomplex.lift (lift b a) hr,
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ snd _ _) (Subcomplex.lift_ι _ hr)).trans (lift_snd b a)),
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ fst _ _) (Subcomplex.lift_ι _ hr)).trans (lift_fst b a))⟩

/-- An equivalence with the coCartesian sections of the modules over the points, natural at each
point, gives one with quasi-coherent sheaves, natural at each point. -/
theorem exists_isEquivalence_qcoh_of_sections [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) (Y : Prestack k) {A : SSet.{u + 1}}
    {θ : A ⟶ (coCartesianSections (modulesOverPoints.proj Y)
      (fst (dgPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) : SSet.{u + 1})}
    (hθ : InfinityCat.IsEquivalence θ)
    (f : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ → (A ⟶ (modulesOverPoints Y : SSet.{u + 1})))
    (hf : ∀ y, AreNaturallyEquivalentOver (modulesOverPoints.proj Y)
      (θ ≫ coCartesianSectionsEval (modulesOverPoints.proj Y) (fst _ _) y) (f y)) :
    ∃ θ' : A ⟶ (QCoh Y : SSet.{u + 1}), InfinityCat.IsEquivalence θ' ∧ ∀ y,
      AreNaturallyEquivalentOver (moduleFamilyProj k)
        (θ' ≫ (QCoh Y).ι ≫ evaluation Y y ≫ (Mod _).ι)
        (f y ≫ modulesOverPoints.module Y) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := hM.1
  obtain ⟨ψ, hψ, hψι⟩ := exists_isIso_coCartesianSections_of_isPullback
    (isPullback_modulesOverPoints Y) hM (fst (dgPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}))
  obtain ⟨χ, hχ, hχe⟩ := exists_isIso_coCartesianSections_fibre (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
  have hg : (fst (dgPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
      lift (dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1))) =
        (dgPoints Y : SSet.{u + 1}) ◁ (SSet.const (NFin.pt.{u + 1} 1) :
          (Δ[0] : SSet.{u + 1}) ⟶ NFin.{u + 1}) ≫
          dgPoints.algebra Y ▷ NFin.{u + 1} := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have hev : ∀ y, ψ ≫ coCartesianSectionsEval (moduleFamilyProj k) _ y =
      coCartesianSectionsEval (modulesOverPoints.proj Y) (fst _ _) y ≫
        modulesOverPoints.module Y := fun y => by
    rw [coCartesianSectionsEval, coCartesianSectionsEval, comp_lift_const_assoc,
      ← MonoidalClosed.uncurry_natural_left, reassoc_of% hψι, whiskerRight_fst,
      Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc]
  revert ψ
  rw [hg]
  intro ψ hψ _ hev
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
  obtain ⟨_, _, -⟩ := id hθ
  have := quasicategory_coCartesianSections_of_innerFibration (moduleFamilyProj k)
    ((dgPoints Y : SSet.{u + 1}) ◁ (SSet.const (NFin.pt.{u + 1} 1) :
          (Δ[0] : SSet.{u + 1}) ⟶ NFin.{u + 1}) ≫
      dgPoints.algebra Y ▷ NFin.{u + 1})
  have := quasicategory_coCartesianSections_of_innerFibration (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ NFin.{u + 1})
  have : InnerFibration (qcohProj Y) := innerFibration_familiesProj hM.1
  have : Quasicategory (fibre (coCartesianSectionsProj (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
    quasicategory_fibre (qcohProj Y) _
  refine ⟨θ ≫ ψ ≫ χ, hθ.comp ((isEquivalence_of_isIso_map ψ).comp (isEquivalence_of_isIso_map χ)),
    fun y => ?_⟩
  have h := (hf y).comp_of_comm (modulesOverPoints.module Y) _ (isPullback_modulesOverPoints Y).w
  refine (congrArg (fun w => AreNaturallyEquivalentOver (moduleFamilyProj k) w _) ?_).mpr h
  have he : evaluation Y y ≫ (Mod _).ι =
      coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) y :=
    Subcomplex.lift_ι _ _
  rw [Category.assoc θ, Category.assoc θ, ← hev, he]
  exact congrArg (fun z => θ ≫ ψ ≫ z) (hχe y)

end DerivedGeometry.Prestack
