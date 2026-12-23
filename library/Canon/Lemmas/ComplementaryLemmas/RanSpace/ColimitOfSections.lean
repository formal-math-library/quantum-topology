import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Colimit
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.EvaluationAdjoint
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.PrRLimits.TerminalSection

/-!
# Cartesian sections as a colimit, with its description

Let `p : R ⟶ S` be a family of presentable infinity-categories over a small base whose transports
have right adjoints, so that `p` is also a Cartesian fibration.  Its Cartesian sections, the limit
of the right adjoints, are the colimit of the transports in `Pr^L` as soon as they are presentable
and their values have left adjoints.  The insertions into the colimit are these left adjoints, and
every Cartesian section is the colimit of the insertions of its values (Lurie, *Higher topos
theory*, Corollary 5.5.3.4 and Theorem 5.5.3.18).

## Main results

* `ComplementaryLemmas.exists_isFamilyColimit_sections`: the colimit and its description.
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace ComplementaryLemmas

open InfinityCat InfinityCat.TwoCells

attribute [local instance] Adjunction.quasicategory_obj

/-- An edge times a constant edge has invertible second component. -/
theorem isInvertibleEdge_snd_lift_const {S : SSet.{w}} {E : SSet.QCat.{w}} (y : E.obj _⦋0⦌)
    (e : S _⦋1⦌) : E.obj.IsInvertibleEdge ((lift (𝟙 S) (SSet.const y)).app _ e).2 :=
  (isInvertibleEdge_iff_edge (Edge.mk' ((SSet.const y : S ⟶ E.obj).app _ e))).1
    (isInvertibleEdge_of_edge_eq (f := Edge.id y) (const_app_one y e).symm (isInvertibleEdge_id y))

/-- **Cartesian sections are the colimit of a family in `Pr^L`**; the insertions are left adjoint to
the values, and every section is the colimit of the insertions of its values. -/
theorem exists_isFamilyColimit_sections {S R : SSet.QCat.{w}} {p : R.obj ⟶ S.obj}
    [InnerFibration p]
    (hS : ∀ ⦃Z : SSet.{w}⦄ ⦃f g : Z ⟶ S.obj⦄, (∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) → f = g)
    (hSs : ∀ n, Small.{v} (S.obj.obj n)) (hp : IsCoCartesianFibration p)
    (hfib : ∀ s : S.obj _⦋0⦌, ∃ _ : (fibre p s : SSet.{w}).Quasicategory,
      InfinityCat.IsPresentable.{v} (fibre p s : SSet.{w}))
    (htr : ∀ (s t : S.obj _⦋0⦌) (f : Edge s t) (T : (fibre p s : SSet.{w}) ⟶ fibre p t),
      IsAssociatedFunctor p f T → SSet.PreservesSmallColimits.{v} T)
    (hr : HasRightAdjointTransport p)
    (hC : InfinityCat.IsPresentable.{v} (cartesianSectionsQCat p).obj)
    (hval : ∀ s, ∃ (hD : Quasicategory (fibre p s : SSet.{w}))
      (L : (⟨_, hD⟩ : SSet.QCat.{w}) ⟶ cartesianSectionsQCat p),
      Nonempty (Adjunction L (ObjectProperty.homMk (cartesianSectionsValue p s)))) :
    ∃ j : R ⟶ cartesianSectionsQCat p, IsFamilyColimit.{v} p j.hom ∧
      (∀ s (hD : Quasicategory (fibre p s : SSet.{w})), Nonempty (Adjunction (C := ⟨_, hD⟩)
        (ObjectProperty.homMk ((fibre p s).ι ≫ j.hom))
        (ObjectProperty.homMk (cartesianSectionsValue p s)))) ∧
      ∃ h : (S.obj ⊗ (cartesianSectionsQCat p).obj) ⊗ Δ[1] ⟶ (cartesianSectionsQCat p).obj,
        ι₀ ≫ h = MonoidalClosed.uncurry
          ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι) ≫ j.hom ∧
        ι₁ ≫ h = snd _ _ ∧
        ∀ x, IsColimitCocone (lift (𝟙 S.obj) (SSet.const x) ▷ Δ[1] ≫ h) x := by
  obtain ⟨j, adj, hu, hc, hinv, hfa⟩ := exists_leftAdjoint_cartesianSectionsEval hp hr hval
  have hj : IsFamilyCocone.{v} p j.hom := by
    refine ⟨fun s => ?_, fun e he => (isInvertibleEdge_iff_edge _).2 (hinv e he)⟩
    obtain ⟨hD, -⟩ := hfib s
    obtain ⟨a⟩ := hfa s hD
    exact fun K _ q c hq => a.mapsToColimit hq
  refine ⟨j, isFamilyColimit_cartesianSections hS hp hfib htr hC hj adj rfl
    uncurry_cartesianSections_comp hu hc (fun E hE => hE.hasColimitsOfShape hSs)
    (fun E hE L hL => (preservesSmallColimits_iff _).1 hL _ hSs) fun E F hE hF => ?_, hfa,
    adj.counit ≫ snd _ _, ?_, ?_, isColimitCocone_counit_cartesianSections hS
      (hC.hasColimitsOfShape hSs) j adj rfl uncurry_cartesianSections_comp hu hc⟩
  · obtain ⟨G, adjF, hG, hu', hc', hcart⟩ := exists_rightAdjoint_over_of_fibres hp F
      (fun e he => (isInvertibleEdge_iff_edge _).1 (hF.2 e he)) fun s => by
        obtain ⟨hD, hs⟩ := hfib s
        obtain ⟨σ, -, ha⟩ := exists_section_terminalPart
          (hasTerminalArrows_of_preservesSmallColimits hs hE (hF.1 s))
        exact ⟨hD, _, ha⟩
    exact ⟨G, adjF, hG, hu', hc', fun y e =>
      hcart ((lift (𝟙 S.obj) (SSet.const y)).app _ e) (isInvertibleEdge_snd_lift_const y e)⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) adj.ι₀_counit).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) adj.ι₁_counit).trans
      (Category.id_comp _))

end ComplementaryLemmas
