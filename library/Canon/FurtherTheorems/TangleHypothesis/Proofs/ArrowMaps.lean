import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.HigherFusion.Condensation.Proofs.Fibration.Underlying
import Canon.Lemmas.HigherCat.ArrowFunctor
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.MappingSpaces

/-!
# Maps of diagrams on the product with the arrow

A map between diagrams of simplicial sets on `Fin 2 × D` is a pair of maps between their two ends
that commutes with the transitions.  So its space of maps is a fibre product, and when the source
of the target diagram is contractible and the source of the first diagram has only one map, up to
contractible choice, to the end of the target, nothing is lost by restriction to the end `1`.

## Main definitions and results

* `FurtherTheorems.TangleHypothesis.transition`
* `FurtherTheorems.TangleHypothesis.sourceIso`, `targetIso`
* `FurtherTheorems.TangleHypothesis.isPullback_reindexMap_ends`
* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_precomp_of_ends`,
  `isWeakEquivalence_precomp_whiskerLeft_snd`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon CobordismLow.Powers

variable {D : Type} [SmallCategory D]

/-- From the copy of `D` at the source of the arrow to that at the target. -/
def alongArrow : Prod.sectR (0 : Fin 2) D ⟶ Prod.sectR (1 : Fin 2) D where
  app d := (homOfLE (Fin.zero_le 1), 𝟙 d)
  naturality _ _ f := Prod.ext (Subsingleton.elim _ _)
    ((Category.comp_id f).trans (Category.id_comp f).symm)

/-- The transition of a diagram on the product with the arrow, between its two ends. -/
abbrev transition (F : Fin 2 × D ⥤ SSet.{0}) :
    Prod.sectR (0 : Fin 2) D ⋙ F ⟶ Prod.sectR (1 : Fin 2) D ⋙ F :=
  Functor.whiskerRight alongArrow F

/-- A map of diagrams on the product with the arrow, from a pair of maps at its ends which commutes
with the transitions. -/
def ofEnds {A B : Fin 2 × D ⥤ SSet.{0}}
    (u₀ : Prod.sectR (0 : Fin 2) D ⋙ A ⟶ Prod.sectR (0 : Fin 2) D ⋙ B)
    (u₁ : Prod.sectR (1 : Fin 2) D ⋙ A ⟶ Prod.sectR (1 : Fin 2) D ⋙ B)
    (w : transition A ≫ u₁ = u₀ ≫ transition B) : A ⟶ B where
  app := fun ⟨i, d⟩ => match i with
    | 0 => u₀.app d
    | 1 => u₁.app d
  naturality := by
    rintro ⟨i, d⟩ ⟨j, d'⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · exact u₀.naturality g
    · have e : ((f, g) : ((0 : Fin 2), d) ⟶ ((1 : Fin 2), d')) =
          (Prod.sectR (0 : Fin 2) D).map g ≫ alongArrow.app d' :=
        Prod.ext (Subsingleton.elim _ _) (Category.comp_id g).symm
      have h := congrArg (A.map ((Prod.sectR (0 : Fin 2) D).map g) ≫ ·) (NatTrans.congr_app w d')
      refine ((congrArg (· ≫ u₁.app d') ((congrArg A.map e).trans (A.map_comp _ _))).trans
        ((Category.assoc _ _ _).trans h)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (u₀.naturality g))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (u₀.app d ≫ ·)
        ((congrArg B.map e).trans (B.map_comp _ _)).symm)
    · exact absurd (leOfHom f) (Fin.not_le.2 Nat.one_pos)
    · exact u₁.naturality g

section Ends

variable {A B : D ⥤ SSet.{0}} (η : A ⟶ B)

/-- The source of a transformation is the end at `0` of its functor on the product with the
arrow. -/
def sourceIso : A ≅ Prod.sectR (0 : Fin 2) D ⋙ HigherCat.arrowFunctor η :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- The target of a transformation is the end at `1` of its functor on the product with the
arrow. -/
def targetIso : B ≅ Prod.sectR (1 : Fin 2) D ⋙ HigherCat.arrowFunctor η :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm

end Ends

variable (F G : Fin 2 × D ⥤ SSet.{0})

/-- The maps of diagrams on the product with the arrow are the pairs of maps at its ends which
commute with the transitions. -/
theorem isPullback_reindexMap_ends :
    IsPullback (reindexMap (Prod.sectR (0 : Fin 2) D) F G)
      (reindexMap (Prod.sectR (1 : Fin 2) D) F G)
      (mapSpace.postcomp (Prod.sectR (0 : Fin 2) D ⋙ F) (transition G))
      (mapSpace.precomp (transition F) (Prod.sectR (1 : Fin 2) D ⋙ G)) := by
  refine HigherCat.isPullback_of_forall_app ?_ ?_ ?_
  · refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => NatTrans.ext
      (funext fun d => ?_)
    exact (φ.naturality (alongArrow.app d)).symm
  · intro l φ φ' h₀ h₁
    refine NatTrans.ext (funext fun ⟨i, d⟩ => ?_)
    fin_cases i
    · exact NatTrans.congr_app h₀ d
    · exact NatTrans.congr_app h₁ d
  · intro l φ₀ φ₁ h
    exact ⟨ofEnds (A := F ⋙ tensorRight (SSet.stdSimplex.obj l.unop)) φ₀ φ₁ h.symm,
      NatTrans.ext rfl, NatTrans.ext rfl⟩

variable {F G}

/-- The transition of an injectively fibrant diagram is an injective fibration. -/
theorem isInjectiveFibration_transition (hG : IsInjectivelyFibrant G) :
    IsInjectiveFibration (transition G) := fun A B i hi hw => ⟨fun {u v} sq => by
  let e {H : ComposableArrows (D ⥤ SSet.{0}) 1} :
      (Functor.uncurry.obj H ⟶ G) ≃ (H ⟶ Functor.curry.obj G) :=
    Functor.currying.toAdjunction.homEquiv H G
  let j : ComposableArrows.mk₁ i ⟶ ComposableArrows.mk₁ (𝟙 B) :=
    ComposableArrows.homMk₁ i (𝟙 B) rfl
  let c : ComposableArrows.mk₁ i ⟶ Functor.curry.obj G :=
    ComposableArrows.homMk₁ u v sq.w.symm
  have hj : ∀ p, Mono ((Functor.uncurry.map j).app p) := by
    rintro ⟨k, d⟩
    fin_cases k
    · exact inferInstanceAs (Mono (i.app d))
    · exact inferInstanceAs (Mono (𝟙 (B.obj d)))
  obtain ⟨v', hv'⟩ := hG (Functor.uncurry.map j) (NatTrans.mono_of_mono_app _) (by
    rintro ⟨k, d⟩
    fin_cases k
    · exact hw d
    · exact canon_isWeakEquivalence_of_isIso (𝟙 (B.obj d))) (e.symm c)
  have h : j ≫ e v' = c := (Functor.currying.toAdjunction.homEquiv_naturality_left j v').symm.trans
    ((congrArg e hv').trans (e.apply_symm_apply c))
  have h₀ : i ≫ (e v').app 0 = u := congrArg (fun φ => φ.app 0) h
  have h₁ : (e v').app 1 = v := (Category.id_comp _).symm.trans (congrArg (fun φ => φ.app 1) h)
  refine ⟨⟨(e v').app 0, h₀, ?_⟩⟩
  refine Eq.trans ?_ h₁
  exact ((e v').naturality (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)).symm.trans
    (Category.id_comp _)⟩

/-- Restriction along a map of diagrams on the product with the arrow is a weak equivalence into an
injectively fibrant diagram when its restrictions to the ends are, also from the source of the
arrow to the target. -/
theorem isWeakEquivalence_precomp_of_ends {F' : Fin 2 × D ⥤ SSet.{0}} (α : F' ⟶ F)
    (hG : IsInjectivelyFibrant G)
    (h₀ : IsWeakEquivalence (mapSpace.precomp (Functor.whiskerLeft (Prod.sectR (0 : Fin 2) D) α)
      (Prod.sectR (0 : Fin 2) D ⋙ G)))
    (h : IsWeakEquivalence (mapSpace.precomp (Functor.whiskerLeft (Prod.sectR (0 : Fin 2) D) α)
      (Prod.sectR (1 : Fin 2) D ⋙ G)))
    (h₁ : IsWeakEquivalence (mapSpace.precomp (Functor.whiskerLeft (Prod.sectR (1 : Fin 2) D) α)
      (Prod.sectR (1 : Fin 2) D ⋙ G))) : IsWeakEquivalence (mapSpace.precomp α G) := by
  have := fibration_postcomp (isInjectiveFibration_transition hG) (Prod.sectR (0 : Fin 2) D ⋙ F)
  have := fibration_postcomp (isInjectiveFibration_transition hG) (Prod.sectR (0 : Fin 2) D ⋙ F')
  have hK : ∀ X, SSet.KanComplex (mapSpace X (Prod.sectR (1 : Fin 2) D ⋙ G)) :=
    fun X => kanComplex_mapSpace X (isInjectivelyFibrant_sectR hG 1)
  have := hK (Prod.sectR (0 : Fin 2) D ⋙ F)
  have := hK (Prod.sectR (0 : Fin 2) D ⋙ F')
  have := hK (Prod.sectR (1 : Fin 2) D ⋙ F)
  have := hK (Prod.sectR (1 : Fin 2) D ⋙ F')
  refine HigherFusion.Condensation.isWeakEquivalence_of_squares (isPullback_reindexMap_ends F G)
    (isPullback_reindexMap_ends F' G) rfl rfl rfl ?_ h₀ h₁ h
  rw [← precomp_comp, ← precomp_comp]
  exact congrArg (mapSpace.precomp · _) (NatTrans.ext (funext fun d =>
    (α.naturality (alongArrow.app d)).symm))

/-- The same for the product of a diagram on the product with the arrow and a map of diagrams. -/
theorem isWeakEquivalence_precomp_whiskerLeft_snd (F : Fin 2 × D ⥤ SSet.{0}) {W W' : D ⥤ SSet.{0}}
    (c : W ⟶ W') (hG : IsInjectivelyFibrant G)
    (h₀ : IsWeakEquivalence (mapSpace.precomp ((Prod.sectR (0 : Fin 2) D ⋙ F) ◁ c)
      (Prod.sectR (0 : Fin 2) D ⋙ G)))
    (h : IsWeakEquivalence (mapSpace.precomp ((Prod.sectR (0 : Fin 2) D ⋙ F) ◁ c)
      (Prod.sectR (1 : Fin 2) D ⋙ G)))
    (h₁ : IsWeakEquivalence (mapSpace.precomp ((Prod.sectR (1 : Fin 2) D ⋙ F) ◁ c)
      (Prod.sectR (1 : Fin 2) D ⋙ G))) :
    IsWeakEquivalence (mapSpace.precomp
      (F ◁ Functor.whiskerLeft (CategoryTheory.Prod.snd (Fin 2) D) c) G) :=
  isWeakEquivalence_precomp_of_ends _ hG h₀ h h₁

end FurtherTheorems.TangleHypothesis
