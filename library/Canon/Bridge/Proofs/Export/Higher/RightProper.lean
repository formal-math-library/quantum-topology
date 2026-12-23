import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.Unit
import Canon.Lemmas.Export.Higher.SingularFibration
import Canon.Lemmas.Export.Higher.SingularPullback
import Canon.Lemmas.AlgebraicTopology.KanRealization.SerreMinimal
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Pullbacks along Kan fibrations over an arbitrary base

The unit of the realisation adjunction is a weak homotopy equivalence at every simplicial set, so
the singular complex of the realisation is a Kan replacement. It carries a minimal fibration to a
Kan fibration and pullback squares to pullback squares. Every Kan fibration retracts onto a
minimal one by a deformation over the base, so a pullback square along a Kan fibration is a
homotopy pullback square, whatever its base.

## Main results

* `Export.RightProper.isWeakEquivalence_unit`: the unit is a weak homotopy equivalence.
* `Export.RightProper.isHomotopyPullback_of_isPullback`: pullbacks along Kan fibrations are
  homotopy pullback squares.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra HigherCat
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace Export.RightProper

/-- The unit `X ⟶ Sing|X|` is a weak homotopy equivalence at every simplicial set: it is one
at a Kan replacement, and the replacement splits after applying `Sing|-|`. -/
theorem isWeakEquivalence_unit (X : SSet.{u}) : IsWeakEquivalence (sSetTopAdj.unit.app X) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_anodyneExtensions_kanComplex.{u}
  have := hR X
  let e : X ⟶ R.obj X := η.app X
  have := (TopCat.kanComplex_toSSet_obj (SSet.toTop.obj X) : SSet.KanComplex _)
  have hηX : IsWeakEquivalence (e) := IsWeakEquivalence.of_anodyneExtensions (hη X)
  have hu := CobordismLurie.SpaceModel.isWeakEquivalence_unit (R.obj X)
  -- the splitting
  have : HasLiftingProperty (e) (terminal.from (TopCat.toSSet.obj (SSet.toTop.obj X))) :=
    hη X _ ((HomotopicalAlgebra.fibration_iff _).1 (inferInstanceAs (Fibration _)))
  have sq : CommSq (sSetTopAdj.unit.app X) (e) (terminal.from (TopCat.toSSet.obj (SSet.toTop.obj X)))
      (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let r : SSet.toTop.obj (R.obj X) ⟶ SSet.toTop.obj X :=
    (sSetTopAdj.homEquiv _ _).symm sq.lift
  have hr : SSet.toTop.map (e) ≫ r = 𝟙 _ := by
    apply (sSetTopAdj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (sSetTopAdj.homEquiv_id _).symm
    exact sq.fac_left
  have hrη : TopCat.toSSet.map (SSet.toTop.map e) ≫ TopCat.toSSet.map r = 𝟙 _ := by
    rw [← Functor.map_comp, hr]
    exact TopCat.toSSet.map_id _
  have hnat : e ≫ sSetTopAdj.unit.app (R.obj X) =
      sSetTopAdj.unit.app X ≫ TopCat.toSSet.map (SSet.toTop.map e) :=
    sSetTopAdj.unit.naturality (e)
  intro W _
  refine ⟨fun c c' hcc => ?_, fun c => ?_⟩
  · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨g', rfl⟩ := HomotopyClass.mk_surjective c'
    rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk] at hcc
    have key : ∀ g : TopCat.toSSet.obj (SSet.toTop.obj X) ⟶ W,
        e ≫ sSetTopAdj.unit.app (R.obj X) ≫ TopCat.toSSet.map r ≫ g =
          sSetTopAdj.unit.app X ≫ g := fun g => by
      rw [reassoc_of% hnat, reassoc_of% hrη]
    have e₁ : HomotopyClass.mk (TopCat.toSSet.map r ≫ g) =
        HomotopyClass.mk (TopCat.toSSet.map r ≫ g') :=
      ((hηX.comp hu) W).1 (by
        rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk, Category.assoc, Category.assoc,
          key, key, hcc])
    have e₂ := HomotopyClass.mk_comp_congr_right (TopCat.toSSet.map (SSet.toTop.map e)) e₁
    rwa [reassoc_of% hrη, reassoc_of% hrη] at e₂
  · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨c', hc'⟩ := ((hηX.comp hu) W).2 (HomotopyClass.mk g)
    obtain ⟨h, rfl⟩ := HomotopyClass.mk_surjective c'
    refine ⟨HomotopyClass.mk (TopCat.toSSet.map (SSet.toTop.map e) ≫ h), ?_⟩
    rw [HomotopyClass.precomp_mk, ← Category.assoc, ← hnat, ← hc', HomotopyClass.precomp_mk]

variable {W E Y B : SSet.{u}} {a : W ⟶ E} {c : W ⟶ Y} {p : E ⟶ B} {g : Y ⟶ B}

/-- A pullback square along a minimal fibration is a homotopy pullback square. -/
theorem isHomotopyPullback_of_isPullback_of_isMinimal (hp : SSet.IsMinimalKanFibration p)
    (h : IsPullback a c p g) : IsHomotopyPullback a c p g := by
  have hf : Fibration (TopCat.toSSet.map (SSet.toTop.map p)) :=
    SingularFibration.fibration_toSSet_map _ (SSet.isSerreFibration_toTop_map hp)
  have sq := SingularPullback.isPullback_toTop_toSSet h
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_unit W)
    (isWeakEquivalence_unit E) (isWeakEquivalence_unit Y) (isWeakEquivalence_unit B)
    (sSetTopAdj.unit.naturality a) (sSetTopAdj.unit.naturality c) (sSetTopAdj.unit.naturality p)
    (sSetTopAdj.unit.naturality g) h.w sq.w).2 ?_
  have hK : ∀ K : SSet.{u}, SSet.KanComplex ((SSet.toTop ⋙ TopCat.toSSet).obj K) := fun K =>
    TopCat.kanComplex_toSSet_obj _
  have := hK E
  have := hK Y
  have := hK B
  exact .of_isWeakEquivalence_lift sq.w (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq)

/-- A pullback square along a Kan fibration is a homotopy pullback square, whatever its base. -/
theorem isHomotopyPullback_of_isPullback [Fibration p] (h : IsPullback a c p g) :
    IsHomotopyPullback a c p g := by
  obtain ⟨M, r, G, hMr, hrp, hmin, hG₀, hG₁, hGM, hGp⟩ := SSet.exists_minimal_retract (p := p)
  have sq := IsPullback.of_hasPullback (M.ι ≫ p) g
  let i : pullback (M.ι ≫ p) g ⟶ W := h.lift (pullback.fst _ _ ≫ M.ι) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])
  let j : W ⟶ pullback (M.ι ≫ p) g := pullback.lift (a ≫ r) c (by rw [Category.assoc, hrp, h.w])
  have hij : i ≫ j = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, h.lift_fst_assoc, Category.assoc, hMr,
        Category.id_comp, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, h.lift_snd, Category.id_comp]
  let H : W ⊗ Δ[1] ⟶ W := h.lift (a ▷ Δ[1] ≫ G) (fst _ _ ≫ c)
    (by rw [Category.assoc, hGp, whiskerRight_fst_assoc, h.w, Category.assoc])
  have hji : HomotopyClass.mk (j ≫ i) = HomotopyClass.mk (𝟙 W) := by
    refine (HomotopyClass.mk_eq_of_homotopy { h := H, h₀ := ?_, h₁ := ?_, rel := ?_ }).symm
    · exact h.hom_ext
        (by rw [Category.assoc, h.lift_fst, SSet.ι₀_comp_assoc, hG₀, Category.comp_id]
            exact (Category.id_comp _).symm)
        (by rw [Category.assoc, h.lift_snd, SSet.ι₀_fst_assoc]
            exact (Category.id_comp _).symm)
    · exact h.hom_ext
        (by rw [Category.assoc, h.lift_fst, SSet.ι₁_comp_assoc, hG₁]
            change a ≫ r ≫ M.ι = (j ≫ i) ≫ a
            rw [Category.assoc, h.lift_fst, pullback.lift_fst_assoc, Category.assoc])
        (by rw [Category.assoc, h.lift_snd, SSet.ι₁_fst_assoc]
            change c = (j ≫ i) ≫ c
            rw [Category.assoc, h.lift_snd, pullback.lift_snd])
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  have hi : IsWeakEquivalence i :=
    isWeakEquivalence_of_homotopyInverse i j (by rw [hij]) hji
  have hM : IsWeakEquivalence M.ι := by
    refine isWeakEquivalence_of_homotopyInverse M.ι r (by rw [hMr])
      (HomotopyClass.mk_eq_of_homotopy { h := G, h₀ := hG₀, h₁ := hG₁, rel := ?_ }).symm
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  refine (isHomotopyPullback_iff_of_isWeakEquivalence hi hM (isWeakEquivalence_id Y)
    (isWeakEquivalence_id B) (h.lift_fst _ _ _).symm
    (by rw [Category.comp_id]; exact (h.lift_snd _ _ _).symm) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) sq.w h.w).1 ?_
  exact isHomotopyPullback_of_isPullback_of_isMinimal hmin sq

end Export.RightProper
