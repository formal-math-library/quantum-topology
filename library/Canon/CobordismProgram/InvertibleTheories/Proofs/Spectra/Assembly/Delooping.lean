import Canon.Lemmas.CobordismProgram.LoopLevelEquivalence
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Fibrewise

/-!
# A map of connected Kan complexes which is an equivalence on loops

The paths from a base point form a contractible Kan fibration over a connected Kan complex whose
fibres are all equivalent to the loops. So a map of connected Kan complexes that is a weak
equivalence on loops has contractible homotopy fibre, and is a weak equivalence.

## Main results

* `CobordismProgram.isWeakEquivalence_of_hoPullback_map`: the criterion.
* `CobordismProgram.isWeakEquivalence_of_loopLevel_map`: the criterion for the loop objects.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite HigherCat HomotopicalAlgebra
open SSet (loopLift loopEval loopLevel_hom_ext whiskerLeft_boundary_loopEval
  whiskerRight_loopLift_loopEval)
open scoped SSet.modelCategoryQuillen

namespace CobordismProgram

/-- The paths from a point are weakly contractible. -/
theorem isWeakEquivalence_toUnit_paths {Y : SSet.{u}} (y : Δ[0] ⟶ Y) :
    IsWeakEquivalence (toUnit (hoPullback y (𝟙 Y))) :=
  (isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_lift_id y)).1
    isWeakEquivalence_toUnit_stdSimplex_zero

variable {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y) (x : Δ[0] ⟶ X)

/-- A map that is an equivalence of loops at one point is one of the spaces of paths to every
point of a connected space. -/
theorem isWeakEquivalence_paths_map [Subsingleton (SSet.π₀ X)]
    (h : IsWeakEquivalence (hoPullback.map (f := x) (g := x) (f' := x ≫ f) (g' := x ≫ f)
      (𝟙 _) (𝟙 _) f (Category.id_comp _).symm (Category.id_comp _).symm))
    (b : Δ[0] ⟶ X) :
    IsWeakEquivalence (hoPullback.map (f := x) (g := b) (f' := x ≫ f) (g' := b ≫ f)
      (𝟙 _) (𝟙 _) f (Category.id_comp _).symm (Category.id_comp _).symm) := by
  have := kanComplex_stdSimplex_zero.{u}
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq X (Subsingleton.elim
    (SSet.π₀.mk (SSet.yonedaEquiv x)) (SSet.π₀.mk (SSet.yonedaEquiv b)))
  let γ : Δ[1] ⟶ X := SSet.yonedaEquiv.symm e.edge
  have hv (z : Δ[0] ⟶ X) : (SSet.const (SSet.yonedaEquiv z) : Δ[0] ⟶ X) = z :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  have h₀ : x ≫ 𝟙 X = intervalVertex 0 ≫ γ := by
    rw [Category.comp_id, intervalVertex_zero_comp_edge, hv]
  have h₁ : b ≫ 𝟙 X = intervalVertex 1 ≫ γ := by
    rw [Category.comp_id, intervalVertex_one_comp_edge, hv]
  have key (v : Fin 2) (g : Δ[0] ⟶ X) (hg : g ≫ 𝟙 X = intervalVertex v ≫ γ) :
      IsWeakEquivalence (hoPullback.map (f := x) (g := g) (f' := x ≫ f) (g' := g ≫ f)
        (𝟙 _) (𝟙 _) f (Category.id_comp _).symm (Category.id_comp _).symm) ↔
      IsWeakEquivalence (hoPullback.map (f := x) (g := γ) (f' := x ≫ f) (g' := γ ≫ f)
        (𝟙 _) (𝟙 _) f (Category.id_comp _).symm (Category.id_comp _).symm) := by
    have hg' : (g ≫ f) ≫ 𝟙 Y = intervalVertex v ≫ γ ≫ f := by
      exact (Category.comp_id _).trans ((congrArg (· ≫ f)
        ((Category.comp_id g).symm.trans hg)).trans (Category.assoc _ _ _))
    have hX := isWeakEquivalence_hoPullback_map_const x γ v hg
    have hY := isWeakEquivalence_hoPullback_map_const (x ≫ f) (γ ≫ f) v hg'
    have e : hoPullback.map (f := x) (g := g) (f' := x) (g' := γ) (𝟙 _) (intervalVertex v) (𝟙 X)
          (by simp) hg ≫
        hoPullback.map (f := x) (g := γ) (f' := x ≫ f) (g' := γ ≫ f) (𝟙 _) (𝟙 _) f
          (Category.id_comp _).symm (Category.id_comp _).symm =
        hoPullback.map (f := x) (g := g) (f' := x ≫ f) (g' := g ≫ f) (𝟙 _) (𝟙 _) f
          (Category.id_comp _).symm (Category.id_comp _).symm ≫
        hoPullback.map (f := x ≫ f) (g := g ≫ f) (f' := x ≫ f) (g' := γ ≫ f) (𝟙 _)
          (intervalVertex v) (𝟙 Y) (by simp) hg' := by
      apply hoPullback.hom_ext <;> simp
    refine ⟨fun hh => hX.of_comp_left ?_, fun hh => hY.of_comp_right ?_⟩
    · rw [e]
      exact hh.comp hY
    · rw [← e]
      exact hX.comp hh
  exact (key 1 b h₁).2 ((key 0 x h₀).1 h)

/-- A map of connected Kan complexes that is a weak equivalence on loops is a weak
equivalence. -/
theorem isWeakEquivalence_of_hoPullback_map [Subsingleton (SSet.π₀ X)]
    [Subsingleton (SSet.π₀ Y)]
    (h : IsWeakEquivalence (hoPullback.map (f := x) (g := x) (f' := x ≫ f) (g' := x ≫ f)
      (𝟙 _) (𝟙 _) f (Category.id_comp _).symm (Category.id_comp _).symm)) :
    IsWeakEquivalence f := by
  have := kanComplex_stdSimplex_zero.{u}
  have := fibration_hoPullback_snd x (𝟙 X)
  have := fibration_hoPullback_snd (x ≫ f) f
  have := fibration_hoPullback_snd (x ≫ f) (𝟙 Y)
  let Φ : hoPullback x (𝟙 X) ⟶ hoPullback (x ≫ f) f :=
    hoPullback.map (𝟙 _) (𝟙 X) f (Category.id_comp _).symm rfl
  have hΦ : Canon.IsWeakEquivalence Φ := by
    refine Canon.IsWeakEquivalence.of_fibres (p := hoPullback.snd x (𝟙 X))
      (p' := hoPullback.snd (x ≫ f) f) ((hoPullback.map_snd _ _ _ _ _).trans (Category.comp_id _))
      fun b => (HigherCat.Bridge.isWeakEquivalence_iff _).2 ?_
    let c : Δ[0] ⟶ X := SSet.const b
    have sX := isPullback_hoPullback_map_snd_of_eq c x (𝟙 X) (g' := c) rfl
    have sY := isPullback_hoPullback_map_snd c (x ≫ f) f
    have hb := isWeakEquivalence_paths_map f x h c
    refine (isWeakEquivalence_of_isIso sX.isoPullback.hom).of_comp_left ?_
    refine (?_ : IsWeakEquivalence (hoPullback.map (f := x) (g := c) (f' := x ≫ f) (g' := c ≫ f)
      (𝟙 _) (𝟙 _) f (Category.id_comp _).symm (Category.id_comp _).symm ≫
        sY.isoPullback.hom)).of_homotopyClass_eq (congrArg HomotopyClass.mk ?_)
    · exact hb.comp (isWeakEquivalence_of_isIso _)
    apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst,
        IsPullback.isoPullback_hom_fst_assoc, c, Φ]
      apply hoPullback.hom_ext <;> simp
    · simp only [pullback.map, Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd,
        IsPullback.isoPullback_hom_snd_assoc, c, Φ]
      simp
  have hfib : IsWeakEquivalence (toUnit (hoPullback (x ≫ f) f)) :=
    (isWeakEquivalence_toUnit_iff ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hΦ)).1
      (isWeakEquivalence_toUnit_paths x)
  have sq := isPullback_hoPullback_map_snd_of_eq f (x ≫ f) (𝟙 Y) (g' := f) rfl
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.of_baseChange (p := hoPullback.snd (x ≫ f) (𝟙 Y))
      (fun y => ?_) ((HigherCat.Bridge.isWeakEquivalence_iff _).2 ?_))
  · exact ⟨SSet.yonedaEquiv (hoPullback.lift (a := 𝟙 Δ[0]) (b := x ≫ f) (f := x ≫ f) (g := 𝟙 Y)
      (by simp)), Subsingleton.elim _ _⟩
  · refine (isWeakEquivalence_of_isIso sq.flip.isoPullback.hom).of_comp_left ?_
    rw [sq.flip.isoPullback_hom_snd]
    exact (isWeakEquivalence_toUnit_paths (x ≫ f)).of_comp_right
      (by rw [comp_toUnit]; exact hfib)

/-- A map of a cylinder whose two ends are at a point is at that point on the boundary. -/
theorem boundary_comp_eq_of_ends {K L : SSet.{u}} {ℓ : 𝟙_ SSet.{u} ⟶ L} {G : K ⊗ Δ[1] ⟶ L}
    (h : ∀ i : Fin 2, lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G =
      toUnit K ≫ ℓ) :
    (K ◁ (∂Δ[1]).ι) ≫ G = toUnit _ ≫ ℓ := by
  ext k ⟨y, e, he⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ∀ a, SSet.stdSimplex.asOrderHom e a = i := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, ∀ a, SSet.stdSimplex.asOrderHom e a ≠ j := by
      by_contra! hc
      exact he fun j => hc j
    exact ⟨j.rev, fun a => by
      have := hj a
      revert this
      generalize SSet.stdSimplex.asOrderHom e a = b
      clear * - b j
      revert b j
      decide⟩
  have he' : e = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : K ⟶ Δ[1]).app k y :=
    SSet.stdSimplex.ext _ _ fun a => hi a
  exact (congrArg (fun t => G.app k (y, t)) he').trans (congrArg (fun φ => φ.app k y) (h i))

/-- The end of the swapped cylinder. -/
theorem incl_braiding (K : SSet.{u}) (i : Fin 2) :
    pathSpace.incl K i ≫ (β_ Δ[1] K).hom =
      lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) :=
  rfl

/-- A loop is based at both ends. -/
theorem lift_const_loopEval {L : SSet.{u}} (ℓ : 𝟙_ SSet.{u} ⟶ L) (i : Fin 2) :
    lift (𝟙 (SSet.SymmetricSpectrum.loopLevel L ℓ))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ loopEval (ℓ := ℓ) =
      toUnit _ ≫ ℓ := by
  let v : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌ :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm i, fun h => by
      obtain ⟨a, ha⟩ := h 0
      obtain ⟨b, hb⟩ := h 1
      exact absurd (ha.symm.trans ((congrArg _ (Subsingleton.elim (α := Fin 1) a b)).trans hb))
        (by decide)⟩
  have h : lift (𝟙 (SSet.SymmetricSpectrum.loopLevel L ℓ))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
      lift (𝟙 _) (SSet.const v) ≫ (SSet.SymmetricSpectrum.loopLevel L ℓ ◁ (∂Δ[1]).ι) := by
    rw [lift_whiskerLeft, SSet.const_comp]
    rfl
  rw [h, Category.assoc, whiskerLeft_boundary_loopEval, ← Category.assoc, comp_toUnit]

/-- The ends of the path of a loop. -/
theorem loopPath_ev {L : SSet.{u}} (ℓ : 𝟙_ SSet.{u} ⟶ L) (i : Fin 2) :
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ toUnit Δ[0] ≫ ℓ =
      curry ((β_ Δ[1] _).hom ≫ loopEval (ℓ := ℓ)) ≫ pathSpace.ev L i := by
  rw [pathSpace.comp_ev, uncurry_curry, reassoc_of% incl_braiding, lift_const_loopEval,
    ← Category.assoc, comp_toUnit]

/-- A loop as a path from the base point to itself. -/
noncomputable def loopToHoPullback {L : SSet.{u}} (ℓ : 𝟙_ SSet.{u} ⟶ L) :
    SSet.SymmetricSpectrum.loopLevel L ℓ ⟶
      hoPullback (toUnit (Δ[0] : SSet.{u}) ≫ ℓ) (toUnit (Δ[0] : SSet.{u}) ≫ ℓ) :=
  hoPullback.mk (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _)
    (curry ((β_ Δ[1] _).hom ≫ loopEval)) (loopPath_ev ℓ 0) (loopPath_ev ℓ 1)

/-- Loops are the paths from the base point to itself. -/
theorem isIso_loopToHoPullback {L : SSet.{u}} (ℓ : 𝟙_ SSet.{u} ⟶ L) :
    IsIso (loopToHoPullback ℓ) := by
  let x : (Δ[0] : SSet.{u}) ⟶ L := toUnit _ ≫ ℓ
  let G : hoPullback x x ⊗ Δ[1] ⟶ L := (β_ _ _).hom ≫ uncurry (hoPullback.path x x)
  have hG : (hoPullback x x ◁ (∂Δ[1]).ι) ≫ G = toUnit _ ≫ ℓ := by
    refine boundary_comp_eq_of_ends fun i => ?_
    rw [← incl_braiding, Category.assoc, SymmetricCategory.symmetry_assoc,
      ← pathSpace.comp_ev]
    fin_cases i
    · exact (hoPullback.condition₀ x x).symm.trans
        (by rw [← Category.assoc, comp_toUnit])
    · exact (hoPullback.condition₁ x x).symm.trans
        (by rw [← Category.assoc, comp_toUnit])
  refine ⟨loopLift G hG, loopLevel_hom_ext ?_, hoPullback.hom_ext
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_⟩
  · rw [comp_whiskerRight, Category.assoc, whiskerRight_loopLift_loopEval, id_whiskerRight,
      Category.id_comp, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
      loopToHoPullback, hoPullback.mk_path, uncurry_curry, SymmetricCategory.symmetry_assoc]
  · rw [Category.assoc, loopToHoPullback, hoPullback.mk_path, Category.id_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, BraidedCategory.braiding_naturality_right_assoc,
      whiskerRight_loopLift_loopEval, SymmetricCategory.symmetry_assoc]

/-- Loops as paths, naturally. -/
theorem loopToHoPullback_naturality {L L' : SSet.{u}} {ℓ : 𝟙_ SSet.{u} ⟶ L}
    {ℓ' : 𝟙_ SSet.{u} ⟶ L'} (f : L ⟶ L') (hf : ℓ ≫ f = ℓ') :
    loopToHoPullback ℓ ≫ hoPullback.map (f' := toUnit _ ≫ ℓ') (g' := toUnit _ ≫ ℓ') (𝟙 _) (𝟙 _) f
        (by rw [Category.assoc, hf, Category.id_comp])
        (by rw [Category.assoc, hf, Category.id_comp]) =
      LoopLevel.map f hf ≫ loopToHoPullback ℓ' := by
  refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  simp only [Category.assoc, hoPullback.map_path, loopToHoPullback, hoPullback.mk_path_assoc,
    hoPullback.mk_path]
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry, Category.assoc,
    BraidedCategory.braiding_naturality_right_assoc, LoopLevel.map_loopEval]

/-- A map of connected Kan complexes whose map of loop objects is a weak equivalence is a weak
equivalence. -/
theorem isWeakEquivalence_of_loopLevel_map {L L' : SSet.{u}} [SSet.KanComplex L]
    [SSet.KanComplex L'] [Subsingleton (SSet.π₀ L)] [Subsingleton (SSet.π₀ L')]
    {ℓ : 𝟙_ SSet.{u} ⟶ L} {ℓ' : 𝟙_ SSet.{u} ⟶ L'} (f : L ⟶ L') (hf : ℓ ≫ f = ℓ')
    (h : IsWeakEquivalence (LoopLevel.map f hf)) : IsWeakEquivalence f := by
  subst hf
  refine isWeakEquivalence_of_hoPullback_map f (toUnit _ ≫ ℓ) ?_
  have h₀ : IsWeakEquivalence (loopToHoPullback ℓ) :=
    @isWeakEquivalence_of_isIso _ _ _ (isIso_loopToHoPullback ℓ)
  have h₁ : IsWeakEquivalence (loopToHoPullback (ℓ ≫ f)) :=
    @isWeakEquivalence_of_isIso _ _ _ (isIso_loopToHoPullback (ℓ ≫ f))
  exact h₀.of_comp_left
    (show IsWeakEquivalence (loopToHoPullback ℓ ≫ _) from
      (loopToHoPullback_naturality f rfl).symm ▸ h.comp h₁)

end CobordismProgram
