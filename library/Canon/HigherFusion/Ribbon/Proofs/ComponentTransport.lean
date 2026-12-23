import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.HigherCat.CoherentYoneda

/-!
# Weak equivalences carried along coherent transformations

A coherent transformation into a diagram of Kan complexes whose components are weak equivalences
is a strictly natural map into the injective replacement that is a levelwise weak equivalence.
So an arrow of indices acts by a weak equivalence on the source as soon as it does on the target.

## Main results

* `HigherFusion.exists_map_of_component`, `HigherFusion.isWeakEquivalence_map_of_component`,
  `HigherFusion.isWeakEquivalence_precomp_of_component`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open Canon (InjectiveReplacement.prism InjectiveReplacement.Family)

noncomputable section

namespace HigherFusion

variable {D : Type} [SmallCategory D] {F T : D ⥤ SSet.{0}}

/-- The value of a family at the string of length zero on its index. -/
def evalIndex (Y : D ⥤ SSet.{0}) (j : D) :
    (Canon.InjectiveReplacement.obj Y).obj j ⟶ Y.obj j :=
  lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
    InjectiveReplacement.prism (𝟙 ((Canon.InjectiveReplacement.obj Y).obj j))
      (ComposableArrows.mk₀ j) (𝟙 j)

/-- The value of a constant family is its map. -/
theorem unit_evalIndex (Y : D ⥤ SSet.{0}) (j : D) :
    (Canon.InjectiveReplacement.unit Y).app j ≫ evalIndex Y j = 𝟙 (Y.obj j) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun y => ?_
  change (Y.map (𝟙 j ≫ (ComposableArrows.mk₀ j).map (homOfLE (Fin.zero_le (Fin.last 0))))).app l
    ((SSet.yonedaEquiv.symm y).app l (Canon.mapSpace.idSimplex l)) = y
  have e : 𝟙 j ≫ (ComposableArrows.mk₀ j).map (homOfLE (Fin.zero_le (Fin.last 0))) = 𝟙 j :=
    (Category.id_comp _).trans ((ComposableArrows.mk₀ j).map_id 0)
  refine (congrArg (fun g => (Y.map g).app l _) e).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id j) l) _).trans ?_
  exact (Y.obj j).map_id_apply l y

/-- **A coherent transformation with weak equivalences as components is a strict natural map
into the injective replacement that is a levelwise weak equivalence.** -/
theorem exists_map_of_component (v : (HigherCat.coherentNat F T) _⦋0⦌)
    (hv : ∀ d, HigherCat.IsWeakEquivalence (HigherCat.coherentNat.component v d)) :
    ∃ c : F ⟶ Canon.InjectiveReplacement.obj T, Canon.IsLevelwiseWeakEquivalence c := by
  let ψ := HigherCat.Bridge.coherentEquiv F T Δ[0] v
  let c : F ⟶ Canon.InjectiveReplacement.obj T :=
    { app := fun j => lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ ψ.app j
      naturality := fun d d' f => by
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        rw [← ψ.naturality f]
        exact SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => rfl }
  have hc : ∀ j, c.app j ≫ evalIndex T j = HigherCat.coherentNat.component v j := fun j => by
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_
    let t₀ : (Δ[0] : SSet.{0}).obj l :=
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : F.obj j ⟶ Δ[0]).app l x
    let z : (F.obj j ⊗ (Δ[0] : SSet.{0})).obj l := (x, t₀)
    change ((InjectiveReplacement.Family.app (HigherCat.Bridge.prismFamily v.2 j)
      (ComposableArrows.mk₀ j) (𝟙 j))).app l
      ((SSet.yonedaEquiv.symm z).app l (Canon.mapSpace.idSimplex l), t₀) = _
    have hz : (SSet.yonedaEquiv.symm z).app l (Canon.mapSpace.idSimplex l) = z :=
      (F.obj j ⊗ (Δ[0] : SSet.{0})).map_id_apply l z
    rw [hz]
    refine congrArg (fun y => (v.1 0 (ComposableArrows.mk₀ j)).app l y) (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id j) l) x
  refine ⟨c, fun j => (Canon.IsWeakEquivalence.comp_iff_left ?_).1 (by
    rw [hc]; exact (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hv j))⟩
  exact (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit T j)).1 (by
      rw [unit_evalIndex]; exact Canon.IsWeakEquivalence.id _)

/-- **An arrow acts on the source by a weak equivalence when it does on the target**, along a
coherent transformation with weak equivalences as components. -/
theorem isWeakEquivalence_map_of_component (v : (HigherCat.coherentNat F T) _⦋0⦌)
    (hv : ∀ d, HigherCat.IsWeakEquivalence (HigherCat.coherentNat.component v d))
    {d d' : D} (f : d ⟶ d') (h : HigherCat.IsWeakEquivalence (T.map f)) :
    HigherCat.IsWeakEquivalence (F.map f) := by
  obtain ⟨c, hc⟩ := exists_map_of_component v hv
  have hT : Canon.IsWeakEquivalence ((Canon.InjectiveReplacement.obj T).map f) := by
    refine (Canon.IsWeakEquivalence.comp_iff_right
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit T d)).1 ?_
    rw [← NatTrans.naturality]
    exact ((HigherCat.Bridge.isWeakEquivalence_iff _).2 h).comp
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit T d')
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((Canon.IsWeakEquivalence.comp_iff_left (hc d')).1 ?_)
  rw [c.naturality]
  exact (hc d).comp hT

/-- **Coherent transformations into the source invert the maps that those into the target
invert**, along a coherent transformation with weak equivalences as components between diagrams
of Kan complexes. -/
theorem isWeakEquivalence_precomp_of_component (v : (HigherCat.coherentNat F T) _⦋0⦌)
    (hv : ∀ d, HigherCat.IsWeakEquivalence (HigherCat.coherentNat.component v d))
    (hF : ∀ d, SSet.KanComplex (F.obj d)) (hT : ∀ d, SSet.KanComplex (T.obj d))
    {X Y : D ⥤ SSet.{0}} (m : X ⟶ Y)
    (hm : HigherCat.IsWeakEquivalence (HigherCat.coherentNat.precomp m T)) :
    HigherCat.IsWeakEquivalence (HigherCat.coherentNat.precomp m F) := by
  obtain ⟨c, hc⟩ := exists_map_of_component v hv
  have hF' := Canon.InjectiveReplacement.isInjectivelyFibrant hF
  have hT' := Canon.InjectiveReplacement.isInjectivelyFibrant hT
  have hT'' := Canon.InjectiveReplacement.isInjectivelyFibrant
    (Y := Canon.InjectiveReplacement.obj T) fun d => hT'.kanComplex_obj d
  have h₁ : ∀ W, Canon.IsWeakEquivalence
      (Canon.mapSpace.postcomp W (Canon.InjectiveReplacement.map c)) := fun W =>
    Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_map hc) hF' hT'' W
  have h₂ : ∀ W, Canon.IsWeakEquivalence (Canon.mapSpace.postcomp W
      (Canon.InjectiveReplacement.unit (Canon.InjectiveReplacement.obj T))) := fun W =>
    Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _) hT' hT'' W
  have sq : ∀ {Z Z' : D ⥤ SSet.{0}} (g : Z ⟶ Z'),
      Canon.mapSpace.precomp m Z ≫ Canon.mapSpace.postcomp X g =
        Canon.mapSpace.postcomp Y g ≫ Canon.mapSpace.precomp m Z' := fun g =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      NatTrans.ext (funext fun _ => Category.assoc _ _ _)
  have hm' : Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp m (Canon.InjectiveReplacement.obj T)) := by
    refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso
      (HigherCat.Bridge.coherentNatIso Y T).hom)).1 ?_
    rw [← HigherCat.Bridge.precomp_coherentNatIso]
    exact ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hm).comp
      (Canon.IsWeakEquivalence.of_isIso _)
  have hm'' : Canon.IsWeakEquivalence (Canon.mapSpace.precomp m
      (Canon.InjectiveReplacement.obj (Canon.InjectiveReplacement.obj T))) := by
    refine (Canon.IsWeakEquivalence.comp_iff_right (h₂ Y)).1 ?_
    rw [← sq]
    exact hm'.comp (h₂ X)
  have key : Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp m (Canon.InjectiveReplacement.obj F)) := by
    refine (Canon.IsWeakEquivalence.comp_iff_left (h₁ X)).1 ?_
    rw [sq]
    exact (h₁ Y).comp hm''
  rw [HigherCat.Bridge.precomp_eq]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (((HigherCat.Bridge.isWeakEquivalence_iff _).1 key).comp
      (HigherCat.isWeakEquivalence_of_isIso _))

end HigherFusion

end
