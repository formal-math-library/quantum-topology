import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.InfinityCat.Sifted.FibreProducts
import Canon.Bridge.Proofs.InfinityCat.SiftedShapes
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.InfinityCat.FiniteStages.Singles

/-!
# Values of finitary functors on sifted simplicial formal coproducts

The diagonals of the powers of a sifted simplicial set are cofinal.  Hence, for a simplicial
formal coproduct with sifted indices whose operators fixing the first vertex are isomorphisms on
members, the chains of finite stages with constant indices are weakly equivalent to all chains,
and a finitary functor sends the formal coproduct to the colimit of its values at the members:
the latter map by a weak equivalence to the values.

See more: Lurie, *Higher topos theory*, Lemma 5.5.8.11.

## Main results

* `InfinityCat.FiniteStages.isCofinal_powersDiag`
* `InfinityCat.FiniteStages.isWeakEquivalence_singleValuesι`
-/

universe u v w

open CategoryTheory MonoidalCategory Limits Simplicial Opposite CobordismProgram.Bisimplicial
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat.FiniteStages

/-- A list of length `m + 1` is its first entry and the others. -/
def powersCons (K : SSet.{u}) (m : ℕ) : K ⊗ powers K m ⟶ powers K (m + 1) where
  app _ := ↾fun z i => Fin.cases z.1 (fun j => z.2 ⟨j⟩) i.down
  naturality _ _ θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => funext fun ⟨i⟩ => ?_
    induction i using Fin.cases <;> rfl

instance isIso_powersCons (K : SSet.{u}) (m : ℕ) : IsIso (powersCons K m) := by
  have : ∀ n, IsIso ((powersCons K m).app n) := fun n =>
    (CategoryTheory.isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun s => (s ⟨0⟩, fun j => s ⟨j.down.succ⟩), fun _ => rfl,
        fun s => funext fun ⟨i⟩ => by induction i using Fin.cases <;> rfl⟩)
  exact NatIso.isIso_of_isIso_app _

/-- The diagonals of the powers of a sifted simplicial set are cofinal. -/
theorem isCofinal_powersDiag {K : SSet.{u}} (hK : IsSifted K) (m : ℕ) :
    SSet.IsCofinal (powersDiag K m) := by
  induction m with
  | zero =>
    let q : (Δ[0] : SSet.{u}) ⟶ powers K 0 :=
      { app := fun _ => ↾fun _ i => i.down.elim0
        naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => funext fun i =>
          i.down.elim0 }
    have hext : ∀ {T : SSet.{u}} (f g : T ⟶ powers K 0), f = g := fun f g =>
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => funext fun i => i.down.elim0
    have : IsIso q :=
      ⟨SSet.toPt_o (powers K 0), SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, hext _ _⟩
    rw [hext (powersDiag K 0) (SSet.toPt_o K ≫ q)]
    exact (SSet.isCofinal_toPt_of_isWeakEquivalence hK.isWeakEquivalence_toPt).comp
      (SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso q))
  | succ m ih =>
    have e : powersDiag K (m + 1) =
        (lift (𝟙 K) (𝟙 K) ≫ (𝟙 K ⊗ₘ powersDiag K m)) ≫ powersCons K m :=
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => funext fun ⟨i⟩ => by
        induction i using Fin.cases <;> rfl
    rw [e]
    exact (((Export.isCofinal_iff_o _).1 hK.2).comp
      ((SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso (𝟙 K))).tensorHom
        ih)).comp
      (SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso _))

variable {C : Type v} [Category.{w} C] {G : FormalCoproduct.{u} C ⥤ Type u}
  {𝕏 : SimplexCategoryᵒᵖ ⥤ FormalCoproduct.{u} C}

/-- Over sifted indices the chains with constant indices are weakly equivalent to all chains. -/
theorem isWeakEquivalence_diagColumnIncl (h𝕏 : PreservesStart 𝕏) (hK : IsSifted (indexSet 𝕏))
    {r : ℕ} (c : ComposableArrows Arity.{u} r) :
    HigherCat.IsWeakEquivalence (diagColumnIncl G 𝕏 c) := by
  let ω := columnProj G 𝕏 c
  let v := powersDiag (indexSet 𝕏) (c.obj (Fin.last r)).len
  have hω : SSet.leftFibrations ω := leftFibrations_columnProj h𝕏 c
  have h := hω.isWeakEquivalence_baseChange_snd
    ((Export.isCofinal_iff_o v).2 (isCofinal_powersDiag hK _))
  let e := (isPullback_diagColumn G 𝕏 c).isoIsPullback _ _ (SSet.baseChange.isPullback ω v)
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1 ?_
  rw [show diagColumnIncl G 𝕏 c = e.hom ≫ (SSet.baseChange.complex ω v).ι ≫ snd _ _ from
    ((isPullback_diagColumn G 𝕏 c).isoIsPullback_hom_fst _ _ _).symm]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp h

/-- The diagonal of a bisimplicial set does not see which direction comes first. -/
def diagFlipIso (W : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : diag.obj W.flip ≅ diag.obj W :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {n m} θ => by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact NatTrans.naturality_apply (W.map θ) θ x

/-- The diagonal of a map which is a weak equivalence in each degree of the other direction is a
weak equivalence. -/
theorem isWeakEquivalence_diag_map_of_flip {W Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (α : W ⟶ Z)
    (h : ∀ r, HigherCat.IsWeakEquivalence (X := W.flip.obj r) (Y := Z.flip.obj r)
      (((flipFunctor _ _ _).map α).app r)) :
    HigherCat.IsWeakEquivalence (diag.map α) := by
  have e : diag.map α = (diagFlipIso W).inv ≫ diag.map ((flipFunctor _ _ _).map α) ≫
      (diagFlipIso Z).hom :=
    SSet.hom_ext fun _ => rfl
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_diag_map _ h).comp (HigherCat.isWeakEquivalence_of_isIso _))

/-- Over sifted indices the stages at the members are weakly equivalent to all stages. -/
theorem isWeakEquivalence_diag_singlesι (h𝕏 : PreservesStart 𝕏) (hK : IsSifted (indexSet 𝕏)) :
    HigherCat.IsWeakEquivalence
      (diag.map (Functor.whiskerLeft 𝕏 (singlesι (stagesNerve G)))) := by
  refine isWeakEquivalence_diag_map_of_flip _ fun r => ?_
  refine (HigherCat.isWeakEquivalence_of_isIso (allChains G 𝕏 r)).of_comp_right ?_
  rw [← singleChains_incl]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (HigherCat.isWeakEquivalence_sigmaMap _ fun c => isWeakEquivalence_diagColumnIncl h𝕏 hK c)

variable (G 𝕏) in
/-- The diagonal of the discrete values is the simplicial set of values. -/
def diagValuesIso : diag.obj (𝕏 ⋙ G ⋙ HigherCat.discrete) ≅ values G 𝕏 :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

variable (G 𝕏) in
/-- The diagonal of the discrete values at the members is the simplicial set of these values. -/
def diagSinglesIso : diag.obj (𝕏 ⋙ singles (G ⋙ HigherCat.discrete)) ≅ singleValues G 𝕏 :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- A degreewise weak equivalence of functors is one on the values at the members. -/
theorem isWeakEquivalence_singlesMap_app {H H' : FormalCoproduct.{u} C ⥤ SSet.{u}} (α : H ⟶ H')
    (h : ∀ X, HigherCat.IsWeakEquivalence (α.app X)) (X : FormalCoproduct.{u} C) :
    HigherCat.IsWeakEquivalence ((singlesMap α).app X) :=
  HigherCat.isWeakEquivalence_sigmaMap (fun σ : X.I => α.app (single X σ))
    fun σ => h (single X σ)

/-- Over sifted indices a finitary functor has weakly equivalent discrete values at the members
and at the whole. -/
theorem isWeakEquivalence_diag_singlesι_discrete (hG : IsFinitary G) (h𝕏 : PreservesStart 𝕏)
    (hK : IsSifted (indexSet 𝕏)) :
    HigherCat.IsWeakEquivalence
      (diag.map (Functor.whiskerLeft 𝕏 (singlesι (G ⋙ HigherCat.discrete)))) := by
  have hT := isWeakEquivalence_diag_map (Functor.whiskerLeft 𝕏 (totals G))
    fun n => hG.isWeakEquivalence_totals (𝕏.obj n)
  have hS := (isWeakEquivalence_diag_singlesι (G := G) h𝕏 hK).comp hT
  rw [← diag.map_comp, ← Functor.whiskerLeft_comp, ← singlesMap_ι, Functor.whiskerLeft_comp,
    diag.map_comp] at hS
  exact (isWeakEquivalence_diag_map (Functor.whiskerLeft 𝕏 (singlesMap (totals G)))
    fun n => isWeakEquivalence_singlesMap_app (totals G) hG.isWeakEquivalence_totals (𝕏.obj n)).of_comp_left hS

variable (G 𝕏) in
theorem singleValuesι_eq : singleValuesι G 𝕏 = (diagSinglesIso G 𝕏).inv ≫
    diag.map (Functor.whiskerLeft 𝕏 (singlesι (G ⋙ HigherCat.discrete))) ≫
      (diagValuesIso G 𝕏).hom :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- A finitary functor sends a simplicial formal coproduct with sifted indices, whose operators
fixing the first vertex are isomorphisms on members, to values weakly equivalent to its values at
the members. -/
theorem isWeakEquivalence_singleValuesι (hG : IsFinitary G) (h𝕏 : PreservesStart 𝕏)
    (hK : IsSifted (indexSet 𝕏)) : HigherCat.IsWeakEquivalence (singleValuesι G 𝕏) := by
  rw [singleValuesι_eq]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_diag_singlesι_discrete hG h𝕏 hK).comp
      (HigherCat.isWeakEquivalence_of_isIso _))

end InfinityCat.FiniteStages
