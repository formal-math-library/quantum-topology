/-
Universal cocones with actions at a marked interval are equivalent, actions included.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Evaluation
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Action

/-!
# Universal cocones with actions at a marked interval

Let `τ` be a universal cocone and `σ` a factorization homology of one surface, each with an action
that puts the marked disc next to a family pushed away.  The equivalence that carries `τ` to `σ`
then commutes with the two actions, naturally in the acting object.  It carries associativity
isomorphisms that are those of the slide at the values into each other, likewise automorphisms that
move the marked disc along loops, and the actions of the unit on the distinguished objects.

## Main results

* `FactorizationHomology.Bridge.exists_natural_commutation`: the isomorphism, natural in the
  acting object.
* `FactorizationHomology.Bridge.exists_equivalence_of_joinCoconeIso`: the equivalence.
* `FactorizationHomology.Bridge.commutation_unit`,
  `commutation_marked`, `commutation_tensor`: the unit is carried along,
  also at the distinguished objects.
-/

universe w v u uD uS

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

open Canon (BalancedBraided DiscValue DiscEmbeddings DiscConfiguration SurfaceOrientation
  MarkedInterval PresentableLinearCategory IsCocontinuousBilinear)

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S} {I : MarkedInterval o}
  {D D' : PresentableLinearCategory.{w, v, uD} k}
  {σ : Canon.DiscCocone k A D.carrier o} {τ : Canon.DiscCocone k A D'.carrier o}
  {act : A ⥤ D.carrier ⥤ D.carrier} {act' : A ⥤ D'.carrier ⥤ D'.carrier}
  (T : MarkedInterval.JoinCoconeIso I σ act) (T' : MarkedInterval.JoinCoconeIso I τ act')
  (Φ : D' ⟶ D) (f : ((τ.postcompFunctor D).obj Φ).Hom σ)

/-- The comparison at one family is natural in the label. -/
theorem comparisonAt_label {E : Type*} [Category.{v} E] [Preadditive E] [Linear k E]
    {ρ : Canon.DiscCocone k A E o} {F : A ⥤ E ⥤ E} (R : MarkedInterval.JoinCoconeIso I ρ F)
    {r : ℕ} (e : DiscEmbeddings o r) {a b : A} (g : a ⟶ b) (X : Fin r → A) :
    (F.map g).app (ρ.value.obj e X) ≫ (R.comparisonAt e b X).hom =
      (R.comparisonAt e a X).hom ≫ ((ρ.value (r + 1)).obj ⟨I.join r e⟩).map
        (((Canon.DiscTuple.prepend A r).map g).app X) :=
  congrArg (fun t => (t.app ⟨e⟩).app X) ((R.comparison r).hom.naturality g)

/-- Acting and then the functor, followed by carrying over: the comparison, carried over and
undone. -/
theorem shiftAt_carry (a : A) {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) :
    ((shiftAt T T' Φ f a e X).hom ≫ (act.obj a).map (carryAt Φ f e X).hom) ≫
        (T.comparisonAt e a X).hom =
      Φ.functor.map (T'.comparisonAt e a X).hom ≫
        (carryAt Φ f (I.join r e) (Fin.cons a X)).hom := by
  simp only [shiftAt, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

/-- The isomorphism at one family is natural in the acting object. -/
theorem shiftAt_natural {a b : A} (g : a ⟶ b) {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) :
    Φ.functor.map ((act'.map g).app (τ.value.obj e X)) ≫ (shiftAt T T' Φ f b e X).hom =
      (shiftAt T T' Φ f a e X).hom ≫ (act.map g).app (Φ.functor.obj (τ.value.obj e X)) := by
  have h := natural_across Φ.functor (shiftAt_carry T T' Φ f a e X) (shiftAt_carry T T' Φ f b e X)
    (m₂ := T.comparisonAt e b X) (comparisonAt_label T' e g X) (comparisonAt_label T e g X)
    (homAt_natural f (I.join r e) _)
  rw [← cancel_mono ((act.obj b).map (carryAt Φ f e X).hom), Category.assoc, Category.assoc,
    ← (act.map g).naturality]
  exact h.trans (Category.assoc _ _ _)

/-- If `τ` is universal, the actions commute with the functor that carries `τ` to `σ`, naturally in
the acting object. -/
theorem exists_natural_commutation (hτ : τ.IsUniversal) (hc : IsCocontinuousBilinear k act)
    (hc' : IsCocontinuousBilinear k act') :
    ∃ ψ : act' ⋙ (Functor.whiskeringRight _ _ _).obj Φ.functor ≅
        act ⋙ (Functor.whiskeringLeft _ _ _).obj Φ.functor,
      ∀ (a : A) {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A),
        (ψ.hom.app a).app (τ.value.obj e X) = (shiftAt T T' Φ f a e X).hom := by
  choose ψ hψ using fun a => exists_commutation T T' Φ f hτ.isFactorizationHomology hc hc' a
  refine ⟨NatIso.ofComponents (fun a => ψ a) fun {a b} g => ?_, fun a {r} e X => hψ a e X⟩
  have := Φ.linear
  have := Φ.preservesColimits
  have := (hc'.cocontinuousLinear_left a).additive
  have := (hc'.cocontinuousLinear_left a).linear
  have := (hc'.cocontinuousLinear_left a).preservesColimits
  have := (hc.cocontinuousLinear_left b).additive
  have := (hc.cocontinuousLinear_left b).linear
  have := (hc.cocontinuousLinear_left b).preservesColimits
  refine Canon.DiscCocone.natTrans_ext_values hτ (C := D)
    (F := act'.obj a ⋙ Φ.functor) (G := Φ.functor ⋙ act.obj b)
    ⟨inferInstance, inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance, inferInstance⟩
    fun r e X => ?_
  change Φ.functor.map _ ≫ (ψ b).hom.app _ = (ψ a).hom.app _ ≫ (act.map g).app _
  rw [hψ, hψ]
  exact shiftAt_natural T T' Φ f g e X

variable {Φ} {f}
  (ψ : act' ⋙ (Functor.whiskeringRight _ _ _).obj Φ.functor ≅
    act ⋙ (Functor.whiskeringLeft _ _ _).obj Φ.functor)
  (hψ : ∀ (a : A) {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A),
    (ψ.hom.app a).app (τ.value.obj e X) = (shiftAt T T' Φ f a e X).hom)

/-- Acting on the distinguished object, carried over to the distinguished object acted on. -/
def carryActed (a : A) :
    Φ.functor.obj ((act'.obj a).obj τ.distinguished) ≅ (act.obj a).obj σ.distinguished :=
  (ψ.app a).app τ.distinguished ≪≫
    (act.obj a).mapIso (carryAt Φ f (DiscEmbeddings.empty o) Fin.elim0)

include hψ in
/-- Carrying the acted distinguished object over commutes with the marked values. -/
theorem commutation_marked (a : A) :
    (carryActed (f := f) ψ a).hom ≫ (T.markedValue a).hom =
      Φ.functor.map (T'.markedValue a).hom ≫
        (carryAt Φ f I.disc (Fin.cons a Fin.elim0)).hom :=
  marked_across Φ.functor (act.obj a) (act'.obj a) (hψ a _ _) (carry_cast Φ f _ _)

include hψ in
/-- The commutation carries the action of the unit on the distinguished object. -/
theorem commutation_unit :
    (carryActed (f := f) ψ (𝟙_ A)).hom ≫
        T.unitIso.hom ≫ (carryAt Φ f (DiscEmbeddings.empty o) Fin.elim0).inv =
      Φ.functor.map T'.unitIso.hom :=
  unit_across Φ.functor (ω := carryAt Φ f (DiscEmbeddings.empty o) Fin.elim0)
    (t := T.unitIso.hom) rfl rfl
    (commutation_marked T T' ψ hψ (𝟙_ A))
    (carry_comp Φ f (carry_symm Φ f (homAt_unit f _ _)) (carry_cast Φ f _ _))

include hψ in
/-- Carrying over commutes with acting twice on the distinguished objects. -/
theorem commutation_tensor (a b : A) :
    Φ.functor.map (T'.tensorIso a b).hom ≫ (carryActed (f := f) ψ (a ⊗ b)).hom =
      (ψ.hom.app b).app ((act'.obj a).obj τ.distinguished) ≫
        (act.obj b).map (carryActed (f := f) ψ a).hom ≫ (T.tensorIso a b).hom := by
  have hc₁ : (ψ.hom.app b).app (τ.value.obj I.disc (Fin.cons a Fin.elim0)) ≫
      (act.obj b).map (carryAt Φ f I.disc (Fin.cons a Fin.elim0)).hom ≫
        (T.comparisonAt I.disc b (Fin.cons a Fin.elim0)).hom =
      Φ.functor.map (T'.comparisonAt I.disc b (Fin.cons a Fin.elim0)).hom ≫
        (carryAt Φ f (I.join 1 I.disc) (Fin.cons b (Fin.cons a Fin.elim0))).hom := by
    rw [hψ, ← Category.assoc]
    exact shiftAt_carry T T' Φ f b _ _
  have hR : Φ.functor.map ((DiscValue.relabelAt (τ.relabel (Canon.swapFirst 0)) _
        (Fin.cons b (Fin.cons a Fin.elim0))).symm ≪≫
      τ.value.cast rfl (Canon.DiscTuple.cons_swapFirst a b Fin.elim0).symm ≪≫
      (τ.value.transport I.motion _).symm ≪≫
      DiscValue.fuseAt τ.fuse I.disc (Fin.cons a (Fin.cons b Fin.elim0))).hom ≫
        (carryAt Φ f I.disc _).hom =
    (carryAt Φ f (I.join 1 I.disc) (Fin.cons b (Fin.cons a Fin.elim0))).hom ≫
      ((DiscValue.relabelAt (σ.relabel (Canon.swapFirst 0)) _
        (Fin.cons b (Fin.cons a Fin.elim0))).symm ≪≫
      σ.value.cast rfl (Canon.DiscTuple.cons_swapFirst a b Fin.elim0).symm ≪≫
      (σ.value.transport I.motion _).symm ≪≫
      DiscValue.fuseAt σ.fuse I.disc (Fin.cons a (Fin.cons b Fin.elim0))).hom :=
    carry_comp Φ f (carry_symm Φ f (homAt_relabel f _ _ _)) (carry_comp Φ f
      (carry_cast Φ f _ _) (carry_comp Φ f (carry_symm Φ f (carry_transport Φ f I.motion _))
        (homAt_fuse f _ _)))
  exact tensor_across Φ.functor (act.obj b) (act'.obj b) (ψ.hom.app b) hc₁
    (commutation_marked T T' ψ hψ a) (commutation_marked T T' ψ hψ (a ⊗ b)) hR
    (comp_assoc₅ _ _ _ _ _) (comp_assoc₅ _ _ _ _ _)

/-- A universal cocone and a factorization homology of one surface with actions at one marked
interval: an equivalence carries the cocone to the other and commutes with the actions, naturally
in the acting object. -/
theorem exists_equivalence_of_joinCoconeIso (hτ : τ.IsUniversal)
    (hσ : σ.IsFactorizationHomology) (hc : IsCocontinuousBilinear k act)
    (hc' : IsCocontinuousBilinear k act') :
    ∃ (Φ : D' ⟶ D) (f : ((τ.postcompFunctor D).obj Φ).Hom σ)
      (ψ : act' ⋙ (Functor.whiskeringRight _ _ _).obj Φ.functor ≅
        act ⋙ (Functor.whiskeringLeft _ _ _).obj Φ.functor), Φ.functor.IsEquivalence ∧
      ∀ (a : A) {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A),
        (ψ.hom.app a).app (τ.value.obj e X) = (shiftAt T T' Φ f a e X).hom := by
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ :=
    exists_isEquivalence_of_isFactorizationHomology hσ hτ.isFactorizationHomology
  obtain ⟨ψ, hψ⟩ := exists_natural_commutation T T' Φ i.hom hτ hc hc'
  exact ⟨Φ, i.hom, ψ, hΦ, hψ⟩

end FactorizationHomology.Bridge

end
