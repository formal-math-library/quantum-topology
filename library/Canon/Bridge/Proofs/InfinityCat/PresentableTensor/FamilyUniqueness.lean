import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FamilyAdjoint
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FamilyOperations
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeFamily

/-!
# The targets of a universal family are determined by it

If two maps of two variables have universal families along one functor, the arrows into their
values are equivalent over the base, by the Yoneda lemma.  For the targets `(a, (c, d)) ↦ H(c, a)`
with arrows out of `d` this makes the two maps `H` naturally equivalent: the equivalence carries
the identity of `H(c, a)` to the component of a transformation, with inverse the component of the
inverse equivalence.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.11.

## Main definitions and results

* `InfinityCat.IsUniversalFamily.exists_comparison`: the comparison of the arrows.
* `InfinityCat.evalPair`: the map `(a, (c, d)) ↦ H(c, a)`.
* `InfinityCat.natEquiv_of_isUniversalFamily`: two such maps are naturally equivalent.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.edgewiseSubdivision (toOp toSelf)
open Truncated.HomotopyCategory (homMk)

noncomputable section

namespace InfinityCat

open SSet.TwistedArrow

variable {A X Y T : SSet.{u}} {f : Y ⟶ X} {g₁ g₂ : A ⊗ Y.op ⟶ X}

/-- A map over the base to the arrows carries vertically homotopic maps to the same classes. -/
theorem arrowsBetween.haveSameClass {Z : SSet.{u}} {q : Z ⟶ Y.op ⊗ A} {F G : T ⟶ Z}
    (h : AreNaturallyEquivalentOver q F G) (χ : Z ⟶ arrowsBetween f g₁)
    (hχ : χ ≫ arrowsBetween.proj f g₁ ≫ (β_ A Y.op).hom = q) (t : T _⦋0⦌) :
    HaveSameClass ((F ≫ χ ≫ pullback.fst _ _).app _ t) ((G ≫ χ ≫ pullback.fst _ _).app _ t) := by
  obtain ⟨-, k, k₀, k₁, hk, -⟩ := h
  have hk' : (k ≫ χ) ≫ arrowsBetween.proj f g₁ =
      fst T Δ[1] ≫ (F ≫ χ) ≫ arrowsBetween.proj f g₁ := by
    rw [← cancel_mono (β_ A Y.op).hom]
    simpa only [Category.assoc, hχ] using hk
  have key := haveSameClass_of_homotopy ((k ≫ χ) ≫ pullback.fst _ _) (W := T) (X := X) ?_ ?_ t
  · rwa [← Category.assoc, reassoc_of% k₀, ← Category.assoc, reassoc_of% k₁, Category.assoc,
      Category.assoc] at key
  · rw [Category.assoc, (arrowsBetween.ends _).1, ← Category.assoc (k ≫ χ),
      hk']
    simp only [Category.assoc, ι₀_fst_assoc]
  · rw [Category.assoc, (arrowsBetween.ends _).2, ← Category.assoc (k ≫ χ),
      hk']
    simp only [Category.assoc, ι₀_fst_assoc]

variable [Quasicategory A] [Quasicategory X] [Quasicategory Y]

/-- **Comparison of the arrows of two universal families along one functor.** -/
theorem IsUniversalFamily.exists_comparison {V : Y ⟶ A}
    {φ₁ φ₂ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X}
    (h₁ : IsUniversalFamily f g₁ V φ₁) (h₁' : IsArrowFamily f g₁ V φ₁)
    (h₂ : IsUniversalFamily f g₂ V φ₂) (h₂' : IsArrowFamily f g₂ V φ₂) :
    ∃ (μ : arrowsBetween f g₁ ⟶ arrowsBetween f g₂) (μ' : arrowsBetween f g₂ ⟶ arrowsBetween f g₁),
      μ ≫ arrowsBetween.proj f g₂ = arrowsBetween.proj f g₁ ∧
      μ' ≫ arrowsBetween.proj f g₁ = arrowsBetween.proj f g₂ ∧
      (∀ v, HaveSameClass ((pullback.fst _ _ : arrowsBetween f g₁ ⟶ _).app _ v)
        ((pullback.fst _ _ : arrowsBetween f g₁ ⟶ _).app _ (μ'.app _ (μ.app _ v)))) ∧
      ∀ v, HaveSameClass ((pullback.fst _ _ : arrowsBetween f g₂ ⟶ _).app _ v)
        ((pullback.fst _ _ : arrowsBetween f g₂ ⟶ _).app _ (μ.app _ (μ'.app _ v))) := by
  obtain ⟨χ₁, e₁, i₁, hi₁, a₁, b₁⟩ := h₁.exists_isEquivalenceOver h₁'
  obtain ⟨χ₂, e₂, i₂, hi₂, a₂, b₂⟩ := h₂.exists_isEquivalenceOver h₂'
  refine ⟨i₁ ≫ χ₂, i₂ ≫ χ₁, ?_, ?_, fun v => ?_, fun v => ?_⟩
  · rw [← cancel_mono (β_ A Y.op).hom]
    simp only [Category.assoc, e₂, hi₁]
  · rw [← cancel_mono (β_ A Y.op).hom]
    simp only [Category.assoc, e₁, hi₂]
  · exact (arrowsBetween.haveSameClass b₁ (𝟙 _) (Category.id_comp _) v).symm.trans
      (arrowsBetween.haveSameClass a₂ χ₁ e₁ (i₁.app _ v))
  · exact (arrowsBetween.haveSameClass b₂ (𝟙 _) (Category.id_comp _) v).symm.trans
      (arrowsBetween.haveSameClass a₁ χ₂ e₂ (i₂.app _ v))

/-- The map `(a, (c, d)) ↦ H (c, a)`, with arrows out of `d`. -/
def evalPair {C : SSet.{u}} (H : C.op ⊗ A ⟶ X) : A ⊗ (C ⊗ X).op ⟶ X :=
  lift (snd _ _ ≫ opFunctor.map (fst C X)) (fst _ _) ≫ H

section EvalPair

variable {C : SSet.{u}} {H H' : C.op ⊗ A ⟶ X}

/-- The ends in `A ⊗ (C ⊗ X)ᵒᵖ` of the image under `H` of an arrow: its target and its source. -/
def evalPair.base (H : C.op ⊗ A ⟶ X) :
    edgewiseSubdivision.obj (C.op ⊗ A) ⟶ A ⊗ (C ⊗ X).op :=
  lift (toSelf _ ≫ snd _ _)
    (lift (toSelf _ ≫ fst _ _) (toOp _ ≫ opFunctor.map H) ≫ opTensor C X)

/-- The images under `H` of the arrows of its source, as arrows into the values of `H`. -/
def evalPair.arrows (H : C.op ⊗ A ⟶ X) :
    edgewiseSubdivision.obj (C.op ⊗ A) ⟶ arrowsBetween (snd C X) (evalPair H) :=
  pullback.lift (edgewiseSubdivision.map H) (evalPair.base H) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [evalPair.base, Category.assoc, twistedDiagonal_fst, map_comp_toOp, lift_fst,
        lift_snd_assoc]
      rw [opTensor_snd, lift_snd]
    · simp only [evalPair.base, evalPair, Category.assoc, twistedDiagonal_snd, map_comp_toSelf,
        lift_snd]
      simp only [← Category.assoc, comp_lift, lift_fst, lift_snd]
      rw [Category.assoc, opTensor_fst, lift_fst]
      simp only [← comp_lift, lift_fst_snd, Category.comp_id])

omit [Quasicategory A] [Quasicategory X] in
/-- The edge underlying the image of an identity. -/
theorem evalPair.arrows_app_idArrow (H : C.op ⊗ A ⟶ X) (y : (C.op ⊗ A : SSet.{u}) _⦋0⦌) :
    (pullback.fst _ _ : arrowsBetween (snd C X) (evalPair H) ⟶ _).app _
      ((evalPair.arrows H).app _ (idArrow y)) = idArrow (H.app _ y) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
    evalPair.arrows H ≫ pullback.fst _ _ = _) _) _).trans (map_idArrow H y)

omit [Quasicategory A] [Quasicategory X] in
/-- The ends of the image of an identity. -/
theorem evalPair.base_app_idArrow (H : C.op ⊗ A ⟶ X) (y : (C.op ⊗ A : SSet.{u}) _⦋0⦌) :
    (evalPair.base H).app _ (idArrow y) =
      (y.2, (opTensor C X).app _ (y.1, opObjEquiv.symm (H.app _ y))) := by
  have e : (SSet.const (idArrow y) : (Δ[0] : SSet.{u}) ⟶ _) ≫ evalPair.base H =
      lift (SSet.const y.2)
        (lift (SSet.const y.1) (SSet.const (opObjEquiv.symm (H.app _ y))) ≫ opTensor C X) := by
    simp only [evalPair.base, comp_lift, comp_lift_assoc]
    rw [← Category.assoc _ (toSelf _), ← Category.assoc _ (toSelf _), ← Category.assoc _ (toOp _),
      const_comp (idArrow y) (toSelf _), target_idArrow', const_comp (idArrow y) (toOp _),
      toOp_idArrow]
    simp only [const_comp]
    rfl
  have k := congrArg SSet.yonedaEquiv e
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at k
  exact k.trans (Prod.ext (SSet.yonedaEquiv_const _) (congrArg ((opTensor C X).app (op ⦋0⦌))
    (Prod.ext (SSet.yonedaEquiv_const _) (SSet.yonedaEquiv_const _))))

omit [Quasicategory A] [Quasicategory X] in
/-- A map over the base carries an arrow `w` into `H y` to `w` followed by the image of the
identity of `H y`. -/
theorem evalPair.homMk_app_eq
    {μ : arrowsBetween (snd C X) (evalPair H) ⟶ arrowsBetween (snd C X) (evalPair H')}
    (hμ : μ ≫ arrowsBetween.proj _ _ = arrowsBetween.proj _ _)
    (y : (C.op ⊗ A : SSet.{u}) _⦋0⦌) {d : X _⦋0⦌} (w : Edge d (H.app _ y))
    (z : Edge d (H'.app _ y)) (r : Edge (H.app _ y) (H'.app _ y))
    (v : (arrowsBetween (snd C X) (evalPair H)) _⦋0⦌)
    (hv : (pullback.fst _ _ : arrowsBetween (snd C X) (evalPair H) ⟶ _).app _ v = w.edge)
    (hv' : (arrowsBetween.proj (snd C X) (evalPair H)).app _ v =
      (y.2, (opTensor C X).app _ (y.1, opObjEquiv.symm d)))
    (hz : (pullback.fst _ _ : arrowsBetween (snd C X) (evalPair H') ⟶ _).app _ (μ.app _ v) =
      z.edge)
    (hr : (pullback.fst _ _ : arrowsBetween (snd C X) (evalPair H') ⟶ _).app _
      (μ.app _ ((evalPair.arrows H).app _ (idArrow y))) = r.edge) :
    homMk z.toTruncated = homMk w.toTruncated ≫ homMk r.toTruncated := by
  obtain ⟨σ, hσ₁, hσ₀, hσp, hσr⟩ := exists_edge_to w
  let s : Δ[1] ⟶ edgewiseSubdivision.obj X := SSet.yonedaEquiv.symm σ
  let b : Δ[1] ⟶ A ⊗ (C ⊗ X).op :=
    lift (SSet.const y.2) (lift (SSet.const y.1) (s ≫ toOp X) ≫ opTensor C X)
  have hsr : s ≫ toSelf X = SSet.const (H.app _ y) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hσr, Edge.id_edge]
    exact congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map t.op (H.app _ y))
      (Subsingleton.elim _ _)
  have hby : (H.app (op ⦋0⦌)) y = H.app _ ((y.1, y.2) : (C.op ⊗ A : SSet.{u}) _⦋0⦌) := rfl
  let ε : Δ[1] ⟶ arrowsBetween (snd C X) (evalPair H) := pullback.lift s b (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [b, Category.assoc, twistedDiagonal_fst, lift_fst, lift_snd_assoc]
      rw [opTensor_snd, lift_snd]
    · simp only [b, evalPair, Category.assoc, twistedDiagonal_snd, lift_snd]
      simp only [← Category.assoc, comp_lift, lift_fst, lift_snd]
      rw [Category.assoc, opTensor_fst, lift_fst, hsr, hby]
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_
      exact (NatTrans.naturality_apply H _ _).symm)
  let E := arrowsBetween (snd C X) (evalPair H)
  have hvertex : ∀ (j : Fin 2) (u : E _⦋0⦌),
      (edgewiseSubdivision.obj X).δ j σ = (pullback.fst _ _ : E ⟶ _).app _ u →
      (arrowsBetween.proj (snd C X) (evalPair H)).app _ u =
        (y.2, (opTensor C X).app _
          (y.1, (toOp X).app _ ((edgewiseSubdivision.obj X).δ j σ))) →
      E.δ j (SSet.yonedaEquiv ε) = u := fun j u h₁ h₂ => by
    refine (stdSimplex.yonedaEquiv_δ_comp ε j).symm.trans ((congrArg SSet.yonedaEquiv
      (?_ : SSet.stdSimplex.δ j ≫ ε = SSet.yonedaEquiv.symm u)).trans (Equiv.apply_symm_apply _ _))
    refine pullback.hom_ext ?_ ?_ <;> refine SSet.yonedaEquiv.injective ?_
    · rw [Category.assoc, pullback.lift_fst, SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm u),
        Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact h₁
    · rw [Category.assoc, pullback.lift_snd, SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm u),
        Equiv.apply_symm_apply, h₂]
      simp only [b, comp_lift, comp_lift_assoc, comp_const]
      refine Prod.ext (SSet.yonedaEquiv_const _) (congrArg ((opTensor C X).app (op ⦋0⦌))
        (Prod.ext (SSet.yonedaEquiv_const _) ?_))
      refine (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans ?_
      rw [SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have e₁ : E.δ 1 (SSet.yonedaEquiv ε) = (evalPair.arrows H).app _ (idArrow y) := by
    refine hvertex 1 _ (hσ₁.trans (evalPair.arrows_app_idArrow H y).symm) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      evalPair.arrows H ≫ arrowsBetween.proj _ _ = _) _) _).trans
      ((evalPair.base_app_idArrow H y).trans ?_)
    rw [hσ₁, toOp_idArrow]
  have e₀ : E.δ 0 (SSet.yonedaEquiv ε) = v := by
    refine hvertex 0 _ (hσ₀.trans hv.symm) (hv'.trans ?_)
    rw [hσ₀, ← TwistedArrow.toOp_ofEdge w]
    rfl
  let τ := SSet.yonedaEquiv (ε ≫ μ ≫ pullback.fst _ _)
  have hτ : ∀ j, (edgewiseSubdivision.obj X).δ j τ =
      (pullback.fst _ _ : arrowsBetween (snd C X) (evalPair H') ⟶ _).app _
        (μ.app _ (E.δ j (SSet.yonedaEquiv ε))) := fun j => by
    rw [δ_naturality_apply, δ_naturality_apply]
    rfl
  rw [homMk_eq_of_edge τ r z w (Edge.id (H'.app _ y)) ((hτ 1).trans (e₁.symm ▸ hr))
    ((hτ 0).trans (e₀.symm ▸ hz)) ?_ ?_]
  · exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
      (V := (truncation 2).obj X) _)).trans (Category.comp_id _))
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, (arrowsBetween.ends μ).1,
      reassoc_of% hμ, pullback.lift_snd_assoc]
    simp only [b, lift_snd_assoc, Category.assoc]
    rw [opTensor_snd, lift_snd, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hσp
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, (arrowsBetween.ends μ).2,
      reassoc_of% hμ, pullback.lift_snd_assoc]
    simp only [b, evalPair, ← Category.assoc, comp_lift, lift_fst, lift_snd]
    rw [Category.assoc (lift (SSet.const y.1) _), opTensor_fst, lift_fst, Edge.id_edge]
    refine (congrArg SSet.yonedaEquiv (?_ : _ = SSet.const (H'.app _ y))).trans
      (congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map t.op (H'.app _ y))
        (Subsingleton.elim _ _))
    exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun a =>
      NatTrans.naturality_apply H' _ _

omit [Quasicategory A] [Quasicategory X] in
/-- A map over the base makes the images of the identities a family of arrows. -/
theorem evalPair.isArrowFamily_arrows
    {μ : arrowsBetween (snd C X) (evalPair H) ⟶ arrowsBetween (snd C X) (evalPair H')}
    (hμ : μ ≫ arrowsBetween.proj _ _ = arrowsBetween.proj _ _) :
    IsArrowFamily H (fst X (C.op ⊗ A).op) H' (evalPair.arrows H ≫ μ ≫ pullback.fst _ _) := by
  refine ⟨?_, ?_⟩
  · simp only [Category.assoc]
    rw [(arrowsBetween.ends μ).1, reassoc_of% hμ, evalPair.arrows, pullback.lift_snd_assoc]
    simp only [evalPair.base, lift_snd_assoc, Category.assoc]
    rw [opTensor_snd, lift_snd]
  · simp only [Category.assoc]
    rw [(arrowsBetween.ends μ).2, reassoc_of% hμ, evalPair.arrows, pullback.lift_snd_assoc,
      lift_fst]
    simp only [evalPair.base, evalPair, ← Category.assoc, comp_lift, lift_fst, lift_snd]
    rw [Category.assoc, opTensor_fst, lift_fst]
    simp only [← comp_lift, lift_fst_snd, Category.comp_id]

omit [Quasicategory A] [Quasicategory X] in
/-- An inverse over the base up to classes inverts the images of the identities. -/
theorem evalPair.homMk_comp_eq_id
    {μ : arrowsBetween (snd C X) (evalPair H) ⟶ arrowsBetween (snd C X) (evalPair H')}
    {μ' : arrowsBetween (snd C X) (evalPair H') ⟶ arrowsBetween (snd C X) (evalPair H)}
    (hμ : μ ≫ arrowsBetween.proj _ _ = arrowsBetween.proj _ _)
    (hμ' : μ' ≫ arrowsBetween.proj _ _ = arrowsBetween.proj _ _)
    (hinv' : ∀ v, HaveSameClass
      ((pullback.fst _ _ : arrowsBetween (snd C X) (evalPair H') ⟶ _).app _ v)
      ((pullback.fst _ _ : arrowsBetween (snd C X) (evalPair H') ⟶ _).app _
        (μ.app _ (μ'.app _ v))))
    (y : (C.op ⊗ A : SSet.{u}) _⦋0⦌) (r : Edge (H.app _ y) (H'.app _ y))
    (r' : Edge (H'.app _ y) (H.app _ y))
    (hr : r.edge = (evalPair.arrows H ≫ μ ≫ pullback.fst _ _).app _ (idArrow y))
    (hr' : r'.edge = (evalPair.arrows H' ≫ μ' ≫ pullback.fst _ _).app _ (idArrow y)) :
    homMk r'.toTruncated ≫ homMk r.toTruncated = 𝟙 _ := by
  let v' := (evalPair.arrows H').app _ (idArrow y)
  let v := μ'.app _ v'
  have hv' : (arrowsBetween.proj (snd C X) (evalPair H)).app _ v =
      (y.2, (opTensor C X).app _ (y.1, opObjEquiv.symm (H'.app _ y))) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hμ' _) v').trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      evalPair.arrows H' ≫ arrowsBetween.proj _ _ = _) _) _).trans
      (evalPair.base_app_idArrow H' y)
  have hsame' := hinv' v'
  obtain ⟨z', hz'⟩ : ∃ z' : Edge (H'.app _ y) (H'.app _ y),
      z'.edge = (pullback.fst _ _ : arrowsBetween (snd C X) (evalPair H') ⟶ _).app _
        (μ.app _ v) := by
    let z := (pullback.fst _ _ : arrowsBetween (snd C X) (evalPair H') ⟶ _).app _ (μ.app _ v)
    have e₁ : (toOp X).app _ z = (toOp X).app _ (idArrow (H'.app _ y)) :=
      hsame'.1.symm.trans (congrArg _ (evalPair.arrows_app_idArrow H' y))
    have e₂ : (toSelf X).app _ z = (toSelf X).app _ (idArrow (H'.app _ y)) :=
      hsame'.2.1.symm.trans (congrArg _ (evalPair.arrows_app_idArrow H' y))
    exact ⟨Edge.mk (edge z).edge
      ((edge z).src_eq.trans (congrArg opObjEquiv (e₁.trans (toOp_idArrow _))))
      ((edge z).tgt_eq.trans (e₂.trans (target_idArrow' _))), rfl⟩
  have hid' : ∀ (y' : X _⦋0⦌), (Edge.id y').edge = idArrow y' := fun y' =>
    congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map t.op y') (Subsingleton.elim _ _)
  rw [← evalPair.homMk_app_eq hμ y r' z' r v hr'.symm hv' hz'.symm hr.symm,
    ← hsame'.2.2 _ _ (Edge.id _) z' ((hid' _).trans (evalPair.arrows_app_idArrow H' y).symm) hz']
  exact Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X) _

/-- **The targets of a universal family are determined by it.** -/
theorem natEquiv_of_isUniversalFamily [Quasicategory C] {V : (C ⊗ X : SSet.{u}) ⟶ A}
    {φ φ' : edgewiseSubdivision.obj (C ⊗ X) ⟶ edgewiseSubdivision.obj X}
    (h : IsUniversalFamily (snd C X) (evalPair H) V φ)
    (hφ : IsArrowFamily (snd C X) (evalPair H) V φ)
    (h' : IsUniversalFamily (snd C X) (evalPair H') V φ')
    (hφ' : IsArrowFamily (snd C X) (evalPair H') V φ') :
    NatEquiv H H' := by
  obtain ⟨μ, μ', hμ, hμ', hinv, hinv'⟩ := h.exists_comparison hφ h' hφ'
  let Y' := C.op ⊗ A
  have hid : IsArrowFamily H (fst X Y'.op) H (edgewiseSubdivision.map H) :=
    ⟨map_comp_toOp H, by rw [map_comp_toSelf, lift_fst]⟩
  have hidu : IsUniversalFamily H (fst X Y'.op) H (edgewiseSubdivision.map H) := fun y e he =>
    (isUniversalArrow_id (H.app _ y)).of_eq (by rw [sliceAt, lift_fst]) rfl (by
      refine (he.trans (map_idArrow H y)).trans ?_
      exact congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map t.op (H.app _ y))
        (Subsingleton.elim _ _))
  obtain ⟨θ, θ₀, θ₁, hθ⟩ :=
    hid.exists_transformation hidu (evalPair.isArrowFamily_arrows hμ)
  refine areNaturallyEquivalent_iff_natEquiv.1 ⟨θ, θ₀, θ₁, fun y => ?_⟩
  have hfst : ∀ K : C.op ⊗ A ⟶ X, (sliceAt (fst X Y'.op) y).app _ (K.app _ y) = K.app _ y :=
    fun K => by rw [sliceAt, lift_fst]; rfl
  obtain ⟨e₁, he₁⟩ := (evalPair.isArrowFamily_arrows hμ).exists_edge y
  obtain ⟨e₁', he₁'⟩ := (evalPair.isArrowFamily_arrows hμ').exists_edge y
  obtain ⟨e₀, he₀⟩ := hid.exists_edge y
  let r : Edge (H.app _ y) (H'.app _ y) := Edge.mk e₁.edge e₁.src_eq (e₁.tgt_eq.trans (hfst H'))
  let r' : Edge (H'.app _ y) (H.app _ y) :=
    Edge.mk e₁'.edge e₁'.src_eq (e₁'.tgt_eq.trans (hfst H))
  have hiso : IsIso (homMk r.toTruncated) :=
    ⟨homMk r'.toTruncated, evalPair.homMk_comp_eq_id hμ' hμ hinv y r' r he₁' he₁,
      evalPair.homMk_comp_eq_id hμ hμ' hinv' y r r' he₁ he₁'⟩
  obtain ⟨θy, hθy⟩ : ∃ θy : Edge (H.app _ y) (H'.app _ y),
      θy.edge = SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ θ) :=
    ⟨Edge.mk _ (by rw [← θ₀]; exact δ_one_component θ y)
      (by rw [← θ₁]; exact δ_zero_component θ y), rfl⟩
  obtain ⟨s⟩ := hθ y θy e₀ e₁ hθy he₀ he₁
  obtain ⟨t⟩ : Nonempty (Edge.CompStruct (Edge.id (H.app _ y)) θy r) := by
    refine ⟨Edge.CompStruct.mk s.simplex (s.d₂.trans ?_) (s.d₀.trans ?_) s.d₁⟩
    · refine (he₀.trans (map_idArrow H y)).trans ?_
      exact congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map t.op (H.app _ y))
        (Subsingleton.elim _ _)
    · rw [Edge.map_edge, sliceAt, lift_fst]
      rfl
  have hs : homMk θy.toTruncated = homMk r.toTruncated := by
    rw [← (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩]
    exact ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X)
      (H.app _ y))).trans (Category.id_comp _)).symm
  refine (isInvertibleEdge_iff_edge _).2 ?_
  exact hθy ▸ (isInvertibleEdge_iff_edge θy).1 ((isInvertibleEdge_iff_isIso_class θy).2 (hs ▸ hiso))

end EvalPair

end InfinityCat
