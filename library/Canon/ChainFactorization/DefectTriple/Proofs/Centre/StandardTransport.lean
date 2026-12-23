/-
Final pointed actions from final actions on the standard small families.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.SplitCurrying
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallRestriction

/-!
# Pointed actions from actions on standard families

Every small family is isomorphic to a standard one, so restriction to the standard families is an
equivalence on the maps that keep inert edges and take families of algebra colours to algebra
vertices.  In the power along the parameters these are, by currying, the pointed actions, the
algebra vertices being the diagrams that send the marked edges to coCartesian edges (Lurie,
*Higher algebra*, 2.2.5.3).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isStronglyFinal_smallActions_of_standardActions`.
* `FieldTheoryResults.DefectTriple.exists_isHomTerminal_pointedActions_of_standardActions`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {Alg : Set (V _⦋0⦌)} {b : V _⦋0⦌}

/-- **A final action on the standard families gives one on the small families.** -/
theorem exists_isStronglyFinal_smallActions_of_standardActions (hq : IsCoCartesianFibration q)
    (hAlg : IsPushforwardClosed q Alg) (hb : q.app _ b = NFin.pt 1)
    (h : ∃ z : (standardActions q Alg b : SSet.{u}) _⦋0⦌, IsStronglyFinal z) :
    ∃ z : (smallActions q Alg b : SSet.{u}) _⦋0⦌, IsStronglyFinal z := by
  obtain ⟨i, -, hY, hX, G, h₁, h₂⟩ := exists_restriction_smallActions hq hAlg hb
  have hG : IsEquivalence G := ⟨hX, hY, i, h₂.symm, h₁.symm⟩
  obtain ⟨z, hz⟩ := h
  exact ⟨G.app _ z, (isStronglyFinal_iff_isStronglyInitial_op _).2
    (hG.op.isStronglyInitial_app ((isStronglyFinal_iff_isStronglyInitial_op _).1 hz))⟩

variable {E L : SSet.{u}} {p : E ⟶ NFin.{u}} {t : L ⟶ E}

/-- **A final action on the standard families gives a final pointed action.** -/
theorem exists_isHomTerminal_pointedActions_of_standardActions (hq : IsSymmetricMonoidal q)
    (hp : InnerFibration p) [Quasicategory L] (M : Set (L _⦋1⦌)) {B : E ⟶ V}
    (b : (markedPowers q (smashPairing (t ≫ p)) (inertOver p t) : SSet.{u}) _⦋0⦌)
    (hb : (markedPowers.proj q (smashPairing (t ≫ p)) (inertOver p t)).app _ b = NFin.pt 1)
    (hbB : lift (𝟙 L) (SSet.const b.1) ≫ powers.eval q _ = t ≫ B)
    (h : ∃ z : (standardActions (markedPowers.proj q (smashPairing (t ≫ p)) (inertOver p t))
      {x | x.1 ∈ markedVertices q (smashPairing (t ≫ p)) M} b : SSet.{u}) _⦋0⦌,
        IsStronglyFinal z) :
    ∃ z, IsHomTerminal (pointedActions p q t (inertOver p t) M B : SSet.{u}) z := by
  have hqc := hq.isCoCartesianFibration
  have := hqc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let β := smashPairing (t ≫ p)
  let q' := markedPowers.proj q β (inertOver p t)
  let Alg : Set ((markedPowers q β (inertOver p t) : SSet.{u}) _⦋0⦌) :=
    {x | x.1 ∈ markedVertices q β M}
  have hP := isPushforwardClosed_markedVertices (β := β) (M := inertOver p t) hqc
  have hpow := isCoCartesianFibration_powers (β := β) hqc
  obtain ⟨y, hy⟩ := exists_isStronglyFinal_smallActions_of_standardActions
    (q := q') (Alg := Alg) (isCoCartesianFibration_fullSubfamily hpow hP)
    (fun e he hx => isPushforwardClosed_markedVertices hqc _
      (isCoCartesianEdge_of_fullSubfamily hpow hP he) hx) hb h
  have e₁ : curriedBase β smallEnvelope.{u} =
      nerve SmallFamily.{u} ◁ t ≫ smashProj smallEnvelope p := by
    rw [curriedBase_smashPairing]
    ext d k
    rfl
  obtain ⟨φ, hφ, hφiso⟩ := exists_currying_isIso (c := smallEnvelope.{u}) (β := β)
    (N := {e | IsCoCartesianEdge moduleEnvelope
      ((smallInclusion.{u} ≫ nerveMap splitInclusion).app _ e)})
    (M := inertOver p t) hqc
    (fun x => by
      show IsCoCartesianEdge moduleEnvelope _
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ (p := moduleEnvelope.{u}) (innerFibration_nerveMap _) _)
    (fun o => by
      show IsCoCartesianEdge p (t.app _ (L.σ 0 o))
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ hp _)
    (nerveEquiv.symm smallModule.{u}) b (hb.trans (ComposableArrows.ext₀ rfl))
  let N : Set ((nerve SmallFamily.{u}) _⦋1⦌) := {e | IsCoCartesianEdge moduleEnvelope
    ((smallInclusion.{u} ≫ nerveMap splitInclusion).app _ e)}
  let Y := relativeSections q' smallEnvelope.{u}
    (fun g => ∀ e ∈ N, IsCoCartesianEdge q' (g.app _ e))
    (SSet.const (nerveEquiv.symm smallModule.{u}) : Δ[0] ⟶ nerve SmallFamily.{u}) (SSet.const b)
  let X := relativeSections q (curriedBase β smallEnvelope.{u})
    (fun g => ∀ e ∈ N, ∀ e' ∈ inertOver p t, IsCoCartesianEdge q (g.app _ (e, e')))
    (lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 L))
    (lift (𝟙 L) (SSet.const b.1) ≫ powers.eval q β)
  let Y' := smallActions q' Alg b
  let X' := pointedActions p q t (inertOver p t) M B
  have hYY : Y' ≤ Y := inf_le_inf_right _ (inf_le_inf_left _ fun d x hx v => (hx v).1)
  have hXX : X' ≤ X := by
    simp only [X, X', pointedActions, e₁, ← hbB]
    exact inf_le_inf_right _ (inf_le_inf_left _ fun d x hx v e he e' he' => (hx v).1 e e' he' he)
  have hval : ∀ {T : SSet.{u}} (k : T ⟶ (Y : SSet.{u})),
      uncurry (k ≫ φ ≫ X.ι) = powerVariables (nerve SmallFamily.{u}) L T ≫
        L ◁ (uncurry (k ≫ Y.ι) ≫ (markedPowers q β (inertOver p t)).ι) ≫ powers.eval q β :=
    fun {T} k => by
      rw [uncurry_natural_left, hφ, uncurry_natural_left]
      ext d x
      rfl
  have halg : ∀ {T : SSet.{u}} (k : T ⟶ (Y : SSet.{u})) (v : T _⦋0⦌) (x : SmallFamily.{u})
      (l : L _⦋1⦌),
      (lift (𝟙 _) (SSet.const v) ≫ uncurry (k ≫ φ ≫ X.ι)).app _
          ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm x), l) =
        (powers.eval q β).app _ (l, (powers q β).σ 0
          ((lift (𝟙 _) (SSet.const v) ≫ uncurry (k ≫ Y.ι)).app (op ⦋0⦌)
            (nerveEquiv.symm x)).1) :=
    fun {T} k v x l => by
      refine (congrArg (fun φ => (lift (𝟙 _) (SSet.const v) ≫ φ).app (op ⦋1⦌)
        ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm x), l)) (hval k)).trans ?_
      refine congrArg (fun z => (powers.eval q β).app (op ⦋1⦌) (l, z)) ?_
      exact σ_naturality_apply (lift (𝟙 _) (SSet.const v) ≫ uncurry (k ≫ Y.ι) ≫
        (markedPowers q β (inertOver p t)).ι) 0 (nerveEquiv.symm x)
  have hcore : ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ (X' : SSet.{u})),
      ∃ σ' : (∂Δ[n + 1] : SSet.{u}) ⟶ (Y' : SSet.{u}),
        σ' ≫ Subcomplex.homOfLE hYY ≫ φ = σ ≫ Subcomplex.homOfLE hXX := fun n σ => by
    obtain ⟨k, hk⟩ : ∃ k : (∂Δ[n + 1] : SSet.{u}) ⟶ (Y : SSet.{u}),
        k ≫ φ = σ ≫ Subcomplex.homOfLE hXX :=
      ⟨σ ≫ Subcomplex.homOfLE hXX ≫ inv φ, by
        rw [Category.assoc, Category.assoc]
        exact congrArg (σ ≫ ·) ((congrArg (Subcomplex.homOfLE hXX ≫ ·) (IsIso.inv_hom_id φ)).trans
          (Category.comp_id _))⟩
    refine ⟨Subcomplex.lift (k ≫ Y.ι) ?_, ?_⟩
    · rw [← curry_uncurry (k ≫ Y.ι)]
      refine range_curry_le_relativeSections _ ?_ ?_ fun v => ⟨fun e he => ?_, fun x hx l hl => ?_⟩
      · rw [uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp,
          whiskerLeft_fst_assoc]
      · rw [uncurry_natural_left, ← whisker_exchange_assoc,
          whiskerRight_uncurry_relativeSections, whiskerLeft_fst_assoc]
      · rw [uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
        exact (relativeSections_vertex (k.app _ v)).1 e he
      · refine (congrArg (IsCoCartesianEdge q) (halg k v x l)).mp ?_
        have ek : k ≫ φ ≫ X.ι = σ ≫ X'.ι := by
          rw [reassoc_of% hk, Subcomplex.homOfLE_ι]
        rw [ek, uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
        exact (relativeSections_vertex (σ.app _ v)).1.2 x hx l hl
    · rw [← Category.assoc,
        show Subcomplex.lift (k ≫ Y.ι) _ ≫ Subcomplex.homOfLE hYY = k from
          (cancel_mono Y.ι).1 ((Category.assoc _ _ _).trans ((congrArg (Subcomplex.lift _ _ ≫ ·)
            (Subcomplex.homOfLE_ι hYY)).trans (Subcomplex.lift_ι _ _)))]
      exact hk
  have hout : ∀ {T : SSet.{u}} (k : T ⟶ (Y' : SSet.{u})),
      Subcomplex.range (k ≫ Subcomplex.homOfLE hYY ≫ φ ≫ X.ι) ≤ X' := fun {T} k => by
    rw [← curry_uncurry (k ≫ Subcomplex.homOfLE hYY ≫ φ ≫ X.ι)]
    refine range_curry_le_relativeSections _ ?_ ?_
      fun v => ⟨fun e l hl he => ?_, fun x hx l hl => ?_⟩
    · rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left, Category.assoc,
        Category.assoc, Category.assoc, uncurry_relativeSections_comp, whiskerLeft_fst_assoc,
        whiskerLeft_fst_assoc, whiskerLeft_fst_assoc, e₁]
    · rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
        ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
        whiskerRight_uncurry_relativeSections, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc,
        whiskerLeft_fst_assoc, hbB]
    · rw [← Category.assoc k, ← Category.assoc (k ≫ _), uncurry_natural_left,
        lift_whiskerLeft_assoc, const_comp]
      exact (relativeSections_vertex ((((k ≫ Subcomplex.homOfLE hYY) ≫ φ)).app _ v)).1 e he l hl
    · refine (congrArg (IsCoCartesianEdge q)
        (halg (k ≫ Subcomplex.homOfLE hYY) v x l)).mpr ?_
      have hA : ((lift (𝟙 _) (SSet.const v) ≫ uncurry (k ≫ Y'.ι)).app (op ⦋0⦌)
          (nerveEquiv.symm x)) ∈ Alg := by
        rw [uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
        exact (relativeSections_vertex (k.app _ v)).1.2 x hx
      exact hA l hl
  let r : (Y' : SSet.{u}) ⟶ (X' : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.homOfLE hYY ≫ φ ≫ X.ι)
      (by simpa only [Category.id_comp] using hout (𝟙 (Y' : SSet.{u})))
  have : Quasicategory (X' : SSet.{u}) := quasicategory_relativeSections
  refine ⟨r.app _ y, (isStronglyFinal_iff_isHomTerminal _).1 fun n σ hσ => ?_⟩
  have hr : r ≫ Subcomplex.homOfLE hXX = Subcomplex.homOfLE hYY ≫ φ := by
    rw [← cancel_mono X.ι, Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι,
      Category.assoc]
  obtain ⟨σ', hσ'⟩ := hcore n σ
  have hσr : σ' ≫ r = σ := by
    rw [← cancel_mono (Subcomplex.homOfLE hXX), Category.assoc, hr, hσ']
  obtain ⟨τ, hτ⟩ := hy n σ' (by
    have hinj : Function.Injective ((Subcomplex.homOfLE hYY ≫ φ).app (op ⦋0⦌)) :=
      (mono_iff_injective _).1 inferInstance
    refine hinj ?_
    rw [← hr]
    exact congrArg ((Subcomplex.homOfLE hXX).app (op ⦋0⦌))
      ((congrArg (fun f => f.app (op ⦋0⦌) (boundaryVertex n (Fin.last (n + 1)))) hσr).trans hσ))
  exact ⟨τ ≫ r, by rw [reassoc_of% hτ, hσr]⟩

end FieldTheoryResults.DefectTriple

end
