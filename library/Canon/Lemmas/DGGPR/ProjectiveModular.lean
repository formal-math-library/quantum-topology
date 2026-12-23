/-
A factorizable finite ribbon category in which every object is projective is modular.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.KirbyLoop
import Canon.Lemmas.AGS.LoopProjection
import Canon.Lemmas.TensorCat.PairingIntegral
import Canon.Lemmas.TensorCat.VecGModule.Transitive
import Canon.Lyubashenko.Proofs.SurgeryAlgebra
import Canon.TensorCat.Modular

/-!
# Factorizable categories in which every object is projective

Let `C` be a finite ribbon category over an algebraically closed field, with simple unit, whose
coend has a non-degenerate pairing.  If every object of `C` is projective then `C` is a modular
fusion category, in any characteristic.

The arcs coloured by the simple objects give linearly independent elements of the coend, and the
pairing with such an element is, on the leg of a simple object, an entry of the S-matrix divided by
a dimension.  So a vector in the kernel of the S-matrix gives an element with zero pairing.

## Main results

* `DGGPR.isModular_of_isNondegeneratePairing`: a ribbon fusion category is modular when the pairing
  of its coend is non-degenerate.
* `DGGPR.isModular_of_projective`: the same for a finite ribbon category in which every object is
  projective.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace DGGPR

section Projection

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [TensorCat.IsLocallyFinite k C] [TensorCat.IsSemisimple C]

include k in
/-- The projections of all objects on their summands in one class of simple objects are natural. -/
theorem exists_classProjection (b : TensorCat.SimpleClass C) :
    ∃ p : ∀ X : C, X ⟶ X, (∀ {X Y : C} (f : X ⟶ Y), p X ≫ f = f ≫ p Y) ∧
      (∀ X : C, Nonempty (X ≅ b.out) → p X = 𝟙 X) ∧
      ∀ (X : C) (a : TensorCat.SimpleClass C), a ≠ b → Nonempty (X ≅ a.out) → p X = 0 := by
  classical
  obtain ⟨ab, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
  let D := fun X : C => (TensorCat.nonempty_decomposition_out k (C := C) X).some
  let p : ∀ X : C, X ⟶ X := fun X =>
    ∑ j, if (D X).idx j = b then (D X).π j ≫ (D X).ι j else 0
  have key : ∀ (a : TensorCat.SimpleClass C) {Y : C} (g : a.out ⟶ Y),
      g ≫ p Y = if a = b then g else 0 := by
    intro a Y g
    have h : ∀ j, (D Y).idx j ≠ a → g ≫ (D Y).π j = 0 := fun j hj =>
      TensorCat.SimpleClass.homOrthogonal_out.eq_zero (Ne.symm hj) _
    simp only [p, Preadditive.comp_sum]
    split_ifs with hab
    · conv_rhs => rw [← (D Y).comp_total g]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [Category.assoc]
      · rw [h j (hab ▸ hj), zero_comp, comp_zero]
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · rw [← Category.assoc, h j (fun e => hab (e.symm.trans hj)), zero_comp]
      · rw [comp_zero]
  have hnat : ∀ {X Y : C} (f : X ⟶ Y), p X ≫ f = f ≫ p Y := by
    intro X Y f
    rw [← (D X).total_comp (f ≫ p Y)]
    simp only [p, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := key _ ((D X).ι j ≫ f)
    rw [Category.assoc] at this
    change _ = (D X).π j ≫ (D X).ι j ≫ f ≫ p Y
    rw [this]
    split_ifs <;> simp
  refine ⟨p, hnat, fun X ⟨e⟩ => ?_, fun X a hab ⟨e⟩ => ?_⟩
  · rw [← cancel_mono e.hom, hnat, ← cancel_epi e.inv, Iso.inv_hom_id_assoc,
      ← Category.id_comp (p _), key, if_pos rfl]
    simp
  · rw [← cancel_mono e.hom, hnat, ← Category.id_comp (p _), key, if_neg hab, comp_zero, zero_comp]

end Projection

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

omit [MonoidalLinear k C] in
open DefectTQFT.RT in
/-- The arcs coloured by the simple objects give linearly independent elements of the coend. -/
theorem eq_zero_of_kirbyPoint_eq_zero [TensorCat.IsFusion k C] [Fintype (TensorCat.SimpleClass C)]
    (hθ : TensorCat.IsRibbon θ) (hF : TensorCat.IsDualCoend (𝟭 C) F i)
    {v : TensorCat.SimpleClass C → k}
    (hv : kirbyPoint θ i (fun a : TensorCat.SimpleClass C => a.out) v = 0) : v = 0 := by
  classical
  funext a₀
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  obtain ⟨dual, hdual⟩ := TensorCat.SimpleClass.exists_dual_of_split k
    (fun X _ => TensorCat.exists_eq_smul_id_of_surjective_algebraMap
      (TensorCat.IsLocallyFinite.bijective_algebraMap_end k X).2)
    (fun a : TensorCat.SimpleClass C => (a.outᘁ : C))
  have hinj : ∀ a, dual a = dual a₀ → a = a₀ := fun a h => by
    obtain ⟨e⟩ := hdual a
    obtain ⟨e₀⟩ := hdual a₀
    let f : (a₀.outᘁ : C) ≅ (a.outᘁ : C) :=
      e₀.symm ≪≫ eqToIso (congrArg TensorCat.SimpleClass.out h.symm) ≪≫ e
    exact TensorCat.SimpleClass.eq_of_nonempty_out_iso
      ⟨leftDualIso (Y := (a.outᘁ : C)) HasRightDual.exact (exactPairingCongrRight f.symm)⟩
  obtain ⟨p, hp, hp1, hp0⟩ := exists_classProjection k (dual a₀)
  obtain ⟨N, hN, -⟩ := hF.2 (fun X => p X ▷ (ᘁX : C) ≫ i X) fun A B f => by
    have := hF.1 f
    simp only [Functor.id_map] at this ⊢
    rw [← comp_whiskerRight_assoc, ← hp, comp_whiskerRight_assoc, this, whisker_exchange_assoc]
  obtain ⟨ε, hε, -⟩ := hF.2 (fun X : C => ε_ (ᘁX : C) X) fun A B f =>
    (leftAdjointMate_comp_evaluation f).symm
  have hval : ∀ a : TensorCat.SimpleClass C,
      (arcMorphism θ a.out ≫ TensorCat.toRightCoendLeg i a.out) ≫ N ≫ ε =
        if a = a₀ then TensorCat.ribbonDim θ a.out else 0 := by
    intro a
    split_ifs with ha
    · subst ha
      rw [arcLeg_comp hε (f := 𝟙 a.out), MonoidalCategory.whiskerLeft_id, Category.id_comp,
        arcMorphism_comp_evaluation hθ]
      refine (hN _).trans ?_
      rw [hp1 _ ⟨(hdual a).some.symm⟩, rightAdjointMate_id]
    · have h0 : i (a.outᘁ : C) ≫ N = 0 := by
        refine (hN _).trans ?_
        rw [hp0 _ (dual a) (fun h => ha (hinj a h)) ⟨(hdual a).some.symm⟩,
          MonoidalPreadditive.zero_whiskerRight, zero_comp]
      rw [TensorCat.toRightCoendLeg]
      simp only [Category.assoc]
      rw [reassoc_of% h0]
      simp
  have h := congrArg (· ≫ N ≫ ε) hv
  simp only [kirbyPoint, Preadditive.sum_comp, Linear.smul_comp, hval, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_comp] at h
  have h' := (TensorCat.endScalar_eq_zero_iff hu _).2 h
  rw [TensorCat.endScalar_smul hu] at h'
  exact (mul_eq_zero.1 h').resolve_right (TensorCat.ribbonScalarDim_ne_zero k θ a₀.out)

open DefectTQFT.RT in
/-- The loop of a combination of arcs around a simple object vanishes when the combination of the
entries of the S-matrix does. -/
theorem leg_comp_kirbyPoint_eq_zero [TensorCat.IsFusion k C] [Fintype (TensorCat.SimpleClass C)]
    (hθ : TensorCat.IsRibbon θ) {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsLeftCoendPairing F i w)
    {v : TensorCat.SimpleClass C → k} {b : TensorCat.SimpleClass C}
    (hv : ∑ a, v a * TensorCat.sMatrix k θ a b = 0) :
    i b.out ≫ (λ_ F).inv ≫
      kirbyPoint θ i (fun a : TensorCat.SimpleClass C => a.out) v ▷ F ≫ w = 0 := by
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  obtain ⟨L, hL⟩ := exists_loop (i := i) ((λ_ F).inv ≫
    kirbyPoint θ i (fun a : TensorCat.SimpleClass C => a.out) v ▷ F ≫ w) b.out
  obtain ⟨G, hG, hGL⟩ := exists_monodromyForm hw b.out
  have hL' := hGL _ L hL
  obtain ⟨r, rfl⟩ := AGS.exists_eq_smul_id (k := k) b L
  have htr : TensorCat.ribbonTrace θ (r • 𝟙 b.out) =
      ∑ a : TensorCat.SimpleClass C, v a • TensorCat.sPairing θ a.out b.out := by
    rw [← hL']
    simp only [kirbyPoint, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
      arcLeg_loop hG, TensorCat.ribbonTrace_sum, TensorCat.ribbonTrace_smul,
      hθ.ribbonTrace_encircleLeft]
  have hs : ∑ a : TensorCat.SimpleClass C, v a • TensorCat.sPairing θ a.out b.out = 0 := by
    have : ∀ a : TensorCat.SimpleClass C, TensorCat.sPairing θ a.out b.out =
        TensorCat.sMatrix k θ a b • 𝟙 (𝟙_ C) := fun a =>
      (TensorCat.endScalar_smul_id_eq hu _).symm
    simp only [this, smul_smul, ← Finset.sum_smul, hv, zero_smul]
  rw [hs, TensorCat.ribbonTrace_smul] at htr
  have h' := (TensorCat.endScalar_eq_zero_iff hu _).2 htr
  rw [TensorCat.endScalar_smul hu] at h'
  have hr : r = 0 := (mul_eq_zero.1 h').resolve_right (TensorCat.ribbonScalarDim_ne_zero k θ b.out)
  rw [hL, hr, zero_smul, MonoidalPreadditive.zero_whiskerRight, zero_comp]

omit [MonoidalLinear k C] [BraidedCategory C] [IsAlgClosed k] in
include k in
/-- A form on the coend is zero when it vanishes on the legs of the simple objects. -/
theorem eq_zero_of_leg_out [TensorCat.IsFusion k C] (hF : TensorCat.IsDualCoend (𝟭 C) F i)
    {f : F ⟶ 𝟙_ C} (h : ∀ a : TensorCat.SimpleClass C, i a.out ≫ f = 0) : f = 0 := by
  have hA : ∀ A : C, i A ≫ f = 0 := fun A => by
    obtain ⟨D⟩ := TensorCat.nonempty_decomposition_out k (C := C) A
    rw [← Category.id_comp (i A), ← id_whiskerRight, ← D.total]
    simp only [sum_whiskerRight, comp_whiskerRight, Preadditive.sum_comp, Category.assoc]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hd : D.ι j ▷ (ᘁA : C) ≫ i A = (D.idx j).out ◁ (ᘁ(D.ι j)) ≫ i (D.idx j).out :=
      hF.1 (D.ι j)
    rw [reassoc_of% hd, h, comp_zero, comp_zero]
  exact (hF.2 (fun A => i A ≫ f) fun A B g => by
    have := hF.1 g
    simp only [Functor.id_map] at this ⊢
    rw [reassoc_of% this]).unique (fun _ => rfl) fun A => by rw [comp_zero]; exact (hA A).symm

/-- **A ribbon fusion category is modular when the pairing of its coend is non-degenerate**, in any
characteristic. -/
theorem isModular_of_isNondegeneratePairing [TensorCat.IsFusion k C] (hθ : TensorCat.IsRibbon θ)
    {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsLeftCoendPairing F i w)
    (hnd : TensorCat.IsNondegeneratePairing w) : TensorCat.IsModular k θ := by
  classical
  have hfin : Finite (TensorCat.SimpleClass C) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  refine ⟨⟨inferInstance, hθ⟩, hfin, Matrix.nondegenerate_iff_det_ne_zero.2 fun hdet => ?_⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  refine hv0 (eq_zero_of_kirbyPoint_eq_zero hθ hw.1 (hnd.hom_ext ?_))
  rw [MonoidalPreadditive.zero_whiskerRight, zero_comp, ← cancel_epi (λ_ F).inv, comp_zero]
  exact eq_zero_of_leg_out (k := k) hw.1 fun b =>
    leg_comp_kirbyPoint_eq_zero hθ hw (congrFun hv b)

/-- **A factorizable finite ribbon category in which every object is projective is modular**, in any
characteristic. -/
theorem isModular_of_projective {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
    (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) (hp : ∀ X : C, Projective X) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : TensorCat.IsLeftCoendPairing F i w) (hnd : TensorCat.IsNondegeneratePairing w) :
    TensorCat.IsModular k θ := by
  have hss : TensorCat.IsSemisimple C := by
    have hL : ∀ X : C, TensorCat.HasFiniteLength X := hC.2.hasFiniteLength
    obtain ⟨a, ha⟩ := hC.2.abelian
    subst ha
    exact TensorCat.VecGModule.isSemisimple_of_forall_projective hp hL
  have : TensorCat.IsFusion k C :=
    { toIsMultitensor := hC.1
      isSemisimpleObject := hss.isSemisimpleObject
      enoughProjectives := hC.2.enoughProjectives
      finite_simples := hC.2.finite_simples
      unit_end := (Lyubashenko.isTensor hC h1).unit_end }
  exact isModular_of_isNondegeneratePairing hθ hw hnd

end DGGPR
