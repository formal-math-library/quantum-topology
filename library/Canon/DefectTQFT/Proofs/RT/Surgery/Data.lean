/-
The data of the universal construction for a modular category.
-/
import Canon.DGGPR.Proofs.AdmissibleTQFT
import Canon.DefectTQFT.Proofs.RT.Surgery.KirbyLoop
import Canon.Lemmas.AGS.LoopProjection
import Canon.Lemmas.Pivotal.AxisFubini
import Canon.Lemmas.TensorCat.GaussSumProduct
import Canon.Lemmas.TensorCat.SemisimpleProjective
import Mathlib.RingTheory.Henselian

/-!
# The data of the universal construction for a modular category

A modular category over an algebraically closed field is a unimodular factorizable finite ribbon
category in which every object is projective.  The Kirby combination of its simple objects is a
two-sided integral of the coend whose twist values are the Gauss sums, and the categorical trace
is the normalised modified trace.

## Main definitions

* `DefectTQFT.RT.SurgeryData k θ`: the coend, its maps, the Kirby integral and the trace, with
  the hypotheses of the universal construction.

## Main results

* `DefectTQFT.RT.exists_kirbyTrace`: the Kirby combination and the trace over a given coend.
* `DefectTQFT.RT.nonempty_surgeryData`: these data exist for a modular category.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v

namespace DefectTQFT.RT

variable (k : Type v) [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]

/-- The coend of a modular category with the maps, the element and the trace to which the
universal construction of admissible cobordisms is applied. -/
structure SurgeryData (θ : 𝟭 C ≅ 𝟭 C) where
  /-- The coend. -/
  F : C
  /-- The legs of the coend. -/
  i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F
  hF : TensorCat.IsDualCoend (𝟭 C) F i
  /-- The pairing. -/
  w : F ⊗ F ⟶ 𝟙_ C
  /-- The product. -/
  m : F ⊗ F ⟶ F
  /-- The counit. -/
  ε : F ⟶ 𝟙_ C
  /-- The twist of the coend. -/
  θF : F ≅ F
  /-- The Kirby element. -/
  Λ : 𝟙_ C ⟶ F
  /-- The trace. -/
  t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k
  hC : TensorCat.IsFiniteTensorCategory k C
  h1 : Simple (𝟙_ C)
  hθ : TensorCat.IsRibbon θ
  hu : TensorCat.IsDistinguishedInvertible (𝟙_ C)
  projective : ∀ X : C, Projective X
  hw : TensorCat.IsLeftCoendPairing F i w
  hnd : TensorCat.IsNondegeneratePairing w
  hm : TensorCat.IsDualCoendMul (𝟭 C) hF m
  hε : TensorCat.IsCoendCounit (𝟭 C) F i ε
  hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X
  hΛ : Λ ≠ 0
  hΛi : TensorCat.IsTwoSidedIntegral m ε Λ
  hdp : Λ ≫ θF.hom ≫ ε = TensorCat.gaussSum k θ 1 • 𝟙 (𝟙_ C)
  hdm : Λ ≫ θF.inv ≫ ε = TensorCat.gaussSum k θ (-1) • 𝟙 (𝟙_ C)
  hd : TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) = TensorCat.premodularDim k θ
  hd0 : TensorCat.premodularDim k θ ≠ 0
  ht : ModifiedTrace.IsRightTrace θ (isProjective C) t
  ht_eq : ∀ P f, t P f = TensorCat.endScalar k (TensorCat.ribbonTrace θ f)
  hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
    i P ≫ (λ_ F).inv ≫ (Λ ▷ F) ≫ w = (L ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P →
      t ⟨P, hp.projective⟩ L = TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1)
  kirby : ∀ [Fintype (TensorCat.SimpleClass C)], Λ = kirbyPoint θ i
    (fun a : TensorCat.SimpleClass C => a.out) fun a => TensorCat.ribbonScalarDim k θ a.out

variable {k}

omit [MonoidalLinear k C] [BraidedCategory C] in
/-- Forms on the coend are equal when they agree on the simple summands of every object. -/
theorem eq_of_leg_eq_out [TensorCat.IsFusion k C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) {f g : F ⟶ 𝟙_ C}
    (h : ∀ a : TensorCat.SimpleClass C, i a.out ≫ f = i a.out ≫ g) : f = g := by
  refine hF.hom_ext fun A => ?_
  obtain ⟨D⟩ := TensorCat.nonempty_decomposition_out k (C := C) A
  have key : ∀ e : F ⟶ 𝟙_ C, i A ≫ e =
      ∑ j, D.π j ▷ (ᘁA : C) ≫ (D.idx j).out ◁ (ᘁ(D.ι j)) ≫ i (D.idx j).out ≫ e := fun e => by
    conv_lhs => rw [← Category.id_comp (i A), ← id_whiskerRight, ← D.total]
    simp only [sum_whiskerRight, comp_whiskerRight, Preadditive.sum_comp, Category.assoc]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← Category.assoc _ (i A), ← Category.assoc _ (i _)]
    exact congrArg (· ≫ e) (hF.1 (D.ι j))
  change i A ≫ f = i A ≫ g
  simp only [key, h]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The loop of an element is its composite with the monodromy form. -/
theorem exists_monodromyForm_eq {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : TensorCat.IsLeftCoendPairing F i w) {Λ : 𝟙_ C ⟶ F} {A : C} {L : A ⟶ A}
    (hL : i A ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁA : C) ≫ ε_ (ᘁA : C) A) :
    ∃ G : F ⊗ A ⟶ A,
      (∀ U : C, i U ▷ A ≫ G = 𝟙 _ ⊗≫
        U ◁ ((β_ (ᘁU : C) A).hom ≫ (β_ A (ᘁU : C)).hom) ⊗≫ ε_ (ᘁU : C) U ▷ A ⊗≫ 𝟙 A) ∧
      L = (λ_ A).inv ≫ Λ ▷ A ≫ G :=
  (DGGPR.exists_monodromyForm hw A).imp fun _ h => ⟨h.1, (h.2 Λ L hL).symm⟩

variable {θ : 𝟭 C ≅ 𝟭 C} [TensorCat.IsFusion k C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- The trace of the loop of the Kirby combination. -/
theorem trace_kirbyLoop [Fintype (TensorCat.SimpleClass C)] (hθ : TensorCat.IsRibbon θ)
    {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsLeftCoendPairing F i w) {A : C} {L : A ⟶ A}
    (hL : i A ≫ (λ_ F).inv ≫ kirbyPoint θ i (fun a : TensorCat.SimpleClass C => a.out)
        (fun a => TensorCat.ribbonScalarDim k θ a.out) ▷ F ≫ w =
      L ▷ (ᘁA : C) ≫ ε_ (ᘁA : C) A) :
    TensorCat.endScalar k (TensorCat.ribbonTrace θ L) = ∑ a : TensorCat.SimpleClass C,
      TensorCat.ribbonScalarDim k θ a.out *
        TensorCat.endScalar k (TensorCat.sPairing θ a.out A) := by
  obtain ⟨G, hG, rfl⟩ := exists_monodromyForm_eq hw hL
  simp only [kirbyPoint, sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, arcLeg_loop hG,
    TensorCat.ribbonTrace_sum, TensorCat.ribbonTrace_smul]
  let φ : End (𝟙_ C) →ₗ[k] k :=
    { toFun := TensorCat.endScalar k
      map_add' := fun f g => TensorCat.endScalar_add TensorCat.IsTensor.unit_end f g
      map_smul' := fun r f => TensorCat.endScalar_smul TensorCat.IsTensor.unit_end r f }
  refine (map_sum φ _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [hθ.ribbonTrace_encircleLeft]
  exact map_smul φ _ _

variable [IsAlgClosed k]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The killing identity at an object isomorphic to the unit. -/
theorem sum_ribbonScalarDim_mul_sPairing [Fintype (TensorCat.SimpleClass C)]
    (hθ : TensorCat.IsModular k θ) {A : C} (e : A ≅ 𝟙_ C) :
    ∑ a : TensorCat.SimpleClass C, TensorCat.ribbonScalarDim k θ a.out *
      TensorCat.endScalar k (TensorCat.sPairing θ a.out A) = TensorCat.premodularDim k θ := by
  classical
  obtain ⟨e1⟩ := TensorCat.SimpleClass.nonempty_unit_out_iso k (C := C)
  have h := hθ.1.2.sum_ribbonScalarDim_mul_sMatrix k (hθ.isUnit_det_sMatrix k)
    (TensorCat.SimpleClass.unit k C)
  rw [if_pos rfl] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => by
    rw [TensorCat.sMatrix, TensorCat.sPairing_congr θ (Iso.refl a.out) (e ≪≫ e1.symm)]

/-- **The loop of the Kirby combination** is the dimension at the unit class and zero at the other
classes. -/
theorem kirbyLoop_out [Fintype (TensorCat.SimpleClass C)] [DecidableEq (TensorCat.SimpleClass C)]
    (hθ : TensorCat.IsModular k θ) {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsLeftCoendPairing F i w)
    (b : TensorCat.SimpleClass C) :
    i b.out ≫ (λ_ F).inv ≫ kirbyPoint θ i (fun a : TensorCat.SimpleClass C => a.out)
        (fun a => TensorCat.ribbonScalarDim k θ a.out) ▷ F ≫ w =
      (if b = TensorCat.SimpleClass.unit k C then TensorCat.premodularDim k θ else 0) •
        ε_ (ᘁb.out : C) b.out := by
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  obtain ⟨L, hL⟩ := DGGPR.exists_loop (i := i)
    ((λ_ F).inv ≫ kirbyPoint θ i (fun a : TensorCat.SimpleClass C => a.out)
      (fun a => TensorCat.ribbonScalarDim k θ a.out) ▷ F ≫ w) b.out
  obtain ⟨r, rfl⟩ := AGS.exists_eq_smul_id (k := k) b L
  have h := trace_kirbyLoop hθ.1.2 hw hL
  have hs : TensorCat.endScalar k (TensorCat.ribbonTrace θ (r • 𝟙 b.out)) =
      r * TensorCat.ribbonScalarDim k θ b.out := by
    rw [TensorCat.ribbonTrace_smul, TensorCat.endScalar_smul hu]
    rfl
  have hkill := hθ.1.2.sum_ribbonScalarDim_mul_sMatrix k (hθ.isUnit_det_sMatrix k) b
  simp only [TensorCat.sMatrix] at hkill
  rw [hs, hkill] at h
  rw [hL, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp]
  congr 1
  split_ifs at h ⊢ with hb
  · rw [hb] at h
    rwa [TensorCat.ribbonScalarDim_unit_out k θ hθ.1.2.1, mul_one] at h
  · exact (mul_eq_zero.1 h).resolve_right (TensorCat.ribbonScalarDim_ne_zero k θ b.out)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] in
/-- The twist values of the Kirby combination are the Gauss sums. -/
theorem kirbyPoint_comp_eq_gaussSum [Fintype (TensorCat.SimpleClass C)]
    (hθ : TensorCat.IsPremodular k θ) {ε : F ⟶ 𝟙_ C} (e : ℤˣ) (N : F ⟶ F)
    (h : ∀ a : TensorCat.SimpleClass C,
      (arcMorphism θ a.out ≫ TensorCat.toRightCoendLeg i a.out) ≫ N ≫ ε =
        (TensorCat.twistScalar k θ a.out ^ (e : ℤ)) • TensorCat.ribbonDim θ a.out) :
    kirbyPoint θ i (fun a : TensorCat.SimpleClass C => a.out)
      (fun a => TensorCat.ribbonScalarDim k θ a.out) ≫ N ≫ ε =
        TensorCat.gaussSum k θ e • 𝟙 (𝟙_ C) := by
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  rw [hθ.gaussSum_eq, TensorCat.gaussSumAux_eq_sum, Finset.sum_smul]
  simp only [kirbyPoint, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hd : TensorCat.ribbonDim θ a.out =
      TensorCat.ribbonScalarDim k θ a.out • 𝟙 (𝟙_ C) :=
    (TensorCat.endScalar_smul_id_eq hu _).symm
  rw [Linear.smul_comp, h a, hd, smul_smul, smul_smul]
  congr 1
  ring

variable (k)

omit [TensorCat.IsFusion k C] in
/-- **The Kirby combination over a given coend.**  It is a two-sided integral with the Gauss sums as
its twist values, every integral is a multiple of it, and the categorical trace is the modified trace
that it normalises. -/
theorem exists_kirbyTrace (hθ : TensorCat.IsModular k θ)
    (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C)) (hproj : ∀ X : C, Projective X)
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : TensorCat.IsLeftCoendPairing F i w) (hnd : TensorCat.IsNondegeneratePairing w)
    {m : F ⊗ F ⟶ F} (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    [Fintype (TensorCat.SimpleClass C)] {K : 𝟙_ C ⟶ F}
    (hK₀ : K = kirbyPoint θ i (fun a : TensorCat.SimpleClass C => a.out)
      fun a => TensorCat.ribbonScalarDim k θ a.out) :
    (K ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε K ∧
      K ≫ θF.hom ≫ ε = TensorCat.gaussSum k θ 1 • 𝟙 (𝟙_ C) ∧
      K ≫ θF.inv ≫ ε = TensorCat.gaussSum k θ (-1) • 𝟙 (𝟙_ C) ∧
      ∀ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ → ∃ c : k, c ≠ 0 ∧ Λ = c • K) ∧
    ∃ t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      ModifiedTrace.IsRightTrace θ (isProjective C) t ∧
      (∀ P f, t P f = TensorCat.endScalar k (TensorCat.ribbonTrace θ f)) ∧
      ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
        i P ≫ (λ_ F).inv ≫ (K ▷ F) ≫ w = (L ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P →
          t ⟨P, hp.projective⟩ L = TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) := by
  classical
  subst hK₀
  have := hθ.1.1
  have hr : TensorCat.IsRibbon θ := hθ.1.2
  have hdim := ((TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hθ.1
    fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X).1 hθ).1
  obtain ⟨ab, hab⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  -- the trace
  obtain ⟨tr, htr, hcyc, hpart, -, -⟩ := TensorCat.exists_cyclicTrace_of_isPremodular k θ hθ.1
  let t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k := fun P => tr P.obj
  have ht : ModifiedTrace.IsRightTrace θ (isProjective C) t :=
    ⟨hr, ⟨⟨fun {X Y} _ _ => hproj _⟩, fun X Y _ => ⟨hproj _, hproj _⟩⟩,
      fun V W f g => hcyc _ _ f g, fun V W _ f => hpart W V.obj f⟩
  have hsc : TensorCat.endScalar k (𝟙 (𝟙_ C)) = 1 := by
    have := TensorCat.endScalar_smul_id k (id_nonzero (𝟙_ C)) (1 : k)
    rwa [one_smul] at this
  have ht0 : t ≠ 0 := fun h => one_ne_zero (α := k) <| by
    have e := LinearMap.congr_fun (congrFun h ⟨𝟙_ C, hproj _⟩) (𝟙 _)
    change tr (𝟙_ C) (𝟙 _) = 0 at e
    rw [htr] at e
    change TensorCat.endScalar k (TensorCat.ribbonDim θ (𝟙_ C)) = 0 at e
    rwa [TensorCat.ribbonDim_unit θ hr.1.app_unit, hsc] at e
  -- the loop of the Kirby combination
  let K : 𝟙_ C ⟶ F := kirbyPoint θ i (fun a : TensorCat.SimpleClass C => a.out)
    fun a => TensorCat.ribbonScalarDim k θ a.out
  let one := TensorCat.SimpleClass.unit k C
  have hK := kirbyLoop_out hθ hw
  -- comparison with an integral
  have huniq : ∀ Λ₀ : 𝟙_ C ⟶ F, Λ₀ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ₀ →
      ∃ c : k, c ≠ 0 ∧ Λ₀ = c • K := fun Λ₀ hΛ₀ hΛ₀i => by
    obtain ⟨ζ, -, hcut⟩ := DGGPR.exists_cutting hC h1 hu ht ht0 hF hw hnd hm hε hΛ₀ hΛ₀i
    obtain ⟨L₁, hL₁⟩ := DGGPR.exists_loop (i := i) ((λ_ F).inv ≫ Λ₀ ▷ F ≫ w) one.out
    obtain ⟨r, rfl⟩ := AGS.exists_eq_smul_id (k := k) one L₁
    have h₀ : ∀ b : TensorCat.SimpleClass C, i b.out ≫ (λ_ F).inv ≫ Λ₀ ▷ F ≫ w =
        (if b = one then r else 0) • ε_ (ᘁb.out : C) b.out := by
      intro b
      split_ifs with hb
      · subst hb
        rw [hL₁, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
          Category.id_comp]
      obtain ⟨L, hL⟩ := DGGPR.exists_loop (i := i) ((λ_ F).inv ≫ Λ₀ ▷ F ≫ w) b.out
      have : Subsingleton (𝟙_ C ⟶ b.out) := by
        refine subsingleton_of_forall_eq 0 fun f => by_contra fun hf => hb ?_
        have := isIso_of_hom_simple hf
        rw [← TensorCat.SimpleClass.mk_out b]
        exact Quotient.sound ⟨(asIso f).symm⟩
      have hL0 := hcut ⟨b.out, hproj _⟩ L hL (A := PEmpty) (Module.Basis.empty _) PEmpty.elim
        fun a => a.elim
      simp only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero] at hL0
      rw [hL, hL0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, zero_smul]
    let c : k := r / TensorCat.premodularDim k θ
    have hΛ : Λ₀ = c • K := hnd.hom_ext <| by
      rw [← cancel_epi (λ_ F).inv]
      refine eq_of_leg_eq_out (k := k) hF fun b => ?_
      rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
        h₀, hK, smul_smul]
      congr 1
      split_ifs <;> simp [c, hdim]
    have hc : c ≠ 0 := fun h => hΛ₀ (by rw [hΛ, h, zero_smul])
    exact ⟨c, hc, hΛ⟩
  obtain ⟨Λ₀, hΛ₀, hΛ₀i⟩ := DGGPR.exists_integral hC h1 hr hF hm hε hw hnd
  obtain ⟨c, hc, hΛ⟩ := huniq Λ₀ hΛ₀ hΛ₀i
  have hK' : K = c⁻¹ • Λ₀ := by rw [hΛ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hKi : TensorCat.IsTwoSidedIntegral m ε K := by
    obtain ⟨hl, hr'⟩ := hΛ₀i
    constructor <;>
      simp only [hK', MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul, hl, hr']
  have he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  have htw : ∀ a : TensorCat.SimpleClass C,
      θ.hom.app a.out = TensorCat.twistScalar k θ a.out • 𝟙 a.out := fun a =>
    (TensorCat.twistScalar_smul_id k θ (TensorCat.IsLocallyFinite.bijective_algebraMap_end k a.out)).symm
  have hval := fun a : TensorCat.SimpleClass C =>
    arcLeg_twist hr he hθF (htw a) (TensorCat.twistScalar_out_ne_zero k θ a)
  refine ⟨⟨fun h => hΛ₀ (hΛ.trans ((congrArg (c • ·) h).trans (smul_zero c))), hKi,
    kirbyPoint_comp_eq_gaussSum hθ.1 1 θF.hom fun a => by simpa using (hval a).1,
    kirbyPoint_comp_eq_gaussSum hθ.1 (-1) θF.inv fun a => by simpa using (hval a).2, huniq⟩,
    t, ht, fun P f => htr P.obj f, fun P p hp L hL => ?_⟩
  rw [hθ.gaussSum_mul_gaussSum k]
  obtain ⟨h, _, hh⟩ := hp.exists_epi_fac (𝟙 (𝟙_ C)) (hproj _) inferInstance
  have : IsIso h := by
    have : Mono h := (SplitMono.mk p hh).mono
    exact isIso_of_mono_of_epi h
  exact (htr P L).trans ((trace_kirbyLoop hr hw hL).trans
    (sum_ribbonScalarDim_mul_sPairing hθ (asIso h).symm))

omit [TensorCat.IsFusion k C] in
/-- **The data exist for a modular category.** -/
theorem nonempty_surgeryData (hθ : TensorCat.IsModular k θ) :
    Nonempty (SurgeryData k θ) := by
  classical
  have := hθ.1.1
  have hr : TensorCat.IsRibbon θ := hθ.1.2
  obtain ⟨hfin, -⟩ := hθ.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  have hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)) :=
    fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X
  obtain ⟨hdim, hmug⟩ :=
    (TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hθ.1 hsplit).1 hθ
  have hu1 : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  have h1 : Simple (𝟙_ C) := TensorCat.simple_unit_of_isSemisimple k
  have hC : TensorCat.IsFiniteTensorCategory k C := ⟨inferInstance, inferInstance⟩
  obtain ⟨ab, hab⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have hproj : ∀ X : C, Projective X :=
    fun X => TensorCat.projective_of_isSemisimple_of_isLocallyFinite k X
  have hu : TensorCat.IsDistinguishedInvertible (𝟙_ C) :=
    ⟨𝟙_ C, 𝟙 _, ⟨hproj _, inferInstance, fun g _ hg => ⟨g, hg, Category.comp_id g⟩⟩, 𝟙 _,
      inferInstance, fun _ j _ _ => ⟨j, Category.comp_id j⟩, fun _ _ _ h =>
        h _ (𝟙 _) h1 inferInstance⟩
  obtain ⟨F, i, hF, w, m, ε, θF, hw, hm, hε, hθF⟩ := DGGPR.exists_coendPairingData hC h1 θ
  have hnd : TensorCat.IsNondegeneratePairing w := by
    obtain ⟨P, _, _, _, T, G, hG⟩ :=
      TensorCat.exists_isFactorizationFunctor (k := k) (C := C) ⟨inferInstance⟩
    exact hG.isNondegeneratePairing_of_hasTrivialMugerCenter hmug hF hw.2
  obtain ⟨⟨hK, hKi, hdp, hdm, -⟩, t, ht, hteq, hN⟩ :=
    exists_kirbyTrace k hθ hC h1 hu hproj hF hw hnd hm hε hθF rfl
  exact ⟨{ F := F, i := i, hF := hF, w := w, m := m, ε := ε, θF := θF, Λ := _, t := t
           hC := hC, h1 := h1, hθ := hr, hu := hu, projective := hproj, hw := hw, hnd := hnd
           hm := hm, hε := hε, hθF := hθF, hΛ := hK, hΛi := hKi, hdp := hdp, hdm := hdm
           hd := hθ.gaussSum_mul_gaussSum k, hd0 := hdim, ht := ht, ht_eq := hteq, hN := hN
           kirby := by
            intro inst
            congr! }⟩

end DefectTQFT.RT
