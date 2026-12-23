/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.CliffordTwisting
import Canon.Lemmas.KTheory.CliffordTwistingIso
import Canon.Lemmas.KTheory.FlatFrames
import Canon.Topology.VectorBundle.CliffordBundle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.VectorBundle.Basic

/-!
# Tests for Clifford twistings

The fibres of `τ_{P - N}` are Clifford algebras of the right signs, rank and parity, graded tensor
products of those of `τ_P` and `-τ_N`, and `End(ℂ^{1|1})` for a line minus itself; a vector
bundle of Mathlib gives an atlas of frames; a trivial bundle gives a trivial twisting; the twisting
of the Möbius line bundle and that of minus it, over the circle of four points, are not trivial;
compatible Euclidean structures give isomorphic twistings; the fibres of `τ_P` are those of the
bundle `Bundle.cliffordBundle` of Clifford algebras.  The lines of the square roots of the points of
the circle have an atlas and none with a frame everywhere; frames differing by a sign that jumps
are in no atlas.  The fibres have finite dimension, and a change of trivialisations preserves the
parity.
-/

noncomputable section

open scoped TensorProduct

namespace KTheory

variable {S : Type} [TopologicalSpace S] {P N : S → Type} [∀ s, AddCommGroup (P s)]
  [∀ s, Module ℝ (P s)] [∀ s, AddCommGroup (N s)] [∀ s, Module ℝ (N s)]
  {A : LinearAtlas P} {B : LinearAtlas N} (hA : A.IsOrthogonal) (hB : B.IsOrthogonal)

/-- A vector of `P` squares to its squared length in `τ_{P - N}`, and one of `N` to minus its
squared length. -/
theorem cliffordTwisting_ι_sq {c : A.Chart} {d : B.Chart} {s : S} (hs : s ∈ A.dom c)
    (hd : s ∈ B.dom d) (v : Fin (A.rank c) → ℝ) (w : Fin (B.rank d) → ℝ) :
    let ι := CliffordAlgebra.ι ((LinearAtlas.virtualForm A B s).baseChange ℂ)
    ι (1 ⊗ₜ (A.frame c s hs v, 0)) * ι (1 ⊗ₜ (A.frame c s hs v, 0)) =
        algebraMap ℂ ((LinearAtlas.cliffordTwisting hA hB).fiber s).carrier
          ((∑ i, v i ^ 2 : ℝ) : ℂ) ∧
      ι (1 ⊗ₜ (0, B.frame d s hd w)) * ι (1 ⊗ₜ (0, B.frame d s hd w)) =
        algebraMap ℂ ((LinearAtlas.cliffordTwisting hA hB).fiber s).carrier
          ((-∑ i, w i ^ 2 : ℝ) : ℂ) := by
  constructor <;> rw [CliffordAlgebra.ι_sq_scalar] <;> congr 1 <;>
    simp [LinearAtlas.virtualForm, hA.fiberForm_frame, hB.fiberForm_frame,
      LinearAtlas.sumSquares_apply, Algebra.smul_def]

/-- The vectors are odd. -/
theorem cliffordTwisting_ι_mem_odd (s : S) (x : P s × N s) :
    CliffordAlgebra.ι ((LinearAtlas.virtualForm A B s).baseChange ℂ) (1 ⊗ₜ x) ∈
      ((LinearAtlas.cliffordTwisting hA hB).fiber s).grading 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one _ _

/-- The rank of the fibre is `2 ^ (p + n)`. -/
theorem finrank_cliffordTwisting_fiber {c : A.Chart} {d : B.Chart} {s : S} (hs : s ∈ A.dom c)
    (hd : s ∈ B.dom d) :
    Module.finrank ℂ ((LinearAtlas.cliffordTwisting hA hB).fiber s).carrier =
      2 ^ (A.rank c + B.rank d) := by
  rw [((LinearAtlas.cliffordTwisting hA hB).triv (c, d) s ⟨hs, hd⟩).toLinearEquiv.finrank_eq]
  change Module.finrank ℂ
    (CliffordAlgebra ((LinearAtlas.modelForm (A.rank c) (B.rank d)).baseChange ℂ)) = _
  rw [(CliffordAlgebra.equivExterior _).finrank_eq,
    Module.finrank_eq_card_basis (Module.finBasis ℂ _).ExteriorAlgebra]
  simp

/-- Every vector bundle given by a Mathlib core of coordinate changes has an atlas of frames. -/
def LinearAtlas.ofCore {ι : Type} {r : ℕ} (Z : VectorBundleCore ℝ S (Fin r → ℝ) ι) :
    LinearAtlas fun _ : S => Fin r → ℝ where
  Chart := ι
  dom := Z.baseSet
  isOpen_dom := Z.isOpen_baseSet
  exists_mem_dom s := ⟨Z.indexAt s, Z.mem_baseSet_at s⟩
  rank _ := r
  frame c s hs := LinearEquiv.ofLinearMap (Z.coordChange c (Z.indexAt s) s).toLinearMap
    (Z.coordChange (Z.indexAt s) c s).toLinearMap
    (LinearMap.ext fun v => by
      simpa [Z.coordChange_comp (Z.indexAt s) c (Z.indexAt s) s
        ⟨⟨Z.mem_baseSet_at s, hs⟩, Z.mem_baseSet_at s⟩] using
          Z.coordChange_self (Z.indexAt s) s (Z.mem_baseSet_at s) v)
    (LinearMap.ext fun v => by
      simpa [Z.coordChange_comp c (Z.indexAt s) c s ⟨⟨hs, Z.mem_baseSet_at s⟩, hs⟩] using
          Z.coordChange_self c s hs v)
  continuous_transition c c' v := by
    refine (((Z.continuousOn_coordChange c c').comp_continuous continuous_subtype_val
      fun s : ↥(Z.baseSet c ∩ Z.baseSet c') => s.2).clm_apply (continuous_const (y := v))).congr fun s => ?_
    exact (Z.coordChange_comp c (Z.indexAt s.1) c' s.1
      ⟨⟨s.2.1, Z.mem_baseSet_at s.1⟩, s.2.2⟩ v).symm

/-- Between the frames of the atlas of a core the changes are the coordinate changes of the core. -/
theorem LinearAtlas.ofCore_transition {ι : Type} {r : ℕ}
    (Z : VectorBundleCore ℝ S (Fin r → ℝ) ι) (c c' : ι) (s : S) (hs : s ∈ Z.baseSet c)
    (hs' : s ∈ Z.baseSet c') (v : Fin r → ℝ) :
    ((LinearAtlas.ofCore Z).frame c' s hs').symm ((LinearAtlas.ofCore Z).frame c s hs v) =
      Z.coordChange c c' s v :=
  Z.coordChange_comp c (Z.indexAt s) c' s ⟨⟨hs, Z.mem_baseSet_at s⟩, hs'⟩ v

open Classical in
/-- The changes of frames of an atlas of constant rank `r`, as linear maps of `ℝ^r`. -/
def LinearAtlas.changeMap (A : LinearAtlas P) {r : ℕ} (hr : ∀ c, A.rank c = r) (c c' : A.Chart)
    (s : S) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
  if h : s ∈ A.dom c ∩ A.dom c' then
    LinearMap.toContinuousLinearMap
      ((LinearEquiv.funCongrLeft ℝ ℝ (finCongr (hr c'))).symm.toLinearMap ∘ₗ
        ((A.frame c s h.1).trans (A.frame c' s h.2).symm).toLinearMap ∘ₗ
          (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (hr c))).toLinearMap)
  else 0

/-- An atlas of constant rank gives a core of a vector bundle of Mathlib. -/
def LinearAtlas.toCore (A : LinearAtlas P) {r : ℕ} (hr : ∀ c, A.rank c = r) :
    VectorBundleCore ℝ S (Fin r → ℝ) A.Chart where
  baseSet := A.dom
  isOpen_baseSet := A.isOpen_dom
  indexAt := A.chartAt
  mem_baseSet_at := A.mem_dom_chartAt
  coordChange := A.changeMap hr
  coordChange_self c s hs v := by
    simp [LinearAtlas.changeMap, hs, LinearMap.funLeft, Function.comp_def]
  continuousOn_coordChange c c' := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_clm_apply.2 fun v => ?_
    refine ((LinearMap.toContinuousLinearMap
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (hr c'))).symm.toLinearMap).continuous.comp
        (A.continuous_transition c c'
          (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (hr c)) v))).congr fun s => ?_
    simp [LinearAtlas.changeMap, s.2]
  coordChange_comp c c' c'' s hs v := by
    simp [LinearAtlas.changeMap, hs.1.1, hs.1.2, hs.2, LinearMap.funLeft, Function.comp_def]

/-- Where a point specialises to another, a change of trivialisations is the same at both: it
cannot jump. -/
theorem GradedAlgebraBundle.algebraTransition_eq_of_specializes (T : GradedAlgebraBundle S)
    (c c' : T.Chart) (s t : ↥(T.dom c ∩ T.dom c')) (h : s ⤳ t) (a : (T.model c).carrier) :
    T.triv c' s.1 s.2.2 ((T.triv c s.1 s.2.1).symm a) =
      T.triv c' t.1 t.2.2 ((T.triv c t.1 t.2.1).symm a) := by
  have := T.finite_model c'
  exact (Module.finBasis ℂ (T.model c').carrier).ext_elem fun k =>
    (h.map (T.continuous_transition c c' a
      ((Module.finBasis ℂ (T.model c').carrier).coord k))).eq

/-- Where a point specialises to another, an isomorphism of two bundles is the same at both in the
trivialisations: it cannot jump. -/
theorem GradedAlgebraBundle.fiberIso_eq_of_specializes {T T' : GradedAlgebraBundle S}
    (φ : T.Iso T') (c : T.Chart) (c' : T'.Chart) (s t : ↥(T.dom c ∩ T'.dom c')) (h : s ⤳ t)
    (a : (T.model c).carrier) :
    T'.triv c' s.1 s.2.2 (φ.fiberIso s.1 ((T.triv c s.1 s.2.1).symm a)) =
      T'.triv c' t.1 t.2.2 (φ.fiberIso t.1 ((T.triv c t.1 t.2.1).symm a)) := by
  have := T'.finite_model c'
  exact (Module.finBasis ℂ (T'.model c').carrier).ext_elem fun k =>
    (h.map (φ.continuous_fiberIso c c' a
      ((Module.finBasis ℂ (T'.model c').carrier).coord k))).eq

/-- The ranks of the even and of the odd part are locally constant. -/
theorem GradedAlgebraBundle.isLocallyConstant_finrank_grading (T : GradedAlgebraBundle S)
    (i : ZMod 2) : IsLocallyConstant fun s => Module.finrank ℂ ((T.fiber s).grading i) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun s => ?_
  obtain ⟨c, hc⟩ := T.exists_mem_dom s
  have h : ∀ t ∈ T.dom c, Module.finrank ℂ ((T.fiber t).grading i) =
      Module.finrank ℂ ((T.model c).grading i) := fun t ht => by
    rw [← T.map_grading c t ht i]
    exact (LinearEquiv.finrank_map_eq (T.triv c t ht).toLinearEquiv _).symm
  exact ⟨T.dom c, T.isOpen_dom c, hc, fun t ht => (h t ht).trans (h s hc).symm⟩

/-- **The fibres have finite dimension**: the polynomials are the fibre of no such bundle. -/
theorem GradedAlgebraBundle.finite_fiber (T : GradedAlgebraBundle S) (s : S) :
    Module.Finite ℂ (T.fiber s).carrier := by
  obtain ⟨c, hc⟩ := T.exists_mem_dom s
  have := T.finite_model c
  exact Module.Finite.equiv (T.triv c s hc).toLinearEquiv.symm

/-- **The changes of trivialisations carry odd elements to odd ones.** -/
theorem GradedAlgebraBundle.transition_odd (T : GradedAlgebraBundle S) (c c' : T.Chart) (s : S)
    (hc : s ∈ T.dom c) (hc' : s ∈ T.dom c') (a : (T.model c).carrier)
    (ha : a ∈ (T.model c).grading 1) :
    T.triv c' s hc' ((T.triv c s hc).symm a) ∈ (T.model c').grading 1 := by
  rw [← T.map_grading c s hc] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [← T.map_grading c' s hc']
  exact ⟨b, hb, congrArg _ (AlgEquiv.symm_apply_apply _ b).symm⟩

/-- Where a point specialises to another, a change of frames is the same at both. -/
theorem LinearAtlas.frameTransition_eq_of_specializes (A : LinearAtlas P) (c c' : A.Chart)
    (s t : ↥(A.dom c ∩ A.dom c')) (h : s ⤳ t) (v : Fin (A.rank c) → ℝ) :
    (A.frame c' s.1 s.2.2).symm (A.frame c s.1 s.2.1 v) =
      (A.frame c' t.1 t.2.2).symm (A.frame c t.1 t.2.1 v) :=
  (h.map (A.continuous_transition c c' v)).eq

/-- The rank of a vector bundle given by an atlas is locally constant. -/
theorem LinearAtlas.isLocallyConstant_finrank (A : LinearAtlas P) :
    IsLocallyConstant fun s => Module.finrank ℝ (P s) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun s => ?_
  obtain ⟨c, hc⟩ := A.exists_mem_dom s
  have h : ∀ t ∈ A.dom c, Module.finrank ℝ (P t) = A.rank c := fun t ht =>
    (A.frame c t ht).finrank_eq.symm.trans (Module.finrank_fin_fun ℝ)
  exact ⟨A.dom c, A.isOpen_dom c, hc, fun t ht => (h t ht).trans (h s hc).symm⟩

/-- A constant bundle of graded algebras. -/
def constBundle (S : Type) [TopologicalSpace S] (C : TenfoldWay.SuperAlgebra ℂ)
    [Module.Finite ℂ C.carrier] : GradedAlgebraBundle S where
  fiber _ := C
  Chart := Unit
  dom _ := Set.univ
  isOpen_dom _ := isOpen_univ
  exists_mem_dom _ := ⟨(), trivial⟩
  model _ := C
  finite_model _ := ‹_›
  triv _ _ _ := AlgEquiv.refl
  map_grading _ _ _ _ := Submodule.map_id _
  continuous_transition _ _ _ _ := continuous_const

/-- The product bundle of rank `r`. -/
def constAtlas (S : Type) [TopologicalSpace S] (r : ℕ) :
    LinearAtlas fun _ : S => Fin r → ℝ where
  Chart := Unit
  dom _ := Set.univ
  isOpen_dom _ := isOpen_univ
  exists_mem_dom _ := ⟨(), trivial⟩
  rank _ := r
  frame _ _ _ := LinearEquiv.refl ℝ _
  continuous_transition _ _ _ := continuous_const

theorem isOrthogonal_constAtlas (S : Type) [TopologicalSpace S] (r : ℕ) :
    (constAtlas S r).IsOrthogonal :=
  fun _ _ _ _ _ _ => rfl

theorem isFlat_constAtlas (S : Type) [TopologicalSpace S] (r : ℕ) : (constAtlas S r).IsFlat :=
  fun _ _ _ => IsLocallyConstant.const _

/-- The twisting of a trivial virtual bundle is trivial. -/
theorem nonempty_iso_cliffordTwisting_const (S : Type) [TopologicalSpace S] (p n : ℕ) :
    haveI := LinearAtlas.finite_complexClifford_modelForm p n
    Nonempty (GradedAlgebraBundle.Iso
      (LinearAtlas.cliffordTwisting (isOrthogonal_constAtlas S p) (isOrthogonal_constAtlas S n))
      (constBundle S (LinearAtlas.complexClifford (LinearAtlas.modelForm p n)))) := by
  refine ⟨{
    fiberIso := fun s => (LinearAtlas.cliffordTwisting (isOrthogonal_constAtlas S p)
      (isOrthogonal_constAtlas S n)).triv ((), ()) s ⟨trivial, trivial⟩
    map_grading := fun s i => (LinearAtlas.cliffordTwisting (isOrthogonal_constAtlas S p)
      (isOrthogonal_constAtlas S n)).map_grading ((), ()) s ⟨trivial, trivial⟩ i
    continuous_fiberIso := fun c c' a f => ?_ }⟩
  obtain ⟨⟨⟩, ⟨⟩⟩ := c
  exact (continuous_const (y := f a)).congr fun s =>
    congrArg f (((LinearAtlas.cliffordTwisting (isOrthogonal_constAtlas S p)
      (isOrthogonal_constAtlas S n)).triv ((), ()) s.1 ⟨trivial, trivial⟩).apply_symm_apply a).symm

/-- The twistings of two Euclidean structures on one virtual bundle are isomorphic. -/
theorem nonempty_iso_of_isCompatible {A' : LinearAtlas P} {B' : LinearAtlas N}
    (hA' : A'.IsOrthogonal) (hB' : B'.IsOrthogonal) (h : A.IsCompatible A')
    (h' : B.IsCompatible B') :
    Nonempty (GradedAlgebraBundle.Iso (LinearAtlas.cliffordTwisting hA hB)
      (LinearAtlas.cliffordTwisting hA' hB')) :=
  h.nonempty_iso_cliffordTwisting h' hA hA' hB hB'

/-- The vectors embed in the complexified Clifford algebra of a model form. -/
theorem injective_ι_complexClifford {p n : ℕ} :
    Function.Injective (CliffordAlgebra.ι ((LinearAtlas.modelForm p n).baseChange ℂ)) :=
  fun x y hxy => by
    have := congrArg (CliffordAlgebra.equivExterior ((LinearAtlas.modelForm p n).baseChange ℂ)) hxy
    simpa [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv,
      CliffordAlgebra.changeForm_ι] using this

/-- A change of trivialisations acts on the vectors by the changes of frames. -/
theorem cliffordTwisting_transition_ι {c c' : A.Chart} {d d' : B.Chart} {s : S}
    (h : s ∈ A.dom c ∩ B.dom d) (h' : s ∈ A.dom c' ∩ B.dom d') (v : Fin (A.rank c) → ℝ)
    (w : Fin (B.rank d) → ℝ) :
    (LinearAtlas.cliffordTwisting hA hB).triv (c', d') s h'
        (((LinearAtlas.cliffordTwisting hA hB).triv (c, d) s h).symm
          (CliffordAlgebra.ι _ (1 ⊗ₜ (v, w)))) =
      CliffordAlgebra.ι _ (1 ⊗ₜ ((A.frame c' s h'.1).symm (A.frame c s h.1 v),
        (B.frame d' s h'.2).symm (B.frame d s h.2 w))) := by
  change CliffordAlgebra.map _ (CliffordAlgebra.map _ (CliffordAlgebra.ι _ (1 ⊗ₜ (v, w)))) = _
  erw [CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
  rfl

/-- A complexified vector determines the real one. -/
theorem one_tmul_injective {M : Type} [AddCommGroup M] [Module ℝ M] :
    Function.Injective fun x : M => (1 : ℂ) ⊗ₜ[ℝ] x := fun x y h => by
  simpa using congrArg (fun z => TensorProduct.lid ℝ M (LinearMap.rTensor M Complex.reLm z)) h

/-- The fibre of `τ_P` is the fibre of the bundle of Clifford algebras of `P`, with its grading:
a vector `v` goes to `i • v`, which squares to `‖v‖²`. -/
theorem exists_cliffordFibre_equiv {E : S → Type} [∀ s, NormedAddCommGroup (E s)]
    [∀ s, InnerProductSpace ℝ (E s)] {A : LinearAtlas E} (hA : A.IsOrthogonal)
    (hframe : ∀ c s (hs : s ∈ A.dom c) v, ‖A.frame c s hs v‖ ^ 2 = ∑ i, v i ^ 2) (s : S) :
    ∃ e : ((LinearAtlas.cliffordTwisting hA (isOrthogonal_constAtlas S 0)).fiber s).carrier ≃ₐ[ℂ]
        Bundle.CliffordFibre E s,
      (∀ v : E s, e (CliffordAlgebra.ι _ (1 ⊗ₜ (v, 0))) =
        Complex.I • Bundle.cliffordVector s v) ∧
      ∀ a, e (CliffordAlgebra.involute a) = CliffordAlgebra.involute (e a) := by
  let L : ℂ ⊗[ℝ] (E s × (Fin 0 → ℝ)) ≃ₗ[ℂ] ℂ ⊗[ℝ] E s :=
    ((LinearEquiv.prodUnique (R := ℝ) (M := E s) (M₂ := Fin 0 → ℝ)).baseChange ℝ ℂ _ _).trans
      (LinearEquiv.smulOfNeZero ℂ _ Complex.I Complex.I_ne_zero)
  have key : (Bundle.complexCliffordForm (E s)).comp L.toLinearMap =
      (LinearAtlas.virtualForm A (constAtlas S 0) s).baseChange ℂ := by
    refine baseChange_ext fun ⟨v, w⟩ => ?_
    obtain rfl : w = 0 := Subsingleton.elim _ _
    obtain ⟨u, rfl⟩ := (A.frame _ s (A.mem_dom_chartAt s)).surjective v
    have h := hframe _ s (A.mem_dom_chartAt s) u
    simp [L, Bundle.complexCliffordForm, InnerProductSpace.cliffordForm, LinearAtlas.virtualForm,
      hA.fiberForm_frame, LinearAtlas.sumSquares_apply, QuadraticMap.map_smul,
      h]
    exact (congrArg _ (Subsingleton.elim _ 0)).trans (QuadraticMap.map_zero _)
  let i : ((LinearAtlas.virtualForm A (constAtlas S 0) s).baseChange ℂ).IsometryEquiv
      (Bundle.complexCliffordForm (E s)) := ⟨L, fun x => DFunLike.congr_fun key x⟩
  refine ⟨CliffordAlgebra.equivOfIsometry i, fun v => ?_, fun a => ?_⟩
  · change CliffordAlgebra.map i.toIsometry (CliffordAlgebra.ι _ (1 ⊗ₜ (v, 0))) = _
    rw [CliffordAlgebra.map_apply_ι]
    exact (congrArg _ (by simp [i, L]; rfl)).trans (map_smul _ _ _)
  · exact AlgHom.congr_fun (CliffordAlgebra.hom_ext
      (f := (CliffordAlgebra.map i.toIsometry).comp CliffordAlgebra.involute)
      (g := CliffordAlgebra.involute.comp (CliffordAlgebra.map i.toIsometry))
      (LinearMap.ext fun x => by simp)) a

/-- The Whitney sum: `τ_{P - N}` is the graded tensor product of `τ_P` and `-τ_N`, a vector
`(p, n)` going to `p ⊗ 1 + 1 ⊗ n`. -/
theorem cliffordTwisting_whitneySum (s : S) :
    ∃ e : ((LinearAtlas.cliffordTwisting hA hB).fiber s).carrier ≃ₐ[ℂ]
        (CliffordAlgebra.evenOdd ((LinearAtlas.virtualForm A (constAtlas S 0) s).baseChange ℂ)
          ᵍ⊗[ℂ] CliffordAlgebra.evenOdd
            ((LinearAtlas.virtualForm (constAtlas S 0) B s).baseChange ℂ)),
      ∀ (p : P s) (n : N s), e (CliffordAlgebra.ι _ (1 ⊗ₜ (p, n))) =
        CliffordAlgebra.ι _ (1 ⊗ₜ (p, 0)) ᵍ⊗ₜ 1 + 1 ᵍ⊗ₜ CliffordAlgebra.ι _ (1 ⊗ₜ (0, n)) := by
  let L : (P s × N s) ≃ₗ[ℝ] ((P s × (Fin 0 → ℝ)) × ((Fin 0 → ℝ) × N s)) :=
    (LinearEquiv.prodUnique (R := ℝ) (M := P s) (M₂ := Fin 0 → ℝ)).symm.prodCongr
      (LinearEquiv.uniqueProd (R := ℝ) (M := N s) (M₂ := Fin 0 → ℝ)).symm
  let M : ℂ ⊗[ℝ] (P s × N s) ≃ₗ[ℂ]
      (ℂ ⊗[ℝ] (P s × (Fin 0 → ℝ))) × (ℂ ⊗[ℝ] ((Fin 0 → ℝ) × N s)) :=
    (L.baseChange ℝ ℂ _ _).trans (TensorProduct.prodRight ℝ ℂ ℂ _ _)
  have key : (((LinearAtlas.virtualForm A (constAtlas S 0) s).baseChange ℂ).prod
      ((LinearAtlas.virtualForm (constAtlas S 0) B s).baseChange ℂ)).comp M.toLinearMap =
      (LinearAtlas.virtualForm A B s).baseChange ℂ := by
    refine baseChange_ext fun ⟨p, n⟩ => ?_
    simp [M, L, LinearAtlas.virtualForm, add_smul]
  let i : ((LinearAtlas.virtualForm A B s).baseChange ℂ).IsometryEquiv
      (((LinearAtlas.virtualForm A (constAtlas S 0) s).baseChange ℂ).prod
        ((LinearAtlas.virtualForm (constAtlas S 0) B s).baseChange ℂ)) :=
    ⟨M, fun x => DFunLike.congr_fun key x⟩
  refine ⟨(CliffordAlgebra.equivOfIsometry i).trans (CliffordAlgebra.prodEquiv _ _), fun p n => ?_⟩
  change CliffordAlgebra.ofProd _ _ (CliffordAlgebra.map i.toIsometry (CliffordAlgebra.ι _ _)) = _
  rw [CliffordAlgebra.map_apply_ι, CliffordAlgebra.ofProd_ι_mk]
  have hi : i.toIsometry (1 ⊗ₜ (p, n)) =
      ((1 : ℂ) ⊗ₜ[ℝ] (p, (0 : Fin 0 → ℝ)), (1 : ℂ) ⊗ₜ[ℝ] ((0 : Fin 0 → ℝ), n)) := by
    change M (1 ⊗ₜ (p, n)) = _
    simp only [M, L, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      LinearEquiv.prodCongr_apply, TensorProduct.prodRight_tmul]
    exact Prod.ext (congrArg (fun z => (1 : ℂ) ⊗ₜ[ℝ] (p, z)) (Subsingleton.elim _ _))
      (congrArg (fun z => (1 : ℂ) ⊗ₜ[ℝ] (z, n)) (Subsingleton.elim _ _))
  rw [hi]

/-- Two line bundles, one counted negatively, cancel pointwise: in orthonormal frames `u`, `u'`
the fibre is `End(ℂ^{1|1})`, the vector `x u + y u'` acting by an off-diagonal matrix. -/
theorem exists_cliffordTwisting_cancel {c : A.Chart} {d : B.Chart} {s : S} (hs : s ∈ A.dom c)
    (hd : s ∈ B.dom d) (hc1 : A.rank c = 1) (hd1 : B.rank d = 1) :
    ∃ e : ((LinearAtlas.cliffordTwisting hA hB).fiber s).carrier →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      Function.Bijective e ∧ ∀ x y : ℝ,
        e (CliffordAlgebra.ι _ (1 ⊗ₜ (A.frame c s hs fun _ => x, B.frame d s hd fun _ => y))) =
          !![0, (x : ℂ) + y; (x : ℂ) - y, 0] := by
  let i₀ : Fin (A.rank c) := ⟨0, by omega⟩
  let j₀ : Fin (B.rank d) := ⟨0, by omega⟩
  let f : P s × N s →ₗ[ℝ] ℂ × ℂ :=
    (Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj i₀ ∘ₗ
        (A.frame c s hs).symm.toLinearMap).prodMap
      (Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj j₀ ∘ₗ (B.frame d s hd).symm.toLinearMap)
  let g : ℂ ⊗[ℝ] (P s × N s) →ₗ[ℂ] ℂ × ℂ := f.liftBaseChange ℂ
  let Q₂ : QuadraticForm ℂ (ℂ × ℂ) := QuadraticMap.sq.prod (-QuadraticMap.sq)
  have sum1 : ∀ {r : ℕ} (v : Fin r → ℝ) (k : Fin r), r = 1 →
      ∑ i, (v i : ℂ) * (v i : ℂ) = (v k : ℂ) * (v k : ℂ) :=
    fun v k hr => Finset.sum_eq_single k (fun j _ hj => absurd (Fin.ext (by omega)) hj)
      (fun h => absurd (Finset.mem_univ k) h)
  have key : Q₂.comp g = (LinearAtlas.virtualForm A B s).baseChange ℂ := by
    refine baseChange_ext fun ⟨p, n⟩ => ?_
    obtain ⟨x, rfl⟩ := (A.frame c s hs).surjective p
    obtain ⟨y, rfl⟩ := (B.frame d s hd).surjective n
    simp [Q₂, g, f, LinearAtlas.virtualForm, hA.fiberForm_frame, hB.fiberForm_frame,
      LinearAtlas.sumSquares_apply, sum1 x i₀ hc1, sum1 y j₀ hd1, sq]
  let m : ℂ × ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun z => !![0, z.1 + z.2; z.1 - z.2, 0]
      map_add' := fun a b => by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' := fun r a => by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring }
  let e := CliffordAlgebra.lift ((LinearAtlas.virtualForm A B s).baseChange ℂ)
    ⟨m ∘ₗ g, fun z => by
      rw [← key, Algebra.algebraMap_eq_smul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [m, Q₂, Matrix.mul_apply] <;> ring⟩
  have he : ∀ x y : ℝ,
      e (CliffordAlgebra.ι _ (1 ⊗ₜ (A.frame c s hs fun _ => x, B.frame d s hd fun _ => y))) =
        !![0, (x : ℂ) + y; (x : ℂ) - y, 0] := fun x y => by
    simp [e, m, g, f]
  have hsurj : Function.Surjective e := fun M => by
    let a := CliffordAlgebra.ι ((LinearAtlas.virtualForm A B s).baseChange ℂ)
      (1 ⊗ₜ (A.frame c s hs fun _ => 1, B.frame d s hd fun _ => 0))
    let b := CliffordAlgebra.ι ((LinearAtlas.virtualForm A B s).baseChange ℂ)
      (1 ⊗ₜ (A.frame c s hs fun _ => 0, B.frame d s hd fun _ => 1))
    refine ⟨((M 0 0 + M 1 1) / 2) • 1 + ((M 0 1 + M 1 0) / 2) • a + ((M 0 1 - M 1 0) / 2) • b
      + ((M 1 1 - M 0 0) / 2) • (a * b), ?_⟩
    simp only [map_add, map_smul, map_mul, map_one, a, b, he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  refine ⟨e, ⟨?_, hsurj⟩, he⟩
  have hdim : Module.finrank ℂ (CliffordAlgebra ((LinearAtlas.virtualForm A B s).baseChange ℂ)) =
      2 ^ (A.rank c + B.rank d) := finrank_cliffordTwisting_fiber hA hB hs hd
  rw [hc1, hd1] at hdim
  have := Module.finite_of_finrank_pos (hdim ▸ pow_pos zero_lt_two _)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := e.toLinearMap) (by rw [hdim]; simp [Module.finrank_matrix])).2 hsurj

namespace FourPointCircle

/-- The open set formed by a closed point and the two open points. -/
def arc (i : Bool) : Set FourPointCircle :=
  {x | x.isOpenPoint = true ∨ x.index = i}

theorem isOpen_arc (i : Bool) : IsOpen (arc i) :=
  fun _ _ _ => Or.inl rfl

theorem open_mem_arc (i j : Bool) : (⟨true, j⟩ : FourPointCircle) ∈ arc i :=
  Or.inl rfl

/-- A continuous function from an arc to `ℂ` takes one value. -/
theorem apply_eq_apply {i : Bool} {F : arc i → ℂ} (hF : Continuous F) (j : Bool) :
    F ⟨⟨true, j⟩, open_mem_arc i j⟩ = F ⟨⟨false, i⟩, Or.inr rfl⟩ := by
  by_contra h
  obtain ⟨U, hU, hUF⟩ := isOpen_induced_iff.1
    ((isOpen_compl_singleton (x := F ⟨⟨true, j⟩, open_mem_arc i j⟩)).preimage hF)
  have hmem : (⟨false, i⟩ : FourPointCircle) ∈ U := by
    have : (⟨⟨false, i⟩, Or.inr rfl⟩ : arc i) ∈ Subtype.val ⁻¹' U := by
      rw [hUF]; exact fun e => h (Set.mem_singleton_iff.1 e).symm
    exact this
  have : (⟨⟨true, j⟩, open_mem_arc i j⟩ : arc i) ∈ Subtype.val ⁻¹' U := hU i j hmem
  rw [hUF] at this
  exact this rfl

/-- The gluing map of the bundle with holonomy `σ`. -/
def glue {V : Type} [AddCommGroup V] [Module ℝ V] (σ : V ≃ₗ[ℝ] V) (i : Bool) (x : FourPointCircle) :
    V ≃ₗ[ℝ] V :=
  if i && x.isOpenPoint && x.index then σ else LinearEquiv.refl ℝ V

/-- The flat bundle of rank `r` over the circle of four points with holonomy `σ`. -/
def atlas {r : ℕ} (σ : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ)) :
    LinearAtlas fun _ : FourPointCircle => Fin r → ℝ where
  Chart := Bool
  dom := arc
  isOpen_dom := isOpen_arc
  exists_mem_dom x := ⟨x.index, Or.inr rfl⟩
  rank _ := r
  frame i x _ := glue σ i x
  continuous_transition c c' v := by
    rcases eq_or_ne c c' with rfl | h
    · simpa using continuous_const
    · refine continuous_def.2 fun U _ => ⟨Subtype.val '' _, ?_, Set.preimage_image_eq _ Subtype.val_injective⟩
      rintro i j ⟨⟨x, hx, hx'⟩, -, rfl⟩
      exact absurd ((hx.resolve_left Bool.false_ne_true).symm.trans
        (hx'.resolve_left Bool.false_ne_true)) h

theorem isOrthogonal_atlas {r : ℕ} {σ : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ)}
    (hσ : ∀ v, ∑ i, σ v i ^ 2 = ∑ i, v i ^ 2) : (atlas σ).IsOrthogonal := by
  have hσ' : ∀ v, ∑ i, σ.symm v i ^ 2 = ∑ i, v i ^ 2 := fun v => by
    rw [← hσ (σ.symm v), LinearEquiv.apply_symm_apply]
  intro c c' x hc hc' v
  change ∑ i : Fin r, (glue σ c' x).symm (glue σ c x v) i ^ 2 = ∑ i : Fin r, v i ^ 2
  unfold glue
  split_ifs
  · exact (hσ' _).trans (hσ _)
  · exact hσ' _
  · exact hσ _
  · rfl

/-- An atlas of a twisting over the circle of four points with two arcs as charts is not
isomorphic to a constant bundle unless its changes at the two open points agree. -/
theorem transition_eq_of_iso {T : GradedAlgebraBundle FourPointCircle}
    {C : TenfoldWay.SuperAlgebra ℂ} [Module.Finite ℂ C.carrier]
    (φ : GradedAlgebraBundle.Iso T (constBundle FourPointCircle C)) (c c' : T.Chart)
    (hc : arc false ⊆ T.dom c) (hc' : arc true ⊆ T.dom c') (a : (T.model c).carrier) :
    T.triv c' ⟨true, true⟩ (hc' (open_mem_arc _ _))
        ((T.triv c ⟨true, true⟩ (hc (open_mem_arc _ _))).symm a) =
      T.triv c' ⟨true, false⟩ (hc' (open_mem_arc _ _))
        ((T.triv c ⟨true, false⟩ (hc (open_mem_arc _ _))).symm a) := by
  have key : ∀ (d : T.Chart) (i : Bool) (hd : arc i ⊆ T.dom d) (b : (T.model d).carrier),
      φ.fiberIso ⟨true, true⟩ ((T.triv d ⟨true, true⟩ (hd (open_mem_arc _ _))).symm b) =
        φ.fiberIso ⟨true, false⟩ ((T.triv d ⟨true, false⟩ (hd (open_mem_arc _ _))).symm b) := by
    intro d i hd b
    let bC := Module.finBasis ℂ C.carrier
    refine bC.ext_elem fun k => ?_
    have hF : Continuous fun x : arc i =>
        bC.coord k (φ.fiberIso x.1 ((T.triv d x.1 (hd x.2)).symm b)) :=
      ((φ.continuous_fiberIso d () b (bC.coord k)).comp
        (continuous_subtype_val.subtype_mk fun x : arc i => ⟨hd x.2, trivial⟩))
    exact (apply_eq_apply hF true).trans (apply_eq_apply hF false).symm
  set b := T.triv c' ⟨true, false⟩ (hc' (open_mem_arc _ _))
    ((T.triv c ⟨true, false⟩ (hc (open_mem_arc _ _))).symm a) with hb
  have h1 := key c false hc a
  have h2 := key c' true hc' b
  rw [hb, AlgEquiv.symm_apply_apply, ← h1, EmbeddingLike.apply_eq_iff_eq] at h2
  rw [← h2, AlgEquiv.apply_symm_apply]

/-- A twisting over the circle of four points whose changes of frames differ at the two open
points is not trivial. -/
theorem isEmpty_iso_of_transition_ne {P N : FourPointCircle → Type} [∀ s, AddCommGroup (P s)]
    [∀ s, Module ℝ (P s)] [∀ s, AddCommGroup (N s)] [∀ s, Module ℝ (N s)] {A : LinearAtlas P}
    {B : LinearAtlas N} (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) (c c' : A.Chart)
    (d d' : B.Chart) (hc : arc false ⊆ A.dom c ∩ B.dom d) (hc' : arc true ⊆ A.dom c' ∩ B.dom d')
    (v : Fin (A.rank c) → ℝ) (w : Fin (B.rank d) → ℝ)
    (hne : ((A.frame c' ⟨true, true⟩ (hc' (open_mem_arc _ _)).1).symm
          (A.frame c _ (hc (open_mem_arc _ _)).1 v),
        (B.frame d' ⟨true, true⟩ (hc' (open_mem_arc _ _)).2).symm
          (B.frame d _ (hc (open_mem_arc _ _)).2 w)) ≠
      ((A.frame c' ⟨true, false⟩ (hc' (open_mem_arc _ _)).1).symm
          (A.frame c _ (hc (open_mem_arc _ _)).1 v),
        (B.frame d' ⟨true, false⟩ (hc' (open_mem_arc _ _)).2).symm
          (B.frame d _ (hc (open_mem_arc _ _)).2 w)))
    (C : TenfoldWay.SuperAlgebra ℂ) [Module.Finite ℂ C.carrier] :
    IsEmpty (GradedAlgebraBundle.Iso (LinearAtlas.cliffordTwisting hA hB)
      (constBundle FourPointCircle C)) := by
  refine ⟨fun φ => hne (one_tmul_injective (injective_ι_complexClifford ?_))⟩
  have h := transition_eq_of_iso φ (c, d) (c', d') hc hc' (CliffordAlgebra.ι _ (1 ⊗ₜ (v, w)))
  exact (cliffordTwisting_transition_ι hA hB _ _ v w).symm.trans
    (h.trans (cliffordTwisting_transition_ι hA hB _ _ v w))

/-- For a holonomy that is not the identity the twistings `τ_V` and `-τ_V` are not trivial. -/
theorem isEmpty_iso_const {p n : ℕ} {σ : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ)}
    {ρ : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} (hσ : ∀ v, ∑ i, σ v i ^ 2 = ∑ i, v i ^ 2)
    (hρ : ∀ v, ∑ i, ρ v i ^ 2 = ∑ i, v i ^ 2) (hne : ∃ v w, σ v ≠ v ∨ ρ w ≠ w)
    (C : TenfoldWay.SuperAlgebra ℂ) [Module.Finite ℂ C.carrier] :
    IsEmpty (GradedAlgebraBundle.Iso
      (LinearAtlas.cliffordTwisting (isOrthogonal_atlas hσ) (isOrthogonal_atlas hρ))
      (constBundle FourPointCircle C)) := by
  obtain ⟨v, w, hvw⟩ := hne
  refine isEmpty_iso_of_transition_ne _ _ false true false true (fun x hx => ⟨hx, hx⟩)
    (fun x hx => ⟨hx, hx⟩) (σ v) (ρ w) (fun h => ?_) C
  have h' : (σ.symm (σ v), ρ.symm (ρ w)) = (σ v, ρ w) := h
  rw [Prod.mk.injEq, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h'
  rcases hvw with hv | hw
  exacts [hv h'.1.symm, hw h'.2.symm]

/-- The atlas is flat. -/
theorem isFlat_atlas {r : ℕ} (σ : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ)) : (atlas σ).IsFlat := by
  intro c c' v
  rcases eq_or_ne c c' with rfl | h
  · simp only [LinearEquiv.symm_apply_apply]
    exact IsLocallyConstant.const v
  · refine fun U => ⟨Subtype.val '' _, ?_, Set.preimage_image_eq _ Subtype.val_injective⟩
    rintro i j ⟨⟨x, hx, hx'⟩, -, rfl⟩
    exact absurd ((hx.resolve_left Bool.false_ne_true).symm.trans
      (hx'.resolve_left Bool.false_ne_true)) h

/-- A bundle glued by the doubling of a line is not Euclidean in these frames. -/
theorem not_isOrthogonal_atlas_double :
    ¬ (atlas (LinearEquiv.smulOfNeZero ℝ (Fin 1 → ℝ) 2 two_ne_zero)).IsOrthogonal := fun h => by
  have h1 := h true false ⟨true, true⟩ (open_mem_arc _ _) (open_mem_arc _ _)
    (fun _ => (1 : ℝ))
  change ∑ i : Fin 1, ((2 : ℝ) • fun _ : Fin 1 => (1 : ℝ)) i ^ 2 = ∑ i : Fin 1, (1 : ℝ) ^ 2 at h1
  norm_num at h1

/-- The twisting of the Möbius line bundle is not trivial, nor is the opposite one. -/
theorem isEmpty_iso_moebius (C : TenfoldWay.SuperAlgebra ℂ) [Module.Finite ℂ C.carrier] :
    IsEmpty (GradedAlgebraBundle.Iso
      (LinearAtlas.cliffordTwisting
        (isOrthogonal_atlas (σ := LinearEquiv.neg ℝ (M := Fin 1 → ℝ)) (by simp))
        (isOrthogonal_atlas (σ := LinearEquiv.refl ℝ (Fin 0 → ℝ)) fun _ => rfl))
      (constBundle FourPointCircle C)) :=
  isEmpty_iso_const (by simp) (fun _ => rfl) ⟨fun _ => 1, 0, Or.inl fun h => by
    have := congrFun h 0; simp at this; linarith⟩ C

end FourPointCircle

namespace MoebiusBundle

open scoped ComplexConjugate

/-- The line of the square roots of a point of the circle. -/
def line (z : Circle) : Submodule ℝ ℂ where
  carrier := {w | (z : ℂ) * conj w = w}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add, mul_add] at ha hb ⊢
    rw [ha, hb]
  zero_mem' := by simp
  smul_mem' r w hw := by
    simp only [Set.mem_ofPred_eq, Complex.real_smul, map_mul, Complex.conj_ofReal] at hw ⊢
    rw [← mul_assoc, mul_comm (z : ℂ), mul_assoc, hw]

/-- Two sections of the lines, without common zero. -/
def vec (b : Bool) (z : Circle) : ℂ := if b then 1 + z else Complex.I * (1 - z)

theorem vec_mem (b : Bool) (z : Circle) : vec b z ∈ line z := by
  have hz : (z : ℂ) * conj (z : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  change (z : ℂ) * conj (vec b z) = vec b z
  cases b
  · simp [vec]
    linear_combination Complex.I * hz
  · simp [vec]
    linear_combination hz

theorem conj_div_vec {z : Circle} {w : ℂ} (hw : w ∈ line z) (b : Bool) :
    conj (w / vec b z) = w / vec b z := by
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  conv_rhs => rw [← (show (z : ℂ) * conj w = w from hw), ← (vec_mem b z : (z : ℂ) * _ = _)]
  rw [map_div₀, mul_div_mul_left _ _ hz]

theorem re_smul_vec {z : Circle} {w : ℂ} (hw : w ∈ line z) {b : Bool} (hb : vec b z ≠ 0) :
    (w / vec b z).re • vec b z = w := by
  rw [Complex.real_smul, Complex.conj_eq_iff_re.1 (conj_div_vec hw b), div_mul_cancel₀ _ hb]

theorem continuous_vec (b : Bool) : Continuous (vec b) := by
  cases b
  · exact continuous_const.mul (continuous_const.sub continuous_subtype_val)
  · exact continuous_const.add continuous_subtype_val

/-- The frame by a section where it does not vanish. -/
def frame (b : Bool) (z : Circle) (hz : vec b z ≠ 0) : (Fin 1 → ℝ) ≃ₗ[ℝ] line z where
  toFun v := ⟨v 0 • vec b z, (line z).smul_mem _ (vec_mem b z)⟩
  map_add' v w := Subtype.ext (add_smul _ _ _)
  map_smul' r v := Subtype.ext (mul_smul _ _ _)
  invFun w _ := ((w : ℂ) / vec b z).re
  left_inv v := funext fun i => by
    simp [Complex.real_smul, hz, Subsingleton.elim i 0]
  right_inv w := Subtype.ext (re_smul_vec w.2 hz)

/-- The atlas of the Möbius bundle. -/
def atlas : LinearAtlas fun z : Circle => line z where
  Chart := Bool
  dom b := {z | vec b z ≠ 0}
  isOpen_dom b := isOpen_compl_singleton.preimage (continuous_vec b)
  exists_mem_dom z := by
    by_cases h : vec true z = 0
    · refine ⟨false, fun h' => ?_⟩
      simp only [vec, Bool.false_eq_true, if_false, if_true, mul_eq_zero, Complex.I_ne_zero,
        false_or] at h h'
      have : (2 : ℂ) = 0 := by linear_combination h + h'
      norm_num at this
    · exact ⟨true, h⟩
  rank _ := 1
  frame := frame
  continuous_transition c c' v := continuous_pi fun _ => Complex.continuous_re.comp
    (((continuous_const (y := v 0)).smul ((continuous_vec c).comp continuous_subtype_val)).div
      ((continuous_vec c').comp continuous_subtype_val) fun s => s.2.2)

/-- It is not trivial: no compatible atlas has a frame over the whole circle. -/
theorem dom_ne_univ (B : LinearAtlas fun z : Circle => line z) (hB : atlas.IsCompatible B)
    (c : B.Chart) : B.dom c ≠ Set.univ := by
  intro hc
  have hm : ∀ z, z ∈ B.dom c := fun z => hc ▸ Set.mem_univ z
  let v := (B.frame c 1 (hm 1)).symm ⟨vec true 1, vec_mem true 1⟩
  have hv : v ≠ 0 := fun h => by
    have h' := congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).1 h)
    norm_num [vec] at h'
  let f : Circle → ℂ := fun z => (B.frame c z (hm z) v : ℂ)
  have hf : Continuous f := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨b, hb⟩ := atlas.exists_mem_dom z
    refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
      ((atlas.isOpen_dom b).mem_nhds hb)
    have h := (continuous_apply (0 : Fin 1)).comp ((hB.2 c b v).comp
      (continuous_subtype_val.subtype_mk fun s : ↥(atlas.dom b) => ⟨hm s.1, s.2⟩))
    exact (h.smul ((continuous_vec b).comp continuous_subtype_val)).congr fun s =>
      re_smul_vec (B.frame c s.1 (hm s.1) v).2 s.2
  let g : ℝ → ℂ := fun t => f (Circle.exp t) * Complex.exp (-(t / 2 : ℂ) * Complex.I)
  have hreal : ∀ t, conj (g t) = g t := fun t => by
    have hL : (Circle.exp t : ℂ) * conj (f (Circle.exp t)) = f (Circle.exp t) :=
      (B.frame c _ (hm _) v).2
    simp only [g]
    conv_rhs => rw [← hL, Circle.coe_exp, mul_assoc, mul_comm (conj _), ← mul_assoc,
      ← Complex.exp_add, mul_comm]
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp [map_mul, map_neg, map_div₀, map_ofNat]
    ring
  have hg : Continuous fun t => (g t).re := by fun_prop
  have h2 : g (2 * Real.pi) = -g 0 := by
    have : Circle.exp (2 * Real.pi) = Circle.exp 0 := by rw [Circle.exp_two_pi, Circle.exp_zero]
    simp only [g, this]
    rw [show (-(((2 * Real.pi : ℝ) : ℂ) / 2) * Complex.I) = -(Real.pi * Complex.I) by
      push_cast; ring]
    simp [Complex.exp_neg]
  have hmem : (0 : ℝ) ∈ Set.uIcc (g 0).re (g (2 * Real.pi)).re := by
    rw [h2, Complex.neg_re, Set.mem_uIcc]
    rcases le_total 0 (g 0).re with h | h
    · exact Or.inr ⟨by linarith, h⟩
    · exact Or.inl ⟨h, by linarith⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hg.continuousOn hmem
  have h0 : g t = 0 := by rw [← Complex.conj_eq_iff_re.1 (hreal t)]; simp [show (g t).re = 0 from ht]
  have : B.frame c (Circle.exp t) (hm _) v = 0 :=
    Subtype.ext ((mul_eq_zero.1 h0).resolve_right (Complex.exp_ne_zero _))
  exact hv ((LinearEquiv.map_eq_zero_iff _).1 this)

end MoebiusBundle

/-- Frames of the trivial line bundle over the real line differing by a sign that jumps are in
no atlas. -/
theorem not_transition_sign (A : LinearAtlas fun _ : ℝ => ℝ) (c c' : A.Chart)
    (hc : ∀ s, s ∈ A.dom c) (hc' : ∀ s, s ∈ A.dom c') (v : Fin (A.rank c) → ℝ)
    (i : Fin (A.rank c')) :
    ¬∀ s, (A.frame c' s (hc' s)).symm (A.frame c s (hc s) v) i = if 0 < s then 1 else -1 := by
  intro h
  have hg : Continuous fun s : ℝ => (A.frame c' s (hc' s)).symm (A.frame c s (hc s) v) i :=
    (continuous_apply i).comp ((A.continuous_transition c c' v).comp
      (continuous_id.subtype_mk fun s => ⟨hc s, hc' s⟩))
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le_one' ℝ) hg.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ by rw [h, h]; norm_num)
  replace hs := (h s).symm.trans hs
  split_ifs at hs <;> norm_num at hs


end KTheory

end
