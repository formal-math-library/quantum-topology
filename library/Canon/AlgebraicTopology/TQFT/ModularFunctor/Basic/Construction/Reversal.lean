import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Homotopy.Basic


noncomputable section
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

namespace Reversal

def swpFun (x : stdPLTriangle) : stdPLTriangle :=
  ⟨(x : Fin (2 + 1) → ℝ) ∘ Equiv.swap 0 1, fun i => x.2.1 _, by
    rw [← x.2.2]; exact Equiv.sum_comp (Equiv.swap 0 1) (x : Fin (2 + 1) → ℝ)⟩

lemma swpFun_swpFun (x : stdPLTriangle) : swpFun (swpFun x) = x := by
  apply Subtype.ext; funext i
  show (x : Fin (2 + 1) → ℝ) (Equiv.swap 0 1 (Equiv.swap 0 1 i)) = (x : Fin (2 + 1) → ℝ) i
  rw [Equiv.swap_apply_self]

lemma continuous_swpFun : Continuous swpFun :=
  continuous_induced_rng.2 (by
    exact continuous_pi fun i => (continuous_apply (Equiv.swap 0 1 i)).comp continuous_subtype_val)

def swp : stdPLTriangle ≃ₜ stdPLTriangle where
  toFun := swpFun
  invFun := swpFun
  left_inv := swpFun_swpFun
  right_inv := swpFun_swpFun
  continuous_toFun := continuous_swpFun
  continuous_invFun := continuous_swpFun

abbrev swpC : C(stdPLTriangle, stdPLTriangle) := ⟨swp, swp.continuous⟩

lemma sum_swp {N : ℕ} (x : stdPLTriangle) (v : Fin (2 + 1) → EuclideanSpace ℝ (Fin N)) :
    ∑ i, (swp x : Fin (2 + 1) → ℝ) i • v i =
      ∑ i, (x : Fin (2 + 1) → ℝ) i • (v ∘ Equiv.swap 0 1) i := by
  have h := Equiv.sum_comp (Equiv.swap (0 : Fin (2 + 1)) 1)
    (fun i => (x : Fin (2 + 1) → ℝ) i • v (Equiv.swap 0 1 i))
  simp only [Equiv.swap_apply_self] at h
  exact h

lemma toFun_swap {E : Type} [AddCommGroup E] [Module ℝ E] {_ : DecidableEq E}
    {K : Geometry.SimplicialComplex ℝ E}
    (ω : K.Orientation 2) (v : Fin (2 + 1) → E) :
    ω.toFun (v ∘ Equiv.swap 0 1) = -ω.toFun v := by
  rw [ω.toFun_comp_perm, Equiv.Perm.sign_swap (by decide)]
  simp

lemma pos_of_rev {Y : ExtendedSurface} {c : C(stdPLTriangle, Y.carrier)}
    (h : Y.reverse.IsPositiveChart c) : Y.IsPositiveChart (c.comp swpC) := by
  obtain ⟨v, hv, hc⟩ := h
  refine ⟨v ∘ Equiv.swap 0 1, ?_, fun x => ?_⟩
  · have h1 : Y.orientation.toFun (v ∘ Equiv.swap 0 1) = -Y.orientation.toFun v :=
      toFun_swap Y.orientation v
    exact h1.trans hv
  · exact (hc (swp x)).trans (sum_swp x v)

lemma rev_of_pos {Y : ExtendedSurface} {c : C(stdPLTriangle, Y.carrier)}
    (h : Y.IsPositiveChart c) : Y.reverse.IsPositiveChart (c.comp swpC) := by
  obtain ⟨v, hv, hc⟩ := h
  refine ⟨v ∘ Equiv.swap 0 1, ?_, fun x => ?_⟩
  · have h1 : -Y.orientation.toFun (v ∘ Equiv.swap 0 1) = - -Y.orientation.toFun v :=
      congrArg Neg.neg (toFun_swap Y.orientation v)
    exact h1.trans ((neg_neg _).trans hv)
  · exact (hc (swp x)).trans (sum_swp x v)

lemma sub_of_rev {Y : ExtendedSurface} {c : C(stdPLTriangle, Y.carrier)}
    (h : Y.reverse.IsPositiveSubchart c) : Y.IsPositiveSubchart (c.comp swpC) := by
  obtain ⟨c₀, hc₀, p, s, hs, hs1, hc⟩ := h
  refine ⟨c₀.comp swpC, pos_of_rev hc₀, swp p, s, hs, hs1, fun x y hy => ?_⟩
  refine hc (swp x) (swp y) ?_
  funext i
  have := congrFun hy (Equiv.swap 0 1 i)
  show (y : Fin (2 + 1) → ℝ) (Equiv.swap 0 1 i) =
    (1 - s) • (p : Fin (2 + 1) → ℝ) i + s • (x : Fin (2 + 1) → ℝ) (Equiv.swap 0 1 i)
  rw [this]
  show (1 - s) • (p : Fin (2 + 1) → ℝ) (Equiv.swap 0 1 (Equiv.swap 0 1 i)) + _ = _
  rw [Equiv.swap_apply_self]; rfl

lemma iso_swp {X : Type} [TopologicalSpace X] {a b : C(stdPLTriangle, X)}
    (h : IsotopicThroughEmbeddings a b) :
    IsotopicThroughEmbeddings (a.comp swpC) (b.comp swpC) := by
  obtain ⟨H, hH, h0, h1⟩ := h
  exact ⟨H.comp ((ContinuousMap.id _).prodMap swpC), fun t => (hH t).comp swp.isEmbedding,
    fun x => h0 _, fun x => h1 _⟩

lemma chain_swp {X : Type} [TopologicalSpace X] {a b : C(stdPLTriangle, X)}
    (h : Relation.ReflTransGen IsotopicThroughEmbeddings a b) :
    Relation.ReflTransGen IsotopicThroughEmbeddings (a.comp swpC) (b.comp swpC) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (iso_swp hbc)

lemma chain_back {X : Type} [TopologicalSpace X] {a b a' : C(stdPLTriangle, X)}
    (h : Relation.ReflTransGen IsotopicThroughEmbeddings a b) (ha : ∀ x, a (swp x) = a' x) :
    Relation.ReflTransGen IsotopicThroughEmbeddings a' (b.comp swpC) := by
  have := chain_swp h
  rwa [show a.comp swpC = a' from ContinuousMap.ext ha] at this

lemma op_rev {A B : ExtendedSurface} {f : C(A.carrier, B.carrier)}
    (h : IsOrientationPreserving A B f) : IsOrientationPreserving A.reverse B.reverse f := by
  intro c hc
  obtain ⟨c', hc', hch⟩ := h (c.comp swpC) (pos_of_rev hc)
  exact ⟨c'.comp swpC, rev_of_pos hc',
    chain_back hch fun x => congrArg f (congrArg c (swpFun_swpFun x))⟩

def revRevHomeo (Y : ExtendedSurface) : Homeo Y.reverse.reverse Y where
  toHomeomorph := Homeomorph.refl _
  map_param i := ⟨i, fun t => by
    show Y.param i (stdPLCircle.reflect (stdPLCircle.reflect t)) = _
    rw [stdPLCircle.reflect_reflect]⟩
  isOrientationPreserving := by
    intro c ⟨v, hv, hc⟩
    refine ⟨c, ⟨v, ?_, hc⟩, .refl⟩
    have hv' : -(-Y.orientation.toFun v) = 1 := hv
    rwa [neg_neg] at hv'
  map_form x y := by
    change Y.form (realH1MapHomeomorph (Homeomorph.refl Y.carrier) x)
      (realH1MapHomeomorph (Homeomorph.refl Y.carrier) y) = -(-Y.form) x y
    rw [realH1MapHomeomorph_refl]; exact (neg_neg (Y.form x y)).symm

def revHomeoOf {Y₁ Y₂ : ExtendedSurface} (h : Homeo Y₁ Y₂) : Homeo Y₁.reverse Y₂.reverse where
  toHomeomorph := h.toHomeomorph
  map_param i := ⟨(h.map_param i).choose, fun t => (h.map_param i).choose_spec _⟩
  isOrientationPreserving := op_rev h.isOrientationPreserving
  map_form x y := by
    exact congrArg Neg.neg (h.map_form x y)

variable {L : Type} [ModularFunctor.LabelSet L]

def revRevHom (Y : LabeledExtendedSurface L) : Y.reverse.reverse.Hom Y where
  toExtendedMorphism := ⟨Quot.mk _ (revRevHomeo _), 0⟩
  exists_preservesLabels := ⟨_, rfl, fun i => ⟨i, fun t => by
    show Y.toExtendedSurface.param i (stdPLCircle.reflect (stdPLCircle.reflect t)) = _
    rw [stdPLCircle.reflect_reflect], (dual_dual _).symm⟩⟩

def revHom {Y₁ Y₂ : LabeledExtendedSurface L} (f : Y₁.Hom Y₂) : Y₁.reverse.Hom Y₂.reverse where
  toExtendedMorphism :=
    ⟨Quot.mk _ (revHomeoOf f.exists_preservesLabels.choose), -f.toExtendedMorphism.framing⟩
  exists_preservesLabels := ⟨_, rfl, fun i => by
    obtain ⟨j, hj, hl⟩ := f.exists_preservesLabels.choose_spec.2 i
    exact ⟨j, fun t => hj _, congrArg dual hl⟩⟩

theorem reverse_reverse (Y : ExtendedSurface) :
    ∃ h : Homeo Y.reverse.reverse Y, ∀ z, h.toHomeomorph z = z :=
  ⟨revRevHomeo Y, fun _ => rfl⟩

theorem homeo_reverse (Y₁ Y₂ : ExtendedSurface) (h : Homeo Y₁ Y₂) :
    ∃ h' : Homeo Y₁.reverse Y₂.reverse, ∀ z, h'.toHomeomorph z = h.toHomeomorph z :=
  ⟨revHomeoOf h, fun _ => rfl⟩

theorem isGluingVia_reverse (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (Z : ExtendedSurface) (e : Z.carrier ≃ₜ Y.GluedSpace τ) (hZ : Y.IsGluingVia τ Z e) :
    Y.reverse.IsGluingVia τ Z.reverse (e.trans (Y.gluedSpaceReverse τ)) := by
  obtain ⟨hinv, hlag, hform, hchart, hbd⟩ := hZ
  have hq : ∀ x, realH1MapHomeomorph (e.trans (Y.gluedSpaceReverse τ)).symm
      (realH1Map (Y.reverse.gluingMap τ) x) =
        realH1MapHomeomorph e.symm (realH1Map (Y.gluingMap τ) x) := by
    intro x
    have hc : (⟨(e.trans (Y.gluedSpaceReverse τ)).symm,
        (e.trans (Y.gluedSpaceReverse τ)).symm.continuous⟩ :
        C(Y.reverse.GluedSpace τ, Z.carrier)).comp (Y.reverse.gluingMap τ) =
          (⟨e.symm, e.symm.continuous⟩ : C(Y.GluedSpace τ, Z.carrier)).comp (Y.gluingMap τ) :=
      ContinuousMap.ext fun _ => rfl
    exact LinearMap.congr_fun ((realH1Map_comp _ _).symm.trans
      ((congrArg realH1Map hc).trans (realH1Map_comp _ _))) x
  refine ⟨hinv, ?_, fun x y => ?_, fun c hc hinj => ?_, fun j => ?_⟩
  · show Z.lagrangian.map (realH1MapHomeomorph (e.trans (Y.gluedSpaceReverse τ))) =
      Y.lagrangian.map (realH1Map (Y.reverse.gluingMap τ))
    rw [realH1MapHomeomorph_trans, Submodule.map_comp, hlag, gluingLagrangian,
      ← Submodule.map_comp, ← realH1Map_comp]
    rfl
  · exact (congrArg₂ (fun a b => -Z.form a b) (hq x) (hq y)).trans
      (congrArg Neg.neg (hform x y))
  · have hinj' : Function.Injective
        (fun x => e.symm (Y.gluingMap τ ((c.comp swpC) x))) := hinj.comp swp.injective
    obtain ⟨c', hc', hch⟩ := hchart _ (sub_of_rev hc) hinj'
    exact ⟨c'.comp swpC, rev_of_pos hc', chain_back hch fun x =>
      congrArg (fun z => e.symm (Y.gluingMap τ (c z))) (swpFun_swpFun x)⟩
  · obtain ⟨i, hi, ht⟩ := hbd j
    exact ⟨i, hi, fun t => by
      show Y.gluedSpaceReverse τ (e (Z.param j (stdPLCircle.reflect t))) = _
      rw [ht]; rfl⟩

theorem isDisjointUnionVia_reverse (L : Type) [ModularFunctor.LabelSet L]
    (Y₁ Y₂ Z : LabeledExtendedSurface L)
    (e : Z.toExtendedSurface.carrier ≃ₜ
      Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier)
    (hZ : Y₁.IsDisjointUnionVia Y₂ Z e) : Y₁.reverse.IsDisjointUnionVia Y₂.reverse Z.reverse e := by
  obtain ⟨⟨hlag, hf1, hf2, hf12, ho1, ho2, hbd, hb1, hb2⟩, hl1, hl2⟩ := hZ
  refine ⟨⟨hlag, fun x y => ?_, fun x y => ?_, fun x y => ?_, op_rev ho1, op_rev ho2,
    fun j => ?_, fun i => ?_, fun i => ?_⟩, fun j i h => ?_, fun j i h => ?_⟩
  · exact congrArg Neg.neg (hf1 x y)
  · exact congrArg Neg.neg (hf2 x y)
  · exact (congrArg Neg.neg (hf12 x y)).trans neg_zero
  · rcases hbd j with ⟨i, h⟩ | ⟨i, h⟩
    · exact .inl ⟨i, fun t => h _⟩
    · exact .inr ⟨i, fun t => h _⟩
  · obtain ⟨j, h⟩ := hb1 i; exact ⟨j, fun t => h _⟩
  · obtain ⟨j, h⟩ := hb2 i; exact ⟨j, fun t => h _⟩
  · show dual (Z.label j) = dual (Y₁.label i)
    refine congrArg dual (hl1 j i fun t => ?_)
    have := h (stdPLCircle.reflect t)
    change e (Z.toExtendedSurface.param j (stdPLCircle.reflect (stdPLCircle.reflect t))) =
      .inl (Y₁.toExtendedSurface.param i (stdPLCircle.reflect (stdPLCircle.reflect t))) at this
    rwa [stdPLCircle.reflect_reflect] at this
  · show dual (Z.label j) = dual (Y₂.label i)
    refine congrArg dual (hl2 j i fun t => ?_)
    have := h (stdPLCircle.reflect t)
    change e (Z.toExtendedSurface.param j (stdPLCircle.reflect (stdPLCircle.reflect t))) =
      .inr (Y₂.toExtendedSurface.param i (stdPLCircle.reflect (stdPLCircle.reflect t))) at this
    rwa [stdPLCircle.reflect_reflect] at this

end Reversal


namespace Symmetry

open Topology

section ModelFree

variable {X X₁ X₂ : Type} [TopologicalSpace X] [TopologicalSpace X₁] [TopologicalSpace X₂]

lemma swap_apply (e : X ≃ₜ X₁ ⊕ X₂) (z : X) :
    (e.trans (Homeomorph.sumComm X₁ X₂)) z = (e z).swap := rfl

lemma h1_sumComm_inl :
    realH1MapHomeomorph (Homeomorph.sumComm X₁ X₂) ∘ₗ realH1Map ⟨Sum.inl, continuous_inl⟩ =
      realH1Map ⟨Sum.inr, continuous_inr⟩ := by
  rw [← realH1Map_comp]; rfl

lemma h1_sumComm_inr :
    realH1MapHomeomorph (Homeomorph.sumComm X₁ X₂) ∘ₗ realH1Map ⟨Sum.inr, continuous_inr⟩ =
      realH1Map ⟨Sum.inl, continuous_inl⟩ := by
  rw [← realH1Map_comp]; rfl

lemma h1_symm_inl (e : X ≃ₜ X₁ ⊕ X₂) (x : realH1 X₂) :
    realH1MapHomeomorph (e.trans (Homeomorph.sumComm X₁ X₂)).symm
        (realH1Map ⟨Sum.inl, continuous_inl⟩ x) =
      realH1MapHomeomorph e.symm (realH1Map ⟨Sum.inr, continuous_inr⟩ x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (realH1MapHomeomorph e.symm),
    ← realH1Map_comp, ← realH1Map_comp]
  rfl

lemma h1_symm_inr (e : X ≃ₜ X₁ ⊕ X₂) (x : realH1 X₁) :
    realH1MapHomeomorph (e.trans (Homeomorph.sumComm X₁ X₂)).symm
        (realH1Map ⟨Sum.inr, continuous_inr⟩ x) =
      realH1MapHomeomorph e.symm (realH1Map ⟨Sum.inl, continuous_inl⟩ x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (realH1MapHomeomorph e.symm),
    ← realH1Map_comp, ← realH1Map_comp]
  rfl

lemma disjointUnionLagrangian_swap (Y₁ Y₂ : ExtendedSurface) :
    (disjointUnionLagrangian Y₁ Y₂).map (realH1MapHomeomorph (Homeomorph.sumComm _ _)) =
      disjointUnionLagrangian Y₂ Y₁ := by
  rw [disjointUnionLagrangian, disjointUnionLagrangian, Submodule.map_sup, ← Submodule.map_comp,
    ← Submodule.map_comp, h1_sumComm_inl, h1_sumComm_inr, sup_comm]

theorem isDisjointUnionVia_symm (L : Type) [ModularFunctor.LabelSet L]
    (Y₁ Y₂ Z : LabeledExtendedSurface L)
    (e : Z.toExtendedSurface.carrier ≃ₜ
      Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier) :
    Y₁.IsDisjointUnionVia Y₂ Z e →
      Y₂.IsDisjointUnionVia Y₁ Z (e.trans (Homeomorph.sumComm _ _)) := by
  rintro ⟨⟨hL, hf₁, hf₂, hf₁₂, ho₁, ho₂, hb, hb₁, hb₂⟩, hl₁, hl₂⟩
  refine ⟨⟨?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, ho₂, ho₁, fun j => ?_,
    fun i => ?_, fun i => ?_⟩, fun j i h => ?_, fun j i h => ?_⟩
  · rw [realH1MapHomeomorph_trans, Submodule.map_comp, hL, disjointUnionLagrangian_swap]
  · rw [h1_symm_inl, h1_symm_inl]; exact hf₂ x y
  · rw [h1_symm_inr, h1_symm_inr]; exact hf₁ x y
  · rw [h1_symm_inl, h1_symm_inr,
      ← LinearMap.BilinForm.IsAlt.neg_eq Z.toExtendedSurface.form_isAlt, hf₁₂ y x, neg_zero]
  · rcases hb j with ⟨i, h⟩ | ⟨i, h⟩
    · exact Or.inr ⟨i, fun t => by rw [swap_apply, h t]; rfl⟩
    · exact Or.inl ⟨i, fun t => by rw [swap_apply, h t]; rfl⟩
  · obtain ⟨j, h⟩ := hb₂ i
    exact ⟨j, fun t => by rw [swap_apply, h t]; rfl⟩
  · obtain ⟨j, h⟩ := hb₁ i
    exact ⟨j, fun t => by rw [swap_apply, h t]; rfl⟩
  · exact hl₂ j i fun t => by simpa [swap_apply] using congrArg Sum.swap (h t)
  · exact hl₁ j i fun t => by simpa [swap_apply] using congrArg Sum.swap (h t)

end ModelFree

end Symmetry

end DijkgraafWitten
