/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.KTheory.Basic
import Canon.KTheory.CliffordTwisting

/-!
# Virtual real vector bundles and their twistings

A virtual real vector bundle `V = V₊ - V₋` over a space has a twisting `τ_V = τ_{V₊} - τ_{V₋}` of
complex `K`-theory.  After Donovan and Karoubi this is a bundle of `ℤ/2`-graded complex algebras,
the complex Clifford algebras of the spaces `V₊ ⊕ V₋` with the inner product of `V₊` minus that of
`V₋`.  It is trivial when it is the bundle of the endomorphisms of a graded complex vector bundle.

## Main definitions

* `Bundle.VirtualBundle X`: the virtual real vector bundles over `X`.
* `Bundle.VirtualBundle.negate`, `Bundle.VirtualBundle.add`: the negative and the sum.
* `Bundle.VirtualBundle.DonovanKaroubi`: the twisting of a virtual bundle.
* `Bundle.VirtualBundle.TwistingTrivialization`, `Bundle.VirtualBundle.IsTwistingTrivial`: its
  trivialisations.
* `Bundle.VirtualBundle.KOrientation`: the orientations of a virtual bundle for `K`-theory.
-/

noncomputable section

namespace KTheory.LinearAtlas

variable {S : Type} [TopologicalSpace S] {P N : S → Type} [∀ s, AddCommGroup (P s)]
  [∀ s, Module ℝ (P s)] [∀ s, AddCommGroup (N s)] [∀ s, Module ℝ (N s)]

/-- A frame of `M` and a frame of `M'` as one of `M ⊕ M'`. -/
def sumFrame {r r' : ℕ} {M M' : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup M'] [Module ℝ M']
    (f : (Fin r → ℝ) ≃ₗ[ℝ] M) (g : (Fin r' → ℝ) ≃ₗ[ℝ] M') : (Fin (r + r') → ℝ) ≃ₗ[ℝ] M × M' :=
  ((LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)).trans (f.prodCongr g)

theorem sumFrame_apply {r r' : ℕ} {M M' : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup M']
    [Module ℝ M'] (f : (Fin r → ℝ) ≃ₗ[ℝ] M) (g : (Fin r' → ℝ) ≃ₗ[ℝ] M') (v : Fin (r + r') → ℝ) :
    sumFrame f g v = (f fun i => v (i.castAdd r'), g fun i => v (i.natAdd r)) :=
  rfl

theorem sumFrame_symm_apply {r r' : ℕ} {M M' : Type} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup M'] [Module ℝ M'] (f : (Fin r → ℝ) ≃ₗ[ℝ] M) (g : (Fin r' → ℝ) ≃ₗ[ℝ] M') (m : M)
    (m' : M') : (sumFrame f g).symm (m, m') = Fin.append (f.symm m) (g.symm m') := by
  rw [LinearEquiv.symm_apply_eq, sumFrame_apply]
  simp

theorem sum_sq_sumFrame_symm {r r' q q' : ℕ} {M M' : Type} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup M'] [Module ℝ M'] (f : (Fin r → ℝ) ≃ₗ[ℝ] M) (g : (Fin r' → ℝ) ≃ₗ[ℝ] M')
    (h : (Fin q → ℝ) ≃ₗ[ℝ] M) (k : (Fin q' → ℝ) ≃ₗ[ℝ] M') (v : Fin (r + r') → ℝ) :
    ∑ i, (sumFrame h k).symm (sumFrame f g v) i ^ 2 =
      ∑ i, h.symm (f fun i => v (i.castAdd r')) i ^ 2 +
        ∑ i, k.symm (g fun i => v (i.natAdd r)) i ^ 2 := by
  simp only [sumFrame_apply, sumFrame_symm_apply, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right]

/-- The atlas of the Whitney sum `P ⊕ N`: its frames are the pairs of frames of `P` and `N`. -/
def sum (A : LinearAtlas P) (B : LinearAtlas N) : LinearAtlas fun s => P s × N s where
  Chart := A.Chart × B.Chart
  dom c := A.dom c.1 ∩ B.dom c.2
  isOpen_dom c := (A.isOpen_dom c.1).inter (B.isOpen_dom c.2)
  exists_mem_dom s :=
    let ⟨c, hc⟩ := A.exists_mem_dom s
    let ⟨d, hd⟩ := B.exists_mem_dom s
    ⟨(c, d), hc, hd⟩
  rank c := A.rank c.1 + B.rank c.2
  frame c s hs := sumFrame (A.frame c.1 s hs.1) (B.frame c.2 s hs.2)
  continuous_transition c c' v := by
    have h₁ := (A.continuous_transition c.1 c'.1 fun i => v (i.castAdd _)).comp
      (continuous_subtype_val.subtype_mk fun s : ↥((A.dom c.1 ∩ B.dom c.2) ∩
        (A.dom c'.1 ∩ B.dom c'.2)) => ⟨s.2.1.1, s.2.2.1⟩)
    have h₂ := (B.continuous_transition c.2 c'.2 fun i => v (i.natAdd _)).comp
      (continuous_subtype_val.subtype_mk fun s : ↥((A.dom c.1 ∩ B.dom c.2) ∩
        (A.dom c'.1 ∩ B.dom c'.2)) => ⟨s.2.1.2, s.2.2.2⟩)
    refine continuous_pi fun i => i.addCases (fun i => ?_) fun i => ?_
    · exact ((continuous_apply i).comp h₁).congr fun s => by
        simp [sumFrame_apply, sumFrame_symm_apply]
    · exact ((continuous_apply i).comp h₂).congr fun s => by
        simp [sumFrame_apply, sumFrame_symm_apply]

/-- The Whitney sum of orthonormal frames is orthonormal: the two summands are orthogonal. -/
theorem IsOrthogonal.sum {A : LinearAtlas P} {B : LinearAtlas N} (hA : A.IsOrthogonal)
    (hB : B.IsOrthogonal) : (A.sum B).IsOrthogonal := fun c c' s hs hs' v =>
  (sum_sq_sumFrame_symm _ _ _ _ v).trans ((congrArg₂ _ (hA c.1 c'.1 s hs.1 hs'.1 _)
    (hB c.2 c'.2 s hs.2 hs'.2 _)).trans
      (Fin.sum_univ_add fun i : Fin (A.rank c.1 + B.rank c.2) => v i ^ 2).symm)

/-- The atlas of the trivial bundle `S × ℝʳ`, with the standard frame. -/
def trivial (S : Type) [TopologicalSpace S] (r : ℕ) : LinearAtlas fun _ : S => Fin r → ℝ where
  Chart := Unit
  dom _ := Set.univ
  isOpen_dom _ := isOpen_univ
  exists_mem_dom _ := ⟨(), Set.mem_univ _⟩
  rank _ := r
  frame _ _ _ := LinearEquiv.refl ℝ _
  continuous_transition _ _ _ := continuous_const

end KTheory.LinearAtlas

open KTheory

namespace Bundle

/-- A **virtual real vector bundle** `V₊ - V₋` over `X`: the formal difference of two real vector
bundles.  Each of them is given by its fibres and an atlas of local frames, so that its rank is
locally constant.

See more: fht-consistent-orientation-moduli p.9
See more: fht-consistent-orientation-moduli p.8
See more: fht-consistent-orientation-moduli p.9
Convention: a formal difference is the pair `(V₊, V₋)`; pairs that present the same class of `KO(X)` are not identified. -/
structure VirtualBundle (X : Type) [TopologicalSpace X] where
  /-- The fibres of `V₊`. -/
  plus : X → Type
  /-- The fibres of `V₋`. -/
  minus : X → Type
  [addCommGroupPlus : ∀ x, AddCommGroup (plus x)]
  [modulePlus : ∀ x, Module ℝ (plus x)]
  [addCommGroupMinus : ∀ x, AddCommGroup (minus x)]
  [moduleMinus : ∀ x, Module ℝ (minus x)]
  /-- The local frames of `V₊`. -/
  plusAtlas : LinearAtlas plus
  /-- The local frames of `V₋`. -/
  minusAtlas : LinearAtlas minus

namespace VirtualBundle

variable {X : Type} [TopologicalSpace X]

instance (V : VirtualBundle X) (x : X) : AddCommGroup (V.plus x) := V.addCommGroupPlus x

instance (V : VirtualBundle X) (x : X) : Module ℝ (V.plus x) := V.modulePlus x

instance (V : VirtualBundle X) (x : X) : AddCommGroup (V.minus x) := V.addCommGroupMinus x

instance (V : VirtualBundle X) (x : X) : Module ℝ (V.minus x) := V.moduleMinus x

/-- The **negative** `-V = V₋ - V₊` of a virtual bundle `V = V₊ - V₋`.

See more: fht-consistent-orientation-moduli p.9
See more: fht-consistent-orientation-moduli p.8
See more: fht-consistent-orientation-moduli p.9 -/
def negate (V : VirtualBundle X) : VirtualBundle X where
  plus := V.minus
  minus := V.plus
  plusAtlas := V.minusAtlas
  minusAtlas := V.plusAtlas

/-- The **sum** `V + W = (V₊ ⊕ W₊) - (V₋ ⊕ W₋)` of two virtual bundles.

See more: fht-consistent-orientation-moduli p.9
See more: fht-consistent-orientation-moduli p.8
See more: fht-consistent-orientation-moduli p.8 -/
def add (V W : VirtualBundle X) : VirtualBundle X where
  plus x := V.plus x × W.plus x
  minus x := V.minus x × W.minus x
  plusAtlas := V.plusAtlas.sum W.plusAtlas
  minusAtlas := V.minusAtlas.sum W.minusAtlas

/-- The trivial virtual bundle `ℝᵖ - ℝⁿ` over `X`. -/
def trivial (X : Type) [TopologicalSpace X] (p n : ℕ) : VirtualBundle X where
  plus _ := Fin p → ℝ
  minus _ := Fin n → ℝ
  plusAtlas := .trivial X p
  minusAtlas := .trivial X n

/-- The frames of `V₊` and of `V₋` are orthonormal for inner products on the two bundles. -/
def IsEuclidean (V : VirtualBundle X) : Prop :=
  V.plusAtlas.IsOrthogonal ∧ V.minusAtlas.IsOrthogonal

theorem IsEuclidean.plus {V : VirtualBundle X} (hV : V.IsEuclidean) : V.plusAtlas.IsOrthogonal :=
  hV.1

theorem IsEuclidean.minus {V : VirtualBundle X} (hV : V.IsEuclidean) :
    V.minusAtlas.IsOrthogonal :=
  hV.2

theorem IsEuclidean.negate {V : VirtualBundle X} (hV : V.IsEuclidean) : V.negate.IsEuclidean :=
  ⟨hV.minus, hV.plus⟩

theorem IsEuclidean.add {V W : VirtualBundle X} (hV : V.IsEuclidean) (hW : W.IsEuclidean) :
    (V.add W).IsEuclidean :=
  ⟨hV.plus.sum hW.plus, hV.minus.sum hW.minus⟩

theorem isEuclidean_trivial (p n : ℕ) : (trivial X p n).IsEuclidean :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

variable (V : VirtualBundle X) (hV : V.IsEuclidean)

/-- The **twisting** `τ_V = τ_{V₊} - τ_{V₋}` of complex `K`-theory given by a virtual bundle `V`,
after Donovan and Karoubi: the bundle of `ℤ/2`-graded complex Clifford algebras of the spaces
`V₊ ⊕ V₋`, with the inner product of `V₊` minus that of `V₋`.

See more: fht-consistent-orientation-moduli p.9
See more: fht-consistent-orientation-moduli p.8
See more: fht-consistent-orientation-moduli p.9
Convention: the two bundles carry inner products, without which there is no Clifford algebra; their atlases consist of orthonormal frames. -/
def DonovanKaroubi : GradedAlgebraBundle X :=
  LinearAtlas.cliffordTwisting hV.plus hV.minus

/-- A **trivialisation** of the twisting `τ_V`: a `ℤ/2`-graded complex vector bundle `W` and an
isomorphism of bundles of graded algebras of `τ_V` with `End(W)`.

See more: fht-consistent-orientation-moduli p.9
See more: fht-consistent-orientation-moduli p.8
See more: fht-consistent-orientation-moduli p.8
Convention: the grading of `W` is given by its grade involution, `1` on the even vectors and `-1` on the odd ones. -/
structure TwistingTrivialization where
  /-- The vector bundle `W`. -/
  bundle : ComplexVectorBundle X
  /-- The grade involution of `W`. -/
  grade : ∀ x, bundle.E x →ₗ[ℂ] bundle.E x
  grade_grade : ∀ x w, grade x (grade x w) = w
  continuous_grade : Continuous fun p : TotalSpace ℂ bundle.E =>
    (⟨p.proj, grade p.proj p.snd⟩ : TotalSpace ℂ bundle.E)
  /-- The isomorphism of the algebra over `x` with `End(W_x)`. -/
  fiberIso : ∀ x, ((V.DonovanKaroubi hV).fiber x).carrier ≃ₐ[ℂ] Module.End ℂ (bundle.E x)
  /-- The isomorphism is graded: even elements commute with the grade involution, odd elements
  anticommute with it. -/
  grade_fiberIso : ∀ x (i : ZMod 2), ∀ a ∈ ((V.DonovanKaroubi hV).fiber x).grading i, ∀ w,
    grade x (fiberIso x a w) = (-1 : ℂ) ^ i.val • fiberIso x a (grade x w)
  /-- The isomorphism is continuous in the trivialisations of `τ_V`. -/
  continuous_fiberIso : ∀ c (a : ((V.DonovanKaroubi hV).model c).carrier),
    Continuous fun p : {p : TotalSpace ℂ bundle.E // p.proj ∈ (V.DonovanKaroubi hV).dom c} =>
      (⟨p.1.proj, fiberIso p.1.proj (((V.DonovanKaroubi hV).triv c p.1.proj p.2).symm a) p.1.snd⟩ :
        TotalSpace ℂ bundle.E)

/-- The twisting `τ_V` is **trivial**: it is `End(W)` for a graded complex vector bundle `W`.

See more: fht-consistent-orientation-moduli p.9
See more: fht-consistent-orientation-moduli p.8
See more: fht-consistent-orientation-moduli p.8 -/
def IsTwistingTrivial : Prop :=
  Nonempty (V.TwistingTrivialization hV)

/-- A **`K`-theory orientation** of a virtual bundle `V = V₊ - V₋` of ranks `p` and `n`: an
isomorphism of the twisting of its rank with `τ_V`, given as a trivialisation of the twisting of the
reduced bundle `V - (ℝᵖ - ℝⁿ)`.

See more: fht-consistent-orientation-moduli p.9
See more: fht-consistent-orientation-moduli p.8
See more: fht-consistent-orientation-moduli p.9 -/
structure KOrientation (p n : ℕ) extends
    (V.add (trivial X p n).negate).TwistingTrivialization
      (hV.add (isEuclidean_trivial p n).negate) where
  finrank_plus : ∀ x, Module.finrank ℝ (V.plus x) = p
  finrank_minus : ∀ x, Module.finrank ℝ (V.minus x) = n

end VirtualBundle

end Bundle

end
