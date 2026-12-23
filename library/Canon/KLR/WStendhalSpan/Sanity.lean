import Canon.KLR.WStendhalSpan
import Canon.KLR.WStendhalSpan.FreeModule.Sanity
import Canon.Lemmas.KLR.WStendhalExamples
import Canon.Lemmas.QuantumGroup.RealizationStandard
import Canon.QuantumGroup.InvariantForm.Sanity
import Mathlib.Tactic.FinCases

/-!
# Tests for the span of `w`-Stendhal diagrams and their degree

A Stendhal diagram with one dot or crossing is put on the top of a diagram or attached at its
bottom, and gives zero when the triples at the join differ; for `w = 1` the bimodule is the
algebra `T̃̃` itself. A red crossing has degree `-⟨λ, λ'⟩`; below it a red strand keeps the label
it has at the top; on the pieces of Stendhal diagrams the degree is that of the algebra. The
weights of the red strands exist. For an invertible Cartan matrix they are determined by their
values on the coroots, and every degree times the determinant is an integer; for `A₁` a crossing
of two fundamental weights has degree `-1/2`. For affine `A₁⁽¹⁾`, whose Cartan matrix is singular,
every complex number is the degree of a crossing.
-/

namespace KLR.WStendhalSpanSanity

open KLRAlgebra (lo hi)
open scoped TensorProduct
open WStendhalDiagram WStendhalModule WStendhalExamples
open StendhalAlgebra (Gen genBottom genTop genDegree idemF dotF)
open FurtherTheory.WStendhalModuleSanity (gen_smul_of gen_smul_of_ne op_gen_smul_of op_gen_smul_of_ne
  smul_op_smul unit smul_unit_bijective op_smul_unit)

universe u v

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} {lam : Fin l → I → ℕ}
  {w : Equiv.Perm (Fin l)} {ν : Multiset I}

/-! ### The actions -/

variable (k lam) in
/-- A generating Stendhal diagram, with at most one dot or crossing, in the algebra `T̃̃`. -/
noncomputable def gen (g : Gen lam ν) : StendhalDiagramAlgebra.Block k lam ν :=
  StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g)

variable (k) in
/-- A stack of pieces as an element of the bimodule. -/
noncomputable def diagram {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (D : List (Piece lam ν)) (h : IsStack D (s.relabel lam) t ∧ IsReducedFor w D) :
    WStendhalModule.bimodule k lam w ν :=
  of (k := k) ⟨s, t, WStendhalDiagram.mk D h.1 h.2⟩

/-- No diagram is zero. -/
theorem diagram_ne_zero [Nontrivial k] {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν}
    {t : StendhalTriple lam ν} (D : List (Piece lam ν))
    (h : IsStack D (s.relabel lam) t ∧ IsReducedFor w D) : diagram k D h ≠ 0 :=
  fun e => one_ne_zero (α := k) (Finsupp.single_eq_zero.1 e)

/-- A generating diagram acts from the left by being put on the top of a diagram that ends where
it begins, and another one from the right by being attached at the bottom. -/
theorem gen_smul_gen (g : Gen lam ν) (g' : Gen (lam ∘ ⇑w⁻¹) ν) (D : List (Piece lam ν))
    (h : IsStack D ((genTop g').relabel lam) (genBottom g) ∧ IsReducedFor w D)
    (h' : IsStack ((genPieces lam g).map Sum.inl ++ (D ++ (genPieces lam g').map Sum.inl))
        ((genBottom g').relabel lam) (genTop g) ∧
      IsReducedFor w ((genPieces lam g).map Sum.inl ++ (D ++ (genPieces lam g').map Sum.inl))) :
    (gen k lam g ⊗ₜ[k] MulOpposite.op (gen k (lam ∘ ⇑w⁻¹) g')) • diagram k D h = diagram k _ h' :=
  (congrArg (gen k lam g • ·) (op_gen_smul_of g' h.1 h.2)).trans (gen_smul_of g _ _)

/-- The result is zero when the diagrams do not match at the top. -/
theorem gen_smul_eq_zero {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (g : Gen lam ν) (b : StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)
    (D : List (Piece lam ν)) (h : IsStack D (s.relabel lam) t ∧ IsReducedFor w D)
    (hg : genBottom g ≠ t) :
    (gen k lam g ⊗ₜ[k] MulOpposite.op b) • diagram k D h = 0 :=
  (smul_op_smul _ b (of (k := k) ⟨s, t, WStendhalDiagram.mk D h.1 h.2⟩)).trans
    ((congrArg (MulOpposite.op b • ·) (gen_smul_of_ne g _ hg.symm)).trans
      (smul_zero (A := WStendhalModule k lam w ν) _))

/-- So it is when they do not match at the bottom. -/
theorem smul_gen_eq_zero {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (a : StendhalDiagramAlgebra.Block k lam ν) (g : Gen (lam ∘ ⇑w⁻¹) ν)
    (D : List (Piece lam ν)) (h : IsStack D (s.relabel lam) t ∧ IsReducedFor w D)
    (hg : genTop g ≠ s) :
    (a ⊗ₜ[k] MulOpposite.op (gen k (lam ∘ ⇑w⁻¹) g)) • diagram k D h = 0 :=
  (congrArg (a • ·) (op_gen_smul_of_ne g ⟨s, t, WStendhalDiagram.mk D h.1 h.2⟩ hg.symm)).trans
    (smul_zero (A := WStendhalModule k lam w ν) _)

/-- An element of `T̃̃` as one that acts from the right, the red labels `λ` being `1 · λ`. -/
def fromRight (b : StendhalDiagramAlgebra.Block k lam ν) :
    (StendhalDiagramAlgebra.Block k (lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) ν)ᵐᵒᵖ :=
  MulOpposite.op b

/-- **For `w = 1` the bimodule is the algebra `T̃̃`** with its multiplications from the left and
from the right. -/
theorem exists_equiv_block :
    ∃ e : StendhalDiagramAlgebra.Block k lam ν ≃+ WStendhalModule.bimodule k lam 1 ν,
      ∀ a b c : StendhalDiagramAlgebra.Block k lam ν,
        e (a * c * b) = (a ⊗ₜ[k] fromRight b) • e c := by
  let f : StendhalDiagramAlgebra.Block k lam ν →+ WStendhalModule k lam 1 ν :=
    { toFun a := topAction k lam 1 ν a (unit k lam ν)
      map_zero' := by rw [map_zero, LinearMap.zero_apply]
      map_add' a b := by rw [map_add, LinearMap.add_apply] }
  refine ⟨AddEquiv.ofBijective f smul_unit_bijective, fun a b c => ?_⟩
  have h : (bottomAction k lam 1 ν b).unop (topAction k lam 1 ν c (unit k lam ν)) =
      topAction k lam 1 ν c (topAction k lam 1 ν b (unit k lam ν)) :=
    (LinearMap.congr_fun (topAction_mul_bottomAction (w := 1) c b) (unit k lam ν)).symm.trans
      (congrArg (topAction k lam 1 ν c) (op_smul_unit b))
  refine Eq.trans ?_ (congrArg (topAction k lam 1 ν a) h).symm
  show topAction k lam 1 ν (a * c * b) (unit k lam ν) = _
  rw [mul_assoc, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]

/-! ### Degrees -/

variable {A : Type*} [AddCommGroupWithOne A]

/-- A crossing of two red strands has the degree `-pair 0 1`. -/
theorem degree_redCross (C : QuantumGroup.CartanDatum I) (pair : Fin 2 → Fin 2 → A)
    (lam : Fin 2 → I → ℕ) (h₁ h₂) :
    pairDegree C pair (WStendhalDiagram.mk (w := Equiv.swap 0 1) (s := (bare lam).relabel _)
      (t := bare lam) [redCross (0 : Fin 1) (bare lam)] h₁ h₂) = -pair 0 1 := by
  show stackDegree C pair 1 [redCross (0 : Fin 1) (bare lam)] = _
  simp only [stackDegree, add_zero]
  rfl

/-- Below a crossing, the red strand in the second place has the label of the first one at the
top. -/
theorem degree_below_redCross (C : QuantumGroup.CartanDatum I) (pair : Fin 2 → Fin 2 → A)
    (lam : Fin 2 → I → ℕ) (i : I) (h₁ h₂) :
    pairDegree C pair (WStendhalDiagram.mk (w := Equiv.swap 0 1) (s := (middle lam i).relabel _)
      (t := last lam i)
      [redCross (0 : Fin 1) (last lam i),
        Sum.inl (StendhalDiagram.right 1 (last lam i) (middle lam i))] h₁ h₂) =
      -pair 0 1 + ((C.d i * lam 0 i : ℤ) : A) := by
  show stackDegree C pair 1 [redCross (0 : Fin 1) (last lam i),
    Sum.inl (StendhalDiagram.right 1 (last lam i) (middle lam i))] = _
  simp only [stackDegree, add_zero]
  rfl

/-- On the pieces of Stendhal diagrams the degree is the degree of the algebra `T̃`. -/
theorem stackDegree_genPieces (C : QuantumGroup.CartanDatum I) (g : Gen lam ν) :
    stackDegree C (0 : Fin l → Fin l → A) 1 ((genPieces lam g).map Sum.inl) =
      ((genDegree C.pairing (fun i => (C.d i : ℤ)) lam g : ℤ) : A) :=
  WStendhalDiagram.stackDegree_genPieces C 0 1 g

/-! ### The graded bimodule -/

section Bimodule

variable [Fintype I] {C : QuantumGroup.CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]
  {Rz : QuantumGroup.Realization C h} (B : Rz.InvariantForm)

/-- Weights with any given values on the simple coroots exist. -/
theorem nonempty_redWeights (lam : Fin l → I → ℕ) : Nonempty (RedWeights Rz lam) := by
  classical
  obtain ⟨g, hg⟩ := (Fintype.linearCombination ℂ Rz.coroot).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Rz.linearIndependent_coroot.fintypeLinearCombination_injective)
  refine ⟨⟨fun a => (∑ i, (lam a i : ℂ) • LinearMap.proj i) ∘ₗ g, fun a i => ?_⟩⟩
  have h1 : g (Rz.coroot i) = Pi.single i 1 := by
    simpa [Fintype.linearCombination_apply_single] using LinearMap.congr_fun hg (Pi.single i 1)
  simp [h1, Pi.single_apply]

/-- A crossing of two red strands with the weights `μ₀`, `μ₁` has the degree `-(μ₀ | μ₁)`, and no
other. -/
theorem crossing_mem (lam : Fin 2 → I → ℕ) (μ : RedWeights Rz lam) (h₁ h₂) (z : ℂ) [Nontrivial k] :
    of (k := k) ⟨(bare lam).relabel _, bare lam,
        WStendhalDiagram.mk (w := Equiv.swap 0 1) [redCross (0 : Fin 1) (bare lam)] h₁ h₂⟩ ∈
      (wStendhalBimodule B k lam μ (Equiv.swap 0 1) 0).deg z ↔
    z = -B.form (μ.1 0) (μ.1 1) := by
  have hd : pairDegree C (weightPairing B μ) (WStendhalDiagram.mk (w := Equiv.swap 0 1)
      (s := (bare lam).relabel _) (t := bare lam) [redCross (0 : Fin 1) (bare lam)] h₁ h₂) =
      -B.form (μ.1 0) (μ.1 1) :=
    degree_redCross C (weightPairing B μ) lam h₁ h₂
  have hm := Submodule.subset_span (R := k)
    (s := (of (k := k)) '' {x : Index lam (Equiv.swap 0 1) (0 : Multiset I) |
      pairDegree C (weightPairing B μ) x.2.2 = -B.form (μ.1 0) (μ.1 1)})
    ⟨⟨(bare lam).relabel _, bare lam,
      WStendhalDiagram.mk (w := Equiv.swap 0 1) [redCross (0 : Fin 1) (bare lam)] h₁ h₂⟩, hd, rfl⟩
  refine ⟨fun hz => ?_, fun hz => hz ▸ hm⟩
  refine Finsupp.single_left_injective ?_
    ((components_of_mem (k := k) C (weightPairing B μ) hz).symm.trans
      (components_of_mem (k := k) C (weightPairing B μ) hm))
  exact fun h0 => one_ne_zero (α := k) (Finsupp.single_eq_zero.1 h0)

omit [Fintype I] in
/-- The two diagrams of `degree_crossing` are `w`-Stendhal diagrams: the red strands cross once,
alone or above the crossing of the red strand in the second place with a black strand. -/
theorem crossing_diagrams (lam : Fin 2 → I → ℕ) (i : I) :
    (IsStack [redCross (0 : Fin 1) (bare lam)]
        (((bare lam).relabel (lam ∘ ⇑(Equiv.swap (0 : Fin 2) 1)⁻¹)).relabel lam) (bare lam) ∧
      IsReducedFor (Equiv.swap 0 1) [redCross (0 : Fin 1) (bare lam)]) ∧
    (IsStack [redCross (0 : Fin 1) (last lam i),
          Sum.inl (StendhalDiagram.right 1 (last lam i) (middle lam i))]
        (((middle lam i).relabel (lam ∘ ⇑(Equiv.swap (0 : Fin 2) 1)⁻¹)).relabel lam) (last lam i) ∧
      IsReducedFor (Equiv.swap 0 1) [redCross (0 : Fin 1) (last lam i),
        Sum.inl (StendhalDiagram.right 1 (last lam i) (middle lam i))]) :=
  ⟨⟨⟨rfl, rfl, rfl⟩, ⟨(Equiv.ext fun x => by fin_cases x <;> rfl), by rfl⟩⟩,
    ⟨rfl, rfl, ⟨rfl, rfl, fun m' hm' => by
      fin_cases m'
      · rfl
      · exact absurd rfl hm'⟩, rfl, rfl⟩,
    (Equiv.ext fun x => by fin_cases x <;> rfl), by rfl⟩

/-- A crossing of two red strands counts `-(μ₀ | μ₁)`, and below it the red strand in the second
place meets a black strand labelled `i` with the weight `μ₀`. -/
theorem degree_crossing (lam : Fin 2 → I → ℕ) (μ : RedWeights Rz lam) (i : I) :
    WStendhalDiagram.degree B μ (WStendhalDiagram.mk (w := Equiv.swap 0 1)
        (s := (bare lam).relabel _) (t := bare lam) [redCross (0 : Fin 1) (bare lam)]
        (crossing_diagrams lam i).1.1 (crossing_diagrams lam i).1.2) =
      -B.form (μ.1 0) (μ.1 1) ∧
    WStendhalDiagram.degree B μ (WStendhalDiagram.mk (w := Equiv.swap 0 1)
        (s := (middle lam i).relabel _) (t := last lam i)
        [redCross (0 : Fin 1) (last lam i),
          Sum.inl (StendhalDiagram.right 1 (last lam i) (middle lam i))]
        (crossing_diagrams lam i).2.1 (crossing_diagrams lam i).2.2) =
      -B.form (μ.1 0) (μ.1 1) + B.form (Rz.root i) (μ.1 0) := by
  refine ⟨degree_redCross C (weightPairing B μ) lam _ _,
    (degree_below_redCross C (weightPairing B μ) lam i _ _).trans ?_⟩
  rw [B.form_root, μ.2, weightPairing]
  push_cast
  rfl

omit [Fintype I] in
/-- A dot on a strand labelled `i` has degree `2 d_i` in the algebra at the top. -/
theorem dotF_mem_blockGrading (lam : Fin l → I → ℕ) (a : Fin (Multiset.card ν))
    (s : StendhalTriple lam ν) :
    StendhalDiagramAlgebra.mk k lam (dotF a s) ∈
      StendhalDiagramAlgebra.blockGrading C k lam ν (2 * (C.d (s.seq a) : ℤ)) :=
  Submodule.subset_span ⟨[Sum3.in₁ (a, s)], by
    simp [StendhalAlgebra.diagramDegree, genDegree, QuantumGroup.CartanDatum.pairing, mul_comm],
    by simp [dotF]⟩

/-- For an invertible Cartan matrix a weight is determined by its values on the coroots. -/
theorem eq_of_coroot_eq [DecidableEq I] (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0)
    {γ δ : Module.Dual ℂ h} (e : ∀ i, γ (Rz.coroot i) = δ (Rz.coroot i)) : γ = δ := by
  obtain ⟨c, hc⟩ := QuantumGroup.Realization.InvariantFormSanity.exists_eq_sum_root_of_apply_coroot_eq_zero Rz
    (γ := γ - δ) fun i => by simp [e i]
  have h0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet <| funext fun i => by
    have := LinearMap.congr_fun hc (Rz.coroot i)
    simp only [LinearMap.sub_apply, e i, sub_self, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, Rz.root_coroot, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this.symm
  exact sub_eq_zero.1 (hc.trans (by simp [h0]))

/-- For an invertible Cartan matrix each degree of a crossing of red strands is an integer divided
by the determinant. -/
theorem det_mul_weightPairing [DecidableEq I]
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) (lam : Fin l → I → ℕ)
    (μ : RedWeights Rz lam) (a b : Fin l) :
    ∃ n : ℤ, (C.cartan.det : ℂ) * weightPairing B μ a b = n := by
  let c : I → ℤ := C.cartan.adjugate.mulVec fun i => lam a i
  have e : (C.cartan.det : ℂ) • μ.1 a = ∑ j, (c j : ℂ) • Rz.root j := by
    refine eq_of_coroot_eq (Rz := Rz) hdet fun i => ?_
    have h1 : C.cartan.mulVec c = C.cartan.det • fun i => (lam a i : ℤ) := by
      simp only [c, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have h2 : ∑ j, C.cartan i j * c j = C.cartan.det * lam a i := congrFun h1 i
    simp only [LinearMap.smul_apply, μ.2, smul_eq_mul, LinearMap.coe_sum, Finset.sum_apply,
      Rz.root_coroot]
    have h3 := congrArg (fun n : ℤ => (n : ℂ)) h2
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h3
    exact h3.symm.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  refine ⟨∑ j, c j * ((C.d j : ℤ) * lam b j), ?_⟩
  rw [weightPairing, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, e, map_sum,
    LinearMap.sum_apply]
  push_cast
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, LinearMap.smul_apply, B.form_root, μ.2, smul_eq_mul]

/-- For an invertible Cartan matrix `B̃̃_w` lives in the degrees `n / det C` for integers `n`. -/
theorem exists_int_of_deg_ne_bot [DecidableEq I]
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) (μ : RedWeights Rz lam) {z : ℂ}
    (hz : (wStendhalBimodule B k lam μ w ν).deg z ≠ ⊥) :
    ∃ n : ℤ, (C.cartan.det : ℂ) * z = n := by
  have key : ∀ (D : List (Piece lam ν)) (σ : Equiv.Perm (Fin l)),
      ∃ n : ℤ, (C.cartan.det : ℂ) * stackDegree C (weightPairing B μ) σ D = n := by
    intro D
    induction D with
    | nil => exact fun σ => ⟨0, by simp [stackDegree]⟩
    | cons p D ih =>
      intro σ
      obtain ⟨n, hn⟩ := ih (σ * p.redPerm)
      obtain ⟨m, hm⟩ : ∃ m : ℤ,
          (C.cartan.det : ℂ) * p.degree C (weightPairing B μ) σ = m := by
        rcases p with (x | x | x | x) | x
        · exact ⟨C.cartan.det * _, (Int.cast_mul _ _).symm⟩
        · exact ⟨C.cartan.det * _, (Int.cast_mul _ _).symm⟩
        · exact ⟨C.cartan.det * _, (Int.cast_mul _ _).symm⟩
        · exact ⟨C.cartan.det * _, (Int.cast_mul _ _).symm⟩
        · obtain ⟨m, hm⟩ := det_mul_weightPairing B hdet lam μ (σ (lo x.1)) (σ (hi x.1))
          exact ⟨-m, by rw [Int.cast_neg, ← hm, ← mul_neg]; rfl⟩
      exact ⟨m + n, by rw [stackDegree, mul_add, hm, hn, Int.cast_add]⟩
  obtain ⟨x, hx⟩ : ∃ x : Index lam w ν, WStendhalDiagram.degree B μ x.2.2 = z := by
    by_contra hne
    refine hz (AddSubgroup.ext fun y => ?_)
    have e : degreePiece k lam w ν (fun x => WStendhalDiagram.degree B μ x.2.2) z = ⊥ := by
      rw [degreePiece, Set.eq_empty_of_forall_notMem (s := {x | _}) fun x hx => hne ⟨x, hx⟩,
        Set.image_empty, Submodule.span_empty]
    exact SetLike.ext_iff.1 e y
  obtain ⟨s, t, D⟩ := x
  induction D using Quot.ind with
  | mk D => exact hx ▸ key D.1 1

/-- The pairing is symmetric, so the order of the two weights at a crossing does not matter. -/
theorem weightPairing_comm (lam : Fin l → I → ℕ) (μ : RedWeights Rz lam) (a b : Fin l) :
    weightPairing B μ a b = weightPairing B μ b a :=
  B.isSymm.eq _ _

/-- Degrees add up: black pieces stacked on a diagram add their degrees to its degree. -/
theorem degree_stack {lam : Fin l → I → ℕ} (μ : RedWeights Rz lam)
    {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t t' : StendhalTriple lam ν}
    (u : List (StendhalDiagram.Piece lam ν)) (D : List (Piece lam ν))
    (hD : IsStack D (s.relabel lam) t) (hw : IsReducedFor w D)
    (hD' : IsStack (u.map Sum.inl ++ D) (s.relabel lam) t')
    (hw' : IsReducedFor w (u.map Sum.inl ++ D)) :
    WStendhalDiagram.degree B μ (WStendhalDiagram.mk (u.map Sum.inl ++ D) hD' hw') =
      stackDegree C (weightPairing B μ) 1 (u.map Sum.inl) +
        WStendhalDiagram.degree B μ (WStendhalDiagram.mk D hD hw) := by
  show stackDegree C (weightPairing B μ) 1 (u.map Sum.inl ++ D) =
    _ + stackDegree C (weightPairing B μ) 1 D
  rw [stackDegree_append, redPerm_map_inl, mul_one]

/-- A dot on a strand labelled `i` adds `(α_i | α_i)`. -/
theorem degree_dot {lam : Fin l → I → ℕ} (μ : RedWeights Rz lam)
    {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν} (D : List (Piece lam ν))
    (a : Fin (Multiset.card ν)) (hD : IsStack D (s.relabel lam) t) (hw : IsReducedFor w D)
    (h₁ h₂) :
    WStendhalDiagram.degree B μ
        (WStendhalDiagram.mk (w := w) (s := s) (t := t)
          (Sum.inl (StendhalDiagram.dot a t) :: D) h₁ h₂) =
      B.form (Rz.root (t.seq a)) (Rz.root (t.seq a)) +
        WStendhalDiagram.degree B μ (WStendhalDiagram.mk D hD hw) := by
  refine (degree_stack B μ [StendhalDiagram.dot a t] D hD hw h₁ h₂).trans ?_
  rw [QuantumGroup.Realization.InvariantFormSanity.form_root_root_eq_pairing]
  simp [stackDegree, Piece.degree, StendhalDiagram.dot]

/-- A crossing of black strands labelled `i` and `j` adds `-(α_i | α_j)`. -/
theorem degree_cross {lam : Fin l → I → ℕ} (μ : RedWeights Rz lam)
    {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t t' : StendhalTriple lam ν} (D : List (Piece lam ν))
    (a : Fin (Multiset.card ν - 1)) (hD : IsStack D (s.relabel lam) t) (hw : IsReducedFor w D)
    (h₁ h₂) :
    WStendhalDiagram.degree B μ
        (WStendhalDiagram.mk (w := w) (s := s) (t := t')
          (Sum.inl (StendhalDiagram.cross a t) :: D) h₁ h₂) =
      -B.form (Rz.root (t.seq (lo a))) (Rz.root (t.seq (hi a))) +
        WStendhalDiagram.degree B μ (WStendhalDiagram.mk D hD hw) := by
  refine (degree_stack B μ [StendhalDiagram.cross a t] D hD hw h₁ h₂).trans ?_
  rw [QuantumGroup.Realization.InvariantFormSanity.form_root_root_eq_pairing]
  simp [stackDegree, Piece.degree, StendhalDiagram.cross]

end Bimodule

/-- For `A₁` two fundamental weights pair to `1/2`: their crossing has degree `-1/2`. -/
theorem weightPairing_sl2 {h : Type*} [AddCommGroup h] [Module ℂ h]
    {Rz : QuantumGroup.Realization (QuantumGroup.CartanDatum.typeA 1) h} (B : Rz.InvariantForm)
    (μ : RedWeights Rz (fun (_ : Fin 2) _ => 1)) (a b : Fin 2) :
    weightPairing B μ a b = 1 / 2 := by
  have e : μ.1 a = (1 / 2 : ℂ) • Rz.root 0 := by
    refine eq_of_coroot_eq (Rz := Rz) QuantumGroup.Realization.det_typeA_one_ne_zero fun i => ?_
    rw [μ.2, LinearMap.smul_apply, Rz.root_coroot, Subsingleton.elim i 0,
      (QuantumGroup.CartanDatum.typeA 1).cartan_diag]
    norm_num
  rw [weightPairing, e, map_smul, LinearMap.smul_apply, B.form_root, μ.2, smul_eq_mul]
  simp [QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm]


section SlTwo

open QuantumGroup.Realization (sl2)
open QuantumGroup.Realization.InvariantFormSanity (sl2Form sl2Form_apply)

/-- The fundamental weight of `𝔰𝔩₂` on each of two red strands. -/
noncomputable def fundamentalWeights : RedWeights sl2 (fun (_ : Fin 2) _ => 1) :=
  ⟨fun _ => LinearMap.id, fun _ _ => by simp [sl2]⟩

/-- Two black strands on the right of two red strands of `𝔰𝔩₂`. -/
def twoBlack : StendhalTriple (fun (_ : Fin 2) (_ : Fin 1) => 1) ({0, 0} : Multiset (Fin 1)) where
  seq := ⟨fun _ => 0, by decide⟩
  kappa := ⟨fun _ => ⟨0, by simp⟩, fun _ _ _ => le_rfl⟩

/-- In `𝔰𝔩₂`, with the invariant form `sl2Form` and two fundamental weights, a red crossing has
the degree `-1/2`, and `3/2` with a dot on it. -/
theorem degree_sl2 (h₁ h₂ h₃ h₄) :
    WStendhalDiagram.degree sl2Form fundamentalWeights
        (WStendhalDiagram.mk (w := Equiv.swap 0 1) (s := twoBlack.relabel _) (t := twoBlack)
          [redCross (0 : Fin 1) twoBlack] h₁ h₂) = -1 / 2 ∧
    WStendhalDiagram.degree sl2Form fundamentalWeights
        (WStendhalDiagram.mk (w := Equiv.swap 0 1) (s := twoBlack.relabel _) (t := twoBlack)
          [Sum.inl (StendhalDiagram.dot ⟨0, by simp⟩ twoBlack), redCross (0 : Fin 1) twoBlack]
          h₃ h₄) = 3 / 2 := by
  have h0 : WStendhalDiagram.degree sl2Form fundamentalWeights
      (WStendhalDiagram.mk (w := Equiv.swap 0 1) (s := twoBlack.relabel _) (t := twoBlack)
        [redCross (0 : Fin 1) twoBlack] h₁ h₂) = -1 / 2 := by
    show stackDegree _ (weightPairing sl2Form fundamentalWeights) 1 [redCross (0 : Fin 1) twoBlack]
      = _
    simp [stackDegree, Piece.degree, redCross, weightPairing, fundamentalWeights, sl2Form_apply]
    norm_num
  refine ⟨h0, ?_⟩
  rw [degree_dot sl2Form fundamentalWeights [redCross (0 : Fin 1) twoBlack] ⟨0, by simp⟩ h₁ h₂,
    h0, sl2Form_apply]
  simp [sl2]
  norm_num

/-- These are diagrams. -/
theorem sl2_diagrams :
    IsStack [redCross (0 : Fin 1) twoBlack]
        ((twoBlack.relabel ((fun (_ : Fin 2) (_ : Fin 1) => 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)⁻¹)
          ).relabel (fun (_ : Fin 2) (_ : Fin 1) => 1)) twoBlack ∧
      IsReducedFor (Equiv.swap 0 1) [redCross (0 : Fin 1) twoBlack] :=
  ⟨⟨rfl, rfl, rfl⟩, (Equiv.ext fun x => by fin_cases x <;> rfl), by rfl⟩

/-- So are they with a dot or a black crossing on top. -/
theorem sl2_diagrams_black :
    IsStack [Sum.inl (StendhalDiagram.dot ⟨0, by simp⟩ twoBlack), redCross (0 : Fin 1) twoBlack]
        ((twoBlack.relabel ((fun (_ : Fin 2) (_ : Fin 1) => 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)⁻¹)
          ).relabel (fun (_ : Fin 2) (_ : Fin 1) => 1)) twoBlack ∧
      IsStack [Sum.inl (StendhalDiagram.cross ⟨0, by simp⟩ twoBlack), redCross (0 : Fin 1) twoBlack]
        ((twoBlack.relabel ((fun (_ : Fin 2) (_ : Fin 1) => 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)⁻¹)
          ).relabel (fun (_ : Fin 2) (_ : Fin 1) => 1)) twoBlack :=
  ⟨⟨trivial, rfl, sl2_diagrams.1⟩, ⟨2, 0, by decide, by decide⟩, rfl, sl2_diagrams.1⟩

/-- With a black crossing on it the red crossing of `𝔰𝔩₂` has the degree `-5/2`. -/
theorem degree_sl2_cross (h₃ h₄) :
    WStendhalDiagram.degree sl2Form fundamentalWeights
        (WStendhalDiagram.mk (w := Equiv.swap 0 1) (s := twoBlack.relabel _) (t := twoBlack)
          [Sum.inl (StendhalDiagram.cross ⟨0, by simp⟩ twoBlack), redCross (0 : Fin 1) twoBlack]
          h₃ h₄) = -5 / 2 := by
  rw [degree_cross sl2Form fundamentalWeights (t := twoBlack) [redCross (0 : Fin 1) twoBlack]
      ⟨0, by simp⟩ sl2_diagrams.1 sl2_diagrams.2,
    (degree_sl2 sl2_diagrams.1 sl2_diagrams.2 sl2_diagrams_black.1
      ⟨(Equiv.ext fun x => by fin_cases x <;> rfl), by rfl⟩).1, sl2Form_apply]
  simp [sl2]
  norm_num

end SlTwo

section AffineA1

open QuantumGroup.Realization (affineA1)
open QuantumGroup.Realization.InvariantFormSanity (affineA1Form affineA1Bilin affineA1Bilin_apply)

/-- The first fundamental weight of affine `A₁⁽¹⁾` on two red strands. -/
def firstLabels : Fin 2 → Fin 2 → ℕ :=
  fun _ => ![1, 0]

/-- For the singular Cartan matrix of affine `A₁⁽¹⁾` every complex number is the degree of a
crossing of two red strands with these labels. -/
theorem exists_crossing_mem_affineA1 [Nontrivial k] (z : ℂ) (h₁ h₂) :
    ∃ μ : RedWeights affineA1 firstLabels,
      of (k := k) ⟨(bare firstLabels).relabel _, bare firstLabels,
          WStendhalDiagram.mk (w := Equiv.swap 0 1) [redCross (0 : Fin 1) (bare firstLabels)] h₁ h₂⟩ ∈
        (wStendhalBimodule (affineA1Form 0) k firstLabels μ (Equiv.swap 0 1) 0).deg z := by
  refine ⟨⟨fun _ => LinearMap.proj 0 - (z / 2) • LinearMap.proj 2, fun a i => ?_⟩, ?_⟩
  · fin_cases i <;> simp [affineA1, firstLabels]
  · refine (crossing_mem _ _ _ _ _ _).2 ?_
    change z = -affineA1Bilin 0 _ _
    rw [affineA1Bilin_apply]
    simp

end AffineA1

end KLR.WStendhalSpanSanity
