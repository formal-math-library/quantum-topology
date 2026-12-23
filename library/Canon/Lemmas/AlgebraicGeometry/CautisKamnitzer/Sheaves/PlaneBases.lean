/-
Bases of two neighbouring steps of the universal chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.CechFinite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingBases
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPlane

/-!
# Bases of two neighbouring steps of the universal chains

The line bundle `E_i ⊗ E_{i+1}^∨` lies in the bundle `P ⊗ E_{i+1}^∨`, with `P` the quotient of the
member `i + 2` by the member `i`, and the contraction maps the latter onto the functions.  Bases
`(c₀, e₀)` and `(c₁, e₁)` of the two steps with `c₀ · e₁ = 0` split this on every intersection of
charts: a section of the bundle is `a (e₀ ⊗ c₁) + b (e₁ ⊗ c₁)` with `a` its value at `c₀ ⊗ e₁` and
`b` its trace.

## Main definitions and results

* `CautisKamnitzer.stepTwistData`, `CautisKamnitzer.planeTwistData`: the two bundles.
* `CautisKamnitzer.IsPlaneBasis`, with `isPlaneBasis_of_isFrameMatrix`, `exists_isPlaneBasis`.
* `CautisKamnitzer.IsPlaneBasis.sub_mem_den`: the splitting.
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram Matrix

namespace CautisKamnitzer

open Chain

section Product

variable {R : Type} [CommRing R] {N m k : ℕ} {L : Chain R N m}
  {c₀ e₀ c₁ e₁ : Fin 2 × Fin N → R} {v : (Fin 2 × Fin N) × Fin 2 × Fin N → R}

/-- Products killed by a bilinear condition are killed. -/
theorem eq_zero_of_mem_productSubmodule {S T : Submodule R (Fin 2 × Fin N → R)}
    (F : ((Fin 2 × Fin N) × Fin 2 × Fin N → R) →ₗ[R] R)
    (h0 : ∀ x ∈ S, ∀ y ∈ T, F (fun p => x p.1 * y p.2) = 0)
    (hv : v ∈ Subquotient.productSubmodule S T) : F v = 0 := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hu
    exact h0 x hx y hy
  | zero => exact map_zero F
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- The trace of a product is the pairing. -/
theorem diagSum_mul (x y : Fin 2 × Fin N → R) :
    diagSum R (fun p : (Fin 2 × Fin N) × Fin 2 × Fin N => x p.1 * y p.2) = y ⬝ᵥ x :=
  (diagSum_apply _).trans (dotProduct_comm x y)

/-- The zero sections of the plane tensor the dual of the upper step have trace zero. -/
theorem diagSum_of_mem_planeZero
    (hv : v ∈ Subquotient.productSubmodule (L.member k) (annihilatorVectors (L.member (k + 1))) ⊔
      Subquotient.productSubmodule (L.member (k + 2)) (annihilatorVectors (L.member (k + 2)))) :
    diagSum R v = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  have ha' : diagSum R a = 0 := eq_zero_of_mem_productSubmodule (S := L.member k)
    (T := annihilatorVectors (L.member (k + 1))) (diagSum R)
    (fun x hx y hy => (diagSum_mul x y).trans (hy x (L.member_mono (Nat.le_succ _) hx))) ha
  have hb' : diagSum R b = 0 := eq_zero_of_mem_productSubmodule (S := L.member (k + 2))
    (T := annihilatorVectors (L.member (k + 2))) (diagSum R)
    (fun x hx y hy => (diagSum_mul x y).trans (hy x hx)) hb
  rw [map_add, ha', hb', add_zero]

namespace Chain.IsStepBasis

variable (h₀ : IsStepBasis L k c₀ e₀) (h₁ : IsStepBasis L (k + 1) c₁ e₁)
include h₀ h₁

/-- The zero sections of the plane tensor the dual of the upper step have value zero at the
bases. -/
theorem dot_of_mem_planeZero
    (hv : v ∈ Subquotient.productSubmodule (L.member k) (annihilatorVectors (L.member (k + 1))) ⊔
      Subquotient.productSubmodule (L.member (k + 2)) (annihilatorVectors (L.member (k + 2)))) :
    (fun p => c₀ p.1 * e₁ p.2) ⬝ᵥ v = 0 := by
  let F := ∑ p : (Fin 2 × Fin N) × Fin 2 × Fin N, (c₀ p.1 * e₁ p.2) •
    (LinearMap.proj p : ((Fin 2 × Fin N) × Fin 2 × Fin N → R) →ₗ[R] R)
  have hF : ∀ u, F u = (fun p => c₀ p.1 * e₁ p.2) ⬝ᵥ u := fun u => by simp [F, dotProduct]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [← hF, map_add,
    eq_zero_of_mem_productSubmodule F (fun x hx y _ => by
      rw [hF, dotProduct_prod_mul c₀ x e₁ y, h₀.2.2.1 x hx, zero_mul]) ha,
    eq_zero_of_mem_productSubmodule F (fun x _ y hy => by
      rw [hF, dotProduct_prod_mul c₀ x e₁ y, (dotProduct_comm e₁ y).trans (hy e₁ h₁.1), mul_zero])
      hb, add_zero]

/-- **The splitting** of the plane tensor the dual of the upper step. -/
theorem sub_mem_planeZero (h : c₀ ⬝ᵥ e₁ = 0)
    (hv : v ∈ Subquotient.productSubmodule (L.member (k + 2))
      (annihilatorVectors (L.member (k + 1)))) :
    v - ((fun p => c₀ p.1 * e₁ p.2) ⬝ᵥ v) • (fun p => e₀ p.1 * c₁ p.2) -
        diagSum R v • (fun p => e₁ p.1 * c₁ p.2) ∈
      Subquotient.productSubmodule (L.member k) (annihilatorVectors (L.member (k + 1))) ⊔
        Subquotient.productSubmodule (L.member (k + 2)) (annihilatorVectors (L.member (k + 2))) :=
  by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hu
    have hx₁ : x - (c₁ ⬝ᵥ x) • e₁ ∈ L.member (k + 1) := h₁.2.2.2 x hx
    have hc₁ : c₁ ∈ annihilatorVectors (L.member (k + 1)) := fun z hz => h₁.2.2.1 z hz
    have ha : c₀ ⬝ᵥ (x - (c₁ ⬝ᵥ x) • e₁) = c₀ ⬝ᵥ x := by
      rw [dotProduct_sub, dotProduct_smul, h, smul_zero, sub_zero]
    have hx₀ := h₀.2.2.2 _ hx₁
    rw [ha] at hx₀
    have hb : diagSum R (fun p : (Fin 2 × Fin N) × Fin 2 × Fin N => x p.1 * y p.2) =
        (c₁ ⬝ᵥ x) * (e₁ ⬝ᵥ y) := by
      refine (diagSum_mul x y).trans ?_
      have h0 : y ⬝ᵥ (x - (c₁ ⬝ᵥ x) • e₁) = 0 := hy _ hx₁
      rw [dotProduct_sub, dotProduct_smul, dotProduct_comm y e₁, smul_eq_mul, sub_eq_zero] at h0
      exact h0
    rw [dotProduct_prod_mul c₀ x e₁ y, hb]
    have e : (fun p : (Fin 2 × Fin N) × Fin 2 × Fin N => x p.1 * y p.2) -
        ((c₀ ⬝ᵥ x) * (e₁ ⬝ᵥ y)) • (fun p => e₀ p.1 * c₁ p.2) -
          ((c₁ ⬝ᵥ x) * (e₁ ⬝ᵥ y)) • (fun p => e₁ p.1 * c₁ p.2) =
        (fun p => (x - (c₁ ⬝ᵥ x) • e₁ - (c₀ ⬝ᵥ x) • e₀) p.1 * ((e₁ ⬝ᵥ y) • c₁) p.2) +
          fun p => x p.1 * (y - (e₁ ⬝ᵥ y) • c₁) p.2 := funext fun p => by
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [e]
    exact add_mem
      (Submodule.mem_sup_left (Submodule.subset_span
        ⟨_, hx₀, _, Submodule.smul_mem _ _ hc₁, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span
        ⟨_, hx, _, h₁.sub_smul_mem_annihilator hy, rfl⟩))
  | zero => simp
  | add a b _ _ ha hb =>
    convert add_mem ha hb using 1
    rw [dotProduct_add, map_add, add_smul, add_smul]
    abel
  | smul r a _ ha =>
    convert Submodule.smul_mem _ r ha using 1
    rw [dotProduct_smul, map_smul, smul_sub, smul_sub, smul_smul, smul_smul]
    rfl

end Chain.IsStepBasis

end Product

variable {N n : ℕ} (hN : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The quotient `P` of the member `i + 2` by the member `i`. -/
def planeData : (chartDiagram hN d w).Subquotient (Fin 2 × Fin N) :=
  (torusWeight d w, ⟨(fun U => (chartChain hN U).member (i + 2),
    fun U => (chartChain hN U).member i), fun h _ =>
      ⟨fun hv => comp_mem_member_chartChain hN h _ hv,
        fun hv => comp_mem_member_chartChain hN h _ hv⟩⟩)

/-- The data of `E_i ⊗ E_{i+1}^∨`. -/
abbrev stepTwistData : (chartDiagram hN d w).Subquotient ((Fin 2 × Fin N) × Fin 2 × Fin N) :=
  (lineData hN d w i.castSucc).tensorSpan (dualLineData hN d w i.succ)

/-- The data of `P ⊗ E_{i+1}^∨`. -/
abbrev planeTwistData : (chartDiagram hN d w).Subquotient ((Fin 2 × Fin N) × Fin 2 × Fin N) :=
  (planeData hN d w i).tensorSpan (dualLineData hN d w i.succ)

/-- Homogeneous bases of the steps `i` and `i + 1`, the second vector killed by the first form. -/
structure IsPlaneBasis (U : ChartSet (n + 2))
    (c₀ e₀ c₁ e₁ : Fin 2 × Fin N → chartOverlap hN U) (η₀ η₁ : ℤ) : Prop where
  basis₀ : IsStepBasis (chartChain hN U) i c₀ e₀
  basis₁ : IsStepBasis (chartChain hN U) (i + 1) c₁ e₁
  dot_eq_zero : c₀ ⬝ᵥ e₁ = 0
  vec₀ : IsHomogeneous (X := chartDiagram hN d w) (torusWeight d w) η₀ e₀
  form₀ : IsHomogeneous (X := chartDiagram hN d w) (fun p => -torusWeight d w p) (-η₀) c₀
  vec₁ : IsHomogeneous (X := chartDiagram hN d w) (torusWeight d w) η₁ e₁
  form₁ : IsHomogeneous (X := chartDiagram hN d w) (fun p => -torusWeight d w p) (-η₁) c₁

/-- **Frame matrices at a word give such bases.** -/
theorem isPlaneBasis_of_isFrameMatrix {U : ChartSet (n + 2)} {v : ℕ → Fin 2}
    {M₀ : Matrix (Fin 2 × Fin N) (Fin i) (chartOverlap hN U)}
    (hM₀ : ((chartChain hN U).member i).IsFrameMatrix (stack v (show (i : ℕ) ≤ N by omega)) M₀)
    {M₁ : Matrix (Fin 2 × Fin N) (Fin (i + 1)) (chartOverlap hN U)}
    (hM₁ : ((chartChain hN U).member (i + 1)).IsFrameMatrix
      (stack v (show (i : ℕ) + 1 ≤ N by omega)) M₁)
    {M₂ : Matrix (Fin 2 × Fin N) (Fin (i + 2)) (chartOverlap hN U)}
    (hM₂ : ((chartChain hN U).member (i + 2)).IsFrameMatrix
      (stack v (show (i : ℕ) + 2 ≤ N by omega)) M₂) :
    IsPlaneBasis hN d w i U
      (frameForm M₀ (stack v (show (i : ℕ) ≤ N by omega))
        (stack v (show (i : ℕ) + 1 ≤ N by omega) (Fin.last i)))
      (fun x => M₁ x (Fin.last i))
      (frameForm M₁ (stack v (show (i : ℕ) + 1 ≤ N by omega))
        (stack v (show (i : ℕ) + 2 ≤ N by omega) (Fin.last (i + 1))))
      (fun x => M₂ x (Fin.last (i + 1)))
      (torusWeight d w (stack v (show (i : ℕ) + 1 ≤ N by omega) (Fin.last i)))
      (torusWeight d w (stack v (show (i : ℕ) + 2 ≤ N by omega) (Fin.last (i + 1)))) := by
  have h₁₀ : stack (N := N) v (show (i : ℕ) + 1 ≤ N by omega) ∘ Fin.castSucc =
      stack v (show (i : ℕ) ≤ N by omega) := rfl
  have h₂₁ : stack (N := N) v (show (i : ℕ) + 2 ≤ N by omega) ∘ Fin.castSucc =
      stack v (show (i : ℕ) + 1 ≤ N by omega) := rfl
  refine ⟨isStepBasis_of_isFrameMatrix (h₁₀.symm ▸ hM₀) hM₁,
    isStepBasis_of_isFrameMatrix (h₂₁.symm ▸ hM₁) hM₂, ?_,
    isHomogeneous_of_comp_eq_single hN d w U hM₁ (hM₁.col_mem _) (funext fun l => ?_),
    isHomogeneous_of_frame_equation hN d w U hM₀ _,
    isHomogeneous_of_comp_eq_single hN d w U hM₂ (hM₂.col_mem _) (funext fun l => ?_),
    isHomogeneous_of_frame_equation hN d w U hM₁ _⟩
  · have hz (r : Fin i) :
        M₂ (stack v (show (i : ℕ) ≤ N by omega) r) (Fin.last (i + 1)) = 0 := by
      show M₂ (stack v (show (i : ℕ) + 2 ≤ N by omega) r.castSucc.castSucc) _ = 0
      rw [IsFrameMatrix.apply_frame hM₂, one_apply_ne (Fin.castSucc_lt_last _).ne]
    have hP : M₂ (stack v (show (i : ℕ) + 1 ≤ N by omega) (Fin.last i)) (Fin.last (i + 1)) = 0 := by
      show M₂ (stack v (show (i : ℕ) + 2 ≤ N by omega) (Fin.last i).castSucc) _ = 0
      rw [IsFrameMatrix.apply_frame hM₂, one_apply_ne (Fin.castSucc_lt_last _).ne]
    rw [frameForm_dotProduct, hP]
    simp [hz]
  · show M₁ (stack v _ l) (Fin.last i) = _
    rw [IsFrameMatrix.apply_frame hM₁, one_apply, Pi.single_apply]
  · show M₂ (stack v _ l) (Fin.last (i + 1)) = _
    rw [IsFrameMatrix.apply_frame hM₂, one_apply, Pi.single_apply]

/-- The members of a chain framed by the stacks of a word have frame matrices there. -/
theorem exists_isFrameMatrix_member {A : Type} [CommRing A] {L : Chain A N (n + 2)}
    {v : ℕ → Fin 2} (hL : L.IsFramedBy (stackFrame v hN)) {k : ℕ} (hk : k ≤ n + 2) :
    ∃ M, (L.member k).IsFrameMatrix (stack v (hk.trans hN)) M := by
  obtain ⟨M, hM⟩ := hL ⟨k, by omega⟩
  exact ⟨M, (L.member_eq_space (k := k) (by omega)).symm ▸ hM⟩

/-- **Bases exist on every intersection of charts.** -/
theorem exists_isPlaneBasis (U : ChartSet (n + 2)) :
    ∃ c₀ e₀ c₁ e₁ η₀ η₁, IsPlaneBasis hN d w i U c₀ e₀ c₁ e₁ η₀ η₁ := by
  obtain ⟨f, hf⟩ := U.2
  let v : ℕ → Fin 2 := fun k => if h : k < n + 2 then f ⟨k, h⟩ else 0
  have hL : (chartChain hN U).IsFramedBy (stackFrame v hN) := by
    have h : wordFrame hN f = stackFrame v hN := by
      rw [show f = fun k : Fin (n + 2) => v k from funext fun k => by simp [v]]
      exact wordFrame_restrict hN v
    exact h ▸ (isUniversalFor_chartChain hN U).1 _ (Finset.mem_image_of_mem (wordFrame hN) hf)
  obtain ⟨M₀, hM₀⟩ := exists_isFrameMatrix_member hN hL (k := i) (by omega)
  obtain ⟨M₁, hM₁⟩ := exists_isFrameMatrix_member hN hL (k := i + 1) (by omega)
  obtain ⟨M₂, hM₂⟩ := exists_isFrameMatrix_member hN hL (k := i + 2) (by omega)
  exact ⟨_, _, _, _, _, _, isPlaneBasis_of_isFrameMatrix hN d w i hM₀ hM₁ hM₂⟩

namespace IsPlaneBasis

variable {hN d w i} {U : ChartSet (n + 2)} {c₀ e₀ c₁ e₁ : Fin 2 × Fin N → chartOverlap hN U}
  {η₀ η₁ : ℤ} (h : IsPlaneBasis hN d w i U c₀ e₀ c₁ e₁ η₀ η₁)
include h

/-- `E_i` is trivialised by the first basis. -/
theorem isTrivialisedBy_line :
    (lineData hN d w i.castSucc).IsTrivialisedBy U e₀ c₀ η₀ where
  mem_num := h.basis₀.1
  isHomogeneous := h.vec₀
  isHomogeneous_form := h.form₀
  dot_eq_one := h.basis₀.2.1
  dot_den := h.basis₀.2.2.1
  sub_mem := h.basis₀.2.2.2

/-- `E_{i+1}^∨` is trivialised by the second basis. -/
theorem isTrivialisedBy_dual :
    (dualLineData hN d w i.succ).IsTrivialisedBy U c₁ e₁ (-η₁) where
  mem_num := fun v hv => h.basis₁.2.2.1 v hv
  isHomogeneous := h.form₁
  isHomogeneous_form := fun p => by
    simpa [dualLineData, Subquotient.exp] using h.vec₁ p
  dot_eq_one := (dotProduct_comm e₁ c₁).trans h.basis₁.2.1
  dot_den := fun v hv => (dotProduct_comm e₁ v).trans (hv e₁ h.basis₁.1)
  sub_mem := fun v hv => h.basis₁.sub_smul_mem_annihilator hv

/-- **`E_i ⊗ E_{i+1}^∨` is trivialised by `e₀ ⊗ c₁`.** -/
theorem isTrivialisedBy_step :
    (stepTwistData hN d w i).IsTrivialisedBy U (fun p => e₀ p.1 * c₁ p.2)
      (fun p => c₀ p.1 * e₁ p.2) (η₀ + -η₁) :=
  h.isTrivialisedBy_line.tensor h.isTrivialisedBy_dual

/-- The section `e₁ ⊗ c₁` of trace one. -/
theorem mul_mem_num :
    (fun p : (Fin 2 × Fin N) × Fin 2 × Fin N => e₁ p.1 * c₁ p.2) ∈
      (planeTwistData hN d w i).num U :=
  Submodule.subset_span ⟨e₁, h.basis₁.1, c₁, h.isTrivialisedBy_dual.mem_num, rfl⟩

/-- It has weight zero. -/
theorem isHomogeneous_mul :
    IsHomogeneous (X := chartDiagram hN d w) (planeTwistData hN d w i).exp 0
      (fun p : (Fin 2 × Fin N) × Fin 2 × Fin N => e₁ p.1 * c₁ p.2) := fun p => by
  show e₁ p.1 * c₁ p.2 ∈
    (chartDiagram hN d w).piece U (0 - (torusWeight d w p.1 + -torusWeight d w p.2))
  rw [show (0 : ℤ) - (torusWeight d w p.1 + -torusWeight d w p.2) =
    (η₁ - torusWeight d w p.1) + (-η₁ - -torusWeight d w p.2) by ring]
  exact mul_mem_piece (X := chartDiagram hN d w) (h.vec₁ p.1) (h.form₁ p.2)

/-- Sections set to zero have value zero at `c₀ ⊗ e₁`. -/
theorem dot_den {v : (Fin 2 × Fin N) × Fin 2 × Fin N → chartOverlap hN U}
    (hv : v ∈ (planeTwistData hN d w i).den U) : (fun p => c₀ p.1 * e₁ p.2) ⬝ᵥ v = 0 :=
  h.basis₀.dot_of_mem_planeZero h.basis₁ hv

omit h in
/-- Sections set to zero have trace zero. -/
theorem diagSum_den {v : (Fin 2 × Fin N) × Fin 2 × Fin N → chartOverlap hN U}
    (hv : v ∈ (planeTwistData hN d w i).den U) : diagSum _ v = 0 :=
  diagSum_of_mem_planeZero hv

/-- **The splitting**: a section is its value times `e₀ ⊗ c₁` plus its trace times `e₁ ⊗ c₁`. -/
theorem sub_mem_den {v : (Fin 2 × Fin N) × Fin 2 × Fin N → chartOverlap hN U}
    (hv : v ∈ (planeTwistData hN d w i).num U) :
    v - ((fun p => c₀ p.1 * e₁ p.2) ⬝ᵥ v) • (fun p => e₀ p.1 * c₁ p.2) -
        diagSum _ v • (fun p => e₁ p.1 * c₁ p.2) ∈
      Subquotient.productSubmodule ((chartChain hN U).member i)
          (annihilatorVectors ((chartChain hN U).member (i + 1))) ⊔
        Subquotient.productSubmodule ((chartChain hN U).member (i + 2))
          (annihilatorVectors ((chartChain hN U).member (i + 2))) :=
  h.basis₀.sub_mem_planeZero h.basis₁ h.dot_eq_zero hv

end IsPlaneBasis

end CautisKamnitzer

end
