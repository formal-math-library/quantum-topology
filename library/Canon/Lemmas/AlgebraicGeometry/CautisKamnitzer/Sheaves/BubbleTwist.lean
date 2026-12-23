/-
The twisted structure sheaf of the locus of a cap composed with its cup.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.BubbleLocus
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.PlaneBases
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientHom

/-!
# The twisted structure sheaf of the locus of a cap composed with its cup

On the locus `W` of a cap at `i` composed with its cup, with `P` the quotient of the member `i + 2`
of the longer chain by the member `i`, the inclusion and the trace give an exact sequence
`0 → O_W ⊗ E_i ⊗ E_{i+1}^∨ → O_W ⊗ P ⊗ E_{i+1}^∨ → O_W → 0`.

## Main definitions and results

* `CautisKamnitzer.bubbleTwistData`, `CautisKamnitzer.bubblePlaneData`, with their sheaves.
* `CautisKamnitzer.shortExact_bubbleTwist`: the sequence.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram Subquotient Matrix

namespace CautisKamnitzer

variable {N n : ℕ} (hN : n + 2 ≤ N) (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The projection to the longer chains. -/
abbrev bubbleFst : Map (bubbleDiagram hN hn d w) (chartDiagram hN d w) :=
  GradedRingDiagram.Map.fst (chartDiagram hN d w)
    ((chartDiagram hn d w).prod (chartDiagram hn d w))

/-- The data of `O_W ⊗ E_i ⊗ E_{i+1}^∨`. -/
abbrev bubbleTwistData :
    (bubbleDiagram hN hn d w).Subquotient ((Fin 2 × Fin N) × Fin 2 × Fin N) :=
  ((stepTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w)).restrictTo (bubbleIdeal hN hn d w i)
    fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx

/-- The data of `O_W ⊗ P ⊗ E_{i+1}^∨`. -/
abbrev bubblePlaneData :
    (bubbleDiagram hN hn d w).Subquotient ((Fin 2 × Fin N) × Fin 2 × Fin N) :=
  ((planeTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w)).restrictTo
    (bubbleIdeal hN hn d w i) fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx

/-- The data of `O_W`. -/
abbrev bubbleData : (bubbleDiagram hN hn d w).Subquotient PUnit :=
  (Subquotient.unit _).restrictTo (bubbleIdeal hN hn d w i)
    fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx

/-- **The sheaf `O_W ⊗ E_i ⊗ E_{i+1}^∨`.** -/
abbrev bubbleTwistSheaf : (bubbleDiagram hN hn d w).Modules :=
  (bubbleTwistData hN hn d w i).toModule

/-- **The sheaf `O_W ⊗ P ⊗ E_{i+1}^∨`.** -/
abbrev bubblePlaneSheaf : (bubbleDiagram hN hn d w).Modules :=
  (bubblePlaneData hN hn d w i).toModule

variable {hN hn d w i} {U : ChartSet (n + 2) × (ChartSet n × ChartSet n)}

/-- The pullback of a vector of functions of the longer factor. -/
abbrev bubbleVec {κ : Type} (v : κ → chartOverlap hN U.1) :
    κ → (bubbleDiagram hN hn d w).ring U :=
  (bubbleFst hN hn d w).app U ∘ v

/-- Linear conditions on pulled back data hold on the pullback. -/
theorem eq_zero_of_mem_pullback {κ : Type} {T : (chartDiagram hN d w).Subquotient κ}
    (F : (κ → (bubbleDiagram hN hn d w).ring U) →ₗ[(bubbleDiagram hN hn d w).ring U]
      (bubbleDiagram hN hn d w).ring U)
    (h0 : ∀ v ∈ T.den U.1, F (bubbleVec v) = 0) {v : κ → (bubbleDiagram hN hn d w).ring U}
    (hv : v ∈ (T.pullbackSpan (bubbleFst hN hn d w)).den U) : F v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    exact h0 u hu
  | zero => exact map_zero F
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- The trace commutes with pullback. -/
theorem diagSum_bubbleVec (v : (Fin 2 × Fin N) × Fin 2 × Fin N → chartOverlap hN U.1) :
    diagSum _ (bubbleVec (hn := hn) (d := d) (w := w) v) =
      (bubbleFst hN hn d w).app U (diagSum (chartOverlap hN U.1) v) :=
  (diagSum_apply _).trans ((map_sum ((bubbleFst hN hn d w).app U) (fun p => v (p, p)) _).symm.trans
    (congrArg _ (diagSum_apply v).symm))

/-- The trace vanishes on `E_i ⊗ E_{i+1}^∨`. -/
theorem diagSum_eq_zero_of_mem_stepTwist {v : (Fin 2 × Fin N) × Fin 2 × Fin N →
      (bubbleDiagram hN hn d w).ring U}
    (hv : v ∈ ((stepTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w)).num U) :
    diagSum _ v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    refine (diagSum_bubbleVec u).trans ((congrArg _ ?_).trans (map_zero _))
    exact eq_zero_of_mem_productSubmodule (S := (chartChain hN U.1).member (i + 1))
      (T := annihilatorVectors ((chartChain hN U.1).member (i + 1))) (diagSum _)
      (fun x hx y hy => (diagSum_mul x y).trans (hy x hx)) hu
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- Products grow with the first factor. -/
theorem productSubmodule_mono_left {R : Type} [CommRing R] {κ μ : Type}
    {S S' : Submodule R (κ → R)} {T : Submodule R (μ → R)} (h : S ≤ S') :
    productSubmodule S T ≤ productSubmodule S' T :=
  Submodule.span_mono fun _ ⟨x, hx, y, hy, e⟩ => ⟨x, h hx, y, hy, e⟩

/-- Sections set to zero have trace in the ideal of the locus. -/
theorem diagSum_mem_bubbleIdeal {v : (Fin 2 × Fin N) × Fin 2 × Fin N →
      (bubbleDiagram hN hn d w).ring U}
    (hv : v ∈ (bubblePlaneData hN hn d w i).den U) :
    diagSum _ v ∈ bubbleIdeal hN hn d w i U := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  have ha0 : diagSum _ a = 0 := eq_zero_of_mem_pullback (diagSum _) (fun u hu =>
    (diagSum_bubbleVec u).trans ((congrArg _ (IsPlaneBasis.diagSum_den hu)).trans (map_zero _))) ha
  rw [map_add, ha0, zero_add]
  refine Submodule.smul_induction_on hb (fun r hr u _ => ?_) fun x y hx hy => ?_
  · rw [map_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hr
  · rw [map_add]
    exact add_mem hx hy

namespace IsPlaneBasis

variable {c₀ e₀ c₁ e₁ : Fin 2 × Fin N → chartOverlap hN U.1} {η₀ η₁ : ℤ}
  (h : IsPlaneBasis hN d w i U.1 c₀ e₀ c₁ e₁ η₀ η₁)
include h

/-- `E_i ⊗ E_{i+1}^∨` on the triple product is trivialised by the pullback of `e₀ ⊗ c₁`. -/
theorem isTrivialisedBy_bubble :
    ((stepTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w)).IsTrivialisedBy U
      (bubbleVec fun p => e₀ p.1 * c₁ p.2) (bubbleVec fun p => c₀ p.1 * e₁ p.2) (η₀ + -η₁) :=
  h.isTrivialisedBy_step.pullback (bubbleFst hN hn d w) (V := U)

/-- The pullback of `e₁ ⊗ c₁` is a section. -/
theorem bubbleVec_mem_num :
    bubbleVec (hn := hn) (d := d) (w := w) (fun p => e₁ p.1 * c₁ p.2) ∈
      ((planeTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w)).num U :=
  Submodule.subset_span ⟨_, h.mul_mem_num, rfl⟩

/-- It has trace one. -/
theorem diagSum_bubbleVec_mul :
    diagSum _ (bubbleVec (hn := hn) (d := d) (w := w) fun p => e₁ p.1 * c₁ p.2) = 1 :=
  (diagSum_bubbleVec _).trans
    ((congrArg _ ((diagSum_mul e₁ c₁).trans h.basis₁.2.1)).trans (map_one _))

/-- Sections set to zero have value zero. -/
theorem dot_bubblePlane_den {v : (Fin 2 × Fin N) × Fin 2 × Fin N →
      (bubbleDiagram hN hn d w).ring U}
    (hv : v ∈ ((planeTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w)).den U) :
    bubbleVec (fun p => c₀ p.1 * e₁ p.2) ⬝ᵥ v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    exact (((bubbleFst hN hn d w).app U).toRingHom.map_dotProduct _ _).symm.trans
      ((congrArg _ (h.dot_den hu)).trans (map_zero _))
  | zero => exact dotProduct_zero _
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul r a _ ha => rw [dotProduct_smul, ha, smul_zero]

/-- **The splitting on the triple product.** -/
theorem sub_mem_bubblePlane_den {v : (Fin 2 × Fin N) × Fin 2 × Fin N →
      (bubbleDiagram hN hn d w).ring U}
    (hv : v ∈ ((planeTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w)).num U) :
    v - (bubbleVec (fun p => c₀ p.1 * e₁ p.2) ⬝ᵥ v) • bubbleVec (fun p => e₀ p.1 * c₁ p.2) -
        diagSum _ v • bubbleVec (fun p => e₁ p.1 * c₁ p.2) ∈
      ((planeTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w)).den U := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    refine Submodule.subset_span ⟨_, h.sub_mem_den hu, ?_⟩
    rw [show bubbleVec (fun p => c₀ p.1 * e₁ p.2) ⬝ᵥ (bubbleFst hN hn d w).app U ∘ u =
        (bubbleFst hN hn d w).app U ((fun p => c₀ p.1 * e₁ p.2) ⬝ᵥ u) from
      (((bubbleFst hN hn d w).app U).toRingHom.map_dotProduct _ _).symm,
      show diagSum _ ((bubbleFst hN hn d w).app U ∘ u) = _ from diagSum_bubbleVec u]
    funext p
    exact ((map_sub ((bubbleFst hN hn d w).app U) _ _).trans (congrArg₂ (· - ·)
      ((map_sub _ _ _).trans (congrArg (_ - ·) (map_mul _ _ _))) (map_mul _ _ _)))
  | zero =>
    rw [dotProduct_zero, map_zero, zero_smul, zero_smul, sub_zero, sub_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    convert add_mem ha hb using 1
    rw [dotProduct_add, map_add, add_smul, add_smul]
    abel
  | smul r a _ ha =>
    convert Submodule.smul_mem _ r ha using 1
    rw [dotProduct_smul, map_smul, smul_sub, smul_sub, smul_smul, smul_smul]
    rfl

end IsPlaneBasis

variable (hN hn d w i)

/-- The zero sections of the structure sheaf. -/
theorem mem_den_bubbleData_iff {V : ChartSet (n + 2) × (ChartSet n × ChartSet n)}
    (v : PUnit → (bubbleDiagram hN hn d w).ring V) :
    v ∈ (bubbleData hN hn d w i).den V ↔ v PUnit.unit ∈ bubbleIdeal hN hn d w i V :=
  mem_den_iff (hI := fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx) v

/-- `E_i` lies in `P`. -/
theorem num_stepTwist_le (V : ChartSet (n + 2) × (ChartSet n × ChartSet n)) :
    ((stepTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w)).num V ≤
      ((planeTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w)).num V :=
  Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2
    (productSubmodule_mono_left (S := (chartChain hN V.1).member (i + 1))
      ((chartChain hN V.1).member_mono (Nat.le_succ _)))))

/-- What vanishes in `E_i ⊗ E_{i+1}^∨` vanishes in `P ⊗ E_{i+1}^∨`. -/
theorem den_stepTwist_le (V : ChartSet (n + 2) × (ChartSet n × ChartSet n)) :
    ((stepTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w)).den V ≤
      ((planeTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w)).den V :=
  Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 (sup_le_sup le_rfl
    (productSubmodule_mono_left (S := (chartChain hN V.1).member (i + 1))
      ((chartChain hN V.1).member_mono (Nat.le_succ _))))))

/-- The inclusion `O_W ⊗ E_i ⊗ E_{i+1}^∨ → O_W ⊗ P ⊗ E_{i+1}^∨`. -/
def bubbleTwistToPlane : (bubbleTwistData hN hn d w i).LinearHom (bubblePlaneData hN hn d w i) 0
    where
  lin _ := LinearMap.id
  mem_num V _ hv := num_stepTwist_le hN hn d w i V hv
  mem_den V v _ hd := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hd
    exact add_mem (Submodule.mem_sup_left (den_stepTwist_le hN hn d w i V ha))
      (Submodule.mem_sup_right (Submodule.smul_mono le_rfl (num_stepTwist_le hN hn d w i V) hb))
  piece U v k _ hv j := by rw [add_zero]; exact hv j
  natural {U V} h v _ := by
    convert Submodule.zero_mem ((bubblePlaneData hN hn d w i).den V) using 1
    exact sub_self _

/-- The trace `O_W ⊗ P ⊗ E_{i+1}^∨ → O_W`. -/
def bubblePlaneToStructure : (bubblePlaneData hN hn d w i).LinearHom (bubbleData hN hn d w i) 0
    where
  lin U := LinearMap.pi fun _ => diagSum ((bubbleDiagram hN hn d w).ring U)
  mem_num _ _ _ := Submodule.mem_top
  mem_den U v _ hd := (mem_den_bubbleData_iff hN hn d w i _).2
    (diagSum_mem_bubbleIdeal hd)
  piece U v k _ hv _ := by
    show diagSum _ v ∈ _
    rw [diagSum_apply, add_zero, show k - (bubbleData hN hn d w i).exp PUnit.unit = k from
      sub_zero k]
    refine sum_mem fun p _ => ?_
    have := hv (p, p)
    rwa [show (bubblePlaneData hN hn d w i).exp (p, p) = 0 from add_neg_cancel _, sub_zero] at this
  natural {U V} h v _ := by
    convert Submodule.zero_mem ((bubbleData hN hn d w i).den V) using 1
    refine sub_eq_zero.2 (funext fun _ => ?_)
    show (bubbleDiagram hN hn d w).res h (diagSum _ v) = diagSum _ _
    rw [diagSum_apply, diagSum_apply, map_sum]
    rfl

/-- The composite vanishes. -/
theorem bubbleTwistToPlane_comp :
    (bubbleTwistToPlane hN hn d w i).toHom ≫ (bubblePlaneToStructure hN hn d w i).toHom = 0 :=
  LinearHom.toHom_comp_eq_zero _ _ fun V v hv => (mem_den_bubbleData_iff hN hn d w i _).2 <| by
    show diagSum _ v ∈ bubbleIdeal hN hn d w i V
    rw [diagSum_eq_zero_of_mem_stepTwist hv]
    exact zero_mem _

/-- **The sequence `0 → O_W ⊗ E_i ⊗ E_{i+1}^∨ → O_W ⊗ P ⊗ E_{i+1}^∨ → O_W → 0`.** -/
theorem shortExact_bubbleTwist :
    (ShortComplex.mk _ _ (bubbleTwistToPlane_comp hN hn d w i)).ShortExact := by
  refine shortExact_of_forall _ (fun A => ?_) (fun A x hx => ?_) fun A y => ?_
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c₀, e₀, c₁, e₁, η₀, η₁, h⟩ := exists_isPlaneBasis hN d w i A.pos.1
    have hd : v ∈ (bubblePlaneData hN hn d w i).den A.pos :=
      ((bubbleTwistToPlane hN hn d w i).toHom_eq_zero_iff _).1 hy
    refine (Submodule.Quotient.mk_eq_zero _).2
      (((h.isTrivialisedBy_bubble (hn := hn)).mem_den_restrictTo_iff
        (I := bubbleIdeal hN hn d w i)
        (hI := fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx) (v := v) hv.1).2 ?_)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hd
    rw [dotProduct_add, h.dot_bubblePlane_den ha, zero_add]
    refine Submodule.smul_induction_on hb (fun r hr u _ => ?_) fun x y hx hy => ?_
    · rw [dotProduct_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
    · rw [dotProduct_add]
      exact add_mem hx hy
  · obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨c₀, e₀, c₁, e₁, η₀, η₁, h⟩ := exists_isPlaneBasis hN d w i A.pos.1
    have hv0 : diagSum _ v ∈ bubbleIdeal hN hn d w i A.pos :=
      (mem_den_bubbleData_iff hN hn d w i _).1
        (((bubblePlaneToStructure hN hn d w i).toHom_eq_zero_iff _).1 hx)
    let T := h.isTrivialisedBy_bubble (hn := hn)
    refine ⟨Submodule.Quotient.mk ⟨_, Subquotient.mem_weightPart_restrictTo
        ((stepTwistData hN d w i).pullbackSpan (bubbleFst hN hn d w))
        (I := bubbleIdeal hN hn d w i) (fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx)
        (A := A) (T.smul_mem_weightPart (T.dot_mem_piece (v := v) hv.2))⟩,
      (Submodule.Quotient.eq _).2 ?_⟩
    show (bubbleVec (fun p => c₀ p.1 * e₁ p.2) ⬝ᵥ v) • bubbleVec (fun p => e₀ p.1 * c₁ p.2) - v ∈
      (bubblePlaneData hN hn d w i).den A.pos
    rw [← neg_sub]
    refine neg_mem ?_
    rw [← sub_add_cancel (v - _) (diagSum _ v • bubbleVec (fun p => e₁ p.1 * c₁ p.2))]
    exact add_mem (Submodule.mem_sup_left (h.sub_mem_bubblePlane_den hv.1))
      (Submodule.mem_sup_right (Submodule.smul_mem_smul hv0 h.bubbleVec_mem_num))
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c₀, e₀, c₁, e₁, η₀, η₁, h⟩ := exists_isPlaneBasis hN d w i A.pos.1
    let g := bubbleVec (hn := hn) (d := d) (w := w) (U := A.pos)
      fun p : (Fin 2 × Fin N) × Fin 2 × Fin N => e₁ p.1 * c₁ p.2
    refine ⟨Submodule.Quotient.mk ⟨v.1 PUnit.unit • g,
      Submodule.smul_mem _ _ h.bubbleVec_mem_num, fun p => ?_⟩, congrArg _ (Subtype.ext ?_)⟩
    · show v.1 PUnit.unit * g p ∈ _
      have hv := v.2.2 PUnit.unit
      rw [show A.wt - (bubbleData hN hn d w i).exp PUnit.unit = A.wt from sub_zero _] at hv
      have := mul_mem_piece (X := bubbleDiagram hN hn d w) hv
        ((bubbleFst hN hn d w).app_mem_piece (U := A.pos) (h.isHomogeneous_mul p))
      rwa [zero_sub, ← sub_eq_add_neg] at this
    · funext q
      show diagSum _ (v.1 PUnit.unit • g) = v.1 q
      rw [map_smul, h.diagSum_bubbleVec_mul, smul_eq_mul, mul_one]

end CautisKamnitzer

end
