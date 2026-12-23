/-
Homogeneous bases of the steps of the universal chains.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Charts
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepBasis
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCoherent

/-!
# Homogeneous bases of the steps of the universal chains

The torus moves the universal chain of an intersection of stack charts to itself, so its members
contain the weight components of their vectors.  A vector of a member is determined by its
coordinates in a frame, hence the columns of the frame matrices are homogeneous, and every step has
a basis of a homogeneous vector and a homogeneous form.  These trivialise the line bundles in the
kernels of Cautis and Kamnitzer.

## Main results

* `CautisKamnitzer.IsTorusStable`, `CautisKamnitzer.exists_dualBasis_homogeneous`: the same for
  any stable submodules of a free sheaf on the coordinates.
* `CautisKamnitzer.component_mem_member`: members contain the weight components.
* `CautisKamnitzer.isHomogeneous_of_frame_equation`: equations at frames are homogeneous.
* `CautisKamnitzer.exists_isStepBasis_homogeneous`
-/

noncomputable section

open LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram Matrix

namespace CautisKamnitzer

open Chain

/-- The coefficient vectors of a vector in the base change to Laurent polynomials of a submodule lie
in the submodule. -/
theorem coeff_mem_of_mem_coordMap {R ι : Type*} [CommRing R] {S : Submodule R (ι → R)}
    {x : ι → R[T;T⁻¹]} (hx : x ∈ Submodule.coordMap C S) (j : ℤ) :
    (fun i => (x i).coeff j) ∈ S := by
  induction hx using Submodule.span_induction generalizing j with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    have h : (fun i => (C (v i)).coeff j) = if j = 0 then v else 0 := by
      funext i
      rw [← mul_one (C (v i)), ← T_zero, coeff_C_mul_T]
      split_ifs <;> rfl
    show (fun i => (C (v i)).coeff j) ∈ S
    rw [h]
    split_ifs
    exacts [hv, zero_mem S]
  | zero => exact zero_mem S
  | add x y _ _ hx hy =>
    convert add_mem (hx j) (hy j) using 1
    funext i
    simp
  | smul r x _ hx =>
    induction r using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      convert add_mem hp hq using 1
      funext i
      simp [add_mul]
    | C_mul_T m a =>
      convert S.smul_mem a (hx (j - m)) using 1
      funext i
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single_mul_apply, sub_eq_neg_add]

section Stable

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {U : P} {N : ℕ}
  {exp : Fin 2 × Fin N → ℤ} {S T : Submodule (X.ring U) (Fin 2 × Fin N → X.ring U)}

/-- The torus, acting on the coordinates with the weights `exp`, keeps a submodule. -/
def IsTorusStable (exp : Fin 2 × Fin N → ℤ) (U : P)
    (S : Submodule (X.ring U) (Fin 2 × Fin N → X.ring U)) : Prop :=
  Submodule.coordMap (X.coaction U).toRingHom S =
    (Submodule.coordMap C S).map (scaleEquiv fun p => unitT (X.ring U) ^ (-exp p)).toLinearMap

/-- **A stable submodule contains the weight components of its vectors.** -/
theorem IsTorusStable.component_mem (hS : IsTorusStable exp U S)
    {v : Fin 2 × Fin N → X.ring U} (hv : v ∈ S) (η : ℤ) :
    (fun p => (X.coaction U (v p)).coeff (η - exp p)) ∈ S := by
  have h : (X.coaction U).toRingHom ∘ v ∈ Submodule.coordMap (X.coaction U).toRingHom S :=
    Submodule.comp_mem_coordMap hv
  rw [hS, Submodule.mem_map_equiv] at h
  convert coeff_mem_of_mem_coordMap h η using 1
  funext p
  show _ = ((((unitT (X.ring U)) ^ (-exp p))⁻¹ : _ˣ) * X.coaction U (v p) :
    (X.ring U)[T;T⁻¹]).coeff η
  rw [← zpow_neg, coe_unitT_zpow, neg_neg, ← one_mul (LaurentPolynomial.T (exp p)), ← map_one C,
    ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

/-- **The columns of its frame matrices are homogeneous.** -/
theorem IsTorusStable.isHomogeneous_of_comp_eq_single (hS : IsTorusStable exp U S) {k : ℕ}
    {f : Fin k → Fin 2 × Fin N} {M : Matrix (Fin 2 × Fin N) (Fin k) (X.ring U)}
    (hM : S.IsFrameMatrix f M) {v : Fin 2 × Fin N → X.ring U} (hv : v ∈ S) {i : Fin k}
    (hvi : v ∘ f = Pi.single i 1) :
    IsHomogeneous (X := X) exp (exp (f i)) v := by
  set η := exp (f i)
  have h0 : (fun p => (X.coaction U (v p)).coeff (η - exp p)) - v = 0 := by
    refine hM.eq_zero_of_comp (sub_mem (hS.component_mem hv η) hv)
      (funext fun l => sub_eq_zero.2 ?_)
    show (X.coaction U ((v ∘ f) l)).coeff (η - exp (f l)) = (v ∘ f) l
    rw [hvi]
    rcases eq_or_ne l i with rfl | hl
    · rw [Pi.single_eq_same, map_one, sub_self]
      exact AddMonoidAlgebra.coeff_one_zero
    · simp [hl]
  intro p
  rw [← sub_eq_zero.1 (congrFun h0 p)]
  exact coeff_mem_piece (X.isCoaction U) _ _

/-- **Its equations at a frame are homogeneous.** -/
theorem IsTorusStable.isHomogeneous_of_frame_equation (hS : IsTorusStable exp U S) {k : ℕ}
    {f : Fin k → Fin 2 × Fin N} {M : Matrix (Fin 2 × Fin N) (Fin k) (X.ring U)}
    (hM : S.IsFrameMatrix f M) (p : Fin 2 × Fin N) :
    IsHomogeneous (X := X) (fun q => -exp q) (-exp p)
      (Pi.single p (1 : X.ring U) - ∑ r, M p r • Pi.single (f r) (1 : X.ring U)) := fun q => by
  have e : ∀ c : Fin 2 × Fin N → X.ring U, c = Pi.single p 1 -
      ∑ r, M p r • Pi.single (f r) 1 → c q =
        (if q = p then 1 else 0) - ∑ r, if q = f r then M p r else 0 := by
    rintro _ rfl
    simp [Finset.sum_apply, Pi.single_apply]
  refine (congrArg (· ∈ X.piece U (-exp p - -exp q)) (e _ rfl)).mpr
    (sub_mem ?_ (sum_mem fun i _ => ?_))
  · split_ifs with hq
    · rw [show -exp p - -exp q = 0 by rw [hq]; ring]
      exact one_mem_piece (X := X) U
    · exact zero_mem _
  · split_ifs with hq
    · have := hS.isHomogeneous_of_comp_eq_single hM (hM.col_mem i) (i := i)
        (funext fun l => by
          show M.submatrix f id l i = _
          rw [hM.1, one_apply, Pi.single_apply]) p
      rw [show -exp p - -exp q = exp (f i) - exp p by rw [hq]; ring]
      exact this
    · exact zero_mem _

/-- **Two stable submodules framed one coordinate apart have homogeneous dual bases of the
quotient.** -/
theorem exists_dualBasis_homogeneous (hS : IsTorusStable exp U S) (hT : IsTorusStable exp U T)
    (hST : S ≤ T) {k : ℕ} {f : Fin (k + 1) → Fin 2 × Fin N}
    (hSf : S.IsFramed (f ∘ Fin.castSucc)) (hTf : T.IsFramed f) :
    ∃ c e : Fin 2 × Fin N → X.ring U, (e ∈ T ∧ c ⬝ᵥ e = 1 ∧ (∀ x ∈ S, c ⬝ᵥ x = 0) ∧
        ∀ x ∈ T, x - (c ⬝ᵥ x) • e ∈ S) ∧
      IsHomogeneous (X := X) exp (exp (f (Fin.last k))) e ∧
      IsHomogeneous (X := X) (fun p => -exp p) (-exp (f (Fin.last k))) c := by
  obtain ⟨M, hM⟩ := hSf
  obtain ⟨M', hM'⟩ := hTf
  refine ⟨_, _, isDualBasis_of_isFrameMatrix hST hM hM',
    hT.isHomogeneous_of_comp_eq_single hM' (hM'.col_mem _) (funext fun l => ?_),
    hS.isHomogeneous_of_frame_equation hM _⟩
  show M'.submatrix f id l (Fin.last k) = _
  rw [hM'.1, one_apply, Pi.single_apply]

end Stable

variable {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (U : ChartSet n)

/-- The torus keeps the members of the universal chain. -/
theorem isTorusStable_member (k : ℕ) :
    IsTorusStable (X := chartDiagram hn d w) (torusWeight d w) U
      ((chartChain hn U).member k) := by
  show Submodule.coordMap (chartCoaction hn d w U).toRingHom _ = _
  rw [← member_map, (chartCoaction_spec hn d w U).1, member_scale, member_map]
  rfl

/-- **The members of the universal chain contain the weight components of their vectors.** -/
theorem component_mem_member {k : ℕ} {v : Fin 2 × Fin N → chartOverlap hn U}
    (hv : v ∈ (chartChain hn U).member k) (η : ℤ) :
    (fun p => (chartCoaction hn d w U (v p)).coeff (η - torusWeight d w p)) ∈
      (chartChain hn U).member k :=
  (isTorusStable_member hn d w U k).component_mem hv η

/-- **The columns of frame matrices are homogeneous.** -/
theorem isHomogeneous_of_comp_eq_single {k : ℕ} {f : Fin k → Fin 2 × Fin N}
    {M : Matrix (Fin 2 × Fin N) (Fin k) (chartOverlap hn U)}
    (hM : ((chartChain hn U).member k).IsFrameMatrix f M)
    {v : Fin 2 × Fin N → chartOverlap hn U} (hv : v ∈ (chartChain hn U).member k) {i : Fin k}
    (hvi : v ∘ f = Pi.single i 1) :
    IsHomogeneous (X := chartDiagram hn d w) (torusWeight d w) (torusWeight d w (f i)) v :=
  (isTorusStable_member hn d w U k).isHomogeneous_of_comp_eq_single hM hv hvi

/-- **The equations of a member at a frame are homogeneous.** -/
theorem isHomogeneous_of_frame_equation {k : ℕ} {f : Fin k → Fin 2 × Fin N}
    {M : Matrix (Fin 2 × Fin N) (Fin k) (chartOverlap hn U)}
    (hM : ((chartChain hn U).member k).IsFrameMatrix f M) (p : Fin 2 × Fin N) :
    IsHomogeneous (X := chartDiagram hn d w) (fun q => -torusWeight d w q) (-torusWeight d w p)
      (Pi.single p (1 : chartOverlap hn U) -
        ∑ r, M p r • Pi.single (f r) (1 : chartOverlap hn U)) :=
  (isTorusStable_member hn d w U k).isHomogeneous_of_frame_equation hM p

/-- **Every step of the universal chain has a homogeneous basis.** -/
theorem exists_isStepBasis_homogeneous {k : ℕ} (hk : k < n) :
    ∃ (c e : Fin 2 × Fin N → chartOverlap hn U) (η : ℤ), IsStepBasis (chartChain hn U) k c e ∧
      IsHomogeneous (X := chartDiagram hn d w) (torusWeight d w) η e ∧
      IsHomogeneous (X := chartDiagram hn d w) (fun p => -torusWeight d w p) (-η) c := by
  obtain ⟨v, hv⟩ := U.2
  have hL := (isUniversalFor_chartChain hn U).1 _ (Finset.mem_image_of_mem (wordFrame hn) hv)
  obtain ⟨c, e, h, he, hc⟩ := exists_dualBasis_homogeneous
    (isTorusStable_member hn d w U k) (isTorusStable_member hn d w U (k + 1))
    ((chartChain hn U).member_mono k.le_succ) (f := wordFrame hn v ⟨k + 1, by omega⟩)
    (by rw [member_eq_space _ (k := k) (by omega)]; exact hL ⟨k, by omega⟩)
    (by rw [member_eq_space _ (k := k + 1) (by omega)]; exact hL ⟨k + 1, by omega⟩)
  exact ⟨c, e, _, h, he, hc⟩

end CautisKamnitzer
