/-
The induction on the number of pairs of basepoints.
-/
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FloerAnalysis.BP.RigidDescent
import Canon.Lemmas.FloerAnalysis.BP.RigidInvariance
import Canon.Lemmas.FloerAnalysis.BP.TensorForm

/-!
# The induction on pairs of basepoints

A rigid diagram with further points reaches the tensor form of exponent `n` when moves join it to
a nice diagram with that form.  If every diagram of some class with several basepoints is joined
by moves to a free stabilisation of one of that class, and every free stabilisation of a nice
diagram is joined by moves to a nice diagram doubled from it, then all diagrams of the class
reach the tensor form, with exponent one less than the number of their basepoints, as soon as
those with one basepoint do.

## Main results

* `FloerAnalysis.BP.exists_finset_of_moves`: chains of moves from rigid diagrams.
* `FloerAnalysis.BP.reachesTensorForm_of_reduction`: the induction.
* `FloerAnalysis.BP.exists_equivalent_shift_tensor`: the comparison of any two copies.
-/

open Set Relation
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

open GridConcordance

variable {C₁ : FilteredComplex} {n : ℕ}

/-- Every region without a basepoint is a bigon or a square. -/
def IsNiceForW (D : PointedDiagram) : Prop :=
  Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w)

/-- A move keeps the further points finite. -/
theorem finite_of_isMove {P Q : Σ E : PointedDiagram, Set E.Surface} (h : MoveStep P Q)
    (hP : P.2.Finite) : Q.2.Finite := by
  rcases h with ⟨e, -, he⟩ | ⟨e, -, he, -⟩ | ⟨e, -, he, -⟩ | ⟨-, -, -, -, f, -, -, -, -, -, -, -,
    -, -, -, he⟩ | ⟨p, -, -, -, f, hp, -, hsrc, -, -, -, -, -, -, -, he⟩
  · exact he ▸ hP.image e
  · exact he ▸ hP.image e
  · exact he ▸ hP.image e
  · exact he ▸ hP.image f
  · refine (he ▸ hP : (f '' Q.2).Finite).of_finite_image (f.injOn.mono fun x hx => ?_)
    rw [hsrc]
    exact fun hxp => hp (Or.inr ((mem_singleton_iff.1 hxp) ▸ hx))

/-- **Chains of moves from a rigid diagram** end at rigid diagrams with equivalent complexes. -/
theorem exists_finset_of_moves (I : MoveInputs) {D : PointedDiagram} {z : Finset D.Surface}
    (hD : IsRigid D z) {Q : Σ E : PointedDiagram, Set E.Surface}
    (h : ReflTransGen MoveStep ⟨D, (z : Set D.Surface)⟩ Q) :
    ∃ z' : Finset Q.1.Surface, (z' : Set Q.1.Surface) = Q.2 ∧ IsRigid Q.1 z' ∧
      AreEquivalentForAllData ⟨D, z⟩ ⟨Q.1, z'⟩ := by
  induction h with
  | refl => exact ⟨z, rfl, hD, areEquivalentForAllData_refl I hD.isFiltered⟩
  | @tail Q R _ hstep ih =>
    obtain ⟨y, hy, hQ, heq⟩ := ih
    have hfin : R.2.Finite := finite_of_isMove hstep (hy ▸ y.finite_toSet)
    have hm : PointedDiagram.IsMove Q.1 (y : Set Q.1.Surface) R.1
        (hfin.toFinset : Set R.1.Surface) := by
      rw [hy, hfin.coe_toFinset]
      exact hstep
    have hR := hQ.of_isMove hm
    exact ⟨hfin.toFinset, hfin.coe_toFinset, hR, heq.trans I
      (areEquivalentForAllData_of_isMove I (P := ⟨Q.1, y⟩) (Q := ⟨R.1, hfin.toFinset⟩)
        hQ.isFiltered hR.isFiltered hm)⟩

/-- Moves join the diagram to a nice one with at least two circles in each family and with the
tensor form of exponent `n`. -/
def ReachesTensorForm (P : Σ E : PointedDiagram, Set E.Surface) (C₁ : FilteredComplex) (n : ℕ) :
    Prop :=
  ∃ G : MarkedDiagram, ReflTransGen MoveStep P ⟨G.1, (G.2 : Set G.1.Surface)⟩ ∧
    2 ≤ G.1.d ∧ ClassesJoin G.1 G.2 ∧ IsNiceForW G.1 ∧ HasTensorForm G C₁ n

/-- A diagram joined by moves to one that reaches the form reaches it. -/
theorem ReachesTensorForm.of_moves {P Q : Σ E : PointedDiagram, Set E.Surface}
    (h : ReflTransGen MoveStep P Q) (hQ : ReachesTensorForm Q C₁ n) :
    ReachesTensorForm P C₁ n :=
  let ⟨G, hG, h'⟩ := hQ
  ⟨G, h.trans hG, h'⟩

/-- Every free stabilisation of a rigid nice diagram with at least two circles in each family is
joined by moves to such a diagram doubled from it. -/
def DoublesNiceDiagrams : Prop :=
  ∀ G : MarkedDiagram, IsRigid G.1 G.2 → 2 ≤ G.1.d → ClassesJoin G.1 G.2 → IsNiceForW G.1 →
    ∀ q ∈ G.2, ∀ (ψ : ℂ → G.1.Surface) (O : Set ℂ)
      (h : IsFreeDisc G.1 (G.2 : Set G.1.Surface) q ψ O),
      ∃ F : MarkedDiagram,
        ReflTransGen MoveStep ⟨h.stabilised, newPoints ψ (G.2 : Set G.1.Surface) q⟩
          ⟨F.1, (F.2 : Set F.1.Surface)⟩ ∧
        2 ≤ F.1.d ∧ ClassesJoin F.1 F.2 ∧ IsNiceForW F.1 ∧ IsDoubling G F

/-- **One pair of basepoints more.**  A rigid free stabilisation of a diagram that reaches the
form reaches it with one exponent more. -/
theorem ReachesTensorForm.stabilised (I : MoveInputs) (hdouble : DoublesNiceDiagrams)
    (h0 : Nonempty (degreeHomology C₁ 0 ≃ₗ[ZMod 2] ZMod 2))
    (hne : ∀ e, e ≠ 0 → Subsingleton (degreeHomology C₁ e))
    {D : PointedDiagram} {z : Finset D.Surface} {p : D.Surface} {ψ : ℂ → D.Surface} {O : Set ℂ}
    (hz : IsFurtherPoints D z) (hp : p ∈ z) (h : IsFreeDisc D (z : Set D.Surface) p ψ O)
    {z' : Finset D.Surface} (hz' : (z' : Set D.Surface) = newPoints ψ (z : Set D.Surface) p)
    (hR : IsRigid h.stabilised z') (hD : ReachesTensorForm ⟨D, (z : Set D.Surface)⟩ C₁ n) :
    ReachesTensorForm ⟨h.stabilised, newPoints ψ (z : Set D.Surface) p⟩ C₁ (n + 1) := by
  obtain ⟨G, hG, hdG, hjG, hnG, hform⟩ := hD
  obtain ⟨y, hy, hGR, -⟩ := exists_finset_of_moves I (hR.of_stabilised h hp hz') hG
  obtain rfl : y = G.2 := Finset.coe_injective hy
  obtain ⟨hfur, q, hq, hjoin⟩ := exists_stabilisationsJoined_of_moves hz hG hp
  obtain ⟨χ, O', hχ, -⟩ := hfur.exists_disc hq Filter.univ_mem
  obtain ⟨F, hF, hdF, hjF, hnF, hd⟩ := hdouble G hGR hdG hjG hnG q hq χ O' hχ
  have hchain := (hjoin h hχ).trans hF
  rw [← hz'] at hchain
  obtain ⟨y', hy', hFR, -⟩ := exists_finset_of_moves I hR hchain
  obtain rfl : y' = F.2 := Finset.coe_injective hy'
  refine ⟨F, hz' ▸ hchain, hdF, hjF, hnF, hform.of_isDoubling I h0 hne hFR.isFiltered hjF hd⟩

/-- Every rigid diagram of the class with several basepoints is joined by moves to a free
stabilisation of a diagram of the class with one basepoint fewer. -/
def ReducesPairs (InClass : ∀ D : PointedDiagram, Set D.Surface → Prop) : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface), InClass D z → IsRigid D z → 2 ≤ D.k →
    ∃ (E : PointedDiagram) (y : Finset E.Surface) (q : E.Surface) (χ : ℂ → E.Surface) (O : Set ℂ)
      (h : IsFreeDisc E (y : Set E.Surface) q χ O),
      q ∈ y ∧ IsFurtherPoints E y ∧ InClass E y ∧ E.k + 1 = D.k ∧
      ReflTransGen MoveStep ⟨D, (z : Set D.Surface)⟩
        ⟨h.stabilised, newPoints χ (y : Set E.Surface) q⟩

/-- **The induction.**  If the rigid diagrams of the class with one basepoint reach the form of
exponent zero, those with `n + 1` reach that of exponent `n`. -/
theorem reachesTensorForm_of_reduction (I : MoveInputs) (hdouble : DoublesNiceDiagrams)
    {InClass : ∀ D : PointedDiagram, Set D.Surface → Prop} (hred : ReducesPairs InClass)
    (h0 : Nonempty (degreeHomology C₁ 0 ≃ₗ[ZMod 2] ZMod 2))
    (hne : ∀ e, e ≠ 0 → Subsingleton (degreeHomology C₁ e))
    (hbase : ∀ (D : PointedDiagram) (z : Finset D.Surface), InClass D z → IsRigid D z →
      D.k = 1 → ReachesTensorForm ⟨D, (z : Set D.Surface)⟩ C₁ 0) :
    ∀ (n : ℕ) (D : PointedDiagram) (z : Finset D.Surface), InClass D z → IsRigid D z →
      D.k = n + 1 → ReachesTensorForm ⟨D, (z : Set D.Surface)⟩ C₁ n := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    intro D z hc hD hk
    obtain ⟨E, y, q, χ, O, h, hq, hy, hcE, hkE, hchain⟩ := hred D z hc hD (by omega)
    obtain ⟨y', hy', hS, -⟩ := exists_finset_of_moves I hD hchain
    exact .of_moves hchain (ReachesTensorForm.stabilised I hdouble h0 hne hy hq h hy' hS
      (ih E y hcE (hS.of_stabilised h hq hy') (by omega)))

/-- A rigid diagram that reaches the form has it. -/
theorem ReachesTensorForm.hasTensorForm (I : MoveInputs)
    (h0 : Nonempty (degreeHomology C₁ 0 ≃ₗ[ZMod 2] ZMod 2))
    (hne : ∀ e, e ≠ 0 → Subsingleton (degreeHomology C₁ e))
    {D : PointedDiagram} {z : Finset D.Surface} (hD : IsRigid D z) (hj : ClassesJoin D z)
    (h : ReachesTensorForm ⟨D, (z : Set D.Surface)⟩ C₁ n) : HasTensorForm ⟨D, z⟩ C₁ n := by
  obtain ⟨G, hG, -, hjG, -, hform⟩ := h
  obtain ⟨y, hy, -, heq⟩ := exists_finset_of_moves I hD hG
  obtain rfl : y = G.2 := Finset.coe_injective hy
  exact hform.of_areEquivalent I h0 hne hD.isFiltered hj hjG heq

/-- A copy shifted in the Maslov grading is a copy. -/
theorem isHatComplex_shift {D : PointedDiagram}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {z : Finset D.Surface} {C : FilteredComplex} (h : IsHatComplex D J z C) (m : ℤ) :
    IsHatComplex D J z (shift C m 0) := by
  obtain ⟨e, hM, hA, hd⟩ := h
  refine ⟨e, fun x y k hk => ?_, fun x y φ c f hw hz => ?_, hd⟩
  · change C.maslov x + m - (C.maslov y + m) = k
    rw [add_sub_add_right_eq_sub]
    exact hM x y k hk
  · change C.level (e.symm x) + 0 - (C.level (e.symm y) + 0) = _
    rw [add_zero, add_zero]
    exact hA x y φ c f hw hz

/-- **The comparison.**  Two diagrams with the forms of exponents `n` and zero for one normalised
complex satisfy the conclusion of the theorem on extra basepoints. -/
theorem exists_equivalent_shift_tensor {D D' : PointedDiagram} {z : Finset D.Surface}
    {z' : Finset D'.Surface} (h0 : Nonempty (degreeHomology C₁ 0 ≃ₗ[ZMod 2] ZMod 2))
    (hne : ∀ e, e ≠ 0 → Subsingleton (degreeHomology C₁ e))
    (hD : HasTensorForm ⟨D, z⟩ C₁ n) (hD' : HasTensorForm ⟨D', z'⟩ C₁ 0)
    (data : AnalyticData D) (data' : AnalyticData D') :
    ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' →
        (∃ C, IsHatComplex D J z C) ∧
        (∃ C', IsHatComplex D' J' z' C' ∧
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
          ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
        ∀ C C', IsHatComplex D J z C → IsHatComplex D' J' z' C' →
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
          ∃ m a : ℤ,
            C.Equivalent (shift (C'.tensor (vPower n)) m a) ∧
            (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + m) (s + a) ≃ₗ[ZMod 2]
              GradedModule.GradedTensor (ZMod 2)
                (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => n) p.1
                  fun _ => (p.2 : ℚ)) (e, s))) ∧
            ∀ e : ℤ, Nonempty (degreeHomology C (e + m) ≃ₗ[ZMod 2]
              degreeHomology (vPower n) e) := by
  refine ⟨_, _, hD data, hD' data', fun J J' hJ hJ' => ?_⟩
  -- the homology of a shift of the normalised complex sits in the degree of the shift
  have hdeg : ∀ (C : FilteredComplex) (m a : ℤ), C.Equivalent (shift C₁ m a) →
      Nonempty (degreeHomology C m ≃ₗ[ZMod 2] ZMod 2) ∧
      ∀ e, e ≠ m → Subsingleton (degreeHomology C e) := fun C m a h => by
    have hiso : ∀ e, Nonempty (degreeHomology C (e + m) ≃ₗ[ZMod 2] degreeHomology C₁ e) :=
      fun e => by
        obtain ⟨φ⟩ := nonempty_degreeHomology_equiv_of_equivalent h (e + m)
        obtain ⟨χ⟩ := nonempty_degreeHomology_shift_equiv C₁ m a e
        exact ⟨φ.trans χ⟩
    refine ⟨?_, fun e he => ?_⟩
    · obtain ⟨φ⟩ := hiso 0
      obtain ⟨χ⟩ := h0
      rw [zero_add] at φ
      exact ⟨φ.trans χ⟩
    · obtain ⟨φ⟩ := hiso (e - m)
      rw [sub_add_cancel] at φ
      have := hne (e - m) (sub_ne_zero.2 he)
      exact φ.toEquiv.subsingleton
  have hzero : ∀ C, IsShiftedPower C₁ 0 C → ∃ m a : ℤ, C.Equivalent (shift C₁ m a) :=
    fun C ⟨m, a, h⟩ => ⟨m, a, h.trans (equivalent_shiftComplex (tensor_wPower_zero C₁) m a)⟩
  refine ⟨hJ.1, ?_, fun C C' hC hC' hC'0 => ?_⟩
  · obtain ⟨C', hC'⟩ := hJ'.1
    obtain ⟨m, a, h⟩ := hzero C' (hJ'.2 C' hC')
    have hs : (shift C' (-m) 0).Equivalent (shift C₁ 0 a) := by
      have := (equivalent_shiftComplex h (-m) 0).trans (equivalent_shift_shift C₁ m a (-m) 0)
      rwa [add_neg_cancel, add_zero] at this
    exact ⟨_, isHatComplex_shift hC' (-m), hdeg _ 0 a hs⟩
  · obtain ⟨m', a', h'⟩ := hzero C' (hJ'.2 C' hC')
    obtain rfl : m' = 0 := by
      by_contra hcon
      obtain ⟨φ⟩ := hC'0
      have := (hdeg C' m' a' h').2 0 (Ne.symm hcon)
      have : Subsingleton (ZMod 2) := φ.symm.toEquiv.subsingleton
      exact false_of_nontrivial_of_subsingleton (ZMod 2)
    have hne' : ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e) := (hdeg C' 0 a' h').2
    have hback : IsShiftedPower C' 0 C₁ :=
      isShiftedPower_zero (m := 0) (a := -a')
        (((equivalent_shift_shift C₁ 0 a' 0 (-a')).trans
          (equivalent_of_entries (C := shift C₁ (0 + 0) (a' + -a')) (C' := C₁)
            (Equiv.refl C₁.Generator)
            (fun x => by change C₁.maslov x = C₁.maslov x + (0 + 0); ring)
            (fun x => by change C₁.level x = C₁.level x + (a' + -a'); ring)
            fun _ _ => rfl)).symm.trans (equivalent_shiftComplex h'.symm 0 (-a')))
    obtain ⟨m, a, h⟩ : IsShiftedPower C' (0 + n) C := hback.add (hJ.2 C hC)
    rw [zero_add] at h
    exact ⟨m, a, h, nonempty_associatedGradedHomology_of_equivalent_tensor h,
      nonempty_degreeHomology_of_equivalent_tensor h hC'0 hne'⟩

end FloerAnalysis.BP

end
