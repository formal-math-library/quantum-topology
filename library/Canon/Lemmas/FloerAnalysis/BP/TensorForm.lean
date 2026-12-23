/-
Diagrams whose hat complexes are shifted tensor products with powers of the complex of a pair of
basepoints.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.ALG.TensorVPower
import Canon.Lemmas.FloerAnalysis.ALG.VHomology
import Canon.Lemmas.FloerAnalysis.BP.Copies

/-!
# Diagrams with the tensor product form

Fix a filtered complex `C₁`.  A diagram with further points has the tensor form of exponent `n`
when, for all data and generic paths, copies of its hat complex exist and every one is a shift
of `C₁ ⊗ V^{⊗ n}` up to filtered homotopy equivalence.  The form is carried along equivalences
of hat complexes, and a diagram doubled from one of exponent `n` has exponent `n + 1`.

## Main results

* `FloerAnalysis.BP.HasTensorForm`: the form.
* `FloerAnalysis.BP.HasTensorForm.of_areEquivalent`: it is carried along equivalences.
* `FloerAnalysis.BP.HasTensorForm.of_isDoubling`: one pair of basepoints more.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

open GridConcordance

/-- The complex `C` is equivalent to a shift of `C₁ ⊗ V^{⊗ n}`. -/
def IsShiftedPower (C₁ : FilteredComplex) (n : ℕ) (C : FilteredComplex) : Prop :=
  ∃ m a : ℤ, C.Equivalent (shift (C₁.tensor (vPower n)) m a)

variable {C₁ C C' : FilteredComplex} {n k : ℕ}

/-- A composite of shifts is a shift. -/
theorem equivalent_shift_shift (C : FilteredComplex) (m a m' a' : ℤ) :
    (shift (shift C m a) m' a').Equivalent (shift C (m + m') (a + a')) :=
  equivalent_of_entries (C := shift (shift C m a) m' a') (C' := shift C (m + m') (a + a'))
    (Equiv.refl C.Generator)
    (fun x => by change C.maslov x + (m + m') = C.maslov x + m + m'; ring)
    (fun x => by change C.level x + (a + a') = C.level x + a + a'; ring) fun _ _ => rfl

/-- A complex equivalent to a shift of a shifted power is one itself. -/
theorem IsShiftedPower.trans (h : IsShiftedPower C₁ n C') {m a : ℤ}
    (e : C.Equivalent (shift C' m a)) : IsShiftedPower C₁ n C := by
  obtain ⟨m', a', h⟩ := h
  exact ⟨m' + m, a' + a,
    (e.trans (equivalent_shiftComplex h m a)).trans (equivalent_shift_shift _ _ _ _ _)⟩

/-- A shifted power of a shifted power is a shifted power. -/
theorem IsShiftedPower.add (h : IsShiftedPower C₁ n C') (h' : IsShiftedPower C' k C) :
    IsShiftedPower C₁ (n + k) C := by
  obtain ⟨m', a', h⟩ := h
  obtain ⟨m, a, h'⟩ := h'
  exact ⟨m' + m, a' + a,
    (h'.trans (equivalent_shiftComplex (equivalent_shift_tensor_wPower_add h k) m a)).trans
      (equivalent_shift_shift _ _ _ _ _)⟩

/-- A complex is its own power of exponent zero. -/
theorem isShiftedPower_zero {m a : ℤ} (h : C.Equivalent (shift C₁ m a)) :
    IsShiftedPower C₁ 0 C :=
  ⟨m, a, h.trans (equivalent_shiftComplex (tensor_wPower_zero C₁).symm _ _)⟩

/-- The top degree of a power of `V` has homology. -/
theorem not_subsingleton_degreeHomology_vPower (n : ℕ) :
    ¬ Subsingleton (degreeHomology (vPower n) 0) := by
  intro h
  obtain ⟨b, hb⟩ : ∃ b : (vPower n).Generator, (vPower n).maslov b = 0 :=
    ⟨fun _ => false, by change -((lowCount fun _ : Fin n => false : ℕ) : ℤ) = 0; simp [lowCount]⟩
  have hd : (vPower n).d = 0 := rfl
  have hv : Finsupp.single b (1 : ZMod 2) ∈ (vPower n).grading 0 ⊓ LinearMap.ker (vPower n).d :=
    ⟨Finsupp.single_mem_supported _ _ hb, by simp [hd]⟩
  have h0 := (Submodule.Quotient.subsingleton_iff.1 h).ge (x := ⟨_, hv⟩) trivial
  simp [hd] at h0

/-- A shifted power of a complex with the homology of the sphere has homology. -/
theorem IsShiftedPower.exists_not_subsingleton (h : IsShiftedPower C₁ n C)
    (h0 : Nonempty (degreeHomology C₁ 0 ≃ₗ[ZMod 2] ZMod 2))
    (hne : ∀ e, e ≠ 0 → Subsingleton (degreeHomology C₁ e)) :
    ∃ e, ¬ Subsingleton (degreeHomology C e) := by
  obtain ⟨m, a, h⟩ := h
  obtain ⟨φ⟩ := nonempty_degreeHomology_of_equivalent_tensor h h0 hne 0
  exact ⟨0 + m, fun hs => not_subsingleton_degreeHomology_vPower n
    φ.symm.toEquiv.subsingleton⟩

/-- For all data and generic paths the hat complex has a copy and every copy is a shifted power
of `C₁` of exponent `n`. -/
def HasTensorForm (P : MarkedDiagram) (C₁ : FilteredComplex) (n : ℕ) : Prop :=
  ∀ data : AnalyticData P.1, data.HoldsForGenericPath fun J =>
    (∃ C, IsHatComplex P.1 J P.2 C) ∧ ∀ C, IsHatComplex P.1 J P.2 C → IsShiftedPower C₁ n C

/-- The hat complex of `F` is that of `G` tensored with `V`: for generic paths each copy of the
latter gives a copy of the former, equivalent to a shift of the tensor product. -/
def IsDoubling (G F : MarkedDiagram) : Prop :=
  ∀ (data : AnalyticData G.1) (data' : AnalyticData F.1),
    ∃ Q Q', data.HoldsForGenericPath Q ∧ data'.HoldsForGenericPath Q' ∧
      ∀ J J', Q J → Q' J' → ∀ C, IsHatComplex G.1 J G.2 C →
        ∃ C', IsHatComplex F.1 J' F.2 C' ∧ IsShiftedPower C 1 C'

variable {P Q G F : MarkedDiagram}

/-- A path whose hat complex is equivalent to one with a copy that is a shifted power has
copies, and all of them are shifted powers. -/
theorem exists_and_forall_isShiftedPower
    {J : ℝ → ∀ x : SymmetricProductSpace P.1.Surface P.1.d,
      TangentSpace 𝓘(ℝ, Fin P.1.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin P.1.d → ℂ) x}
    {J' : ℝ → ∀ x : SymmetricProductSpace Q.1.Surface Q.1.d,
      TangentSpace 𝓘(ℝ, Fin Q.1.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.1.d → ℂ) x}
    (heq : AreHatEquivalent P.1 J P.2 Q.1 J' Q.2) (hP : IsFiltered P)
    (hjP : ClassesJoin P.1 P.2) (hjQ : ClassesJoin Q.1 Q.2)
    (h0 : Nonempty (degreeHomology C₁ 0 ≃ₗ[ZMod 2] ZMod 2))
    (hne : ∀ e, e ≠ 0 → Subsingleton (degreeHomology C₁ e))
    (hC' : IsHatComplex Q.1 J' Q.2 C') (hp : IsShiftedPower C₁ n C') :
    (∃ C, IsHatComplex P.1 J P.2 C) ∧
      ∀ C, IsHatComplex P.1 J P.2 C → IsShiftedPower C₁ n C := by
  refine ⟨exists_isHatComplex_of_areEquivalent heq hP.2 hjP hjQ hC'
    (hp.exists_not_subsingleton h0 hne), fun C hC => ?_⟩
  obtain ⟨m, a, e⟩ := exists_equivalent_shift_of_areEquivalent heq hP.2 hjP hjQ hC hC'
  exact hp.trans e

/-- **The tensor form is carried along equivalences.** -/
theorem HasTensorForm.of_areEquivalent (h : HasTensorForm Q C₁ n) (I : MoveInputs)
    (h0 : Nonempty (degreeHomology C₁ 0 ≃ₗ[ZMod 2] ZMod 2))
    (hne : ∀ e, e ≠ 0 → Subsingleton (degreeHomology C₁ e)) (hP : IsFiltered P)
    (hjP : ClassesJoin P.1 P.2) (hjQ : ClassesJoin Q.1 Q.2) (he : AreEquivalentForAllData P Q) :
    HasTensorForm P C₁ n := fun data => by
  obtain ⟨data'⟩ := I.nonempty_data Q.1
  obtain ⟨A, A', ⟨S, hS, hdense, hmem⟩, hA', heq⟩ := he data data'
  obtain ⟨J', hJ', ⟨C', hC'⟩, hform⟩ := I.meet Q.1 data' A' _ hA' (h data')
  exact ⟨S, hS, hdense, fun J hJ => exists_and_forall_isShiftedPower
    (heq _ J' (hmem J hJ) hJ') hP hjP hjQ h0 hne hC' (hform C' hC')⟩

/-- **One pair of basepoints more.** -/
theorem HasTensorForm.of_isDoubling (h : HasTensorForm G C₁ n) (I : MoveInputs)
    (h0 : Nonempty (degreeHomology C₁ 0 ≃ₗ[ZMod 2] ZMod 2))
    (hne : ∀ e, e ≠ 0 → Subsingleton (degreeHomology C₁ e))
    (hF : IsFiltered F) (hjF : ClassesJoin F.1 F.2) (hd : IsDoubling G F) :
    HasTensorForm F C₁ (n + 1) := fun data' => by
  obtain ⟨data⟩ := I.nonempty_data G.1
  obtain ⟨A, A', hA, hA', hdouble⟩ := hd data data'
  obtain ⟨J, hJ, ⟨C, hC⟩, hform⟩ := I.meet G.1 data A _ hA (h data)
  obtain ⟨B, B', ⟨S, hS, hdense, hmem⟩, hB', heq⟩ := areEquivalentForAllData_refl I hF data' data'
  obtain ⟨J', hJ', hBJ'⟩ := I.meet F.1 data' A' B' hA' hB'
  obtain ⟨C', hC', hp⟩ := hdouble J J' hJ hJ' C hC
  exact ⟨S, hS, hdense, fun K hK => exists_and_forall_isShiftedPower
    (heq _ J' (hmem K hK) hBJ') hF hjF hjF h0 hne hC' ((hform C hC).add hp)⟩

end FloerAnalysis.BP

end
