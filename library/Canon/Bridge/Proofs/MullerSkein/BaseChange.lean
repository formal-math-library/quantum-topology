import Canon.Bridge.Proofs.MullerSkein.CoefficientChange
import Canon.Bridge.Proofs.MullerSkein.Value
import Canon.Lemmas.Skein.MullerBaseChangeRing

/-!
# The comparison map under a change of coefficients

Two algebra homomorphisms from the Muller algebras to the skein algebras, over two rings of
coefficients, correspond under a homomorphism of the rings when the change of coefficients carries
the image of every link to the image of that link. If the first one is bijective, so is the second,
because the relations of the second skein algebra come from those of the first.

## Main results

* `Canon.MarkedSurface.bijective_of_baseChange`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier)
  {R₀ R : Type*} [CommRing R₀] [CommRing R] {v₀ : R₀ˣ} {v : Rˣ} (f : R₀ →+* R)
  (hf : f v₀ = v)

variable {P : Set S.carrier} (ψ₀ : MullerAlgebra S R₀ v₀ →ₐ[R₀]
    _root_.Skein.MullerSkein o P R₀ (v₀ ^ 2))
  (ψ : MullerAlgebra S R v →ₐ[R] _root_.Skein.MullerSkein o P R (v ^ 2))

include hf in
/-- If the comparison map over the first ring is bijective, so is the one over the second. -/
theorem bijective_of_baseChange (h₀ : Function.Bijective ψ₀)
    (hψ : ∀ L, _root_.Skein.MullerSkein.baseChange o P f
      (_root_.Skein.MullerSkein.map_val_sq f hf)
      (ψ₀ (MullerAlgebra.mk R₀ v₀ L)) = ψ (MullerAlgebra.mk R v L)) :
    Function.Bijective ψ := by
  set hq := _root_.Skein.MullerSkein.map_val_sq f hf
  obtain ⟨Φ, hΦs, hΦ⟩ := MullerAlgebra.exists_coeffChange S f hf
  have hcomm : ∀ y, ψ (Φ y) =
      _root_.Skein.MullerSkein.baseChange o P f hq (ψ₀ y) := fun y => by
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R₀ (mullerRelation S R₀ v₀) y
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, hΦs, map_one, map_smul, map_smul,
        map_one, map_one, map_smulₛₗ, _root_.Skein.MullerSkein.baseChange_one]
    | grade1 L => exact (congrArg ψ (hΦ L)).trans (hψ L).symm
    | mul a b ha hb =>
      simp only [map_mul, _root_.Skein.MullerSkein.baseChange_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hspan : ∀ y, y ∈ Submodule.span R (Set.range Φ) := fun y => by
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (mullerRelation S R v) y
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, map_one Φ⟩)
    | grade1 L => exact Submodule.subset_span ⟨_, hΦ L⟩
    | mul a b ha hb =>
      rw [map_mul]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨x, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨y, rfl⟩
          exact Submodule.subset_span ⟨x * y, map_mul Φ x y⟩
        · simp
        · intro p q _ _ hp hq
          rw [mul_add]
          exact add_mem hp hq
        · intro r p _ hp
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ r hp
      · simp
      · intro p q _ _ hp hq
        rw [add_mul]
        exact add_mem hp hq
      · intro r p _ hp
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ r hp
    | add a b ha hb =>
      rw [map_add]
      exact add_mem ha hb
  refine ⟨?_, fun x => ?_⟩
  · let e := (AlgEquiv.ofBijective ψ₀ h₀).symm
    let π : (_root_.Skein.StatedTangle.Class (𝓡∂ 2) P Unit →₀ R₀) →ₗ[R₀]
        _root_.Skein.MullerSkein o P R₀ (v₀ ^ 2) :=
      (_root_.Skein.mullerSubmodule o P R₀ (v₀ ^ 2)).mkQ
    let K : (_root_.Skein.StatedTangle.Class (𝓡∂ 2) P Unit →₀ R) →ₗ[R]
        MullerAlgebra S R v :=
      Finsupp.linearCombination R fun c => Φ (e (π (Finsupp.single c 1)))
    have hK : ∀ g, K (Finsupp.mapRange.linearMap f.toSemilinearMap g) =
        Φ (e (π g)) := fun g => by
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g g' hg hg' =>
        simp only [map_add, hg, hg']
      | single c r =>
        have hr : (Finsupp.single c r : _root_.Skein.StatedTangle.Class (𝓡∂ 2)
            P Unit →₀ R₀) = r • Finsupp.single c 1 := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
          Finsupp.linearCombination_single, hr]
        exact (hΦs r _).symm.trans (congrArg Φ (by rw [map_smul π, map_smul e]))
    have hle : _root_.Skein.mullerSubmodule o P R (v ^ 2) ≤ K.ker := by
      have hinv := _root_.Skein.MullerSkein.map_units_inv_eq f hq
      have h0 : ∀ g ∈ _root_.Skein.mullerSubmodule o P R₀ (v₀ ^ 2), ∀ g',
          Finsupp.mapRange.linearMap f.toSemilinearMap g = g' → g' ∈ K.ker := fun g hg g' hg' => by
        have hπ : π g = 0 := (Submodule.Quotient.mk_eq_zero _).2 hg
        rw [LinearMap.mem_ker, ← hg', hK, hπ, map_zero, map_zero]
      refine Submodule.span_le.2 ?_
      rintro _ ((⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩)
      · exact h0 _ (Submodule.subset_span (Or.inl (Or.inl ⟨Tp, T0, Ti, h, rfl⟩))) _
          (_root_.Skein.MullerSkein.mapRange_single_sub_smul_sub_smul f _ _ _ hq hinv)
      · exact h0 _ (Submodule.subset_span (Or.inl (Or.inr ⟨T, T', h, rfl⟩))) _
          (_root_.Skein.MullerSkein.mapRange_single_add_smul f _ _
            (by rw [map_add, map_mul, map_mul, hq, hinv]))
      · exact h0 _ (Submodule.subset_span (Or.inr ⟨T, T', h, rfl⟩)) _
          ((Finsupp.mapRange_single (f := f) (hf := map_zero f)).trans
            (congrArg (Finsupp.single _) (map_one f)))
    let χ : _root_.Skein.MullerSkein o P R (v ^ 2) →ₗ[R]
        MullerAlgebra S R v :=
      (_root_.Skein.mullerSubmodule o P R (v ^ 2)).liftQ K hle
    have hχ : ∀ z, χ (_root_.Skein.MullerSkein.baseChange o P f hq z) =
        Φ (e z) := fun z =>
      Submodule.Quotient.induction_on _ z fun g => hK g
    have hleft : ∀ y, χ (ψ y) = y := fun y => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (hspan y)
      · rintro _ ⟨x, rfl⟩
        rw [hcomm, hχ]
        exact congrArg Φ ((AlgEquiv.ofBijective ψ₀ h₀).symm_apply_apply x)
      · simp
      · intro p q _ _ hp hq
        rw [map_add, map_add, hp, hq]
      · intro r p _ hp
        rw [map_smul, map_smul, hp]
    exact Function.LeftInverse.injective hleft
  · induction x using _root_.Skein.MullerSkein.induction_on with
    | hmk T =>
      obtain ⟨y, hy⟩ :=
        h₀.2 (_root_.Skein.MullerSkein.mk o P R₀ (v₀ ^ 2) T)
      exact ⟨Φ y, by rw [hcomm, hy, _root_.Skein.MullerSkein.baseChange_mk]⟩
    | hzero => exact ⟨0, map_zero ψ⟩
    | hadd x x' hx hx' =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hx'
      exact ⟨a + b, map_add ψ a b⟩
    | hsmul r x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨r • a, map_smul ψ r a⟩

end Canon.MarkedSurface

end
