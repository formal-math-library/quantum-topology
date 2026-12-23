/-
Tests for the μ-index and for finite nets.
-/
import Canon.ConformalNet.MuIndex
import Canon.ConformalNet.Net.Sanity
import Canon.ConformalNet.Axioms.Sanity
import Canon.Lemmas.ConformalNet.MuIndexStandardForm
import Canon.Lemmas.ConformalNet.Reverse
import Canon.Lemmas.ConformalNet.SmallActions
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantFinite
import Canon.Lemmas.FurtherNotions.FockNet.Dualizable
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFiniteNet
import Canon.Lemmas.VonNeumann.MinimalIndex
import Canon.Lemmas.VonNeumann.MinimalIndexKosaki
import Canon.Models.FurtherNotions.ConformalNets.InnerNet
import Canon.Models.FurtherNotions.ConformalNets.PairNetIndex

/-!
# Tests for the μ-index and for finite nets

* The four intervals cut the upper half without gap or overlap.
* The trivial net has μ-index `1` and is finite. So is the Fock net, in which a smaller interval has
  a smaller algebra.
* Any four intervals that cut any vacuum circle compute the μ-index of a conformal net, and so does
  every standard form. It is the least value of Kosaki's index `E⁻¹ 1`, which is defined by
  operator-valued weights.
* The μ-index is at least `1`. Isomorphic nets have the same one, and so do a net and its opposite.
* An irreducible conformal net is finite exactly when its μ-index is.
* Finite direct sums and tensor products of finite nets are finite.
* The functions on a set, with identity maps, form a finite net exactly when the set is finite.
* All operators on `ℂ²` with transposition, where locality fails, have μ-index `∞` and are not
  finite.
* All operators on the finite sets of one-sided points form an irreducible net of μ-index `1` that
  is not conformal and not finite. On the finite sets of inner points they form one of μ-index
  `256`.
-/

noncomputable section

namespace ConformalNet.MuIndexTests

open VonNeumannAlgebra VonNeumannAlgebra.Plane SmallNets
open scoped ENNReal

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The quarters and the middle cut the upper half without gap or overlap. -/
theorem cut_upperHalf :
    upperLeft.lo = upperHalf.lo ∧ upperLeft.hi = upperMiddle.lo ∧
      upperMiddle.hi = upperRight.lo ∧ upperRight.hi = upperHalf.hi := by
  simp [upperLeft, upperMiddle, upperRight, upperHalf]

/-- The only algebra on `ℂ`. -/
theorem algebra_eq (M : VonNeumannAlgebra ℂ) : M = allOperators ℂ := by
  refine SetLike.ext fun x => ⟨fun _ => mem_allOperators x, fun _ => ?_⟩
  rw [show x = x 1 • (1 : ℂ →L[ℂ] ℂ) from ContinuousLinearMap.ext_ring (by simp)]
  exact Subfactor.smul_mem_vonNeumann _ _ (one_mem _)

/-- **A real example: the trivial net has μ-index one.** -/
theorem muIndex_trivial : Net.trivial.muIndex = 1 := by
  refine (Net.trivial.muIndex_eq ScalarBimodule.standard).trans ?_
  exact (congrArg₂ minimalIndex (algebra_eq _) (algebra_eq _)).trans
    (minimalIndex_self (H := ℂ) isFactor_allOperators)

/-- The μ-index of the transposed matrices is infinite. -/
theorem muIndex_transposeNet : transposeNet.muIndex = ⊤ := by
  refine iInf_eq_top.2 fun S => minimalIndex_eq_top_of_not_le fun h => ?_
  have hid : ∀ {J : Interval} (hl : upperHalf.lo ≤ J.lo) (hr : J.hi ≤ upperHalf.hi)
      (x : (transposeNet.alg J).Elements),
      transposeNet.map (Interval.Emb.incl hl hr) x = x := fun hl hr x => by
    refine Subtype.ext ?_
    show transposePower (reverses (Interval.Emb.incl hl hr)) x.1 = x.1
    rw [reverses_eq_false fun _ _ e => e]
    rfl
  let p : (transposeNet.alg upperHalf).Elements := ⟨first, mem_allOperators _⟩
  have hp := h (subset_generated _ (Or.inl ⟨p, congrArg S.rep
    (hid (J := upperMiddle) _ _ ⟨first, mem_allOperators _⟩)⟩))
  have hz := mem_commutant_generated_iff.1 hp
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_actions S isFactor_allOperators
    (fun w => (hz _ (Or.inl (Or.inl ⟨w, congrArg S.rep (hid (J := upperLeft) _ _ w)⟩))).1)
    (fun w => (hz _ (Or.inl (Or.inr ⟨w, congrArg (fun v => (S.right v).unop)
      (hid (J := upperLeft) _ _ w)⟩))).1)
  exact rep_ne_smul_one S (x := p) first_ne_smul_one c hc

/-- The trivial net is finite. -/
theorem isFinite_trivial : Net.trivial.IsFinite :=
  ⟨1, ![Net.trivial], Fin.forall_fin_one.2 ⟨AxiomsTests.isConformal_trivial,
    NetTests.isIrreducible_trivial, by simp [muIndex_trivial]⟩,
    NetTests.isDirectSum_self _⟩

/-- **A real example with two summands: the diagonal operators form a finite net.** -/
theorem isFinite_twoPointNet : twoPointNet.IsFinite :=
  ⟨2, ![Net.trivial, Net.trivial],
    fun i => by fin_cases i <;> exact ⟨AxiomsTests.isConformal_trivial,
      NetTests.isIrreducible_trivial, by simp [muIndex_trivial]⟩,
    NetTests.isDirectSum_twoPointNet⟩

/-- A net without locality is not finite. -/
theorem not_isFinite_transposeNet : ¬ transposeNet.IsFinite := by
  rintro ⟨n, A, hA, π, hπ, hb⟩
  let I : Interval := ⟨0, 1, one_pos⟩
  let J : Interval := ⟨1, 2, one_lt_two⟩
  let K : Interval := ⟨0, 2, two_pos⟩
  let f : Interval.Emb I K := Interval.Emb.incl le_rfl one_le_two
  let g : Interval.Emb J K := Interval.Emb.incl zero_le_one le_rfl
  have hd : Disjoint (interior f.range) (interior g.range) := by
    rw [show f.range = Set.Icc (0 : ℝ) 1 from Subtype.range_coe,
      show g.range = Set.Icc (1 : ℝ) 2 from Subtype.range_coe, interior_Icc, interior_Icc]
    exact Set.Ioo_disjoint_Ioo.2 (by norm_num)
  let x : (transposeNet.alg I).Elements := ⟨first, mem_allOperators _⟩
  let y : (transposeNet.alg J).Elements := ⟨lift, mem_allOperators _⟩
  have h : transposeNet.map f x * transposeNet.map g y =
      transposeNet.map g y * transposeNet.map f x := (hb K).1 <| funext fun i => by
    show π i K _ = π i K _
    rw [map_mul, map_mul, hπ, hπ]
    exact (hA i).1.locality f g hd _ _
  have h' : transposePower (reverses f) first * transposePower (reverses g) lift =
      transposePower (reverses g) lift * transposePower (reverses f) first :=
    congrArg Subtype.val h
  rw [reverses_eq_false fun _ _ e => e, reverses_eq_false fun _ _ e => e] at h'
  exact first_mul_lift_ne h'

/-- **The μ-index is at least one**, whatever the net. -/
theorem one_le_muIndex (A : Net) : 1 ≤ A.muIndex := by
  refine le_iInf fun S => le_iInf₂ fun E _ => le_iInf fun h => ?_
  have := h.1
  exact Subfactor.one_le_quasiBasisIndex h.2.2.2

/-- **The choice of standard form is harmless**: every one of them computes the μ-index. -/
theorem muIndex_eq_of_standardForm (A : Net) (S : StandardForm (A.alg upperHalf).alg) :
    A.muIndex = minimalIndex
      (generated (A.mirroredActions S (Interval.Emb.incl (I := upperMiddle) (J := upperHalf)
        (by norm_num [upperMiddle, upperHalf]) (by norm_num [upperMiddle, upperHalf]))))
      (generated
        (A.mirroredActions S (Interval.Emb.incl (I := upperLeft) (J := upperHalf)
          (by norm_num [upperLeft, upperHalf]) (by norm_num [upperLeft, upperHalf])) ∪
        A.mirroredActions S (Interval.Emb.incl (I := upperRight) (J := upperHalf)
          (by norm_num [upperRight, upperHalf])
          (by norm_num [upperRight, upperHalf])))).commutant :=
  A.muIndex_eq S

/-- A net and its opposite have the same μ-index. -/
theorem muIndex_reverse (A : Net) : A.reverse.muIndex = A.muIndex := A.muIndex_reverse

/-- **Isomorphic nets have the same μ-index.** -/
theorem muIndex_eq_of_equiv {A B : Net} (e : ∀ I, (A.alg I).Elements ≃⋆ₐ[ℂ] (B.alg I).Elements)
    (he : ∀ {I J : Interval} (f : Interval.Emb I J) x, e J (A.map f x) = B.map f (e I x)) :
    A.muIndex = B.muIndex := by
  have hs : ∀ {I J : Interval} (f : Interval.Emb I J) x,
      (e J).symm (B.map f x) = A.map f ((e I).symm x) := fun {I J} f x => by
    rw [StarAlgEquiv.symm_apply_eq, he, StarAlgEquiv.apply_symm_apply]
  by_cases hB : B.muIndex = ⊤
  · by_contra h
    exact h (Net.muIndex_eq_of_bijective (fun I => ((e I).symm : _ →⋆ₐ[ℂ] _))
      (fun I => (e I).symm.bijective) hs fun hA => h (hA.trans hB.symm)).symm
  · exact Net.muIndex_eq_of_bijective (fun I => (e I : _ →⋆ₐ[ℂ] _)) (fun I => (e I).bijective) he hB

/-- **The choice of intervals is harmless**: any four intervals that cut a vacuum circle compute the
μ-index of a conformal net. The circle has length `4`. -/
theorem muIndex_eq_fourArcs {A : Net} (hA : A.IsConformal) {C : Net.CircleRep A} (hC : C.IsVacuum)
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 4) (h₁ : b - a < 4)
    (h₂ : c - b < 4) (h₃ : d - c < 4) (h₄ : a + 4 - d < 4) :
    A.muIndex = minimalIndex (C.twoArcs ⟨a, b, hab⟩ ⟨c, d, hcd⟩ h₁ h₃)
      (C.twoArcs ⟨b, c, hbc⟩ ⟨d, a + 4, hda⟩ h₂ h₄).commutant :=
  (hC.minimalIndex_fourArcs hA hab hbc hcd hda h₁ h₂ h₃ h₄).symm

/-- **The μ-index by operator-valued weights**: for any four intervals that cut a vacuum circle it
is the least value of Kosaki's index `E⁻¹ 1`, whose definition has no basis. -/
theorem muIndex_eq_iInf_kosakiIndex {A : Net} (hA : A.IsConformal) {C : Net.CircleRep A}
    (hC : C.IsVacuum) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 4)
    (h₁ : b - a < 4) (h₂ : c - b < 4) (h₃ : d - c < 4) (h₄ : a + 4 - d < 4) :
    A.muIndex = ⨅ E, FurtherNotions.kosakiIndex (C.twoArcs ⟨a, b, hab⟩ ⟨c, d, hcd⟩ h₁ h₃)
      (C.twoArcs ⟨b, c, hbc⟩ ⟨d, a + 4, hda⟩ h₂ h₄).commutant E :=
  (muIndex_eq_fourArcs hA hC hab hbc hcd hda h₁ h₂ h₃ h₄).trans
    (minimalIndex_eq_iInf_kosakiIndex _ _)

/-! ### The Fock net -/

/-- **A real example: the Fock net has μ-index one.** -/
theorem muIndex_fockNet : FurtherNotions.FockNet.net.muIndex = 1 := by
  obtain ⟨p, -, hp, -⟩ := FurtherNotions.FockNet.exists_isStarProjection upperHalf
  have : Nontrivial (FurtherNotions.FockNet.net.alg upperHalf).space := by
    by_contra h
    exact hp (ContinuousLinearMap.ext fun v => (not_nontrivial_iff_subsingleton.1 h).elim _ _)
  exact FurtherNotions.ConformalNets.muIndex_eq_one_of_isTypeI FurtherNotions.FockNet.isConformal
    FurtherNotions.FockNet.isTypeI

/-- The Fock net is finite. -/
theorem isFinite_fockNet : FurtherNotions.FockNet.net.IsFinite := FurtherNotions.FockNet.isFinite

/-! ### Finite nets -/

/-- **An irreducible conformal net is finite exactly when its μ-index is.** -/
theorem isFinite_iff_muIndex_ne_top {A : Net} (hA : A.IsConformal) (hirr : A.IsIrreducible)
    [Nontrivial (A.alg upperHalf).space] : A.IsFinite ↔ A.muIndex ≠ ⊤ :=
  FurtherNotions.ConformalNets.isFinite_iff_muIndex_ne_top hA hirr

/-- **A finite direct sum of finite nets is finite.** -/
theorem isFinite_directSum {C : Net} {n : ℕ} {A : Fin n → Net} (h : C.IsDirectSum A)
    (hA : ∀ i, (A i).IsFinite) : C.IsFinite :=
  FurtherNotions.ConformalNets.isFinite_of_isDirectSum h hA

/-- **A tensor product of finite conformal nets is finite.** -/
theorem isFinite_tensorProduct {A B T : Net} (τ : Net.TensorProduct A B T) (hA : A.IsConformal)
    (hA' : A.IsFinite) (hB : B.IsConformal) (hB' : B.IsFinite) : T.IsFinite :=
  FieldTheoryResults.ConformalNets.isFinite_tensorProduct τ hA hA' hB hB'

/-- The functions on a set form a finite net exactly when the set is finite. -/
theorem isFinite_constantNet_iff (ι : Type) [DecidableEq ι] :
    (FurtherNotions.ConformalNets.constantNet ι).IsFinite ↔ Finite ι :=
  FurtherNotions.ConformalNets.isFinite_constantNet_iff ι

/-- The sequences form a conformal net that is not finite. -/
theorem isConformal_and_not_isFinite : (FurtherNotions.ConformalNets.constantNet ℕ).IsConformal ∧
    ¬ (FurtherNotions.ConformalNets.constantNet ℕ).IsFinite :=
  ⟨FurtherNotions.ConformalNets.isConformal_constantNet, fun h =>
    not_finite_iff_infinite.2 (inferInstanceAs (Infinite ℕ)) ((isFinite_constantNet_iff ℕ).1 h)⟩

/-- **A finite μ-index is not enough**: all operators on the finite sets of one-sided points form an
irreducible net of μ-index one, which is not finite because it is not conformal. -/
theorem exists_isIrreducible_not_isFinite :
    ∃ A : Net, A.IsIrreducible ∧ A.muIndex = 1 ∧ ¬ A.IsFinite :=
  ⟨PairNet.net, fun _ => isFactor_iff_isFactorB.2 isFactor_allOperators,
    FurtherNotions.PairNet.muIndex_net, FurtherNotions.PairNet.not_isFinite_net⟩

/-- **A μ-index greater than one**: all operators on the finite sets of inner points form an
irreducible net of μ-index `256`. The four cuts of the circle lie in none of the intervals, so the
operators on their `2 ^ 4` subsets commute with the algebras of all four. -/
theorem muIndex_innerNet :
    FurtherNotions.InnerNet.net.IsIrreducible ∧ FurtherNotions.InnerNet.net.muIndex = 256 :=
  ⟨fun _ => isFactor_iff_isFactorB.2 isFactor_allOperators,
    (Net.muIndex_eq (A := FurtherNotions.InnerNet.net)
      (FurtherNotions.InnerNet.sites.vacuum upperHalf)).trans
        (FurtherNotions.InnerNet.minimalIndex_quarters upperHalf upperLeft upperMiddle upperRight
          rfl rfl rfl rfl)⟩

end ConformalNet.MuIndexTests

end
