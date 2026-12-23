import Canon.Bridge.Proofs.SpinModular.Link.RefinedStatements
import Canon.Bridge.Proofs.SpinModular.Link.Stabilised
import Canon.Bridge.Proofs.SpinModular.Link.StatementFermion
import Canon.Bridge.Proofs.SpinModular.Plumbing.Exists
import Canon.Bridge.Proofs.SpinModular.Plumbing.Unitary
import Canon.Bridge.Proofs.SpinModular.Plumbing.UnitaryFermion
import Canon.Lemmas.Kirby.PositiveCores.Reorient

/-!
# The invariant of `U(N)` of plumbed manifolds

In a modular category whose simple classes are the colours of `U(N)` at level `k`, with their twists
and S-matrix, the invariant of a plumbed rational homology sphere is
`ChernSimons.unitaryPlumbingValue`: for even `k` the invariant of the spin structure of a
characteristic sublink, for odd `k` the invariant of the manifold.

## Main results

* `Canon.SpinModular.isStabilisedSpinValue_iff_eq_unitaryPlumbingValue`
* `Canon.SpinModular.isStabilisedValue_iff_eq_unitaryPlumbingValue`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.SpinModular

open _root_.SpinModular ChernSimons FurtherTheory.UnitaryPlumbing

universe v u

variable {N k : ℕ} {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsModularCategory ℂ C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
  [Fintype (SimpleClass C)] {e : SimpleClass C ≃ ↥(⋃ t, unitaryColours N k t)}
  (hdim : ∀ s, qdim ℂ s.rep = unitaryDimension N k (e s))
  (htwist : ∀ s, twistScalar ℂ s.rep = unitaryTwist N k (e s))
  (hS : ∀ s t, conj (sMatrix ℂ C s t) =
    unitarySMatrix N k (e s) (e t) / unitarySMatrix N k (weylVector N) (weylVector N))

include hdim htwist

/-- The sums over the colours of an unknot. -/
theorem sum_twist_eq_unitaryKirbySum (w : ℤ) :
    ∑ s : SimpleClass C, twistScalar ℂ s.rep ^ w * qdim ℂ s.rep ^ 2 =
      unitaryKirbySum N k (Plumbing.singleVertex w) fun _ => ⋃ t, unitaryColours N k t := by
  rw [unitaryKirbySum_singleVertex, ← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv e,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun s _ => by
    rw [htwist, hdim, mul_comm]

/-- The Gauss sums are the values of the unknots with framings `1` and `-1`. -/
theorem gaussSum_eq_unitaryKirbySum :
    TensorCat.gaussSum ℂ (TensorCat.otherTwist C) 1 =
        unitaryKirbySum N k (Plumbing.singleVertex 1) (fun _ => ⋃ t, unitaryColours N k t) ∧
      TensorCat.gaussSum ℂ (TensorCat.otherTwist C) (-1) =
        unitaryKirbySum N k (Plumbing.singleVertex (-1)) fun _ => ⋃ t, unitaryColours N k t := by
  have hmod := TensorCat.isModular_of_otherModular (k := ℂ) (C := C)
  have hp := TensorCat.otherGaussSum_eq ℂ (TensorCat.isRibbon_otherTwist C) hmod.1
  have hn := TensorCat.otherGaussSumInv_eq ℂ (TensorCat.isRibbon_otherTwist C) hmod.1
  rw [TensorCat.toOtherRibbonCategory_otherTwist] at hp hn
  rw [← hp, ← hn, ← sum_twist_eq_unitaryKirbySum hdim htwist,
    ← sum_twist_eq_unitaryKirbySum hdim htwist, gaussSum, gaussSumInv]
  constructor <;> refine Finset.sum_congr (Finset.ext fun _ => by simp) fun s _ => by simp

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {m : ℕ} {Γ : Plumbing.Graph m}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : Γ.IsPlumbingPresentation T o φ)
  (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0) {c : Fin m → ℤ}
  (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2])

include hS h

/-- **The spin invariant of `U(N)` at even level of a plumbed manifold.** -/
theorem isStabilisedSpinValue_iff_eq_unitaryPlumbingValue (hN : 0 < N) (hk : Even k)
    {deg : TensorCat.SimpleClass C → ℤˣ}
    (hdeg : ∀ s t, (e s : Fin N → ℝ) ∈ unitaryColours N k t →
      deg (TensorCat.otherSimpleClassEquiv s) = (-1) ^ t)
    {p₀ : Manifold.OrientedFrameBundle o} {σ : Manifold.SpinStructureB o p₀}
    (hσ : ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ φ T i
      ((-1) ^ c i)) {z : ℂ} :
    ReshetikhinTuraev.IsStabilisedSpinValue ℂ (TensorCat.otherTwist C) deg σ z ↔
      z = unitaryPlumbingValue N k Γ hΓ hdet c hc := by
  have hmod := TensorCat.isModular_of_otherModular (k := ℂ) (C := C)
  have hu := IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)
  obtain ⟨f, hff, hθ, hf⟩ := exists_unitary_fermion hN hk (by convert hu) hdim htwist hS hdeg
  have hf' : ∀ a : TensorCat.SimpleClass C, (β_ f.rep a.out).hom ≫ (β_ a.out f.rep).hom =
      ((deg a : ℤ) : ℂ) • 𝟙 (f.rep ⊗ a.out) := fun a => by
    obtain ⟨s, rfl⟩ := TensorCat.otherSimpleClassEquiv.surjective a
    rw [TensorCat.out_otherSimpleClassEquiv]
    exact hf s
  obtain ⟨hdeg', hJ⟩ := exists_braidingClass_of_fermion hff hθ deg hf'
  have hex : Kirby.IsSurgeryExterior ⟨L, Γ.weight⟩ T M o φ := h.2.2.isSurgeryExterior h.1.2
  have hval : ReshetikhinTuraev.IsStabilisedSpinValue ℂ (TensorCat.otherTwist C) deg σ
      (unitaryPlumbingValue N k Γ hΓ hdet c hc) := by
    obtain ⟨F, hF⟩ := exists_isGradedEvaluation (k := ℂ) (TensorCat.otherTwist C) deg
      ⟨L, Γ.weight⟩ fun i => (-1) ^ c i
    refine ⟨m, ⟨L, Γ.weight⟩, T, φ, fun i => (-1) ^ c i, F, hex, hσ, hF, ?_⟩
    have hval := eq_unitaryKirbySum_of_isGradedEvaluation e hdeg' hdim
      htwist hS h.1.1 rfl (T := fun i => unitaryColours N k (c i)) (fun i => ?_) (fun i => ?_)
      (fun i s => ?_) hF
    · obtain ⟨h1, h2⟩ := gaussSum_eq_unitaryKirbySum hdim htwist
      rw [ReshetikhinTuraev.stabilisedEvaluation, h1, h2, hval, h.2.1]
      rfl
    · rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
    · exact Set.subset_iUnion _ _
    · refine ⟨fun hs => ?_, hdeg s (c i)⟩
      obtain ⟨t, ht⟩ := Set.mem_iUnion.1 (e s).2
      have hev : Even (t - c i) := (Int.negOnePow_eq_iff _ _).1 ((hdeg s t ht).symm.trans hs)
      exact unitaryColours_congr
        ((Int.modEq_iff_dvd.2 (even_iff_two_dvd.1 hev)).symm.mul_left _) ▸ ht
  refine ⟨fun hz => ?_, fun hz => hz ▸ hval⟩
  obtain ⟨D, hD⟩ := IsAlgClosed.exists_pow_nat_eq (sphericalDim ℂ C) two_pos
  have hc' : (-1 : ℤˣ) * -1 = 1 := by decide
  have hD0 : D ≠ 0 := fun h0 => sphericalDim_ne_zero_of_isUnit_sMatrix hu (by rw [← hD, h0]; ring)
  obtain ⟨y, hy, rfl⟩ := (isStabilisedSpinValue_iff _ hD0 deg σ z).1 hz
  obtain ⟨y', hy', hyy⟩ := (isStabilisedSpinValue_iff _ hD0 deg σ _).1 hval
  rw [hyy]
  exact congrArg _ (IsClassGradedValue.unique hdeg' hJ hD (ofMul_add_self hc') (apply_planeTurn σ)
    (isClassGradedValue_of_isSpinRefinedValue hdeg' hmod hD hc' hy)
    (isClassGradedValue_of_isSpinRefinedValue hdeg' hmod hD hc' hy'))

/-- **The invariant of `U(N)` of a plumbed manifold**, from the whole Kirby colour. -/
theorem isStabilisedValue_iff_eq_unitaryKirbySum {z : ℂ} :
    ReshetikhinTuraev.IsStabilisedValue ℂ (TensorCat.otherTwist C) o z ↔
      z = unitaryKirbySum N k Γ (fun _ => ⋃ t, unitaryColours N k t) /
        (unitaryKirbySum N k (Plumbing.singleVertex 1) (fun _ => ⋃ t, unitaryColours N k t) ^
            (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
          unitaryKirbySum N k (Plumbing.singleVertex (-1)) (fun _ => ⋃ t, unitaryColours N k t) ^
            (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia) := by
  have hdeg : IsDegree ℂ (additiveDegree (C := C) fun _ : TensorCat.SimpleClass C => ()) :=
    fun _ _ _ _ => Subsingleton.elim _ _
  have hex : Kirby.IsSurgeryExterior ⟨L, Γ.weight⟩ T M o φ := h.2.2.isSurgeryExterior h.1.2
  obtain ⟨F, hF⟩ := exists_isGradedEvaluation (k := ℂ) (TensorCat.otherTwist C)
    (fun _ : TensorCat.SimpleClass C => ()) ⟨L, Γ.weight⟩ fun _ => ()
  have hval := eq_unitaryKirbySum_of_isGradedEvaluation e hdeg hdim
    htwist hS h.1.1 rfl (T := fun _ => ⋃ t, unitaryColours N k t) (fun _ => rfl)
    (fun _ => subset_rfl) (fun _ s => iff_of_true rfl (e s).2) hF
  have hst : ReshetikhinTuraev.IsStabilisedValue ℂ (TensorCat.otherTwist C) o
      (ReshetikhinTuraev.stabilisedEvaluation ℂ (TensorCat.otherTwist C) ⟨L, Γ.weight⟩ F) := by
    obtain ⟨hf, ⟨i, hi⟩, hg, ho⟩ := hex
    exact ⟨m, ⟨L, Γ.weight⟩, F, ⟨inferInstance, T, hf, i, φ, hi, hg, ho⟩, hF, rfl⟩
  obtain ⟨h1, h2⟩ := gaussSum_eq_unitaryKirbySum hdim htwist
  rw [ReshetikhinTuraev.stabilisedEvaluation, h1, h2, hval, h.2.1] at hst
  refine ⟨fun hz => ?_, fun hz => hz ▸ hst⟩
  obtain ⟨D, hD⟩ := IsAlgClosed.exists_pow_nat_eq (sphericalDim ℂ C) two_pos
  have hmod := TensorCat.isModular_of_otherModular (k := ℂ) (C := C)
  have hiff := isInvariant_iff_eq_normalisedEvaluation hmod hD hex hF
  obtain ⟨y, hy, rfl⟩ := (isStabilisedValue_iff hmod hD z).1 hz
  obtain ⟨y', hy', hyy⟩ := (isStabilisedValue_iff hmod hD _).1 hst
  rw [hyy, (hiff y).1 hy, (hiff y').1 hy']

/-- **The invariant of `U(N)` at odd level of a plumbed manifold.** -/
theorem isStabilisedValue_iff_eq_unitaryPlumbingValue (hk : Odd k) {z : ℂ} :
    ReshetikhinTuraev.IsStabilisedValue ℂ (TensorCat.otherTwist C) o z ↔
      z = unitaryPlumbingValue N k Γ hΓ hdet c hc := by
  have hcol : ∀ s, unitaryColours N k s = ⋃ t, unitaryColours N k t := fun s => by
    refine (Set.subset_iUnion _ s).antisymm
      (Set.iUnion_subset fun t => (unitaryColours_congr ?_).le)
    have hev : Even ((k : ℤ) + 1) := ((Int.odd_coe_nat k).2 hk).add_one
    exact (Int.emod_eq_zero_of_dvd ((even_iff_two_dvd.1 hev).mul_right t)).trans
      (Int.emod_eq_zero_of_dvd ((even_iff_two_dvd.1 hev).mul_right s)).symm
  rw [isStabilisedValue_iff_eq_unitaryKirbySum hdim htwist hS h, unitaryPlumbingValue,
    funext fun v => hcol (c v)]

end Canon.SpinModular

end
