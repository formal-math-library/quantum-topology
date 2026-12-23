/-
The Chern class of a charge is a function of the Euler structure alone.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Charge
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Value
import Canon.EulerStructure.ChargeChernClass
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.ChernClass.Invariant
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.ChernClass.Loops
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.ChernClass.Presentation
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.Equivalence
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The Chern class function

Every smooth Euler structure of a closed connected oriented 3-manifold is presented by a charge,
all its presentations give one class of `H₁(M; ℤ)`, and conjugation negates the class.

## Main results

* `ConjectureProofs.GPPV.exists_chernClassFunction`
* `ConjectureProofs.GPPV.exists_chernClass`, `ConjectureProofs.GPPV.chernClass_conj`: the two
  facts on a rational homology sphere.
-/

open AlgebraicTopology FundamentalGroup
open scoped Manifold ContDiff Real
open Set Function Metric Matrix Manifold3 Manifold3.IsChargeStructure
open CGP.IsQuadraticLinkingValue (framedLinkingMatrix)

noncomputable section

namespace ConjectureProofs.GPPV

/-- Doubling, from the complex numbers modulo one to those modulo two. -/
def double : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ) →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft (2 : ℂ))
    (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.mem_comap.2
      (AddSubgroup.mem_zmultiples_iff.2 ⟨1, by simp⟩)))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {k : Fin n → ℤ}

/-- The meridian circles of a surgery map are closed curves of the manifold. -/
theorem exists_meridianCircles
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ) :
    ∃ γ : Fin n → C(Circle, M), ∀ j z, γ j z = φ (Tb j (0, (z : ℂ))) := by
  obtain ⟨-, -, -, -, -, he, -⟩ := hφ
  exact ⟨fun j => ⟨_, he.continuous.comp (f := fun z : Circle =>
    (⟨Tb j (0, (z : ℂ)), Tb.mem_complement j 0 z.coe_ne_zero⟩ : L.complement))
      (Continuous.subtype_mk ((Tb.contMDiff j).continuous.comp
        (continuous_const.prodMk continuous_subtype_val)) _)⟩, fun _ _ => rfl⟩

/-- A presentation of a class carries a surgery map. -/
theorem isSurgeryMap_of_isChargeChernClass {σ : SmoothEulerStructure (𝓡 3) M} {h : H1 M}
    (hh : IsChargeChernClass o Tb φ k σ h) :
    IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ :=
  hh.1.1

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The class of a presentation is the sum over the meridian circles: Turaev's (1.5.c) with the
meridians as closed curves. -/
theorem isChargeChernClass_iff_sum {γ : Fin n → C(Circle, M)}
    (hγ : ∀ j z, γ j z = φ (Tb j (0, (z : ℂ)))) (σ : SmoothEulerStructure (𝓡 3) M) (h : H1 M) :
    IsChargeChernClass o Tb φ k σ h ↔ IsChargeStructure o Tb φ k σ ∧
      h = ∑ j, k j • circleClass (γ j) - ∑ j, circleClass (γ j) := by
  have hs : ∀ j s, ((γ j).comp Circle.loopSimplex) s =
      φ (Tb j (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I))) := fun j s => by
    show γ j (Circle.loopSimplex s) = _
    rw [hγ, loopSimplex_coe]
  have e : ∑ j, (k j - 1) • circleClass (γ j) =
      ∑ j, k j • circleClass (γ j) - ∑ j, circleClass (γ j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (sub_one_zsmul (circleClass (γ j)) (k j)).trans (sub_eq_add_neg _ _).symm
  rw [← e]
  exact FurtherTheory.ChargeChern.isChargeChernClass_iff _ hs σ h

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A closed connected manifold is path connected. -/
theorem pathConnectedSpace_of_connected : PathConnectedSpace M := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  exact pathConnectedSpace_iff_connectedSpace.2 ‹_›

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Lifts of a character on the meridians satisfy the relations of the linking matrix. -/
theorem exists_linkingMatrix_sum [PathConnectedSpace M]
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ) {γ : Fin n → C(Circle, M)}
    (hγ : ∀ j z, γ j z = φ (Tb j (0, (z : ℂ))))
    (χ : H1 M →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) {β : Fin n → ℂ}
    (hβ : ∀ j, QuotientAddGroup.mk (β j) = χ (circleClass (γ j))) (j : Fin n) :
    ∃ l : ℤ, ∑ i, (framedLinkingMatrix Tb j i : ℂ) * β i = l := by
  obtain ⟨c, hc⟩ := exists_class_of_hom χ
  have h := hφ.sum_linkingMatrix_zsmul_eq_zero c _ (fun i μ hμ => by
    rw [hc, show μ = γ i from ContinuousMap.ext fun z => (hμ z).trans (hγ i z).symm, ← hβ]) j
  simp only [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one] at h
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm.symm⟩

/-- The data in which a character takes, on a class, the linear phase of a field, with a sign. -/
def HasSumValue (o : Manifold.Orientation (𝓡 3) M) (v : Canon.NonsingularVectorField 3 M)
    (c : Canon.singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : Prop :=
  ∃ (F : Canon.SpatialFramedLink) (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (ψ : Canon.SphereThree → M) (s : Fin F.numComponents → ℝ × ℂ → M)
    (kv : Fin F.numComponents → ℤ) (a : Fin F.numComponents → ℂ),
    F.toLink.HasTubeFramings τ F.framingNumber ∧ F.toLink.HasCharge o.toOther τ ψ s v kv ∧
      F.IsMeridianLift ψ c a ∧ q = chargeSum kv a

omit [T2Space M] [CompactSpace M] in
/-- The linear phase of a field at a character has one value. -/
theorem HasSumValue.unique {v : Canon.NonsingularVectorField 3 M}
    {c : Canon.singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {q q' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} (h : HasSumValue o v c q)
    (h' : HasSumValue o v c q') : q = q' := by
  obtain ⟨F, τ, ψ, s, kv, a, hF, hk, ha, rfl⟩ := h
  obtain ⟨F', τ', ψ', s', kv', a', hF', hk', ha', rfl⟩ := h'
  exact chargeSum_eq hF hk hF' hk' ha ha'

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] in
/-- A doubled character takes twice its lifts on the curves. -/
theorem double_apply_loop {f : Canon.singularHomology 1 M →+ H1 M}
    (hf : ∀ γ : C(Circle, M), f (Canon.loopHomologyClass γ) = circleClass γ)
    (χ : H1 M →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) {γ : C(Circle, M)} {b : ℂ}
    (hb : QuotientAddGroup.mk b = χ (circleClass γ)) :
    ((double.comp χ).comp f) (Canon.loopHomologyClass γ) = QuotientAddGroup.mk (2 * b) := by
  show double (χ (f _)) = _
  rw [hf, ← hb]
  rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] in
/-- The value of a character on the class of a charge. -/
theorem apply_sum_eq_mk {γ : Fin n → C(Circle, M)}
    (χ : H1 M →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) {β : Fin n → ℂ}
    (hβ : ∀ j, QuotientAddGroup.mk (β j) = χ (circleClass (γ j))) :
    χ (∑ j, k j • circleClass (γ j) - ∑ j, circleClass (γ j)) =
      QuotientAddGroup.mk (∑ j, ((k j : ℂ) - 1) * β j) := by
  rw [map_sub, map_sum, map_sum, QuotientAddGroup.mk_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, ← hβ, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sub]
  congr 1
  rw [zsmul_eq_mul]
  ring

/-- **Every presentation reads minus the linear phase of the opposite field.** -/
theorem hasSumValue_of_isChargeChernClass {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) {h : H1 M}
    (hh : IsChargeChernClass o Tb φ k (SmoothEulerStructure.mk u hu) h)
    {f : Canon.singularHomology 1 M →+ H1 M}
    (hf : ∀ γ : C(Circle, M), f (Canon.loopHomologyClass γ) = circleClass γ)
    (χ : H1 M →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    HasSumValue o (fieldOf hu.neg) ((double.comp χ).comp f) (-χ h) := by
  have := pathConnectedSpace_of_connected (M := M)
  obtain ⟨γ, hγ⟩ := exists_meridianCircles (isSurgeryMap_of_isChargeChernClass hh)
  obtain ⟨hk, rfl⟩ := (isChargeChernClass_iff_sum hγ _ _).1 hh
  set v := fieldOf hu.neg
  have hv' : (fun x => -(v x)) = u := funext fun x => by
    rw [fieldOf_apply, neg_neg]
  have hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun x => -(v x) := hv' ▸ hu
  have hk' : IsChargeStructure o Tb φ k (SmoothEulerStructure.mk (fun x => -(v x)) hv) := by
    convert hk using 2
  obtain ⟨S, s, kv, d, -, hkv, hkd⟩ := CGP.exists_hasCharge_of_isChargeStructure v hv hk'
  choose β hβ using fun j => QuotientAddGroup.mk_surjective (χ (circleClass (γ j)))
  have hlift := S.isMeridianLift hk.1 (c := (double.comp χ).comp f) (a := fun j => 2 * β j)
    fun j μ hμ => by
      rw [show μ = γ j from ContinuousMap.ext fun z => (hμ z).trans (hγ j z).symm]
      exact double_apply_loop hf χ (hβ j)
  refine ⟨S.link, S.tube, _, s, kv, _, S.hasTubeFramings, hkv, hlift, ?_⟩
  choose l hl using exists_linkingMatrix_sum hk.1 hγ χ hβ
  rw [apply_sum_eq_mk χ hβ, ← QuotientAddGroup.mk_neg]
  refine mk_eq_mk_of_eq_add (-2 * ∑ i, d i * l i) ?_
  rw [← S.index.sum_comp fun m => 2 * β (S.index.symm m) / 2 * ((kv m : ℂ) - 1)]
  simp only [Equiv.symm_apply_apply]
  have hB : ∑ j, β j * ((framedLinkingMatrix Tb *ᵥ d) j : ℤ) = ∑ i, (d i : ℂ) * (l i : ℂ) := by
    simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hl i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show framedLinkingMatrix Tb j i = framedLinkingMatrix Tb i j from
      (Knot.Link.linkingMatrix_isSymm L _).apply i j]
    ring
  push_cast
  rw [← hB, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hkd j]
  push_cast
  ring

/-- **A presentation that reads the linear phase of the field itself.** -/
theorem exists_isChargeChernClass_hasSumValue (o : Manifold.Orientation (𝓡 3) M)
    {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    {f : Canon.singularHomology 1 M →+ H1 M}
    (hf : ∀ γ : C(Circle, M), f (Canon.loopHomologyClass γ) = circleClass γ) :
    ∃ (m : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (k : Fin m → ℤ) (h : H1 M),
      IsChargeChernClass o T φ k (SmoothEulerStructure.mk u hu) h ∧
        ∀ χ : H1 M →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ),
          HasSumValue o (fieldOf hu) ((double.comp χ).comp f) (χ h) := by
  obtain ⟨F, τ, ψ, s, L, T, φ, k, hF, hkv, hk, hlift⟩ := exists_chargeStructure_hasCharge o hu
  obtain ⟨γ, hγ⟩ := exists_meridianCircles hk.1
  refine ⟨_, L, T, φ, k, _, (isChargeChernClass_iff_sum hγ _ _).2 ⟨hk, rfl⟩, fun χ => ?_⟩
  choose β hβ using fun j => QuotientAddGroup.mk_surjective (χ (circleClass (γ j)))
  refine ⟨F, τ, ψ, s, k, fun j => 2 * β j, hF, hkv, hlift _ _ fun j μ hμ => ?_, ?_⟩
  · rw [show μ = γ j from ContinuousMap.ext fun z => (hμ z).trans (hγ j z).symm]
    exact double_apply_loop hf χ (hβ j)
  · rw [apply_sum_eq_mk χ hβ]
    exact congrArg QuotientAddGroup.mk (Finset.sum_congr rfl fun j _ => by ring)

/-- **The Chern class of charges is a function of the structure, odd under conjugation.** -/
theorem exists_chernClassFunction (o : Manifold.Orientation (𝓡 3) M) :
    haveI := Manifold.metrizableSpace (𝓡 3) M
    ∃ ch : SmoothEulerStructure (𝓡 3) M → H1 M,
      (∀ σ h, (∃ (m : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (k : Fin m → ℤ),
          IsChargeChernClass o Tb φ k σ h) ↔ h = ch σ) ∧
      ∀ σ, ch σ.conj = -ch σ := by
  have := Manifold.metrizableSpace (𝓡 3) M
  have := pathConnectedSpace_of_connected (M := M)
  obtain ⟨f, hf⟩ := exists_otherHom (M := M)
  let P : SmoothEulerStructure (𝓡 3) M → H1 M → Prop := fun σ h =>
    ∃ (m : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (k : Fin m → ℤ),
        IsChargeChernClass o Tb φ k σ h
  have hex : ∀ σ, ∃ h, P σ h := fun σ => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep σ
    obtain ⟨m, L, T, φ, k, h, hh, -⟩ := exists_isChargeChernClass_hasSumValue o hu hf
    exact ⟨h, m, L, T, φ, k, hh⟩
  have huniq : ∀ σ h h', P σ h → P σ h' → h = h' := fun σ h h' => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep σ
    rintro ⟨m, L, T, φ, k, hh⟩ ⟨m', L', T', φ', k', hh'⟩
    refine eq_of_forall_character fun χ => neg_injective ?_
    exact (hasSumValue_of_isChargeChernClass hu hh hf χ).unique
      (hasSumValue_of_isChargeChernClass hu hh' hf χ)
  choose ch hch using hex
  refine ⟨ch, fun σ h => ⟨fun hh => huniq σ h _ hh (hch σ), fun e => e ▸ hch σ⟩, fun σ => ?_⟩
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep σ
  show ch (SmoothEulerStructure.mk u hu).conj = -ch (SmoothEulerStructure.mk u hu)
  rw [SmoothEulerStructure.conj_mk_eq_mk_neg hu]
  obtain ⟨m, L, T, φ, k, h, hh, hval⟩ := exists_isChargeChernClass_hasSumValue o hu.neg hf
  rw [huniq _ _ h (hch _) ⟨m, L, T, φ, k, hh⟩]
  obtain ⟨m', L', T', φ', k', hh'⟩ := hch (SmoothEulerStructure.mk u hu)
  refine eq_of_forall_character fun χ => ?_
  rw [map_neg]
  exact (hval χ).unique (hasSumValue_of_isChargeChernClass hu hh' hf χ)

omit [ConnectedSpace M] in
/-- On a rational homology sphere the classes of charges form a function of the structure. -/
theorem exists_chernClass (hM : IsRationalHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ ch : Euler M → H1 M, ∀ σ h, HasChargeClass o σ h ↔ h = ch σ := by
  have := hM.2.2.2.2.1
  obtain ⟨ch, hch, -⟩ := exists_chernClassFunction o
  exact ⟨ch, hch⟩

omit [ConnectedSpace M] in
/-- On a rational homology sphere conjugation negates the class of a charge. -/
theorem chernClass_conj (hM : IsRationalHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) {ch : Euler M → H1 M}
    (hch : ∀ σ h, HasChargeClass o σ h ↔ h = ch σ) :
    haveI := Manifold.metrizableSpace (𝓡 3) M
    ∀ σ : Euler M, ch σ.conj = -ch σ := by
  have := hM.2.2.2.2.1
  obtain ⟨ch', hch', hconj⟩ := exists_chernClassFunction o
  obtain rfl : ch = ch' := funext fun σ => (hch' σ _).1 ((hch σ _).2 rfl)
  exact hconj

end ConjectureProofs.GPPV
