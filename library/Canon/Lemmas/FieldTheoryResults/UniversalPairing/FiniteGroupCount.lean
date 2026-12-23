/-
The counts of finite-group bundles on unions along a surface are inner products.
-/
import Canon.Lemmas.Bordism.GluingBundleIntegral
import Canon.Lemmas.FiniteGauge.BundleIntegralGauge
import Canon.Lemmas.FiniteGauge.BundleIntegralHomeomorph
import Canon.Lemmas.FiniteGauge.BundleIntegralLinear
import Canon.Lemmas.FiniteGauge.RestrictionIntegral
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.DiagonalDominance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-group counts are dominant

For a finite group `G` the mass of the flat `G`-bundles on a union of two `S`-manifolds is the
inner product, in the space of functions of the bundles on `S`, of the masses of the bundles on
the two pieces with given restriction to `S`.  So these counts are diagonally dominant up to
equality of the boundary masses, and the universal pairing is positive on every combination of
classes which the boundary masses of all finite groups tell apart.

This is the first tier of the complexity of Calegari, Freedman and Walker, read without the
residual finiteness of fundamental groups.

## Main results

* `FieldTheoryResults.UniversalPairing.bundleMass_union`: the mass of a union.
* `FieldTheoryResults.UniversalPairing.dominatesUpTo_bundleMass`: dominance for one group.
* `FieldTheoryResults.UniversalPairing.self_ne_zero_of_separated`: positivity on separated combinations.
-/

open scoped Manifold ContDiff ComplexConjugate
open Function Set FiniteGauge BordismB

noncomputable section

namespace FieldTheoryResults.UniversalPairing

/-- Two compact covers of Hausdorff spaces by the same pair of compact spaces with the same
identifications give homeomorphic spaces. -/
theorem exists_homeomorph_of_covers {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace A] [CompactSpace B] [T2Space X]
    [T2Space Y] {i : A → X} {j : B → X} {i' : A → Y} {j' : B → Y} (hi : Continuous i)
    (hj : Continuous j) (hi' : Continuous i') (hj' : Continuous j') (hinj : Injective i)
    (hjnj : Injective j) (hinj' : Injective i') (hjnj' : Injective j')
    (hcov : range i ∪ range j = univ) (hcov' : range i' ∪ range j' = univ)
    (heq : ∀ a b, i a = j b ↔ i' a = j' b) :
    ∃ e : X ≃ₜ Y, (∀ a, e (i a) = i' a) ∧ ∀ b, e (j b) = j' b := by
  set q : A ⊕ B → X := Sum.elim i j with hq
  set q' : A ⊕ B → Y := Sum.elim i' j' with hq'
  have hqc : Continuous q := continuous_sum_dom.2 ⟨hi, hj⟩
  have hqc' : Continuous q' := continuous_sum_dom.2 ⟨hi', hj'⟩
  have hsur : Surjective q := range_eq_univ.1 (by rw [Sum.elim_range, hcov])
  have hsur' : Surjective q' := range_eq_univ.1 (by rw [Sum.elim_range, hcov'])
  have hrel : ∀ u v, q u = q v ↔ q' u = q' v := by
    rintro (a | b) (a' | b') <;> simp only [hq, hq', Sum.elim_inl, Sum.elim_inr]
    · rw [hinj.eq_iff, hinj'.eq_iff]
    · exact heq a b'
    · rw [eq_comm, heq, eq_comm]
    · rw [hjnj.eq_iff, hjnj'.eq_iff]
  have hquot : Topology.IsQuotientMap q :=
    (Continuous.isClosedMap hqc).isQuotientMap hqc hsur
  choose r hr using hsur
  set g : X → Y := q' ∘ r with hg
  have hgq : g ∘ q = q' := funext fun u => (hrel _ _).1 (hr (q u))
  have hgc : Continuous g := hquot.continuous_iff.2 (hgq ▸ hqc')
  have hbij : Bijective g := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · rw [← hr x, ← hr y]
      exact (hrel _ _).2 h
    · obtain ⟨u, rfl⟩ := hsur' y
      exact ⟨q u, congrFun hgq u⟩
  have : CompactSpace X := hquot.surjective.compactSpace hqc
  refine ⟨(show Continuous (Equiv.ofBijective g hbij) from hgc).homeoOfEquivCompactToT2,
    fun a => ?_, fun b => ?_⟩
  · exact congrFun hgq (Sum.inl a)
  · exact congrFun hgq (Sum.inr b)

section Mass

variable {m : ℕ} {S : ClosedOrientedManifold m} (G : Type) [Group G]

/-- The mass of the flat bundles on a closed manifold: each with the inverse order of its
automorphism group. -/
def bundleMass (X : ClosedOrientedManifold (m + 1)) : ℂ :=
  bundleIntegral ∅ univ fun _ : PathTransport X.carrier G => 1

/-- The identification of `S` with the boundary, as a continuous map. -/
def boundaryInclusion (A : SigmaManifold S) : C(S.carrier, A.carrier) :=
  ⟨A.boundaryMap, A.contMDiff_boundaryMap.continuous⟩

/-- The mass of the flat bundles on an `S`-manifold with a given restriction to `S`. -/
def boundaryMass (A : SigmaManifold S) (τ : PathTransport S.carrier G) : ℂ :=
  bundleIntegral (range (boundaryInclusion A))
    {ρ : PathTransport A.carrier G | ρ.comap (boundaryInclusion A) = τ} fun _ => 1

/-- A mass is real. -/
theorem conj_boundaryMass (A : SigmaManifold S) (τ : PathTransport S.carrier G) :
    conj (boundaryMass G A τ) = boundaryMass G A τ := by
  rw [boundaryMass, conj_bundleIntegral]
  simp

/-- The mass depends on the gauge class of the restriction alone. -/
theorem boundaryMass_gauge (A : SigmaManifold S) (τ : PathTransport S.carrier G)
    (k : S.carrier → G) : boundaryMass G A (τ.gauge k) = boundaryMass G A τ := by
  have hinj : Injective (boundaryInclusion A) := A.isBoundary_boundaryMap.2.1.injective
  exact bundleIntegral_comap_eq_gauge (boundaryInclusion A) τ k
    (Function.extend (boundaryInclusion A) k 1) (fun y => hinj.extend_apply _ _ y) _
    fun _ _ _ _ => rfl

/-- The mass of the bundles with given restriction is carried by equivalences of
`S`-manifolds. -/
theorem boundaryMass_eq_of_equiv {A A' : SigmaManifold S} (h : A.Equiv A') :
    boundaryMass G A = boundaryMass G A' := by
  obtain ⟨f, -, hb⟩ := h
  funext τ
  set e : A.carrier ≃ₜ A'.carrier := f.toHomeomorph with he
  have hcomp : (e.symm : C(A'.carrier, A.carrier)).comp (boundaryInclusion A') =
      boundaryInclusion A :=
    ContinuousMap.ext fun p => f.toEquiv.symm_apply_eq.2 (hb p).symm
  have hB : e ⁻¹' range (boundaryInclusion A') = range (boundaryInclusion A) := by
    rw [← e.image_symm, ← range_comp]
    exact congrArg range (congrArg DFunLike.coe hcomp)
  have key := bundleIntegral_comap_homeomorph e (range (boundaryInclusion A'))
    {ρ : PathTransport A'.carrier G | ρ.comap (boundaryInclusion A') = τ} (fun _ => 1)
    fun _ _ _ _ _ => rfl
  unfold boundaryMass
  rw [← key, hB]
  congr 1
  ext ρ
  change _ ↔ (ρ.comap (e.symm : C(A'.carrier, A.carrier))).comap (boundaryInclusion A') = τ
  have hρ : ρ.comap ((e.symm : C(A'.carrier, A.carrier)).comp (boundaryInclusion A')) =
      (ρ.comap (e.symm : C(A'.carrier, A.carrier))).comap (boundaryInclusion A') :=
    PathTransport.ext' fun γ => PathTransport.toFun_congr ρ _ _ fun _ => rfl
  rw [← hρ, hcomp]
  rfl

variable [Finite G]

/-- **The mass of a union is the integral over the bundles on `S` of the product of the masses
of the two pieces.** -/
theorem bundleMass_union {A B : SigmaManifold S} {X : ClosedOrientedManifold (m + 1)}
    (h : A.IsUnion B X) :
    bundleMass G X = bundleIntegral ∅ univ fun τ : PathTransport S.carrier G =>
      boundaryMass G A τ * boundaryMass G B τ := by
  obtain ⟨a, b, i, j, ha, hb, hic, hjc, hi, hj, hcov, hmeet, -, -, -⟩ := h
  set W₁ := A.toBordism a ha with hW₁
  set W₂ := (B.toBordism b hb).reverse with hW₂
  set W := BordismB.glue W₁ W₂ with hW
  obtain ⟨j₁, j₂, hgl⟩ : ∃ j₁ j₂, IsGluing W₁ W₂ W j₁ j₂ :=
    ⟨_, _, BordismB.isGluing_glue W₁ W₂⟩
  obtain ⟨e, -, -⟩ := exists_homeomorph_of_covers hic.continuous hjc.continuous hgl.1.1 hgl.1.2
    hi hj hgl.injective_left hgl.injective_right hcov hgl.range_union fun x y => by
      refine (hmeet x y).trans (Iff.trans (exists_congr fun p => ?_) (hgl.eq_iff x y).symm)
      rw [← ha.2.2 p, ← hb.2.2 p]
      exact Iff.rfl
  have hstep : bundleMass G X = bundleIntegral ∅ univ fun _ : PathTransport W.carrier G => 1 := by
    have key := bundleIntegral_comap_homeomorph e ∅ (univ : Set (PathTransport W.carrier G))
      (fun _ => 1) fun _ _ _ _ _ => rfl
    rw [← key, preimage_empty]
    rfl
  rw [hstep]
  have hout₂ : range W₂.outEnd = ∅ := range_eq_empty _
  have houtW : range W.outEnd = ∅ := range_eq_empty _
  have hpt : ∀ τ τ' : PathTransport (ClosedOrientedManifold.empty m).carrier G, τ = τ' :=
    fun τ τ' => PathTransport.ext' fun {x} {_} _ => (IsEmpty.false x).elim
  let τ₀ : PathTransport (ClosedOrientedManifold.empty m).carrier G :=
    ((PathTransport.trivial W.carrier G).comap W.outEnd)
  have hallW : {ρ : PathTransport W.carrier G | ρ.comap W.outEnd = τ₀} = univ :=
    eq_univ_of_forall fun _ => hpt _ _
  have hall₂ : {ρ : PathTransport W₂.carrier G | ρ.comap W₂.outEnd = τ₀} = univ :=
    eq_univ_of_forall fun _ => hpt _ _
  have hfub := hgl.bundleIntegral_eq_bundleIntegral_bundleIntegral τ₀ (fun _ _ => (1 : ℂ))
    fun _ _ _ _ _ _ _ _ => rfl
  rw [houtW, hallW, hout₂, hall₂] at hfub
  rw [hfub]
  have hA : W₁.outEnd = boundaryInclusion A := ContinuousMap.ext ha.2.2
  have hB : W₂.inEnd = boundaryInclusion B := ContinuousMap.ext hb.2.2
  rw [hA, hB]
  change (bundleIntegral ∅ univ fun ρ : PathTransport B.carrier G =>
    boundaryMass G A (ρ.comap (boundaryInclusion B))) = _
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) B.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  rw [bundleIntegral_univ_eq_bundleIntegral_bundleIntegral
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (m + 1)) B.carrier)
    (boundaryInclusion B) B.isBoundary_boundaryMap.2.1.injective _ fun ρ k => by
      rw [PathTransport.comap_gauge, boundaryMass_gauge]]
  refine bundleIntegral_congr_of_mem _ _ fun τ _ => ?_
  rw [bundleIntegral_congr_of_mem (range (boundaryInclusion B))
    {ρ : PathTransport B.carrier G | ρ.comap (boundaryInclusion B) = τ}
    (F' := fun _ => boundaryMass G A τ * 1) fun ρ hρ => ?_]
  · unfold boundaryMass
    unfold bundleIntegral
    rw [mul_finsum]
    exact finsum_congr fun c => by rw [mul_div_assoc]
  · rw [mul_one]
    exact congrArg _ hρ

/-- **For one finite group the mass of the flat bundles on a union is diagonally dominant** up
to equality of the masses of the two pieces with given restriction to `S`. -/
theorem dominatesUpTo_bundleMass (s : Set (SigmaManifold.Class S)) :
    DominatesUpTo unionClass s
      (fun z : DiffeoClass (m + 1) => (bundleMass G (Quotient.out z)).re)
      fun P Q => boundaryMass G (Quotient.out P) = boundaryMass G (Quotient.out Q) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  have hfin : Finite (Quotient (gaugeSetoid (∅ : Set S.carrier)
      (univ : Set (PathTransport S.carrier G)))) := finite_quotient_gaugeSetoid_univ
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 m) S.carrier)
  let := Fintype.ofFinite (Quotient (gaugeSetoid (∅ : Set S.carrier)
    (univ : Set (PathTransport S.carrier G))))
  let w : Quotient (gaugeSetoid (∅ : Set S.carrier) (univ : Set (PathTransport S.carrier G))) →
      ℝ := fun c => Nat.card {k : S.carrier → G //
        (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ c.out.1.gauge k = c.out.1}
  have hw : ∀ c, 0 < w c := fun c => by
    have := finite_gauge_stabilizer (G := G) (∅ : Set S.carrier) c.out.1
    have : Nonempty {k : S.carrier → G //
        (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ c.out.1.gauge k = c.out.1} :=
      ⟨⟨fun _ => 1, fun _ _ => rfl, c.out.1.gauge_one⟩⟩
    exact Nat.cast_pos.2 Nat.card_pos
  let v : SigmaManifold.Class S → EuclideanSpace ℝ
      (Quotient (gaugeSetoid (∅ : Set S.carrier) (univ : Set (PathTransport S.carrier G)))) :=
    fun P => WithLp.toLp 2 fun c => (boundaryMass G (Quotient.out P) c.out.1).re / √(w c)
  refine (dominatesUpTo_of_inner (v := v) fun P _ Q _ => ?_).mono fun P _ Q _ hPQ => ?_
  · obtain ⟨X, hX⟩ := SigmaManifold.exists_isUnion (Quotient.out P) (Quotient.out Q)
    have hPQ := unionClass_mk hX
    rw [show SigmaManifold.Class.mk (Quotient.out P) = P from Quotient.out_eq P,
      show SigmaManifold.Class.mk (Quotient.out Q) = Q from Quotient.out_eq Q] at hPQ
    have hout : bundleMass G (Quotient.out (unionClass P Q)) = bundleMass G X := by
      obtain ⟨φ, -⟩ := DiffeoClass.mk_eq_mk.1
        ((Quotient.out_eq (unionClass P Q) : DiffeoClass.mk _ = _).trans hPQ)
      have key := bundleIntegral_comap_homeomorph φ.toHomeomorph ∅
        (univ : Set (PathTransport X.carrier G)) (fun _ => 1) fun _ _ _ _ _ => rfl
      rw [preimage_empty] at key
      exact key
    change (bundleMass G (Quotient.out (unionClass P Q))).re = _
    rw [hout, bundleMass_union G hX, bundleIntegral, finsum_eq_sum_of_fintype,
      Complex.re_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c => fun _ => ?_
    have him : ∀ (R : SigmaManifold S) τ, (boundaryMass G R τ).im = 0 := fun R τ =>
      Complex.conj_eq_iff_im.1 (conj_boundaryMass G R τ)
    simp only [Complex.div_natCast_re, Complex.mul_re, him, mul_zero, sub_zero, v,
      RCLike.inner_apply, conj_trivial]
    rw [div_mul_div_comm, Real.mul_self_sqrt (hw c).le]
    ring
  · funext τ
    let c : Quotient (gaugeSetoid (∅ : Set S.carrier) (univ : Set (PathTransport S.carrier G))) :=
      Quotient.mk _ ⟨τ, mem_univ τ⟩
    obtain ⟨k, -, hk⟩ := Quotient.exact (Quotient.out_eq c)
    have hc := congrArg (fun u : EuclideanSpace ℝ _ => u c) hPQ
    simp only [v] at hc
    have hre := (div_left_inj' (Real.sqrt_pos.2 (hw c)).ne').1 hc
    change τ = c.out.1.gauge k at hk
    rw [hk, boundaryMass_gauge, boundaryMass_gauge]
    refine Complex.ext hre ?_
    rw [Complex.conj_eq_iff_im.1 (conj_boundaryMass G _ _),
      Complex.conj_eq_iff_im.1 (conj_boundaryMass G _ _)]

end Mass

/-- **The universal pairing is positive on combinations separated by finite groups**: if any
two different classes in the support have, for some finite group, different masses of bundles
with given restriction to `S`, the self-pairing is non-zero. -/
theorem self_ne_zero_of_separated {m : ℕ} {S : ClosedOrientedManifold m}
    {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f) {x : SigmaManifold.Class S →₀ ℂ} (hx : x ≠ 0)
    (hsep : ∀ A B : SigmaManifold S, SigmaManifold.Class.mk A ∈ x.support →
      SigmaManifold.Class.mk B ∈ x.support →
      SigmaManifold.Class.mk A ≠ SigmaManifold.Class.mk B →
        ∃ (G : Type) (_ : Group G), Finite G ∧ boundaryMass G A ≠ boundaryMass G B) :
    f x x ≠ 0 := by
  let ι := Σ' (G : Type) (_ : Group G), Finite G
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have : WellFoundedLT ι := ⟨(WellOrderingRel.isWellOrder (α := ι)).wf⟩
  have hdom := DominatesUpTo.pi (u := unionClass) (s := (x.support : Set _)) (ι := ι)
    (c := fun (i : ι) (z : DiffeoClass (m + 1)) =>
      (@bundleMass m i.1 i.2.1 (Quotient.out z)).re)
    (R := fun (i : ι) (P Q : SigmaManifold.Class S) =>
      @boundaryMass m S i.1 i.2.1 (Quotient.out P) = @boundaryMass m S i.1 i.2.1 (Quotient.out Q))
    fun i => @dominatesUpTo_bundleMass m S i.1 i.2.1 i.2.2 _
  refine apply_self_ne_zero_of_dominatesUpTo (hdom.mono fun P hP Q hQ hall => ?_) hf
    Subset.rfl hx
  by_contra hne
  have hPo : SigmaManifold.Class.mk (Quotient.out P) = P := Quotient.out_eq P
  have hQo : SigmaManifold.Class.mk (Quotient.out Q) = Q := Quotient.out_eq Q
  obtain ⟨G, iG, hG, hGne⟩ := hsep (Quotient.out P) (Quotient.out Q)
    (by rw [hPo]; exact hP) (by rw [hQo]; exact hQ) (by rw [hPo, hQo]; exact hne)
  exact hGne (hall ⟨G, iG, hG⟩)

end FieldTheoryResults.UniversalPairing
