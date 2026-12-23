/-
Lemmas only: the square of the weighted signed differential and the reduction modulo two.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquare
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.ModTwo
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.CappedBridge
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.CappedContinuation
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.FiniteHatOrbit

/-!
# The signed differential of a balanced diagram squares to zero

Weights multiplicative on the classes of the orbits leave the cancellation of the signed broken
pairs over each class untouched, so the weighted signed differential of a based diagram squares to
zero where the pairs cancel.  Where the signed counts of a balanced diagram are such weighted
counts of its capped diagram, they reduce to the counts modulo two and their differential squares
to zero (Ozsváth and Szabó, proof of Theorem 4.1).

## Main results

* `FarFloer.Signs.sum_orbitCount_mul_orbitCount_eq_zero`: the weighted square.
* `FarFloer.Signs.signedReduction_of_weighted`: the balanced diagram at one path.
* `FarFloer.Signs.holdsForGenericPath_signedReduction_of_weighted`: at generic paths.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FarFloer.Based

noncomputable section

namespace FarFloer.Signs

section Based

variable {B : BasedDiagram}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d))}

/-- **Weights multiplicative on the orbits keep the square zero.** -/
theorem sum_orbitCount_mul_orbitCount_eq_zero [Fintype B.Generator]
    (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus B) (Based.TR.upperTorus B))
    (r : ∀ x y : B.Generator, WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) (y : SymmetricProductSpace B.Surface B.d) → ℤˣ)
    {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (hfin : ∀ x y : B.Generator, Finite (HatOrbit J x y))
    (hmul : ∀ (x y z : B.Generator) (s : HatOrbit J x y) (t : HatOrbit J y z),
      r x z (juxtapose s.1.1 t.1.1) = r x y s.1.1 * r y z t.1.1)
    (hpairs : ∀ (x v : B.Generator)
      (χ : WhitneyClass (Based.TR.lowerTorus B) (Based.TR.upperTorus B) x.1 v.1),
      ∑ᶠ t : {t : Σ y : B.Generator, HatOrbit J x y × HatOrbit J y v //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        o.diskSign (x := x) (y := t.1.1) J t.1.2.1.1.1 t.1.2.1.2.1 *
          o.diskSign (x := t.1.1) (y := v) J t.1.2.2.1.1 t.1.2.2.2.1 = 0)
    (x v : B.Generator) : ∑ y, orbitCount o r J x y * orbitCount o r J y v = 0 := by
  refine sum_finsum_mul_finsum_eq_zero (χ := WhitneyClass (Based.TR.lowerTorus B)
    (Based.TR.upperTorus B) x.1 v.1) _ _
    (fun y (s : HatOrbit J x y) (t : HatOrbit J y v) => juxtapose s.1.1 t.1.1) fun χ => ?_
  refine Eq.trans (finsum_congr (g := fun t : {t : Σ y : B.Generator,
      HatOrbit J x y × HatOrbit J y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ} => (r x v χ : ℤ) *
        (o.diskSign (x := x) (y := t.1.1) J t.1.2.1.1.1 t.1.2.1.2.1 *
          o.diskSign (x := t.1.1) (y := v) J t.1.2.2.1.1 t.1.2.2.2.1)) ?_) ?_
  · rintro ⟨⟨y, s, t⟩, hst⟩
    have e : r x v χ = r x y s.1.1 * r y v t.1.1 := hst ▸ hmul x y v s t
    rw [e, Units.val_mul]
    ring
  · rw [← mul_finsum, hpairs x v χ, mul_zero]

end Based

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
  (C : D.Capping K) (hs : 0 < D.size) {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size))}
  {or : T.Orientations}
  (o' : CoherentOrientation 𝒥 (Based.TR.lowerTorus (cappedDiagram C hs))
    (Based.TR.upperTorus (cappedDiagram C hs)))
  (r : ∀ x y : (cappedDiagram C hs).Generator,
    WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size) → ℤˣ)
  (hK : IsCompact K) (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)
  (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
    p ∈ D.outerRegions)
  (hw : HasWeightedSigns C hs or o' r) (J : T.Path)
  (hfin : ∀ x y, Finite (HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1) x y))

/-- The counted orbits on the capped surface are the hat orbits of the capped diagram. -/
def countedHatEquiv
    (J' : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size))
    (x y : D.Generator) :
    (Σ φ : {φ // C.IsCountedHat (x := (C.generatorEquiv x).1) (y := (C.generatorEquiv y).1) φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J' (torus (range ∘ C.lower))
        (torus (range ∘ C.upper)) (C.generatorEquiv x).1 (C.generatorEquiv y).1 φ.1)) ≃
      HatOrbit (D := cappedDiagram C hs) J' (C.generatorEquiv x) (C.generatorEquiv y) where
  toFun t := ⟨⟨t.1.1, t.1.2.2.2, t.1.2.1⟩, t.2⟩
  invFun t := ⟨⟨t.1.1, t.1.2.2, fun _ hμ =>
    Based.isMaslovIndex_unique (D := cappedDiagram C hs) hμ t.1.2.2, t.1.2.1⟩, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

include hK hVK hout hw hfin

/-- **The signed counts of a balanced diagram reduce modulo two and square to zero**, where the
orbits of the capped diagram have signs and their signed pairs cancel. -/
theorem signedReduction_of_weighted
    (hsign : ∀ (x y : (cappedDiagram C hs).Generator)
      (t : HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1) x y),
      o'.diskSign (x := x) (y := y) (C.pushPath J.1) t.1.1 t.2.1 = 1 ∨
        o'.diskSign (x := x) (y := y) (C.pushPath J.1) t.1.1 t.2.1 = -1)
    (hmul : ∀ (x y z : (cappedDiagram C hs).Generator)
      (s : HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1) x y)
      (t : HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1) y z),
      r x z (juxtapose s.1.1 t.1.1) = r x y s.1.1 * r y z t.1.1)
    (hpairs : ∀ (x v : (cappedDiagram C hs).Generator)
      (χ : WhitneyClass (Based.TR.lowerTorus (cappedDiagram C hs))
        (Based.TR.upperTorus (cappedDiagram C hs)) x.1 v.1),
      ∑ᶠ t : {t : Σ y, HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1) x y ×
            HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1) y v //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        o'.diskSign (x := x) (y := t.1.1) (C.pushPath J.1) t.1.2.1.1.1 t.1.2.1.2.1 *
          o'.diskSign (x := t.1.1) (y := v) (C.pushPath J.1) t.1.2.2.1.1 t.1.2.2.2.1 = 0) :
    (∀ x y : D.Generator, (or.signedCount J.1 x y (D.IsCounted x y) : ZMod 2) =
        diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
          (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)) ∧
      ∀ c, or.signedDifferential J.1 D.IsCounted univ
        (or.signedDifferential J.1 D.IsCounted univ c) = 0 := by
  classical
  have : Finite (cappedDiagram C hs).Generator := (cappedDiagram C hs).finite_generator
  have := Fintype.ofFinite (cappedDiagram C hs).Generator
  have hcount := signedCount_eq_orbitCount C hs or o' r hK hVK hout hw J hfin
  refine ⟨fun x y => ?_, fun c => ?_⟩
  · have := hfin (C.generatorEquiv x) (C.generatorEquiv y)
    have := Fintype.ofFinite (HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1)
      (C.generatorEquiv x) (C.generatorEquiv y))
    have hf : C.FiniteCounted (C.pushPath J.1) x y := by
      refine Finite.of_equiv (HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1)
        (C.generatorEquiv x) (C.generatorEquiv y)) (countedHatEquiv C hs
          (C.pushPath J.1) x y).symm
    rw [hcount, ← C.diskCount_eq hK hVK hout J x y hf, orbitCount, finsum_eq_sum_of_fintype,
      Int.cast_sum, HatDifferential.diskCount_eq_natCard hf]
    refine (Finset.sum_congr rfl fun t _ => ?_).trans
      ((Finset.sum_const (1 : ZMod 2)).trans ?_)
    · rcases hsign _ _ t with h | h <;>
        rcases Int.units_eq_one_or (r (C.generatorEquiv x) (C.generatorEquiv y) t.1.1) with h' | h'
        <;> rw [h, h'] <;> decide
    · rw [nsmul_one, Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact congrArg Nat.cast (Nat.card_congr (countedHatEquiv C hs (C.pushPath J.1) x y).symm)
  · have : Finite D.Generator := Finite.of_equiv _ C.generatorEquiv.symm
    have := Fintype.ofFinite D.Generator
    have := Fintype.ofFinite ↥(univ : Set D.Generator)
    suffices h : or.signedDifferential J.1 D.IsCounted univ ∘ₗ
        or.signedDifferential J.1 D.IsCounted univ = 0 from LinearMap.congr_fun h c
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
    have hd : ∀ a b : ↥(univ : Set D.Generator),
        or.signedDifferential J.1 D.IsCounted univ (Finsupp.single a 1) b =
          orbitCount o' r (C.pushPath J.1) (C.generatorEquiv a.1) (C.generatorEquiv b.1) :=
      fun a b => by
        rw [← hcount]
        simp [CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
          Finsupp.finsetSum_apply, Finsupp.single_apply]
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
      Finsupp.coe_zero, Pi.zero_apply]
    rw [← Finsupp.univ_sum_single (or.signedDifferential J.1 D.IsCounted univ
      (Finsupp.single x 1)), map_sum, Finsupp.finsetSum_apply]
    have hy : ∀ y : ↥(univ : Set D.Generator), or.signedDifferential J.1 D.IsCounted univ
        (Finsupp.single y (or.signedDifferential J.1 D.IsCounted univ (Finsupp.single x 1) y)) v =
        orbitCount o' r (C.pushPath J.1) (C.generatorEquiv x.1) (C.generatorEquiv y.1) *
          orbitCount o' r (C.pushPath J.1) (C.generatorEquiv y.1) (C.generatorEquiv v.1) :=
      fun y => by
        rw [← mul_one (or.signedDifferential J.1 D.IsCounted univ (Finsupp.single x 1) y),
          ← Finsupp.smul_single', map_smul, Finsupp.smul_apply, hd, hd, smul_eq_mul]
    simp only [hy]
    exact (((Equiv.Set.univ _).trans C.generatorEquiv).sum_comp fun y =>
      orbitCount o' r (C.pushPath J.1) (C.generatorEquiv x.1) y *
        orbitCount o' r (C.pushPath J.1) y (C.generatorEquiv v.1)).trans
      (sum_orbitCount_mul_orbitCount_eq_zero o' r hfin hmul hpairs _ _)

omit hw hfin J in
/-- **Reduction modulo two and square zero for generic paths**, from weighted signs on one capping
and the cancellation of the signed pairs of hat orbits at regular paths of the capped diagram. -/
theorem holdsForGenericPath_signedReduction_of_weighted (hD : D.IsAdmissible) (or : T.Orientations)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcap : ∀ A : Based.AnalyticData (cappedDiagram C hs), ∃ (𝒥 : Set (EndomorphismPath
        𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)))
      (o' : CoherentOrientation 𝒥 (Based.TR.lowerTorus (cappedDiagram C hs))
        (Based.TR.upperTorus (cappedDiagram C hs)))
      (r : ∀ x y : (cappedDiagram C hs).Generator,
        WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
          (x : SymmetricProductSpace C.Closed D.size)
          (y : SymmetricProductSpace C.Closed D.size) → ℤˣ),
      (∀ L, A.IsPath L → L ∈ 𝒥) ∧ HasWeightedSigns C hs or o' r ∧
        ∀ (x y z : (cappedDiagram C hs).Generator) (φ ψ),
          HasRepInImage C hs (x := x) (y := y) φ → HasRepInImage C hs (x := y) (y := z) ψ →
          r x z (juxtapose φ ψ) = r x y φ * r y z ψ)
    (hsquare : ∀ (A : Based.AnalyticData (cappedDiagram C hs))
      (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size))),
      (∀ L, A.IsPath L → L ∈ 𝒥) →
      ∀ (o' : CoherentOrientation 𝒥 (Based.TR.lowerTorus (cappedDiagram C hs))
        (Based.TR.upperTorus (cappedDiagram C hs))) (L : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ)
          (SymmetricProductSpace C.Closed D.size)),
      A.IsPath L → (cappedDiagram C hs).IsHatRegular p L →
      ∀ (x v : (cappedDiagram C hs).Generator)
        (χ : WhitneyClass (Based.TR.lowerTorus (cappedDiagram C hs))
          (Based.TR.upperTorus (cappedDiagram C hs)) x.1 v.1),
      ∑ᶠ t : {t : Σ y, HatOrbit (D := cappedDiagram C hs) L x y ×
            HatOrbit (D := cappedDiagram C hs) L y v //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        o'.diskSign (x := x) (y := t.1.1) L t.1.2.1.1.1 t.1.2.1.2.1 *
          o'.diskSign (x := t.1.1) (y := v) L t.1.2.2.1.1 t.1.2.2.2.1 = 0) :
    T.HoldsForGenericPath fun J =>
      (∀ x y : D.Generator, (or.signedCount J.1 x y (D.IsCounted x y) : ZMod 2) =
        diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
          (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)) ∧
      ∀ c, or.signedDifferential J.1 D.IsCounted univ
        (or.signedDifferential J.1 D.IsCounted univ c) = 0 := by
  obtain ⟨A, hpush, hnear, hA⟩ := exists_cappedData C hK hVK hs
  obtain ⟨𝒥, o', r, h𝒥, hw, hmul⟩ := hcap A
  refine hA _ _ (A.holdsForGenericPath_isHatRegular hp hp') fun J J' he hreg => ?_
  have hr := isHatRegular_congr he hreg
  refine signedReduction_of_weighted C hs o' r hK hVK hout hw J
    (finite_hatOrbit A hp hp' (isAdmissible_cappedDiagram C hs hD) (hpush J) hr)
    (fun x y t => Based.diskSign_eq_one_or_of_isRegularDisc A hp hp' h𝒥 o' (hpush J) (x := x)
      (y := y) t.1.2.2 (fun u hu => A.isRegularDisc_of_isMaslovIndex (hpush J) hr t.1.2.1 t.1.2.2
        one_ne_zero hu) t.2.2)
    (fun x y z s t => hmul x y z _ _ (hasRepInImage_hatOrbit C hs hnear (hpush J) s)
      (hasRepInImage_hatOrbit C hs hnear (hpush J) t))
    fun x v χ => hsquare A 𝒥 h𝒥 o' _ (hpush J) hr x v χ

end FarFloer.Signs
