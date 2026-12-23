/-
Classes of Whitney disks that agree after splicing a sphere, and the counts of holomorphic disks.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Diagram
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.CLS.SphereWinding
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Classes that agree after splicing a sphere

For a surface of genus two Ozsváth and Szabó identify two classes of Whitney disks in the symmetric
product if they become homotopic after splicing one sphere.  Such classes have the same domain and
the same Maslov index, so the differentials of the Floer complexes do not see the identification.

## Main definitions

* `HeegaardFloer.WhitneyClass.AgreeAfterSplicing`: the classes `φ`, `φ'` agree after splicing a
  sphere.
* `HeegaardFloer.SplicedClass Tα Tβ x y`: the coarser classes.
* `FloerAnalysis.PointedDiagram.splicedCount`: the number of disks over the coarser classes.

## Main results

* `HeegaardFloer.WhitneyClass.AgreeAfterSplicing.isClassMultiplicity_iff`: they have the same
  multiplicities.
* `FloerAnalysis.PointedDiagram.isMaslovIndex_iff_of_agreeAfterSplicing`: they have the same index.
* `FloerAnalysis.PointedDiagram.eq_of_agreeAfterSplicing`: they are equal, unless the surface has
  genus two and there is one basepoint.
* `FloerAnalysis.PointedDiagram.differentials_eq_splicedCount`: the coefficients of the
  differentials.
-/

open Set Metric OnePoint HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

section Relation

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}

/-- The class `χ` contains a disk of the class `φ` with the sphere `T` attached at a point of the
open disk. -/
def WhitneyClass.IsSplicing (φ : WhitneyClass Tα Tβ x y) (T : C(OnePoint ℂ, X))
    (χ : WhitneyClass Tα Tβ x y) : Prop :=
  ∃ (u v : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}) (c : ℂ) (ρ : ℝ),
    Quot.mk _ u = φ ∧ Quot.mk _ v = χ ∧ 0 < ρ ∧ ‖c‖ + ρ < 1 ∧ T ∞ = diskExtension u.1 c ∧
      ∀ z : closedBall (0 : ℂ) 1, v.1 z = FloerAnalysis.attachToDisc (diskExtension u.1) T c ρ z

/-- The classes `φ` and `φ'` become homotopic after splicing one sphere, up to homotopy of the
sphere. -/
def WhitneyClass.AgreeAfterSplicing (φ φ' : WhitneyClass Tα Tβ x y) : Prop :=
  ∃ (T T' : C(OnePoint ℂ, X)) (χ : WhitneyClass Tα Tβ x y),
    T.Homotopic T' ∧ φ.IsSplicing T χ ∧ φ'.IsSplicing T' χ

variable (Tα Tβ x y) in
/-- The classes of Whitney disks, two classes being identified when they agree after splicing a
sphere. -/
abbrev SplicedClass : Type _ :=
  Quot (WhitneyClass.AgreeAfterSplicing (Tα := Tα) (Tβ := Tβ) (x := x) (y := y))

end Relation

open FloerAnalysis

section Multiplicity

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}
  {φ φ' χ : WhitneyClass (torus a) (torus b) x y} {w : S} {n m : ℤ}

/-- Splicing a sphere adds its turns to the multiplicity. -/
theorem WhitneyClass.IsSplicing.isClassMultiplicity {T : C(OnePoint ℂ, SymmetricProductSpace S d)}
    (h : φ.IsSplicing T χ) (hw : w ∈ offCurves a b) (hn : IsClassMultiplicity a b w φ n)
    (hm : HasSphereTurns SymmetricProductSpace.mk w T m) :
    IsClassMultiplicity a b w χ (n + m) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, c, ρ, rfl, rfl, hρ, hc, hT, hvu⟩ := h
  have hwa (k) : w ∉ a k := fun h => hw (Or.inl (mem_iUnion.2 ⟨k, h⟩))
  have hwb (k) : w ∉ b k := fun h => hw (Or.inr (mem_iUnion.2 ⟨k, h⟩))
  refine (CLS.hasClassMultiplicity_iff_hasWindingAt hwa hwb hv).2 ?_
  refine (HasDiscWinding.attachToDisc SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (MultiplicityUnique.continuousOn_diskExtension u) hρ hc hT
    ((CLS.hasClassMultiplicity_iff_hasWindingAt hwa hwb hu).1 hn) hm).congr fun z hz => ?_
  rw [diskExtension, dif_pos hz]
  exact (hvu ⟨z, hz⟩).symm

/-- **Classes that agree after splicing a sphere have equal multiplicities.** -/
theorem WhitneyClass.AgreeAfterSplicing.isClassMultiplicity_iff (h : φ.AgreeAfterSplicing φ')
    (hw : w ∈ offCurves a b) : IsClassMultiplicity a b w φ n ↔ IsClassMultiplicity a b w φ' n := by
  have hwa (k) : w ∉ a k := fun h => hw (Or.inl (mem_iUnion.2 ⟨k, h⟩))
  have hwb (k) : w ∉ b k := fun h => hw (Or.inr (mem_iUnion.2 ⟨k, h⟩))
  obtain ⟨T, T', χ, hT, h, h'⟩ := h
  obtain ⟨m, hm⟩ := exists_hasSphereTurns (w := w) SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff T
  have hm' := hm.of_homotopic SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff hT
  obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity hwa hwb φ
  obtain ⟨k', hk'⟩ := CLS.exists_hasClassMultiplicity hwa hwb φ'
  obtain rfl : k = k' := by
    have := DiagramClasses.hasClassMultiplicity_unique hwa hwb (h.isClassMultiplicity hw hk hm)
      (h'.isClassMultiplicity hw hk' hm')
    omega
  constructor <;> intro hn
  · rwa [DiagramClasses.hasClassMultiplicity_unique hwa hwb hn hk]
  · rwa [DiagramClasses.hasClassMultiplicity_unique hwa hwb hn hk']

end Multiplicity

end HeegaardFloer

namespace FloerAnalysis.BrokenCount

/-- Points of disjoint classes can be counted over a coarser set of classes. -/
theorem finsum_ite_ncard_eq_quot {C P : Type*} {r : C → C → Prop} {Q : C → Prop} {M : C → Set P}
    {_ : DecidablePred Q} {_ : DecidablePred fun Φ : Quot r => ∀ φ, Quot.mk r φ = Φ → Q φ}
    (hQ : ∀ φ φ', r φ φ' → (Q φ ↔ Q φ')) (hM : ∀ {O φ φ'}, O ∈ M φ → O ∈ M φ' → φ = φ')
    (hfin : Finite (Σ φ : {φ // Q φ}, M φ.1)) :
    (∑ᶠ φ, if Q φ then ((M φ).ncard : ZMod 2) else 0) =
      ∑ᶠ Φ : Quot r, if ∀ φ, Quot.mk r φ = Φ → Q φ then
        ((⋃ (φ) (_ : Quot.mk r φ = Φ), M φ).ncard : ZMod 2) else 0 := by
  have hQ' {φ φ' : C} (h : Quot.mk r φ = Quot.mk r φ') (hφ : Q φ') : Q φ :=
    (congrArg (Quot.lift Q fun _ _ h => propext (hQ _ _ h)) h).symm.mp hφ
  let e : (Σ φ : {φ // Q φ}, M φ.1) → Σ Φ : {Φ : Quot r // ∀ φ, Quot.mk r φ = Φ → Q φ},
      (⋃ (φ) (_ : Quot.mk r φ = Φ.1), M φ : Set P) := fun p =>
    ⟨⟨Quot.mk r p.1.1, fun _ h => hQ' h p.1.2⟩, p.2.1, Set.mem_iUnion₂.2 ⟨_, rfl, p.2.2⟩⟩
  have he : e.Bijective := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨φ, hφ⟩, O, hO⟩ ⟨⟨φ', hφ'⟩, O', hO'⟩ h
      have h' : O = O' := congrArg (fun p => (p.2 : P)) h
      subst h'
      obtain rfl := hM hO hO'
      rfl
    · rintro ⟨⟨Φ, hΦ⟩, O, hO⟩
      obtain ⟨φ, rfl, hφ⟩ := Set.mem_iUnion₂.1 hO
      exact ⟨⟨⟨φ, hΦ φ rfl⟩, O, hφ⟩, rfl⟩
  rw [finsum_ite_ncard hfin, finsum_ite_ncard (Finite.of_surjective e he.2),
    Nat.card_eq_of_bijective e he]

end FloerAnalysis.BrokenCount

namespace FloerAnalysis.PointedDiagram

variable (D : PointedDiagram) {x y : D.Generator}
  {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}

/-- Classes that agree after splicing a sphere have the same domains. -/
theorem isDomain_iff_of_agreeAfterSplicing (h : φ.AgreeAfterSplicing φ') {f : D.Surface → ℤ} :
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ↔
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f :=
  forall₃_congr fun _ hp _ => iff_congr (h.isClassMultiplicity_iff hp) Iff.rfl

/-- Classes that agree after splicing a sphere are equal, unless the surface has genus two and there
is one basepoint. -/
theorem eq_of_agreeAfterSplicing (hD : ¬(D.genus = 2 ∧ D.k = 1)) (h : φ.AgreeAfterSplicing φ') :
    φ = φ' := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  exact D.eq_of_isDomain hD hf ((D.isDomain_iff_of_agreeAfterSplicing h).1 hf)

/-- **Classes that agree after splicing a sphere have the same Maslov index.** -/
theorem isMaslovIndex_iff_of_agreeAfterSplicing (h : φ.AgreeAfterSplicing φ') {μ : ℤ} :
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hf' := (D.isDomain_iff_of_agreeAfterSplicing h).1 hf
  have hμ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
      ∃ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ :=
    (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses ψ).exists
  constructor <;> intro h'
  · obtain ⟨ν, hν⟩ := hμ φ'
    rwa [D.isMaslovIndex_eq_of_eqOn h' hν hf hf' fun _ _ => rfl]
  · obtain ⟨ν, hν⟩ := hμ φ
    rwa [D.isMaslovIndex_eq_of_eqOn h' hν hf' hf fun _ _ => rfl]

variable {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
  TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

variable (J x y) in
open scoped Classical in
/-- The number modulo two of the disks from `x` to `y` of index one with the multiplicities `m` at
the basepoints, counted over the coarser classes. -/
def splicedCount (m : Fin D.k → ℤ) : ZMod 2 :=
  ∑ᶠ Φ : SplicedClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
    if ∀ φ, Quot.mk _ φ = Φ → IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (m i) then
      ((⋃ (φ) (_ : Quot.mk _ φ = Φ), unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ).ncard : ZMod 2)
    else 0

/-- The number of disks is the same over both kinds of classes. -/
theorem diskCount_eq_splicedCount
    (hfin : Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J x.1 y.1)) (m : Fin D.k → ℤ) :
    (diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1 fun φ =>
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ →
        μ = 1) ∧ ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) (D.w i) φ n ↔ n = m i) = D.splicedCount x y J m := by
  have hw (i : Fin D.k) : D.w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem i
  have hu {i : Fin D.k}
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {n n' : ℤ}
      (h : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n)
      (h' : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n') : n = n' :=
    DiagramClasses.hasClassMultiplicity_unique (fun k h => hw i (Or.inl (mem_iUnion.2 ⟨k, h⟩)))
      (fun k h => hw i (Or.inr (mem_iUnion.2 ⟨k, h⟩))) h h'
  rw [HatDifferential.diskCount_congr (P' := fun φ => ∀ i, IsClassMultiplicity (range ∘ D.lower)
    (range ∘ D.upper) (D.w i) φ (m i)) fun φ hφ => ?_]
  · refine BrokenCount.finsum_ite_ncard_eq_quot (fun _ _ h => and_congr
      (D.isMaslovIndex_iff_of_agreeAfterSplicing h) (forall_congr' fun i =>
        h.isClassMultiplicity_iff (hw i))) eq_of_mem_unparametrizedModuli ?_
    refine Finite.of_injective (fun p => (⟨⟨p.1.1, p.1.2.1⟩, p.2⟩ :
      MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) J x.1 y.1)) ?_
    rintro ⟨⟨φ, hφ⟩, O⟩ ⟨⟨φ', hφ'⟩, O'⟩ h
    cases h
    rfl
  · refine ⟨fun h i => (h.2 i _).2 rfl, fun h => ⟨fun μ hμ => ?_, fun i n =>
      ⟨fun hn => hu hn (h i), fun hn => hn ▸ h i⟩⟩⟩
    exact (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses φ).unique hμ hφ

/-- **Classes of disks may be taken up to splicing a sphere**, as Ozsváth and Szabó do in genus two:
if the disks of index one between two generators are finite in number, the coefficients of the
differentials of the hat and of the minus complex are the numbers of disks over the coarser
classes. -/
theorem differentials_eq_splicedCount
    (hfin : Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J x.1 y.1)) :
    D.hatDifferential J (Finsupp.single x 1) y = D.splicedCount x y J 0 ∧
      ∀ m : Fin D.k →₀ ℕ, MvPolynomial.coeff m (minusDifferential (range ∘ D.lower)
        (range ∘ D.upper) D.w J (Finsupp.single x 1) y) = D.splicedCount x y J fun i => m i :=
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
    torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  ⟨(HatDifferential.single_apply x y).trans (D.diskCount_eq_splicedCount hfin 0),
    fun m => (MinusDifferential.coeff_single_apply hfin m).trans
      ((MinusDifferential.diskCount_eq_natCard hfin m).symm.trans
        (D.diskCount_eq_splicedCount hfin fun i => m i))⟩

end FloerAnalysis.PointedDiagram

end
