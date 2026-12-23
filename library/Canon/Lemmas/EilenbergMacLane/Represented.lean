import Canon.Lemmas.ComplementaryLemmas.LinearSphere.Classification
import Canon.Lemmas.ComplementaryLemmas.LinearSphere.Loops
import Canon.Lemmas.ComplementaryLemmas.SingularTheory.WeakEquivalence
import Canon.Lemmas.EilenbergMacLane.FundamentalClass
import Canon.Lemmas.EilenbergMacLane.SphereDetection
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.RealizationCWComplex
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.Topology.CWComplex.Sphere

/-!
# Eilenberg–MacLane spaces represent singular cohomology

Let `K` be an Eilenberg–MacLane space `K(A, n)`, `n ≥ 2`, with fundamental class `ι`. For a space
`X` of the homotopy type of a CW complex every class of `H^n(X; A)` is the pullback of `ι` along a
map from `X` to `K` that is unique up to homotopy.

## Main definitions and results

* `EilenbergMacLane.linearClass`: the fundamental class of the space of linear combinations of
  points of a sphere, with `EilenbergMacLane.isFundamentalClass_linearClass`.
* `EilenbergMacLane.IsFundamentalClass.exists_map_eq_of_cw`,
  `EilenbergMacLane.IsFundamentalClass.homotopic_of_cw`: the representation of cohomology.
* `EilenbergMacLane.hasCWHomotopyType_of_dominated`: a space dominated by a CW complex has the
  homotopy type of a CW complex.
-/

open AlgebraicTopology CategoryTheory Metric Opposite Simplicial Topology
open ComplementaryLemmas (LinearSphere)
open scoped Topology

noncomputable section

namespace EilenbergMacLane

section WeakEquivalence

variable {X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]

/-- The map of singular complexes of a weak homotopy equivalence is a weak homotopy equivalence. -/
theorem isWeakEquivalence_toSSet_map {f : C(A, B)} (hf : f.IsWeakHomotopyEquiv) :
    HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom f)) := by
  let e := ComplementaryLemmas.SingularTheory.endPathsEquiv f
  have h₁ : HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom e.toFun)) :=
    CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv _
      ⟨e.invFun, e.left_inv, e.right_inv⟩
  have h₂ : HigherCat.IsWeakEquivalence
      (TopCat.toSSet.map (TopCat.ofHom (DeltaGeneratedQuillen.endPathsStart f))) := by
    refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms ?_
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact ComplementaryLemmas.SingularTheory.hasLiftingProperty_endPathsStart hf n
  have h := h₁.comp h₂
  rwa [← Functor.map_comp] at h

/-- Maps from a space of the homotopy type of a CW complex are homotopic when their composites with
a weak homotopy equivalence are. -/
theorem homotopic_of_comp (hX : HasCWHomotopyType X) {f : C(A, B)} (hf : f.IsWeakHomotopyEquiv)
    {g h : C(X, A)} (e : (f.comp g).Homotopic (f.comp h)) : g.Homotopic h := by
  refine ComplementaryLemmas.RealizedMap.homotopic_of_mk_comp_eq (X := TopCat.of X) (T := TopCat.of A) hX
    (isWeakEquivalence_toSSet_map hf) (f := TopCat.ofHom g) (g := TopCat.ofHom h) ?_
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact CobordismProgram.mk_toSSet_eq_of_homotopic e

/-- Every space is the target of a weak homotopy equivalence from a CW complex. -/
theorem exists_weakHomotopyEquiv (B : Type) [TopologicalSpace B] :
    ∃ (T : Type) (_ : TopologicalSpace T) (f : C(T, B)),
      HasCWHomotopyType T ∧ f.IsWeakHomotopyEquiv := by
  let S := TopCat.toSSet.obj (TopCat.of B)
  let := FoundationalLemmas.OmegaExamples.realizationCWComplex S
  have := SSet.t2Space_toTop (X := S)
  exact ⟨SSet.toTop.obj S, inferInstance, (sSetTopAdj.counit.app (TopCat.of B)).hom,
    ⟨SSet.toTop.obj S, inferInstance, ({} : CWSpace (SSet.toTop.obj S)), ⟨.refl _⟩⟩,
    FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_counit _⟩

/-- A space dominated by a CW complex has the homotopy type of a CW complex. -/
theorem hasCWHomotopyType_of_dominated (hA : HasCWHomotopyType A) (i : C(X, A)) (r : C(A, X))
    (h : (r.comp i).Homotopic (.id X)) : HasCWHomotopyType X := by
  obtain ⟨T, _, f, hT, hf⟩ := exists_weakHomotopyEquiv X
  obtain ⟨s, hs⟩ := ComplementaryLemmas.RealizedMap.exists_comp_homotopic hA hf r
  have h₁ : (f.comp (s.comp i)).Homotopic (.id X) := (hs.comp (.refl i)).trans h
  have h₂ : ((s.comp i).comp f).Homotopic (.id T) := homotopic_of_comp hT hf (h₁.comp (.refl f))
  obtain ⟨K, _, hK, ⟨e⟩⟩ := hT
  exact ⟨K, inferInstance, hK, ⟨(⟨s.comp i, f, h₁, h₂⟩ : ContinuousMap.HomotopyEquiv X T).trans e⟩⟩

end WeakEquivalence

section Linear

variable (A : Type) [AddCommGroup A] (n : ℕ)

/-- The fundamental class of the space of linear combinations of points of the `n`-sphere with
coefficients in `A`. -/
def linearClass : singularCohomologyB ℤ (LinearSphere A n) A n :=
  Submodule.Quotient.mk ⟨ComplementaryLemmas.LinearSphere.universal A n,
    ComplementaryLemmas.LinearSphere.coboundary_universal A n⟩

variable {A n} {X : Type} [TopologicalSpace X]

/-- Two cocycles have the same class exactly when their difference is a coboundary. -/
theorem mk_eq_mk_iff (a b : singularCocyclesB ℤ X A n) :
    (Submodule.Quotient.mk a : singularCohomologyB ℤ X A n) = Submodule.Quotient.mk b ↔
      StableMappingClass.IsCoboundary (a.1 - b.1) := by
  refine (Submodule.Quotient.eq _).trans ?_
  cases n with
  | zero => exact Submodule.mem_bot ℤ
  | succ n => rfl

/-- Every class of a CW complex is the pullback of the fundamental class. -/
theorem exists_map_linearClass (hX : HasCWHomotopyType X) (a : singularCohomologyB ℤ X A n) :
    ∃ f : C(X, LinearSphere A n), singularCohomologyB.map ℤ A n f (linearClass A n) = a := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨f, hf⟩ := ComplementaryLemmas.LinearSphere.exists_isCoboundary_mapCocycle_sub
    (X := TopCat.of X) hX (c := z.1) z.2
  exact ⟨f, (mk_eq_mk_iff _ _).2 hf⟩

/-- Maps of a CW complex with the same pullback of the fundamental class are homotopic. -/
theorem homotopic_of_map_linearClass_eq (hX : HasCWHomotopyType X) {f g : C(X, LinearSphere A n)}
    (h : singularCohomologyB.map ℤ A n f (linearClass A n) =
      singularCohomologyB.map ℤ A n g (linearClass A n)) : f.Homotopic g :=
  ComplementaryLemmas.LinearSphere.homotopic_of_isCoboundary (X := TopCat.of X) hX
    ((mk_eq_mk_iff _ _).1 h)

/-- The homotopy groups of the space of linear combinations of points of the `n`-sphere are trivial
at every point in all dimensions but `n`. -/
theorem subsingleton_linearSphere (hn : n ≠ 0) {m : ℕ} (hm : m ≠ n) (y : LinearSphere A n) :
    Subsingleton (π_ m (LinearSphere A n) y) := by
  let y₀ := (OrthogonalSpectrum.reducedLinearization A).base n
  have h (m : ℕ) (hm : m ≠ n) : Subsingleton (π_ m (LinearSphere A n) y₀) :=
    HomotopyGroup.subsingleton_iff.2 fun p => ComplementaryLemmas.LinearSphere.homotopic_const hm p
  have h₀ : Subsingleton (ZerothHomotopy (LinearSphere A n)) :=
    have := h 0 hn.symm
    (HomotopyGroup.pi0EquivZerothHomotopy (x := y₀)).symm.subsingleton
  cases m with
  | zero => exact (HomotopyGroup.pi0EquivZerothHomotopy (x := y)).subsingleton
  | succ m =>
    exact HomotopyGroup.subsingleton_of_joined (Quotient.exact (h₀.elim
      (Quotient.mk (pathSetoid (LinearSphere A n)) y₀) (Quotient.mk _ y))) (h _ hm)

/-- The sphere has the homotopy type of a CW complex. -/
theorem hasCWHomotopyType_sphere (n : ℕ) :
    HasCWHomotopyType (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  have ⟨_⟩ := EuclideanSpace.nonempty_cwComplex_sphere n
  ⟨_, inferInstance, ({} : CWSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)), ⟨.refl _⟩⟩

/-- The space of linear combinations of points of the `n`-sphere is an Eilenberg–MacLane space. -/
theorem isFundamentalClass_linearClass (hn : n ≠ 0) : IsFundamentalClass (linearClass A n) where
  nonempty := ⟨(OrthogonalSpectrum.reducedLinearization A).base n⟩
  subsingleton _ hm y := subsingleton_linearSphere hn hm y
  exists_map_eq a := exists_map_linearClass (hasCWHomotopyType_sphere n) a
  homotopic _ _ h := homotopic_of_map_linearClass_eq (hasCWHomotopyType_sphere n) h

end Linear

namespace IsFundamentalClass

variable {K A : Type} [TopologicalSpace K] [AddCommGroup A] {n : ℕ}
  {ι : singularCohomologyB ℤ K A n}

/-- An Eilenberg–MacLane space and the space of linear combinations of points of a sphere are the
targets of two weak homotopy equivalences from one CW complex, which pull the fundamental classes
back to one class. -/
theorem exists_weakHomotopyEquiv (h : IsFundamentalClass ι) (hn : 2 ≤ n) :
    ∃ (T : Type) (_ : TopologicalSpace T) (f : C(T, K)) (g : C(T, LinearSphere A n)),
      HasCWHomotopyType T ∧ f.IsWeakHomotopyEquiv ∧ g.IsWeakHomotopyEquiv ∧
        singularCohomologyB.map ℤ A n f ι = singularCohomologyB.map ℤ A n g (linearClass A n) := by
  obtain ⟨T, _, f, hT, hf⟩ := EilenbergMacLane.exists_weakHomotopyEquiv K
  obtain ⟨g, hg⟩ := exists_map_linearClass hT (singularCohomologyB.map ℤ A n f ι)
  have hS := hasCWHomotopyType_sphere n
  have key {X : Type} [TopologicalSpace X] (a : C(X, T)) :
      singularCohomologyB.map ℤ A n (g.comp a) (linearClass A n) =
        singularCohomologyB.map ℤ A n (f.comp a) ι := by
    rw [singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, hg]
  have : Nonempty K := h.nonempty
  have : Nonempty T := by
    obtain ⟨t, -⟩ := hf.1.2 (Quotient.mk _ (Classical.arbitrary K))
    exact ⟨t.out⟩
  have : Nonempty (LinearSphere A n) := ⟨(OrthogonalSpectrum.reducedLinearization A).base n⟩
  refine ⟨T, inferInstance, f, g, hT, hf, isWeakHomotopyEquiv_of_sphere hn (fun m hm t => ?_)
    (fun m hm => subsingleton_linearSphere (by omega) hm) (fun a b e => ?_) fun b => ?_, hg.symm⟩
  · have := h.subsingleton m hm (f t)
    exact (hf.2 m t).1.subsingleton
  · refine homotopic_of_comp hS hf (h.homotopic _ _ ?_)
    rw [← key, ← key]
    rw [singularCohomologyB.map_eq_of_homotopic _ _ _ e]
  · obtain ⟨c, hc⟩ := h.exists_map_eq (singularCohomologyB.map ℤ A n b (linearClass A n))
    obtain ⟨a, ha⟩ := ComplementaryLemmas.RealizedMap.exists_comp_homotopic hS hf c
    refine ⟨a, homotopic_of_map_linearClass_eq hS ?_⟩
    rw [key, singularCohomologyB.map_eq_of_homotopic _ _ _ ha, hc]

variable {X : Type} [TopologicalSpace X]

/-- **Eilenberg–MacLane spaces represent singular cohomology**: every class of a CW complex is the
pullback of the fundamental class. -/
theorem exists_map_eq_of_cw (h : IsFundamentalClass ι) (hn : 2 ≤ n) (hX : HasCWHomotopyType X)
    (a : singularCohomologyB ℤ X A n) : ∃ f : C(X, K), singularCohomologyB.map ℤ A n f ι = a := by
  obtain ⟨T, _, f, g, hT, hf, hg, e⟩ := h.exists_weakHomotopyEquiv hn
  obtain ⟨b, rfl⟩ := exists_map_linearClass hX a
  obtain ⟨c, hc⟩ := ComplementaryLemmas.RealizedMap.exists_comp_homotopic hX hg b
  refine ⟨f.comp c, ?_⟩
  rw [← singularCohomologyB.map_eq_of_homotopic _ _ _ hc, singularCohomologyB.map_comp,
    singularCohomologyB.map_comp, LinearMap.comp_apply, LinearMap.comp_apply, e]

/-- **Eilenberg–MacLane spaces represent singular cohomology**: maps of a CW complex with the same
pullback of the fundamental class are homotopic. -/
theorem homotopic_of_cw (h : IsFundamentalClass ι) (hn : 2 ≤ n) (hX : HasCWHomotopyType X)
    {a b : C(X, K)} (e : singularCohomologyB.map ℤ A n a ι = singularCohomologyB.map ℤ A n b ι) :
    a.Homotopic b := by
  obtain ⟨T, _, f, g, hT, hf, hg, e'⟩ := h.exists_weakHomotopyEquiv hn
  obtain ⟨a', ha⟩ := ComplementaryLemmas.RealizedMap.exists_comp_homotopic hX hf a
  obtain ⟨b', hb⟩ := ComplementaryLemmas.RealizedMap.exists_comp_homotopic hX hf b
  have key (c : C(X, T)) : singularCohomologyB.map ℤ A n (g.comp c) (linearClass A n) =
      singularCohomologyB.map ℤ A n (f.comp c) ι := by
    rw [singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, e']
  refine ha.symm.trans (((ContinuousMap.Homotopic.refl f).comp (homotopic_of_comp hX hg
    (homotopic_of_map_linearClass_eq hX ?_))).trans hb)
  rw [key, key, singularCohomologyB.map_eq_of_homotopic _ _ _ ha,
    singularCohomologyB.map_eq_of_homotopic _ _ _ hb, e]

end IsFundamentalClass

end EilenbergMacLane
