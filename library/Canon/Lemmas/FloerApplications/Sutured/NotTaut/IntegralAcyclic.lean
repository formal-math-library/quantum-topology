/-
The integral homology of a finger system vanishes.
-/
import Canon.Lemmas.Sutured.NotTaut.FingerAcyclic

/-!
# The acyclic pairing over the integers

The pairing of the generators of a finger system only uses that a non-zero count comes from a
class with discs and a non-negative domain.  So it works for the signed counts of any coherent
system of orientations: the homology over the integers vanishes once the differential squares to
zero and the bigons have counts plus or minus one.

## Main results

* `FarFloer.SuturedNotTaut.exists_class_of_signedCount_ne_zero`: what a non-zero count has.
* `FarFloer.SuturedNotTaut.subsingleton_homology`: the homology of a finger system.
-/

noncomputable section

open Set HeegaardFloer Sutured
open Manifold3 (circleSet)
open scoped Manifold ContDiff

namespace FarFloer.SuturedNotTaut

/-- A non-zero signed count comes from a class that is counted and has discs. -/
theorem exists_class_of_signedCount_ne_zero {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (or : CoherentOrientation 𝒥 Tα Tβ) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {x y : ↥(Tα ∩ Tβ)} {P : WhitneyClass Tα Tβ (x : X) y → Prop}
    (h : or.signedCount J x y P ≠ 0) :
    ∃ φ, P φ ∧ (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ).Nonempty := by
  classical
  obtain ⟨φ, hφ⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
  split_ifs at hφ with hP
  · obtain ⟨O, hO⟩ := not_forall.1 fun h' => hφ (finsum_eq_zero_of_forall_eq_zero h')
    exact ⟨φ, hP, O, by_contra fun hne => hO (by rw [finsum_eq_if, if_neg hne])⟩
  · exact absurd rfl hφ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)}
  (F : FingerSystem E Pl Pu) [Nonempty E.Surface]

open Classical in
/-- **The homology over the integers of a finger system vanishes**, once the differential squares
to zero, counted classes with discs have non-negative domains and the bigons have counts plus or
minus one, for which one may assume that every counted class with discs between their ends has
the bigon as domain. -/
theorem subsingleton_homology
    (T : SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper)) (J : T.Path) (or : T.Orientations)
    (hχ : ∀ C, AlgebraicTopology.eulerCharacteristic ↥(F.piece C) +
      pieceEnds E.lower F.source Pl Pu (F.piece C) ≤ 0)
    (hdefect : ∀ x y f μ, E.IsClassDomain x y f μ → ∀ C,
      F.defect (x : E.SymProduct) C = F.defect (y : E.SymProduct) C)
    (hindex : ∀ x f μ, E.IsClassDomain x x f μ → ∀ m : Fin F.count → ℤ,
      (∀ p ∉ circleSet E.lower ∪ circleSet E.upper, f p = ∑ C, m C * F.dom C p) →
        μ = ∑ C, m C * F.pieceIndex (x : E.SymProduct) C)
    (htail : ∀ x y : E.Generator, ∀ C, ∀ t ∈ F.levels C,
      F.edge C t false ∈ SymmetricProductSpace.points (x : E.SymProduct) →
      SymmetricProductSpace.points (y : E.SymProduct) =
        (SymmetricProductSpace.points (x : E.SymProduct)).erase (F.edge C t false) +
          {F.edge C t true} →
      E.IsClassDomain x y ((F.tail C t).indicator 1) 1)
    (hbigon : ∀ x y : E.Generator, ∀ C, ∀ t ∈ F.levels C,
      F.edge C t false ∈ SymmetricProductSpace.points (x : E.SymProduct) →
      SymmetricProductSpace.points (y : E.SymProduct) =
        (SymmetricProductSpace.points (x : E.SymProduct)).erase (F.edge C t false) +
          {F.edge C t true} →
      (∀ φ, E.IsCounted x y φ →
        (unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1 (torus (range ∘ E.lower))
          (torus (range ∘ E.upper)) (x : E.SymProduct) (y : E.SymProduct) φ).Nonempty →
        ∀ f, FloerAnalysis.IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f →
          ∀ p ∉ circleSet E.lower ∪ circleSet E.upper, f p = (F.tail C t).indicator 1 p) →
      IsUnit (or.signedCount J.1 x y (E.IsCounted x y)))
    (hpos : ∀ x y : E.Generator, ∀ φ, E.IsCounted x y φ →
      (unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1 (torus (range ∘ E.lower))
        (torus (range ∘ E.upper)) (x : E.SymProduct) (y : E.SymProduct) φ).Nonempty →
      ∀ f, FloerAnalysis.IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f →
        ∀ p ∉ circleSet E.lower ∪ circleSet E.upper, 0 ≤ f p)
    (hd : ∀ c, or.signedDifferential J.1 E.IsCounted univ
      (or.signedDifferential J.1 E.IsCounted univ c) = 0) :
    Subsingleton (T.homology J or univ) := by
  classical
  have := E.t2Space_surface
  have : Finite E.Generator := (FloerAnalysis.finite_generators E.isCurveFamily_lower
    E.isCurveFamily_upper E.transverse).to_subtype
  obtain ⟨A, e, he, huniq, hacyclic⟩ := F.exists_acyclicPairing
    (fun x y : E.Generator => if or.signedCount J.1 x y (E.IsCounted x y) = 0 then 0 else 1)
    hχ hdefect hindex htail fun x y hn => by
      have hne : or.signedCount J.1 x y (E.IsCounted x y) ≠ 0 := fun h => hn (if_pos h)
      obtain ⟨φ, hφ, hO⟩ := exists_class_of_signedCount_ne_zero or hne
      obtain ⟨f, hf, hcls⟩ := hφ.exists_isClassDomain
      exact ⟨f, hcls, hpos x y φ hφ hO f hf⟩
  let A' : Set ↥(univ : Set E.Generator) := Subtype.val ⁻¹' A
  let e' : ↥A' ≃ ↥A'ᶜ :=
    { toFun := fun a => ⟨⟨(e ⟨a.1.1, a.2⟩).1, trivial⟩, (e ⟨a.1.1, a.2⟩).2⟩
      invFun := fun b => ⟨⟨(e.symm ⟨b.1.1, b.2⟩).1, trivial⟩, (e.symm ⟨b.1.1, b.2⟩).2⟩
      left_inv := fun a => by ext; simp
      right_inv := fun b => by ext; simp }
  refine SurfaceFloerData.subsingleton_homology_of_acyclicPairing T J or e' hd (fun a => ?_)
    fun a hloop => hacyclic ⟨a.1.1, a.2⟩ ?_
  · obtain ⟨C, t, ht, hx, hy⟩ := he ⟨a.1.1, a.2⟩
    refine hbigon _ _ C t ht hx hy fun φ hφ hne f hf => ?_
    exact huniq ⟨a.1.1, a.2⟩ C t ht hx hy f
      ⟨φ, hf, (hφ.1 1).2 rfl, fun p hp => (hφ.2 p hp (f p)).1 ((hf p hp.1 (f p)).2 rfl)⟩
      (hpos _ _ φ hφ hne f hf)
  · refine Relation.TransGen.lift (fun b : ↥A' => (⟨b.1.1, b.2⟩ : ↥A)) (fun b c hbc => ?_) _ _ hloop
    refine ⟨fun h => hbc.1
      (Subtype.ext (Subtype.ext (congrArg (fun z : ↥A => (z : E.Generator)) h))), ?_⟩
    exact ne_of_eq_of_ne (if_neg hbc.2) one_ne_zero

end FarFloer.SuturedNotTaut

end
