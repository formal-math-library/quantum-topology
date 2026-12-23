/-
A triple in any universe read as a coloured triple of the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.CGP.PresentationCompatible
import Canon.Bridge.Proofs.CGP.PresentationMeridian
import Canon.Bridge.Proofs.CGP.PresentationTriple.SmallModel
import Canon.CGP.CompatibleTriple
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.QuantumInvariant.CGP.Triple
import Canon.Bridge.Proofs.CGP.PresentationTriple.Core

/-!
# Triples in the other part of the library

A compact manifold of any universe has an oriented diffeomorphic copy in the lowest one.  Read on
the copy, a graph covering the points of a ribbon graph has the class of the triple as a
homomorphism on homology; compatibility, surgery gluings and the values on the meridians of the
surgery link pass to the copy.

## Main results

* `CGP.exists_omega`: the class as a homomorphism.
* `CGP.isCompatible_colouredTriple`: compatibility.
* `CGP.IsSurgeryPresentation.exists_gluing_copy`,
  `CGP.IsPresentationColouring.omega_meridian_eq`: gluing and degrees of a presentation.
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 Metric

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable {o : Manifold.Orientation (𝓡 3) M} {X₀ : Canon.ClosedOrientedManifold 3}
  {e : X₀.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
  {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {T : RibbonGraphB.InManifold C o} {A : Type} [AddCommGroup A]
  {K : Set X₀.carrier}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A point off the copy of a set has its image off the set. -/
theorem notMem_of_image_eq {S : Set M} (hK : e '' K = S) {p : X₀.carrier} (hp : p ∈ Kᶜ) :
    e p ∈ Sᶜ := fun h => by
  rw [← hK, (EquivLike.injective e).mem_set_image] at h
  exact hp h

/-- **The class as a homomorphism** on the homology of the complement in the copy. -/
theorem exists_omega (hK : e '' K = T.support) (w : singularCohomologyB ℤ ↥(T.support)ᶜ A 1) :
    ∃ θ : Canon.singularHomology 1 ↥Kᶜ →+ A, ∀ (γ : C(Circle, ↥Kᶜ))
      (γ' : C(Circle, ↥(T.support)ᶜ)), (∀ z, (γ' z : M) = e (γ z)) →
        θ (Canon.loopHomologyClass γ) =
          singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop γ') w := by
  let h : C(↥Kᶜ, ↥(T.support)ᶜ) := ⟨fun p => ⟨e p, notMem_of_image_eq hK p.2⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨f, hf⟩ := singularCohomologyB.exists_loopHomologyHom h w
  refine ⟨f, fun γ γ' hγ => ?_⟩
  rw [hf, show γ' = h.comp γ from ContinuousMap.ext fun z => Subtype.ext (hγ z)]

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons}

variable {α : Type*} {Coupon : List (Canon.TangleEnd α) → List (Canon.TangleEnd α) → Type*}

open Canon in
/-- **The degrees of the link of a presentation, on the copy.** -/
theorem IsPresentationColouring.omega_meridian_eq [Nonempty α]
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ A 1} {g : Fin Λ.graph.ribbons → A}
    (h : IsPresentationColouring Tb φ Λ κ T w g)
    (G : EmbeddedRibbonGraph α Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hG : G.numEnds = 0)
    (hdis : Disjoint (Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1).toLink.image G.image)
    (hcover : (Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1).toLink.image ∪ G.image =
      Skein.ofCoords3 '' Λ.support)
    (hT : (φ ∘ toSphereThree) '' G.image = T.support) (hK : e '' K = T.support)
    {θ : singularHomology 1 ↥Kᶜ →+ A}
    (hω : ∀ (γ : C(Circle, ↥Kᶜ)) (γ' : C(Circle, ↥(T.support)ᶜ)),
      (∀ z, (γ' z : M) = e (γ z)) → θ (loopHomologyClass γ) =
        singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop γ') w)
    (i : Fin n)
    {γ : C(Circle, ↥((Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1).toLink.image ∪ G.image)ᶜ)}
    (hγ : IsMeridianLoop (standardOrientation 3)
      ((Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1).toLink.image ∪ G.image)
      ((Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1).curve i) univ γ)
    {γ' : C(Circle, ↥Kᶜ)} (hγ' : ∀ z, (γ' z : X₀.carrier) = e.symm (φ (toSphereThree (γ z)))) :
    g (κ i) = θ (loopHomologyClass γ') := by
  let γ'' : C(Circle, ↥(T.support)ᶜ) :=
    ⟨fun z => ⟨e (γ' z), notMem_of_image_eq hK (γ' z).2⟩,
      (e.continuous.comp (continuous_subtype_val.comp γ'.continuous)).subtype_mk _⟩
  rw [hω γ' γ'' fun _ => rfl, h.evalLoop_meridian_eq G hG hdis hcover hT i hγ fun z => ?_]
  show e (γ' z) = _
  rw [hγ', e.apply_symm_apply]

section Compatible

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

open Canon in
/-- **Compatibility of the triple on the copy.** -/
theorem isCompatible_colouredTriple {Y : ColouredTriple r}
    {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {e : Y.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (he : IsOrientationPreserving Y.manifold.orientation o.toOther e)
    (hK : e '' Y.graph.image = T.support)
    (hω : ∀ (γ : C(Circle, ↥Y.graph.imageᶜ)) (γ' : C(Circle, ↥(T.support)ᶜ)),
      (∀ z, (γ' z : M) = e (γ z)) → Y.omega (loopHomologyClass γ) =
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop γ') w)
    (hstr : ∀ s : Y.graph.Strand, ∃ U : WeightModuleB r,
      Bridge.toOtherObj U = Y.graph.strandColour s ∧
      ∀ t ∈ interior (Y.graph.domain s), ∃ ν : TangentSpace (𝓡 3) (e (Y.graph.curve s t)),
        (⟨e (Y.graph.curve s t), mfderiv 𝓘(ℝ) (𝓡 3) (fun u => e (Y.graph.curve s u)) t (1 : ℝ),
            ν, U⟩ : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × WeightModuleB r) ∈
          T.strands)
    (hc : IsCompatible r T w) : Y.IsCompatible := by
  intro s γ hγ
  obtain ⟨U, hU, hsU⟩ := hstr s
  let γ' : C(Circle, ↥(T.support)ᶜ) :=
    ⟨fun z => ⟨e (γ z), notMem_of_image_eq hK (γ z).2⟩,
      (e.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
  have hγ' : IsMeridianLoop o.toOther T.support (fun t => e (Y.graph.curve s t))
      (Y.graph.domain s) γ' :=
    hγ.map_isLocalDiffeomorph e.isLocalDiffeomorph e.injective he
      (fun x => by rw [← hK, (EquivLike.injective e).mem_set_image]) strictMono_id continuous_id
      (mapsTo_id _) (fun _ _ => rfl) fun _ => rfl
  have hcont : ∀ t ∈ interior (Y.graph.domain s),
      MDifferentiableAt 𝓘(ℝ) (𝓡 3) (Y.graph.curve s) t := fun t ht =>
    (Y.graph.mdifferentiableWithinAt_curve s (interior_subset ht)).mdifferentiableAt
      (mem_interior_iff_mem_nhds.1 ht)
  obtain ⟨E, hE, hmer⟩ : ∃ E, T.IsEdge E U ∧ T.IsMeridian E γ' := by
    refine RibbonGraphB.InManifold.exists_isMeridian_of_isMeridianLoop hγ'
      (by rcases s with i | i <;> simp [EmbeddedRibbonGraph.domain, ordConnected_univ,
        ordConnected_Icc])
      (fun t ht => (e.mdifferentiable (by simp) _).comp t (hcont t ht))
      (fun t ht hzero => ?_) hsU
    have hd : mfderiv 𝓘(ℝ) (𝓡 3) (e ∘ Y.graph.curve s) t (1 : ℝ) = 0 := hzero
    rw [mfderiv_comp t (e.mdifferentiable (by simp) _) (hcont t ht)] at hd
    have hzero' : mfderiv 𝓘(ℝ) (𝓡 3) (Y.graph.curve s) t (1 : ℝ) = 0 :=
      (e.isLocalDiffeomorph _).bijective_mfderiv (by simp) |>.1 (hd.trans (map_zero _).symm)
    have hwithin : (Y.graph.velocity s t : EuclideanSpace ℝ (Fin 3)) = 0 := by
      show mfderivWithin 𝓘(ℝ) (𝓡 3) (Y.graph.curve s) (Y.graph.domain s) t (1 : ℝ) = 0
      rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)]
      exact hzero'
    rcases s with i | i
    · have hv : Y.graph.velocity (.inl i) t = mfderiv 𝓘(ℝ) (𝓡 3)
          (fun u => (Y.graph.loop i u).proj) t (1 : ℝ) := by
        show mfderivWithin _ _ _ univ t (1 : ℝ) = _
        rw [mfderivWithin_univ]
        rfl
      exact (Y.graph.isFramedLinkBand.independent i t).ne_zero 0 (hv.symm.trans hwithin)
    · exact (Y.graph.independent_edge i t (interior_subset ht)).ne_zero 0 hwithin
  rw [hω γ γ' fun _ => rfl, ← hU, Bridge.weightDegree_toOtherObj]
  exact hc E U hE γ' hmer

end Compatible

end CGP
