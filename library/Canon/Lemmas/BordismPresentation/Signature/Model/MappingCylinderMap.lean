/-
Maps out of the closed-up 3-manifold of a mapping cylinder.
-/
import Canon.Bordism.TwoMappingCylinder
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Rim
import Canon.Lemmas.BordismPresentation.Signature.Model.Good
import Canon.Lemmas.BordismPresentation.Signature.Parts

/-!
# Maps out of the closed-up 3-manifold of a mapping cylinder

Continuous maps of the five pieces of a closed-up 3-manifold which agree on the eight faces are
one continuous map.  When the class of the bordism is that of the mapping cylinder of `ψ`, a map
`Φ` of the bounding 3-manifold of the source into that of the target which is `ψ` on the surface
and the identity on the bounding surfaces of the ends gives a map of the closed-up 3-manifold
onto the bounding 3-manifold of the target: it is `Φ` on the source, the identity on the target,
the projection on the two cylinders and `ψ` after the projection on the bordism.  A map `Φ` in
the other direction gives in the same way a map onto the bounding 3-manifold of the source.

## Main results

* `BordismB.CSig.TwoHom.exists_continuousMap`: five maps which agree on the faces are one.
* `BordismB.CSig.TwoHom.isTargetGood_of_isMappingCylinder`,
  `BordismB.CSig.TwoHom.isSourceGood_of_isMappingCylinder`.
-/

open scoped Manifold ContDiff
open Set Function Topology Manifold BordismPresentation.Signature

noncomputable section

namespace BordismB.CSig

variable {A B : Obj} {f g : Hom A B}

/-- Five continuous maps of the pieces of a closed-up 3-manifold which agree on the eight faces
are one continuous map. -/
theorem TwoHom.exists_continuousMap (x : TwoHom f g) {Y : Type*} [TopologicalSpace Y]
    {φS : f.bounding.carrier → Y} {φI : (TwoBordism.cylinder A.bounding).carrier → Y}
    {φX : x.bordism.carrier → Y} {φO : (TwoBordism.cylinder B.bounding.reverse).carrier → Y}
    {φT : g.bounding.carrier → Y} (hS : Continuous φS) (hI : Continuous φI)
    (hX : Continuous φX) (hO : Continuous φO) (hT : Continuous φT)
    (hφ : FacesAgree (X := x.bordism) φS φI φX φO φT) :
    ∃ φ : C(x.closed.carrier, Y), (∀ p, φ (x.inclSource p) = φS p) ∧
      (∀ p, φ (x.inclIn p) = φI p) ∧ (∀ p, φ (x.inclBordism p) = φX p) ∧
      (∀ p, φ (x.inclOut p) = φO p) ∧ ∀ p, φ (x.inclTarget p) = φT p := by
  obtain ⟨φ, h₁, h₂, h₃, h₄, h₅⟩ := x.isClosedUp.exists_map hφ
  obtain ⟨⟨cS, cI, cX, cO, cT⟩, hcov⟩ := x.continuous_incl_and_cover
  have piece : ∀ {P : Type} [TopologicalSpace P] [CompactSpace P] {i : P → x.closed.carrier}
      {u : P → Y}, Continuous i → Continuous u → (∀ p, φ (i p) = u p) →
      IsClosed (range i) ∧ ContinuousOn φ (range i) := by
    intro P _ _ i u hi hu he
    refine ⟨(isCompact_range hi).isClosed, continuousOn_iff_isClosed.2 fun t ht => ?_⟩
    refine ⟨i '' (u ⁻¹' t), ((ht.preimage hu).isCompact.image hi).isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, p, rfl⟩
      exact ⟨⟨p, show u p ∈ t from he p ▸ hz, rfl⟩, p, rfl⟩
    · rintro ⟨⟨p, hp, rfl⟩, hz⟩
      exact ⟨show φ (i p) ∈ t from (he p).symm ▸ hp, hz⟩
  obtain ⟨c₁, d₁⟩ := piece cS hS h₁
  obtain ⟨c₂, d₂⟩ := piece cI hI h₂
  obtain ⟨c₃, d₃⟩ := piece cX hX h₃
  obtain ⟨c₄, d₄⟩ := piece cO hO h₄
  obtain ⟨c₅, d₅⟩ := piece cT hT h₅
  have hu : range x.inclSource ∪ (range x.inclIn ∪ (range x.inclBordism ∪
      (range x.inclOut ∪ range x.inclTarget))) = univ := eq_univ_of_forall fun q => by
    simpa only [mem_union] using hcov q
  refine ⟨⟨φ, continuousOn_univ.1 (hu ▸ ?_)⟩, h₁, h₂, h₃, h₄, h₅⟩
  exact d₁.union_of_isClosed (d₂.union_of_isClosed (d₃.union_of_isClosed
    (d₄.union_of_isClosed d₅ c₄ c₅) c₃ (c₄.union c₅)) c₂ (c₃.union (c₄.union c₅))) c₁
    (c₂.union (c₃.union (c₄.union c₅)))

/-- The projection of a bordism in the class of a mapping cylinder onto the surface of the
source: the identity on the source, the inverse of `ψ` on the target and the projection on the
sides. -/
theorem TwoHom.exists_projection_of_isMappingCylinder (x : TwoHom f g)
    {ψ : f.bordism.carrier → g.bordism.carrier}
    (hψ : (TwoBordism.Class.mk x.bordism).IsMappingCylinder ψ) :
    ∃ r : x.bordism.carrier → f.bordism.carrier, Continuous r ∧ Continuous ψ ∧
        (∀ p, r (x.bordism.sourceCollar (halfLineMk 0, p)) = p) ∧
      (∀ p, ψ (r (x.bordism.targetCollar (halfLineMk 0, p))) = p) ∧
      (∀ (u : Icc (0 : ℝ) 1) (y : A.manifold.carrier),
        r (x.bordism.inCollar (halfLineMk 0, (cylinderDiffeomorph A.manifold).symm (u, y))) =
          f.bordism.inEnd y) ∧
      (∀ (u : Icc (0 : ℝ) 1) (y : B.manifold.carrier),
        r (x.bordism.outCollar (halfLineMk 0, (cylinderDiffeomorph B.manifold).symm (u, y))) =
          f.bordism.outEnd y) ∧
      (∀ y, ψ (f.bordism.inEnd y) = g.bordism.inEnd y) ∧
      ∀ y, ψ (f.bordism.outEnd y) = g.bordism.outEnd y := by
  obtain ⟨Ψ, hΨ, hin, hout, hΨψ, hc⟩ := hψ
  obtain ⟨θ, -, ε, hε, hs, ht, hi, ho⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hc
  have hlt : ∀ {Z : Type} (q : Z), ((halfLineMk 0, q) : EuclideanHalfSpace 1 × Z).1.1 0 < ε :=
    fun q => Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε q
  refine ⟨fun p => (θ p : Icc (0 : ℝ) 1 × f.bordism.carrier).2,
    continuous_snd.comp θ.continuous, ?_, fun p => ?_, fun p => ?_, fun u y => ?_,
    fun u y => ?_, fun y => ?_, fun y => ?_⟩
  · exact (funext hΨψ : ⇑Ψ = ψ) ▸ Ψ.continuous
  · exact congrArg Prod.snd (hs _ (hlt p))
  · refine (congrArg ψ (congrArg Prod.snd (ht _ (hlt p)))).trans ?_
    exact (hΨψ _).symm.trans (Ψ.apply_symm_apply p)
  · refine (congrArg Prod.snd (hi _ (hlt _))).trans ?_
    show f.bordism.inCollar (halfLineMk 0, (cylinderDiffeomorph A.manifold
      ((cylinderDiffeomorph A.manifold).symm (u, y))).2) = _
    rw [Diffeomorph.apply_symm_apply]
    rfl
  · refine (congrArg Prod.snd (ho _ (hlt _))).trans ?_
    show f.bordism.outCollar (halfLineMk 0, (cylinderDiffeomorph B.manifold
      ((cylinderDiffeomorph B.manifold).symm (u, y))).2) = _
    rw [Diffeomorph.apply_symm_apply]
    rfl
  · obtain ⟨δ, hδ, h⟩ := hin
    rw [← hΨψ]
    exact h (halfLineMk 0, y) (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hδ y)
  · obtain ⟨δ, hδ, h⟩ := hout
    rw [← hΨψ]
    exact h (halfLineMk 0, y) (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hδ y)

/-- The inclusions into the closed-up surface and its inclusion in the bounding 3-manifold are
continuous. -/
theorem Hom.continuous_incl (f : Hom A B) :
    (Continuous f.inclBordism ∧ Continuous f.inclIn ∧ Continuous f.inclOut) ∧
      Continuous f.boundaryIncl := by
  obtain ⟨G, a₁, a₂, c, hG, hC, hI, hS⟩ := f.isClosedUp
  exact ⟨⟨hS ▸ hC.continuous_left.comp hG.continuous_right,
    hI ▸ hC.continuous_left.comp hG.continuous_left, hC.continuous_right⟩,
    f.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)⟩

variable {x : TwoHom f g} {ψ : f.bordism.carrier → g.bordism.carrier}

/-- **A mapping cylinder is good at its target** when the diffeomorphism extends to a map of the
bounding 3-manifolds which is the identity on the bounding surfaces of the ends. -/
theorem TwoHom.isTargetGood_of_isMappingCylinder
    (hψ : (TwoBordism.Class.mk x.bordism).IsMappingCylinder ψ)
    {Φ : f.bounding.carrier → g.bounding.carrier} (hΦ : Continuous Φ)
    (hin : ∀ p, Φ (f.boundaryIncl (f.inclIn p)) = g.boundaryIncl (g.inclIn p))
    (hS : ∀ p, Φ (f.boundaryIncl (f.inclBordism p)) = g.boundaryIncl (g.inclBordism (ψ p)))
    (hout : ∀ p, Φ (f.boundaryIncl (f.inclOut p)) = g.boundaryIncl (g.inclOut p)) :
    IsTargetGood x := by
  obtain ⟨r, hr, -, r₀, r₁, rIn, rOut, hψin, hψout⟩ :=
    x.exists_projection_of_isMappingCylinder hψ
  obtain ⟨⟨cS, cI, cO⟩, cb⟩ := g.continuous_incl
  obtain ⟨⟨cS', -, -⟩, cb'⟩ := f.continuous_incl
  obtain ⟨φ, -, hI, -, hO, hT⟩ := x.exists_continuousMap (φS := Φ)
    (φI := fun q : Icc (0 : ℝ) 1 × A.bounding.carrier => g.boundaryIncl (g.inclIn q.2))
    (φX := fun q => Φ (f.boundaryIncl (f.inclBordism (r q))))
    (φO := fun q : Icc (0 : ℝ) 1 × B.bounding.reverse.carrier => g.boundaryIncl (g.inclOut q.2))
    (φT := id) hΦ (cb.comp (cI.comp continuous_snd)) (hΦ.comp (cb'.comp (cS'.comp hr)))
    (cb.comp (cO.comp continuous_snd)) continuous_id
    ⟨⟨hin, fun p => by simp only [r₀], hout⟩,
      ⟨fun _ => rfl, fun p => by simp only [hS, r₁, id_eq], fun _ => rfl⟩,
      fun u y => by simp only [rIn, hS, hψin, g.inclIn_outEnd],
      fun u y => by
        simp only [rOut, hS, hψout]
        exact congrArg g.boundaryIncl (g.inclOut_outEnd y).symm⟩
  exact ⟨φ, φ.continuous, hT, fun u p => hI (u, p), fun u p => hO (u, p)⟩

/-- **A mapping cylinder is good at its source** when the inverse of the diffeomorphism extends
to a map of the bounding 3-manifolds which is the identity on the bounding surfaces of the
ends. -/
theorem TwoHom.isSourceGood_of_isMappingCylinder
    (hψ : (TwoBordism.Class.mk x.bordism).IsMappingCylinder ψ)
    {Φ : g.bounding.carrier → f.bounding.carrier} (hΦ : Continuous Φ)
    (hin : ∀ p, Φ (g.boundaryIncl (g.inclIn p)) = f.boundaryIncl (f.inclIn p))
    (hS : ∀ p, Φ (g.boundaryIncl (g.inclBordism (ψ p))) = f.boundaryIncl (f.inclBordism p))
    (hout : ∀ p, Φ (g.boundaryIncl (g.inclOut p)) = f.boundaryIncl (f.inclOut p)) :
    IsSourceGood x := by
  obtain ⟨r, hr, -, r₀, r₁, rIn, rOut, -, -⟩ := x.exists_projection_of_isMappingCylinder hψ
  obtain ⟨⟨cS, cI, cO⟩, cb⟩ := f.continuous_incl
  obtain ⟨φ, hT, hI, -, hO, -⟩ := x.exists_continuousMap (φS := id)
    (φI := fun q : Icc (0 : ℝ) 1 × A.bounding.carrier => f.boundaryIncl (f.inclIn q.2))
    (φX := fun q => f.boundaryIncl (f.inclBordism (r q)))
    (φO := fun q : Icc (0 : ℝ) 1 × B.bounding.reverse.carrier => f.boundaryIncl (f.inclOut q.2))
    (φT := Φ) continuous_id (cb.comp (cI.comp continuous_snd)) (cb.comp (cS.comp hr))
    (cb.comp (cO.comp continuous_snd)) hΦ
    ⟨⟨fun _ => rfl, fun p => by simp only [r₀, id_eq], fun _ => rfl⟩,
      ⟨hin, fun p => by
        have h := hS (r (x.bordism.targetCollar (halfLineMk 0, p)))
        rwa [r₁] at h, hout⟩,
      fun u y => by simp only [rIn, f.inclIn_outEnd],
      fun u y => by
        simp only [rOut]
        exact congrArg f.boundaryIncl (f.inclOut_outEnd y).symm⟩
  exact ⟨φ, φ.continuous, hT, fun u p => hI (u, p), fun u p => hO (u, p)⟩

end BordismB.CSig

namespace BordismPresentation.Signature

open BordismB.CSig

/-- The inclusion of the outgoing bounding surface in the bounding 3-manifold is a closed
embedding. -/
theorem isClosedEmbedding_boundaryIncl_inclOut {A B : Obj} (f : Hom A B) :
    IsClosedEmbedding fun y : B.bounding.carrier => f.boundaryIncl (f.inclOut y) := by
  refine (f.continuous_incl.2.comp f.continuous_incl.1.2.2).isClosedEmbedding fun y y' h => ?_
  obtain ⟨G, c₁, c₂, c, hG, hC, -, -⟩ := f.isClosedUp
  exact hC.injective_right (congrArg Prod.snd (f.bounding.injective_targetCollar h))

end BordismPresentation.Signature

end
