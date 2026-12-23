/-
Twists absorbed in the bordism: signatures determine the classes of the 2-morphisms.
-/
import Canon.Lemmas.BordismPresentation.Signature.Determined
import Canon.Lemmas.BordismPresentation.Signature.FourBound.ClosedParam
import Canon.Lemmas.BordismPresentation.Signature.FourBound.InteriorGluing
import Canon.Lemmas.BordismPresentation.Signature.FourBound.InteriorSignature
import Canon.Lemmas.BordismPresentation.Signature.FourBound.TwistTransfer
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.Transplant
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.TwistRealised
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ThreeBound

/-!
# Twists absorbed in the bordism

Let the bounding manifolds of two representatives have equal signatures along a diffeomorphism of
the closed-up 3-manifolds.  Over a component of the boundary the difference of the two interiors
has signature zero, so it is a twisted sphere as soon as the twist classes and one further class
generate the classes of connected closed 4-manifolds.  The twist has support in a ball, which
may be taken inside the bordism; composed with it, the diffeomorphism makes the difference
vanish without changing the other components.  When all differences vanish the glued manifold
bounds component by component, so the representatives are of one class.

## Main results

* `BordismPresentation.Signature.weightsDetermine_of_generated`.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B : Obj} {f g : Hom A B}

/-- A diffeomorphism of the bordisms which agrees with the four collars near the boundary, and
one of the closed-up 3-manifolds which is this one on the bordisms and the identity on the four
other pieces. -/
def Respects (x y : TwoHom f g)
    (ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.bordism.carrier)
    (φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.closed.carrier) : Prop :=
  (x.bordism.orientation.Preserves y.bordism.orientation ψ ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ p : EuclideanHalfSpace 1 × f.bordism.carrier, p.1.1 0 < ε →
          ψ (x.bordism.sourceCollar p) = y.bordism.sourceCollar p) ∧
        (∀ p : EuclideanHalfSpace 1 × g.bordism.carrier, p.1.1 0 < ε →
          ψ (x.bordism.targetCollar p) = y.bordism.targetCollar p) ∧
        (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
          ψ (x.bordism.inCollar p) = y.bordism.inCollar p) ∧
        ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier, p.1.1 0 < ε →
          ψ (x.bordism.outCollar p) = y.bordism.outCollar p) ∧
    (x.closed.orientation.Preserves y.closed.orientation φ ∧
      (∀ p, φ (x.inclBordism p) = y.inclBordism (ψ p)) ∧
      (∀ p, φ (x.inclSource p) = y.inclSource p) ∧ (∀ p, φ (x.inclIn p) = y.inclIn p) ∧
      (∀ p, φ (x.inclOut p) = y.inclOut p) ∧ ∀ p, φ (x.inclTarget p) = y.inclTarget p)

/-- Such pairs of diffeomorphisms compose. -/
theorem Respects.trans {x y z : TwoHom f g}
    {ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.bordism.carrier}
    {φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.closed.carrier}
    {ψ' : y.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ z.bordism.carrier}
    {φ' : y.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ z.closed.carrier}
    (h : Respects x y ψ φ) (h' : Respects y z ψ' φ') :
    Respects x z (ψ.trans ψ') (φ.trans φ') := by
  obtain ⟨⟨hψ, ε, hε, a₁, a₂, a₃, a₄⟩, hφ, bX, bS, bI, bO, bT⟩ := h
  obtain ⟨⟨hψ', ε', hε', a₁', a₂', a₃', a₄'⟩, hφ', bX', bS', bI', bO', bT'⟩ := h'
  refine ⟨⟨hψ.diffeomorph_trans hψ', min ε ε', lt_min hε hε', fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩, hφ.diffeomorph_trans hφ', fun p => ?_, fun p => ?_,
    fun p => ?_, fun p => ?_, fun p => ?_⟩
  · exact (congrArg ψ' (a₁ p (lt_min_iff.1 hp).1)).trans (a₁' p (lt_min_iff.1 hp).2)
  · exact (congrArg ψ' (a₂ p (lt_min_iff.1 hp).1)).trans (a₂' p (lt_min_iff.1 hp).2)
  · exact (congrArg ψ' (a₃ p (lt_min_iff.1 hp).1)).trans (a₃' p (lt_min_iff.1 hp).2)
  · exact (congrArg ψ' (a₄ p (lt_min_iff.1 hp).1)).trans (a₄' p (lt_min_iff.1 hp).2)
  · exact (congrArg φ' (bX p)).trans (bX' _)
  · exact (congrArg φ' (bS p)).trans (bS' p)
  · exact (congrArg φ' (bI p)).trans (bI' p)
  · exact (congrArg φ' (bO p)).trans (bO' p)
  · exact (congrArg φ' (bT p)).trans (bT' p)

/-- The parts of the two bounding manifolds over the set `D` of the boundary and over its image
have, as interiors, fillings of difference zero. -/
def IsAbsorbed (x y : TwoHom f g) (φ : x.closed.carrier → y.closed.carrier)
    (D : Set x.closed.carrier) : Prop :=
  ∃ (Y : ClosedOrientedManifold 3) (_ : Nonempty Y.carrier) (e : Y.carrier → x.closed.carrier)
    (U : Opens x.bounding.carrier) (U' : Opens y.bounding.carrier) (F G : Filling Y)
    (j : F.carrier → x.bounding.carrier) (j' : G.carrier → y.bounding.carrier),
    (IsLocalDiffeomorph (𝓡 3) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ e ∧ Injective e ∧ range e = D) ∧
    (IsClosed (U : Set x.bounding.carrier) ∧ ∀ p, p ∈ x.bounding.boundaryPart U ↔ p ∈ D) ∧
    (IsClosed (U' : Set y.bounding.carrier) ∧
      ∀ p, φ p ∈ y.bounding.boundaryPart U' ↔ p ∈ D) ∧
    IsInterior x.bounding U e F j ∧ IsInterior y.bounding U' (φ ∘ e) G j' ∧ F.delta G = 0

/-- A change of the diffeomorphism off `D` which keeps `D` does not disturb the parts over it. -/
theorem IsAbsorbed.congr {x y : TwoHom f g} {φ φ₁ : x.closed.carrier → y.closed.carrier}
    {χ : x.closed.carrier → x.closed.carrier} {D : Set x.closed.carrier}
    (h : IsAbsorbed x y φ D) (hφ : ∀ p, φ₁ p = φ (χ p)) (hfix : ∀ p ∈ D, χ p = p)
    (hD : ∀ p, χ p ∈ D ↔ p ∈ D) : IsAbsorbed x y φ₁ D := by
  obtain ⟨Y, hY, e, U, U', F, G, j, j', he, hU, ⟨hU', hUD'⟩, hF, hG, hd⟩ := h
  refine ⟨Y, hY, e, U, U', F, G, j, j', he, hU, ⟨hU', fun p => ?_⟩, hF, ?_, hd⟩
  · rw [hφ, hUD', hD]
  · rwa [show φ₁ ∘ e = φ ∘ e from funext fun v => by
      rw [comp_apply, hφ, hfix _ (he.2.2.le (mem_range_self v))]; rfl]

/-- A diffeomorphism moved within the components leaves the signatures in agreement. -/
theorem SameSignatures.comp_componentwise {x y : TwoHom f g}
    {φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.closed.carrier} (h : SameSignatures x y φ)
    {χ : x.closed.carrier → x.closed.carrier} (hχ : ∀ p, χ p ∈ connectedComponent p) :
    SameSignatures x y (φ ∘ χ) := by
  refine fun U U' hU hU' hp => h U U' hU hU' fun p => (hp p).trans ?_
  have hc : IsClopen (φ ⁻¹' (y.bounding.boundaryPart U' : Set y.closed.carrier)) :=
    IsClopen.preimage ⟨hU'.preimage (y.bounding.isOpenEmbedding_collar.continuous.comp
      (continuous_const.prodMk continuous_id)), (y.bounding.boundaryPart U').2⟩ φ.continuous
  exact ⟨fun h1 => hc.connectedComponent_subset (show χ p ∈ _ from h1)
      ((connectedComponent_eq (hχ p)).subset mem_connectedComponent),
    fun h1 => hc.connectedComponent_subset (show p ∈ _ from h1) (hχ p)⟩

section Generated

variable {c : BordismGroup 4}
  (hgen : ∀ M : ClosedOrientedManifold 4, ConnectedSpace M.carrier →
    BordismGroup.mk M ∈ Filling.twistClasses ⊔ AddSubgroup.zmultiples c)

include hgen in
/-- **The twist of one component is absorbed in the bordism.** -/
theorem exists_isAbsorbed {x y : TwoHom f g}
    {ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.bordism.carrier}
    {φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.closed.carrier}
    (hr : Respects x y ψ φ) (hs : SameSignatures x y φ) (q : x.closed.carrier) :
    ∃ (ψ₁ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.bordism.carrier)
      (φ₁ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.closed.carrier),
      Respects x y ψ₁ φ₁ ∧ SameSignatures x y φ₁ ∧
        IsAbsorbed x y φ₁ (connectedComponent q) ∧
        ∀ r, connectedComponent r ≠ connectedComponent q →
          IsAbsorbed x y φ (connectedComponent r) → IsAbsorbed x y φ₁ (connectedComponent r) := by
  have : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.carrier :=
    ⟨x.bounding.isInteriorPoint_boundary⟩
  have := x.locallyConnectedSpace_closed
  have hD : IsClopen (connectedComponent q) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨Y, e, he, hei, heo, her⟩ := exists_closedParam finrank_closedModel x.closed.orientation hD
  have hYn : Nonempty Y.carrier := by
    obtain ⟨v, -⟩ : q ∈ range e := her.ge mem_connectedComponent
    exact ⟨v⟩
  have hemb : Topology.IsOpenEmbedding e :=
    .of_continuous_injective_isOpenMap he.contMDiff.continuous hei he.isOpenMap
  -- the two interiors
  obtain ⟨U, hU, hUi⟩ := x.componentwise.exists_opens_preimage_eq hD
  obtain ⟨U', hU', hUi'⟩ :=
    y.componentwise.exists_opens_preimage_eq (hD.preimage φ.symm.continuous)
  have hUe : ∀ p, p ∈ x.bounding.boundaryPart U ↔ p ∈ range e := fun p => by
    rw [her]; exact Set.ext_iff.1 hUi p
  have hUφ : ∀ p, φ p ∈ y.bounding.boundaryPart U' ↔ p ∈ connectedComponent q := fun p =>
    (Set.ext_iff.1 hUi' (φ p)).trans (by simp)
  have hUe' : ∀ z, z ∈ y.bounding.boundaryPart U' ↔ z ∈ range (φ ∘ e) := fun z => by
    obtain ⟨p, rfl⟩ : ∃ p, φ p = z := φ.surjective z
    rw [hUφ, range_comp, her]
    exact ⟨mem_image_of_mem φ, fun ⟨_, h, hp⟩ => φ.injective hp ▸ h⟩
  have heo' : Y.orientation.Preserves y.closed.orientation (φ ∘ e) :=
    fun v => (hr.2.1 _).comp (heo v) (φ.mdifferentiable (by simp) _)
      ((he v).mdifferentiableAt (by simp))
  obtain ⟨F, j, hF⟩ := exists_isInterior x.bounding finrank_closedModel he hei heo hU hUe
  obtain ⟨G, j', hG⟩ := exists_isInterior y.bounding finrank_closedModel
    (fun v => (he v).comp _ _ (φ.isLocalDiffeomorph _)) (φ.injective.comp hei) heo' hU' hUe'
  obtain ⟨s, hsU⟩ := x.bounding.exists_isSignature_restrictOpens finrank_closedModel U hU
  have hθ : F.delta G ∈ Filling.twistClasses :=
    mem_twistClasses_of_signatureHom_eq_zero hgen
      (signatureHom_delta_eq_zero_of_isInterior finrank_closedModel hU hU' hUe hUe' hF hG hsU
        ((hs U U' hU hU' (fun p => by rw [hUe, her, hUφ]) s).1 hsU))
  obtain ⟨h, R, hR, Δ, hΔ, hΔe, hΔo, hΔθ⟩ := Filling.exists_gnomonic_of_mem_twistClasses hθ
  -- the ball, read in `Y` and positively
  obtain ⟨e₁, he₁, he₁i, he₁q, htr⟩ := x.exists_transplant q
  choose e₀ he₀ using fun v => her.ge (he₁q (mem_range_self v))
  have hcomp : e ∘ e₀ = e₁ := funext he₀
  have he₀c : Continuous e₀ := by
    rw [hemb.isEmbedding.continuous_iff, hcomp]
    exact he₁.contMDiff.continuous
  have he₀l : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e₀ := fun v => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt (he _) ?_ he₀c.continuousAt
    exact hcomp.symm ▸ he₁ v
  have he₀i : Injective e₀ := fun v w hvw => he₁i (by rw [← he₀ v, ← he₀ w, hvw])
  obtain ⟨r, hrG⟩ := G.exists_preserves_endChart he₀l
  have hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e₀ ∘ r) := fun v =>
    (r.toDiffeomorph.isLocalDiffeomorph v).comp _ _ (he₀l _)
  obtain ⟨σ, hσo, hσe, hσfix⟩ := Manifold.exists_diffeomorph_extend_ball hi
    (he₀i.comp r.injective) h (isCompact_closedBall 0 R)
    fun v hv => hR v (not_le.1 fun hle => hv (mem_closedBall_zero_iff.2 hle))
  have hσout : ∀ y₀ ∉ range (e₀ ∘ r), σ y₀ = y₀ := fun y₀ hy =>
    hσfix y₀ fun hy' => hy (image_subset_range _ _ hy')
  have hθG : G.delta (G.map σ (hσo _)) = F.delta G :=
    (G.delta_map_eq_ball hi (he₀i.comp r.injective) hrG h hR σ (hσo _) hσe hσout Δ hΔ hΔe
      hΔo).trans hΔθ
  -- the same diffeomorphism in the bordism
  obtain ⟨χ, χ', hχo, hχc, hχ'o, hχX, hχpieces, hχe, hχout⟩ :=
    htr (r.symm.toDiffeomorph.trans (h.trans r.toDiffeomorph))
      (‖(r : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ * R) fun w hw => by
        have hw' : R < ‖r.symm w‖ := lt_of_not_ge fun hle => hw.not_ge <| by
          calc ‖w‖ = ‖(r : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
                (r.symm w)‖ := by simp
            _ ≤ _ := ContinuousLinearMap.le_of_opNorm_le_of_le _ le_rfl hle
        show r (h (r.symm w)) = w
        rw [hR _ hw', r.apply_symm_apply]
  have hχcomp : ∀ p, χ' p ∈ connectedComponent p := fun p => by
    by_cases hp : p ∈ range e₁
    · obtain ⟨w, rfl⟩ := hp
      rw [hχe]
      exact connectedComponent_eq (he₁q (mem_range_self w)) ▸ he₁q (mem_range_self _)
    · rw [hχout p hp]
      exact mem_connectedComponent
  have hconj : ∀ v, χ' (e v) = e (σ v) := fun v => by
    by_cases hv : v ∈ range (e₀ ∘ r)
    · obtain ⟨w, rfl⟩ := hv
      rw [hσe, comp_apply, comp_apply, he₀, he₀, hχe]
      show e₁ (r (h (r.symm (r w)))) = _
      rw [r.symm_apply_apply]
    · rw [hσout v hv, hχout]
      rintro ⟨w, hw⟩
      exact hv ⟨r.symm w, hei (by rw [comp_apply, r.apply_symm_apply, he₀, hw])⟩
  have hr₁ : Respects x x χ χ' := ⟨⟨hχo, hχc⟩, hχ'o, hχX, hχpieces⟩
  refine ⟨χ.trans ψ, χ'.trans φ, hr₁.trans hr, hs.comp_componentwise hχcomp, ?_,
    fun r₀ hne hr₀ => hr₀.congr (fun _ => rfl) (fun p hp => hχout p fun hp' => hne ?_)
      fun p => ?_⟩
  · -- the component itself
    let G₁ : Filling Y := G.map σ.symm
      (Manifold.Orientation.Preserves.diffeomorph_symm (hσo Y.orientation))
    refine ⟨Y, hYn, e, U, U', F, G₁, j, j', ⟨he, hei, her⟩, ⟨hU, fun p => ?_⟩,
      ⟨hU', fun p => ?_⟩, hF,
      ⟨hG.isLocalDiffeomorph, hG.injective, hG.preserves, hG.range_eq, fun t v => ?_⟩, ?_⟩
    · rw [hUe, her]
    · show φ (χ' p) ∈ _ ↔ _
      rw [hUφ]
      exact ⟨fun hp => (connectedComponent_eq hp) ▸
          (connectedComponent_eq (hχcomp p)) ▸ mem_connectedComponent,
        fun hp => connectedComponent_eq hp ▸ hχcomp p⟩
    · show j' (G.endMap (t, σ v)) = y.bounding.collar (_, φ (χ' (e v)))
      rw [hG.apply_endMap, hconj]
      rfl
    · show F.delta G₁ = 0
      rw [← F.delta_add G G₁, G.delta_map_symm_eq_neg σ (hσo _), hθG, add_neg_cancel]
  · exact (connectedComponent_eq hp).trans
      (connectedComponent_eq (he₁q hp')).symm
  · exact ⟨fun hp => (connectedComponent_eq hp).symm ▸
        (connectedComponent_eq (hχcomp p)) ▸ mem_connectedComponent,
      fun hp => (connectedComponent_eq hp).symm ▸ hχcomp p⟩

include hgen in
/-- Equal signatures give diffeomorphisms along which all components are absorbed. -/
theorem exists_forall_isAbsorbed {x y : TwoHom f g}
    {ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.bordism.carrier}
    {φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.closed.carrier}
    (hr : Respects x y ψ φ) (hs : SameSignatures x y φ) :
    ∃ (ψ' : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.bordism.carrier)
      (φ' : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.closed.carrier),
      Respects x y ψ' φ' ∧ ∀ q, IsAbsorbed x y φ' (connectedComponent q) := by
  have : CompactSpace x.closed.carrier := x.bounding.compactSpace_boundary
  have := x.locallyConnectedSpace_closed
  have key : ∀ t : Finset x.closed.carrier,
      ∃ (ψ' : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.bordism.carrier)
        (φ' : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.closed.carrier),
        Respects x y ψ' φ' ∧ SameSignatures x y φ' ∧
          ∀ q ∈ t, IsAbsorbed x y φ' (connectedComponent q) := fun t => by
    classical
    induction t using Finset.induction with
    | empty => exact ⟨ψ, φ, hr, hs, fun q hq => absurd hq (Finset.notMem_empty q)⟩
    | insert a t _ ih =>
      obtain ⟨ψ', φ', hr', hs', ht⟩ := ih
      obtain ⟨ψ₁, φ₁, hr₁, hs₁, ha, hkeep⟩ := exists_isAbsorbed hgen hr' hs' a
      refine ⟨ψ₁, φ₁, hr₁, hs₁, fun q hq => ?_⟩
      by_cases hqa : connectedComponent q = connectedComponent a
      · rwa [hqa]
      · rcases Finset.mem_insert.1 hq with rfl | hq'
        · exact absurd rfl hqa
        · exact hkeep q hqa (ht q hq')
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (connectedComponent (α := x.closed.carrier))
    (fun _ => isOpen_connectedComponent) fun p _ => mem_iUnion.2 ⟨p, mem_connectedComponent⟩
  obtain ⟨ψ', φ', hr', -, hall⟩ := key t
  refine ⟨ψ', φ', hr', fun q => ?_⟩
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht (mem_univ q))
  rw [← connectedComponent_eq hqp]
  exact hall p hp

/-- The model of closed 4-manifolds inside that of the glued bounding manifolds, as a chart. -/
def seamModel : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4))
    (ModelProd (EuclideanHalfSpace 1) SignatureQuadric.ClosedModel) :=
  EuclideanHalfSpace.expChart (3 + 1) ≫ₕ SignatureQuadric.fourModel

/-- Bounding manifolds all of whose components are absorbed are cobordant. -/
theorem isCobordant_of_forall_isAbsorbed {x y : TwoHom f g}
    (φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.closed.carrier)
    (hφ : x.closed.orientation.Preserves y.closed.orientation φ)
    (h : ∀ q, IsAbsorbed x y φ (connectedComponent q)) :
    x.bounding.IsCobordant y.bounding φ := by
  have : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.carrier :=
    ⟨x.bounding.isInteriorPoint_boundary⟩
  obtain ⟨V, _, _, _, _, _, _, oV, k, k', hseam⟩ :=
    x.bounding.exists_isSeamGluing y.bounding φ hφ
  refine ⟨V, _, _, ‹_›, oV, k, k', hseam, ?_⟩
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (1 + 1)))) = 4 := by
    rw [Module.finrank_prod, finrank_closedModel, finrank_euclideanSpace_fin]
  obtain ⟨L, jL, hjL, hjLi, hjLo, hjLr⟩ := exists_closedParam hn oV isClopen_univ
  obtain ⟨hkc, hki, ⟨hcov, heq⟩, -⟩ := id hseam
  have hmk : ∀ C : ClosedOrientedManifold 4, ConnectedSpace C.carrier →
      ∀ i : C.carrier → L.carrier, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ i → Injective i →
        C.orientation.Preserves L.orientation i → BordismGroup.mk C = 0 := by
    intro C hC i hid hii hio
    set jM : C.carrier → V := jL ∘ i
    have hjM : IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ jM := fun v =>
      (hid v).comp _ _ (hjL _)
    have hR : IsClopen (range jM) :=
      ⟨(isCompact_range hjM.contMDiff.continuous).isClosed, hjM.isOpenMap.isOpen_range⟩
    -- a seam point of the component
    obtain ⟨q, hq⟩ : ∃ q, k (x.bounding.collar (Manifold.halfLineMk 0, q)) ∈ range jM := by
      obtain ⟨v⟩ := hC.toNonempty
      rcases hcov.ge (mem_univ (jM v)) with ⟨w, hw⟩ | ⟨w, hw⟩
      · obtain ⟨q, hq⟩ := x.componentwise.1 w
        exact ⟨q, (hR.preimage hkc.1).connectedComponent_subset
          (show k w ∈ range jM from ⟨v, hw.symm⟩) hq⟩
      · obtain ⟨z, hz⟩ := y.componentwise.1 w
        refine ⟨φ.symm z, ?_⟩
        rw [(heq _ _).2 ⟨φ.symm z, rfl, rfl⟩]
        have hz' := (hR.preimage hkc.2).connectedComponent_subset
          (show k' w ∈ range jM from ⟨v, hw.symm⟩) hz
        simpa using hz'
    obtain ⟨Y, hY, e, U, U', F, G, j, j', ⟨he, hei, her⟩, ⟨hU, hUD⟩, ⟨hU', hUD'⟩, hF, hG, hd⟩ :=
      h q
    have hseamD : ∀ p ∈ connectedComponent q,
        k (x.bounding.collar (Manifold.halfLineMk 0, p)) ∈ range jM := fun p hp =>
      ((hR.preimage hkc.1).preimage (x.bounding.isOpenEmbedding_collar.continuous.comp
        (continuous_const.prodMk continuous_id))).connectedComponent_subset hq hp
    have hsub : k '' (U : Set x.bounding.carrier) ∪ k' '' (U' : Set y.bounding.carrier) ⊆
        range jM := by
      rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · obtain ⟨p, hp⟩ := x.componentwise.1 w
        have hp' := hseamD p ((hUD p).1 (IsClopen.connectedComponent_subset ⟨hU, U.2⟩ hw hp))
        exact (hR.preimage hkc.1).connectedComponent_subset hp'
          ((connectedComponent_eq hp).subset mem_connectedComponent)
      · obtain ⟨z, hz⟩ := y.componentwise.1 w
        obtain ⟨p, rfl⟩ := φ.surjective z
        have hp' := hseamD p ((hUD' p).1 (IsClopen.connectedComponent_subset ⟨hU', U'.2⟩ hw hz))
        rw [(heq _ _).2 ⟨p, rfl, rfl⟩] at hp'
        exact (hR.preimage hkc.2).connectedComponent_subset hp'
          ((connectedComponent_eq hz).subset mem_connectedComponent)
    have hS : IsClopen
        (k '' (U : Set x.bounding.carrier) ∪ k' '' (U' : Set y.bounding.carrier)) := by
      refine ⟨((hU.isCompact.image hkc.1).union (hU'.isCompact.image hkc.2)).isClosed, ?_⟩
      rw [show k '' (U : Set x.bounding.carrier) ∪ k' '' (U' : Set y.bounding.carrier) =
        (k '' (U : Set x.bounding.carrier)ᶜ ∪ k' '' (U' : Set y.bounding.carrier)ᶜ)ᶜ from ?_]
      · exact ((U.2.isClosed_compl.isCompact.image hkc.1).union
          (U'.2.isClosed_compl.isCompact.image hkc.2)).isClosed.isOpen_compl
      have hagree : ∀ a b, k a = k' b → (a ∈ U ↔ b ∈ U') := fun a b hab => by
        obtain ⟨p, rfl, rfl⟩ := (heq a b).1 hab
        exact (hUD p).trans (hUD' p).symm
      ext v
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) (⟨a', ha', he'⟩ | ⟨b', hb', he'⟩)
        · exact ha' (hki.1 he' ▸ ha)
        · exact hb' ((hagree a b' he'.symm).1 ha)
        · exact ha' ((hagree a' b he').2 hb)
        · exact hb' (hki.2 he' ▸ hb)
      · intro hv
        rcases hcov.ge (mem_univ v) with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact .inl ⟨a, not_not.1 fun ha => hv (.inl ⟨a, ha, rfl⟩), rfl⟩
        · exact .inr ⟨b, not_not.1 fun hb => hv (.inr ⟨b, hb, rfl⟩), rfl⟩
    have hjMr : range jM =
        k '' (U : Set x.bounding.carrier) ∪ k' '' (U' : Set y.bounding.carrier) :=
      ((isPreconnected_range hjM.contMDiff.continuous).subset_isClopen hS
        ⟨_, hq, .inl ⟨_, (hUD q).2 mem_connectedComponent, rfl⟩⟩).antisymm hsub
    rw [← delta_eq_mk_of_isSeamGluing φ hseam hU hU' he hei (fun p => by rw [hUD, her])
      (fun p => by rw [hUD', her]) hF hG C hjM (hjLi.comp hii)
      (fun v => (hjLo _).comp (hio v) ((hjL _).mdifferentiableAt (by simp))
        ((hid v).mdifferentiableAt (by simp))) hjMr, hd]
  obtain ⟨Z, hZ⟩ := L.exists_componentwise_bounding_of_forall_connected fun C hC i hid hii hio =>
    (BordismGroup.mk_eq_mk_iff.1 ((hmk C hC i hid hii hio).trans (BordismGroup.mk_empty 4).symm)
      ).elim fun W₀ => C.exists_componentwise_bounding_of_bordism W₀
  let J : L.carrier ≃ₘ^∞⟮𝓡 4, (𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))⟯ V :=
    hjL.diffeomorphOfBijective ⟨hjLi, range_eq_univ.1 hjLr⟩
  refine exists_componentwise_of_diffeomorph
    (ψ := (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod seamModel) ?_ ?_
    (fun _ => ⟨trivial, trivial, SignatureQuadric.mem_source_fourModel _⟩) J.symm
    (show L.orientation.Preserves oV J from hjLo).diffeomorph_symm Z hZ
  · exact SignatureQuadric.contMDiffOn_modelProd SignatureQuadric.contMDiff_modelFst.contMDiffOn
      ((SignatureQuadric.contMDiffOn_fourModel.comp (Manifold.contMDiffOn_expChart (3 + 1) ∞)
        fun _ _ => SignatureQuadric.mem_source_fourModel _).comp
        SignatureQuadric.contMDiff_modelSnd.contMDiffOn fun _ _ => trivial)
  · exact SignatureQuadric.contMDiffOn_modelProd SignatureQuadric.contMDiff_modelFst.contMDiffOn
      (((Manifold.contMDiffOn_expChart_symm (3 + 1) ∞).comp
        (SignatureQuadric.contMDiffOn_fourModel_symm.mono inter_subset_left)
        fun _ hx => hx.2).comp
        SignatureQuadric.contMDiff_modelSnd.contMDiffOn fun _ hx => hx.2)

include hgen in
/-- **Signatures determine the classes**, once the twist classes and one further class generate
the classes of connected closed 4-manifolds. -/
theorem weightsDetermine_of_generated (A B : Obj) : WeightsDetermine A B := by
  intro f g x y ψ φ hψ hφ hs
  obtain ⟨ψ', φ', hr, hall⟩ := exists_forall_isAbsorbed hgen (x := x) (y := y) ⟨hψ, hφ⟩ hs
  exact Quot.sound ⟨ψ', φ', hr.1, hr.2,
    isCobordant_of_forall_isAbsorbed φ' hr.2.1 hall⟩

end Generated

end BordismPresentation.Signature

end
