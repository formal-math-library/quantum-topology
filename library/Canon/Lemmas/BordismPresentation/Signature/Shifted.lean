/-
Representatives of 2-morphisms whose signatures differ by a function of components.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Components
import Canon.Lemmas.BordismPresentation.Signature.Relation
import Canon.Lemmas.BordismPresentation.Signature.ReachedSplit

/-!
# Shifted representatives

Two representatives over diffeomorphic bordisms differ, part by part, in signature, by an
integer function of the components of the bordism: the open and closed parts of a bounding
4-manifold are read by their traces on the bordism.  Every difference is such a shift, shifts
add, and the shift determines the class where signatures determine the classes.

## Main definitions

* `BordismPresentation.Signature.RespectsCollars W W' ψ`: orientation and the four collars.
* `BordismPresentation.Signature.boundingTrace x U`: the points of the bordism in a part.
* `BordismPresentation.Signature.ShiftsBy ψ x y s`: the signatures of `y` exceed by `s`.

## Main results

* `BordismPresentation.Signature.exists_shiftsBy`: every difference is a shift.
* `BordismPresentation.Signature.ShiftsBy.trans`, `ShiftsBy.symm`: shifts add.
* `BordismPresentation.Signature.ShiftsBy.mk_eq_mk`: the shift determines the class.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

/-- The sum over no components is zero. -/
theorem componentSum_zero {X : Type*} [TopologicalSpace X] (D : Set X) :
    componentSum (0 : ConnectedComponents X →₀ ℤ) D = 0 :=
  Finsupp.sum_zero_index

section Collars

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The diffeomorphism preserves the orientation and agrees with the four collars near the
boundary. -/
def RespectsCollars (W W' : TwoBordism S T)
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier) : Prop :=
  W.orientation.Preserves W'.orientation ψ ∧
    ∃ ε : ℝ, 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
        ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
        ψ (W.targetCollar p) = W'.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
        ψ (W.inCollar p) = W'.inCollar p) ∧
      ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
        ψ (W.outCollar p) = W'.outCollar p

theorem RespectsCollars.refl (W : TwoBordism S T) :
    RespectsCollars W W (Diffeomorph.refl _ _ _) :=
  ⟨Manifold.Orientation.preserves_diffeomorph_refl _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

variable {W W' W'' : TwoBordism S T}
  {ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier}
  {ψ' : W'.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W''.carrier}

theorem RespectsCollars.symm (h : RespectsCollars W W' ψ) : RespectsCollars W' W ψ.symm := by
  obtain ⟨hψ, ε, hε, hs, ht, hi, ho⟩ := h
  exact ⟨hψ.diffeomorph_symm, ε, hε, fun p hp => by rw [← hs p hp, ψ.symm_apply_apply],
    fun p hp => by rw [← ht p hp, ψ.symm_apply_apply],
    fun p hp => by rw [← hi p hp, ψ.symm_apply_apply],
    fun p hp => by rw [← ho p hp, ψ.symm_apply_apply]⟩

theorem RespectsCollars.trans (h : RespectsCollars W W' ψ) (h' : RespectsCollars W' W'' ψ') :
    RespectsCollars W W'' (ψ.trans ψ') := by
  obtain ⟨hψ, ε, hε, hs, ht, hi, ho⟩ := h
  obtain ⟨hψ', ε', hε', hs', ht', hi', ho'⟩ := h'
  have he : ∀ {r : ℝ}, r < min ε ε' → r < ε ∧ r < ε' := fun hr => lt_min_iff.1 hr
  exact ⟨hψ.diffeomorph_trans hψ', min ε ε', lt_min hε hε',
    fun p hp => (congrArg ψ' (hs p (he hp).1)).trans (hs' p (he hp).2),
    fun p hp => (congrArg ψ' (ht p (he hp).1)).trans (ht' p (he hp).2),
    fun p hp => (congrArg ψ' (hi p (he hp).1)).trans (hi' p (he hp).2),
    fun p hp => (congrArg ψ' (ho p (he hp).1)).trans (ho' p (he hp).2)⟩

end Collars

variable {A B : Obj} {f g : Hom A B}

/-- The points of the bordism in a part of the bounding 4-manifold. -/
def boundingTrace (x : TwoHom f g) (U : Opens x.bounding.carrier) : Set x.bordism.carrier :=
  (fun p => x.boundaryIncl (x.inclBordism p)) ⁻¹' U

/-- The bordism of a representative maps continuously to its bounding 4-manifold. -/
theorem continuous_boundaryIncl_inclBordism (x : TwoHom f g) :
    Continuous fun p => x.boundaryIncl (x.inclBordism p) :=
  (x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
    (continuous_const.prodMk continuous_id)).comp x.continuous_incl_and_cover.1.2.2.1

/-- The trace of an open and closed part is open and closed. -/
theorem isClopen_trace (x : TwoHom f g) {U : Opens x.bounding.carrier}
    (hU : IsClosed (U : Set x.bounding.carrier)) : IsClopen (boundingTrace x U) :=
  IsClopen.preimage ⟨hU, U.2⟩ (continuous_boundaryIncl_inclBordism x)

/-- Under the diffeomorphism `ψ` of the bordisms, the signature of each part of the bounding
4-manifold of `y` exceeds that of the corresponding part of `x` by the sum of `s` over its trace. -/
def ShiftsBy {x y : TwoHom f g}
    (ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.bordism.carrier) (s : ConnectedComponents x.bordism.carrier →₀ ℤ) : Prop :=
  RespectsCollars x.bordism y.bordism ψ ∧
    ∀ (U : Opens x.bounding.carrier) (U' : Opens y.bounding.carrier),
      IsClosed (U : Set x.bounding.carrier) → IsClosed (U' : Set y.bounding.carrier) →
      (∀ p, p ∈ boundingTrace x U ↔ ψ p ∈ boundingTrace y U') → ∀ n,
      Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U) n ↔
        Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens U')
          (n + componentSum s (boundingTrace x U))

variable {x y z : TwoHom f g}
  {ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
    y.bordism.carrier}
  {ψ' : y.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
    z.bordism.carrier}
  {s : ConnectedComponents x.bordism.carrier →₀ ℤ}
  {t : ConnectedComponents y.bordism.carrier →₀ ℤ}

/-- The part of the second bounding 4-manifold over the image of the trace of one of the
first. -/
theorem exists_part_of_trace (hψ : RespectsCollars x.bordism y.bordism ψ)
    (U : Opens x.bounding.carrier) (hU : IsClosed (U : Set x.bounding.carrier)) :
    ∃ V : Opens y.bounding.carrier, IsClosed (V : Set y.bounding.carrier) ∧
      ∀ p, p ∈ boundingTrace x U ↔ ψ p ∈ boundingTrace y V := by
  obtain ⟨hψ, ε, hε, hs, ht, hi, ho⟩ := hψ
  obtain ⟨φ, -, hX, -⟩ := x.isClosedUp.exists_diffeomorph y.isClosedUp ψ hψ hε hs ht hi ho
  obtain ⟨V, hV, hUV⟩ := exists_part_of_closed_map φ.toHomeomorph U hU
  refine ⟨V, hV, fun p => (hUV (x.inclBordism p)).trans ?_⟩
  exact iff_of_eq (congrArg (fun q => y.boundaryIncl q ∈ V) (hX p))

/-- A representative is its own shift by zero. -/
theorem ShiftsBy.refl (x : TwoHom f g) :
    ShiftsBy (x := x) (y := x) (Diffeomorph.refl _ _ _) 0 := by
  refine ⟨RespectsCollars.refl _, fun U U' hU hU' h n => ?_⟩
  rw [componentSum_zero, add_zero, eq_of_inclBordism_mem_iff x hU hU' h]

/-- Shifts add. -/
theorem ShiftsBy.trans (h : ShiftsBy ψ s) (h' : ShiftsBy ψ' t) :
    ShiftsBy (ψ.trans ψ') (s + pushComponents ψ.symm.continuous t) := by
  refine ⟨h.1.trans h'.1, fun U W hU hW hUW n => ?_⟩
  obtain ⟨V, hV, hUV⟩ := exists_part_of_trace h.1 U hU
  have hpre : ψ.symm ⁻¹' boundingTrace x U = boundingTrace y V := by
    ext q
    rw [mem_preimage, hUV, ψ.apply_symm_apply]
  rw [componentSum_add, componentSum_pushComponents ψ.symm.continuous (isClopen_trace x hU), hpre,
    ← add_assoc]
  refine (h.2 U V hU hV hUV n).trans (h'.2 V W hV hW (fun q => ?_) _)
  obtain ⟨p, rfl⟩ := ψ.surjective q
  exact (hUV p).symm.trans (hUW p)

/-- A shift is undone by the opposite shift. -/
theorem ShiftsBy.symm (h : ShiftsBy ψ s) :
    ShiftsBy ψ.symm (-pushComponents ψ.continuous s) := by
  refine ⟨h.1.symm, fun V U hV hU hVU n => ?_⟩
  have hUV : ∀ p, p ∈ boundingTrace x U ↔ ψ p ∈ boundingTrace y V := fun p => by
    rw [hVU (ψ p), ψ.symm_apply_apply]
  rw [componentSum_neg, componentSum_pushComponents ψ.continuous (isClopen_trace y hV),
    show ψ ⁻¹' boundingTrace y V = boundingTrace x U from Set.ext fun p => (hUV p).symm]
  have key := h.2 U V hU hV hUV (n + -componentSum s (boundingTrace x U))
  rw [neg_add_cancel_right] at key
  exact key.symm

/-- The function matters only through its sums over traces. -/
theorem ShiftsBy.congr (h : ShiftsBy ψ s) {s' : ConnectedComponents x.bordism.carrier →₀ ℤ}
    (he : ∀ U : Opens x.bounding.carrier, IsClosed (U : Set x.bounding.carrier) →
      componentSum s' (boundingTrace x U) = componentSum s (boundingTrace x U)) : ShiftsBy ψ s' :=
  ⟨h.1, fun U U' hU hU' hUU' n => by rw [he U hU]; exact h.2 U U' hU hU' hUU' n⟩

/-- A shift by zero relates the representatives. -/
theorem ShiftsBy.isRelated (h : ShiftsBy ψ s)
    (h0 : ∀ U : Opens x.bounding.carrier, IsClosed (U : Set x.bounding.carrier) →
      componentSum s (boundingTrace x U) = 0) : IsRelated x y :=
  ⟨ψ, h.1, fun U U' hU hU' hUU' n => by simpa [h0 U hU] using h.2 U U' hU hU' hUU' n⟩

/-- Related representatives are shifts of each other by zero. -/
theorem IsRelated.exists_shiftsBy (h : IsRelated x y) :
    ∃ ψ, ShiftsBy (x := x) (y := y) ψ 0 := by
  obtain ⟨ψ, hψ, hsig⟩ := h
  exact ⟨ψ, hψ, fun U U' hU hU' hUU' n => by
    rw [componentSum_zero, add_zero]; exact hsig U U' hU hU' hUU' n⟩

/-- **The shift determines the class.** -/
theorem ShiftsBy.mk_eq_mk (hdet : WeightsDetermine A B) {y' : TwoHom f g}
    {φ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y'.bordism.carrier} {s' : ConnectedComponents x.bordism.carrier →₀ ℤ}
    (h : ShiftsBy ψ s) (h' : ShiftsBy φ s')
    (he : ∀ U : Opens x.bounding.carrier, IsClosed (U : Set x.bounding.carrier) →
      componentSum s (boundingTrace x U) = componentSum s' (boundingTrace x U)) :
    TwoClass.mk y = TwoClass.mk y' := by
  refine IsRelated.mk_eq_mk hdet ((h.symm.trans h').isRelated fun V hV => ?_)
  obtain ⟨U, hU, hVU⟩ := exists_part_of_trace h.1.symm V hV
  have hx : ψ ⁻¹' boundingTrace y V = boundingTrace x U := Set.ext fun p => by
    rw [mem_preimage, hVU, ψ.symm_apply_apply]
  rw [componentSum_add, componentSum_neg,
    componentSum_pushComponents ψ.continuous (isClopen_trace y hV),
    componentSum_pushComponents ψ.symm.symm.continuous (isClopen_trace y hV)]
  change -componentSum s (ψ ⁻¹' boundingTrace y V) + componentSum s' (ψ ⁻¹' boundingTrace y V) = 0
  rw [hx, he U hU, neg_add_cancel]

/-- **Every difference is a shift**: representatives over bordisms with a diffeomorphism which
respects the collars differ by some function of components. -/
theorem exists_shiftsBy (x y : TwoHom f g)
    (ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.bordism.carrier) (hψ : RespectsCollars x.bordism y.bordism ψ) :
    ∃ s, ShiftsBy (x := x) (y := y) ψ s := by
  obtain ⟨hψo, ε, hε, hs, ht, hi, ho⟩ := id hψ
  obtain ⟨φ, -, hX, -⟩ := x.isClosedUp.exists_diffeomorph y.isClosedUp ψ hψo hε hs ht hi ho
  let w : Clopens x.closed.carrier → ℤ := fun D =>
    y.weight ⟨φ.symm ⁻¹' D, D.isClopen.preimage φ.symm.continuous⟩ - x.weight D
  have hw : ∀ D D' : Clopens x.closed.carrier, Disjoint (D : Set x.closed.carrier) D' →
      w (D ⊔ D') = w D + w D' := fun D D' h => by
    have hy := y.weight_sup (D := ⟨φ.symm ⁻¹' D, D.isClopen.preimage φ.symm.continuous⟩)
      (D' := ⟨φ.symm ⁻¹' D', D'.isClopen.preimage φ.symm.continuous⟩) (h.preimage φ.symm)
    have hx := x.weight_sup h
    simp only [w]
    rw [hx, show (⟨φ.symm ⁻¹' (D ⊔ D' : Clopens x.closed.carrier),
      (D ⊔ D').isClopen.preimage φ.symm.continuous⟩ : Clopens y.closed.carrier) =
        ⟨φ.symm ⁻¹' D, D.isClopen.preimage φ.symm.continuous⟩ ⊔
          ⟨φ.symm ⁻¹' D', D'.isClopen.preimage φ.symm.continuous⟩ from Clopens.ext rfl, hy]
    ring
  have : CompactSpace x.closed.carrier := x.closed.compactSpace
  have hc : Continuous x.inclBordism := x.continuous_incl_and_cover.1.2.2.1
  obtain ⟨r, hr⟩ := exists_componentSum_eq w hw
  obtain ⟨s, rfl⟩ := Finsupp.mapDomain_surjective (f := hc.connectedComponentsMap) (fun c => by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨p, hp⟩ := x.exists_inclBordism_mem q
    exact ⟨p, ConnectedComponents.coe_eq_coe'.2 hp⟩) r
  refine ⟨s, hψ, fun U U' hU hU' hUU' n => ?_⟩
  have hcx : Continuous x.boundaryIncl :=
    x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)
  let D : Clopens x.closed.carrier := ⟨x.boundaryIncl ⁻¹' U, IsClopen.preimage ⟨hU, U.2⟩ hcx⟩
  have hD : componentSum s (boundingTrace x U) = w D := by
    rw [← hr D]
    exact (componentSum_pushComponents hc D.isClopen s).symm
  obtain ⟨V, hV, hUV⟩ := exists_part_of_closed_map φ.toHomeomorph U hU
  obtain rfl : V = U' := eq_of_inclBordism_mem_iff y hV hU' fun q => by
    obtain ⟨p, rfl⟩ := ψ.surjective q
    refine Iff.trans ?_ (hUU' p)
    show y.boundaryIncl (y.inclBordism (ψ p)) ∈ V ↔ _
    rw [← hX p]
    exact (hUV (x.inclBordism p)).symm
  have key : ∀ m : ℤ, Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U) m →
      Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens V)
        (m + componentSum s (boundingTrace x U)) := by
    intro m hm
    obtain ⟨k, hk⟩ := (y.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel V
      hV).exists
    have e₁ : x.weight D = m := x.weight_eq hU (fun _ => Iff.rfl) hm
    have e₂ : y.weight ⟨φ.symm ⁻¹' D, D.isClopen.preimage φ.symm.continuous⟩ = k :=
      y.weight_eq hV (fun q => by
        obtain ⟨p, rfl⟩ := φ.surjective q
        show _ ↔ φ.symm (φ p) ∈ x.boundaryIncl ⁻¹' (U : Set x.bounding.carrier)
        rw [φ.symm_apply_apply]
        exact (hUV p).symm) hk
    rwa [hD, show m + w D = k by simp only [w, e₁, e₂]; ring]
  refine ⟨key n, fun hn => ?_⟩
  obtain ⟨m, hm⟩ := (x.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel U
    hU).exists
  have := y.bounding.isSignature_restrictOpens_unique V hV (key m hm) hn
  obtain rfl : m = n := by omega
  exact hm

end BordismPresentation.Signature
