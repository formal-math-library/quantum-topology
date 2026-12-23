/-
When two representatives of 2-morphisms have one class, in terms of signatures.
-/
import Canon.Lemmas.BordismPresentation.Signature.Determined
import Canon.Lemmas.BordismPresentation.Signature.Parts
import Canon.Lemmas.BordismPresentation.Signature.Weight

/-!
# The relation of representatives

Two representatives are related when an orientation-preserving diffeomorphism of their bordisms
respects the collars near the boundary and open and closed parts of the bounding 4-manifolds
which contain corresponding points of the bordisms have equal signatures.  The relation is an
equivalence, it is implied by equality of classes, and implies it where signatures determine the
classes.

## Main definitions

* `BordismPresentation.Signature.IsRelated x y`.

## Main results

* `BordismPresentation.Signature.isRelated_of_mk_eq_mk`,
  `BordismPresentation.Signature.IsRelated.mk_eq_mk`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B : Obj} {f g : Hom A B}

/-- There is an orientation-preserving diffeomorphism of the bordisms which agrees with the four
collars near the boundary, such that open and closed parts of the two bounding 4-manifolds which
contain corresponding points of the bordisms have equal signatures. -/
def IsRelated (x y : TwoHom f g) : Prop :=
  ∃ ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.bordism.carrier,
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
    ∀ (U : Opens x.bounding.carrier) (U' : Opens y.bounding.carrier),
      IsClosed (U : Set x.bounding.carrier) → IsClosed (U' : Set y.bounding.carrier) →
      (∀ p, x.boundaryIncl (x.inclBordism p) ∈ U ↔
        y.boundaryIncl (y.inclBordism (ψ p)) ∈ U') →
      ∀ s, Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U) s ↔
        Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens U') s

/-- An open and closed part of the bounding 4-manifold which contains a point contains its
component. -/
theorem mem_iff_of_mem_connectedComponent {W : Type*} [TopologicalSpace W] {U : Opens W}
    (hU : IsClosed (U : Set W)) {a b : W} (h : a ∈ connectedComponent b) : a ∈ U ↔ b ∈ U := by
  have key : ∀ {c d : W}, c ∈ U → d ∈ connectedComponent c → d ∈ U := fun hc hd =>
    IsClopen.connectedComponent_subset (s := (U : Set W)) ⟨hU, U.2⟩ hc hd
  exact ⟨fun ha => key ha ((connectedComponent_eq h) ▸ mem_connectedComponent),
    fun hb => key hb h⟩

/-- Open and closed parts are equal when they contain the same points of the bordism. -/
theorem eq_of_inclBordism_mem_iff (x : TwoHom f g) {U V : Opens x.bounding.carrier}
    (hU : IsClosed (U : Set x.bounding.carrier)) (hV : IsClosed (V : Set x.bounding.carrier))
    (h : ∀ p, x.boundaryIncl (x.inclBordism p) ∈ U ↔ x.boundaryIncl (x.inclBordism p) ∈ V) :
    U = V := by
  ext w
  obtain ⟨p, hp⟩ := x.exists_boundaryIncl_inclBordism_mem w
  exact (mem_iff_of_mem_connectedComponent hU hp).symm.trans
    ((h p).trans (mem_iff_of_mem_connectedComponent hV hp))

/-- The relation is reflexive. -/
theorem IsRelated.refl (x : TwoHom f g) : IsRelated x x := by
  refine ⟨Diffeomorph.refl _ _ _, ⟨Manifold.Orientation.preserves_diffeomorph_refl _, 1, one_pos,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun U U' hU hU' h s => ?_⟩
  rw [eq_of_inclBordism_mem_iff x hU hU' h]

/-- The relation is symmetric. -/
theorem IsRelated.symm {x y : TwoHom f g} (h : IsRelated x y) : IsRelated y x := by
  obtain ⟨ψ, ⟨hψ, ε, hε, hs, ht, hi, ho⟩, hsig⟩ := h
  refine ⟨ψ.symm, ⟨hψ.diffeomorph_symm, ε, hε, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩, fun U U' hU hU' h s => (hsig U' U hU' hU (fun p => ?_) s).symm⟩
  · rw [← hs p hp, ψ.symm_apply_apply]
  · rw [← ht p hp, ψ.symm_apply_apply]
  · rw [← hi p hp, ψ.symm_apply_apply]
  · rw [← ho p hp, ψ.symm_apply_apply]
  · have := h (ψ p)
    rw [ψ.symm_apply_apply] at this
    exact this.symm

/-- Parts of the bounding 4-manifold can be prescribed on the bordism by any part of another
which corresponds under a diffeomorphism of the closed-up 3-manifolds. -/
theorem exists_part_of_closed_map {x y : TwoHom f g}
    (φ : x.closed.carrier ≃ₜ y.closed.carrier)
    (U : Opens x.bounding.carrier) (hU : IsClosed (U : Set x.bounding.carrier)) :
    ∃ V : Opens y.bounding.carrier, IsClosed (V : Set y.bounding.carrier) ∧
      ∀ p, x.boundaryIncl p ∈ U ↔ y.boundaryIncl (φ p) ∈ V := by
  have hc : Continuous fun p : y.closed.carrier => x.boundaryIncl (φ.symm p) :=
    (x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).comp φ.symm.continuous
  obtain ⟨V, hV, hVU⟩ := y.componentwise.exists_opens_preimage_eq
    (IsClopen.preimage (⟨hU, U.2⟩ : IsClopen (U : Set x.bounding.carrier)) hc)
  refine ⟨V, hV, fun p => ?_⟩
  have := Set.ext_iff.1 hVU (φ p)
  simp only [mem_preimage, φ.symm_apply_apply, SetLike.mem_coe] at this
  exact this.symm

/-- The relation is transitive. -/
theorem IsRelated.trans {x y z : TwoHom f g} (h : IsRelated x y) (h' : IsRelated y z) :
    IsRelated x z := by
  obtain ⟨ψ, ⟨hψ, ε, hε, hs, ht, hi, ho⟩, hsig⟩ := h
  obtain ⟨ψ', ⟨hψ', ε', hε', hs', ht', hi', ho'⟩, hsig'⟩ := h'
  have he : ∀ {r : ℝ}, r < min ε ε' → r < ε ∧ r < ε' := fun hr => lt_min_iff.1 hr
  refine ⟨ψ.trans ψ', ⟨hψ.diffeomorph_trans hψ', min ε ε', lt_min hε hε', fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, fun U W hU hW hUW s => ?_⟩
  · exact (congrArg ψ' (hs p (he hp).1)).trans (hs' p (he hp).2)
  · exact (congrArg ψ' (ht p (he hp).1)).trans (ht' p (he hp).2)
  · exact (congrArg ψ' (hi p (he hp).1)).trans (hi' p (he hp).2)
  · exact (congrArg ψ' (ho p (he hp).1)).trans (ho' p (he hp).2)
  · obtain ⟨φ, -, hX, -⟩ := x.isClosedUp.exists_diffeomorph y.isClosedUp ψ hψ hε hs ht hi ho
    obtain ⟨V, hV, hUV⟩ := exists_part_of_closed_map φ.toHomeomorph U hU
    have h₁ : ∀ p, x.boundaryIncl (x.inclBordism p) ∈ U ↔
        y.boundaryIncl (y.inclBordism (ψ p)) ∈ V := fun p => by
      rw [hUV, ← hX p]
      rfl
    refine (hsig U V hU hV h₁ s).trans (hsig' V W hV hW (fun q => ?_) s)
    obtain ⟨p, rfl⟩ := ψ.surjective q
    exact (h₁ p).symm.trans (hUW p)

/-- Representatives of one class are related. -/
theorem isRelated_of_mk_eq_mk {x y : TwoHom f g} (h : TwoClass.mk x = TwoClass.mk y) :
    IsRelated x y := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b hab =>
    obtain ⟨ψ, φ, hψ, hφ, hW⟩ := hab
    refine ⟨ψ, hψ, fun U U' hU hU' hUU' s =>
      Bounding.IsCobordant.isSignature_iff finrank_closedModel φ.toHomeomorph hW hU hU'
        (fun q => ?_)⟩
    obtain ⟨V, hV, hUV⟩ := exists_part_of_closed_map φ.toHomeomorph U hU
    obtain rfl : V = U' := eq_of_inclBordism_mem_iff b hV hU' fun p => by
      obtain ⟨q, rfl⟩ := ψ.surjective p
      refine Iff.trans ?_ (hUU' q)
      rw [hUV (a.inclBordism q)]
      exact iff_of_eq (congrArg (fun r => b.boundaryIncl r ∈ V) (hφ.2.1 q).symm)
    exact hUV q
  | refl a => exact IsRelated.refl a
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- Where signatures determine the classes, related representatives have one class. -/
theorem IsRelated.mk_eq_mk (hdet : WeightsDetermine A B) {x y : TwoHom f g}
    (h : IsRelated x y) : TwoClass.mk x = TwoClass.mk y := by
  obtain ⟨ψ, ⟨hψ, ε, hε, hs, ht, hi, ho⟩, hsig⟩ := h
  refine hdet.mk_eq_mk ψ hψ hε hs ht hi ho fun φ hX U U' hU hU' hUU' s =>
    hsig U U' hU hU' (fun p => ?_) s
  rw [← hX p]
  exact hUU' (x.inclBordism p)

end BordismPresentation.Signature

end
