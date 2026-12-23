/-
The signature weights of a representative of a 2-morphism.
-/
import Canon.Lemmas.Bordism.SignatureInvariance
import Canon.Lemmas.BordismPresentation.Signature.Additivity

/-!
# Signature weights

A representative of a 2-morphism of the componentwise-signature bordism bicategory has one
integer for each open and closed part of its closed-up 3-manifold, the signature of the part of
its bounding 4-manifold over it.  These weights are additive and depend only on the class.

## Main definitions

* `BordismB.Bounding.partOver W hW D`: the part of a componentwise bounding manifold over `D`.
* `BordismB.CSig.TwoHom.weight x D`: the signature of the part over `D`.

## Main results

* `BordismB.CSig.TwoHom.isSignature_weight`, `BordismB.CSig.TwoHom.weight_eq`.
* `BordismB.CSig.TwoHom.weight_sup`, `BordismB.CSig.TwoHom.weight_eq_of_isCobordant`.
* `BordismB.CSig.TwoHom.hasZeroSignature_iff_weight`.
-/

open Set Function Module TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

namespace Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} (W : Bounding I P o)

/-- The part of a componentwise bounding manifold over an open and closed part of its
boundary. -/
def partOver (hW : IsComponentwise fun x => W.collar (Manifold.halfLineMk 0, x))
    (D : Clopens P) : Opens W.carrier :=
  (hW.exists_opens_preimage_eq D.isClopen).choose

variable (hW : IsComponentwise fun x => W.collar (Manifold.halfLineMk 0, x)) (D : Clopens P)

/-- The part over `D` is closed. -/
theorem isClosed_partOver : IsClosed (W.partOver hW D : Set W.carrier) :=
  (hW.exists_opens_preimage_eq D.isClopen).choose_spec.1

/-- The part over `D` meets the boundary in `D`. -/
theorem collar_mem_partOver_iff (x : P) :
    W.collar (Manifold.halfLineMk 0, x) ∈ W.partOver hW D ↔ x ∈ D :=
  Set.ext_iff.1 (hW.exists_opens_preimage_eq D.isClopen).choose_spec.2 x

include hW in
/-- Open and closed parts with the same points of the boundary are equal. -/
theorem eq_of_collar_mem_iff {U V : Opens W.carrier} (hU : IsClosed (U : Set W.carrier))
    (hV : IsClosed (V : Set W.carrier))
    (h : ∀ x, W.collar (Manifold.halfLineMk 0, x) ∈ U ↔
      W.collar (Manifold.halfLineMk 0, x) ∈ V) : U = V := by
  ext w
  obtain ⟨x, hx⟩ := hW.1 w
  have key : ∀ {U : Opens W.carrier}, IsClosed (U : Set W.carrier) →
      (w ∈ U ↔ W.collar (Manifold.halfLineMk 0, x) ∈ U) := fun {U} hU =>
    ⟨fun hw => IsClopen.connectedComponent_subset ⟨hU, U.2⟩ hw hx, fun hxU =>
      IsClopen.connectedComponent_subset ⟨hU, U.2⟩ hxU
        (connectedComponent_eq hx ▸ mem_connectedComponent)⟩
  exact (key hU).trans ((h x).trans (key hV).symm)

end Bounding

namespace CSig.TwoHom

variable {A B : Obj} {f g : Hom A B}

/-- The signature weight of a representative on an open and closed part of its closed-up
3-manifold. -/
def weight (x : TwoHom f g) (D : Clopens x.closed.carrier) : ℤ :=
  (x.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel
    (x.bounding.partOver x.componentwise D)
    (x.bounding.isClosed_partOver x.componentwise D)).exists.choose

variable (x : TwoHom f g)

/-- The weight is the signature of the part over it. -/
theorem isSignature_weight (D : Clopens x.closed.carrier) :
    Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens
      (x.bounding.partOver x.componentwise D)) (x.weight D) :=
  (x.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel
    (x.bounding.partOver x.componentwise D)
    (x.bounding.isClosed_partOver x.componentwise D)).exists.choose_spec

/-- The signature of every open and closed part with boundary `D` is the weight on `D`. -/
theorem weight_eq {D : Clopens x.closed.carrier} {U : Opens x.bounding.carrier}
    (hU : IsClosed (U : Set x.bounding.carrier)) (hUD : ∀ p, x.boundaryIncl p ∈ U ↔ p ∈ D)
    {s : ℤ} (hs : Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U) s) :
    x.weight D = s := by
  obtain rfl := x.bounding.eq_of_collar_mem_iff x.componentwise
    (x.bounding.isClosed_partOver x.componentwise D) hU fun p =>
      (x.bounding.collar_mem_partOver_iff x.componentwise D p).trans (hUD p).symm
  exact x.bounding.isSignature_restrictOpens_unique _ hU (x.isSignature_weight D) hs

/-- **The weight is additive.** -/
theorem weight_sup {D D' : Clopens x.closed.carrier} (h : Disjoint (D : Set x.closed.carrier) D') :
    x.weight (D ⊔ D') = x.weight D + x.weight D' := by
  set U := x.bounding.partOver x.componentwise D
  set V := x.bounding.partOver x.componentwise D'
  have hU := x.bounding.isClosed_partOver x.componentwise D
  have hV := x.bounding.isClosed_partOver x.componentwise D'
  have hd : Disjoint (U : Set x.bounding.carrier) V := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨p, hp⟩ := x.componentwise.1 w
    exact disjoint_left.1 h
      ((x.bounding.collar_mem_partOver_iff x.componentwise D p).1
        (IsClopen.connectedComponent_subset ⟨hU, U.2⟩ hw hp))
      ((x.bounding.collar_mem_partOver_iff x.componentwise D' p).1
        (IsClopen.connectedComponent_subset ⟨hV, V.2⟩ hw' hp))
  refine x.weight_eq (U := U ⊔ V) (hU.union hV) (fun p => ?_)
    (x.bounding.isSignature_add hU hV hd rfl (x.isSignature_weight D) (x.isSignature_weight D'))
  exact or_congr (x.bounding.collar_mem_partOver_iff x.componentwise D p)
    (x.bounding.collar_mem_partOver_iff x.componentwise D' p)

/-- **The weights depend only on the class**: along the diffeomorphism of the closed-up
3-manifolds of an equivalence they agree. -/
theorem weight_eq_of_isCobordant {y : TwoHom f g} (φ : x.closed.carrier ≃ₜ y.closed.carrier)
    (h : x.bounding.IsCobordant y.bounding φ) (D : Clopens y.closed.carrier) :
    x.weight ⟨φ ⁻¹' D, D.isClopen.preimage φ.continuous⟩ = y.weight D :=
  h.signature_eq finrank_closedModel φ (x.bounding.isClosed_partOver x.componentwise _)
    (y.bounding.isClosed_partOver y.componentwise D)
    (fun p => (x.bounding.collar_mem_partOver_iff x.componentwise _ p).trans
      (y.bounding.collar_mem_partOver_iff y.componentwise D (φ p)).symm)
    (x.isSignature_weight _) (y.isSignature_weight D)

/-- A representative has signature zero exactly when all its weights vanish. -/
theorem hasZeroSignature_iff_weight :
    x.bounding.HasZeroSignature ↔ ∀ D, x.weight D = 0 := by
  refine ⟨fun h D => x.weight_eq (x.bounding.isClosed_partOver x.componentwise D)
    (x.bounding.collar_mem_partOver_iff x.componentwise D)
    (h _ (x.bounding.isClosed_partOver x.componentwise D)), fun h U hU => ?_⟩
  obtain ⟨s, hs⟩ := x.bounding.exists_isSignature_restrictOpens finrank_closedModel U hU
  have hc : Continuous fun p : x.closed.carrier => x.boundaryIncl p :=
    x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp (by fun_prop)
  rwa [← h ⟨_, (IsClopen.preimage ⟨hU, U.2⟩ hc)⟩, x.weight_eq hU (fun _ => Iff.rfl) hs]

end CSig.TwoHom

end BordismB
