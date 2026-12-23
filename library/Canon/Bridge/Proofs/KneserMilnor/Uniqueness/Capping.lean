/-
Capping the ends of an open piece of a three-manifold by points.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Orientation
import Canon.Lemmas.TopManifold.Basic

/-!
# Cappings of pieces

A piece is capped by a compact manifold when it is that manifold less finitely many points.  The
capped manifold is unique, also as an oriented manifold, and a homeomorphism carries cappings
along.

* `KneserMilnor.IsPuncturing U e`, `KneserMilnor.IsTrivialPiece U`, `KneserMilnor.CapsTo U Y`.
* `KneserMilnor.CapsTo.unique`, `KneserMilnor.CapsTo.nonempty_homeomorph_of_trivial`,
  `KneserMilnor.CapsTo.of_homeomorphic`, `KneserMilnor.CapsTo.image`.
-/

open Set Metric Filter Topology TopManifold

noncomputable section

namespace KneserMilnor

universe u

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

section Puncturing

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map embeds the set onto the complement of finitely many points. -/
def IsPuncturing (U : Set X) (e : X → Y) : Prop :=
  IsOpenEmbedding (U.domRestrict e) ∧ (e '' U)ᶜ.Finite

/-- A trivial piece is the three-sphere less finitely many points. -/
def IsTrivialPiece (U : Set X) : Prop :=
  ∃ e : X → S3, IsPuncturing U e

variable {U : Set X} {e : X → Y}

theorem IsPuncturing.finite_compl_range (h : IsPuncturing U e) :
    (range (U.domRestrict e))ᶜ.Finite := by
  rw [range_domRestrict]
  exact h.2

theorem IsPuncturing.continuousOn (h : IsPuncturing U e) : ContinuousOn e U :=
  continuousOn_iff_continuous_domRestrict.2 h.1.continuous

theorem IsPuncturing.injOn (h : IsPuncturing U e) : InjOn e U :=
  injOn_iff_injective.2 h.1.injective

/-- Open parts of a punctured set have open images. -/
theorem IsPuncturing.isOpen_image (h : IsPuncturing U e) {V : Set X} (hVU : V ⊆ U)
    (hV : IsOpen V) : IsOpen (e '' V) := by
  have := h.1.isOpenMap _ (hV.preimage continuous_subtype_val)
  rwa [show U.domRestrict e '' (Subtype.val ⁻¹' V) = e '' V from by
    rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hVU]] at this

/-- The complement of finitely many points of a three-manifold pulls back to a preconnected set
with its part. -/
theorem IsPuncturing.isPreconnected_of_image (h : IsPuncturing U e) {V : Set X} (hVU : V ⊆ U)
    (hV : IsPreconnected (e '' V)) : IsPreconnected V := by
  have h1 : IsPreconnected (Subtype.val ⁻¹' V : Set U) := by
    rw [← h.1.isInducing.isPreconnected_image, domRestrict_eq, image_comp,
      Subtype.image_preimage_coe, inter_eq_right.2 hVU]
    exact hV
  have h2 := h1.image _ continuous_subtype_val.continuousOn
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hVU] at h2

/-- A preconnected set punctures only preconnected manifolds. -/
theorem IsPuncturing.preconnectedSpace (h : IsPuncturing U e)
    (hY : IsTopologicalManifold 3 Y) (hU : IsPreconnected U) : PreconnectedSpace Y := by
  have hd : Dense (e '' U) := compl_compl (e '' U) ▸ dense_compl_finite hY h.2
  exact ⟨hd.closure_eq ▸ (hU.image e h.continuousOn).closure⟩

end Puncturing

/-- The piece is capped by the oriented compact manifold: it is that manifold less finitely many
points, with the same orientation. -/
def CapsTo {M : OrientedManifold.{u} 3} (U : Set M.carrier) (Y : OrientedManifold.{u} 3) : Prop :=
  CompactSpace Y.carrier ∧ ∃ e : M.carrier → Y.carrier, IsPuncturing U e ∧
    M.orientation.PreservesOn Y.orientation e U

variable {M M' Y Y' : OrientedManifold.{u} 3} {U : Set M.carrier}

/-- The capping of a preconnected piece is unique as an oriented manifold. -/
theorem CapsTo.unique (hU : IsOpen U) (hUc : IsPreconnected U) (hUn : U.Nonempty)
    (h : CapsTo U Y) (h' : CapsTo U Y') : Y.Homeomorphic Y' := by
  obtain ⟨hYc, e, he, ho⟩ := h
  obtain ⟨hYc', e', he', ho'⟩ := h'
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_extending_punctures Y.isTopologicalManifold
    Y'.isTopologicalManifold he.1 he.finite_compl_range he'.1 he'.finite_compl_range
  have := he.preconnectedSpace Y.isTopologicalManifold hUc
  have : Nonempty M.carrier := ⟨hUn.some⟩
  have hg : ∀ x ∈ U, Function.invFunOn e U (e x) = x := fun x hx =>
    he.injOn.leftInvOn_invFunOn hx
  have hV : IsOpen (e '' U) := he.isOpen_image Subset.rfl hU
  refine ⟨Φ, preservesOn_of_isPreconnected Y.isTopologicalManifold Y'.isTopologicalManifold
    isOpen_univ PreconnectedSpace.isPreconnected_univ
    (Φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) hV (hUn.image e)
    (subset_univ _) (preservesOn_congr
      (preservesOn_comp M.isTopologicalManifold hU (preservesOn_leftInverse hU he.1 ho hg) ho'
        fun _ hy _ => Function.invFunOn_mem hy) ?_)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ((congrArg e' (hg x hx)).trans (hΦ ⟨x, hx⟩).symm :)

/-- A trivial piece is capped by spheres only. -/
theorem CapsTo.nonempty_homeomorph_of_trivial (h : CapsTo U Y) (h' : IsTrivialPiece U) :
    Nonempty (Y.carrier ≃ₜ S3) := by
  obtain ⟨hYc, e, he, -⟩ := h
  obtain ⟨e', he'⟩ := h'
  obtain ⟨Φ, -⟩ := exists_homeomorph_extending_punctures Y.isTopologicalManifold
    (X' := S3) .of_chartedSpace_euclideanSpace he.1 he.finite_compl_range he'.1
    he'.finite_compl_range
  exact ⟨Φ⟩

/-- A capping may be replaced by a homeomorphic oriented manifold. -/
theorem CapsTo.of_homeomorphic (h : CapsTo U Y) (hY : Y.Homeomorphic Y') : CapsTo U Y' := by
  obtain ⟨hYc, e, he, ho⟩ := h
  obtain ⟨Φ, hΦ⟩ := hY
  refine ⟨Φ.compactSpace, Φ ∘ e, ⟨Φ.isOpenEmbedding.comp he.1, ?_⟩,
    preservesOn_comp Y.isTopologicalManifold isOpen_univ ho hΦ fun _ _ _ => trivial⟩
  rw [image_comp, ← Φ.image_compl]
  exact he.2.image Φ

private theorem isPuncturing_comp_symm {X X' Z : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Z] {V : Set X} {f : X → Z} (h : IsPuncturing V f) (Φ : X ≃ₜ X') :
    IsPuncturing (Φ '' V) (f ∘ Φ.symm) := by
  refine ⟨h.1.comp (Φ.image V).symm.isOpenEmbedding, ?_⟩
  rw [image_comp, show Φ.symm '' (Φ '' V) = V from Φ.toEquiv.symm_image_image V]
  exact h.2

/-- A homeomorphism carries a trivial piece to a trivial piece. -/
theorem IsTrivialPiece.image {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {V : Set X}
    (h : IsTrivialPiece V) (Φ : X ≃ₜ X') : IsTrivialPiece (Φ '' V) :=
  let ⟨f, hf⟩ := h
  ⟨f ∘ Φ.symm, isPuncturing_comp_symm hf Φ⟩

/-- An orientation-preserving homeomorphism carries cappings along. -/
theorem CapsTo.image (h : CapsTo U Y) (hU : IsOpen U) (Φ : M.carrier ≃ₜ M'.carrier)
    (hΦ : M.orientation.PreservesOn M'.orientation Φ univ) : CapsTo (Φ '' U) Y := by
  obtain ⟨hYc, e, he, ho⟩ := h
  refine ⟨hYc, e ∘ Φ.symm, isPuncturing_comp_symm he Φ, ?_⟩
  exact preservesOn_comp M.isTopologicalManifold hU
    (preservesOn_leftInverse hU (Φ.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal)
      (preservesOn_mono M.isTopologicalManifold hΦ isOpen_univ hU (subset_univ _))
      fun x _ => Φ.symm_apply_apply x) ho (by rintro _ ⟨x, hx, rfl⟩ -; simpa using hx)

end KneserMilnor
