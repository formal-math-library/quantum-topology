/-
Basic facts on the four collars of a bordism between bordisms.
-/
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Lemmas.Bordism.Unoriented.Boundary
import Canon.Lemmas.Bordism.Unoriented.Collar
import Canon.Lemmas.Bordism.Unoriented.TwoEquiv

/-!
# Collars and faces of a bordism between bordisms

Let `W` be a bordism from the bordism `S` to the bordism `T`, both from `M` to `N`.  Its four
collars are open embeddings, and its four faces, the maps `p ↦ W.sourceCollar (0, p)` and so on,
are closed embeddings whose images cover the boundary of `W`.  The source and the target face are
disjoint, and so are the two sides.  At the corners the faces meet as the definition requires:
the end of `S` over `M` lies on the side over `M`, at the end `{0} × M` of the cylinder, and the
end of `T` over `M` lies there at the end `{1} × M`; likewise over `N`.

An equivalence of two such bordisms commutes with the four faces.  So two bordisms are not
equivalent when a point of the source and a point of the target are joined by a path in one of
them and separated by a continuous map to a two-point space in the other.
-/

namespace Unoriented

open scoped Manifold ContDiff
open Topology Set Function

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N} (W : TwoBordism S T)

/-- The collar of the source is continuous. -/
theorem continuous_sourceCollar : Continuous W.sourceCollar :=
  W.isLocalDiffeomorph_sourceCollar.contMDiff.continuous

/-- The collar of the target is continuous. -/
theorem continuous_targetCollar : Continuous W.targetCollar :=
  W.isLocalDiffeomorph_targetCollar.contMDiff.continuous

/-- The collar of the side over `M` is continuous. -/
theorem continuous_inCollar : Continuous W.inCollar :=
  W.isLocalDiffeomorph_inCollar.contMDiff.continuous

/-- The collar of the side over `N` is continuous. -/
theorem continuous_outCollar : Continuous W.outCollar :=
  W.isLocalDiffeomorph_outCollar.contMDiff.continuous

/-- The collar of the source is an open embedding. -/
theorem isOpenEmbedding_sourceCollar : IsOpenEmbedding W.sourceCollar :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap W.continuous_sourceCollar
    W.injective_sourceCollar W.isLocalDiffeomorph_sourceCollar.isOpenMap

/-- The collar of the target is an open embedding. -/
theorem isOpenEmbedding_targetCollar : IsOpenEmbedding W.targetCollar :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap W.continuous_targetCollar
    W.injective_targetCollar W.isLocalDiffeomorph_targetCollar.isOpenMap

/-- The collar of the side over `M` is an open embedding. -/
theorem isOpenEmbedding_inCollar : IsOpenEmbedding W.inCollar :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap W.continuous_inCollar
    W.injective_inCollar W.isLocalDiffeomorph_inCollar.isOpenMap

/-- The collar of the side over `N` is an open embedding. -/
theorem isOpenEmbedding_outCollar : IsOpenEmbedding W.outCollar :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap W.continuous_outCollar
    W.injective_outCollar W.isLocalDiffeomorph_outCollar.isOpenMap

/-- A point of the collar of the source is not a point of the collar of the target. -/
theorem sourceCollar_ne_targetCollar (p : EuclideanHalfSpace 1 × S.carrier)
    (q : EuclideanHalfSpace 1 × T.carrier) : W.sourceCollar p ≠ W.targetCollar q := fun h =>
  Set.disjoint_left.1 W.disjoint_range_sourceCollar_targetCollar (mem_range_self p)
    (h ▸ mem_range_self q)

/-- A point of the collar of the side over `M` is not a point of the collar of the side over
`N`. -/
theorem inCollar_ne_outCollar (p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier)
    (q : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier) :
    W.inCollar p ≠ W.outCollar q := fun h =>
  Set.disjoint_left.1 W.disjoint_range_inCollar_outCollar (mem_range_self p)
    (h ▸ mem_range_self q)

/-- The source face `p ↦ W.sourceCollar (0, p)` is a closed embedding of `S`. -/
theorem isClosedEmbedding_sourceCollar_zero :
    IsClosedEmbedding fun p : S.carrier => W.sourceCollar (Manifold.halfLineMk 0, p) :=
  (W.continuous_sourceCollar.comp (Continuous.prodMk_right _)).isClosedEmbedding
    fun _ _ h => (Prod.mk.inj (W.injective_sourceCollar h)).2

/-- The target face `q ↦ W.targetCollar (0, q)` is a closed embedding of `T`. -/
theorem isClosedEmbedding_targetCollar_zero :
    IsClosedEmbedding fun q : T.carrier => W.targetCollar (Manifold.halfLineMk 0, q) :=
  (W.continuous_targetCollar.comp (Continuous.prodMk_right _)).isClosedEmbedding
    fun _ _ h => (Prod.mk.inj (W.injective_targetCollar h)).2

/-- The side `c ↦ W.inCollar (0, c)` over `M` is a closed embedding of the cylinder over `M`. -/
theorem isClosedEmbedding_inCollar_zero :
    IsClosedEmbedding fun c : (BordismB.cylinder M).carrier =>
      W.inCollar (Manifold.halfLineMk 0, c) :=
  (W.continuous_inCollar.comp (Continuous.prodMk_right _)).isClosedEmbedding
    fun _ _ h => (Prod.mk.inj (W.injective_inCollar h)).2

/-- The side `c ↦ W.outCollar (0, c)` over `N` is a closed embedding of the cylinder over
`N`. -/
theorem isClosedEmbedding_outCollar_zero :
    IsClosedEmbedding fun c : (BordismB.cylinder N).carrier =>
      W.outCollar (Manifold.halfLineMk 0, c) :=
  (W.continuous_outCollar.comp (Continuous.prodMk_right _)).isClosedEmbedding
    fun _ _ h => (Prod.mk.inj (W.injective_outCollar h)).2

/-- The image of the points at half-line coordinate `0` under a map on `[0, ∞) × A` is the
image of `A` under the map at the end point of the half line. -/
theorem image_coord_zero {A X : Type*} (c : EuclideanHalfSpace 1 × A → X) :
    c '' {p | p.1.1 0 = 0} = range fun a : A => c (Manifold.halfLineMk 0, a) := by
  ext x
  constructor
  · rintro ⟨⟨t, a⟩, ht, rfl⟩
    exact ⟨a, by rw [(halfLine_coord_eq_zero_iff t).1 ht]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(Manifold.halfLineMk 0, a), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩

/-- The boundary of a bordism between bordisms is the union of its four faces. -/
theorem boundary_eq_union_range :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier =
      (range (fun p : S.carrier => W.sourceCollar (Manifold.halfLineMk 0, p)) ∪
        range fun q : T.carrier => W.targetCollar (Manifold.halfLineMk 0, q)) ∪
      (range (fun c : (BordismB.cylinder M).carrier =>
          W.inCollar (Manifold.halfLineMk 0, c)) ∪
        range fun c : (BordismB.cylinder N).carrier =>
          W.outCollar (Manifold.halfLineMk 0, c)) := by
  rw [W.boundary_eq, image_coord_zero, image_coord_zero, image_coord_zero, image_coord_zero]

/-- The corner of `W` over the end of `S` over `M`: the point of the source face at the point
`x` of the end of `S` is the point of the side over `M` at the point `x` of the end `{0} × M`
of the cylinder. -/
theorem sourceCollar_inCollar_zero (x : M.carrier) :
    W.sourceCollar (Manifold.halfLineMk 0, S.inCollar (Manifold.halfLineMk 0, x)) =
      W.inCollar (Manifold.halfLineMk 0,
        (BordismB.cylinder M).inCollar (Manifold.halfLineMk 0, x)) := by
  obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
  have h0 : (Manifold.halfLineMk 0).1 0 < ε := by
    rw [(halfLine_coord_eq_zero_iff _).2 rfl]; exact hε
  exact h _ _ x h0 h0

/-- The corner of `W` over the end of `S` over `N`: the point of the source face at the point
`y` of the end of `S` is the point of the side over `N` at the point `y` of the end `{0} × N`
of the cylinder. -/
theorem sourceCollar_outCollar_zero (y : N.carrier) :
    W.sourceCollar (Manifold.halfLineMk 0, S.outCollar (Manifold.halfLineMk 0, y)) =
      W.outCollar (Manifold.halfLineMk 0,
        (BordismB.cylinder N).inCollar (Manifold.halfLineMk 0, y)) := by
  obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
  have h0 : (Manifold.halfLineMk 0).1 0 < ε := by
    rw [(halfLine_coord_eq_zero_iff _).2 rfl]; exact hε
  exact h _ _ y h0 h0

/-- The corner of `W` over the end of `T` over `M`: the point of the target face at the point
`x` of the end of `T` is the point of the side over `M` at the point `x` of the end `{1} × M`
of the cylinder. -/
theorem targetCollar_inCollar_zero (x : M.carrier) :
    W.targetCollar (Manifold.halfLineMk 0, T.inCollar (Manifold.halfLineMk 0, x)) =
      W.inCollar (Manifold.halfLineMk 0,
        (BordismB.cylinder M).outCollar (Manifold.halfLineMk 0, x)) := by
  obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
  have h0 : (Manifold.halfLineMk 0).1 0 < ε := by
    rw [(halfLine_coord_eq_zero_iff _).2 rfl]; exact hε
  exact h _ _ x h0 h0

/-- The corner of `W` over the end of `T` over `N`: the point of the target face at the point
`y` of the end of `T` is the point of the side over `N` at the point `y` of the end `{1} × N`
of the cylinder. -/
theorem targetCollar_outCollar_zero (y : N.carrier) :
    W.targetCollar (Manifold.halfLineMk 0, T.outCollar (Manifold.halfLineMk 0, y)) =
      W.outCollar (Manifold.halfLineMk 0,
        (BordismB.cylinder N).outCollar (Manifold.halfLineMk 0, y)) := by
  obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
  have h0 : (Manifold.halfLineMk 0).1 0 < ε := by
    rw [(halfLine_coord_eq_zero_iff _).2 rfl]; exact hε
  exact h _ _ y h0 h0

/-- A bordism between two empty bordisms has no boundary: it is a closed manifold. -/
theorem boundary_eq_empty [IsEmpty S.carrier] [IsEmpty T.carrier] :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier = ∅ := by
  have hM : IsEmpty M.carrier := ⟨fun x => isEmptyElim (S.inCollar (Manifold.halfLineMk 0, x))⟩
  have hN : IsEmpty N.carrier := ⟨fun y => isEmptyElim (S.outCollar (Manifold.halfLineMk 0, y))⟩
  have hcM : IsEmpty (BordismB.cylinder M).carrier :=
    ⟨fun c => isEmptyElim (cylinderDiffeomorph M c).2⟩
  have hcN : IsEmpty (BordismB.cylinder N).carrier :=
    ⟨fun c => isEmptyElim (cylinderDiffeomorph N c).2⟩
  rw [W.boundary_eq_union_range, range_eq_empty, range_eq_empty, range_eq_empty, range_eq_empty]
  simp

variable {W} {W' : TwoBordism S T}

/-- An equivalence of bordisms between bordisms gives a homeomorphism which commutes with the
four faces. -/
theorem Equiv.exists_homeomorph (h : W.Equiv W') :
    ∃ ψ : W.carrier ≃ₜ W'.carrier,
      (∀ p, ψ (W.sourceCollar (Manifold.halfLineMk 0, p)) =
        W'.sourceCollar (Manifold.halfLineMk 0, p)) ∧
      (∀ q, ψ (W.targetCollar (Manifold.halfLineMk 0, q)) =
        W'.targetCollar (Manifold.halfLineMk 0, q)) ∧
      (∀ c, ψ (W.inCollar (Manifold.halfLineMk 0, c)) =
        W'.inCollar (Manifold.halfLineMk 0, c)) ∧
      ∀ c, ψ (W.outCollar (Manifold.halfLineMk 0, c)) =
        W'.outCollar (Manifold.halfLineMk 0, c) := by
  obtain ⟨ψ, ε, hε, hs, ht, hi, ho⟩ := h
  have h0 : (Manifold.halfLineMk 0).1 0 < ε := by
    rw [(halfLine_coord_eq_zero_iff _).2 rfl]; exact hε
  exact ⟨ψ.toHomeomorph, fun p => hs _ h0, fun q => ht _ h0, fun c => hi _ h0, fun c => ho _ h0⟩

/-- Two bordisms between bordisms are not equivalent when a point of the source and a point of
the target are joined by a path in the first, while the same two points are separated by a
continuous map to a two-point space in the second. -/
theorem not_equiv_of_path_of_continuous_bool (p : S.carrier) (q : T.carrier)
    (γ : Icc (0 : ℝ) 1 → W.carrier) (hγ : Continuous γ)
    (hbot : γ ⊥ = W.sourceCollar (Manifold.halfLineMk 0, p))
    (htop : γ ⊤ = W.targetCollar (Manifold.halfLineMk 0, q))
    (χ : W'.carrier → Bool) (hχ : Continuous χ)
    (hne : χ (W'.sourceCollar (Manifold.halfLineMk 0, p)) ≠
      χ (W'.targetCollar (Manifold.halfLineMk 0, q))) : ¬ W.Equiv W' := fun h => by
  obtain ⟨ψ, hs, ht, -, -⟩ := h.exists_homeomorph
  have hconst : χ (ψ (γ ⊥)) = χ (ψ (γ ⊤)) :=
    PreconnectedSpace.constant inferInstance (hχ.comp (ψ.continuous.comp hγ))
  rw [hbot, htop, hs, ht] at hconst
  exact hne hconst

end TwoBordism

end BordismB

end Unoriented
