/-
The model of the lowest critical point of a Morse function on a two-dimensional bordism.
-/
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.Circles
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Bordism.FlowLineGlobal
import Canon.Lemmas.Bordism.GradientField
import Canon.Lemmas.Bordism.MorseCross
import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.Bordism.MorseFeet
import Canon.Lemmas.Bordism.AttachingExtension
import Canon.Lemmas.Bordism.MorseSumFeet
import Canon.Bordism.DisjointUnion
import Canon.Bordism.SumDiffeomorph
import Canon.Manifold.HalfLine

/-!
# The model of the lowest critical point

Let `f` be an adapted Morse function on a two-dimensional bordism `W` whose only critical point
at or below a level `t` is `p`.  This file builds the model of the part of `W` below `t`: a
generated bordism `E`, the disjoint union of a cylinder and a disc, a cap, a pair of pants or a
reversed pair of pants according to the type of `p`, with an adapted Morse function with one
critical point of the same type and the same critical value, whose flow lines from the incoming
end to the bottom edge of the slab of the Morse chart match those of `W`.

## Main definitions

* `BordismB.IsElementaryPiece ε₁ ε₂ P`: the bordism `P` is the disc, the cap, the pair of pants
  or the reversed pair of pants, and `ε₁, ε₂` are the signs of its critical point.
* `BordismB.IsElementaryModel ε₁ ε₂ E x`: the bordism `E` is the disjoint union of a cylinder and
  an elementary piece of signs `ε₁, ε₂`, with the incoming end relabelled, and `x` is a point of
  the piece.
* `BordismB.HasModel W f X p a b ε₁ ε₂ t`: the part of `W` below the level `t` has an elementary
  model with matching flow lines.

## Main results

* `BordismB.ClosedOrientedManifold.exists_diffeomorph_sum_circle`,
  `BordismB.ClosedOrientedManifold.exists_diffeomorph_sum_circle_circle`: a closed oriented
  one-manifold splits off one or two of its circles.
* `BordismB.IsElementary.exists_model_of_piece`: the model step for a given elementary piece,
  reduced to matching the components of the incoming ends.
* `BordismB.IsElementary.exists_foot_axis`: the descending flow line of a critical point which is
  not a minimum starts on the incoming end.
* `BordismB.IsElementary.hasModel`: the model of the lowest critical point, an elementary
  bordism `BordismB.IsElementaryModel`.
* `BordismB.IsElementary.exists_model`: the same, with the model only known to be generated.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

variable {m : ℕ}

/-- Two orientation-preserving injective smooth maps into a closed oriented manifold, with
disjoint images which cover it, fit together to an orientation-preserving diffeomorphism from the
disjoint union of their domains. -/
theorem exists_diffeomorph_sumElim {A B M : ClosedOrientedManifold m} {f : A.carrier → M.carrier}
    {g : B.carrier → M.carrier} (hf : ContMDiff (𝓡 m) (𝓡 m) ∞ f)
    (hg : ContMDiff (𝓡 m) (𝓡 m) ∞ g) (hfo : A.orientation.Preserves M.orientation f)
    (hgo : B.orientation.Preserves M.orientation g) (hfi : Injective f) (hgi : Injective g)
    (hdisj : ∀ a b, f a ≠ g b) (hcov : ∀ y, y ∈ range f ∨ y ∈ range g) :
    ∃ φ : (A.sum B).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier,
      ⇑φ = Sum.elim f g ∧ (A.sum B).orientation.Preserves M.orientation φ := by
  have hs : ContMDiff (𝓡 m) (𝓡 m) ∞ (Sum.elim f g) := ContMDiff.sumElim hf hg
  have hpres : (A.orientation.sum B.orientation).Preserves M.orientation (Sum.elim f g) :=
    (Manifold.Orientation.preserves_sum_iff _ _ _ (Sum.elim f g)).2 ⟨hfo, hgo⟩
  have hbij : Bijective (Sum.elim f g) := by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (hfi h)
      · exact absurd h (hdisj a b)
      · exact absurd h.symm (hdisj b a)
      · exact congrArg Sum.inr (hgi h)
    · intro y
      rcases hcov y with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩
  have hd : ∀ x, Bijective (mfderiv (𝓡 m) (𝓡 m) (Sum.elim f g) x) := by
    intro x
    obtain ⟨L, hL, -⟩ := hpres x
    have h : ⇑(mfderiv (𝓡 m) (𝓡 m) (Sum.elim f g) x) = ⇑L := funext fun v => (hL v).symm
    rw [h]
    exact L.bijective
  obtain ⟨φ, hφ⟩ : ∃ φ : (A.sum B).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier, ⇑φ = Sum.elim f g :=
    Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hs hbij hd
  refine ⟨φ, hφ, ?_⟩
  rw [hφ]
  exact hpres

/-- The inclusion of an open and closed subset, composed with a parametrisation of it by the
circle, is a smooth injective orientation-preserving map of the circle. -/
theorem exists_circle_parametrisation (M : ClosedOrientedManifold 1)
    (V : TopologicalSpace.Opens M.carrier) (hV : IsClosed (V : Set M.carrier))
    (hc : ConnectedSpace V) :
    ∃ g : circle.carrier → M.carrier, ContMDiff (𝓡 1) (𝓡 1) ∞ g ∧
      circle.orientation.Preserves M.orientation g ∧ Injective g ∧
      range g = (V : Set M.carrier) := by
  have h1 : ConnectedSpace (M.restrictOpens V hV).carrier := hc
  have h2 : ConnectedSpace circle.carrier := connectedSpace_circle
  obtain ⟨e, he⟩ := exists_diffeomorph_preserves_of_connectedSpace (M.restrictOpens V hV) circle
  have hval : ContMDiff (𝓡 1) (𝓡 1) ∞
      (Subtype.val : (M.restrictOpens V hV).carrier → M.carrier) :=
    contMDiff_subtype_val (U := V)
  have hvo : (M.restrictOpens V hV).orientation.Preserves M.orientation
      (Subtype.val : (M.restrictOpens V hV).carrier → M.carrier) :=
    M.orientation.restrictOpens_preserves V
  refine ⟨fun w => (Subtype.val : (M.restrictOpens V hV).carrier → M.carrier) (e.symm w),
    hval.comp e.symm.contMDiff, ?_, ?_, ?_⟩
  · intro w
    exact Manifold.Orientation.PreservesAt.comp (hvo (e.symm w)) (he.diffeomorph_symm w)
      (hval.mdifferentiableAt (by simp)) (e.symm.mdifferentiable (by simp) w)
  · intro w w' h
    exact e.symm.injective (Subtype.ext h)
  · ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact (e.symm w).2
    · intro hy
      refine ⟨e ⟨y, hy⟩, ?_⟩
      exact congrArg Subtype.val
        (e.symm_apply_apply (⟨y, hy⟩ : (M.restrictOpens V hV).carrier))

/-- A closed oriented one-manifold with a connected open and closed subset `V` is the disjoint
union of the complement of `V` and a circle: there is an orientation-preserving diffeomorphism
which carries `V` onto the circle. -/
theorem exists_diffeomorph_sum_circle (M : ClosedOrientedManifold 1)
    (U V : TopologicalSpace.Opens M.carrier) (hU : IsClosed (U : Set M.carrier))
    (hV : IsClosed (V : Set M.carrier)) (hUV : (V : Set M.carrier) = (U : Set M.carrier)ᶜ)
    (hc : ConnectedSpace V) :
    ∃ ψ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ ((M.restrictOpens U hU).sum circle).carrier,
      M.orientation.Preserves ((M.restrictOpens U hU).sum circle).orientation ψ ∧
      ∀ y ∈ V, ∃ w : Circle, ψ y = Sum.inr w := by
  obtain ⟨g, hg, hgo, hgi, hgr⟩ := exists_circle_parametrisation M V hV hc
  have hval : ContMDiff (𝓡 1) (𝓡 1) ∞ (Subtype.val : U → M.carrier) := contMDiff_subtype_val
  obtain ⟨φ, hφ, hφo⟩ := exists_diffeomorph_sumElim (A := M.restrictOpens U hU) (B := circle)
    (M := M) hval hg (M.orientation.restrictOpens_preserves U) hgo Subtype.val_injective hgi
    (fun a b h => by
      have hb : g b ∈ (V : Set M.carrier) := hgr ▸ mem_range_self b
      rw [hUV, ← h] at hb
      exact hb a.2)
    (fun y => by
      by_cases hy : y ∈ (U : Set M.carrier)
      · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
      · right
        rw [hgr, hUV]
        exact hy)
  refine ⟨φ.symm, hφo.diffeomorph_symm, fun y hy => ?_⟩
  obtain ⟨w, rfl⟩ : y ∈ range g := hgr ▸ hy
  refine ⟨w, ?_⟩
  have h : φ (Sum.inr w) = g w := by rw [hφ]; rfl
  rw [← h]
  exact φ.symm_apply_apply _

/-- A closed oriented one-manifold with two disjoint connected open and closed subsets `V₁` and
`V₂` is the disjoint union of the complement of their union and two circles: there is an
orientation-preserving diffeomorphism which carries `V₁` onto the first circle and `V₂` onto
the second. -/
theorem exists_diffeomorph_sum_circle_circle (M : ClosedOrientedManifold 1)
    (U V₁ V₂ : TopologicalSpace.Opens M.carrier) (hU : IsClosed (U : Set M.carrier))
    (hV₁ : IsClosed (V₁ : Set M.carrier)) (hV₂ : IsClosed (V₂ : Set M.carrier))
    (hUV : (U : Set M.carrier)ᶜ = (V₁ : Set M.carrier) ∪ (V₂ : Set M.carrier))
    (hdisj : Disjoint (V₁ : Set M.carrier) (V₂ : Set M.carrier))
    (hc₁ : ConnectedSpace V₁) (hc₂ : ConnectedSpace V₂) :
    ∃ ψ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        ((M.restrictOpens U hU).sum (circle.sum circle)).carrier,
      M.orientation.Preserves ((M.restrictOpens U hU).sum (circle.sum circle)).orientation ψ ∧
      (∀ y ∈ V₁, ∃ w : Circle, ψ y = Sum.inr (Sum.inl w)) ∧
      ∀ y ∈ V₂, ∃ w : Circle, ψ y = Sum.inr (Sum.inr w) := by
  obtain ⟨g₁, hg₁, hgo₁, hgi₁, hgr₁⟩ := exists_circle_parametrisation M V₁ hV₁ hc₁
  obtain ⟨g₂, hg₂, hgo₂, hgi₂, hgr₂⟩ := exists_circle_parametrisation M V₂ hV₂ hc₂
  have hval : ContMDiff (𝓡 1) (𝓡 1) ∞ (Subtype.val : U → M.carrier) := contMDiff_subtype_val
  have hg : ContMDiff (𝓡 1) (𝓡 1) ∞ (Sum.elim g₁ g₂) := ContMDiff.sumElim hg₁ hg₂
  have hgo : (circle.sum circle).orientation.Preserves M.orientation (Sum.elim g₁ g₂) :=
    (Manifold.Orientation.preserves_sum_iff _ _ _ (Sum.elim g₁ g₂)).2 ⟨hgo₁, hgo₂⟩
  have hmem₁ : ∀ w, g₁ w ∈ (V₁ : Set M.carrier) := fun w => hgr₁ ▸ mem_range_self w
  have hmem₂ : ∀ w, g₂ w ∈ (V₂ : Set M.carrier) := fun w => hgr₂ ▸ mem_range_self w
  have hgi : Injective (Sum.elim g₁ g₂ : (circle.sum circle).carrier → M.carrier) := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hgi₁ h)
    · have h' : g₁ a = g₂ b := h
      exact absurd (hmem₂ b) (Set.disjoint_left.1 hdisj (h' ▸ hmem₁ a))
    · have h' : g₂ a = g₁ b := h
      exact absurd (hmem₂ a) (Set.disjoint_left.1 hdisj (h' ▸ hmem₁ b))
    · exact congrArg Sum.inr (hgi₂ h)
  obtain ⟨φ, hφ, hφo⟩ := exists_diffeomorph_sumElim (A := M.restrictOpens U hU)
    (B := circle.sum circle) (M := M) hval hg (M.orientation.restrictOpens_preserves U) hgo
    Subtype.val_injective hgi
    (fun a b h => by
      have hb : Sum.elim g₁ g₂ b ∈ (U : Set M.carrier)ᶜ := by
        rw [hUV]
        rcases b with b | b
        · exact Or.inl (hmem₁ b)
        · exact Or.inr (hmem₂ b)
      exact hb (h ▸ a.2))
    (fun y => by
      by_cases hy : y ∈ (U : Set M.carrier)
      · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
      · right
        have hy' : y ∈ (V₁ : Set M.carrier) ∪ (V₂ : Set M.carrier) := hUV ▸ hy
        rcases hy' with h | h
        · obtain ⟨w, rfl⟩ : y ∈ range g₁ := hgr₁ ▸ h
          exact ⟨Sum.inl w, rfl⟩
        · obtain ⟨w, rfl⟩ : y ∈ range g₂ := hgr₂ ▸ h
          exact ⟨Sum.inr w, rfl⟩)
  refine ⟨φ.symm, hφo.diffeomorph_symm, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨w, rfl⟩ : y ∈ range g₁ := hgr₁ ▸ hy
    refine ⟨w, ?_⟩
    have h : φ (Sum.inr (Sum.inl w)) = g₁ w := by rw [hφ]; rfl
    rw [← h]
    exact φ.symm_apply_apply _
  · obtain ⟨w, rfl⟩ : y ∈ range g₂ := hgr₂ ▸ hy
    refine ⟨w, ?_⟩
    have h : φ (Sum.inr (Sum.inr w)) = g₂ w := by rw [hφ]; rfl
    rw [← h]
    exact φ.symm_apply_apply _

end ClosedOrientedManifold


variable {M N : ClosedOrientedManifold 1}

/-- A point of the second summand is a local minimum of a function on a disjoint union exactly
when it is one of the restriction to the second summand. -/
theorem isLocalMin_sumElim_inr_iff {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (u : A → ℝ) (v : B → ℝ) (x : B) : IsLocalMin (Sum.elim u v) (Sum.inr x) ↔ IsLocalMin v x := by
  simp only [IsLocalMin, IsMinFilter, nhds_inr, Filter.eventually_map, Sum.elim_inr]

/-- A point of the second summand is a local maximum of a function on a disjoint union exactly
when it is one of the restriction to the second summand. -/
theorem isLocalMax_sumElim_inr_iff {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (u : A → ℝ) (v : B → ℝ) (x : B) : IsLocalMax (Sum.elim u v) (Sum.inr x) ↔ IsLocalMax v x := by
  simp only [IsLocalMax, IsMaxFilter, nhds_inr, Filter.eventually_map, Sum.elim_inr]

/-- The closed cross of a quadratic form with signs `± 1` lies in a disc: if the form is at most
`η` and the product of the coordinates at most `2 η` in absolute value, with `5 η ≤ r²`, then the
point has norm less than `r`. -/
theorem norm_lt_of_abs_le {ε₁ ε₂ η ζ r : ℝ} (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hr : 0 < r) (hη : 0 < η) (hηr : η ≤ r ^ 2 / 5) (hζ : ζ ≤ 2 * η) {z : ℂ}
    (hz : |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η) (hz' : |z.re * z.im| ≤ ζ) : ‖z‖ < r := by
  have hA : (ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2) ^ 2 ≤ η ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hB : (z.re * z.im) ^ 2 ≤ (2 * η) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hz'.trans hζ) 2
  have hkey : (z.re ^ 2 + z.im ^ 2) ^ 2 ≤ 17 * η ^ 2 := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      nlinarith [sq_nonneg (z.re * z.im), sq_nonneg (z.re ^ 2 - z.im ^ 2)]
  have hlt : (z.re ^ 2 + z.im ^ 2) ^ 2 < (r ^ 2) ^ 2 := by
    have h5 : η ^ 2 ≤ (r ^ 2 / 5) ^ 2 := pow_le_pow_left₀ hη.le hηr 2
    have hr4 : 0 < (r ^ 2) ^ 2 := by positivity
    nlinarith
  have hsq : z.re ^ 2 + z.im ^ 2 < r ^ 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  exact lt_of_pow_lt_pow_left₀ 2 hr.le (hn ▸ hsq)

/-- The elementary pieces, with the signs of the quadratic form of their critical point: the
disc (a minimum, signs `1, 1`), the cap (a maximum, signs `-1, -1`), the pair of pants and the
reversed pair of pants (saddles, signs `-1, 1`). -/
inductive IsElementaryPiece : ℝ → ℝ → ∀ {S L : ClosedOrientedManifold 1}, BordismB S L → Prop
  | disc : IsElementaryPiece 1 1 disc
  | cap : IsElementaryPiece (-1) (-1) cap
  | pants : IsElementaryPiece (-1) 1 pants
  | copants : IsElementaryPiece (-1) 1 copants

/-- The elementary pieces are generated bordisms. -/
theorem IsElementaryPiece.generated {ε₁ ε₂ : ℝ} {S L : ClosedOrientedManifold 1}
    {P : BordismB S L} (h : IsElementaryPiece ε₁ ε₂ P) : Generated P := by
  cases h
  exacts [Generated.disc, Generated.cap, Generated.pants, Generated.copants]

/-- The elementary bordisms, with a marked point: the disjoint union of a cylinder and an
elementary piece of signs `ε₁, ε₂`, with the incoming end relabelled along an
orientation-preserving diffeomorphism, marked at a point of the piece. -/
inductive IsElementaryModel (ε₁ ε₂ : ℝ) :
    ∀ {M L : ClosedOrientedManifold 1} (E : BordismB M L), E.carrier → Prop
  | intro {M M₁ S L₀ : ClosedOrientedManifold 1} {P : BordismB S L₀}
      (hP : IsElementaryPiece ε₁ ε₂ P) (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (M₁.sum S).carrier)
      (hφ : M.orientation.Preserves (M₁.sum S).orientation φ) (pP : P.carrier) :
      IsElementaryModel ε₁ ε₂ (((cylinder M₁).sum P).relabelIn φ hφ) (Sum.inr pP)

/-- The elementary bordisms are generated. -/
theorem IsElementaryModel.generated {ε₁ ε₂ : ℝ} {M L : ClosedOrientedManifold 1}
    {E : BordismB M L} {x : E.carrier} (h : IsElementaryModel ε₁ ε₂ E x) : Generated E := by
  obtain ⟨hP, φ, hφ, pP⟩ := h
  exact (Generated.sum (Generated.cylinder _) hP.generated).relabelIn φ hφ

/-- The part of the bordism `W` below the level `t`, which contains the single critical point
`p` of the function `f`, has a model: an elementary bordism `E` from the incoming end of `W`,
with an elementary Morse datum of the same critical value, chart radius and signs, whose
critical point lies in the elementary piece of `E` and whose flow lines from the incoming end
to the bottom edge of the slab of the chart match those of `W`. -/
def HasModel (W : BordismB M N) (f : W.carrier → ℝ) (X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x)
    (p : W.carrier) (a b ε₁ ε₂ t : ℝ) : Prop :=
  ∃ (L : ClosedOrientedManifold 1) (E : BordismB M L) (F : E.carrier → ℝ)
    (XE : (x : E.carrier) → TangentSpace (𝓡∂ 2) x) (χE : OpenPartialHomeomorph E.carrier ℂ)
    (pE : E.carrier) (χ' : OpenPartialHomeomorph W.carrier ℂ) (r' η ζ : ℝ),
    IsElementaryModel ε₁ ε₂ E pE ∧ IsElementary E F XE χE pE a t r' ε₁ ε₂ t ∧
    IsElementary W f X χ' p a b r' ε₁ ε₂ t ∧ F pE = f p ∧ 0 < η ∧ 0 < ζ ∧ a < f p - η ∧
    f p + η < t ∧
    (∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r') ∧
    (ε₁ = ε₂ → η < 2 * ζ) ∧
    ∀ (y : M.carrier) (z : E.carrier), z ∈ chartSlab F χE pE η ζ → F z = F pE - η →
      FlowsTo E F XE (F pE - η - a) (E.inCollar (halfLineMk 0, y)) z →
      FlowsTo W f X (f p - η - a) (W.inCollar (halfLineMk 0, y)) (χ'.symm (χE z))

/-- The model step for a given piece.  Let `p` be the lowest critical point of `W`, with its
elementary datum, and let `P` be an elementary piece with an adapted Morse function with one
critical point of the same type and the same critical value.  If for every elementary datum on
the disjoint union of a cylinder and `P`, and every attaching map `θ`, there is an
orientation-preserving diffeomorphism of the incoming ends which matches components with `θ`,
then the disjoint union, relabelled, is a model of the part of `W` below the level `t`. -/
theorem IsElementary.exists_model_of_piece {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a b r ε₁ ε₂ t η₀ : ℝ} (hW : IsElementary W f X χ p a b r ε₁ ε₂ t)
    (hη₀ : 0 < η₀) {M₁ S L₀ : ClosedOrientedManifold 1} {P : BordismB S L₀}
    (hP : IsElementaryPiece ε₁ ε₂ P)
    {FP : P.carrier → ℝ} (hFP : IsMorseOn P FP a t) {pP : P.carrier}
    (hcrit : criticalSet P FP = {pP}) (hcP : FP pP = f p)
    (htype : ∀ e₁ e₂ : ℝ, (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) → e₁ ≤ e₂ →
      (IsLocalMin FP pP ↔ e₁ = 1) → (IsLocalMax FP pP ↔ e₂ = -1) → e₁ = ε₁ ∧ e₂ = ε₂)
    (hmin : ε₁ = 1 → ∃ ψ₀ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (M₁.sum S).carrier,
      M.orientation.Preserves (M₁.sum S).orientation ψ₀)
    (hcase : ε₁ = -1 → ∀ (Fc : (cylinder M₁).carrier → ℝ)
      (XE : (x : ((cylinder M₁).sum P).carrier) → TangentSpace (𝓡∂ 2) x)
      (χE : OpenPartialHomeomorph ((cylinder M₁).sum P).carrier ℂ)
      (χ' : OpenPartialHomeomorph W.carrier ℂ) (r' η : ℝ) (g : ℂ → M.carrier)
      (θ : M.carrier → (M₁.sum S).carrier), IsMorseOn (cylinder M₁) Fc a t →
      IsElementary ((cylinder M₁).sum P) (Sum.elim Fc FP) XE χE (Sum.inr pP) a t r' ε₁ ε₂ t →
      IsElementary W f X χ' p a b r' ε₁ ε₂ t →
      (∀ q ∈ Metric.ball (0 : ℂ) r', χ'.symm q = χ.symm q) → 0 < η → η ≤ η₀ →
      (∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ 2 * η → ‖z‖ < r') →
      ContinuousOn g (bottomEdge ε₁ ε₂ η (2 * η)) →
      (∀ q ∈ bottomEdge ε₁ ε₂ η (2 * η),
        FlowsTo W f X (f p - η - a) (W.inCollar (halfLineMk 0, g q)) (χ'.symm q) ∧
        FlowsTo ((cylinder M₁).sum P) (Sum.elim Fc FP) XE (FP pP - η - a)
          (((cylinder M₁).sum P).inCollar (halfLineMk 0, θ (g q))) (χE.symm q)) →
      ∃ (ψ₀ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (M₁.sum S).carrier)
        (_ : M.orientation.Preserves (M₁.sum S).orientation ψ₀) (A₁ A₂ : Set M.carrier),
        g '' bottomEdge ε₁ ε₂ η (2 * η) = A₁ ∪ A₂ ∧ IsPreconnected A₁ ∧ IsPreconnected A₂ ∧
        ∀ y ∈ A₁ ∪ A₂, θ y ∈ connectedComponent (ψ₀ y)) :
    HasModel W f X p a b ε₁ ε₂ t := by
  have hac : a < f p :=
    (hW.isMorseOn.mem_Ioo p
      (hW.isMorseOn.not_mem_boundary_of_mem_criticalSet hW.mem_criticalSet)).1
  have hct : f p < t := hW.lt
  obtain ⟨Fc, hFc, hFc0⟩ := exists_isMorseOn_cylinder M₁ (hac.trans hct)
  have hF₀ : IsMorseOn ((cylinder M₁).sum P) (Sum.elim Fc FP) a t := hFc.sum hFP
  have hcrit₀ : criticalSet ((cylinder M₁).sum P) (Sum.elim Fc FP) = {Sum.inr pP} := by
    rw [criticalSet_sum hFc hFP, hFc0, hcrit, Set.image_empty, Set.empty_union,
      Set.image_singleton]
    rfl
  obtain ⟨XE, hXE, hch⟩ := hF₀.exists_isGradientLike
  obtain ⟨χE₀, rE, e₁, e₂, hχE₀⟩ := hch (Sum.inr pP) (by rw [hcrit₀]; rfl)
  obtain ⟨h1, h2⟩ := hχE₀.isLocalMin_iff
  obtain ⟨he₁, he₂⟩ := htype e₁ e₂ hχE₀.sign₁ hχE₀.sign₂ hχE₀.le
    (h1.symm.trans (isLocalMin_sumElim_inr_iff Fc FP pP)).symm
    (h2.symm.trans (isLocalMax_sumElim_inr_iff Fc FP pP)).symm
  subst he₁ he₂
  have hr' : 0 < min r rE := lt_min hW.isMorseChart.pos hχE₀.pos
  obtain ⟨χ', hχ', -, -, hχ'symm⟩ := hW.isMorseChart.exists_restrict hr' (min_le_left _ _)
  obtain ⟨χE, hχE, -, -, -⟩ := hχE₀.exists_restrict hr' (min_le_right _ _)
  have hW' : IsElementary W f X χ' p a b (min r rE) e₁ e₂ t :=
    ⟨hW.isMorseOn, hW.isGradientLike, hχ', hW.mem_criticalSet, hW.lt, hW.le, hW.eq_of_le⟩
  have hE₀ : IsElementary ((cylinder M₁).sum P) (Sum.elim Fc FP) XE χE (Sum.inr pP) a t
      (min r rE) e₁ e₂ t :=
    ⟨hF₀, hXE, hχE, by rw [hcrit₀]; rfl, by show FP pP < t; rw [hcP]; exact hct, le_rfl,
      fun x hx _ => by rw [hcrit₀] at hx; exact hx⟩
  obtain ⟨η, hη, hηη₀, haη, hηt, hηr⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ a < f p - η ∧ f p + η < t ∧
      η ≤ min r rE ^ 2 / 5 := by
    refine ⟨min η₀ (min ((f p - a) / 2) (min ((t - f p) / 2) (min r rE ^ 2 / 5))), ?_,
      min_le_left _ _, ?_, ?_, ?_⟩
    · refine lt_min hη₀ (lt_min (by linarith) (lt_min (by linarith) (by positivity)))
    · have h : min η₀ (min ((f p - a) / 2) (min ((t - f p) / 2) (min r rE ^ 2 / 5))) ≤
          (f p - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · have h : min η₀ (min ((f p - a) / 2) (min ((t - f p) / 2) (min r rE ^ 2 / 5))) ≤
          (t - f p) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hH : ∀ ζ : ℝ, ζ ≤ 2 * η → ∀ z : ℂ, |e₁ * z.re ^ 2 + e₂ * z.im ^ 2| ≤ η →
      |z.re * z.im| ≤ ζ → ‖z‖ < min r rE := fun ζ hζ z hz hz' =>
    norm_lt_of_abs_le hχE₀.sign₁ hχE₀.sign₂ hr' hη hηr hζ hz hz'
  have hc : Sum.elim Fc FP (Sum.inr pP) = f p := hcP
  by_cases hneg : e₁ = -1
  · obtain ⟨g, θ, hg, hgθ, hAo, hθs, hθi, hθl⟩ := hE₀.exists_attachingMap hW' hneg hc hη
      (show (0 : ℝ) < 2 * η by positivity) haη (hH (2 * η) le_rfl) (fun _ => by linarith)
    obtain ⟨ψ₀, hψ₀, A₁, A₂, hA, hc₁, hc₂, hcomp⟩ :=
      hcase hneg Fc XE χE χ' (min r rE) η g θ hFc hE₀ hW' hχ'symm hη hηη₀ (hH (2 * η) le_rfl)
        hg hgθ
    have hKsub : {q : ℂ | e₁ * q.re ^ 2 + e₂ * q.im ^ 2 = -η ∧ |q.re * q.im| ≤ η} ⊆
        bottomEdge e₁ e₂ η (2 * η) := fun q hq => ⟨hq.1, lt_of_le_of_lt hq.2 (by linarith)⟩
    have hK : IsCompact
        (g '' {q : ℂ | e₁ * q.re ^ 2 + e₂ * q.im ^ 2 = -η ∧ |q.re * q.im| ≤ η}) :=
      (isCompact_bottomEdge_le hχE₀.sign₁ hχE₀.sign₂).image_of_continuousOn (hg.mono hKsub)
    have hKA : g '' {q : ℂ | e₁ * q.re ^ 2 + e₂ * q.im ^ 2 = -η ∧ |q.re * q.im| ≤ η} ⊆
        A₁ ∪ A₂ := hA ▸ image_mono hKsub
    obtain ⟨φ, hφ, hφK⟩ := ClosedOrientedManifold.exists_diffeomorph_eqOn ψ₀ hψ₀ (hA ▸ hAo)
      hc₁ hc₂ (hA ▸ hθs) (hA ▸ hθi) (hA ▸ hθl) hcomp hK hKA
    refine ⟨M₁.sum L₀, ((cylinder M₁).sum P).relabelIn φ hφ, Sum.elim Fc FP, XE, χE,
      Sum.inr pP, χ', min r rE, η, η, IsElementaryModel.intro hP φ hφ pP,
      hE₀.relabelIn φ hφ, hW', hcP, hη, hη, haη, hηt, hH η (by linarith),
      fun _ => by linarith, ?_⟩
    intro y z hz hFz hflow
    have hzs : χE.symm (χE z) = z := χE.left_inv hz.1
    have hform : e₁ * (χE z).re ^ 2 + e₂ * (χE z).im ^ 2 = -η := by
      have h := hχE.apply_symm (χE z) (χE.map_source hz.1)
      rw [hzs, hFz] at h
      linarith
    have hq : χE z ∈ bottomEdge e₁ e₂ η (2 * η) :=
      ⟨hform, lt_of_lt_of_le hz.2.2 (by linarith)⟩
    obtain ⟨hWf, hEf⟩ := hgθ (χE z) hq
    rw [hzs] at hEf
    have hEf' : FlowsTo ((cylinder M₁).sum P) (Sum.elim Fc FP) XE (FP pP - η - a)
        (((cylinder M₁).sum P).inCollar (halfLineMk 0, φ y)) z := hflow
    have hfoot := ((cylinder M₁).sum P).injective_inCollar (hEf'.unique_left hF₀ hXE hEf)
    have hφy : φ y = θ (g (χE z)) := (Prod.ext_iff.1 hfoot).2
    have hmemK : g (χE z) ∈
        g '' {q : ℂ | e₁ * q.re ^ 2 + e₂ * q.im ^ 2 = -η ∧ |q.re * q.im| ≤ η} :=
      mem_image_of_mem g ⟨hform, hz.2.2.le⟩
    have hy : y = g (χE z) := φ.injective (hφy.trans (hφK _ hmemK).symm)
    rw [hy]
    exact hWf
  · have h1 : e₁ = 1 := hχE₀.sign₁.resolve_right hneg
    have h2 : e₂ = 1 := by
      rcases hχE₀.sign₂ with h | h
      · exact h
      · have := hχE₀.le
        rw [h1, h] at this
        norm_num at this
    obtain ⟨φ, hφ⟩ := hmin h1
    refine ⟨M₁.sum L₀, ((cylinder M₁).sum P).relabelIn φ hφ, Sum.elim Fc FP, XE, χE,
      Sum.inr pP, χ', min r rE, η, η, IsElementaryModel.intro hP φ hφ pP,
      hE₀.relabelIn φ hφ, hW', hcP, hη, hη, haη, hηt, hH η (by linarith),
      fun _ => by linarith, ?_⟩
    intro y z hz hFz hflow
    exfalso
    have hzs : χE.symm (χE z) = z := χE.left_inv hz.1
    have h := hχE.apply_symm (χE z) (χE.map_source hz.1)
    rw [hzs, hFz, h1, h2] at h
    nlinarith [sq_nonneg (χE z).re, sq_nonneg (χE z).im]

/-- The reference foot of a half-axis.  At a critical point whose first sign is `-1`, the points
`χ.symm (s √η)` of one half of the first axis of the chart, for `0 < η ≤ η₀`, all lie on one
flow line from the incoming end: there is a point `y` of the incoming end from which each of
them is reached, in the time `f p - η - a`. -/
theorem IsElementary.exists_foot_axis {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a b r ε₂ t η₀ s : ℝ} (hW : IsElementary W f X χ p a b r (-1) ε₂ t)
    (hη₀ : 0 < η₀) (hr : η₀ < r ^ 2) (hs : s = 1 ∨ s = -1) :
    ∃ y : M.carrier, ∀ η : ℝ, 0 < η → η ≤ η₀ →
      FlowsTo W f X (f p - η - a) (W.inCollar (halfLineMk 0, y))
        (χ.symm ((s * Real.sqrt η : ℝ) : ℂ)) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hmem : ((s * Real.sqrt η₀ : ℝ) : ℂ) ∈ χ.target := by
    rw [hW.isMorseChart.target_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    refine abs_lt_of_sq_lt_sq ?_ hW.isMorseChart.pos.le
    rw [mul_pow, hs2, one_mul, Real.sq_sqrt hη₀.le]
    exact hr
  have hval : f (χ.symm ((s * Real.sqrt η₀ : ℝ) : ℂ)) = f p - η₀ := by
    rw [hW.isMorseChart.apply_symm _ hmem, Complex.ofReal_re, Complex.ofReal_im, mul_pow, hs2,
      Real.sq_sqrt hη₀.le]
    ring
  have hcrit : ∀ x ∈ criticalSet W f, f p ≤ f x := by
    intro x hx
    by_cases hxt : f x ≤ t
    · rw [hW.eq_of_le x hx hxt]
    · exact hW.lt.le.trans (not_le.1 hxt).le
  have hx₀ : χ.symm ((s * Real.sqrt η₀ : ℝ) : ℂ) ∉ criticalSet W f := by
    intro hx
    have := hcrit _ hx
    rw [hval] at this
    linarith
  have hU : IsOpen {x : W.carrier | f p - η₀ / 2 < f x} :=
    isOpen_lt continuous_const hW.isMorseOn.contMDiff.continuous
  have hcU : criticalSet W f ⊆ {x : W.carrier | f p - η₀ / 2 < f x} := fun x hx => by
    have := hcrit x hx
    show f p - η₀ / 2 < f x
    linarith
  rcases hW.isGradientLike.exists_flowsTo_of_isOpen hW.isMorseOn hU hcU hx₀ with
    ⟨y, hy⟩ | ⟨τ, x₁, hx₁, hflow⟩
  · refine ⟨y, fun η hη hle => ?_⟩
    have h := hy.trans (hW.isMorseChart.flowsTo_axis hη hle hr hs)
    have hτ : f (χ.symm ((s * Real.sqrt η₀ : ℝ) : ℂ)) - a + (η₀ - η) = f p - η - a := by
      rw [hval]
      ring
    rwa [hτ] at h
  · exfalso
    have h1 := hflow.apply_eq hW.isGradientLike
    have h2 : 0 ≤ τ := hflow.1
    have h3 : f p - η₀ / 2 < f x₁ := hx₁
    rw [hval] at h1
    linarith

/-- The feet of an arc of the bottom edge lie on one circle.  In the situation of the model
step, let `S` be a preconnected set of points of the chart which contains the point `s √η` of the
first axis, and let `g` be continuous on `S`, with `g (s √η)` the foot of the flow line through
that point of the axis.  Then `g` maps `S` into the component of the incoming end which contains
the reference foot `y` of the half-axis. -/
theorem IsElementary.image_subset_connectedComponent {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ χ' : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a b r ε₂ t r' η s : ℝ} (hW : IsElementary W f X χ p a b r (-1) ε₂ t)
    (hs : s = 1 ∨ s = -1) (hη : 0 < η)
    (hsymm : ∀ q ∈ Metric.ball (0 : ℂ) r', χ'.symm q = χ.symm q)
    (hH : ∀ z : ℂ, |(-1 : ℝ) * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ 2 * η → ‖z‖ < r')
    {y : M.carrier} (hy : FlowsTo W f X (f p - η - a) (W.inCollar (halfLineMk 0, y))
      (χ.symm ((s * Real.sqrt η : ℝ) : ℂ)))
    {g : ℂ → M.carrier} {S : Set ℂ} (hS : IsPreconnected S)
    (hmem : ((s * Real.sqrt η : ℝ) : ℂ) ∈ S) (hg : ContinuousOn g S)
    (hgf : FlowsTo W f X (f p - η - a)
      (W.inCollar (halfLineMk 0, g ((s * Real.sqrt η : ℝ) : ℂ)))
      (χ'.symm ((s * Real.sqrt η : ℝ) : ℂ))) :
    g '' S ⊆ connectedComponent y := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hball : ((s * Real.sqrt η : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r' := by
    rw [mem_ball_zero_iff]
    refine hH _ ?_ ?_
    · rw [Complex.ofReal_re, Complex.ofReal_im, mul_pow, hs2, Real.sq_sqrt hη.le]
      norm_num
      rw [abs_of_pos hη]
    · rw [Complex.ofReal_im, mul_zero, abs_zero]
      positivity
  rw [hsymm _ hball] at hgf
  have hfoot := W.injective_inCollar (hgf.unique_left hW.isMorseOn hW.isGradientLike hy)
  have hgy : g ((s * Real.sqrt η : ℝ) : ℂ) = y := (Prod.ext_iff.1 hfoot).2
  exact (hS.image g hg).subset_connectedComponent (hgy ▸ mem_image_of_mem g hmem)

/-- Two points of the image of a connected space under a continuous map lie in one connected
component. -/
theorem mem_connectedComponent_of_continuous {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [PreconnectedSpace α] {u : α → β} (hu : Continuous u) (x x' : α) :
    u x ∈ connectedComponent (u x') :=
  (isPreconnected_range hu).subset_connectedComponent (mem_range_self x') (mem_range_self x)

/-- The model step at a minimum: the model is the disjoint union of a cylinder and a disc. -/
theorem IsElementary.hasModel_of_min {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a b r ε₁ ε₂ t : ℝ} (hW : IsElementary W f X χ p a b r ε₁ ε₂ t)
    (h₁ : ε₁ = 1) : HasModel W f X p a b ε₁ ε₂ t := by
  have hac : a < f p :=
    (hW.isMorseOn.mem_Ioo p
      (hW.isMorseOn.not_mem_boundary_of_mem_criticalSet hW.mem_criticalSet)).1
  obtain ⟨FP, pP, hFP, hcrit, hcP, hminP⟩ := exists_isMorseOn_disc hac hW.lt
  have h₂ : ε₂ = 1 := by
    rcases hW.isMorseChart.sign₂ with h | h
    · exact h
    · have hle := hW.isMorseChart.le
      rw [h₁, h] at hle
      norm_num at hle
  subst h₁ h₂
  refine hW.exists_model_of_piece (η₀ := 1) one_pos (M₁ := M) IsElementaryPiece.disc hFP hcrit hcP
    ?_ ?_ ?_
  · intro e₁ e₂ _ he₂ hle hmin _
    have he : e₁ = 1 := hmin.1 hminP
    refine ⟨he, ?_⟩
    rcases he₂ with h | h
    · exact h
    · rw [he, h] at hle
      norm_num at hle
  · intro _
    exact ⟨(ClosedOrientedManifold.sumEmpty M).symm,
      (Manifold.Orientation.preserves_sumEmpty _ _).diffeomorph_symm⟩
  · intro h
    norm_num at h

/-- The model step at a maximum: the model is the disjoint union of a cylinder and a cap, the
cap closing the circle of the incoming end which carries the feet of the flow lines arriving
near the critical point. -/
theorem IsElementary.hasModel_of_max {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a b r ε₁ ε₂ t : ℝ} (hW : IsElementary W f X χ p a b r ε₁ ε₂ t)
    (h₂ : ε₂ = -1) : HasModel W f X p a b ε₁ ε₂ t := by
  have h₁ : ε₁ = -1 := by
    rcases hW.isMorseChart.sign₁ with h | h
    · have hle := hW.isMorseChart.le
      rw [h, h₂] at hle
      norm_num at hle
    · exact h
  subst h₁ h₂
  have hac : a < f p :=
    (hW.isMorseOn.mem_Ioo p
      (hW.isMorseOn.not_mem_boundary_of_mem_criticalSet hW.mem_criticalSet)).1
  obtain ⟨FP, pP, hFP, hcrit, hcP, hmaxP⟩ := exists_isMorseOn_cap hac hW.lt
  have hη₀ : 0 < r ^ 2 / 2 := by
    have := hW.isMorseChart.pos
    positivity
  obtain ⟨y₁, hy₁⟩ := hW.exists_foot_axis hη₀ (by linarith) (Or.inl rfl)
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  let V : TopologicalSpace.Opens M.carrier := ⟨connectedComponent y₁, isOpen_connectedComponent⟩
  let U : TopologicalSpace.Opens M.carrier :=
    ⟨(connectedComponent y₁)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hU : IsClosed (U : Set M.carrier) := isOpen_connectedComponent.isClosed_compl
  have hV : IsClosed (V : Set M.carrier) := isClosed_connectedComponent
  have hUV : (V : Set M.carrier) = (U : Set M.carrier)ᶜ := (compl_compl _).symm
  have hc : ConnectedSpace V := Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨ψ₀, hψ₀, hψV⟩ := ClosedOrientedManifold.exists_diffeomorph_sum_circle M U V hU hV hUV hc
  refine hW.exists_model_of_piece hη₀ (M₁ := M.restrictOpens U hU) IsElementaryPiece.cap hFP hcrit hcP
    ?_ ?_ ?_
  · intro e₁ e₂ he₁ _ hle _ hmax
    have he : e₂ = -1 := hmax.1 hmaxP
    refine ⟨?_, he⟩
    rcases he₁ with h | h
    · rw [h, he] at hle
      norm_num at hle
    · exact h
  · intro h
    norm_num at h
  · intro _ Fc XE χE χ' r' η g θ hFc hE hW' hsymm hη hle hH hg hgθ
    have hpc : IsPreconnected (bottomEdge (-1) (-1) η (2 * η)) :=
      isPreconnected_bottomEdge_neg_neg hη (by linarith)
    have hq : ((1 * Real.sqrt η : ℝ) : ℂ) ∈ bottomEdge (-1) (-1) η (2 * η) := by
      refine ⟨?_, ?_⟩
      · rw [Complex.ofReal_re, Complex.ofReal_im, one_mul, Real.sq_sqrt hη.le]
        ring
      · rw [Complex.ofReal_im, mul_zero, abs_zero]
        positivity
    have hA : g '' bottomEdge (-1) (-1) η (2 * η) ⊆ connectedComponent y₁ :=
      hW.image_subset_connectedComponent (Or.inl rfl) hη hsymm hH (hy₁ η hη hle) hpc hq hg
        (hgθ _ hq).1
    refine ⟨ψ₀, hψ₀, g '' bottomEdge (-1) (-1) η (2 * η), ∅, (union_empty _).symm,
      hpc.image g hg, isPreconnected_empty, ?_⟩
    rintro y (⟨q, hq, rfl⟩ | hy)
    · have hqt : q ∈ χE.target := by
        rw [hE.isMorseChart.target_eq, mem_ball_zero_iff]
        exact hH q (by rw [hq.1, abs_neg, abs_of_pos hη]) hq.2.le
      obtain ⟨w, hw⟩ := hE.isMorseChart.exists_eq_inr_of_flowsTo hqt (hgθ q hq).2
      obtain ⟨w', hw'⟩ := hψV (g q) (hA (mem_image_of_mem g hq))
      rw [hw, hw']
      exact mem_connectedComponent_of_continuous continuous_inr w w'
    · exact absurd hy (notMem_empty y)

/-- The model step at a saddle whose two descending flow lines start on the same circle of the
incoming end: the model is the disjoint union of a cylinder and a reversed pair of pants. -/
theorem IsElementary.hasModel_of_saddle_of_mem {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a b r t η₀ : ℝ} (hW : IsElementary W f X χ p a b r (-1) 1 t)
    (hη₀ : 0 < η₀) {y₁ y₂ : M.carrier}
    (hy₁ : ∀ η : ℝ, 0 < η → η ≤ η₀ → FlowsTo W f X (f p - η - a)
      (W.inCollar (halfLineMk 0, y₁)) (χ.symm (((1 : ℝ) * Real.sqrt η : ℝ) : ℂ)))
    (hy₂ : ∀ η : ℝ, 0 < η → η ≤ η₀ → FlowsTo W f X (f p - η - a)
      (W.inCollar (halfLineMk 0, y₂)) (χ.symm (((-1 : ℝ) * Real.sqrt η : ℝ) : ℂ)))
    (hmem : y₂ ∈ connectedComponent y₁) : HasModel W f X p a b (-1) 1 t := by
  have hac : a < f p :=
    (hW.isMorseOn.mem_Ioo p
      (hW.isMorseOn.not_mem_boundary_of_mem_criticalSet hW.mem_criticalSet)).1
  obtain ⟨FP, pP, hFP, hcrit, hcP, hnmin, hnmax⟩ := exists_isMorseOn_copants hac hW.lt
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  let V : TopologicalSpace.Opens M.carrier := ⟨connectedComponent y₁, isOpen_connectedComponent⟩
  let U : TopologicalSpace.Opens M.carrier :=
    ⟨(connectedComponent y₁)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hU : IsClosed (U : Set M.carrier) := isOpen_connectedComponent.isClosed_compl
  have hV : IsClosed (V : Set M.carrier) := isClosed_connectedComponent
  have hUV : (V : Set M.carrier) = (U : Set M.carrier)ᶜ := (compl_compl _).symm
  have hc : ConnectedSpace V := Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨ψ₀, hψ₀, hψV⟩ := ClosedOrientedManifold.exists_diffeomorph_sum_circle M U V hU hV hUV hc
  refine hW.exists_model_of_piece hη₀ (M₁ := M.restrictOpens U hU) IsElementaryPiece.copants hFP hcrit
    hcP ?_ ?_ ?_
  · intro e₁ e₂ he₁ he₂ _ hmin hmax
    refine ⟨he₁.resolve_left fun h => hnmin (hmin.2 h), he₂.resolve_right fun h => hnmax (hmax.2 h)⟩
  · intro h
    norm_num at h
  · intro _ Fc XE χE χ' r' η g θ hFc hE hW' hsymm hη hle hH hg hgθ
    obtain ⟨hpc₁, hpc₂, hre⟩ := isPreconnected_bottomEdge_neg_one hη
      (show (0 : ℝ) < 2 * η by positivity)
    have hq : ∀ s' : ℝ, s' = 1 ∨ s' = -1 →
        ((s' * Real.sqrt η : ℝ) : ℂ) ∈ bottomEdge (-1) 1 η (2 * η) := by
      intro s' hs'
      have hs2 : s' ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
      refine ⟨?_, ?_⟩
      · rw [Complex.ofReal_re, Complex.ofReal_im, mul_pow, hs2, Real.sq_sqrt hη.le]
        ring
      · rw [Complex.ofReal_im, mul_zero, abs_zero]
        positivity
    have hsq : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
    have hA₁ : g '' (bottomEdge (-1) 1 η (2 * η) ∩ {q | 0 < q.re}) ⊆ connectedComponent y₁ :=
      hW.image_subset_connectedComponent (Or.inl rfl) hη hsymm hH (hy₁ η hη hle) hpc₁
        ⟨hq 1 (Or.inl rfl), by
          show 0 < (((1 : ℝ) * Real.sqrt η : ℝ) : ℂ).re
          rw [Complex.ofReal_re]
          linarith⟩
        (hg.mono inter_subset_left) (hgθ _ (hq 1 (Or.inl rfl))).1
    have hA₂ : g '' (bottomEdge (-1) 1 η (2 * η) ∩ {q | q.re < 0}) ⊆ connectedComponent y₁ := by
      rw [connectedComponent_eq hmem]
      exact hW.image_subset_connectedComponent (Or.inr rfl) hη hsymm hH (hy₂ η hη hle) hpc₂
        ⟨hq (-1) (Or.inr rfl), by
          show (((-1 : ℝ) * Real.sqrt η : ℝ) : ℂ).re < 0
          rw [Complex.ofReal_re]
          linarith⟩
        (hg.mono inter_subset_left) (hgθ _ (hq (-1) (Or.inr rfl))).1
    have hunion : g '' bottomEdge (-1) 1 η (2 * η) =
        g '' (bottomEdge (-1) 1 η (2 * η) ∩ {q | 0 < q.re}) ∪
          g '' (bottomEdge (-1) 1 η (2 * η) ∩ {q | q.re < 0}) := by
      rw [← image_union, ← inter_union_distrib_left]
      congr 1
      refine (inter_eq_left.2 fun q hq => ?_).symm
      rcases lt_or_gt_of_ne (hre q hq) with h | h
      · exact Or.inr h
      · exact Or.inl h
    refine ⟨ψ₀, hψ₀, _, _, hunion, hpc₁.image g (hg.mono inter_subset_left),
      hpc₂.image g (hg.mono inter_subset_left), ?_⟩
    have key : ∀ q ∈ bottomEdge (-1) 1 η (2 * η), g q ∈ connectedComponent y₁ →
        θ (g q) ∈ connectedComponent (ψ₀ (g q)) := by
      intro q hq hgq
      have hqt : q ∈ χE.target := by
        rw [hE.isMorseChart.target_eq, mem_ball_zero_iff]
        exact hH q (by rw [hq.1, abs_neg, abs_of_pos hη]) hq.2.le
      obtain ⟨w, hw⟩ := hE.isMorseChart.exists_eq_inr_of_flowsTo hqt (hgθ q hq).2
      obtain ⟨w', hw'⟩ := hψV (g q) hgq
      rw [hw, hw']
      exact mem_connectedComponent_of_continuous continuous_inr w w'
    rintro y (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact key q hq.1 (hA₁ (mem_image_of_mem g hq))
    · exact key q hq.1 (hA₂ (mem_image_of_mem g hq))

/-- The model step at a saddle whose two descending flow lines start on different circles of
the incoming end: the model is the disjoint union of a cylinder and a pair of pants. -/
theorem IsElementary.hasModel_of_saddle_of_notMem {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a b r t η₀ : ℝ} (hW : IsElementary W f X χ p a b r (-1) 1 t)
    (hη₀ : 0 < η₀) {y₁ y₂ : M.carrier}
    (hy₁ : ∀ η : ℝ, 0 < η → η ≤ η₀ → FlowsTo W f X (f p - η - a)
      (W.inCollar (halfLineMk 0, y₁)) (χ.symm (((1 : ℝ) * Real.sqrt η : ℝ) : ℂ)))
    (hy₂ : ∀ η : ℝ, 0 < η → η ≤ η₀ → FlowsTo W f X (f p - η - a)
      (W.inCollar (halfLineMk 0, y₂)) (χ.symm (((-1 : ℝ) * Real.sqrt η : ℝ) : ℂ)))
    (hmem : y₂ ∉ connectedComponent y₁) : HasModel W f X p a b (-1) 1 t := by
  have hac : a < f p :=
    (hW.isMorseOn.mem_Ioo p
      (hW.isMorseOn.not_mem_boundary_of_mem_criticalSet hW.mem_criticalSet)).1
  obtain ⟨FP, pP, σ, hFP, hcrit, hcP, hnmin, hnmax, hσ, hσ0, hσl, hσr, hσp⟩ :=
    exists_isMorseOn_pants hac hW.lt
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have : ConnectedSpace Circle := connectedSpace_circle
  let V₁ : TopologicalSpace.Opens M.carrier := ⟨connectedComponent y₁, isOpen_connectedComponent⟩
  let V₂ : TopologicalSpace.Opens M.carrier := ⟨connectedComponent y₂, isOpen_connectedComponent⟩
  let U : TopologicalSpace.Opens M.carrier := ⟨(connectedComponent y₁ ∪ connectedComponent y₂)ᶜ,
    (isClosed_connectedComponent.union isClosed_connectedComponent).isOpen_compl⟩
  have hU : IsClosed (U : Set M.carrier) :=
    (isOpen_connectedComponent.union isOpen_connectedComponent).isClosed_compl
  have hV₁ : IsClosed (V₁ : Set M.carrier) := isClosed_connectedComponent
  have hV₂ : IsClosed (V₂ : Set M.carrier) := isClosed_connectedComponent
  have hUV : (U : Set M.carrier)ᶜ = (V₁ : Set M.carrier) ∪ (V₂ : Set M.carrier) := compl_compl _
  have hUV' : (U : Set M.carrier)ᶜ = (V₂ : Set M.carrier) ∪ (V₁ : Set M.carrier) :=
    hUV.trans (union_comm _ _)
  have hdisj : Disjoint (V₁ : Set M.carrier) (V₂ : Set M.carrier) :=
    connectedComponent_disjoint fun h => hmem (h ▸ mem_connectedComponent)
  have hc₁ : ConnectedSpace V₁ := Subtype.connectedSpace isConnected_connectedComponent
  have hc₂ : ConnectedSpace V₂ := Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨ψa, hψa, hψa₂, hψa₁⟩ := ClosedOrientedManifold.exists_diffeomorph_sum_circle_circle M
    U V₂ V₁ hU hV₂ hV₁ hUV' hdisj.symm hc₂ hc₁
  obtain ⟨ψb, hψb, hψb₁, hψb₂⟩ := ClosedOrientedManifold.exists_diffeomorph_sum_circle_circle M
    U V₁ V₂ hU hV₁ hV₂ hUV hdisj hc₁ hc₂
  refine hW.exists_model_of_piece hη₀ (M₁ := M.restrictOpens U hU) IsElementaryPiece.pants hFP hcrit hcP
    ?_ ?_ ?_
  · intro e₁ e₂ he₁ he₂ _ hmin hmax
    refine ⟨he₁.resolve_left fun h => hnmin (hmin.2 h), he₂.resolve_right fun h => hnmax (hmax.2 h)⟩
  · intro h
    norm_num at h
  · intro _ Fc XE χE χ' r' η g θ hFc hE hW' hsymm hη hle hH hg hgθ
    obtain ⟨s, hs, hfeet⟩ := IsMorseChart.exists_feet_pants hFc hFP hcP hσ hσ0 hσl hσr hσp
      hE.isGradientLike hE.isMorseChart hη (show (0 : ℝ) < 2 * η by positivity) hH
    obtain ⟨hpc₁, hpc₂, hre⟩ := isPreconnected_bottomEdge_neg_one hη
      (show (0 : ℝ) < 2 * η by positivity)
    have hq : ∀ s' : ℝ, s' = 1 ∨ s' = -1 →
        ((s' * Real.sqrt η : ℝ) : ℂ) ∈ bottomEdge (-1) 1 η (2 * η) := by
      intro s' hs'
      have hs2 : s' ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
      refine ⟨?_, ?_⟩
      · rw [Complex.ofReal_re, Complex.ofReal_im, mul_pow, hs2, Real.sq_sqrt hη.le]
        ring
      · rw [Complex.ofReal_im, mul_zero, abs_zero]
        positivity
    have hsq : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
    have hA₁ : g '' (bottomEdge (-1) 1 η (2 * η) ∩ {q | 0 < q.re}) ⊆ connectedComponent y₁ :=
      hW.image_subset_connectedComponent (Or.inl rfl) hη hsymm hH (hy₁ η hη hle) hpc₁
        ⟨hq 1 (Or.inl rfl), by
          show 0 < (((1 : ℝ) * Real.sqrt η : ℝ) : ℂ).re
          rw [Complex.ofReal_re]
          linarith⟩
        (hg.mono inter_subset_left) (hgθ _ (hq 1 (Or.inl rfl))).1
    have hA₂ : g '' (bottomEdge (-1) 1 η (2 * η) ∩ {q | q.re < 0}) ⊆ connectedComponent y₂ :=
      hW.image_subset_connectedComponent (Or.inr rfl) hη hsymm hH (hy₂ η hη hle) hpc₂
        ⟨hq (-1) (Or.inr rfl), by
          show (((-1 : ℝ) * Real.sqrt η : ℝ) : ℂ).re < 0
          rw [Complex.ofReal_re]
          linarith⟩
        (hg.mono inter_subset_left) (hgθ _ (hq (-1) (Or.inr rfl))).1
    have hunion : g '' bottomEdge (-1) 1 η (2 * η) =
        g '' (bottomEdge (-1) 1 η (2 * η) ∩ {q | 0 < q.re}) ∪
          g '' (bottomEdge (-1) 1 η (2 * η) ∩ {q | q.re < 0}) := by
      rw [← image_union, ← inter_union_distrib_left]
      congr 1
      refine (inter_eq_left.2 fun q hq => ?_).symm
      rcases lt_or_gt_of_ne (hre q hq) with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hflow : ∀ q ∈ bottomEdge (-1) 1 η (2 * η),
        FlowsTo ((cylinder (M.restrictOpens U hU)).sum pants) (Sum.elim Fc FP) XE
          (f p - η - a) (((cylinder (M.restrictOpens U hU)).sum pants).inCollar
            (halfLineMk 0, θ (g q))) (χE.symm q) := fun q hq => hcP ▸ (hgθ q hq).2
    have hinr : Continuous fun w : Circle =>
        (Sum.inr (Sum.inr w) : ((M.restrictOpens U hU).sum (circle.sum circle)).carrier) :=
      continuous_inr.comp continuous_inr
    have hinl : Continuous fun w : Circle =>
        (Sum.inr (Sum.inl w) : ((M.restrictOpens U hU).sum (circle.sum circle)).carrier) :=
      continuous_inr.comp continuous_inl
    rcases hs with rfl | rfl
    · refine ⟨ψa, hψa, _, _, hunion, hpc₁.image g (hg.mono inter_subset_left),
        hpc₂.image g (hg.mono inter_subset_left), ?_⟩
      rintro y (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · obtain ⟨w, hw⟩ := (hfeet q _ hq.1 (hflow q hq.1)).1 (by
          have : 0 < q.re := hq.2
          linarith)
        obtain ⟨w', hw'⟩ := hψa₁ (g q) (hA₁ (mem_image_of_mem g hq))
        rw [hw, hw']
        exact mem_connectedComponent_of_continuous hinr w w'
      · obtain ⟨w, hw⟩ := (hfeet q _ hq.1 (hflow q hq.1)).2 (by
          have : q.re < 0 := hq.2
          linarith)
        obtain ⟨w', hw'⟩ := hψa₂ (g q) (hA₂ (mem_image_of_mem g hq))
        rw [hw, hw']
        exact mem_connectedComponent_of_continuous hinl w w'
    · refine ⟨ψb, hψb, _, _, hunion, hpc₁.image g (hg.mono inter_subset_left),
        hpc₂.image g (hg.mono inter_subset_left), ?_⟩
      rintro y (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · obtain ⟨w, hw⟩ := (hfeet q _ hq.1 (hflow q hq.1)).2 (by
          have : 0 < q.re := hq.2
          linarith)
        obtain ⟨w', hw'⟩ := hψb₁ (g q) (hA₁ (mem_image_of_mem g hq))
        rw [hw, hw']
        exact mem_connectedComponent_of_continuous hinl w w'
      · obtain ⟨w, hw⟩ := (hfeet q _ hq.1 (hflow q hq.1)).1 (by
          have : q.re < 0 := hq.2
          linarith)
        obtain ⟨w', hw'⟩ := hψb₂ (g q) (hA₂ (mem_image_of_mem g hq))
        rw [hw, hw']
        exact mem_connectedComponent_of_continuous hinr w w'

/-- The model of the lowest critical point.  Let `p` be the only critical point of the adapted
Morse function `f` on the bordism `W` at or below the level `t`.  Then the part of `W` below `t`
has a model: an elementary bordism `E` from the incoming end of `W`, the disjoint union of a
cylinder and a disc, a cap, a pair of pants or a reversed pair of pants according to the type of
`p`, with an elementary Morse datum with the same range up to `t`, critical value, chart radius
and signs, and a slab of the Morse charts, such that the flow lines from the incoming end to
the bottom edge of the slab match. -/
theorem IsElementary.hasModel {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a b r ε₁ ε₂ t : ℝ} (hW : IsElementary W f X χ p a b r ε₁ ε₂ t) :
    HasModel W f X p a b ε₁ ε₂ t := by
  rcases hW.isMorseChart.sign₁ with h₁ | h₁
  · exact hW.hasModel_of_min h₁
  rcases hW.isMorseChart.sign₂ with h₂ | h₂
  · subst h₁ h₂
    have hη₀ : 0 < r ^ 2 / 2 := by
      have := hW.isMorseChart.pos
      positivity
    obtain ⟨y₁, hy₁⟩ := hW.exists_foot_axis hη₀ (by linarith) (Or.inl rfl)
    obtain ⟨y₂, hy₂⟩ := hW.exists_foot_axis hη₀ (by linarith) (Or.inr rfl)
    by_cases hmem : y₂ ∈ connectedComponent y₁
    · exact hW.hasModel_of_saddle_of_mem hη₀ hy₁ hy₂ hmem
    · exact hW.hasModel_of_saddle_of_notMem hη₀ hy₁ hy₂ hmem
  · exact hW.hasModel_of_max h₂

/-- The model of the lowest critical point, as a generated bordism.  Let `p` be the only
critical point of the adapted Morse function `f` on the bordism `W` at or below the level `t`.
Then there is a generated bordism `E` from the incoming end of `W`, with an elementary Morse
datum with the same range up to `t`, critical value, chart radius and signs, and a slab of the
Morse charts, such that the flow lines from the incoming end to the bottom edge of the slab
match: if the point of the incoming end `y` flows in `E` to a point of the bottom edge, then it
flows in `W` to the point with the same chart coordinate. -/
theorem IsElementary.exists_model {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a b r ε₁ ε₂ t : ℝ} (hW : IsElementary W f X χ p a b r ε₁ ε₂ t) :
    ∃ (L : ClosedOrientedManifold 1) (E : BordismB M L) (F : E.carrier → ℝ)
      (XE : (x : E.carrier) → TangentSpace (𝓡∂ 2) x) (χE : OpenPartialHomeomorph E.carrier ℂ)
      (pE : E.carrier) (χ' : OpenPartialHomeomorph W.carrier ℂ) (r' η ζ : ℝ),
      Generated E ∧ IsElementary E F XE χE pE a t r' ε₁ ε₂ t ∧
      IsElementary W f X χ' p a b r' ε₁ ε₂ t ∧ F pE = f p ∧ 0 < η ∧ 0 < ζ ∧ a < f p - η ∧
      f p + η < t ∧
      (∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r') ∧
      (ε₁ = ε₂ → η < 2 * ζ) ∧
      ∀ (y : M.carrier) (z : E.carrier), z ∈ chartSlab F χE pE η ζ → F z = F pE - η →
        FlowsTo E F XE (F pE - η - a) (E.inCollar (halfLineMk 0, y)) z →
        FlowsTo W f X (f p - η - a) (W.inCollar (halfLineMk 0, y)) (χ'.symm (χE z)) := by
  obtain ⟨L, E, F, XE, χE, pE, χ', r', η, ζ, hE, h⟩ := hW.hasModel
  exact ⟨L, E, F, XE, χE, pE, χ', r', η, ζ, hE.generated, h⟩

end BordismB
