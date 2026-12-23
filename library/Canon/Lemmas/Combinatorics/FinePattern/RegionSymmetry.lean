/-
Symmetries, colours and corners of a pattern with a region added.
-/
import Canon.Lemmas.Combinatorics.FinePattern.RegionPattern

/-!
# Symmetries of a pattern with a region added

A group acting on the old faces and on the region, compatibly on the boundary, acts on the new
pattern when the chosen ideal vertices are invariant. New faces have trivial stabilisers, and
colours of the old faces and of the region colour the new pattern.

## Main definitions and results

* `FinePattern.Region.patternHom`, `FinePattern.Region.patternHom_inr_ne`.
* `FinePattern.Region.patternColour`, `FinePattern.Region.patternColour_ne`,
  `FinePattern.Region.patternColour_invariant`.
* `FinePattern.Region.pattern_triangle`.
-/

universe u v w z c

namespace FinePattern

namespace Region

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {π : Type z} [Group π] {ι : Type} (R : Region.{u, w, z} π ι)
  {T : Type v} {G : SimpleGraph T} {v : R.Pos → T} {E : Set (Sym2 R.Face)}

/-- The action on the new faces. -/
def faceHom : π →* (R.fineRegion.graph ≃g R.fineRegion.graph) :=
  fineHom R.fineRegion.act R.fineRegion.act_mem

variable (φT : π →* (G ≃g G)) (hv : ∀ g y, v (R.actPos g y) = φT g (v y))
  (hE : ∀ g : π, ∀ e ∈ E, e.map (R.faceHom g) ∈ E)

/-- The action on the new faces with the ideal vertices chosen. -/
def keptHom : π →*
    (R.fineRegion.graph.deleteEdges E ≃g R.fineRegion.graph.deleteEdges E) where
  toFun g :=
    { toEquiv := (R.faceHom g).toEquiv
      map_rel_iff' := fun {p q} => by
        simp only [SimpleGraph.deleteEdges_adj]
        refine and_congr (R.faceHom g).map_rel_iff (not_congr ⟨fun h => ?_, fun h => ?_⟩)
        · have h' := hE g⁻¹ _ h
          simpa [map_inv, RelIso.inv_apply_self] using h'
        · simpa using hE g _ h }
  map_one' := RelIso.ext fun p => by simp
  map_mul' g h := RelIso.ext fun p => by simp

include hv hE in
/-- The action on a pattern with a region added. -/
def patternHom : π →* (R.pattern G v E ≃g R.pattern G v E) :=
  attachHom φT (R.keptHom hE) R.fineRegion.actDouble
    (fun g x => R.subdivide.subdivide.subdivide.actPos_next g x)
    (fun g x => R.subdivide.subdivide.subdivide.bd_actPos g x)
    (fun g x => by
      obtain ⟨⟨⟨y, _ | _⟩, c⟩, d⟩ := x
      · exact hv g y
      · exact (congrArg v (R.actPos_next g y).symm).trans (hv g (R.next y)))

/-- No symmetry but `1` fixes a new face. -/
theorem patternHom_inr_ne {g : π} (hg : g ≠ 1) (p : R.Face) :
    R.patternHom φT hv hE g (.inr p) ≠ .inr p := fun e => hg <|
  fineHom_free R.fineRegion.act R.fineRegion.act_mem R.eq_one_of_sq R.fineRegion.free g p (Sum.inr_injective e)

variable {C : Type c} (κ : T → C)

/-- The colour of a face of the pattern with a region added. -/
def patternColour : T ⊕ R.Face → C ⊕ Node R.fineRegion.Colour :=
  Sum.map κ (fineColour R.fineRegion.colour)

/-- Adjacent faces have different colours. -/
theorem patternColour_ne (hκ : ∀ s t, G.Adj s t → κ s ≠ κ t) {a d : T ⊕ R.Face}
    (h : (R.pattern G v E).Adj a d) : R.patternColour κ a ≠ R.patternColour κ d := by
  rcases a with s | p <;> rcases d with t | q <;>
    simp only [patternColour, Sum.map_inl, Sum.map_inr, ne_eq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, not_false_eq_true]
  · exact hκ s t h
  · exact fineColour_ne R.fineRegion.colour R.fineRegion.colour_injOn
      (SimpleGraph.deleteEdges_le E h)

/-- Colours are invariant. -/
theorem patternColour_invariant (hinv : ∀ g t, κ (φT g t) = κ t) (g : π) (a : T ⊕ R.Face) :
    R.patternColour κ (R.patternHom φT hv hE g a) = R.patternColour κ a := by
  rcases a with s | p
  · exact congrArg Sum.inl (hinv g s)
  · exact congrArg Sum.inr (fineColour_invariant R.fineRegion.colour R.fineRegion.act
      R.fineRegion.act_mem R.fineRegion.colour_act g p)

/-- A triangle of the new pattern is old, a small triangle of the region, or a corner on its
boundary: one new face with two labels at a change, or two consecutive new faces with the label
between them. -/
theorem pattern_triangle {Γ : SimpleGraph T}
    (hl : ∀ y, v y = v (R.next y) ∨ Γ.Adj (v y) (v (R.next y))) {a e d : T ⊕ R.Face}
    (h₁ : (R.pattern G v E).Adj a e) (h₂ : (R.pattern G v E).Adj e d)
    (h₃ : (R.pattern G v E).Adj a d) :
    (∃ s t r, ({a, e, d} : Set (T ⊕ R.Face)) = {.inl s, .inl t, .inl r}) ∨
      (∃ p q r, ({a, e, d} : Set (T ⊕ R.Face)) = {.inr p, .inr q, .inr r} ∧
        IsSmallTriangle p.1 q.1 r.1) ∨
      (∃ x, ({a, e, d} : Set (T ⊕ R.Face)) =
        {.inr (R.faceBoundary (doublePerm R.fineRegion.next x)), .inl (R.faceLabel v x),
          .inl (R.faceLabel v (doublePerm R.fineRegion.next x))}) ∨
      ∃ x, ({a, e, d} : Set (T ⊕ R.Face)) =
        {.inr (R.faceBoundary x), .inr (R.faceBoundary (doublePerm R.fineRegion.next x)),
          .inl (R.faceLabel v x)} := by
  have hH := R.subdivide.isConvexBoundary_subdivide.toIsInducedBoundary
  have hL := R.isLabelling_faceLabel hl
  have hle : R.fineRegion.graph.deleteEdges E ≤ R.fineRegion.graph :=
    SimpleGraph.deleteEdges_le E
  have corner : ∀ {p : R.Face} {s t : T}, s ≠ t →
      Touches R.faceBoundary (doublePerm R.fineRegion.next) (R.faceLabel v) p s →
      Touches R.faceBoundary (doublePerm R.fineRegion.next) (R.faceLabel v) p t →
      ∃ x, ({.inr p, .inl s, .inl t} : Set (T ⊕ R.Face)) =
        {.inr (R.faceBoundary (doublePerm R.fineRegion.next x)), .inl (R.faceLabel v x),
          .inl (R.faceLabel v (doublePerm R.fineRegion.next x))} := fun hst hs ht => by
    obtain ⟨x, hx, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := attach_corner hH hst hs ht <;> subst hx
    · exact ⟨x, rfl⟩
    · exact ⟨x, congrArg (insert _) (Set.pair_comm _ _)⟩
  have junction : ∀ {p q : R.Face} {t : T}, (R.fineRegion.graph.deleteEdges E).Adj p q →
      Touches R.faceBoundary (doublePerm R.fineRegion.next) (R.faceLabel v) p t →
      Touches R.faceBoundary (doublePerm R.fineRegion.next) (R.faceLabel v) q t →
      ∃ x, ({.inr p, .inr q, .inl t} : Set (T ⊕ R.Face)) =
        {.inr (R.faceBoundary x), .inr (R.faceBoundary (doublePerm R.fineRegion.next x)),
          .inl (R.faceLabel v x)} := fun hpq hp hq => by
    obtain ⟨x, ⟨hx, hy⟩ | ⟨hx, hy⟩, rfl⟩ := attach_junction hH hL (hle hpq) hp hq <;> subst hx hy
    · exact ⟨x, rfl⟩
    · exact ⟨x, Set.insert_comm _ _ _⟩
  rcases a with a | a <;> rcases e with e | e <;> rcases d with d | d
  · exact .inl ⟨a, e, d, rfl⟩
  · obtain ⟨x, hx⟩ := corner (SimpleGraph.Adj.ne (G := G) h₁) h₃ h₂
    exact .inr (.inr (.inl ⟨x, by rw [← hx]; ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩))
  · obtain ⟨x, hx⟩ := corner (SimpleGraph.Adj.ne (G := G) h₃) h₁ h₂
    exact .inr (.inr (.inl ⟨x, by rw [← hx]; ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩))
  · obtain ⟨x, hx⟩ := junction h₂ h₁ h₃
    exact .inr (.inr (.inr ⟨x, by rw [← hx]; ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩))
  · obtain ⟨x, hx⟩ := corner (SimpleGraph.Adj.ne (G := G) h₂) h₁ h₃
    exact .inr (.inr (.inl ⟨x, hx⟩))
  · obtain ⟨x, hx⟩ := junction h₃ h₁ h₂
    exact .inr (.inr (.inr ⟨x, by rw [← hx]; ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩))
  · obtain ⟨x, hx⟩ := junction h₁ h₃ h₂
    exact .inr (.inr (.inr ⟨x, hx⟩))
  · exact .inr (.inl ⟨a, e, d, rfl, isSmallTriangle_of_adj (hle h₁) (hle h₂) (hle h₃)⟩)

end Region

end FinePattern
