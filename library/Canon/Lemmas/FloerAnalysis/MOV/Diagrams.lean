/-
Diagrams with one basepoint made from systems of circles, and joined diagrams from joined
systems.
-/
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.Manifold3.DiagramTransport

/-!
# Diagrams from systems

On the surface of a diagram with one basepoint two crossing systems off the basepoint make a
diagram.  If the lower systems of two such diagrams are joined by isotopies and handleslides off
the marked points, and the upper ones too, and every system is isotopic to one which crosses two
given ones and is admissible with both, then the two diagrams are joined by admissible moves:
along the chain only the isotopy classes of the circles that are not moved are kept.

## Main results

* `FloerAnalysis.MOV.ofSystems`.
* `FloerAnalysis.MOV.areJoined_of_isotopy`, `areJoined_of_upperSlide`, `areJoined_of_lowerSlide`.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff ComplexConjugate

namespace FloerAnalysis.MOV

open HeegaardFloer.CurveFamily

section Curves

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} {a b : Fin n → Circle → X}

/-- Crossing is symmetric. -/
theorem crosses_symm (h : Crosses a b) : Crosses b a := fun i j s t hst hz =>
  h j i t s hst.symm (by
    have : (conj (HeegaardFloer.velocity (a j) t) * HeegaardFloer.velocity (b i) s).im =
        -(conj (HeegaardFloer.velocity (b i) s) * HeegaardFloer.velocity (a j) t).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [this, hz, neg_zero])

/-- A set avoiding the circles stays off a system for a smaller set. -/
theorem IsSystem.mono {avoid avoid' : Set X} (h : IsSystem avoid a) (hs : avoid' ⊆ avoid) :
    IsSystem avoid' a :=
  ⟨h.isSmoothEmbedding, h.disjoint, fun i => (h.disjoint_avoid i).mono_right hs,
    h.isPreconnected_compl⟩

/-- A step avoiding a set avoids its subsets. -/
theorem IsSystemStep.mono {avoid avoid' : Set X} (h : IsSystemStep avoid a b)
    (hs : avoid' ⊆ avoid) : IsSystemStep avoid' a b := by
  refine ⟨h.1.mono hs, h.2.1.mono hs, h.2.2.imp ?_ ?_⟩
  · rintro ⟨F, hF, h0, h1, ht⟩
    exact ⟨F, hF, h0, h1, fun t hmem =>
      ⟨fun i => ⟨((ht t hmem).1 i).1, ((ht t hmem).1 i).2.mono_right hs⟩, (ht t hmem).2⟩⟩
  · rintro ⟨σ, i, j, hij, hσ, U, Q, hU, hQU, hQi, hQc, hQd, hQa, hQ⟩
    exact ⟨σ, i, j, hij, hσ, U, Q, hU, hQU, hQi, hQc, hQd, hQa.mono_right hs, hQ⟩

/-- Systems joined off a set are joined off its subsets. -/
theorem SystemsJoined.mono {avoid avoid' : Set X} (h : SystemsJoined avoid a b)
    (hs : avoid' ⊆ avoid) : SystemsJoined avoid' a b :=
  Relation.ReflTransGen.mono (fun _ _ hst => hst.mono hs) _ _ h

end Curves

variable {D : PointedDiagram} {avoid : Set D.Surface} {n : ℕ}
  {a b a' b' : Fin n → Circle → D.Surface}

/-- The diagram on the surface of `D`, with the basepoint of `D`, of two crossing systems. -/
def ofSystems (hk : D.k = 1) (hn : n = D.d) (hw : range D.w ⊆ avoid)
    (ha : IsSystem avoid a) (hb : IsSystem avoid b) (hx : Crosses a b) : PointedDiagram :=
  { D with
    d := n
    d_add_one := hn ▸ D.d_add_one
    d_pos := hn ▸ D.d_pos
    lower := a
    upper := b
    lower_isSmoothEmbedding := ha.isSmoothEmbedding
    upper_isSmoothEmbedding := hb.isSmoothEmbedding
    lower_disjoint := ha.disjoint
    upper_disjoint := hb.disjoint
    transverse := hx
    w_notMem := fun m => by
      simp only [mem_union, mem_iUnion, not_or, not_exists]
      exact ⟨fun i h => (ha.disjoint_avoid i).le_bot ⟨h, hw (mem_range_self m)⟩,
        fun i h => (hb.disjoint_avoid i).le_bot ⟨h, hw (mem_range_self m)⟩⟩
    lower_component := fun p hp => by
      have hs : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
      refine existsUnique_of_exists_of_unique ⟨⟨0, by omega⟩, ?_⟩ fun _ _ _ _ => hs.elim _ _
      refine ha.isPreconnected_compl.subset_connectedComponentIn hp subset_rfl ?_
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun i h => (ha.disjoint_avoid i).le_bot ⟨h, hw (mem_range_self _)⟩
    upper_component := fun p hp => by
      have hs : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
      refine existsUnique_of_exists_of_unique ⟨⟨0, by omega⟩, ?_⟩ fun _ _ _ _ => hs.elim _ _
      refine hb.isPreconnected_compl.subset_connectedComponentIn hp subset_rfl ?_
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun i h => (hb.disjoint_avoid i).le_bot ⟨h, hw (mem_range_self _)⟩ }

/-- The circles `a` and `b` form an admissible pair for the basepoint of `D`. -/
def IsAdmissiblePair (D : PointedDiagram) (a b : Fin n → Circle → D.Surface) : Prop :=
  Manifold3.IsAdmissibleDiagram univ a b (range D.w)

/-- Two crossing systems admissible as a pair. -/
structure IsGoodPair (D : PointedDiagram) (avoid : Set D.Surface)
    (a b : Fin n → Circle → D.Surface) : Prop where
  lower : IsSystem avoid a
  upper : IsSystem avoid b
  crosses : Crosses a b
  admissible : IsAdmissiblePair D a b

/-- The identity biholomorphism of the surfaces of two diagrams of systems. -/
def sameSurface (D : PointedDiagram) : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface :=
  Diffeomorph.refl 𝓘(ℂ) D.Surface ∞

variable {z : Set D.Surface} (hk : D.k = 1) (hn : n = D.d)

/-- The diagram of a good pair. -/
def IsGoodPair.diagram (h : IsGoodPair D (range D.w ∪ z) a b) : PointedDiagram :=
  ofSystems hk hn subset_union_left h.lower h.upper h.crosses

theorem IsGoodPair.isAdmissible (h : IsGoodPair D (range D.w ∪ z) a b) :
    (h.diagram hk hn).IsAdmissible :=
  h.admissible

/-- Good pairs whose families are isotopic give diagrams joined by an isotopy. -/
theorem areJoined_of_isotopy (h : IsGoodPair D (range D.w ∪ z) a b)
    (h' : IsGoodPair D (range D.w ∪ z) a' b')
    (ha : IsSmoothCircleIsotopy (range D.w ∪ z) a a')
    (hb : IsSmoothCircleIsotopy (range D.w ∪ z) b b') :
    (h.diagram hk hn).AreJoinedByAdmissibleMoves z (h'.diagram hk hn) z :=
  areJoined_of_isMove (h.isAdmissible hk hn) (h'.isAdmissible hk hn)
    (.inr (.inl ⟨sameSurface D, image_id _, image_id _, ha, hb⟩))

/-- A handleslide of the lower circles. -/
theorem areJoined_of_lowerSlide (h : IsGoodPair D (range D.w ∪ z) a b)
    (h' : IsGoodPair D (range D.w ∪ z) a' b)
    (ha : IsSmoothHandleslide (range D.w ∪ z) a a') :
    (h.diagram hk hn).AreJoinedByAdmissibleMoves z (h'.diagram hk hn) z :=
  areJoined_of_isMove (h.isAdmissible hk hn) (h'.isAdmissible hk hn)
    (.inr (.inr (.inl ⟨sameSurface D, image_id _, image_id _, .inr ⟨rfl, ha⟩⟩)))

/-- A handleslide of the upper circles. -/
theorem areJoined_of_upperSlide (h : IsGoodPair D (range D.w ∪ z) a b)
    (h' : IsGoodPair D (range D.w ∪ z) a b')
    (hb : IsSmoothHandleslide (range D.w ∪ z) b b') :
    (h.diagram hk hn).AreJoinedByAdmissibleMoves z (h'.diagram hk hn) z :=
  areJoined_of_isMove (h.isAdmissible hk hn) (h'.isAdmissible hk hn)
    (.inr (.inr (.inl ⟨sameSurface D, image_id _, image_id _, .inl ⟨rfl, hb⟩⟩)))

/-- Diagrams of joined systems are joined, given that every system can be isotoped to cross any
two given ones and to be admissible with them in both orders. -/
theorem areJoined_of_goodPairs
    (hwind : ∀ (a a' b : Fin n → Circle → D.Surface), IsSystem (range D.w ∪ z) a →
      IsSystem (range D.w ∪ z) a' → IsSystem (range D.w ∪ z) b →
      ∃ b', IsSystem (range D.w ∪ z) b' ∧ IsSmoothCircleIsotopy (range D.w ∪ z) b b' ∧
        Crosses a b' ∧ Crosses a' b' ∧ IsAdmissiblePair D a b' ∧ IsAdmissiblePair D a' b' ∧
        IsAdmissiblePair D b' a ∧ IsAdmissiblePair D b' a')
    (h : IsGoodPair D (range D.w ∪ z) a b) (h' : IsGoodPair D (range D.w ∪ z) a' b')
    (ha : SystemsJoined (range D.w ∪ z) a a') (hb : SystemsJoined (range D.w ∪ z) b b') :
    (h.diagram hk hn).AreJoinedByAdmissibleMoves z (h'.diagram hk hn) z := by
  -- the lower circles move, the isotopy class of the upper ones stays
  have low : ∃ (b₁ : Fin n → Circle → D.Surface) (h₁ : IsGoodPair D (range D.w ∪ z) a' b₁),
      IsSmoothCircleIsotopy (range D.w ∪ z) b b₁ ∧
      (h.diagram hk hn).AreJoinedByAdmissibleMoves z (h₁.diagram hk hn) z := by
    clear h' hb
    induction ha with
    | refl => exact ⟨b, h, h.upper.isSmoothCircleIsotopy rfl, areJoined_refl (h.isAdmissible hk hn)⟩
    | @tail c c' _ hs ih =>
      obtain ⟨b₁, h₁, hiso, hj⟩ := ih
      obtain ⟨b₂, hb₂, hiso₂, hx, hx', had, had', -, -⟩ := hwind c c' b h₁.lower hs.2.1 h.upper
      have g : IsGoodPair D (range D.w ∪ z) c b₂ := ⟨h₁.lower, hb₂, hx, had⟩
      have g' : IsGoodPair D (range D.w ∪ z) c' b₂ := ⟨hs.2.1, hb₂, hx', had'⟩
      refine ⟨b₂, g', hiso₂, areJoined_trans hj (areJoined_trans
        (areJoined_of_isotopy hk hn h₁ g (h₁.lower.isSmoothCircleIsotopy rfl)
          (isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_symm hiso) hiso₂)) ?_)⟩
      rcases hs.2.2 with hi | hsl
      · exact areJoined_of_isotopy hk hn g g' hi (hb₂.isSmoothCircleIsotopy rfl)
      · exact areJoined_of_lowerSlide hk hn g g' hsl
  obtain ⟨b₁, h₁, hiso₁, hj₁⟩ := low
  -- then the upper circles move, the isotopy class of the lower ones stays
  have up : ∀ c, SystemsJoined (range D.w ∪ z) b₁ c →
      ∃ (a₁ : Fin n → Circle → D.Surface) (g₁ : IsGoodPair D (range D.w ∪ z) a₁ c),
        IsSmoothCircleIsotopy (range D.w ∪ z) a' a₁ ∧
        (h₁.diagram hk hn).AreJoinedByAdmissibleMoves z (g₁.diagram hk hn) z := by
    intro c hc
    induction hc with
    | refl =>
      exact ⟨a', h₁, h₁.lower.isSmoothCircleIsotopy rfl, areJoined_refl (h₁.isAdmissible hk hn)⟩
    | @tail c c' _ hs ih =>
      obtain ⟨a₁, g₁, hiso, hj⟩ := ih
      obtain ⟨a₂, ha₂, hiso₂, hx, hx', -, -, had, had'⟩ :=
        hwind c c' a' g₁.upper hs.2.1 h₁.lower
      have g : IsGoodPair D (range D.w ∪ z) a₂ c := ⟨ha₂, g₁.upper, crosses_symm hx, had⟩
      have g' : IsGoodPair D (range D.w ∪ z) a₂ c' := ⟨ha₂, hs.2.1, crosses_symm hx', had'⟩
      refine ⟨a₂, g', hiso₂, areJoined_trans hj (areJoined_trans
        (areJoined_of_isotopy hk hn g₁ g
          (isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_symm hiso) hiso₂)
          (g₁.upper.isSmoothCircleIsotopy rfl)) ?_)⟩
      rcases hs.2.2 with hi | hsl
      · exact areJoined_of_isotopy hk hn g g' (ha₂.isSmoothCircleIsotopy rfl) hi
      · exact areJoined_of_upperSlide hk hn g g' hsl
  obtain ⟨a₁, g₁, hiso, hj⟩ := up b' ((SystemsJoined.trans
    (Relation.ReflTransGen.single
      ⟨h₁.upper, h.upper, .inl (isSmoothCircleIsotopy_symm hiso₁)⟩) hb))
  exact areJoined_trans hj₁ (areJoined_trans hj (areJoined_of_isotopy hk hn g₁ h'
    (isSmoothCircleIsotopy_symm hiso) (h'.upper.isSmoothCircleIsotopy rfl)))

end FloerAnalysis.MOV

end
