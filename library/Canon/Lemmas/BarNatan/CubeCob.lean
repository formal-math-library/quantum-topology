/-
The cobordisms of the cube of a tangle diagram compose.
-/
import Canon.BarNatan.Cob3
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.PlanarMapCompClosed
import Canon.Lemmas.BarNatan.PlanarMapId

/-!
# Composition in the cube of cobordisms of a tangle diagram

The cobordisms between the smoothings of a tangle diagram compose: along a chain of states
`s ≤ s₁ ≤ u`, the cobordism from `s` to `s₁` followed by the cobordism from `s₁` to `u` is the
cobordism from `s` to `u` (`BarNatan.TangleDiagram.cubeCob_comp_of_chain`), because planar
composition is compatible with the composition of cobordisms and a tangle diagram lies in the
disk.  This is the fact behind the commuting square faces of the cube of a tangle diagram
(Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Section 2: distant saddles
commute), on which the definition of the Khovanov bracket rests; the file does not use that
definition.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The cobordism from a smoothing of a crossing to itself is the product cobordism. -/
theorem crossingCob_self :
    ∀ oddOver b : Bool,
      crossingCob oddOver b b = Cobordism.id (crossingSmoothing oddOver b) := by
  decide

/-- At a crossing, the cobordism from a smoothing to a second one followed by the cobordism from
the second to a third is the cobordism from the first to the third, as soon as the second
smoothing is the first or the third. -/
theorem crossingCob_comp : ∀ oddOver b b₁ b₂ : Bool, b₁ = b ∨ b₁ = b₂ →
    (crossingCob oddOver b b₁).comp (crossingCob oddOver b₁ b₂) = crossingCob oddOver b b₂ := by
  rintro oddOver b b₁ b₂ (rfl | rfl)
  · rw [crossingCob_self, Cobordism.id_comp]
  · rw [crossingCob_self, Cobordism.comp_id]

/-- A cobordism followed by a cobordism, as morphisms of the category of formal combinations
of cobordisms, is their composite. -/
theorem Cob3.freeMk_comp {O O' O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O'') :
    Cob3.freeMk C ≫ Cob3.freeMk C' = Cob3.freeMk (C.comp C') :=
  ((Free.embedding ℤ (Cob3 k)).map_comp _ _).symm.trans
    (congrArg (Free.embedding ℤ (Cob3 k)).map (Cob3.homMk_comp C C'))

namespace TangleDiagram

/-- The arcs of every smoothing of the tangle diagram `T` are the curves composed of the arcs of
`T` and of the smoothings of its crossings; this holds for diagrams drawn in a disk. -/
def HasComposedArcs (T : TangleDiagram k) : Prop :=
  ∀ (s : T.State) (q : Fin k), (T.smoothing s).pair q =
    T.arcs.smoothingPair (fun c => crossingSmoothing (T.oddOver c) (s c)) q

/-- The arcs of every smoothing of a tangle diagram are the curves composed of its arcs and of
the smoothings of its crossings: the diagram lies in the disk. -/
theorem hasComposedArcs (T : TangleDiagram k) : T.HasComposedArcs :=
  fun _ q => ArcDiagram.IsDrawable.smoothing_pair T.isRegions.1 _ q

/-- The cobordism from a state of a tangle diagram to itself is the product cobordism. -/
theorem cubeCob_self (T : TangleDiagram k) (hO : T.HasComposedArcs) (s : T.State) :
    T.cubeCob s s = Cobordism.id (T.smoothing s) :=
  (congrArg T.arcs.map (funext fun c => crossingCob_self (T.oddOver c) (s c))).trans
    (T.arcs.map_id (hO s))

/-- The cobordisms between the states of a tangle diagram compose along a chain of states in
which every crossing changes its smoothing at most once. -/
theorem cubeCob_comp (T : TangleDiagram k) {t : ArcEnd T.Crossing (fun _ => 4) k → Bool}
    (ht : T.arcs.IsCheckerboard t) (hO : T.HasComposedArcs) (s s₁ u : T.State)
    (h : ∀ c, s₁ c = s c ∨ s₁ c = u c) :
    (T.cubeCob s s₁).comp (T.cubeCob s₁ u) = T.cubeCob s u :=
  (T.arcs.map_comp t ht (hO s) (hO s₁) (hO u)
    (fun c => crossingCob (T.oddOver c) (s c) (s₁ c))
    (fun c => crossingCob (T.oddOver c) (s₁ c) (u c))).symm.trans
      (congrArg T.arcs.map (funext fun c => crossingCob_comp _ _ _ _ (h c)))

/-- The cobordisms between the states of a tangle diagram compose along a chain of states in
which every crossing changes its smoothing at most once: the diagram lies in the disk. -/
theorem cubeCob_comp_of_chain (T : TangleDiagram k) (s s₁ u : T.State)
    (h : ∀ c, s₁ c = s c ∨ s₁ c = u c) :
    (T.cubeCob s s₁).comp (T.cubeCob s₁ u) = T.cubeCob s u := by
  obtain ⟨t, ht⟩ := ArcDiagram.IsDrawable.exists_isCheckerboard T.isRegions.1 fun _ => ⟨2, rfl⟩
  exact T.cubeCob_comp ht T.hasComposedArcs s s₁ u h

/-- As morphisms of the category of formal combinations of cobordisms, the cobordisms between
the states of a tangle diagram compose along a chain of states in which every crossing changes
its smoothing at most once. -/
theorem freeMk_cubeCob_comp (T : TangleDiagram k) (s s₁ u : T.State)
    (h : ∀ c, s₁ c = s c ∨ s₁ c = u c) :
    Cob3.freeMk (T.cubeCob s s₁) ≫ Cob3.freeMk (T.cubeCob s₁ u) = Cob3.freeMk (T.cubeCob s u) :=
  (Cob3.freeMk_comp _ _).trans (congrArg Cob3.freeMk (T.cubeCob_comp_of_chain s s₁ u h))

end TangleDiagram

end BarNatan
