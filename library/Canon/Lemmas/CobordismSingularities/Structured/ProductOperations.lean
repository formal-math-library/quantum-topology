import Canon.Bordism.Higher.FrameRestriction
import Canon.CobordismSingularities.Structured.FreeBoundaryAction
import Canon.CobordismSingularities.Structured.ProductGraphs

/-!
# Operations on the graphs of products with smoothed fibres

The graphs of a product of a bordism with smoothed fibres commute with restriction along maps of
extended simplices, with cutting down in the times and with unions, do not change when the frames
and the framing are rotated together, and are moved to a radial coordinate with the bordism.

## Main results

* `productBdry_preimage`, `productBdry_inter`, `productBdry_iUnion`, `productBdry_image`: the
  operations on the graphs of a product with free boundary.
* `lastTimes_mem_box`, `productIntervals_reindex`: the boxes and the intervals of a product.
-/

open CategoryTheory Opposite Bundle HigherBord

namespace CobordismSingularities

namespace StructuredSingularityDatum

variable {n k l l' m m' : ℕ} (X : StructuredSingularityDatum n (k + 1))
  {c c' : Fin n → SimplexCategory}

section Graphs

variable {L L' : Type} (α : ExtSimplex l → X.TopFrame) (S : SmoothingGraph k l)
  (slot lift : (ℕ → ℝ) → ℕ → ℝ)

/-- The product with fibres commutes with restriction along maps of extended simplices. -/
theorem productStratum_preimage (f : Fin (l' + 1) → Fin (l + 1))
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
    (j : Fin (k + 1)) :
    X.productStratum (fun s => α (ExtSimplex.map f s)) (S.spatial f) slot lift
        (GraphInf.map f ⁻¹' G) j =
      GraphInf.map f ⁻¹' X.productStratum α S slot lift G j := by
  ext z
  constructor
  · rintro ⟨zN, hN, e, p, hS, h1, h2⟩
    exact ⟨GraphInf.map f zN, hN, e, p, hS,
      (congrArg (fun y : FamilyVector n l' => (TotalInf.map f y.1, y.2)) h1 :), h2⟩
  · rintro ⟨zN, hN, e, p, hS, h1, h2⟩
    have hs : ExtSimplex.map f z.1.1.2.2 = zN.1.1.2.2 :=
      congrArg (fun y : FamilyVector n l => y.1.2.2) h1
    obtain ⟨⟨⟨x, t, s⟩, v⟩, w⟩ := zN
    dsimp only at hs
    subst hs
    refine ⟨(((x, t, z.1.1.2.2), v), w), hN, e, p, hS, Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_,
      h2⟩
    · exact congrArg (fun y : FamilyVector n l => y.1.1) h1
    · exact congrArg (fun y : FamilyVector n l => y.1.2.1) h1
    · exact congrArg (fun y : FamilyVector n l => y.2) h1

/-- The product with fibres commutes with cutting down in the times and the parameter. -/
theorem productStratum_inter (B : Set ((Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex l))
    (B' : Set ((Fin n → ℝ) × ExtSimplex l))
    (h : ∀ t s, ((lastTimes n k (1 / 2) t, s) : (Fin n → ℝ) × ExtSimplex l) ∈ B' ↔ (t, s) ∈ B)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
    (j : Fin (k + 1)) :
    X.productStratum α S slot lift (G ∩ {z | z.1.1.2 ∈ B}) j =
      X.productStratum α S slot lift G j ∩ {z | z.1.1.2 ∈ B'} := by
  ext z
  constructor
  · rintro ⟨zN, ⟨hN, hB⟩, e, p, hS, h1, h2⟩
    refine ⟨⟨zN, hN, e, p, hS, h1, h2⟩, ?_⟩
    show z.1.1.2 ∈ B'
    rw [h1]
    exact (h _ _).2 hB
  · rintro ⟨⟨zN, hN, e, p, hS, h1, h2⟩, hB⟩
    have hB' : z.1.1.2 ∈ B' := hB
    rw [h1] at hB'
    exact ⟨zN, ⟨hN, (h _ _).1 hB'⟩, e, p, hS, h1, h2⟩

/-- The product with fibres of a union is the union of the products. -/
theorem productStratum_iUnion {ι : Sort*}
    (G : ι → Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
    (j : Fin (k + 1)) :
    X.productStratum α S slot lift (⋃ b, G b) j = ⋃ b, X.productStratum α S slot lift (G b) j := by
  ext z
  simp only [productStratum, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨zN, ⟨b, hN⟩, h⟩ => ⟨b, zN, hN, h⟩, fun ⟨b, zN, hN, h⟩ => ⟨zN, ⟨b, hN⟩, h⟩⟩

/-- The product with fibres of a family whose values are moved along with the frames is the same
product. -/
theorem productStratum_image (α' : ExtSimplex l → X.TopFrame)
    (Φ : GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
        (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l →
      GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
        (Trivial L' (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l)
    (hΦ : ∀ z, (Φ z).1 = z.1 ∧ (splitLast (Φ z).2.snd).1 = (splitLast z.2.snd).1 ∧
      (⟨(α' z.1.1.2.2).proj, (α' z.1.1.2.2).basis.repr.symm (splitLast (Φ z).2.snd).2⟩ :
          X.topBundle.Total) =
        ⟨(α z.1.1.2.2).proj, (α z.1.1.2.2).basis.repr.symm (splitLast z.2.snd).2⟩)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
    (j : Fin (k + 1)) :
    X.productStratum α' S slot lift (Φ '' G) j = X.productStratum α S slot lift G j := by
  ext z
  constructor
  · rintro ⟨_, ⟨zN, hN, rfl⟩, e, p, hS, h1, h2⟩
    obtain ⟨a1, a2, a3⟩ := hΦ zN
    rw [a1] at hS h1 h2
    rw [a2, a3] at h2
    exact ⟨zN, hN, e, p, hS, h1, h2⟩
  · rintro ⟨zN, hN, e, p, hS, h1, h2⟩
    obtain ⟨a1, a2, a3⟩ := hΦ zN
    refine ⟨Φ zN, Set.mem_image_of_mem _ hN, e, p, ?_, ?_, ?_⟩
    · rw [a1]; exact hS
    · rw [a1]; exact h1
    · rw [a1, a2, a3]; exact h2

/-- The walls of a product commute with restriction along maps of extended simplices. -/
theorem productWall_preimage (f : Fin (l' + 1) → Fin (l + 1))
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
    (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    X.productWall (fun s => α (ExtSimplex.map f s)) (S.spatial f) slot lift
        ((fun z => z.1) '' (GraphInf.map f ⁻¹' G)) i j =
      WallGraph.map f ⁻¹' X.productWall α S slot lift ((fun z => z.1) '' G) i j := by
  ext w
  constructor
  · rintro ⟨_, ⟨zN, hN, rfl⟩, eS, pS, e, p, hS, hW, hp, h1, h2⟩
    exact ⟨(GraphInf.map f zN).1, ⟨_, hN, rfl⟩, eS, pS, e, p, hS, hW, hp,
      (congrArg (fun y : FamilyVector n l' => (TotalInf.map f y.1, y.2)) h1 :), h2⟩
  · rintro ⟨_, ⟨zN, hN, rfl⟩, eS, pS, e, p, hS, hW, hp, h1, h2⟩
    have hs : ExtSimplex.map f w.1.1.1.2.2 = zN.1.1.2.2 :=
      congrArg (fun y : FamilyVector n l => y.1.2.2) h1
    obtain ⟨⟨⟨x, t, s⟩, v⟩, u⟩ := zN
    dsimp only at hs
    subst hs
    refine ⟨_, ⟨(((x, t, w.1.1.1.2.2), v), u), hN, rfl⟩, eS, pS, e, p, hS, hW, hp,
      Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_, h2⟩
    · exact congrArg (fun y : FamilyVector n l => y.1.1) h1
    · exact congrArg (fun y : FamilyVector n l => y.1.2.1) h1
    · exact congrArg (fun y : FamilyVector n l => y.2) h1

/-- The walls of a product commute with cutting down in the times and the parameter. -/
theorem productWall_inter (B : Set ((Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex l))
    (B' : Set ((Fin n → ℝ) × ExtSimplex l))
    (h : ∀ t s, ((lastTimes n k (1 / 2) t, s) : (Fin n → ℝ) × ExtSimplex l) ∈ B' ↔ (t, s) ∈ B)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
    (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    X.productWall α S slot lift ((fun z => z.1) '' (G ∩ {z | z.1.1.2 ∈ B})) i j =
      X.productWall α S slot lift ((fun z => z.1) '' G) i j ∩ {w | w.1.1.1.2 ∈ B'} := by
  ext w
  constructor
  · rintro ⟨_, ⟨zN, ⟨hN, hB⟩, rfl⟩, eS, pS, e, p, hS, hW, hp, h1, h2⟩
    refine ⟨⟨_, ⟨zN, hN, rfl⟩, eS, pS, e, p, hS, hW, hp, h1, h2⟩, ?_⟩
    show w.1.1.1.2 ∈ B'
    rw [h1]
    exact (h _ _).2 hB
  · rintro ⟨⟨_, ⟨zN, hN, rfl⟩, eS, pS, e, p, hS, hW, hp, h1, h2⟩, hB⟩
    have hB' : w.1.1.1.2 ∈ B' := hB
    rw [h1] at hB'
    exact ⟨_, ⟨zN, ⟨hN, (h _ _).1 hB'⟩, rfl⟩, eS, pS, e, p, hS, hW, hp, h1, h2⟩

/-- The walls of a product of a union are the unions of the walls. -/
theorem productWall_iUnion {ι : Sort*} (G : ι → Set (FamilyVector (n - (k + 1) + 1) l))
    (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    X.productWall α S slot lift (⋃ b, G b) i j = ⋃ b, X.productWall α S slot lift (G b) i j := by
  ext w
  simp only [productWall, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨q, ⟨b, hq⟩, h⟩ => ⟨b, q, hq, h⟩, fun ⟨b, q, hq, h⟩ => ⟨q, ⟨b, hq⟩, h⟩⟩

/-- The walls of a product depend on the frames only through their base points. -/
theorem productWall_congr (α' : ExtSimplex l → X.TopFrame) (h : ∀ s, (α' s).proj = (α s).proj)
    (G : Set (FamilyVector (n - (k + 1) + 1) l)) (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    X.productWall α' S slot lift G i j = X.productWall α S slot lift G i j := by
  simp only [productWall, h]

/-- Moving a product to a radial coordinate: the product of the moved family. -/
theorem productStratum_shift (hslot : ∀ c x p,
      slot (shiftInf c x) + shiftInf 0 p = shiftInf c (bodySlotEmb k x + p))
    (Φ : GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
        (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l →
      GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
        (Trivial L' (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l)
    (hΦ : ∀ z, (Φ z).1 = ((shiftInf 1 z.1.1.1, z.1.1.2), (shiftInf 0 z.1.2.1, z.1.2.2)) ∧
      (Φ z).2.snd = z.2.snd)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
    (j : Fin (k + 1)) :
    X.productStratum α S slot (shiftInf 0) (Φ '' G) j =
      GraphInf.shift 1 '' X.productStratum α S (bodySlotEmb k) id G j := by
  have key : ∀ (z : GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l)
      (p : PointVector),
      productVector slot (Φ z).1 (shiftInf 0 p.1, shiftInf 0 p.2) =
        ((shiftInf 1 (productVector (bodySlotEmb k) z.1 p).1.1,
          (productVector (bodySlotEmb k) z.1 p).1.2),
          (shiftInf 0 (productVector (bodySlotEmb k) z.1 p).2.1,
            (productVector (bodySlotEmb k) z.1 p).2.2)) := fun z p => by
    rw [(hΦ z).1]
    exact Prod.ext (Prod.ext (hslot 1 _ _) rfl) (Prod.ext (hslot 0 _ _) rfl)
  ext z
  constructor
  · rintro ⟨_, ⟨zN, hN, rfl⟩, e, p, hS, h1, h2⟩
    rw [key] at h1
    refine ⟨(productVector (bodySlotEmb k) zN.1 p, z.2), ⟨zN, hN, e, p, ?_, rfl, ?_⟩,
      Prod.ext h1.symm rfl⟩
    · rw [(hΦ zN).1] at hS
      exact hS
    · rw [(hΦ zN).1, (hΦ zN).2] at h2
      exact h2
  · rintro ⟨y, ⟨zN, hN, e, p, hS, h1, h2⟩, rfl⟩
    refine ⟨Φ zN, Set.mem_image_of_mem _ hN, e, p, ?_, ?_, ?_⟩
    · rw [(hΦ zN).1]
      exact hS
    · rw [key, ← show y.1 = productVector (bodySlotEmb k) zN.1 p from h1]
      rfl
    · rw [(hΦ zN).1, (hΦ zN).2]
      exact h2

/-- Moving the walls of a product to a radial coordinate. -/
theorem productWall_shift (hslot : ∀ c x p,
      slot (shiftInf c x) + shiftInf 0 p = shiftInf c (bodySlotEmb k x + p))
    (G : Set (FamilyVector (n - (k + 1) + 1) l)) (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    X.productWall α S slot (shiftInf 0)
        ((fun q => ((shiftInf 1 q.1.1, q.1.2), (shiftInf 0 q.2.1, q.2.2))) '' G) i j =
      WallGraph.shift '' X.productWall α S (bodySlotEmb k) id G i j := by
  ext w
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, eS, pS, e, p, hS, hW, hp, h1, h2⟩
    refine ⟨((productVector (bodySlotEmb k) q pS, w.1.2),
      (bodySlotEmb k q.1.1 + p.1, bodySlotEmb k q.2.1 + p.2)),
      ⟨q, hq, eS, pS, e, p, hS, hW, hp, rfl, rfl⟩, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) rfl) ?_
    · exact ((congrArg (fun y => y.1.1) h1).trans (hslot 1 _ _)).symm
    · exact (congrArg (fun y => y.1.2) h1).symm
    · exact ((congrArg (fun y => y.2.1) h1).trans (hslot 0 _ _)).symm
    · exact (congrArg (fun y => y.2.2) h1).symm
    · exact (h2.trans (Prod.ext (hslot 1 _ _) (hslot 0 _ _))).symm
  · rintro ⟨y, ⟨q, hq, eS, pS, e, p, hS, hW, hp, h1, h2⟩, rfl⟩
    refine ⟨_, ⟨q, hq, rfl⟩, eS, pS, e, p, hS, hW, hp, ?_, ?_⟩
    · show ((shiftInf 1 y.1.1.1.1, y.1.1.1.2), (shiftInf 0 y.1.1.2.1, y.1.1.2.2)) = _
      rw [h1]
      refine Prod.ext (Prod.ext (Eq.symm ?_) rfl) (Prod.ext (Eq.symm ?_) rfl)
      · exact hslot 1 q.1.1 pS.1
      · exact hslot 0 q.2.1 pS.2
    · show (shiftInf 1 y.2.1, shiftInf 0 y.2.2) = _
      rw [h2]
      exact (Prod.ext (hslot 1 _ _) (hslot 0 _ _)).symm

/-- The free boundary's stratum commutes with restriction along maps of extended simplices. -/
theorem productTop_preimage (f : Fin (l' + 1) → Fin (l + 1))
    (H : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l)) :
    X.productTop (fun s => α (ExtSimplex.map f s)) (GraphInf.map f ⁻¹' H) =
      GraphInf.map f ⁻¹' X.productTop α H := by
  ext z
  constructor
  · rintro ⟨zS, hS, h1, h2⟩
    exact ⟨GraphInf.map f zS, hS,
      (congrArg (fun y : FamilyVector n l' => (TotalInf.map f y.1, y.2)) h1 :), h2⟩
  · rintro ⟨zS, hS, h1, h2⟩
    have hs : ExtSimplex.map f z.1.1.2.2 = zS.1.1.2.2 :=
      congrArg (fun y : FamilyVector n l => y.1.2.2) h1
    obtain ⟨⟨⟨x, t, s⟩, v⟩, w⟩ := zS
    dsimp only at hs
    subst hs
    refine ⟨(((x, t, z.1.1.2.2), v), w), hS, Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_, h2⟩
    · exact congrArg (fun y : FamilyVector n l => y.1.1) h1
    · exact congrArg (fun y : FamilyVector n l => y.1.2.1) h1
    · exact congrArg (fun y : FamilyVector n l => y.2) h1

/-- The free boundary's stratum commutes with cutting down in the times and the parameter. -/
theorem productTop_inter (B : Set ((Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex l))
    (B' : Set ((Fin n → ℝ) × ExtSimplex l))
    (h : ∀ t s, ((lastTimes n k (1 / 2) t, s) : (Fin n → ℝ) × ExtSimplex l) ∈ B' ↔ (t, s) ∈ B)
    (H : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l)) :
    X.productTop α (H ∩ {z | z.1.1.2 ∈ B}) = X.productTop α H ∩ {z | z.1.1.2 ∈ B'} := by
  ext z
  constructor
  · rintro ⟨zS, ⟨hS, hB⟩, h1, h2⟩
    refine ⟨⟨zS, hS, h1, h2⟩, ?_⟩
    show z.1.1.2 ∈ B'
    rw [h1]
    exact (h _ _).2 hB
  · rintro ⟨⟨zS, hS, h1, h2⟩, hB⟩
    have hB' : z.1.1.2 ∈ B' := hB
    rw [h1] at hB'
    exact ⟨zS, ⟨hS, (h _ _).1 hB'⟩, h1, h2⟩

/-- The stratum of a union of free boundaries is the union of the strata. -/
theorem productTop_iUnion {ι : Sort*}
    (H : ι → Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l)) :
    X.productTop α (⋃ b, H b) = ⋃ b, X.productTop α (H b) := by
  ext z
  simp only [productTop, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨zS, ⟨b, hS⟩, h⟩ => ⟨b, zS, hS, h⟩, fun ⟨b, zS, hS, h⟩ => ⟨zS, ⟨b, hS⟩, h⟩⟩

/-- The stratum of a free boundary whose framing is moved along with the frames is the same. -/
theorem productTop_image (α' : ExtSimplex l → X.TopFrame)
    (Φ : GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
        (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l →
      GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
        (Trivial L' (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l)
    (hΦ : ∀ z, (Φ z).1 = z.1 ∧
      (⟨(α' z.1.1.2.2).proj, (α' z.1.1.2.2).basis.repr.symm (Φ z).2.snd⟩ : X.topBundle.Total) =
        ⟨(α z.1.1.2.2).proj, (α z.1.1.2.2).basis.repr.symm z.2.snd⟩)
    (H : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l)) :
    X.productTop α' (Φ '' H) = X.productTop α H := by
  ext z
  constructor
  · rintro ⟨_, ⟨zS, hS, rfl⟩, h1, h2⟩
    rw [(hΦ zS).1] at h1 h2
    rw [(hΦ zS).2] at h2
    exact ⟨zS, hS, h1, h2⟩
  · rintro ⟨zS, hS, h1, h2⟩
    refine ⟨Φ zS, Set.mem_image_of_mem _ hS, ?_, ?_⟩
    · rw [(hΦ zS).1]; exact h1
    · rw [(hΦ zS).1, (hΦ zS).2]; exact h2

omit X in
/-- The wall along the free boundary commutes with restriction along maps of extended
simplices. -/
theorem productTopWall_preimage (f : Fin (l' + 1) → Fin (l + 1))
    (H : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l))
    (j : Fin (k + 1)) :
    productTopWall (n := n) (S.spatial f) ((fun z => z.1) '' (GraphInf.map f ⁻¹' H)) j =
      WallGraph.map f ⁻¹' productTopWall S ((fun z => z.1) '' H) j := by
  ext w
  constructor
  · rintro ⟨_, ⟨zS, hH, rfl⟩, p, hS, h1, h2⟩
    exact ⟨(GraphInf.map f zS).1, ⟨_, hH, rfl⟩, p, hS,
      (congrArg (fun y : FamilyVector n l' => (TotalInf.map f y.1, y.2)) h1 :), h2⟩
  · rintro ⟨_, ⟨zS, hH, rfl⟩, p, hS, h1, h2⟩
    have hs : ExtSimplex.map f w.1.1.1.2.2 = zS.1.1.2.2 :=
      congrArg (fun y : FamilyVector n l => y.1.2.2) h1
    obtain ⟨⟨⟨x, t, s⟩, v⟩, u⟩ := zS
    dsimp only at hs
    subst hs
    refine ⟨_, ⟨(((x, t, w.1.1.1.2.2), v), u), hH, rfl⟩, p, hS,
      Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_, h2⟩
    · exact congrArg (fun y : FamilyVector n l => y.1.1) h1
    · exact congrArg (fun y : FamilyVector n l => y.1.2.1) h1
    · exact congrArg (fun y : FamilyVector n l => y.2) h1

omit X in
/-- The wall along the free boundary commutes with cutting down in the times and the
parameter. -/
theorem productTopWall_inter (B : Set ((Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex l))
    (B' : Set ((Fin n → ℝ) × ExtSimplex l))
    (h : ∀ t s, ((lastTimes n k (1 / 2) t, s) : (Fin n → ℝ) × ExtSimplex l) ∈ B' ↔ (t, s) ∈ B)
    (H : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l))
    (j : Fin (k + 1)) :
    productTopWall S ((fun z => z.1) '' (H ∩ {z | z.1.1.2 ∈ B})) j =
      productTopWall S ((fun z => z.1) '' H) j ∩ {w | w.1.1.1.2 ∈ B'} := by
  ext w
  constructor
  · rintro ⟨_, ⟨zS, ⟨hH, hB⟩, rfl⟩, p, hS, h1, h2⟩
    refine ⟨⟨_, ⟨zS, hH, rfl⟩, p, hS, h1, h2⟩, ?_⟩
    show w.1.1.1.2 ∈ B'
    rw [h1]
    exact (h _ _).2 hB
  · rintro ⟨⟨_, ⟨zS, hH, rfl⟩, p, hS, h1, h2⟩, hB⟩
    have hB' : w.1.1.1.2 ∈ B' := hB
    rw [h1] at hB'
    exact ⟨_, ⟨zS, ⟨hH, (h _ _).1 hB'⟩, rfl⟩, p, hS, h1, h2⟩

omit X in
/-- The wall along a union of free boundaries is the union of the walls. -/
theorem productTopWall_iUnion {ι : Sort*} (H : ι → Set (FamilyVector (n - (k + 1) + 1) l))
    (j : Fin (k + 1)) :
    productTopWall (n := n) S (⋃ b, H b) j = ⋃ b, productTopWall S (H b) j := by
  ext w
  simp only [productTopWall, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨q, ⟨b, hq⟩, h⟩ => ⟨b, q, hq, h⟩, fun ⟨b, q, hq, h⟩ => ⟨q, ⟨b, hq⟩, h⟩⟩

variable {L₁ : Type} {m : ℕ}
  (G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
    (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
  (H : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
    (Trivial L₁ (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l))

/-- The top stratum of a product with free boundary. -/
theorem productBdryStrata_last (b : Fin m) :
    X.productBdryStrata α S G H (Fin.last (k + 1)) b = X.productTop α (H b) :=
  congrFun (Fin.lastCases_last (motive := fun j => Fin m → Set (X.toStructuredShape.Graph j l))) b

/-- The other strata of a product with free boundary. -/
theorem productBdryStrata_castSucc (j : Fin (k + 1)) (b : Fin m) :
    X.productBdryStrata α S G H j.castSucc b =
      X.productStratum α S (wallSlotEmb k) (shiftInf 0) (G b) j :=
  congrFun (Fin.lastCases_castSucc (motive := fun j => Fin m → Set (X.toStructuredShape.Graph j l))
    j) b

/-- The product with free boundary commutes with restriction along maps of extended simplices. -/
theorem productBdry_preimage (f : Fin (l' + 1) → Fin (l + 1)) :
    (∀ j b, X.productBdryStrata (fun s => α (ExtSimplex.map f s)) (S.spatial f)
        (fun b => GraphInf.map f ⁻¹' G b) (fun b => GraphInf.map f ⁻¹' H b) j b =
      GraphInf.map f ⁻¹' X.productBdryStrata α S G H j b) ∧
    ∀ i j b, X.productBdryWalls (fun s => α (ExtSimplex.map f s)) (S.spatial f)
        (fun b => GraphInf.map f ⁻¹' G b) (fun b => GraphInf.map f ⁻¹' H b) i j b =
      WallGraph.map f ⁻¹' X.productBdryWalls α S G H i j b := by
  refine ⟨fun j b => ?_, fun i j b => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      simp only [productBdryStrata_last]
      exact X.productTop_preimage α f (H b)
    | cast j =>
      simp only [productBdryStrata_castSucc]
      exact X.productStratum_preimage α S _ _ f (G b) j
  · induction i using Fin.lastCases with
    | last =>
      simp only [productBdryWalls, Fin.lastCases_last]
      exact productTopWall_preimage S f (H b) j
    | cast i =>
      simp only [productBdryWalls, Fin.lastCases_castSucc]
      exact X.productWall_preimage α S _ _ f (G b) i j

/-- The product with free boundary commutes with cutting down in the times and the parameter. -/
theorem productBdry_inter (B : Set ((Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex l))
    (B' : Set ((Fin n → ℝ) × ExtSimplex l))
    (h : ∀ t s, ((lastTimes n k (1 / 2) t, s) : (Fin n → ℝ) × ExtSimplex l) ∈ B' ↔ (t, s) ∈ B) :
    (∀ j b, X.productBdryStrata α S (fun b => G b ∩ {z | z.1.1.2 ∈ B})
        (fun b => H b ∩ {z | z.1.1.2 ∈ B}) j b =
      X.productBdryStrata α S G H j b ∩ {z | z.1.1.2 ∈ B'}) ∧
    ∀ i j b, X.productBdryWalls α S (fun b => G b ∩ {z | z.1.1.2 ∈ B})
        (fun b => H b ∩ {z | z.1.1.2 ∈ B}) i j b =
      X.productBdryWalls α S G H i j b ∩ {w | w.1.1.1.2 ∈ B'} := by
  refine ⟨fun j b => ?_, fun i j b => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      simp only [productBdryStrata_last]
      exact X.productTop_inter α B B' h (H b)
    | cast j =>
      simp only [productBdryStrata_castSucc]
      exact X.productStratum_inter α S _ _ B B' h (G b) j
  · induction i using Fin.lastCases with
    | last =>
      simp only [productBdryWalls, Fin.lastCases_last]
      exact productTopWall_inter S B B' h (H b) j
    | cast i =>
      simp only [productBdryWalls, Fin.lastCases_castSucc]
      exact X.productWall_inter α S _ _ B B' h (G b) i j

/-- The product with free boundary commutes with unions. -/
theorem productBdry_iUnion {m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) :
    (∀ j (b : Fin m'), X.productBdryStrata α S
        (fun b => ⋃ β : Fin m, ⋃ _ : f β.succ = b.succ, G β)
        (fun b => ⋃ β : Fin m, ⋃ _ : f β.succ = b.succ, H β) j b =
      ⋃ β : Fin m, ⋃ _ : f β.succ = b.succ, X.productBdryStrata α S G H j β) ∧
    ∀ i j (b : Fin m'), X.productBdryWalls α S
        (fun b => ⋃ β : Fin m, ⋃ _ : f β.succ = b.succ, G β)
        (fun b => ⋃ β : Fin m, ⋃ _ : f β.succ = b.succ, H β) i j b =
      ⋃ β : Fin m, ⋃ _ : f β.succ = b.succ, X.productBdryWalls α S G H i j β := by
  refine ⟨fun j b => ?_, fun i j b => ?_⟩
  · induction j using Fin.lastCases with
    | last => simp only [productBdryStrata_last, productTop_iUnion]
    | cast j =>
      simp only [productBdryStrata_castSucc, productStratum_iUnion]
      rfl
  · induction i using Fin.lastCases with
    | last =>
      simp only [productBdryWalls, Fin.lastCases_last, Set.image_iUnion, productTopWall_iUnion]
    | cast i =>
      simp only [productBdryWalls, Fin.lastCases_castSucc, Set.image_iUnion, productWall_iUnion]

/-- The product with free boundary of values moved along with the frames is the same product. -/
theorem productBdry_image {L₁' : Type} (α' : ExtSimplex l → X.TopFrame)
    (Φ : GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
        (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l →
      GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
        (Trivial L' (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l)
    (Φ₁ : GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
        (Trivial L₁ (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l →
      GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
        (Trivial L₁' (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l)
    (hα : ∀ s, (α' s).proj = (α s).proj)
    (hΦ : ∀ z, (Φ z).1 = z.1 ∧ (splitLast (Φ z).2.snd).1 = (splitLast z.2.snd).1 ∧
      (⟨(α' z.1.1.2.2).proj, (α' z.1.1.2.2).basis.repr.symm (splitLast (Φ z).2.snd).2⟩ :
          X.topBundle.Total) =
        ⟨(α z.1.1.2.2).proj, (α z.1.1.2.2).basis.repr.symm (splitLast z.2.snd).2⟩)
    (hΦ₁ : ∀ z, (Φ₁ z).1 = z.1 ∧
      (⟨(α' z.1.1.2.2).proj, (α' z.1.1.2.2).basis.repr.symm (Φ₁ z).2.snd⟩ : X.topBundle.Total) =
        ⟨(α z.1.1.2.2).proj, (α z.1.1.2.2).basis.repr.symm z.2.snd⟩) :
    (∀ j b, X.productBdryStrata α' S (fun b => Φ '' G b) (fun b => Φ₁ '' H b) j b =
      X.productBdryStrata α S G H j b) ∧
    ∀ i j b, X.productBdryWalls α' S (fun b => Φ '' G b) (fun b => Φ₁ '' H b) i j b =
      X.productBdryWalls α S G H i j b := by
  refine ⟨fun j b => ?_, fun i j b => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      simp only [productBdryStrata_last]
      exact X.productTop_image α α' Φ₁ hΦ₁ (H b)
    | cast j =>
      simp only [productBdryStrata_castSucc]
      exact X.productStratum_image α S _ _ α' Φ hΦ (G b) j
  · induction i using Fin.lastCases with
    | last =>
      simp only [productBdryWalls, Fin.lastCases_last, Set.image_image, (hΦ₁ _).1]
    | cast i =>
      simp only [productBdryWalls, Fin.lastCases_castSucc, Set.image_image, (hΦ _).1]
      exact X.productWall_congr α S _ _ α' hα _ i j

end Graphs

/-- The interval of a link in a looped direction has time `1/2` in its box exactly when the
selection is not constant. -/
theorem half_mem_linkIntervalsOver {n k l a : ℕ} {i : Fin n} (hi : (i : ℕ) < k)
    (g : Fin (a + 1) →o Fin ((morphismIndex n k i).len + 1)) (s : ExtSimplex l) :
    ((linkIntervalsOver n k l i).a (g 0) s < 1 / 2 ∧
      1 / 2 < (linkIntervalsOver n k l i).b (g (Fin.last a)) s) ↔ ¬ ∃ q, ∀ x, g x = q := by
  have hlen : (morphismIndex n k i).len = 1 := by rw [morphismIndex_of_lt hi]
  have e : linkIntervals n k i = endIntervals _ := if_pos hi
  simp only [linkIntervalsOver, e]
  show ((if (g 0 : ℕ) = 0 then (0 : ℝ) else 3 / 4) < 1 / 2 ∧
    1 / 2 < if (g (Fin.last a) : ℕ) = 0 then (1 / 4 : ℝ) else 1) ↔ _
  constructor
  · rintro ⟨h0, h1⟩ ⟨q, hq⟩
    rw [hq 0] at h0
    rw [hq (Fin.last a)] at h1
    split at h0 <;> split at h1 <;> first | contradiction | linarith
  · intro h
    have hle : ∀ x, g x ≤ g (Fin.last a) := fun x => g.monotone (Fin.le_last x)
    have hge : ∀ x, g 0 ≤ g x := fun x => g.monotone (Fin.zero_le x)
    have h0 : (g 0 : ℕ) = 0 := by
      by_contra h0
      exact h ⟨g 0, fun x => Fin.ext (le_antisymm
        (by have := (g x).isLt; omega) (hge x))⟩
    have h1 : (g (Fin.last a) : ℕ) ≠ 0 := fun h1 =>
      h ⟨g 0, fun x => Fin.ext (le_antisymm
        (by have : (g x : ℕ) ≤ g (Fin.last a) := hle x; omega) (hge x))⟩
    simp [h0, h1]
    norm_num

/-- The box of a product: that of the bordism at the time `1/2` of the first directions, unless
the selection is looped. -/
theorem lastTimes_mem_box (h : k + (n - (k + 1) + 1) = n) (φ : c ⟶ morphismIndex n k)
    (I : ∀ q : Fin (n - (k + 1) + 1), IntSimplex (c (lastDirection h q)).len l)
    (t : Fin (n - (k + 1) + 1) → ℝ) (s : ExtSimplex l) :
    ((lastTimes n k (1 / 2) t, s) : (Fin n → ℝ) × ExtSimplex l) ∈
        boxFamily (productIntervals h φ I) ↔
      ¬ (UnitPart.looped k (morphismIndex n k)).Mem φ ∧ (t, s) ∈ boxFamily I := by
  have key : ∀ (i i' : Fin n) (e : i = i') (I' : IntSimplex (c i').len l),
      (I'.reindex (eqToHom (congrArg c e)).toOrderHom).a 0 s = I'.a 0 s ∧
        (I'.reindex (eqToHom (congrArg c e)).toOrderHom).b (Fin.last _) s =
          I'.b (Fin.last _) s := by
    rintro i _ rfl I'
    exact ⟨rfl, rfl⟩
  constructor
  · intro hb
    refine ⟨fun ⟨i, hi, q, hq⟩ => ?_, fun q => ?_⟩
    · have h' := hb i
      dsimp only at h'
      rw [lastTimes, if_pos hi, productIntervals, dif_pos hi] at h'
      exact (half_mem_linkIntervalsOver hi (φ i).toOrderHom s).1 h' ⟨q, hq⟩
    · have h' := hb (lastDirection h q)
      have hq : ¬ ((lastDirection h q : Fin n) : ℕ) < k := by simp [lastDirection]
      have hx : (⟨((lastDirection h q : Fin n) : ℕ) - k, by
          have := q.isLt; simp [lastDirection]; omega⟩ : Fin (n - (k + 1) + 1)) = q :=
        Fin.ext (by simp [lastDirection])
      dsimp only at h'
      have e : lastDirection h q = lastDirection h ⟨((lastDirection h q : Fin n) : ℕ) - k,
          by have := q.isLt; simp [lastDirection]; omega⟩ := by rw [hx]
      rw [lastTimes, if_neg hq, productIntervals, dif_neg hq, (key _ _ e _).1,
        (key _ _ e _).2] at h'
      rw [hx] at h'
      exact h'
  · rintro ⟨hl, hb⟩ i
    dsimp only
    rw [lastTimes, productIntervals]
    by_cases hi : (i : ℕ) < k
    · rw [if_pos hi, dif_pos hi]
      exact (half_mem_linkIntervalsOver hi (φ i).toOrderHom s).2 fun ⟨q, hq⟩ =>
        hl ⟨i, hi, q, hq⟩
    · have e : i = lastDirection h ⟨(i : ℕ) - k, by omega⟩ :=
        Fin.ext (show (i : ℕ) = k + ((i : ℕ) - k) by omega)
      rw [if_neg hi, dif_neg hi, (key _ _ e _).1, (key _ _ e _).2]
      exact hb _

/-- The intervals of a product commute with restriction along maps of extended simplices. -/
theorem productIntervals_spatial (h : k + (n - (k + 1) + 1) = n) (φ : c ⟶ morphismIndex n k)
    (I : ∀ q : Fin (n - (k + 1) + 1), IntSimplex (c (lastDirection h q)).len l)
    (f : Fin (l' + 1) → Fin (l + 1)) :
    (fun i => (productIntervals h φ I i).spatial f) =
      productIntervals h φ fun q => (I q).spatial f := by
  funext i
  unfold productIntervals
  split
  · refine IntSimplex.ext (funext fun j => funext fun t => ?_) (funext fun j => funext fun t => ?_)
    · exact congrArg ((linkIntervals n k i).a _) (Subsingleton.elim _ _)
    · exact congrArg ((linkIntervals n k i).b _) (Subsingleton.elim _ _)
  · rfl

/-- The intervals of a product commute with selecting intervals. -/
theorem productIntervals_reindex (h : k + (n - (k + 1) + 1) = n) (φ : c ⟶ morphismIndex n k)
    (I : ∀ q : Fin (n - (k + 1) + 1), IntSimplex (c (lastDirection h q)).len l) (g : c' ⟶ c) :
    (fun i => (productIntervals h φ I i).reindex (g i).toOrderHom) =
      productIntervals h (g ≫ φ) fun q => (I q).reindex (g (lastDirection h q)).toOrderHom := by
  have key : ∀ (i i' : Fin n) (e : i = i') (I' : IntSimplex (c i').len l),
      (I'.reindex (eqToHom (congrArg c e)).toOrderHom).reindex (g i).toOrderHom =
        (I'.reindex (g i').toOrderHom).reindex (eqToHom (congrArg c' e)).toOrderHom := by
    rintro i _ rfl I'
    exact IntSimplex.ext rfl rfl
  funext i
  unfold productIntervals
  split
  · exact IntSimplex.ext rfl rfl
  · exact key _ _ (Fin.ext (show (i : ℕ) = k + ((i : ℕ) - k) by omega)) _

/-- Rotated frames give the rotated coordinates the vectors that the frames give. -/
theorem repr_symm_smul (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (α : X.TopFrame)
    (v : EuclideanSpace ℝ (Fin (n - (k + 1)))) :
    (⟨(g • α).proj, (g • α).basis.repr.symm (orthogonalLinearEquiv g v)⟩ : X.topBundle.Total) =
      ⟨α.proj, α.basis.repr.symm v⟩ :=
  congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin (n - (k + 1)))) α.proj)
    (((g • α).basis.sum_repr_symm (orthogonalLinearEquiv g v)).symm.trans
      ((sum_mulVec_smul_rotateBasis g α.basis (WithLp.ofLp v)).trans
        (α.basis.sum_repr_symm v)))

/-- Rotating the last vectors and keeping the first keeps the split. -/
theorem splitLast_blockInclusion {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    (splitLast (orthogonalLinearEquiv (blockInclusion d g) w)).1 = (splitLast w).1 ∧
      (splitLast (orthogonalLinearEquiv (blockInclusion d g) w)).2 =
        orthogonalLinearEquiv g (splitLast w).2 := by
  obtain ⟨hc, hl⟩ := orthogonalLinearEquiv_blockInclusion g w
  exact ⟨hl, PiLp.ext fun q => hc q⟩

/-- The slots of a manifold with free boundary at a height are the slots moved to that radial
coordinate. -/
theorem wallSlotEmb_shiftInf_add (k : ℕ) (c : ℝ) (x p : ℕ → ℝ) :
    wallSlotEmb k (shiftInf c x) + shiftInf 0 p = shiftInf c (bodySlotEmb k x + p) := by
  rw [wallSlotEmb_shiftInf]
  funext q
  cases q <;> simp [shiftInf]

end StructuredSingularityDatum

end CobordismSingularities
