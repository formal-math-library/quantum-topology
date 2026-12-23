import Canon.AlgebraicTopology.TQFT.OpenClosed.DecoratedSurface
import Canon.Lemmas.OpenClosedTFT.AnnulusSurfaces

/-!
# Tests for open-closed Riemann surfaces

The examples live on the closed annulus `circle × [0, 1]`
(`Canon.Lemmas.OpenClosedTFT.AnnulusSurfaces`): the cylinder with two closed string boundaries,
and the annulus with one boundary circle cut into two open string boundaries and two
boundary-sector segments.
-/

noncomputable section

namespace OpenClosedBorderedSurface.Sanity

open Set OpenClosedBorderedSurface
open scoped Manifold ContDiff

section Pieces

variable {L : Type} (S : OpenClosedBorderedSurface.{0} L)

/-- Every piece lies in the boundary. -/
theorem carrier_subset_boundary (i : Fin S.n) :
    (S.piece i).carrier ⊆ (𝓡∂ 2).boundary S.W := by
  have h := S.isPieceOf i
  rcases hp : S.piece i with ⟨P, ε | ⟨x, y⟩⟩
  · rw [hp] at h
    obtain ⟨x, -, rfl⟩ := h
    exact connectedComponentIn_subset _ _
  · rw [hp] at h
    exact h.1

/-- The pieces tile the boundary: their union is the whole boundary and nothing else. -/
theorem iUnion_carrier_eq_boundary :
    ⋃ i, (S.piece i).carrier = (𝓡∂ 2).boundary S.W :=
  Subset.antisymm (iUnion_subset fun i => carrier_subset_boundary S i) S.boundary_subset

/-- A surface whose cut has no piece has no boundary. -/
theorem boundary_eq_empty_of_n_eq_zero (h : S.n = 0) : (𝓡∂ 2).boundary S.W = ∅ := by
  rw [← iUnion_carrier_eq_boundary]
  have : IsEmpty (Fin S.n) := by
    rw [h]
    infer_instance
  exact iUnion_of_empty _

/-- A piece is connected: a whole circle of the boundary is connected, and so is a segment. -/
theorem isConnected_carrier (i : Fin S.n) : IsConnected (S.piece i).carrier := by
  have h := S.isPieceOf i
  rcases hp : S.piece i with ⟨P, ε | ⟨x, y⟩⟩
  · rw [hp] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact isConnected_connectedComponentIn_iff.2 hx
  · rw [hp] at h
    obtain ⟨-, γ, hγ, rfl, -, -⟩ := h
    exact isConnected_range hγ.continuous

/-- A circle among the pieces is a whole component of the boundary: it contains the component of
each of its points. -/
theorem connectedComponentIn_subset_of_circle {i : Fin S.n} {C : Set S.W} {ε : Bool}
    (h : S.piece i = (C, Sum.inl ε)) {z : S.W} (hz : z ∈ C) :
    connectedComponentIn ((𝓡∂ 2).boundary S.W) z = C := by
  have hi := S.isPieceOf i
  rw [h] at hi
  obtain ⟨x, hx, rfl⟩ := hi
  exact (connectedComponentIn_eq hz).symm

/-- The two ends of a segment are two different points of the segment. -/
theorem ends_of_segment {i : Fin S.n} {I : Set S.W} {x y : S.W}
    (h : S.piece i = (I, Sum.inr (x, y))) : x ∈ I ∧ y ∈ I ∧ x ≠ y := by
  have hi := S.isPieceOf i
  rw [h] at hi
  obtain ⟨-, γ, hγ, rfl, rfl, rfl⟩ := hi
  refine ⟨mem_range_self 0, mem_range_self 1, fun e => ?_⟩
  exact zero_ne_one (hγ.injective e)

/-- The ends of a piece are points of the piece. -/
theorem ends_subset_carrier (i : Fin S.n) : (S.piece i).ends ⊆ (S.piece i).carrier := by
  rcases hp : S.piece i with ⟨P, ε | ⟨x, y⟩⟩
  · exact empty_subset _
  · rintro z (rfl | rfl)
    · exact (ends_of_segment S hp).1
    · exact (ends_of_segment S hp).2.1

/-- A whole circle of the boundary meets no other piece. -/
theorem disjoint_of_circle {i j : Fin S.n} (hij : i ≠ j) {C : Set S.W} {ε : Bool}
    (h : S.piece i = (C, Sum.inl ε)) : Disjoint C (S.piece j).carrier := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have h1 := (S.meet i j hij z ⟨by rw [h]; exact hz, hz'⟩).1
  rw [h] at h1
  exact h1

/-- Two different string boundaries do not meet. -/
theorem disjoint_of_label_eq_none {i j : Fin S.n} (hij : i ≠ j) (hi : S.label i = none)
    (hj : S.label j = none) : Disjoint (S.piece i).carrier (S.piece j).carrier := by
  rw [Set.disjoint_left]
  intro z hz hz'
  exact ((S.meet i j hij z ⟨hz, hz'⟩).2.1 hi) hj

/-- Two different boundary-sector curves do not meet. -/
theorem disjoint_of_label_eq_some {i j : Fin S.n} (hij : i ≠ j) {a b : L}
    (hi : S.label i = some a) (hj : S.label j = some b) :
    Disjoint (S.piece i).carrier (S.piece j).carrier := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have h1 := (S.meet i j hij z ⟨hz, hz'⟩).2.2 (by rw [hj]; exact Option.some_ne_none b)
  rw [hi] at h1
  exact Option.some_ne_none a h1

/-- Through each end of a segment passes exactly one other piece. -/
theorem existsUnique_of_mem_ends {i : Fin S.n} {z : S.W} (hz : z ∈ (S.piece i).ends) :
    ∃! j, j ≠ i ∧ z ∈ (S.piece j).carrier := by
  obtain ⟨j, hji, hzj⟩ := S.ends_subset i z hz
  refine ⟨j, ⟨hji, hzj⟩, ?_⟩
  rintro j' ⟨hj'i, hzj'⟩
  by_contra hne
  have hzi := ends_subset_carrier S i hz
  have h1 := (S.meet i j (Ne.symm hji) z ⟨hzi, hzj⟩).2
  have h2 := (S.meet i j' (Ne.symm hj'i) z ⟨hzi, hzj'⟩).2
  have h3 := (S.meet j j' (Ne.symm hne) z ⟨hzj, hzj'⟩).2
  tauto

/-- The piece that passes through an end of an open string boundary is a boundary-sector curve,
it is a segment, and the point is one of its ends. -/
theorem sector_of_mem_ends_string {i j : Fin S.n} (hi : S.label i = none) {z : S.W}
    (hij : j ≠ i) (hzi : z ∈ (S.piece i).carrier) (hzj : z ∈ (S.piece j).carrier) :
    (∃ a, S.label j = some a) ∧ z ∈ (S.piece j).ends := by
  have h := S.meet j i hij z ⟨hzj, hzi⟩
  refine ⟨Option.ne_none_iff_exists'.1 fun hj => ?_, h.1⟩
  exact (h.2.1 hj) hi

/-- Each end of a boundary-sector segment is an end of an open string boundary. -/
theorem exists_string_of_mem_ends_sector {j : Fin S.n} {a : L} (hj : S.label j = some a)
    {z : S.W} (hz : z ∈ (S.piece j).ends) :
    ∃ i, S.label i = none ∧ z ∈ (S.piece i).ends := by
  obtain ⟨i, hij, hzi⟩ := S.ends_subset j z hz
  have h := S.meet i j hij z ⟨hzi, ends_subset_carrier S j hz⟩
  exact ⟨i, h.2.2 (by rw [hj]; exact Option.some_ne_none a), h.1⟩

/-- A cut of the boundary does not consist of a single segment. -/
theorem not_segment_of_n_eq_one (h : S.n = 1) (i : Fin S.n) (I : Set S.W) (x y : S.W) :
    S.piece i ≠ (I, Sum.inr (x, y)) := by
  intro hp
  have hx : x ∈ (S.piece i).ends := by
    rw [hp]
    exact Or.inl rfl
  obtain ⟨j, hji, -⟩ := S.ends_subset i x hx
  have : Subsingleton (Fin S.n) := by
    rw [h]
    infer_instance
  exact hji (Subsingleton.elim j i)

/-- A boundary with more than one component cannot be cut with fewer than two pieces: a cut with
no piece has no boundary, and a single piece is connected. -/
theorem two_le_n_of_not_isPreconnected_boundary
    (h : ¬ IsPreconnected ((𝓡∂ 2).boundary S.W)) : 2 ≤ S.n := by
  by_contra hn
  have hn' : S.n = 0 ∨ S.n = 1 := by omega
  rcases hn' with h0 | h1
  · rw [boundary_eq_empty_of_n_eq_zero S h0] at h
    exact h isPreconnected_empty
  · have : Subsingleton (Fin S.n) := by
      rw [h1]
      infer_instance
    have i : Fin S.n := ⟨0, by omega⟩
    have hb : (𝓡∂ 2).boundary S.W = (S.piece i).carrier := by
      rw [← iUnion_carrier_eq_boundary]
      refine Subset.antisymm (iUnion_subset fun j => ?_)
        (subset_iUnion (fun j => (S.piece j).carrier) i)
      rw [Subsingleton.elim j i]
    rw [hb] at h
    exact h (isConnected_carrier S i).isPreconnected

end Pieces

section OpenStrings

variable {L : Type} (S : OpenClosedBorderedSurface.{0} L)

/-- Every open string boundary runs from a boundary-sector curve to a boundary-sector curve: it
has a label at each of its two ends. -/
theorem exists_isOpenStringBoundary {i : Fin S.n} {I : Set S.W} {x y : S.W} (hi : S.label i = none)
    (h : S.piece i = (I, Sum.inr (x, y))) : ∃ a b, S.IsOpenStringBoundary i a b := by
  have hx : x ∈ (S.piece i).ends := by
    rw [h]
    exact Or.inl rfl
  have hy : y ∈ (S.piece i).ends := by
    rw [h]
    exact Or.inr rfl
  obtain ⟨j, hji, hxj⟩ := S.ends_subset i x hx
  obtain ⟨k, hki, hyk⟩ := S.ends_subset i y hy
  obtain ⟨⟨a, ha⟩, -⟩ :=
    sector_of_mem_ends_string S hi hji (ends_subset_carrier S i hx) hxj
  obtain ⟨⟨b, hb⟩, -⟩ :=
    sector_of_mem_ends_string S hi hki (ends_subset_carrier S i hy) hyk
  exact ⟨a, b, hi, I, x, y, h, ⟨j, hxj, ha⟩, k, hyk, hb⟩

/-- The two labels of an open string boundary are determined by it. -/
theorem isOpenStringBoundary_unique {i : Fin S.n} {a b a' b' : L} (h : S.IsOpenStringBoundary i a b)
    (h' : S.IsOpenStringBoundary i a' b') : a = a' ∧ b = b' := by
  obtain ⟨-, I, x, y, hp, ⟨j, hxj, hj⟩, k, hyk, hk⟩ := h
  obtain ⟨-, I', x', y', hp', ⟨j', hxj', hj'⟩, k', hyk', hk'⟩ := h'
  rw [hp] at hp'
  obtain ⟨-, hxy⟩ := Prod.mk.inj hp'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hxy)
  constructor
  · by_cases e : j = j'
    · subst e
      exact Option.some.inj (hj.symm.trans hj')
    · exact (Set.disjoint_left.1 (disjoint_of_label_eq_some S e hj hj') hxj hxj').elim
  · by_cases e : k = k'
    · subst e
      exact Option.some.inj (hk.symm.trans hk')
    · exact (Set.disjoint_left.1 (disjoint_of_label_eq_some S e hk hk') hyk hyk').elim

/-- A closed string boundary is not an open string boundary. -/
theorem not_isOpenStringBoundary_of_circle {i : Fin S.n} {C : Set S.W} {ε : Bool}
    (h : S.piece i = (C, Sum.inl ε)) (a b : L) : ¬ S.IsOpenStringBoundary i a b := by
  rintro ⟨-, I, x, y, hp, -⟩
  rw [h] at hp
  exact Sum.inl_ne_inr (Prod.mk.inj hp).2

/-- A boundary-sector curve is not an open string boundary. -/
theorem not_isOpenStringBoundary_of_label {i : Fin S.n} {c : L} (h : S.label i = some c) (a b : L) :
    ¬ S.IsOpenStringBoundary i a b := by
  rintro ⟨hi, -⟩
  rw [h] at hi
  exact Option.some_ne_none c hi

end OpenStrings

section Maps

variable {W W' W'' : Type}

/-- The points of the image of a piece are the images of its points. -/
theorem carrier_map (f : W → W') (p : Piece W) : (p.map f).carrier = f '' p.carrier := by
  rcases p with ⟨P, ε | ⟨x, y⟩⟩ <;> rfl

/-- The ends of the image of a piece are the images of its ends. -/
theorem ends_map (f : W → W') (p : Piece W) : (p.map f).ends = f '' p.ends := by
  rcases p with ⟨P, ε | ⟨x, y⟩⟩
  · exact (image_empty f).symm
  · exact (image_pair f x y).symm

/-- The image of a segment from `x` to `y` is a segment from the image of `x` to that of `y`,
and the image of a circle bears the mark of the circle. -/
theorem map_segment (f : W → W') (I : Set W) (x y : W) :
    Piece.map f (I, Sum.inr (x, y)) = (f '' I, Sum.inr (f x, f y)) ∧
      ∀ (C : Set W) (ε : Bool), Piece.map f (C, Sum.inl ε) = (f '' C, Sum.inl ε) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- The identity map does not move a piece. -/
theorem map_id (p : Piece W) : p.map id = p := by
  rcases p with ⟨P, ε | ⟨x, y⟩⟩
  · exact Prod.ext (image_id P) rfl
  · exact Prod.ext (image_id P) rfl

/-- Moving a piece by two maps in turn is moving it by their composite. -/
theorem map_map (g : W' → W'') (f : W → W') (p : Piece W) :
    (p.map f).map g = p.map (g ∘ f) := by
  rcases p with ⟨P, ε | ⟨x, y⟩⟩
  · exact Prod.ext (image_image g f P) rfl
  · exact Prod.ext (image_image g f P) rfl

end Maps

section Equivalence

variable {L : Type}

/-- Every surface is equivalent to itself. -/
theorem isDiffeomorphic_refl (S : OpenClosedBorderedSurface.{0} L) : S.IsDiffeomorphic S :=
  ⟨Diffeomorph.refl (𝓡∂ 2) S.W ∞, Manifold.Orientation.preserves_diffeomorph_refl _,
    Equiv.refl _, fun i => ⟨map_id (S.piece i), rfl⟩⟩

/-- Equivalence of surfaces is symmetric. -/
theorem isDiffeomorphic_symm {S S' : OpenClosedBorderedSurface.{0} L} (h : S.IsDiffeomorphic S') :
    S'.IsDiffeomorphic S := by
  obtain ⟨f, hf, σ, hσ⟩ := h
  refine ⟨f.symm, hf.diffeomorph_symm, σ.symm, fun i => ?_⟩
  have h1 := hσ (σ.symm i)
  rw [Equiv.apply_symm_apply] at h1
  refine ⟨?_, h1.2.symm⟩
  rw [← h1.1, map_map]
  have h2 : (⇑f.symm ∘ ⇑f : S.W → S.W) = id := funext fun x => f.symm_apply_apply x
  rw [h2, map_id]

/-- Equivalence of surfaces is transitive. -/
theorem isDiffeomorphic_trans {S S' S'' : OpenClosedBorderedSurface.{0} L}
    (h : S.IsDiffeomorphic S') (h' : S'.IsDiffeomorphic S'') : S.IsDiffeomorphic S'' := by
  obtain ⟨f, hf, σ, hσ⟩ := h
  obtain ⟨g, hg, τ, hτ⟩ := h'
  refine ⟨f.trans g, hf.diffeomorph_trans hg, σ.trans τ, fun i => ?_⟩
  refine ⟨?_, (hσ i).2.trans (hτ (σ i)).2⟩
  have h1 : (S.piece i).map (f.trans g) = ((S.piece i).map f).map g := (map_map g f _).symm
  rw [h1, (hσ i).1, (hτ (σ i)).1]
  rfl

/-- Equivalent surfaces have the same number of pieces. -/
theorem n_eq_of_isDiffeomorphic {S S' : OpenClosedBorderedSurface.{0} L}
    (h : S.IsDiffeomorphic S') : S.n = S'.n := by
  obtain ⟨-, -, σ, -⟩ := h
  exact Fin.equiv_iff_eq.1 ⟨σ⟩

/-- Equivalent surfaces are homeomorphic. -/
theorem nonempty_homeomorph_of_isDiffeomorphic {S S' : OpenClosedBorderedSurface.{0} L}
    (h : S.IsDiffeomorphic S') : Nonempty (S.W ≃ₜ S'.W) := by
  obtain ⟨f, -⟩ := h
  exact ⟨f.toHomeomorph⟩

/-- Equivalent surfaces bear the same labels, and have as many string boundaries. -/
theorem exists_label_of_isDiffeomorphic {S S' : OpenClosedBorderedSurface.{0} L}
    (h : S.IsDiffeomorphic S') (l : Option L) (i : Fin S.n) (hi : S.label i = l) :
    ∃ j, S'.label j = l := by
  obtain ⟨f, -, σ, hσ⟩ := h
  exact ⟨σ i, (hσ i).2.symm.trans hi⟩

/-- An equivalence carries an open string boundary from `a` to `b` to an open string boundary
from `a` to `b`. -/
theorem exists_isOpenStringBoundary_of_isDiffeomorphic {S S' : OpenClosedBorderedSurface.{0} L}
    (h : S.IsDiffeomorphic S') {i : Fin S.n} {a b : L} (hi : S.IsOpenStringBoundary i a b) :
    ∃ j, S'.IsOpenStringBoundary j a b := by
  obtain ⟨f, -, σ, hσ⟩ := h
  obtain ⟨hl, I, x, y, hp, ⟨j, hxj, hj⟩, k, hyk, hk⟩ := hi
  refine ⟨σ i, (hσ i).2.symm.trans hl, f '' I, f x, f y, ?_, ⟨σ j, ?_, ?_⟩, σ k, ?_, ?_⟩
  · rw [← (hσ i).1, hp]
    rfl
  · rw [← (hσ j).1, carrier_map]
    exact mem_image_of_mem f hxj
  · exact (hσ j).2.symm.trans hj
  · rw [← (hσ k).1, carrier_map]
    exact mem_image_of_mem f hyk
  · exact (hσ k).2.symm.trans hk

end Equivalence

section Examples

open Surface.CutExamples OpenClosedAnnulus

/-- The identity cylinder: a surface homeomorphic to `circle × [0, 1]` whose boundary is the
union of two disjoint circles, both closed string boundaries; one bears the orientation of the
boundary and the other one the opposite orientation. -/
theorem exists_cylinder (L : Type) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (i j : Fin S.n) (C₀ C₁ : Set S.W),
      Nonempty (S.W ≃ₜ Circle × unitInterval) ∧ S.n = 2 ∧ i ≠ j ∧
      S.piece i = (C₀, Sum.inl true) ∧ S.piece j = (C₁, Sum.inl false) ∧
      S.label i = none ∧ S.label j = none ∧
      (𝓡∂ 2).boundary S.W = C₀ ∪ C₁ ∧ Disjoint C₀ C₁ := by
  have e : (Circle × Set.Icc (0 : ℝ) 1) ≃ₜ Annulus := Manifold.ModelChange.homeomorph _ _ _
  exact ⟨twoCircles ![true, false] fun _ => none, (0 : Fin 2), (1 : Fin 2), range annulusPt,
    range annulusTopPt, ⟨e.symm⟩, rfl, Fin.zero_ne_one, rfl, rfl, rfl, rfl,
    boundary_annulus_eq, disjoint_range_annulusPt_range_annulusTopPt⟩

/-- A closed boundary-sector curve: a surface with a whole circle of its boundary that bears a
label, while the other circle of the boundary is a closed string boundary. -/
theorem exists_closed_sector (L : Type) (a : L) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (i j : Fin S.n) (C₀ C₁ : Set S.W) (ε : Bool),
      S.piece i = (C₀, Sum.inl ε) ∧ S.label i = some a ∧
      S.piece j = (C₁, Sum.inl ε) ∧ S.label j = none ∧
      (𝓡∂ 2).boundary S.W = C₀ ∪ C₁ :=
  ⟨twoCircles ![true, true] ![some a, none], (0 : Fin 2), (1 : Fin 2), range annulusPt,
    range annulusTopPt, true, rfl, rfl, rfl, rfl, boundary_annulus_eq⟩

/-- An open string boundary between two boundary sectors: a surface with a segment `I` from `x`
to `y` which is a string boundary, whose first end `x` lies on a boundary-sector curve with the
label `false` and whose second end `y` lies on one with the label `true`.  It is an open string
boundary from `false` to `true`, and it is not one from `true` to `false`. -/
theorem exists_isOpenStringBoundary_false_true :
    ∃ (S : OpenClosedBorderedSurface.{0} Bool) (i j k : Fin S.n) (I : Set S.W) (x y : S.W),
      S.piece i = (I, Sum.inr (x, y)) ∧ S.label i = none ∧
      x ∈ (S.piece j).carrier ∧ S.label j = some false ∧
      y ∈ (S.piece k).carrier ∧ S.label k = some true ∧
      S.IsOpenStringBoundary i false true ∧ ¬ S.IsOpenStringBoundary i true false := by
  have hx : annulusPt 0 ∈ annulusEdge 3 (2 * Real.pi) :=
    annulusPt_two_pi ▸ right_mem_annulusEdge three_lt_two_pi.le
  have hy : annulusPt 1 ∈ annulusEdge 1 2 := left_mem_annulusEdge (by norm_num)
  have h : (openStrings true false none true).IsOpenStringBoundary (0 : Fin 5) false true :=
    ⟨rfl, _, _, _, rfl, ⟨(3 : Fin 5), hx, rfl⟩, (1 : Fin 5), hy, rfl⟩
  refine ⟨openStrings true false none true, (0 : Fin 5), (3 : Fin 5), (1 : Fin 5), _, _, _,
    rfl, rfl, hx, rfl, hy, rfl, h, fun h' => ?_⟩
  exact absurd (isOpenStringBoundary_unique _ h h').1 (by decide)

/-- A string boundary and a boundary-sector curve can have a point in common. -/
theorem exists_string_inter_sector :
    ∃ (S : OpenClosedBorderedSurface.{0} Bool) (i j : Fin S.n) (z : S.W),
      S.label i = none ∧ S.label j = some true ∧
      z ∈ (S.piece i).carrier ∧ z ∈ (S.piece j).carrier :=
  ⟨openStrings true false none true, (0 : Fin 5), (1 : Fin 5), annulusPt 1, rfl, rfl,
    right_mem_annulusEdge (by norm_num), left_mem_annulusEdge (by norm_num)⟩

/-- A boundary-sector segment is not an open string boundary, whatever the labels: a surface
with a segment that bears the label `true` and is no open string boundary. -/
theorem exists_sector_segment :
    ∃ (S : OpenClosedBorderedSurface.{0} Bool) (j : Fin S.n) (I : Set S.W) (x y : S.W),
      S.piece j = (I, Sum.inr (x, y)) ∧ S.label j = some true ∧
      ∀ a b, ¬ S.IsOpenStringBoundary j a b :=
  ⟨openStrings true false none true, (1 : Fin 5), _, _, _, rfl, rfl,
    fun a b => not_isOpenStringBoundary_of_label _ rfl a b⟩

/-- The label of a boundary-sector curve matters: two surfaces whose cuts are matched piece by
piece by an orientation-preserving diffeomorphism, string boundaries to string boundaries, and
which are not equivalent, because a boundary-sector curve bears the label `false` on one and the
label `true` on the other. -/
theorem exists_not_isDiffeomorphic_of_label :
    ∃ (S S' : OpenClosedBorderedSurface.{0} Bool) (f : S.W ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.W)
      (σ : Fin S.n ≃ Fin S'.n), S.orientation.Preserves S'.orientation f ∧
      (∀ i, (S.piece i).map f = S'.piece (σ i)) ∧
      (∀ i, S.label i = none ↔ S'.label (σ i) = none) ∧ ¬ S.IsDiffeomorphic S' := by
  refine ⟨twoCircles ![true, true] ![some false, none],
    twoCircles ![true, true] ![some true, none], Diffeomorph.refl (𝓡∂ 2) Annulus ∞,
    Equiv.refl (Fin 2), Manifold.Orientation.preserves_diffeomorph_refl _,
    fun i => map_id _, fun i => ?_, ?_⟩
  · fin_cases i <;> decide
  · rintro ⟨f, -, σ, hσ⟩
    have h := (hσ (0 : Fin 2)).2
    generalize σ (0 : Fin 2) = k at h
    fin_cases k <;> simp [twoCircles] at h

/-- The orientation of a circle matters: two surfaces whose pieces have the same points and the
same labels, matched by an orientation-preserving diffeomorphism, and which are not equivalent,
because both circles bear the orientation of the boundary on one, and only one circle on the
other. -/
theorem exists_not_isDiffeomorphic_of_mark :
    ∃ (S S' : OpenClosedBorderedSurface.{0} Bool) (f : S.W ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.W)
      (σ : Fin S.n ≃ Fin S'.n), S.orientation.Preserves S'.orientation f ∧
      (∀ i, ((S.piece i).map f).carrier = (S'.piece (σ i)).carrier) ∧
      (∀ i, S.label i = S'.label (σ i)) ∧ ¬ S.IsDiffeomorphic S' := by
  refine ⟨twoCircles ![true, true] fun _ => none, twoCircles ![true, false] fun _ => none,
    Diffeomorph.refl (𝓡∂ 2) Annulus ∞, Equiv.refl (Fin 2),
    Manifold.Orientation.preserves_diffeomorph_refl _, fun i => ?_, fun i => rfl, ?_⟩
  · fin_cases i <;> exact (carrier_map _ _).trans (image_id _)
  · rintro ⟨f, -, σ, hσ⟩
    obtain ⟨i, hi⟩ := σ.surjective (1 : Fin 2)
    have h := (hσ i).1
    rw [hi] at h
    fin_cases i <;> simp [twoCircles, circlePiece, Piece.map] at h

end Examples

end OpenClosedBorderedSurface.Sanity

end
