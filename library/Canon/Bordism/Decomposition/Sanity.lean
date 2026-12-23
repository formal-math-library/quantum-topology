/-
Tests for decompositions of a cobordism into two cobordisms along a cut.
-/
import Canon.Bordism.Decomposition
import Canon.Bordism.Category
import Canon.Bordism.Cylinder
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.GluingClosed
import Canon.Lemmas.Bordism.GluingFields
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Bordism.MorseModelsPants
import Canon.Lemmas.Bordism.MorsePeel
import Canon.Lemmas.Bordism.PantsUnit
import Canon.Lemmas.Bordism.SlicingConnected
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Tests for `Canon.Bordism.Decomposition`

What a decomposition is: a cobordism has a decomposition with given pieces exactly when its class
is the composite of their classes in the bordism category, and the pieces determine it up to
equivalence.

Examples: the glued bordism is decomposed into the two bordisms it is made of; every cobordism
is decomposed near its incoming end into a cylinder and a copy of itself, and likewise near its
outgoing end; the cylinder is decomposed into the two halves of a snake; the cylinder over the
circle is decomposed into a disc beside a cylinder and a pair of pants; a surface with a Morse
function is decomposed along a level above its lowest critical point, the pieces being the parts
below and above the level and the cut the level set, and the pair of pants is decomposed in this
way above its saddle; the upper part carries the Morse function again, so that the surface is cut
successively along an increasing sequence of regular values which separate the critical points,
into three pieces for two such values.

Properties: the two pieces cover the cobordism and meet exactly along the cut, which is closed,
lies in the interior and has a product neighbourhood; its complement is the union of two
disjoint open sets, the two pieces without the cut; the incoming boundary lies in the first
piece and not in the second, the outgoing boundary in the second and not in the first; the
positive normal of the cut, followed by its orientation, gives the orientation of the cobordism
on the side of the second piece and the opposite one on the side of the first.

What is not a decomposition: a connected cobordism is not cut along the empty manifold into two
pieces with points, so that a sphere is not decomposed into two spheres, and the cylinder over
the circle is not decomposed into a cap followed by a disc.
-/

namespace BordismB.DecompositionSanity

open scoped Manifold ContDiff Topology
open Set Function Manifold

/-! ### Decompositions and composition -/

/-- **Decompositions are factorisations.**  A cobordism `X` has a decomposition with cut `N` and
pieces `W₁` and `W₂` exactly when the class of `X` in the bordism category is the composite of
the classes of `W₁` and `W₂`. -/
theorem exists_decomposition_iff_comp_eq {m : ℕ} {M N P : ClosedOrientedManifold m}
    (W₁ : BordismB M N) (W₂ : BordismB N P) (X : BordismB M P) :
    (∃ d : Decomposition X,
      (⟨d.cut, d.first, d.second⟩ : Σ L : ClosedOrientedManifold m, BordismB M L × BordismB L P) =
        ⟨N, W₁, W₂⟩) ↔ (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk X := by
  constructor
  · rintro ⟨⟨cut, first, second, j₁, j₂, h⟩, hd⟩
    obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.1 hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hd)
    exact Hom.mk_comp_mk_eq_of_isGluing h
  · intro h
    obtain ⟨j₁, j₂, hj⟩ := Hom.mk_comp_mk_eq_mk_iff.1 h
    exact ⟨⟨N, W₁, W₂, j₁, j₂, hj⟩, rfl⟩

/-- The class of a decomposed cobordism is the composite of the classes of the two pieces. -/
theorem mk_first_comp_mk_second {m : ℕ} {M P : ClosedOrientedManifold m} {X : BordismB M P}
    (d : Decomposition X) : (Hom.mk d.first).comp (Hom.mk d.second) = Hom.mk X :=
  Hom.mk_comp_mk_eq_of_isGluing d.isGluing

/-- The pieces of a decomposition determine the cobordism up to equivalence: it is equivalent to
the bordism obtained by gluing them. -/
theorem glue_equiv {m : ℕ} {M P : ClosedOrientedManifold m} {X : BordismB M P}
    (d : Decomposition X) : (glue d.first d.second).Equiv X :=
  Hom.mk_comp_mk_eq_mk_iff_equiv.1 (mk_first_comp_mk_second d)

/-- Two cobordisms with decompositions into the same pieces are equivalent. -/
theorem equiv_of_pieces_eq {m : ℕ} {M P : ClosedOrientedManifold m} {X X' : BordismB M P}
    (d : Decomposition X) (d' : Decomposition X')
    (h : (⟨d.cut, d.first, d.second⟩ :
        Σ L : ClosedOrientedManifold m, BordismB M L × BordismB L P) =
      ⟨d'.cut, d'.first, d'.second⟩) : X.Equiv X' := by
  obtain ⟨cut, first, second, j₁, j₂, hj⟩ := d
  obtain ⟨cut', first', second', j₁', j₂', hj'⟩ := d'
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h)
  exact hj.equiv hj'

/-! ### Examples -/

/-- The bordism obtained by gluing `W₁` and `W₂` along `N` is decomposed into `W₁` and `W₂`. -/
theorem exists_decomposition_glue {m : ℕ} {M N P : ClosedOrientedManifold m} (W₁ : BordismB M N)
    (W₂ : BordismB N P) :
    ∃ d : Decomposition (glue W₁ W₂),
      (⟨d.cut, d.first, d.second⟩ : Σ L : ClosedOrientedManifold m, BordismB M L × BordismB L P) =
        ⟨N, W₁, W₂⟩ :=
  ⟨⟨N, W₁, W₂, glueInl W₁ W₂, glueInr W₁ W₂, isGluing_glue W₁ W₂⟩, rfl⟩

/-- **The collar decomposition near the incoming end.**  Every cobordism `W` from `M` to `N` is
decomposed, along a copy of `M`, into the cylinder over `M` and a copy of `W`. -/
theorem exists_decomposition_cylinder_self {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) :
    ∃ d : Decomposition W,
      (⟨d.cut, d.first, d.second⟩ : Σ L : ClosedOrientedManifold m, BordismB M L × BordismB L N) =
        ⟨M, cylinder M, W⟩ := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_cylinder_self W
  exact ⟨⟨M, cylinder M, W, j₁, j₂, h⟩, rfl⟩

/-- **The collar decomposition near the outgoing end.**  Every cobordism `W` from `M` to `N` is
decomposed, along a copy of `N`, into a copy of `W` and the cylinder over `N`. -/
theorem exists_decomposition_self_cylinder {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) :
    ∃ d : Decomposition W,
      (⟨d.cut, d.first, d.second⟩ : Σ L : ClosedOrientedManifold m, BordismB M L × BordismB L N) =
        ⟨N, W, cylinder N⟩ := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder W
  exact ⟨⟨N, W, cylinder N, j₁, j₂, h⟩, rfl⟩

open ClosedOrientedManifold in
/-- **The snake decomposition of a cylinder.**  The cylinder over `M`, read as a cobordism from
`∅ ⊔ M` to `M ⊔ ∅`, is decomposed along `M ⊔ (M̄ ⊔ M)` into a bent cylinder beside a cylinder and
a cylinder beside a bent cylinder. -/
theorem exists_decomposition_snake {m : ℕ} (M : ClosedOrientedManifold m) :
    ∃ d : Decomposition
        (((cylinder M).relabelIn (emptySum M) (preserves_emptySum M)).relabelOut (sumEmpty M).symm
          (preserves_symm (sumEmpty M) (preserves_sumEmpty M))),
      (⟨d.cut, d.first, d.second⟩ : Σ L : ClosedOrientedManifold m,
          BordismB ((ClosedOrientedManifold.empty m).sum M) L ×
            BordismB L (M.sum (ClosedOrientedManifold.empty m))) =
        ⟨M.sum (M.reverse.sum M),
          ((cylinder M).bendIn.sum (cylinder M)).relabelOut (sumAssoc M M.reverse M)
            (preserves_sumAssoc M M.reverse M),
          (cylinder M).sum (cylinder M).bendOut⟩ := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_zigzag_cylinder M
  exact ⟨⟨_, _, _, j₁, j₂, h⟩, rfl⟩

open ClosedOrientedManifold in
/-- The cylinder over the circle, read as a cobordism from `∅ ⊔ S¹` to `S¹`, is decomposed
along two circles into a disc beside a cylinder and a pair of pants. -/
theorem exists_decomposition_cylinder_disc_pants :
    ∃ d : Decomposition
        ((cylinder circle).relabelIn (emptySum circle) (preserves_emptySum circle)),
      (⟨d.cut, d.first, d.second⟩ : Σ L : ClosedOrientedManifold 1,
          BordismB ((ClosedOrientedManifold.empty 1).sum circle) L × BordismB L circle) =
        ⟨circle.sum circle, disc.sum (cylinder circle), pants⟩ := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_disc_cylinder_pants
  exact ⟨⟨_, _, _, j₁, j₂, h⟩, rfl⟩

/-! ### The pieces and the cut inside the cobordism -/

/-- The two pieces of a decomposition cover the cobordism. -/
theorem range_inclFirst_union_range_inclSecond {m : ℕ} {M P : ClosedOrientedManifold m}
    {X : BordismB M P} (d : Decomposition X) : range d.inclFirst ∪ range d.inclSecond = univ :=
  d.isGluing.range_union

/-- The cut is seen in the cobordism through either piece: the two inclusions agree on it. -/
theorem inclFirst_outCollar_zero {m : ℕ} {M P : ClosedOrientedManifold m} {X : BordismB M P}
    (d : Decomposition X) (y : d.cut.carrier) :
    d.inclFirst (d.first.outCollar (halfLineMk 0, y)) =
      d.inclSecond (d.second.inCollar (halfLineMk 0, y)) :=
  d.isGluing.seam y

/-- The two pieces of a decomposition meet exactly along the cut. -/
theorem range_inclFirst_inter_range_inclSecond {m : ℕ} {M P : ClosedOrientedManifold m}
    {X : BordismB M P} (d : Decomposition X) :
    range d.inclFirst ∩ range d.inclSecond =
      range fun y : d.cut.carrier => d.inclFirst (d.first.outCollar (halfLineMk 0, y)) := by
  ext x
  constructor
  · rintro ⟨⟨w₁, rfl⟩, ⟨w₂, hw⟩⟩
    obtain ⟨y, rfl, -⟩ := (d.isGluing.eq_iff w₁ w₂).1 hw.symm
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨_, (d.isGluing.seam y).symm⟩⟩

/-- The two pieces of a decomposition are closed subsets of the cobordism. -/
theorem isClosed_range_incl {m : ℕ} {M P : ClosedOrientedManifold m} {X : BordismB M P}
    (d : Decomposition X) : IsClosed (range d.inclFirst) ∧ IsClosed (range d.inclSecond) :=
  ⟨(isCompact_range d.isGluing.continuous_left).isClosed,
    (isCompact_range d.isGluing.continuous_right).isClosed⟩

/-- The cut is a closed subset of the cobordism. -/
theorem isClosed_range_cut {m : ℕ} {M P : ClosedOrientedManifold m} {X : BordismB M P}
    (d : Decomposition X) :
    IsClosed
      (range fun y : d.cut.carrier => d.inclFirst (d.first.outCollar (halfLineMk 0, y))) := by
  rw [← range_inclFirst_inter_range_inclSecond]
  exact (isClosed_range_incl d).1.inter (isClosed_range_incl d).2

/-- **The cut separates.**  The complement of the cut is the union of two disjoint open sets: the
first piece without the cut, which is the complement of the second piece, and the second piece
without the cut, which is the complement of the first. -/
theorem compl_range_cut {m : ℕ} {M P : ClosedOrientedManifold m} {X : BordismB M P}
    (d : Decomposition X) :
    (range fun y : d.cut.carrier => d.inclFirst (d.first.outCollar (halfLineMk 0, y)))ᶜ =
        (range d.inclSecond)ᶜ ∪ (range d.inclFirst)ᶜ ∧
      IsOpen (range d.inclSecond)ᶜ ∧ IsOpen (range d.inclFirst)ᶜ ∧
      Disjoint (range d.inclSecond)ᶜ (range d.inclFirst)ᶜ := by
  refine ⟨?_, (isClosed_range_incl d).2.isOpen_compl, (isClosed_range_incl d).1.isOpen_compl, ?_⟩
  · rw [← range_inclFirst_inter_range_inclSecond, compl_inter, union_comm]
  · rw [disjoint_compl_left_iff_subset, compl_subset_iff_union]
    exact range_inclFirst_union_range_inclSecond d

/-- The cut lies in the interior of the cobordism. -/
theorem isInteriorPoint_cut {m : ℕ} {M P : ClosedOrientedManifold m} {X : BordismB M P}
    (d : Decomposition X) (y : d.cut.carrier) :
    (𝓡∂ (m + 1)).IsInteriorPoint (d.inclFirst (d.first.outCollar (halfLineMk 0, y))) :=
  isInteriorPoint_seam_of_bicollar (j₁ := d.inclFirst) (j₂ := d.inclSecond)
    (d.isGluing.isLocalDiffeomorphAt_bicollar y)

/-- The cut has a product neighbourhood: the collars of the cut in the two pieces fit together
to a map `ℝ × cut → X` which is a local diffeomorphism at the points of the cut, so that the cut
is a submanifold of codimension one. -/
theorem isLocalDiffeomorphAt_bicollar {m : ℕ} {M P : ClosedOrientedManifold m} {X : BordismB M P}
    (d : Decomposition X) (y : d.cut.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (bicollar d.first d.second d.inclFirst d.inclSecond) (0, y) :=
  d.isGluing.isLocalDiffeomorphAt_bicollar y

/-! ### The boundary -/

/-- The incoming boundary of the cobordism is the incoming boundary of the first piece. -/
theorem inclFirst_inCollar_zero {m : ℕ} {M P : ClosedOrientedManifold m} {X : BordismB M P}
    (d : Decomposition X) (x : M.carrier) :
    d.inclFirst (d.first.inCollar (halfLineMk 0, x)) = X.inCollar (halfLineMk 0, x) :=
  d.isGluing.inCollar_zero x

/-- The incoming boundary of the cobordism does not meet the second piece. -/
theorem inCollar_zero_notMem_range_inclSecond {m : ℕ} {M P : ClosedOrientedManifold m}
    {X : BordismB M P} (d : Decomposition X) (x : M.carrier) :
    X.inCollar (halfLineMk 0, x) ∉ range d.inclSecond := by
  rintro ⟨w, hw⟩
  exact d.isGluing.right_not_mem_inSeam w
    ((mem_image_collar_zero_iff _ _).2 ⟨x, hw⟩)

/-- The outgoing boundary of the cobordism is the outgoing boundary of the second piece. -/
theorem inclSecond_outCollar_zero {m : ℕ} {M P : ClosedOrientedManifold m} {X : BordismB M P}
    (d : Decomposition X) (z : P.carrier) :
    d.inclSecond (d.second.outCollar (halfLineMk 0, z)) = X.outCollar (halfLineMk 0, z) :=
  d.isGluing.outCollar_zero z

/-- The outgoing boundary of the cobordism does not meet the first piece. -/
theorem outCollar_zero_notMem_range_inclFirst {m : ℕ} {M P : ClosedOrientedManifold m}
    {X : BordismB M P} (d : Decomposition X) (z : P.carrier) :
    X.outCollar (halfLineMk 0, z) ∉ range d.inclFirst := by
  rintro ⟨w, hw⟩
  exact d.isGluing.left_not_mem_outSeam w
    ((mem_image_collar_zero_iff _ _).2 ⟨z, hw⟩)

/-! ### The orientation of the cut -/

/-- **The positive normal of the cut points into the second piece.**  Near the cut, on the side
of the second piece, the collar `[0, ∞) × cut → X` of the cut preserves orientation: the normal
direction pointing into the second piece, followed by the orientation of the cut, gives the
orientation of the cobordism. -/
theorem preservesAt_inclSecond_inCollar {m : ℕ} {M P : ClosedOrientedManifold m}
    {X : BordismB M P} (d : Decomposition X) (q : EuclideanHalfSpace 1 × d.cut.carrier)
    (hq : q.1.1 0 ≠ 0) :
    (BordismB.halfLine.prod d.cut.orientation).PreservesAt X.orientation
      (fun q => d.inclSecond (d.second.inCollar q)) q := by
  have hw : d.second.inCollar q ∉ d.second.inCollar '' {p | p.1.1 0 = 0} := by
    rintro ⟨p, hp, hpq⟩
    exact hq (d.second.injective_inCollar hpq ▸ hp)
  exact (d.isGluing.preservesAt_right _ hw).comp (d.second.preserves_inCollar q)
    ((d.isGluing.isLocalDiffeomorphAt_right _ hw).contMDiffAt.mdifferentiableAt (by simp))
    ((d.second.isLocalDiffeomorph_inCollar q).contMDiffAt.mdifferentiableAt (by simp))

/-- On the side of the first piece the collar `[0, ∞) × cut → X` of the cut reverses
orientation: there the normal direction pointing into the piece is the negative normal of the
cut. -/
theorem preservesAt_neg_inclFirst_outCollar {m : ℕ} {M P : ClosedOrientedManifold m}
    {X : BordismB M P} (d : Decomposition X) (q : EuclideanHalfSpace 1 × d.cut.carrier)
    (hq : q.1.1 0 ≠ 0) :
    (BordismB.halfLine.prod d.cut.orientation).PreservesAt (-X.orientation)
      (fun q => d.inclFirst (d.first.outCollar q)) q := by
  have hw : d.first.outCollar q ∉ d.first.outCollar '' {p | p.1.1 0 = 0} := by
    rintro ⟨p, hp, hpq⟩
    exact hq (d.first.injective_outCollar hpq ▸ hp)
  exact (Orientation.preservesAt_neg_neg_iff.2 (d.isGluing.preservesAt_left _ hw)).comp
    (d.first.reverses_outCollar q)
    ((d.isGluing.isLocalDiffeomorphAt_left _ hw).contMDiffAt.mdifferentiableAt (by simp))
    ((d.first.isLocalDiffeomorph_outCollar q).contMDiffAt.mdifferentiableAt (by simp))

/-! ### Cutting along a level of a Morse function -/

/-- **The decomposition along a level set.**  Let `f` be a Morse function on the surface `W`
with values in `[a, b]`, equal to `a` on the incoming and to `b` on the outgoing boundary, and
let `t < b` be a level such that exactly one critical point of `f` lies at or below `t`, strictly
below it; in particular `t` is a regular value.  Then `W` has a decomposition whose first piece
is the part `f ≤ t`, whose second piece is the part `t ≤ f`, and whose cut is the level set
`f = t`. -/
theorem exists_decomposition_of_level {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {f : W.carrier → ℝ} {a b t : ℝ} (h : IsMorseOn W f a b) {p : W.carrier}
    (hp : p ∈ criticalSet W f) (hpt : f p < t) (htb : t < b)
    (hle : ∀ x ∈ criticalSet W f, f x ≤ t → x = p) :
    ∃ d : Decomposition W, range d.inclFirst = {x | f x ≤ t} ∧
      range d.inclSecond = {x | t ≤ f x} ∧
      (range fun y : d.cut.carrier => d.inclFirst (d.first.outCollar (halfLineMk 0, y))) =
        {x | f x = t} := by
  obtain ⟨L, E, W', j₁, j₂, hglue, -, -, h₁, h₂, -, -⟩ := h.exists_isGluing_of_level hp hpt htb hle
  refine ⟨⟨L, E, W', j₁, j₂, hglue⟩, h₁, h₂, ?_⟩
  rw [← range_inclFirst_inter_range_inclSecond ⟨L, E, W', j₁, j₂, hglue⟩]
  change range j₁ ∩ range j₂ = _
  rw [h₁, h₂]
  ext x
  exact ⟨fun hx => le_antisymm hx.1 hx.2, fun hx => ⟨le_of_eq hx, ge_of_eq hx⟩⟩

/-- **The pair of pants cut above its saddle.**  The pair of pants has a Morse function `F` with
values in `[0, 1]` whose only critical point is a saddle at the level `1 / 2`, and a
decomposition into the parts `F ≤ 3 / 4` and `3 / 4 ≤ F` along the level set `F = 3 / 4`. -/
theorem exists_decomposition_pants_level :
    ∃ (F : pants.carrier → ℝ) (d : Decomposition pants), IsMorseOn pants F 0 1 ∧
      (∀ x ∈ criticalSet pants F, F x = 1 / 2) ∧
      range d.inclFirst = {x | F x ≤ 3 / 4} ∧ range d.inclSecond = {x | 3 / 4 ≤ F x} ∧
      (range fun y : d.cut.carrier => d.inclFirst (d.first.outCollar (halfLineMk 0, y))) =
        {x | F x = 3 / 4} := by
  obtain ⟨F, p, σ, hF, hc, hFp, -⟩ :=
    exists_isMorseOn_pants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
  have hp : p ∈ criticalSet pants F := by rw [hc]; exact mem_singleton p
  obtain ⟨d, h₁, h₂, h₃⟩ := exists_decomposition_of_level hF hp (t := 3 / 4)
    (by rw [hFp]; norm_num) (by norm_num) fun x hx _ => by rw [hc] at hx; exact hx
  refine ⟨F, d, hF, fun x hx => ?_, h₁, h₂, h₃⟩
  rw [hc] at hx
  rw [mem_singleton_iff.1 hx, hFp]

/-! ### Cutting along a sequence of levels -/

/-- **The cut can be repeated.**  In the decomposition along a level `t` above the lowest
critical point, the second piece, the part `t ≤ f`, carries the Morse function `f` again, now
with values in `[t, b]`, and its critical points are the critical points of `f` which lie in
it. -/
theorem exists_decomposition_of_level_isMorseOn {M N : ClosedOrientedManifold 1}
    {W : BordismB M N} {f : W.carrier → ℝ} {a b t : ℝ} (h : IsMorseOn W f a b) {p : W.carrier}
    (hp : p ∈ criticalSet W f) (hpt : f p < t) (htb : t < b)
    (hle : ∀ x ∈ criticalSet W f, f x ≤ t → x = p) :
    ∃ d : Decomposition W, range d.inclFirst = {x | f x ≤ t} ∧
      range d.inclSecond = {x | t ≤ f x} ∧ IsMorseOn d.second (f ∘ d.inclSecond) t b ∧
      criticalSet d.second (f ∘ d.inclSecond) = d.inclSecond ⁻¹' criticalSet W f := by
  obtain ⟨L, E, W', j₁, j₂, hglue, -, -, h₁, h₂, hmorse, hcrit⟩ :=
    h.exists_isGluing_of_level hp hpt htb hle
  exact ⟨⟨L, E, W', j₁, j₂, hglue⟩, h₁, h₂, hmorse, hcrit⟩

/-- The cobordism `W` is cut along the levels of the list, one after the other: it has a
decomposition into the parts `f ≤ t` and `t ≤ f` for the first level `t`, and the second piece
is cut in the same way along the remaining levels. -/
def IsCutAlong {N : ClosedOrientedManifold 1} :
    List ℝ → ∀ {M : ClosedOrientedManifold 1} (W : BordismB M N), (W.carrier → ℝ) → Prop
  | [], _, _, _ => True
  | t :: ts, _, W, f => ∃ d : Decomposition W, range d.inclFirst = {x | f x ≤ t} ∧
      range d.inclSecond = {x | t ≤ f x} ∧ IsCutAlong ts d.second (f ∘ d.inclSecond)

/-- Cutting along the levels `t, t₂, …` is a decomposition along the level `t`, into the parts
`f ≤ t` and `t ≤ f`, whose second piece is cut along the remaining levels `t₂, …`. -/
theorem isCutAlong_cons {M N : ClosedOrientedManifold 1} (W : BordismB M N) (f : W.carrier → ℝ)
    (t : ℝ) (ts : List ℝ) :
    IsCutAlong (t :: ts) W f ↔ ∃ d : Decomposition W, range d.inclFirst = {x | f x ≤ t} ∧
      range d.inclSecond = {x | t ≤ f x} ∧ IsCutAlong ts d.second (f ∘ d.inclSecond) :=
  Iff.rfl

/-- **The decomposition along a sequence of regular values.**  Let `f` be a Morse function on
the surface `W` with values in `[a, b]` and let `t₁ < t₂ < … < tₖ < b` be regular values of `f`
such that exactly one critical point lies below `t₁` and exactly one between any two consecutive
levels.  Then `W` has a decomposition along the level `t₁` into the parts `f ≤ t₁` and
`t₁ ≤ f`, the second piece has one along the level `t₂`, and so on along the whole sequence. -/
theorem exists_decomposition_of_levels {N : ClosedOrientedManifold 1} (ts : List ℝ) :
    ∀ (t : ℝ) {M : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ},
      IsMorseOn W f a b → (t :: ts).Pairwise (· < ·) → (∀ s ∈ t :: ts, s < b) →
      (∀ s ∈ t :: ts, ∀ x ∈ criticalSet W f, f x ≠ s) →
      (∃! x, x ∈ criticalSet W f ∧ f x < t) →
      (∀ q ∈ (t :: ts).zip ts, ∃! x, x ∈ criticalSet W f ∧ q.1 < f x ∧ f x < q.2) →
      ∃ d : Decomposition W, range d.inclFirst = {x | f x ≤ t} ∧
        range d.inclSecond = {x | t ≤ f x} ∧ IsCutAlong ts d.second (f ∘ d.inclSecond) := by
  induction ts with
  | nil =>
    intro t M W f a b h _ hb hreg hone _
    obtain ⟨p, ⟨hp, hpt⟩, huniq⟩ := hone
    obtain ⟨d, h₁, h₂, -, -⟩ := exists_decomposition_of_level_isMorseOn h hp hpt
      (hb t List.mem_cons_self) fun x hx hxt =>
        huniq x ⟨hx, lt_of_le_of_ne hxt (hreg t List.mem_cons_self x hx)⟩
    exact ⟨d, h₁, h₂, trivial⟩
  | cons t' ts ih =>
    intro t M W f a b h hsorted hb hreg hone hslab
    obtain ⟨p, ⟨hp, hpt⟩, huniq⟩ := hone
    obtain ⟨d, h₁, h₂, hmorse, hcrit⟩ := exists_decomposition_of_level_isMorseOn h hp hpt
      (hb t List.mem_cons_self) fun x hx hxt =>
        huniq x ⟨hx, lt_of_le_of_ne hxt (hreg t List.mem_cons_self x hx)⟩
    refine ⟨d, h₁, h₂, ?_⟩
    have hinj : Injective d.inclSecond := d.isGluing.injective_right
    have hmem : ∀ x', x' ∈ criticalSet d.second (f ∘ d.inclSecond) ↔
        d.inclSecond x' ∈ criticalSet W f := fun x' => by rw [hcrit]; rfl
    have hge : ∀ x', t ≤ f (d.inclSecond x') := fun x' => by
      have : d.inclSecond x' ∈ range d.inclSecond := mem_range_self x'
      rwa [h₂] at this
    -- a critical point of `f` above the level `t` is a critical point of the second piece
    have key : ∀ s u : ℝ, t ≤ s → (∃! x, x ∈ criticalSet W f ∧ s < f x ∧ f x < u) →
        ∃! x', x' ∈ criticalSet d.second (f ∘ d.inclSecond) ∧
          s < (f ∘ d.inclSecond) x' ∧ (f ∘ d.inclSecond) x' < u := by
      rintro s u hts ⟨x, ⟨hx, hsx, hxu⟩, hux⟩
      obtain ⟨x', rfl⟩ : x ∈ range d.inclSecond := by
        rw [h₂]
        exact hts.trans hsx.le
      exact ⟨x', ⟨(hmem x').2 hx, hsx, hxu⟩, fun y' hy' =>
        hinj (hux _ ⟨(hmem y').1 hy'.1, hy'.2.1, hy'.2.2⟩)⟩
    have ht' : t < t' := List.rel_of_pairwise_cons hsorted List.mem_cons_self
    refine ih t' hmorse hsorted.of_cons (fun s hs => hb s (List.mem_cons_of_mem _ hs))
      (fun s hs x' hx' => hreg s (List.mem_cons_of_mem _ hs) _ ((hmem x').1 hx')) ?_ ?_
    · obtain ⟨x', ⟨hx', -, hxt'⟩, hux'⟩ := key t t' le_rfl (hslab (t, t') List.mem_cons_self)
      exact ⟨x', ⟨hx', hxt'⟩, fun y' hy' => hux' y' ⟨hy'.1, lt_of_le_of_ne (hge y')
        (hreg t List.mem_cons_self _ ((hmem y').1 hy'.1)).symm, hy'.2⟩⟩
    · intro q hq
      have hq₁ : q.1 ∈ t' :: ts := (List.of_mem_zip (a := q.1) (b := q.2) hq).1
      exact key q.1 q.2 (List.rel_of_pairwise_cons hsorted hq₁).le
        (hslab q (List.mem_cons_of_mem _ hq))

/-- **Three pieces.**  Let `f` be a Morse function on the surface `W` with values in `[a, b]`
and let `t₁ < t₂ < b` be regular values of `f` with exactly one critical point below `t₁` and
exactly one between `t₁` and `t₂`.  Then `W` is cut along the level `t₁`, and its upper part
along the level `t₂`, into three cobordisms: the parts `f ≤ t₁`, `t₁ ≤ f ≤ t₂` and `t₂ ≤ f`. -/
theorem exists_decomposition_of_two_levels {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {f : W.carrier → ℝ} {a b t₁ t₂ : ℝ} (h : IsMorseOn W f a b) (ht : t₁ < t₂) (htb : t₂ < b)
    (hreg₁ : ∀ x ∈ criticalSet W f, f x ≠ t₁) (hreg₂ : ∀ x ∈ criticalSet W f, f x ≠ t₂)
    (hone₁ : ∃! x, x ∈ criticalSet W f ∧ f x < t₁)
    (hone₂ : ∃! x, x ∈ criticalSet W f ∧ t₁ < f x ∧ f x < t₂) :
    ∃ (d : Decomposition W) (d' : Decomposition d.second),
      range d.inclFirst = {x | f x ≤ t₁} ∧
      range (d.inclSecond ∘ d'.inclFirst) = {x | t₁ ≤ f x ∧ f x ≤ t₂} ∧
      range (d.inclSecond ∘ d'.inclSecond) = {x | t₂ ≤ f x} := by
  obtain ⟨d, h₁, h₂, d', h₁', h₂', -⟩ := exists_decomposition_of_levels [t₂] t₁ h
    (by simp [ht]) (by simp [htb, ht.trans htb])
    (by simpa using ⟨hreg₁, hreg₂⟩) hone₁ (by simpa using hone₂)
  refine ⟨d, d', h₁, ?_, ?_⟩
  · rw [range_comp, h₁']
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : d.inclSecond y ∈ range d.inclSecond := mem_range_self y
      rw [h₂] at this
      exact ⟨this, hy⟩
    · rintro ⟨hx₁, hx₂⟩
      obtain ⟨y, rfl⟩ : x ∈ range d.inclSecond := by rw [h₂]; exact hx₁
      exact ⟨y, hx₂, rfl⟩
  · rw [range_comp, h₂']
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      obtain ⟨y, rfl⟩ : x ∈ range d.inclSecond := by rw [h₂]; exact ht.le.trans hx
      exact ⟨y, hx, rfl⟩

/-! ### What is not a decomposition -/

/-- A connected cobordism is not cut along the empty manifold into two pieces which both have
points. -/
theorem not_connectedSpace_of_isEmpty_cut {m : ℕ} {M P : ClosedOrientedManifold m}
    {X : BordismB M P} (d : Decomposition X) (h : IsEmpty d.cut.carrier)
    (h₁ : Nonempty d.first.carrier) (h₂ : Nonempty d.second.carrier) :
    ¬ ConnectedSpace X.carrier :=
  d.isGluing.not_connectedSpace

/-- The sphere, a closed cobordism, has no decomposition into two spheres. -/
theorem not_exists_decomposition_sphere (m : ℕ) :
    ¬ ∃ d : Decomposition (sphere m),
      (⟨d.cut, d.first, d.second⟩ : Σ L : ClosedOrientedManifold m,
          BordismB (ClosedOrientedManifold.empty m) L ×
            BordismB L (ClosedOrientedManifold.empty m)) =
        ⟨ClosedOrientedManifold.empty m, sphere m, sphere m⟩ := by
  rintro ⟨⟨cut, first, second, j₁, j₂, h⟩, hd⟩
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.1 hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hd)
  exact not_isGluing_sphere m j₁ j₂ h

/-- The cylinder over the circle has no decomposition into a cap followed by a disc: these are
glued along the empty manifold, and the cylinder is connected. -/
theorem not_exists_decomposition_cylinder_cap_disc :
    ¬ ∃ d : Decomposition (cylinder circle),
      (⟨d.cut, d.first, d.second⟩ : Σ L : ClosedOrientedManifold 1,
          BordismB circle L × BordismB L circle) =
        ⟨ClosedOrientedManifold.empty 1, cap, disc⟩ := by
  rintro ⟨⟨cut, first, second, j₁, j₂, h⟩, hd⟩
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.1 hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hd)
  have h₁ : Nonempty cap.carrier := connectedSpace_cap.toNonempty
  have h₂ : Nonempty disc.carrier := connectedSpace_disc.toNonempty
  have h₀ : IsEmpty (ClosedOrientedManifold.empty 1).carrier := inferInstance
  exact h.not_connectedSpace inferInstance

end BordismB.DecompositionSanity
