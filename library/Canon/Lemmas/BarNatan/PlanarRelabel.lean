/-
Relabelled codes of a tangle diagram have isomorphic cubes of smoothings and cobordisms.
-/
import Canon.BarNatan.Bracket
import Canon.Lemmas.BarNatan.BracketCube
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.PlanarUnit
import Canon.Lemmas.BarNatan.TangleAct
import Canon.Lemmas.BarNatan.WireAct

/-!
# Relabelling a tangle diagram

Two codes of a tangle diagram that differ by a relabelling, that is by a renumbering `e` of the
crossings and by rotations `r c` of the numbering of the four darts at each crossing `c`, have
the same cube of smoothings and cobordisms up to a renaming of the loops of the smoothings.

The proof follows the one for the renaming of holes in `Canon.Lemmas.BarNatan.PlanarUnit`.
Locally, the smoothings and the cobordisms of a crossing read in a turned numbering of the darts
are the smoothings and the cobordisms of the crossing turned by the same amount
(`BarNatan.Smoothing.Rot`, `BarNatan.Cobordism.IsRot`).  Globally, the relabelling is a bijection
of the marked points of the pieces which carries arcs to arcs and seams to seams, so it carries
the curves of one composed smoothing to those of the other, and the places of one composed
surface to those of the other, preserving adjacency.

## Main definitions and results

* `BarNatan.Smoothing.Rot`: a smoothing with four boundary points turned by a rotation.
* `BarNatan.Cobordism.IsRot`: a cobordism between such smoothings turned by a rotation.
* `BarNatan.TangleDiagram.relabelIso`: the renaming of loops between the smoothings composed in
  two arc diagrams that differ by a relabelling.
* `BarNatan.TangleDiagram.relabel_map_eq_transport`: the planar operation on cobordisms of a
  relabelled arc diagram.
* `BarNatan.TangleDiagram.exists_cubeCob_eq_transport`: relabelled codes have isomorphic cubes
  of cobordisms.
* `BarNatan.TangleDiagram.CodeIso.exists_cubeEdgeMap_iso`: the same in the category `Cob3l`.
-/

open CategoryTheory

namespace BarNatan

/-! ### Smoothings and cobordisms turned by a rotation of the boundary points -/

/-- The smoothing `O'` of a disk with four boundary points is the smoothing `O` turned by `ρ`
boundary points: the arc of `O'` at the point `q + ρ` ends at the point `p + ρ`, where `p` is the
other end of the arc of `O` at `q`, and the loops of the two smoothings are in bijection. -/
structure Smoothing.Rot (ρ : Fin 4) (O O' : Smoothing 4) where
  /-- The arcs of `O'` are the arcs of `O` turned by `ρ`. -/
  pair_add : ∀ q, O'.pair (q + ρ) = O.pair q + ρ
  /-- The renaming of the loops. -/
  loop : O.Loop ≃ O'.Loop

section RotPort

variable {ρ : Fin 4} {O₁ O₂ O₁' O₂' : Smoothing 4}

/-- The renaming of the ports of the cobordisms between two smoothings induced by turning both
smoothings by `ρ` boundary points. -/
def rotPort (a : Smoothing.Rot ρ O₁ O₁') (b : Smoothing.Rot ρ O₂ O₂') :
    Port O₁ O₂ ≃ Port O₁' O₂' :=
  Equiv.sumCongr (Equiv.addRight ρ) (Equiv.sumCongr a.loop b.loop)

/-- Turning the ports moves a boundary point by `ρ`. -/
@[simp] theorem rotPort_inl (a : Smoothing.Rot ρ O₁ O₁') (b : Smoothing.Rot ρ O₂ O₂')
    (q : Fin 4) : rotPort a b (Sum.inl q) = Sum.inl (q + ρ) := rfl

/-- Turning the ports renames a loop of the bottom. -/
@[simp] theorem rotPort_inr_inl (a : Smoothing.Rot ρ O₁ O₁') (b : Smoothing.Rot ρ O₂ O₂')
    (l : O₁.Loop) : rotPort a b (Sum.inr (Sum.inl l)) = Sum.inr (Sum.inl (a.loop l)) := rfl

/-- Turning the ports renames a loop of the top. -/
@[simp] theorem rotPort_inr_inr (a : Smoothing.Rot ρ O₁ O₁') (b : Smoothing.Rot ρ O₂ O₂')
    (l : O₂.Loop) : rotPort a b (Sum.inr (Sum.inr l)) = Sum.inr (Sum.inr (b.loop l)) := rfl

/-- Turning two smoothings does not change which boundary points lie on one circle of the
closed curve made of the two. -/
theorem sameCircle_rot (a : Smoothing.Rot ρ O₁ O₁') (b : Smoothing.Rot ρ O₂ O₂') (i j : Fin 4) :
    O₁'.SameCircle O₂' (i + ρ) (j + ρ) ↔ O₁.SameCircle O₂ i j := by
  have hturn : Function.Semiconj (· + ρ) (O₁.turn O₂) (O₁'.turn O₂') := fun q => by
    change O₂.pair (O₁.pair q) + ρ = O₂'.pair (O₁'.pair (q + ρ))
    rw [a.pair_add, b.pair_add]
  unfold Smoothing.SameCircle
  refine exists_congr fun n => ?_
  have h := (hturn.iterate_right n) i
  rw [← h, a.pair_add, add_left_inj, add_left_inj]

/-- The boundary points among the ports of a turned set of ports. -/
theorem filter_inl_mem_map_rotPort (a : Smoothing.Rot ρ O₁ O₁') (b : Smoothing.Rot ρ O₂ O₂')
    (K : Finset (Port O₁ O₂)) :
    (Finset.univ.filter fun i : Fin 4 => Sum.inl i ∈ K.map (rotPort a b).toEmbedding) =
      (Finset.univ.filter fun i : Fin 4 => Sum.inl i ∈ K).map (Equiv.addRight ρ).toEmbedding := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
  have h : (rotPort a b).symm (Sum.inl i) = Sum.inl ((Equiv.addRight ρ).symm i) := by
    rw [Equiv.symm_apply_eq, rotPort_inl]
    exact congrArg Sum.inl ((Equiv.addRight ρ).apply_symm_apply i).symm
  rw [h]

/-- Turning a set of ports does not change the number of its boundary points. -/
theorem pointCount_map_rotPort (a : Smoothing.Rot ρ O₁ O₁') (b : Smoothing.Rot ρ O₂ O₂')
    (K : Finset (Port O₁ O₂)) :
    pointCount (K.map (rotPort a b).toEmbedding) = pointCount K := by
  unfold pointCount
  rw [filter_inl_mem_map_rotPort, Finset.card_map]

/-- Turning a set of ports does not change the number of its circles. -/
theorem circleCount_map_rotPort (a : Smoothing.Rot ρ O₁ O₁') (b : Smoothing.Rot ρ O₂ O₂')
    (K : Finset (Port O₁ O₂)) :
    circleCount O₁' O₂' (K.map (rotPort a b).toEmbedding) = circleCount O₁ O₂ K := by
  unfold circleCount
  have h2 : ∀ i : Fin 4, Finset.univ.filter (O₁'.SameCircle O₂' (Equiv.addRight ρ i)) =
      (Finset.univ.filter (O₁.SameCircle O₂ i)).map (Equiv.addRight ρ).toEmbedding := by
    intro i
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [← sameCircle_rot a b, show (Equiv.addRight ρ).symm j + ρ = j from
      (Equiv.addRight ρ).apply_symm_apply j]
    exact Iff.rfl
  have h1 : ((Finset.univ.filter fun i : Fin 4 =>
      Sum.inl i ∈ K.map (rotPort a b).toEmbedding).image
        fun i => Finset.univ.filter (O₁'.SameCircle O₂' i)) =
      ((Finset.univ.filter fun i : Fin 4 => Sum.inl i ∈ K).image
        fun i => Finset.univ.filter (O₁.SameCircle O₂ i)).map
        ⟨Finset.map (Equiv.addRight ρ).toEmbedding, Finset.map_injective _⟩ := by
    rw [filter_inl_mem_map_rotPort, Finset.map_eq_image, Finset.image_image, Finset.map_eq_image,
      Finset.image_image]
    refine Finset.image_congr fun i _ => ?_
    exact h2 i
  have h3 : (Finset.univ.filter fun l : O₁'.Loop ⊕ O₂'.Loop =>
      Sum.inr l ∈ K.map (rotPort a b).toEmbedding).card =
      (Finset.univ.filter fun l : O₁.Loop ⊕ O₂.Loop => Sum.inr l ∈ K).card := by
    refine (Finset.card_equiv (Equiv.sumCongr a.loop b.loop) fun l => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    have h : (rotPort a b).symm (Sum.inr (Equiv.sumCongr a.loop b.loop l)) = Sum.inr l := by
      rw [Equiv.symm_apply_eq]
      rfl
    rw [h]
  rw [h1, h3, Finset.card_map]

/-- Turning a set of ports does not change its weight. -/
theorem partWeight_map_rotPort (a : Smoothing.Rot ρ O₁ O₁') (b : Smoothing.Rot ρ O₂ O₂') (g : ℕ)
    (K : Finset (Port O₁ O₂)) :
    partWeight O₁' O₂' g (K.map (rotPort a b).toEmbedding) = partWeight O₁ O₂ g K := by
  unfold partWeight
  rw [circleCount_map_rotPort, pointCount_map_rotPort]

/-- The cobordism `C'` is the cobordism `C` turned by `ρ` boundary points: turning the ports
carries the components of `C` to those of `C'` with their genera, and the two have the same
closed components. -/
structure Cobordism.IsRot (a : Smoothing.Rot ρ O₁ O₁') (b : Smoothing.Rot ρ O₂ O₂')
    (C : Cobordism O₁ O₂) (C' : Cobordism O₁' O₂') : Prop where
  /-- Turning the ports carries components to components. -/
  rel_iff : ∀ x y, C'.rel.r (rotPort a b x) (rotPort a b y) ↔ C.rel.r x y
  /-- Turning the ports does not change the genus of the component through a port. -/
  genus_eq : ∀ x, C'.genus (rotPort a b x) = C.genus x
  /-- The closed components are the same. -/
  closed_eq : C'.closed = C.closed

namespace Cobordism.IsRot

variable {a : Smoothing.Rot ρ O₁ O₁'} {b : Smoothing.Rot ρ O₂ O₂'} {C : Cobordism O₁ O₂}
  {C' : Cobordism O₁' O₂'}

/-- The ports of a component of a turned cobordism. -/
theorem cls (h : Cobordism.IsRot a b C C') (x : Port O₁ O₂) :
    C'.cls (rotPort a b x) = (C.cls x).map (rotPort a b).toEmbedding := by
  ext y
  rw [Cobordism.mem_cls, Finset.mem_map_equiv, Cobordism.mem_cls, ← h.rel_iff,
    Equiv.apply_symm_apply]

/-- The weights of the components of a turned cobordism inside a turned set of ports. -/
theorem sum_partWeight (h : Cobordism.IsRot a b C C') (S : Finset (Port O₁ O₂)) :
    ∑ r ∈ (S.map (rotPort a b).toEmbedding).image C'.cls,
        partWeight O₁' O₂' (r.sup C'.genus) r =
      ∑ r ∈ S.image C.cls, partWeight O₁ O₂ (r.sup C.genus) r := by
  have h1 : (S.map (rotPort a b).toEmbedding).image C'.cls =
      (S.image C.cls).map ⟨Finset.map (rotPort a b).toEmbedding, Finset.map_injective _⟩ := by
    rw [Finset.map_eq_image, Finset.image_image, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun p _ => h.cls p
  rw [h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [partWeight_map_rotPort, Finset.sup_map]
  congr 1
  refine Finset.sup_congr rfl fun p _ => ?_
  exact h.genus_eq p

end Cobordism.IsRot

end RotPort

namespace TangleDiagram

open ArcDiagram

/-! ### Arc diagrams that differ by a relabelling -/

section Relabel

variable {k n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Fin 4)

/-- The bijection `relabelEquiv` is the relabelling. -/
theorem relabelEquiv_apply (x : ArcEnd (Fin n) (fun _ => 4) k) :
    relabelEquiv e r x = relabel e r x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- The relabelling of the marked points of a tangle diagram and of the outer circles of the
smoothings placed at its crossings. -/
def relabelSubstEnd :
    SubstEnd (Fin n) (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0) ≃
      SubstEnd (Fin n') (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0) :=
  Equiv.sumCongr (relabelEquiv e r)
    (Equiv.sigmaCongr e fun i => Equiv.sumCongr (Equiv.addRight (r i)) (Equiv.refl _))

/-- The relabelling of the pieces relabels the marked points of the diagram. -/
theorem relabelSubstEnd_inl (x : ArcEnd (Fin n) (fun _ => 4) k) :
    relabelSubstEnd e r (Sum.inl x) = Sum.inl (relabel e r x) :=
  congrArg Sum.inl (relabelEquiv_apply e r x)

/-- The relabelling of the pieces turns the outer circle of the smoothing at the crossing `i`
by `r i` and places it at the crossing `e i`. -/
theorem relabelSubstEnd_inr_inl (i : Fin n) (p : Fin 4) :
    relabelSubstEnd (k := k) e r (Sum.inr ⟨i, Sum.inl p⟩) = Sum.inr ⟨e i, Sum.inl (p + r i)⟩ :=
  rfl

variable {e r} {D : ArcDiagram (Fin n) (fun _ => 4) k} {D' : ArcDiagram (Fin n') (fun _ => 4) k}
  (hp : ∀ x, D'.pair (relabel e r x) = relabel e r (D.pair x))
  {O : Fin n → Smoothing 4} {O' : Fin n' → Smoothing 4}

include hp in
/-- The relabelling of the pieces carries the arcs of an arc diagram, and of smoothings in its
holes, to the arcs of the relabelled diagram and of the turned smoothings. -/
theorem relabelSubstEnd_substArc (a : ∀ i, Smoothing.Rot (r i) (O i) (O' (e i)))
    (z : SubstEnd (Fin n) (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    relabelSubstEnd e r (substArc D (fun i => (O i).toArcDiagram) z) =
      substArc D' (fun j => (O' j).toArcDiagram) (relabelSubstEnd e r z) := by
  rcases z with x | ⟨i, p | y⟩
  · change relabelSubstEnd e r (Sum.inl (D.pair x)) = _
    rw [relabelSubstEnd_inl, relabelSubstEnd_inl, ← hp]
    rfl
  · change (Sum.inr ⟨e i, Sum.inl ((O i).pair p + r i)⟩ : SubstEnd (Fin n') (fun _ => 4) k
      (fun _ => Fin 0) (fun _ i => i.elim0)) = Sum.inr ⟨e i, Sum.inl ((O' (e i)).pair (p + r i))⟩
    rw [(a i).pair_add]
  · exact y.1.elim0

/-- The relabelling of the pieces carries seam crossings to seam crossings. -/
theorem relabelSubstEnd_substSeam
    (z : SubstEnd (Fin n) (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    relabelSubstEnd e r (substSeam z) = substSeam (relabelSubstEnd e r z) := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩ <;> rfl

include hp in
/-- A relabelling does not change the composed pairing of the outer points. -/
theorem smoothingPair_relabel (a : ∀ i, Smoothing.Rot (r i) (O i) (O' (e i))) (q : Fin k) :
    D'.smoothingPair O' q = D.smoothingPair O q := by
  have h1 := through_inl_inl D' O' q
  have h2 := through_inl_inl D O q
  have h3 := through_equiv (relabelSubstEnd e r) (relabelSubstEnd_substArc hp a)
    relabelSubstEnd_substSeam (Sum.inl (Sum.inl q))
  rw [h2] at h3
  exact Sum.inl_injective (Sum.inl_injective (h1.symm.trans h3.symm))

include hp in
/-- A relabelling does not change the arcs of the composed smoothing. -/
theorem smoothing_pair_relabel (a : ∀ i, Smoothing.Rot (r i) (O i) (O' (e i))) (q : Fin k) :
    (D'.smoothing O').pair q = (D.smoothing O).pair q := by
  have h : D'.smoothingPair O' = D.smoothingPair O := funext (smoothingPair_relabel hp a)
  simp only [ArcDiagram.smoothing, h]

variable (π : Fin D.loops ≃ Fin D'.loops)

/-- The smoothings composed in two arc diagrams that differ by a relabelling, from smoothings in
the holes that differ by the rotations of the relabelling, differ by a renaming of their loops:
the closed arcs of the diagrams are renumbered by `π`, and the other loops follow the
relabelling. -/
def relabelIso (a : ∀ i, Smoothing.Rot (r i) (O i) (O' (e i))) :
    (D.smoothing O).Iso (D'.smoothing O') where
  pair_eq q := (smoothing_pair_relabel hp a q).symm
  loop := Equiv.sumCongr π
    (Equiv.sumCongr (Equiv.sigmaCongr e fun i => (a i).loop)
      (closedCurveEquiv (substArc_involutive D' fun j => (O' j).toArcDiagram) substSeam_involutive
        (substArc_involutive D fun i => (O i).toArcDiagram) substSeam_involutive
        (relabelSubstEnd e r) (relabelSubstEnd_substArc hp a) relabelSubstEnd_substSeam))

variable {O₁ O₂ : Fin n → Smoothing 4} {O₁' O₂' : Fin n' → Smoothing 4}
  (a : ∀ i, Smoothing.Rot (r i) (O₁ i) (O₁' (e i)))
  (b : ∀ i, Smoothing.Rot (r i) (O₂ i) (O₂' (e i)))

/-- The places of the surface built in an arc diagram, as places of the surface built in a
relabelled copy of the diagram. -/
def relabelVertex : D.MapVertex O₁ O₂ ≃ D'.MapVertex O₁' O₂' :=
  Equiv.sumCongr (portEquiv (relabelIso hp π a) (relabelIso hp π b))
    (Equiv.sigmaCongr e fun i => rotPort (a i) (b i))

/-- The relabelling of the places renames the ports of the resulting cobordism. -/
theorem relabelVertex_outPort (x : Port (D.smoothing O₁) (D.smoothing O₂)) :
    relabelVertex hp π a b (D.outPort O₁ O₂ x) =
      D'.outPort O₁' O₂' (portEquiv (relabelIso hp π a) (relabelIso hp π b) x) := rfl

/-- The relabelling of the places turns the ports of the cobordism at the crossing `i` and
places them at the crossing `e i`. -/
theorem relabelVertex_holePort (i : Fin n) (p : Port (O₁ i) (O₂ i)) :
    relabelVertex hp π a b (D.holePort O₁ O₂ i p) =
      D'.holePort O₁' O₂' (e i) (rotPort (a i) (b i) p) := rfl

/-- The relabelling of the places carries the vertical line over a marked point to the vertical
line over the relabelled point. -/
theorem relabelVertex_endVertex (x : ArcEnd (Fin n) (fun _ => 4) k) :
    relabelVertex hp π a b (D.endVertex O₁ O₂ x) = D'.endVertex O₁' O₂' (relabel e r x) := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- The relabelling of the places carries the vertical line over a marked point of the pieces
to the vertical line over the relabelled point. -/
theorem relabelVertex_seamVertex
    (z : SubstEnd (Fin n) (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    relabelVertex hp π a b (D.seamVertex O₁ O₂ z) =
      D'.seamVertex O₁' O₂' (relabelSubstEnd e r z) := by
  rcases z with x | ⟨i, p | y⟩
  · rw [relabelSubstEnd_inl]
    exact relabelVertex_endVertex hp π a b x
  · rfl
  · exact y.1.elim0

variable {C : ∀ i, Cobordism (O₁ i) (O₂ i)} {C' : ∀ j, Cobordism (O₁' j) (O₂' j)}
  (hC : ∀ i, Cobordism.IsRot (a i) (b i) (C i) (C' (e i)))

include hC in
/-- Adjacency of places is not affected by a relabelling. -/
theorem mapAdj_relabelVertex_iff (u v : D.MapVertex O₁ O₂) :
    D'.mapAdj C' (relabelVertex hp π a b u) (relabelVertex hp π a b v) ↔ D.mapAdj C u v := by
  have hΨ := (relabelVertex hp π a b).injective
  constructor
  · rintro (⟨j, p, p', hu, hv, h⟩ | ⟨x, hu, hv⟩ | ⟨l, hu, hv⟩ | ⟨j, l, hu, hv⟩ |
      ⟨j, l, hu, hv⟩ | ⟨γ, z, hz, hu, hv⟩ | ⟨γ, z, hz, hu, hv⟩ | ⟨q, hu, hv⟩ | ⟨q, hu, hv⟩)
    · obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨p, rfl⟩ := (rotPort (a i) (b i)).surjective p
      obtain ⟨p', rfl⟩ := (rotPort (a i) (b i)).surjective p'
      obtain rfl : u = D.holePort _ _ i p := hΨ hu
      obtain rfl : v = D.holePort _ _ i p' := hΨ hv
      exact Or.inl ⟨i, p, p', rfl, rfl, ((hC i).rel_iff p p').1 h⟩
    · obtain ⟨x, rfl⟩ : ∃ x', relabel e r x' = x :=
        ⟨(relabelEquiv e r).symm x, by rw [← relabelEquiv_apply, Equiv.apply_symm_apply]⟩
      obtain rfl : u = D.endVertex _ _ x :=
        hΨ (hu.trans (relabelVertex_endVertex hp π a b x).symm)
      obtain rfl : v = D.endVertex _ _ (D.pair x) := by
        refine hΨ (hv.trans ?_)
        rw [relabelVertex_endVertex, hp]
      exact Or.inr (Or.inl ⟨x, rfl, rfl⟩)
    · obtain ⟨l, rfl⟩ := π.surjective l
      obtain rfl : u = D.botLoop _ _ (Sum.inl l) := hΨ hu
      obtain rfl : v = D.topLoop _ _ (Sum.inl l) := hΨ hv
      exact Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩))
    · obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨l, rfl⟩ := (a i).loop.surjective l
      obtain rfl : u = D.botLoop _ _ (Sum.inr (Sum.inl ⟨i, l⟩)) := hΨ hu
      obtain rfl : v = D.holePort _ _ i (Sum.inr (Sum.inl l)) := hΨ hv
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))
    · obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨l, rfl⟩ := (b i).loop.surjective l
      obtain rfl : u = D.topLoop _ _ (Sum.inr (Sum.inl ⟨i, l⟩)) := hΨ hu
      obtain rfl : v = D.holePort _ _ i (Sum.inr (Sum.inr l)) := hΨ hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩))))
    · obtain ⟨γ, rfl⟩ := (closedCurveEquiv (substArc_involutive D' fun j => (O₁' j).toArcDiagram)
        substSeam_involutive (substArc_involutive D fun i => (O₁ i).toArcDiagram)
        substSeam_involutive (relabelSubstEnd e r) (relabelSubstEnd_substArc hp a)
        relabelSubstEnd_substSeam).surjective γ
      obtain ⟨z, rfl⟩ := (relabelSubstEnd e r).surjective z
      obtain rfl : u = D.botLoop _ _ (Sum.inr (Sum.inr γ)) := hΨ hu
      obtain rfl : v = D.seamVertex _ _ z :=
        hΨ (hv.trans (relabelVertex_seamVertex hp π a b z).symm)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨γ, z, (mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ).1 hz, rfl, rfl⟩)))))
    · obtain ⟨γ, rfl⟩ := (closedCurveEquiv (substArc_involutive D' fun j => (O₂' j).toArcDiagram)
        substSeam_involutive (substArc_involutive D fun i => (O₂ i).toArcDiagram)
        substSeam_involutive (relabelSubstEnd e r) (relabelSubstEnd_substArc hp b)
        relabelSubstEnd_substSeam).surjective γ
      obtain ⟨z, rfl⟩ := (relabelSubstEnd e r).surjective z
      obtain rfl : u = D.topLoop _ _ (Sum.inr (Sum.inr γ)) := hΨ hu
      obtain rfl : v = D.seamVertex _ _ z :=
        hΨ (hv.trans (relabelVertex_seamVertex hp π a b z).symm)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨γ, z, (mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ).1 hz, rfl, rfl⟩))))))
    · obtain rfl : u = D.outPort _ _ (Sum.inl q) := hΨ hu
      obtain rfl : v = D.outPort _ _ (Sum.inl ((D.smoothing O₁).pair q)) := by
        refine hΨ (hv.trans ?_)
        rw [relabelVertex_outPort, portEquiv_inl, smoothing_pair_relabel hp a]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl, rfl⟩)))))))
    · obtain rfl : u = D.outPort _ _ (Sum.inl q) := hΨ hu
      obtain rfl : v = D.outPort _ _ (Sum.inl ((D.smoothing O₂).pair q)) := by
        refine hΨ (hv.trans ?_)
        rw [relabelVertex_outPort, portEquiv_inl, smoothing_pair_relabel hp b]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, rfl, rfl⟩)))))))
  · rintro (⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
      ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
      ⟨q, rfl, rfl⟩)
    · exact Or.inl ⟨e i, _, _, rfl, rfl, ((hC i).rel_iff p p').2 h⟩
    · refine Or.inr (Or.inl ⟨relabel e r x, relabelVertex_endVertex hp π a b x, ?_⟩)
      rw [relabelVertex_endVertex, hp]
    · exact Or.inr (Or.inr (Or.inl ⟨π l, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e i, (a i).loop l, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e i, (b i).loop l, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, relabelSubstEnd e r z, (mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ).2 hz, rfl,
          relabelVertex_seamVertex hp π a b z⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, relabelSubstEnd e r z, (mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ).2 hz, rfl,
          relabelVertex_seamVertex hp π a b z⟩))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl, ?_⟩)))))))
      rw [relabelVertex_outPort, portEquiv_inl, smoothing_pair_relabel hp a]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, rfl, ?_⟩)))))))
      rw [relabelVertex_outPort, portEquiv_inl, smoothing_pair_relabel hp b]

include hC in
/-- The components of the surface are not affected by a relabelling. -/
theorem mapGlue_relabelVertex_iff (u v : D.MapVertex O₁ O₂) :
    (D'.mapGlue C').r (relabelVertex hp π a b u) (relabelVertex hp π a b v) ↔
      (D.mapGlue C).r u v :=
  eqvGen_equiv_iff (relabelVertex hp π a b) (mapAdj_relabelVertex_iff hp π a b hC) u v

include hC in
/-- A relabelling carries the component through a place onto the component through its image. -/
theorem mapCls_relabelVertex (u : D.MapVertex O₁ O₂) :
    D'.mapCls C' (relabelVertex hp π a b u) =
      (D.mapCls C u).map (relabelVertex hp π a b).toEmbedding := by
  ext w
  rw [mem_mapCls, Finset.mem_map_equiv, mem_mapCls]
  have h := mapGlue_relabelVertex_iff hp π a b hC u ((relabelVertex hp π a b).symm w)
  rw [Equiv.apply_symm_apply] at h
  exact h

include hC in
/-- The weight of a component of the surface is not affected by a relabelling. -/
theorem mapWeight_relabelVertex (K : Finset (D.MapVertex O₁ O₂)) :
    D'.mapWeight C' (K.map (relabelVertex hp π a b).toEmbedding) = D.mapWeight C K := by
  unfold mapWeight
  refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  have h : (Finset.univ.filter fun p =>
      D'.holePort O₁' O₂' (e i) p ∈ K.map (relabelVertex hp π a b).toEmbedding) =
      (Finset.univ.filter fun p => D.holePort O₁ O₂ i p ∈ K).map
        (rotPort (a i) (b i)).toEmbedding := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    have h1 : (relabelVertex hp π a b).symm (D'.holePort O₁' O₂' (e i) p) =
        D.holePort O₁ O₂ i ((rotPort (a i) (b i)).symm p) := by
      rw [Equiv.symm_apply_eq, relabelVertex_holePort, Equiv.apply_symm_apply]
    rw [h1]
  rw [h]
  exact (hC i).sum_partWeight _

include hC in
/-- The genus of a component of the surface is not affected by a relabelling. -/
theorem mapGenus_relabelVertex (K : Finset (D.MapVertex O₁ O₂)) :
    D'.mapGenus C' (K.map (relabelVertex hp π a b).toEmbedding) = D.mapGenus C K := by
  unfold mapGenus mapEuler
  have h : (Finset.univ.filter fun x =>
      D'.outPort O₁' O₂' x ∈ K.map (relabelVertex hp π a b).toEmbedding) =
      (Finset.univ.filter fun x => D.outPort O₁ O₂ x ∈ K).map
        (portEquiv (relabelIso hp π a) (relabelIso hp π b)).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    have h1 : (relabelVertex hp π a b).symm (D'.outPort O₁' O₂' x) =
        D.outPort O₁ O₂ ((portEquiv (relabelIso hp π a) (relabelIso hp π b)).symm x) := by
      rw [Equiv.symm_apply_eq, relabelVertex_outPort, Equiv.apply_symm_apply]
    rw [h1]
  rw [h, mapWeight_relabelVertex hp π a b hC, circleCount_map,
    show (portEquiv (relabelIso hp π a) (relabelIso hp π b)).toEmbedding =
      (Equiv.sumCongr (Equiv.refl (Fin k))
        (Equiv.sumCongr (relabelIso hp π a).loop (relabelIso hp π b).loop)).toEmbedding from rfl,
    pointCount_map]

include hC in
/-- The planar operation of a relabelled arc diagram, on cobordisms turned by the rotations of
the relabelling, is the planar operation of the diagram with the loops of the two composed
smoothings renamed. -/
theorem relabel_map_eq_transport :
    D'.map C' = (D.map C).transport (relabelIso hp π a) (relabelIso hp π b) := by
  rw [Cobordism.eq_transport_iff]
  refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
  · have h := mapGlue_relabelVertex_iff hp π a b hC
      (D.outPort _ _ ((portEquiv (relabelIso hp π a) (relabelIso hp π b)).symm x))
      (D.outPort _ _ ((portEquiv (relabelIso hp π a) (relabelIso hp π b)).symm y))
    rw [relabelVertex_outPort, relabelVertex_outPort, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h
    exact h
  · change D'.mapGenus C' (D'.mapCls C' (D'.outPort _ _ x)) = D.mapGenus C (D.mapCls C
      (D.outPort _ _ ((portEquiv (relabelIso hp π a) (relabelIso hp π b)).symm x)))
    rw [← mapGenus_relabelVertex hp π a b hC, ← mapCls_relabelVertex hp π a b hC,
      relabelVertex_outPort, Equiv.apply_symm_apply]
  · change ∑ j, (C' j).closed = ∑ i, (C i).closed
    exact (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun i _ => (hC i).closed_eq)

end Relabel

/-! ### The smoothings and the cobordisms of a crossing -/

/-- The smoothing of a crossing, read in a numbering of the darts turned by `ρ`: when `ρ` is
odd the other strand is the one through the darts `1` and `3`. -/
def crossingRot (ov b : Bool) (ρ : Fin 4) (ov' b' : Bool)
    (ho : ov' = (ov != decide (ρ = 1 ∨ ρ = 3))) (hb : b' = b) :
    Smoothing.Rot ρ (crossingSmoothing ov b) (crossingSmoothing ov' b') where
  pair_add := by
    subst ho hb
    revert ov b' ρ
    decide
  loop := Equiv.refl (Fin 0)

/-- The cobordism between two smoothings of a crossing, read in a numbering of the darts turned
by `ρ`, is the cobordism of the crossing turned by `ρ`. -/
theorem crossingCob_isRot (ov b₁ b₂ : Bool) (ρ : Fin 4) (ov' b₁' b₂' : Bool)
    (ho : ov' = (ov != decide (ρ = 1 ∨ ρ = 3))) (h₁ : b₁' = b₁) (h₂ : b₂' = b₂) :
    Cobordism.IsRot (crossingRot ov b₁ ρ ov' b₁' ho h₁) (crossingRot ov b₂ ρ ov' b₂' ho h₂)
      (crossingCob ov b₁ b₂) (crossingCob ov' b₁' b₂') := by
  subst ho h₁ h₂
  refine ⟨?_, fun _ => rfl, rfl⟩
  rintro (p | l | l) (p' | l' | l')
  · change crossingLabel _ b₁' b₂' (Sum.inl (p + ρ)) = crossingLabel _ b₁' b₂' (Sum.inl (p' + ρ)) ↔
      crossingLabel ov b₁' b₂' (Sum.inl p) = crossingLabel ov b₁' b₂' (Sum.inl p')
    revert ov b₁' b₂' ρ p p'
    decide
  all_goals first | exact l.elim0 | exact l'.elim0

variable {k : ℕ} {T T' : TangleDiagram k} (π : Fin T.arcs.loops ≃ Fin T'.arcs.loops)
  (e : T.Crossing ≃ T'.Crossing) (r : T.Crossing → Fin 4)
  (hp : ∀ x, T'.arcs.pair (relabel e r x) = relabel e r (T.arcs.pair x))
  (ho : ∀ c, T'.oddOver (e c) = (T.oddOver c != decide (r c = 1 ∨ r c = 3)))

/-- The smoothings of corresponding states of two codes of a tangle diagram that differ by a
relabelling differ by a renaming of their loops, the closed arcs without crossings being
renumbered by `π`. -/
def relabelStateIso (s : T.State) : (T.smoothing s).Iso (T'.smoothing fun c' => s (e.symm c')) :=
  relabelIso hp π fun c => crossingRot (T.oddOver c) (s c) (r c) (T'.oddOver (e c))
    (s (e.symm (e c))) (ho c) (congrArg s (e.symm_apply_apply c))

/-- The cobordisms of the cube of a relabelled code are those of the cube of the code, with the
loops of the smoothings renamed. -/
theorem cubeCob_relabel (s s' : T.State) :
    T'.cubeCob (fun c' => s (e.symm c')) (fun c' => s' (e.symm c')) =
      (T.cubeCob s s').transport (relabelStateIso π e r hp ho s)
        (relabelStateIso π e r hp ho s') :=
  relabel_map_eq_transport hp π _ _ fun c => crossingCob_isRot (T.oddOver c) (s c) (s' c) (r c)
    (T'.oddOver (e c)) (s (e.symm (e c))) (s' (e.symm (e c))) (ho c)
    (congrArg s (e.symm_apply_apply c)) (congrArg s' (e.symm_apply_apply c))

/-- (L6) Relabelled codes of a tangle diagram have isomorphic cubes of cobordisms: the smoothings
of corresponding states differ by a renaming of their loops, which carries the cobordisms of the
cube of one code to those of the other. -/
theorem exists_cubeCob_eq_transport {T T' : TangleDiagram k}
    (hl : T.arcs.loops = T'.arcs.loops) (e : T.Crossing ≃ T'.Crossing) (r : T.Crossing → Fin 4)
    (hp : ∀ x, T'.arcs.pair (relabel e r x) = relabel e r (T.arcs.pair x))
    (ho : ∀ c, T'.oddOver (e c) = (T.oddOver c != decide (r c = 1 ∨ r c = 3))) :
    ∃ a : ∀ s : T.State, (T.smoothing s).Iso (T'.smoothing fun c' => s (e.symm c')),
      ∀ s s' : T.State,
        T'.cubeCob (fun c' => s (e.symm c')) (fun c' => s' (e.symm c')) =
          (T.cubeCob s s').transport (a s) (a s') :=
  ⟨relabelStateIso (finCongr hl) e r hp ho, cubeCob_relabel (finCongr hl) e r hp ho⟩

/-- Relabelled codes of a tangle diagram have isomorphic cubes in `Cob3l`, along the renumbering
`e` of the crossings: the smoothings of corresponding states are isomorphic, by isomorphisms that
commute with the maps between the smoothings of any two states. -/
theorem exists_cubeEdgeMap_iso_of_relabel {T T' : TangleDiagram k}
    (hl : T.arcs.loops = T'.arcs.loops) (e : T.Crossing ≃ T'.Crossing) (r : T.Crossing → Fin 4)
    (hp : ∀ x, T'.arcs.pair (relabel e r x) = relabel e r (T.arcs.pair x))
    (ho : ∀ c, T'.oddOver (e c) = (T.oddOver c != decide (r c = 1 ∨ r c = 3))) :
    ∃ θ : ∀ s : T.State, Cob3l.of (T.smoothing s) ≅
        Cob3l.of (T'.smoothing fun c' => s (e.symm c')),
      ∀ s s' : T.State,
        (θ s).hom ≫ T'.cubeEdgeMap (fun c' => s (e.symm c')) (fun c' => s' (e.symm c')) =
          T.cubeEdgeMap s s' ≫ (θ s').hom := by
  obtain ⟨a, ha⟩ := exists_cubeCob_eq_transport hl e r hp ho
  refine ⟨fun s => ⟨Cob3l.homMk (Cobordism.ofIso (a s)), Cob3l.homMk (Cobordism.ofIso (a s).symm),
    ?_, ?_⟩, fun s s' => ?_⟩
  · rw [Cob3l.homMk_comp, Cobordism.ofIso_comp_ofIso_symm, Cob3l.homMk_id]
  · rw [Cob3l.homMk_comp, Cobordism.ofIso_symm_comp_ofIso, Cob3l.homMk_id]
  · change Cob3l.homMk _ ≫ Cob3l.homMk _ = Cob3l.homMk _ ≫ Cob3l.homMk _
    rw [Cob3l.homMk_comp, Cob3l.homMk_comp,
      Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ (ha s s')]

/-- (L6, in `Cob3l`) Two codes of a tangle diagram that differ by a relabelling have isomorphic
cubes: for the renumbering `e` of the crossings given by the relabelling, the smoothings of
corresponding states are isomorphic in `Cob3l`, by isomorphisms that commute with the maps
between the smoothings of any two states. -/
theorem CodeIso.exists_cubeEdgeMap_iso {T T' : TangleDiagram k} (h : T.CodeIso T') :
    ∃ (e : T.Crossing ≃ T'.Crossing)
      (θ : ∀ s : T.State, Cob3l.of (T.smoothing s) ≅
        Cob3l.of (T'.smoothing fun c' => s (e.symm c'))),
      ∀ s s' : T.State,
        (θ s).hom ≫ T'.cubeEdgeMap (fun c' => s (e.symm c')) (fun c' => s' (e.symm c')) =
          T.cubeEdgeMap s s' ≫ (θ s').hom := by
  obtain ⟨hl, e, r, hp, ho⟩ := h
  exact ⟨e, exists_cubeEdgeMap_iso_of_relabel hl e r hp ho⟩

end TangleDiagram

end BarNatan
