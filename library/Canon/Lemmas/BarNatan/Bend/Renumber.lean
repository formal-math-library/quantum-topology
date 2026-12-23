/-
Planar composition and renumberings of the marked points.
-/
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.PlanarUnit

/-!
# Renumbering the marked points of an arc diagram

Let the marked points on every circle of a planar arc diagram `D` be renumbered, in any way that
gives again a planar arc diagram `D'`.  Smoothings and cobordisms placed into the holes of `D` are
renumbered with the marked points of the holes, and what `D'` composes from them is what `D`
composes, renumbered with the marked points of the outer circle.

## Main definitions and results

* `BarNatan.Smoothing.Renumbering`: a smoothing with renumbered boundary points.
* `BarNatan.Cobordism.IsRenumbered`: a cobordism with renumbered boundary points.
* `BarNatan.ArcDiagram.smoothingRenumbering`: planar composition of renumbered smoothings.
* `BarNatan.ArcDiagram.isRenumbered_map`: planar composition of renumbered cobordisms.
-/

namespace BarNatan

/-- The smoothing `O'` is the smoothing `O` with its boundary points renumbered by `ρ`: the arcs
of `O'` are those of `O`, and the loops of the two smoothings are in bijection. -/
structure Smoothing.Renumbering {k k' : ℕ} (ρ : Fin k ≃ Fin k') (O : Smoothing k)
    (O' : Smoothing k') where
  /-- The arcs of `O'` are the arcs of `O`. -/
  pair_eq : ∀ q, O'.pair (ρ q) = ρ (O.pair q)
  /-- The renaming of the loops. -/
  loop : O.Loop ≃ O'.Loop

section Port

variable {k k' : ℕ} {ρ : Fin k ≃ Fin k'} {O₁ O₂ : Smoothing k} {O₁' O₂' : Smoothing k'}
  (a : O₁.Renumbering ρ O₁') (b : O₂.Renumbering ρ O₂')

/-- The renaming of the ports of the cobordisms between two smoothings induced by renumbering
the boundary points of both. -/
def renumberPort : Port O₁ O₂ ≃ Port O₁' O₂' :=
  Equiv.sumCongr ρ (Equiv.sumCongr a.loop b.loop)

include a b in
/-- Renumbering does not change which boundary points lie on one circle of the closed curve made
of the two smoothings. -/
theorem sameCircle_renumber (i j : Fin k) :
    O₁'.SameCircle O₂' (ρ i) (ρ j) ↔ O₁.SameCircle O₂ i j := by
  obtain rfl : k = k' := by simpa using Fintype.card_congr ρ
  have hturn : Function.Semiconj ρ (O₁.turn O₂) (O₁'.turn O₂') := fun q => by
    change ρ (O₂.pair (O₁.pair q)) = O₂'.pair (O₁'.pair (ρ q))
    rw [a.pair_eq, b.pair_eq]
  unfold Smoothing.SameCircle
  refine exists_congr fun n => ?_
  rw [← (hturn.iterate_right n) i, a.pair_eq, ρ.apply_eq_iff_eq, ρ.apply_eq_iff_eq]

/-- The boundary points among the ports of a renumbered set of ports. -/
theorem filter_inl_mem_map_renumberPort (K : Finset (Port O₁ O₂)) :
    (Finset.univ.filter fun i : Fin k' => Sum.inl i ∈ K.map (renumberPort a b).toEmbedding) =
      (Finset.univ.filter fun i : Fin k => Sum.inl i ∈ K).map ρ.toEmbedding := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
  exact Iff.rfl

/-- Renumbering does not change the number of boundary points of a set of ports. -/
theorem pointCount_map_renumberPort (K : Finset (Port O₁ O₂)) :
    pointCount (K.map (renumberPort a b).toEmbedding) = pointCount K := by
  unfold pointCount
  rw [filter_inl_mem_map_renumberPort, Finset.card_map]

/-- Renumbering does not change the number of circles of a set of ports. -/
theorem circleCount_map_renumberPort (K : Finset (Port O₁ O₂)) :
    circleCount O₁' O₂' (K.map (renumberPort a b).toEmbedding) = circleCount O₁ O₂ K := by
  unfold circleCount
  have h2 : ∀ i : Fin k, Finset.univ.filter (O₁'.SameCircle O₂' (ρ i)) =
      (Finset.univ.filter (O₁.SameCircle O₂ i)).map ρ.toEmbedding := by
    intro i
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [← sameCircle_renumber a b, ρ.apply_symm_apply]
  have h1 : ((Finset.univ.filter fun i : Fin k' =>
      Sum.inl i ∈ K.map (renumberPort a b).toEmbedding).image
        fun i => Finset.univ.filter (O₁'.SameCircle O₂' i)) =
      ((Finset.univ.filter fun i : Fin k => Sum.inl i ∈ K).image
        fun i => Finset.univ.filter (O₁.SameCircle O₂ i)).map
        ⟨Finset.map ρ.toEmbedding, Finset.map_injective _⟩ := by
    rw [filter_inl_mem_map_renumberPort, Finset.map_eq_image, Finset.image_image,
      Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => h2 i
  have h3 : (Finset.univ.filter fun l : O₁'.Loop ⊕ O₂'.Loop =>
      Sum.inr l ∈ K.map (renumberPort a b).toEmbedding).card =
      (Finset.univ.filter fun l : O₁.Loop ⊕ O₂.Loop => Sum.inr l ∈ K).card := by
    refine (Finset.card_equiv (Equiv.sumCongr a.loop b.loop) fun l => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    have h : (renumberPort a b).symm (Sum.inr (Equiv.sumCongr a.loop b.loop l)) = Sum.inr l := by
      rw [Equiv.symm_apply_eq]
      rfl
    rw [h]
  rw [h1, h3, Finset.card_map]

/-- Renumbering does not change the weight of a set of ports. -/
theorem partWeight_map_renumberPort (g : ℕ) (K : Finset (Port O₁ O₂)) :
    partWeight O₁' O₂' g (K.map (renumberPort a b).toEmbedding) = partWeight O₁ O₂ g K := by
  unfold partWeight
  rw [circleCount_map_renumberPort, pointCount_map_renumberPort]

/-- The cobordism `C'` is the cobordism `C` with renumbered boundary points: the renumbering of
the ports carries the components of `C` to those of `C'` with their genera, and the two have the
same closed components. -/
structure Cobordism.IsRenumbered (C : Cobordism O₁ O₂) (C' : Cobordism O₁' O₂') : Prop where
  /-- The renumbering carries components to components. -/
  rel_iff : ∀ x y, C'.rel.r (renumberPort a b x) (renumberPort a b y) ↔ C.rel.r x y
  /-- The renumbering does not change the genus of the component through a port. -/
  genus_eq : ∀ x, C'.genus (renumberPort a b x) = C.genus x
  /-- The closed components are the same. -/
  closed_eq : C'.closed = C.closed

variable {a b} {C : Cobordism O₁ O₂} {C' : Cobordism O₁' O₂'}

/-- The ports of a component of a renumbered cobordism. -/
theorem Cobordism.IsRenumbered.cls (h : Cobordism.IsRenumbered a b C C') (x : Port O₁ O₂) :
    C'.cls (renumberPort a b x) = (C.cls x).map (renumberPort a b).toEmbedding := by
  ext y
  rw [Cobordism.mem_cls, Finset.mem_map_equiv, Cobordism.mem_cls, ← h.rel_iff,
    Equiv.apply_symm_apply]

/-- The weights of the components of a renumbered cobordism inside a renumbered set of ports. -/
theorem Cobordism.IsRenumbered.weightIn_map (h : Cobordism.IsRenumbered a b C C')
    (S : Finset (Port O₁ O₂)) :
    C'.weightIn (S.map (renumberPort a b).toEmbedding) = C.weightIn S := by
  unfold Cobordism.weightIn
  have h1 : (S.map (renumberPort a b).toEmbedding).image C'.cls =
      (S.image C.cls).map ⟨Finset.map (renumberPort a b).toEmbedding, Finset.map_injective _⟩ := by
    rw [Finset.map_eq_image, Finset.image_image, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun p _ => h.cls p
  rw [h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [partWeight_map_renumberPort, Finset.sup_map]
  congr 1
  exact Finset.sup_congr rfl fun p _ => h.genus_eq p

end Port

namespace ArcDiagram

variable {ι : Type} {ks ks' : ι → ℕ} {k k' : ℕ} (ρ : Fin k ≃ Fin k')
  (r : ∀ i, Fin (ks i) ≃ Fin (ks' i))

/-- The renumbering `ρ` of the marked points of the outer circle and `r i` of those of the hole
`i`, as a bijection of all marked points. -/
def renumberEnd : ArcEnd ι ks k ≃ ArcEnd ι ks' k' :=
  Equiv.sumCongr ρ (Equiv.sigmaCongrRight r)

/-- The renumbering of the marked points of the pieces. -/
def renumberSubstEnd : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) ≃
    SubstEnd ι ks' k' (fun _ => Fin 0) (fun _ i => i.elim0) :=
  Equiv.sumCongr (renumberEnd ρ r)
    (Equiv.sigmaCongrRight fun i => Equiv.sumCongr (r i) (Equiv.refl _))

/-- The renumbering of the pieces carries seam crossings to seam crossings. -/
theorem renumberSubstEnd_substSeam
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    renumberSubstEnd ρ r (substSeam z) = substSeam (renumberSubstEnd ρ r z) := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩ <;> rfl

variable {ρ r} {D : ArcDiagram ι ks k} {D' : ArcDiagram ι ks' k'}
  (hp : ∀ x, D'.pair (renumberEnd ρ r x) = renumberEnd ρ r (D.pair x))
  {O : ∀ i, Smoothing (ks i)} {O' : ∀ i, Smoothing (ks' i)}

include hp in
/-- The renumbering of the pieces carries the arcs of an arc diagram, and of smoothings in its
holes, to the arcs of the renumbered diagram and of the renumbered smoothings. -/
theorem renumberSubstEnd_substArc (a : ∀ i, (O i).Renumbering (r i) (O' i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    renumberSubstEnd ρ r (substArc D (fun i => (O i).toArcDiagram) z) =
      substArc D' (fun i => (O' i).toArcDiagram) (renumberSubstEnd ρ r z) := by
  rcases z with x | ⟨i, p | y⟩
  · exact congrArg Sum.inl (hp x).symm
  · change (Sum.inr ⟨i, Sum.inl (r i ((O i).pair p))⟩ : SubstEnd ι ks' k' (fun _ => Fin 0)
      (fun _ i => i.elim0)) = Sum.inr ⟨i, Sum.inl ((O' i).pair (r i p))⟩
    rw [(a i).pair_eq]
  · exact y.1.elim0

variable [Fintype ι] [DecidableEq ι]

include hp in
/-- The renumbering carries the composed pairing of the outer points to that of the renumbered
pieces. -/
theorem smoothingPair_renumber (a : ∀ i, (O i).Renumbering (r i) (O' i)) (q : Fin k) :
    D'.smoothingPair O' (ρ q) = ρ (D.smoothingPair O q) := by
  have h1 := through_inl_inl D' O' (ρ q)
  have h2 := through_inl_inl D O q
  have h3 := through_equiv (renumberSubstEnd ρ r) (renumberSubstEnd_substArc hp a)
    (renumberSubstEnd_substSeam ρ r) (Sum.inl (Sum.inl q))
  rw [h2] at h3
  exact Sum.inl_injective (Sum.inl_injective (h1.symm.trans h3.symm))

variable (hD : D.IsDrawable) (hD' : D'.IsDrawable) (π : Fin D.loops ≃ Fin D'.loops)

/-- **Planar composition of renumbered smoothings**: the smoothing composed in the renumbered
diagram from renumbered smoothings is the smoothing composed in the diagram, with its boundary
points renumbered; the closed arcs of the diagrams are renumbered by `π`. -/
def smoothingRenumbering (a : ∀ i, (O i).Renumbering (r i) (O' i)) :
    (D.smoothing O).Renumbering ρ (D'.smoothing O') where
  pair_eq q := by
    rw [hD'.smoothing_pair, hD.smoothing_pair, smoothingPair_renumber hp a]
  loop := Equiv.sumCongr π
    (Equiv.sumCongr (Equiv.sigmaCongrRight fun i => (a i).loop)
      (closedCurveEquiv (substArc_involutive D' fun j => (O' j).toArcDiagram) substSeam_involutive
        (substArc_involutive D fun i => (O i).toArcDiagram) substSeam_involutive
        (renumberSubstEnd ρ r) (renumberSubstEnd_substArc hp a) (renumberSubstEnd_substSeam ρ r)))

variable {O₁ O₂ : ∀ i, Smoothing (ks i)} {O₁' O₂' : ∀ i, Smoothing (ks' i)}
  (a : ∀ i, (O₁ i).Renumbering (r i) (O₁' i)) (b : ∀ i, (O₂ i).Renumbering (r i) (O₂' i))

/-- The places of the surface built in an arc diagram, as places of the surface built in the
renumbered diagram. -/
def renumberVertex : D.MapVertex O₁ O₂ ≃ D'.MapVertex O₁' O₂' :=
  Equiv.sumCongr (renumberPort (smoothingRenumbering hp hD hD' π a)
    (smoothingRenumbering hp hD hD' π b))
    (Equiv.sigmaCongrRight fun i => renumberPort (a i) (b i))

/-- The renumbering of the places carries the vertical line over a marked point to the vertical
line over the renumbered point. -/
theorem renumberVertex_endVertex (x : ArcEnd ι ks k) :
    renumberVertex hp hD hD' π a b (D.endVertex O₁ O₂ x) =
      D'.endVertex O₁' O₂' (renumberEnd ρ r x) := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- The renumbering of the places carries the vertical line over a marked point of the pieces to
the vertical line over the renumbered point. -/
theorem renumberVertex_seamVertex
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    renumberVertex hp hD hD' π a b (D.seamVertex O₁ O₂ z) =
      D'.seamVertex O₁' O₂' (renumberSubstEnd ρ r z) := by
  rcases z with x | ⟨i, p | y⟩
  · exact renumberVertex_endVertex hp hD hD' π a b x
  · rfl
  · exact y.1.elim0

variable {C : ∀ i, Cobordism (O₁ i) (O₂ i)} {C' : ∀ i, Cobordism (O₁' i) (O₂' i)}
  (hC : ∀ i, Cobordism.IsRenumbered (a i) (b i) (C i) (C' i))

include hC in
/-- Adjacency of places is not affected by a renumbering. -/
theorem mapAdj_renumberVertex_iff (u v : D.MapVertex O₁ O₂) :
    D'.mapAdj C' (renumberVertex hp hD hD' π a b u) (renumberVertex hp hD hD' π a b v) ↔
      D.mapAdj C u v := by
  have hΨ := (renumberVertex hp hD hD' π a b).injective
  have hpa := (smoothingRenumbering hp hD hD' π a).pair_eq
  have hpb := (smoothingRenumbering hp hD hD' π b).pair_eq
  constructor
  · rintro (⟨i, p, p', hu, hv, h⟩ | ⟨x, hu, hv⟩ | ⟨l, hu, hv⟩ | ⟨i, l, hu, hv⟩ |
      ⟨i, l, hu, hv⟩ | ⟨γ, z, hz, hu, hv⟩ | ⟨γ, z, hz, hu, hv⟩ | ⟨q, hu, hv⟩ | ⟨q, hu, hv⟩)
    · obtain ⟨p, rfl⟩ := (renumberPort (a i) (b i)).surjective p
      obtain ⟨p', rfl⟩ := (renumberPort (a i) (b i)).surjective p'
      obtain rfl : u = D.holePort _ _ i p := hΨ hu
      obtain rfl : v = D.holePort _ _ i p' := hΨ hv
      exact Or.inl ⟨i, p, p', rfl, rfl, ((hC i).rel_iff p p').1 h⟩
    · obtain ⟨x, rfl⟩ := (renumberEnd ρ r).surjective x
      obtain rfl : u = D.endVertex _ _ x :=
        hΨ (hu.trans (renumberVertex_endVertex hp hD hD' π a b x).symm)
      obtain rfl : v = D.endVertex _ _ (D.pair x) := by
        refine hΨ (hv.trans ?_)
        rw [renumberVertex_endVertex, hp]
      exact Or.inr (Or.inl ⟨x, rfl, rfl⟩)
    · obtain ⟨l, rfl⟩ := π.surjective l
      obtain rfl : u = D.botLoop _ _ (Sum.inl l) := hΨ hu
      obtain rfl : v = D.topLoop _ _ (Sum.inl l) := hΨ hv
      exact Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩))
    · obtain ⟨l, rfl⟩ := (a i).loop.surjective l
      obtain rfl : u = D.botLoop _ _ (Sum.inr (Sum.inl ⟨i, l⟩)) := hΨ hu
      obtain rfl : v = D.holePort _ _ i (Sum.inr (Sum.inl l)) := hΨ hv
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))
    · obtain ⟨l, rfl⟩ := (b i).loop.surjective l
      obtain rfl : u = D.topLoop _ _ (Sum.inr (Sum.inl ⟨i, l⟩)) := hΨ hu
      obtain rfl : v = D.holePort _ _ i (Sum.inr (Sum.inr l)) := hΨ hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩))))
    · obtain ⟨γ, rfl⟩ := (closedCurveEquiv (substArc_involutive D' fun j => (O₁' j).toArcDiagram)
        substSeam_involutive (substArc_involutive D fun i => (O₁ i).toArcDiagram)
        substSeam_involutive (renumberSubstEnd ρ r) (renumberSubstEnd_substArc hp a)
        (renumberSubstEnd_substSeam ρ r)).surjective γ
      obtain ⟨z, rfl⟩ := (renumberSubstEnd ρ r).surjective z
      obtain rfl : u = D.botLoop _ _ (Sum.inr (Sum.inr γ)) := hΨ hu
      obtain rfl : v = D.seamVertex _ _ z :=
        hΨ (hv.trans (renumberVertex_seamVertex hp hD hD' π a b z).symm)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨γ, z, (mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ).1 hz, rfl, rfl⟩)))))
    · obtain ⟨γ, rfl⟩ := (closedCurveEquiv (substArc_involutive D' fun j => (O₂' j).toArcDiagram)
        substSeam_involutive (substArc_involutive D fun i => (O₂ i).toArcDiagram)
        substSeam_involutive (renumberSubstEnd ρ r) (renumberSubstEnd_substArc hp b)
        (renumberSubstEnd_substSeam ρ r)).surjective γ
      obtain ⟨z, rfl⟩ := (renumberSubstEnd ρ r).surjective z
      obtain rfl : u = D.topLoop _ _ (Sum.inr (Sum.inr γ)) := hΨ hu
      obtain rfl : v = D.seamVertex _ _ z :=
        hΨ (hv.trans (renumberVertex_seamVertex hp hD hD' π a b z).symm)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨γ, z, (mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ).1 hz, rfl, rfl⟩))))))
    · obtain ⟨q, rfl⟩ := ρ.surjective q
      obtain rfl : u = D.outPort _ _ (Sum.inl q) := hΨ hu
      obtain rfl : v = D.outPort _ _ (Sum.inl ((D.smoothing O₁).pair q)) := by
        refine hΨ (hv.trans ?_)
        rw [hpa]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl, rfl⟩)))))))
    · obtain ⟨q, rfl⟩ := ρ.surjective q
      obtain rfl : u = D.outPort _ _ (Sum.inl q) := hΨ hu
      obtain rfl : v = D.outPort _ _ (Sum.inl ((D.smoothing O₂).pair q)) := by
        refine hΨ (hv.trans ?_)
        rw [hpb]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, rfl, rfl⟩)))))))
  · rintro (⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
      ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
      ⟨q, rfl, rfl⟩)
    · exact Or.inl ⟨i, _, _, rfl, rfl, ((hC i).rel_iff p p').2 h⟩
    · refine Or.inr (Or.inl ⟨renumberEnd ρ r x, renumberVertex_endVertex hp hD hD' π a b x, ?_⟩)
      rw [renumberVertex_endVertex, hp]
    · exact Or.inr (Or.inr (Or.inl ⟨π l, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, (a i).loop l, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, (b i).loop l, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, renumberSubstEnd ρ r z, (mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ).2 hz, rfl,
          renumberVertex_seamVertex hp hD hD' π a b z⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, renumberSubstEnd ρ r z, (mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ).2 hz, rfl,
          renumberVertex_seamVertex hp hD hD' π a b z⟩))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ρ q, rfl, ?_⟩)))))))
      rw [hpa]
      rfl
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ρ q, rfl, ?_⟩)))))))
      rw [hpb]
      rfl

include hC in
/-- The components of the surface are not affected by a renumbering. -/
theorem mapGlue_renumberVertex_iff (u v : D.MapVertex O₁ O₂) :
    (D'.mapGlue C').r (renumberVertex hp hD hD' π a b u) (renumberVertex hp hD hD' π a b v) ↔
      (D.mapGlue C).r u v :=
  eqvGen_equiv_iff (renumberVertex hp hD hD' π a b)
    (mapAdj_renumberVertex_iff hp hD hD' π a b hC) u v

include hC in
/-- A renumbering carries the component through a place onto the component through its image. -/
theorem mapCls_renumberVertex (u : D.MapVertex O₁ O₂) :
    D'.mapCls C' (renumberVertex hp hD hD' π a b u) =
      (D.mapCls C u).map (renumberVertex hp hD hD' π a b).toEmbedding := by
  ext w
  rw [mem_mapCls, Finset.mem_map_equiv, mem_mapCls]
  have h := mapGlue_renumberVertex_iff hp hD hD' π a b hC u
    ((renumberVertex hp hD hD' π a b).symm w)
  rw [Equiv.apply_symm_apply] at h
  exact h

include hC in
/-- The weight of a component of the surface is not affected by a renumbering. -/
theorem mapWeight_renumberVertex (K : Finset (D.MapVertex O₁ O₂)) :
    D'.mapWeight C' (K.map (renumberVertex hp hD hD' π a b).toEmbedding) = D.mapWeight C K := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Finset.univ.filter fun p =>
      D'.holePort O₁' O₂' i p ∈ K.map (renumberVertex hp hD hD' π a b).toEmbedding) =
      (Finset.univ.filter fun p => D.holePort O₁ O₂ i p ∈ K).map
        (renumberPort (a i) (b i)).toEmbedding := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    exact Iff.rfl
  rw [h]
  exact (hC i).weightIn_map _

include hC in
/-- The genus of a component of the surface is not affected by a renumbering. -/
theorem mapGenus_renumberVertex (K : Finset (D.MapVertex O₁ O₂)) :
    D'.mapGenus C' (K.map (renumberVertex hp hD hD' π a b).toEmbedding) = D.mapGenus C K := by
  unfold mapGenus mapEuler
  have h : (Finset.univ.filter fun x =>
      D'.outPort O₁' O₂' x ∈ K.map (renumberVertex hp hD hD' π a b).toEmbedding) =
      (Finset.univ.filter fun x => D.outPort O₁ O₂ x ∈ K).map
        (renumberPort (smoothingRenumbering hp hD hD' π a)
          (smoothingRenumbering hp hD hD' π b)).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    exact Iff.rfl
  rw [h, mapWeight_renumberVertex hp hD hD' π a b hC, circleCount_map_renumberPort,
    pointCount_map_renumberPort]

include hC in
/-- **Planar composition of renumbered cobordisms**: the cobordism composed in the renumbered
diagram from renumbered cobordisms is the cobordism composed in the diagram, with its boundary
points renumbered. -/
theorem isRenumbered_map :
    Cobordism.IsRenumbered (smoothingRenumbering hp hD hD' π a)
      (smoothingRenumbering hp hD hD' π b) (D.map C) (D'.map C') where
  rel_iff x y := mapGlue_renumberVertex_iff hp hD hD' π a b hC (D.outPort _ _ x) (D.outPort _ _ y)
  genus_eq x := by
    change D'.mapGenus C' (D'.mapCls C' (renumberVertex hp hD hD' π a b (D.outPort _ _ x))) = _
    rw [mapCls_renumberVertex hp hD hD' π a b hC, mapGenus_renumberVertex hp hD hD' π a b hC]
    rfl
  closed_eq := Finset.sum_congr rfl fun i _ => (hC i).closed_eq

end ArcDiagram

end BarNatan
