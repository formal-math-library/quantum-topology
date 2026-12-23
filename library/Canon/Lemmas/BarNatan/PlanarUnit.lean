/-
The unit of the planar operation on cobordisms, and its independence of the names of the holes.
-/
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.PlanarMapId
import Canon.Lemmas.BarNatan.PlanarMapCompClosed
import Canon.Lemmas.BarNatan.CompAssoc

/-!
# The radial diagram and the renaming of holes

Two laws of the planar operation on cobordisms, each up to a renaming of the loops of the
smoothings involved, which is natural in the cobordisms:

* `BarNatan.ArcDiagram.exists_radial_map_iso`: the radial diagram acts as the identity;
* `BarNatan.ArcDiagram.exists_reindex_map_iso`: renaming the holes of a diagram does not change
  the operation.

In both cases the two smoothings to be compared have the same arcs and their loops are in
bijection, the isomorphisms are the product cobordisms `BarNatan.Cobordism.ofIso` of these
bijections, and naturality amounts to the statement that one cobordism is the other one with its
loops renamed (`BarNatan.Cobordism.ofIso_comp_eq_comp_ofIso`).
-/

namespace BarNatan

/-! ### Systems of curves that differ by a renaming of their points -/

section CurveMap

variable {Z Z' : Type*} {a b : Z → Z} {a' b' : Z' → Z'}

/-- A bijection of the points that carries arcs to arcs and seam crossings to seam crossings
carries curves to curves. -/
theorem curveSetoid_equiv_iff (ha : Function.Involutive a) (hb : Function.Involutive b)
    (ha' : Function.Involutive a') (hb' : Function.Involutive b') (θ : Z' ≃ Z)
    (hθa : ∀ z, θ (a' z) = a (θ z)) (hθb : ∀ z, θ (b' z) = b (θ z)) (x y : Z') :
    (curveSetoid ha hb).r (θ x) (θ y) ↔ (curveSetoid ha' hb').r x y := by
  rw [curveSetoid_iff_eqvGen, curveSetoid_iff_eqvGen]
  refine eqvGen_equiv_iff θ (fun u v => ?_) x y
  rw [← hθa, ← hθb, θ.apply_eq_iff_eq, θ.apply_eq_iff_eq]

/-- A bijection of the points that carries arcs to arcs and seam crossings to seam crossings
carries the step along a curve to the step along its image. -/
theorem throughStep_equiv [DecidableEq Z] [DecidableEq Z'] (θ : Z' ≃ Z)
    (hθa : ∀ z, θ (a' z) = a (θ z)) (hθb : ∀ z, θ (b' z) = b (θ z)) (y : Z') :
    θ (throughStep a' b' y) = throughStep a b (θ y) := by
  unfold throughStep
  by_cases h : b' y = y
  · rw [if_pos h, if_pos (by rw [← hθb, h])]
  · rw [if_neg h, if_neg (fun h' => h (θ.injective (by rw [hθb, h']))), hθa, hθb]

/-- A bijection of the points that carries arcs to arcs and seam crossings to seam crossings
carries the other end of a curve to the other end of its image. -/
theorem through_equiv [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] (θ : Z' ≃ Z)
    (hθa : ∀ z, θ (a' z) = a (θ z)) (hθb : ∀ z, θ (b' z) = b (θ z)) (z : Z') :
    θ (through a' b' z) = through a b (θ z) := by
  unfold through
  rw [← hθa, Fintype.card_congr θ]
  exact Function.Semiconj.iterate_right (throughStep_equiv θ hθa hθb) _ _

/-- The bijection between the closed curves of two systems of curves that differ by a renaming of
their points. -/
def closedCurveEquiv (ha : Function.Involutive a) (hb : Function.Involutive b)
    (ha' : Function.Involutive a') (hb' : Function.Involutive b') (θ : Z' ≃ Z)
    (hθa : ∀ z, θ (a' z) = a (θ z)) (hθb : ∀ z, θ (b' z) = b (θ z)) :
    ClosedCurve ha' hb' ≃ ClosedCurve ha hb :=
  Equiv.subtypeEquiv
    (Quotient.congr θ fun x y => (curveSetoid_equiv_iff ha hb ha' hb' θ hθa hθb x y).symm)
    (by
      intro c
      induction c using Quotient.inductionOn with
      | _ z =>
        constructor
        · intro h x hx
          obtain ⟨x, rfl⟩ := θ.surjective x
          have h1 : (curveSetoid ha' hb').r x z :=
            (curveSetoid_equiv_iff ha hb ha' hb' θ hθa hθb x z).1 (Quotient.exact hx)
          intro h2
          rw [← hθb] at h2
          exact h x (Quotient.sound h1) (θ.injective h2)
        · intro h x hx h2
          refine h (θ x) (Quotient.sound ?_) (by rw [← hθb, h2])
          exact (curveSetoid_equiv_iff ha hb ha' hb' θ hθa hθb x z).2 (Quotient.exact hx))

/-- A point lies on the image of a closed curve exactly when it is the image of a point of that
curve. -/
theorem mk_eq_closedCurveEquiv_iff (ha : Function.Involutive a) (hb : Function.Involutive b)
    (ha' : Function.Involutive a') (hb' : Function.Involutive b') (θ : Z' ≃ Z)
    (hθa : ∀ z, θ (a' z) = a (θ z)) (hθb : ∀ z, θ (b' z) = b (θ z)) (z : Z')
    (γ : ClosedCurve ha' hb') :
    Quotient.mk (curveSetoid ha hb) (θ z) = (closedCurveEquiv ha hb ha' hb' θ hθa hθb γ).1 ↔
      Quotient.mk (curveSetoid ha' hb') z = γ.1 := by
  obtain ⟨c, hc⟩ := γ
  induction c using Quotient.inductionOn with
  | _ w =>
    change Quotient.mk (curveSetoid ha hb) (θ z) = Quotient.mk (curveSetoid ha hb) (θ w) ↔
      Quotient.mk (curveSetoid ha' hb') z = Quotient.mk (curveSetoid ha' hb') w
    have key := curveSetoid_equiv_iff ha hb ha' hb' θ hθa hθb z w
    constructor
    · intro h
      exact Quotient.sound (key.1 (Quotient.exact h))
    · intro h
      exact Quotient.sound (key.2 (Quotient.exact h))

end CurveMap

namespace ArcDiagram

/-! ### Renaming the holes -/

section ReindexEnd

variable {k : ℕ} {ι ι' : Type} {ks : ι → ℕ} (e : ι ≃ ι') (D : ArcDiagram ι ks k)

/-- The marked points of the pieces of a diagram whose holes have been renamed, as marked points
of the pieces of the diagram. -/
def reindexSubstEnd :
    SubstEnd ι' (fun j => ks (e.symm j)) k (fun _ => Fin 0) (fun _ i => i.elim0) ≃
      SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) :=
  Equiv.sumCongr
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrLeft e.symm (β := fun i => Fin (ks i))))
    (Equiv.sigmaCongrLeft e.symm (β := fun i => ArcEnd (Fin 0) (fun i : Fin 0 => i.elim0) (ks i)))

theorem reindexSubstEnd_substArc (O : ∀ i, Smoothing (ks i))
    (z : SubstEnd ι' (fun j => ks (e.symm j)) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    reindexSubstEnd e (substArc (D.reindex e) (fun j => (O (e.symm j)).toArcDiagram) z) =
      substArc D (fun i => (O i).toArcDiagram) (reindexSubstEnd e z) := by
  rcases z with x | ⟨j, y⟩
  · exact congrArg Sum.inl (reindexEndSymm_reindexEnd e _)
  · rfl

theorem reindexSubstEnd_substSeam
    (z : SubstEnd ι' (fun j => ks (e.symm j)) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    reindexSubstEnd e (substSeam z) = substSeam (reindexSubstEnd e z) := by
  rcases z with (q | ⟨j, p⟩) | ⟨j, (p | y)⟩ <;> rfl

end ReindexEnd

section Reindex

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (D : ArcDiagram ι ks k)

/-- Renaming the holes does not change the composed pairing of the outer points. -/
theorem smoothingPair_reindex (O : ∀ i, Smoothing (ks i)) (q : Fin k) :
    (D.reindex e).smoothingPair (fun j => O (e.symm j)) q = D.smoothingPair O q := by
  have h1 := through_inl_inl (D.reindex e) (fun j => O (e.symm j)) q
  have h2 := through_inl_inl D O q
  have h3 := through_equiv (reindexSubstEnd e) (reindexSubstEnd_substArc e D O)
    (reindexSubstEnd_substSeam e) (Sum.inl (Sum.inl q))
  rw [h1] at h3
  exact Sum.inl_injective (Sum.inl_injective (h3.trans h2))

/-- Renaming the holes does not change the arcs of the composed smoothing. -/
theorem smoothing_pair_reindex (O : ∀ i, Smoothing (ks i)) (q : Fin k) :
    ((D.reindex e).smoothing fun j => O (e.symm j)).pair q = (D.smoothing O).pair q := by
  have h : (D.reindex e).smoothingPair (fun j => O (e.symm j)) = D.smoothingPair O :=
    funext (smoothingPair_reindex e D O)
  simp only [ArcDiagram.smoothing, h]

/-- The smoothing composed in a diagram whose holes have been renamed differs from the smoothing
composed in the diagram by a renaming of its loops. -/
def reindexIso (O : ∀ i, Smoothing (ks i)) :
    ((D.reindex e).smoothing fun j => O (e.symm j)).Iso (D.smoothing O) where
  pair_eq := smoothing_pair_reindex e D O
  loop := Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.sigmaCongrLeft e.symm (β := fun i => (O i).Loop))
      (closedCurveEquiv (substArc_involutive D fun i => (O i).toArcDiagram) substSeam_involutive
        (substArc_involutive (D.reindex e) fun j => (O (e.symm j)).toArcDiagram)
        substSeam_involutive (reindexSubstEnd e) (reindexSubstEnd_substArc e D O)
        (reindexSubstEnd_substSeam e)))

variable (O O' : ∀ i, Smoothing (ks i))

/-- The places of the surface built in a diagram whose holes have been renamed, as places of the
surface built in the diagram. -/
def reindexVertex :
    (D.reindex e).MapVertex (fun j => O (e.symm j)) (fun j => O' (e.symm j)) ≃ D.MapVertex O O' :=
  Equiv.sumCongr (portEquiv (reindexIso e D O) (reindexIso e D O'))
    (Equiv.sigmaCongrLeft e.symm (β := fun i => Port (O i) (O' i)))

theorem reindexVertex_outPort
    (x : Port ((D.reindex e).smoothing fun j => O (e.symm j))
      ((D.reindex e).smoothing fun j => O' (e.symm j))) :
    reindexVertex e D O O' ((D.reindex e).outPort _ _ x) =
      D.outPort O O' (portEquiv (reindexIso e D O) (reindexIso e D O') x) := rfl

theorem reindexVertex_holePort (j : ι') (p : Port (O (e.symm j)) (O' (e.symm j))) :
    reindexVertex e D O O' ((D.reindex e).holePort _ _ j p) = D.holePort O O' (e.symm j) p := rfl

theorem reindexVertex_endVertex (x : ArcEnd ι' (fun j => ks (e.symm j)) k) :
    reindexVertex e D O O' ((D.reindex e).endVertex _ _ x) =
      D.endVertex O O' (reindexEndSymm e x) := by
  rcases x with q | ⟨j, p⟩ <;> rfl

theorem reindexVertex_seamVertex
    (z : SubstEnd ι' (fun j => ks (e.symm j)) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    reindexVertex e D O O' ((D.reindex e).seamVertex _ _ z) =
      D.seamVertex O O' (reindexSubstEnd e z) := by
  rcases z with x | ⟨j, p | y⟩
  · exact reindexVertex_endVertex e D O O' x
  · rfl
  · exact y.1.elim0

variable (C : ∀ i, Cobordism (O i) (O' i))

/-- Adjacency of places is not affected by the renaming of the holes. -/
theorem mapAdj_reindexVertex_iff
    (u v : (D.reindex e).MapVertex (fun j => O (e.symm j)) (fun j => O' (e.symm j))) :
    D.mapAdj C (reindexVertex e D O O' u) (reindexVertex e D O O' v) ↔
      (D.reindex e).mapAdj (fun j => C (e.symm j)) u v := by
  have hΨ := (reindexVertex e D O O').injective
  constructor
  · rintro (⟨i, p, p', hu, hv, h⟩ | ⟨x, hu, hv⟩ | ⟨l, hu, hv⟩ | ⟨i, l, hu, hv⟩ |
      ⟨i, l, hu, hv⟩ | ⟨γ, z, hz, hu, hv⟩ | ⟨γ, z, hz, hu, hv⟩ | ⟨q, hu, hv⟩ | ⟨q, hu, hv⟩)
    · obtain ⟨j, rfl⟩ := e.symm.surjective i
      obtain rfl : u = (D.reindex e).holePort _ _ j p := hΨ hu
      obtain rfl : v = (D.reindex e).holePort _ _ j p' := hΨ hv
      exact Or.inl ⟨j, p, p', rfl, rfl, h⟩
    · obtain ⟨x, rfl⟩ : ∃ x', reindexEndSymm e x' = x :=
        ⟨reindexEnd e x, reindexEndSymm_reindexEnd e x⟩
      obtain rfl : u = (D.reindex e).endVertex _ _ x :=
        hΨ (hu.trans (reindexVertex_endVertex e D O O' x).symm)
      obtain rfl : v = (D.reindex e).endVertex _ _ ((D.reindex e).pair x) := by
        refine hΨ (hv.trans ?_)
        rw [reindexVertex_endVertex]
        exact congrArg (D.endVertex O O') (reindexEndSymm_reindexEnd e _).symm
      exact Or.inr (Or.inl ⟨x, rfl, rfl⟩)
    · obtain rfl : u = (D.reindex e).botLoop _ _ (Sum.inl l) := hΨ hu
      obtain rfl : v = (D.reindex e).topLoop _ _ (Sum.inl l) := hΨ hv
      exact Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩))
    · obtain ⟨j, rfl⟩ := e.symm.surjective i
      obtain rfl : u = (D.reindex e).botLoop _ _ (Sum.inr (Sum.inl ⟨j, l⟩)) := hΨ hu
      obtain rfl : v = (D.reindex e).holePort _ _ j (Sum.inr (Sum.inl l)) := hΨ hv
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, l, rfl, rfl⟩)))
    · obtain ⟨j, rfl⟩ := e.symm.surjective i
      obtain rfl : u = (D.reindex e).topLoop _ _ (Sum.inr (Sum.inl ⟨j, l⟩)) := hΨ hu
      obtain rfl : v = (D.reindex e).holePort _ _ j (Sum.inr (Sum.inr l)) := hΨ hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, l, rfl, rfl⟩))))
    · obtain ⟨γ, rfl⟩ := (closedCurveEquiv (substArc_involutive D fun i => (O i).toArcDiagram)
        substSeam_involutive (substArc_involutive (D.reindex e) fun j =>
          (O (e.symm j)).toArcDiagram) substSeam_involutive (reindexSubstEnd e)
        (reindexSubstEnd_substArc e D O) (reindexSubstEnd_substSeam e)).surjective γ
      obtain ⟨z, rfl⟩ := (reindexSubstEnd e).surjective z
      obtain rfl : u = (D.reindex e).botLoop _ _ (Sum.inr (Sum.inr γ)) := hΨ hu
      obtain rfl : v = (D.reindex e).seamVertex _ _ z :=
        hΨ (hv.trans (reindexVertex_seamVertex e D O O' z).symm)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨γ, z, (mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ).1 hz, rfl, rfl⟩)))))
    · obtain ⟨γ, rfl⟩ := (closedCurveEquiv (substArc_involutive D fun i => (O' i).toArcDiagram)
        substSeam_involutive (substArc_involutive (D.reindex e) fun j =>
          (O' (e.symm j)).toArcDiagram) substSeam_involutive (reindexSubstEnd e)
        (reindexSubstEnd_substArc e D O') (reindexSubstEnd_substSeam e)).surjective γ
      obtain ⟨z, rfl⟩ := (reindexSubstEnd e).surjective z
      obtain rfl : u = (D.reindex e).topLoop _ _ (Sum.inr (Sum.inr γ)) := hΨ hu
      obtain rfl : v = (D.reindex e).seamVertex _ _ z :=
        hΨ (hv.trans (reindexVertex_seamVertex e D O O' z).symm)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨γ, z, (mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ).1 hz, rfl, rfl⟩))))))
    · obtain rfl : u = (D.reindex e).outPort _ _ (Sum.inl q) := hΨ hu
      obtain rfl : v = (D.reindex e).outPort _ _
          (Sum.inl (((D.reindex e).smoothing fun j => O (e.symm j)).pair q)) := by
        refine hΨ (hv.trans ?_)
        rw [reindexVertex_outPort, portEquiv_inl, smoothing_pair_reindex]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl, rfl⟩)))))))
    · obtain rfl : u = (D.reindex e).outPort _ _ (Sum.inl q) := hΨ hu
      obtain rfl : v = (D.reindex e).outPort _ _
          (Sum.inl (((D.reindex e).smoothing fun j => O' (e.symm j)).pair q)) := by
        refine hΨ (hv.trans ?_)
        rw [reindexVertex_outPort, portEquiv_inl, smoothing_pair_reindex]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, rfl, rfl⟩)))))))
  · rintro (⟨j, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨j, l, rfl, rfl⟩ |
      ⟨j, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
      ⟨q, rfl, rfl⟩)
    · exact Or.inl ⟨e.symm j, p, p', rfl, rfl, h⟩
    · refine Or.inr (Or.inl ⟨reindexEndSymm e x, reindexVertex_endVertex e D O O' x, ?_⟩)
      rw [reindexVertex_endVertex]
      exact congrArg (D.endVertex O O') (reindexEndSymm_reindexEnd e _)
    · exact Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm j, l, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm j, l, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, reindexSubstEnd e z, (mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ).2 hz, rfl,
          reindexVertex_seamVertex e D O O' z⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, reindexSubstEnd e z, (mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ).2 hz, rfl,
          reindexVertex_seamVertex e D O O' z⟩))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl, ?_⟩)))))))
      rw [reindexVertex_outPort, portEquiv_inl, smoothing_pair_reindex]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, rfl, ?_⟩)))))))
      rw [reindexVertex_outPort, portEquiv_inl, smoothing_pair_reindex]

/-- The components of the surface are not affected by the renaming of the holes. -/
theorem mapGlue_reindexVertex_iff
    (u v : (D.reindex e).MapVertex (fun j => O (e.symm j)) (fun j => O' (e.symm j))) :
    (D.mapGlue C).r (reindexVertex e D O O' u) (reindexVertex e D O O' v) ↔
      ((D.reindex e).mapGlue fun j => C (e.symm j)).r u v :=
  eqvGen_equiv_iff (reindexVertex e D O O') (mapAdj_reindexVertex_iff e D O O' C) u v

/-- The renaming of the holes carries the component through a place onto the component through
its image. -/
theorem mapCls_reindexVertex
    (u : (D.reindex e).MapVertex (fun j => O (e.symm j)) (fun j => O' (e.symm j))) :
    D.mapCls C (reindexVertex e D O O' u) =
      ((D.reindex e).mapCls (fun j => C (e.symm j)) u).map
        (reindexVertex e D O O').toEmbedding := by
  ext w
  rw [mem_mapCls, Finset.mem_map_equiv, mem_mapCls]
  have h := mapGlue_reindexVertex_iff e D O O' C u ((reindexVertex e D O O').symm w)
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- The weight of a component of the surface is not affected by the renaming of the holes. -/
theorem mapWeight_reindexVertex
    (K : Finset ((D.reindex e).MapVertex (fun j => O (e.symm j)) (fun j => O' (e.symm j)))) :
    D.mapWeight C (K.map (reindexVertex e D O O').toEmbedding) =
      (D.reindex e).mapWeight (fun j => C (e.symm j)) K := by
  unfold mapWeight
  refine (Equiv.sum_comp e.symm _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  have h : (Finset.univ.filter fun p =>
      D.holePort O O' (e.symm j) p ∈ K.map (reindexVertex e D O O').toEmbedding) =
      Finset.univ.filter fun p => (D.reindex e).holePort _ _ j p ∈ K := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← reindexVertex_holePort]
    exact Finset.mem_map' _
  rw [h]

/-- The genus of a component of the surface is not affected by the renaming of the holes. -/
theorem mapGenus_reindexVertex
    (K : Finset ((D.reindex e).MapVertex (fun j => O (e.symm j)) (fun j => O' (e.symm j)))) :
    D.mapGenus C (K.map (reindexVertex e D O O').toEmbedding) =
      (D.reindex e).mapGenus (fun j => C (e.symm j)) K := by
  unfold mapGenus mapEuler
  have h : (Finset.univ.filter fun x =>
      D.outPort O O' x ∈ K.map (reindexVertex e D O O').toEmbedding) =
      (Finset.univ.filter fun x => (D.reindex e).outPort _ _ x ∈ K).map
        (portEquiv (reindexIso e D O) (reindexIso e D O')).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    have h1 : (reindexVertex e D O O').symm (D.outPort O O' x) =
        (D.reindex e).outPort _ _
          ((portEquiv (reindexIso e D O) (reindexIso e D O')).symm x) := by
      rw [Equiv.symm_apply_eq, reindexVertex_outPort, Equiv.apply_symm_apply]
    rw [h1]
  rw [h, mapWeight_reindexVertex, circleCount_map,
    show (portEquiv (reindexIso e D O) (reindexIso e D O')).toEmbedding =
      (Equiv.sumCongr (Equiv.refl (Fin k))
        (Equiv.sumCongr (reindexIso e D O).loop (reindexIso e D O').loop)).toEmbedding from rfl,
    pointCount_map]

/-- The planar operation of a diagram whose holes have been renamed is the planar operation of
the diagram, with the loops of the two composed smoothings renamed. -/
theorem reindex_map_eq_transport :
    (D.reindex e).map (fun j => C (e.symm j)) =
      (D.map C).transport (reindexIso e D O).symm (reindexIso e D O').symm := by
  rw [Cobordism.eq_transport_iff]
  refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
  · exact (mapGlue_reindexVertex_iff e D O O' C ((D.reindex e).outPort _ _ x)
      ((D.reindex e).outPort _ _ y)).symm
  · change (D.reindex e).mapGenus _ ((D.reindex e).mapCls _ ((D.reindex e).outPort _ _ x)) =
      D.mapGenus C (D.mapCls C
        (D.outPort O O' (portEquiv (reindexIso e D O) (reindexIso e D O') x)))
    rw [← reindexVertex_outPort, mapCls_reindexVertex, mapGenus_reindexVertex]
  · exact Equiv.sum_comp e.symm fun i => (C i).closed

end Reindex

/-- (L5) Renaming the holes of a diagram does not change the operation on cobordisms, up to the
renaming of loops. -/
theorem exists_reindex_map_iso {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    {ι' : Type} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (D : ArcDiagram ι ks k)
    (_hD : ∀ (P : ∀ i, Smoothing (ks i)) (q : Fin k),
      (D.smoothing P).pair q = D.smoothingPair P q) :
    ∃ (ρ : ∀ O : ∀ i, Smoothing (ks i),
        Cobordism (D.smoothing O) ((D.reindex e).smoothing fun j => O (e.symm j)))
      (ρ' : ∀ O : ∀ i, Smoothing (ks i),
        Cobordism ((D.reindex e).smoothing fun j => O (e.symm j)) (D.smoothing O)),
      (∀ O, (ρ O).comp (ρ' O) = Cobordism.id _) ∧ (∀ O, (ρ' O).comp (ρ O) = Cobordism.id _) ∧
        ∀ (O O' : ∀ i, Smoothing (ks i)) (C : ∀ i, Cobordism (O i) (O' i)),
          (ρ O).comp ((D.reindex e).map fun j => C (e.symm j)) = (D.map C).comp (ρ O') :=
  ⟨fun O => Cobordism.ofIso (reindexIso e D O).symm, fun O => Cobordism.ofIso (reindexIso e D O),
    fun O => Cobordism.ofIso_symm_comp_ofIso (reindexIso e D O),
    fun O => Cobordism.ofIso_comp_ofIso_symm (reindexIso e D O),
    fun O O' C => Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ (reindex_map_eq_transport e D O O' C)⟩

/-! ### The radial diagram -/

section Radial

variable {k : ℕ}

/-- The curve through a marked point of the outer circle of the radial diagram, with a smoothing
in its hole, runs along the arc of that smoothing. -/
theorem curveSetoid_radial (O : Smoothing k) (q : Fin k) :
    (curveSetoid (substArc_involutive (radial k) fun _ => O.toArcDiagram)
      substSeam_involutive).r (Sum.inl (Sum.inl q)) (Sum.inl (Sum.inl (O.pair q))) := by
  have ha := substArc_involutive (radial k) fun _ => O.toArcDiagram
  have hb := substSeam_involutive (ι := Fin 1) (ks := fun _ => k) (k := k)
    (κ := fun _ => Fin 0) (ls := fun _ i => i.elim0)
  have h1 : (curveSetoid ha hb).r (Sum.inl (Sum.inl q)) (Sum.inl (Sum.inr ⟨0, q⟩)) :=
    curveSetoid_apply_a ha hb _
  have h2 : (curveSetoid ha hb).r (Sum.inl (Sum.inr ⟨0, q⟩)) (Sum.inr ⟨0, Sum.inl q⟩) :=
    curveSetoid_apply_b ha hb _
  have h3 : (curveSetoid ha hb).r (Sum.inr ⟨0, Sum.inl q⟩) (Sum.inr ⟨0, Sum.inl (O.pair q)⟩) :=
    curveSetoid_apply_a ha hb _
  have h4 : (curveSetoid ha hb).r (Sum.inr ⟨0, Sum.inl (O.pair q)⟩)
      (Sum.inl (Sum.inr ⟨0, O.pair q⟩)) := curveSetoid_apply_b ha hb _
  have h5 : (curveSetoid ha hb).r (Sum.inl (Sum.inr ⟨0, O.pair q⟩))
      (Sum.inl (Sum.inl (O.pair q))) := curveSetoid_apply_a ha hb _
  exact (curveSetoid ha hb).trans h1 ((curveSetoid ha hb).trans h2
    ((curveSetoid ha hb).trans h3 ((curveSetoid ha hb).trans h4 h5)))

/-- The radial diagram composes the arcs of the smoothing in its hole with radial arcs. -/
theorem smoothingPair_radial (O : Smoothing k) (q : Fin k) :
    (radial k).smoothingPair (fun _ => O) q = O.pair q := by
  have ha := substArc_involutive (radial k) fun _ => O.toArcDiagram
  have hb := substSeam_involutive (ι := Fin 1) (ks := fun _ => k) (k := k)
    (κ := fun _ => Fin 0) (ls := fun _ i => i.elim0)
  have h := eq_or_eq_through_of_curveSetoid ha hb (z := Sum.inl (Sum.inl q))
    (y := Sum.inl (Sum.inl (O.pair q))) rfl rfl (curveSetoid_radial O q)
  rw [through_inl_inl] at h
  rcases h with h | h
  · exact absurd (Sum.inl_injective (Sum.inl_injective h)) (O.pair_ne q)
  · exact (Sum.inl_injective (Sum.inl_injective h)).symm

/-- The smoothing obtained by placing a smoothing into the hole of the radial diagram has the
arcs of that smoothing. -/
theorem smoothing_pair_radial (O : Smoothing k) (q : Fin k) :
    ((radial k).smoothing fun _ => O).pair q = O.pair q := by
  have h : (radial k).smoothingPair (fun _ => O) = O.pair := funext (smoothingPair_radial O)
  simp only [ArcDiagram.smoothing, h]
  exact if_pos O.noncrossing

/-- Placing a smoothing into the hole of the radial diagram creates no closed curve: every curve
made of radial arcs and of arcs of the smoothing runs to the outer circle. -/
instance isEmpty_substLoop_radial (O : Smoothing k) :
    IsEmpty ((radial k).SubstLoop fun _ => O.toArcDiagram) := by
  have ha := substArc_involutive (radial k) fun _ => O.toArcDiagram
  have hb := substSeam_involutive (ι := Fin 1) (ks := fun _ => k) (k := k)
    (κ := fun _ => Fin 0) (ls := fun _ i => i.elim0)
  refine ⟨fun γ => ?_⟩
  obtain ⟨c, hc⟩ := γ
  induction c using Quotient.inductionOn with
  | _ z =>
    rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
    · exact hc _ rfl rfl
    · exact hc (Sum.inl (Sum.inl p))
        (Quotient.sound ((curveSetoid ha hb).symm (curveSetoid_apply_a ha hb _))) rfl
    · refine hc (Sum.inl (Sum.inl p)) (Quotient.sound ((curveSetoid ha hb).symm ?_)) rfl
      exact (curveSetoid ha hb).trans (curveSetoid_apply_b ha hb _)
        (curveSetoid_apply_a ha hb (Sum.inl (Sum.inr ⟨i, p⟩)))
    · exact y.1.elim0

/-- The loops of the smoothing obtained by placing a smoothing into the hole of the radial
diagram are the loops of that smoothing. -/
def radialLoopEquiv (O : Smoothing k) : ((radial k).smoothing fun _ => O).Loop ≃ O.Loop where
  toFun := Sum.elim (fun l : Fin 0 => l.elim0) (Sum.elim (fun s => s.2) fun γ => isEmptyElim γ)
  invFun l := Sum.inr (Sum.inl ⟨0, l⟩)
  left_inv := by
    rintro (l | ⟨i, l⟩ | γ)
    · exact l.elim0
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    · exact isEmptyElim γ
  right_inv _ := rfl

/-- The smoothing obtained by placing a smoothing into the hole of the radial diagram differs
from that smoothing by a renaming of its loops. -/
def radialIso (O : Smoothing k) : ((radial k).smoothing fun _ => O).Iso O where
  pair_eq := smoothing_pair_radial O
  loop := radialLoopEquiv O

variable {O O' : Smoothing k} (C : Cobordism O O')

/-- The port of the cobordism in the hole of the radial diagram that a place of the surface
stands for. -/
def radialDrop : (radial k).MapVertex (fun _ => O) (fun _ => O') → Port O O' :=
  Sum.elim (portEquiv (radialIso O) (radialIso O')) fun s => s.2

theorem radialDrop_outPort
    (x : Port ((radial k).smoothing fun _ => O) ((radial k).smoothing fun _ => O')) :
    radialDrop ((radial k).outPort (fun _ => O) (fun _ => O') x) =
      portEquiv (radialIso O) (radialIso O') x := rfl

theorem radialDrop_holePort (i : Fin 1) (p : Port O O') :
    radialDrop ((radial k).holePort (fun _ => O) (fun _ => O') i p) = p := rfl

/-- Adjacent places of the surface built in the radial diagram stand for ports on one component
of the cobordism in the hole. -/
theorem rel_radialDrop_of_mapAdj {u v : (radial k).MapVertex (fun _ => O) (fun _ => O')}
    (h : (radial k).mapAdj (fun _ => C) u v) : C.rel.r (radialDrop u) (radialDrop v) := by
  rcases h with ⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
    ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
    ⟨q, rfl, rfl⟩
  · exact h
  · rcases x with q | ⟨i, p⟩ <;> exact C.rel.refl _
  · exact l.elim0
  · exact C.rel.refl _
  · exact C.rel.refl _
  · exact isEmptyElim γ
  · exact isEmptyElim γ
  · rw [radialDrop_outPort, radialDrop_outPort, portEquiv_inl, portEquiv_inl,
      smoothing_pair_radial]
    exact C.rel_pair q
  · rw [radialDrop_outPort, radialDrop_outPort, portEquiv_inl, portEquiv_inl,
      smoothing_pair_radial]
    exact C.rel_pair' q

/-- Every place of the surface built in the radial diagram lies on the component of the port of
the cobordism in the hole that it stands for. -/
theorem mapGlue_radialDrop (u : (radial k).MapVertex (fun _ => O) (fun _ => O')) :
    ((radial k).mapGlue fun _ => C).r u
      ((radial k).holePort (fun _ => O) (fun _ => O') 0 (radialDrop u)) := by
  rcases u with (q | (l | ⟨i, l⟩ | γ) | (l | ⟨i, l⟩ | γ)) | ⟨i, p⟩
  · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨Sum.inl q, rfl, rfl⟩))
  · exact l.elim0
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, l, rfl, rfl⟩))))
  · exact isEmptyElim γ
  · exact l.elim0
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, l, rfl, rfl⟩)))))
  · exact isEmptyElim γ
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Relation.EqvGen.refl _

/-- Two places of the surface built in the radial diagram lie on one component exactly when they
stand for ports on one component of the cobordism in the hole. -/
theorem mapGlue_radial_iff (u v : (radial k).MapVertex (fun _ => O) (fun _ => O')) :
    ((radial k).mapGlue fun _ => C).r u v ↔ C.rel.r (radialDrop u) (radialDrop v) := by
  constructor
  · intro h
    have key : ((radial k).mapGlue fun _ => C) ≤ C.rel.comap radialDrop :=
      Setoid.eqvGen_le fun a b hab => rel_radialDrop_of_mapAdj C hab
    exact key h
  · intro h
    exact ((radial k).mapGlue fun _ => C).trans (mapGlue_radialDrop C u)
      (((radial k).mapGlue fun _ => C).trans
        (Relation.EqvGen.rel _ _ (Or.inl ⟨0, _, _, rfl, rfl, h⟩))
        (((radial k).mapGlue fun _ => C).symm (mapGlue_radialDrop C v)))

/-- A place lies on the component through `u` of the surface built in the radial diagram exactly
when the two stand for ports on one component of the cobordism in the hole. -/
theorem mem_mapCls_radial_iff (u v : (radial k).MapVertex (fun _ => O) (fun _ => O')) :
    v ∈ (radial k).mapCls (fun _ => C) u ↔ C.rel.r (radialDrop u) (radialDrop v) := by
  rw [mem_mapCls, mapGlue_radial_iff]

/-- A component of the surface built in the radial diagram has the weight of the component of
the cobordism in the hole that it contains. -/
theorem mapWeight_radial (u : (radial k).MapVertex (fun _ => O) (fun _ => O')) :
    (radial k).mapWeight (fun _ => C) ((radial k).mapCls (fun _ => C) u) =
      C.weight (radialDrop u) := by
  unfold mapWeight
  rw [Fin.sum_univ_one]
  have h : (Finset.univ.filter fun p =>
      (radial k).holePort (fun _ => O) (fun _ => O') 0 p ∈ (radial k).mapCls (fun _ => C) u) =
      C.cls (radialDrop u) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_mapCls_radial_iff,
      radialDrop_holePort, Cobordism.mem_cls]
  rw [h]
  exact Cobordism.sum_partWeight_cls C _

/-- A component of the surface built in the radial diagram has the genus of the component of the
cobordism in the hole that it contains. -/
theorem mapGenus_radial (x : Port O O') :
    (radial k).mapGenus (fun _ => C) ((radial k).mapCls (fun _ => C)
      ((radial k).outPort (fun _ => O) (fun _ => O')
        ((portEquiv (radialIso O) (radialIso O')).symm x))) = C.genus x := by
  have hx : radialDrop ((radial k).outPort (fun _ => O) (fun _ => O')
      ((portEquiv (radialIso O) (radialIso O')).symm x)) = x := by
    rw [radialDrop_outPort, Equiv.apply_symm_apply]
  have h : (Finset.univ.filter fun y =>
      (radial k).outPort (fun _ => O) (fun _ => O') y ∈ (radial k).mapCls (fun _ => C)
        ((radial k).outPort (fun _ => O) (fun _ => O')
          ((portEquiv (radialIso O) (radialIso O')).symm x))) =
      (C.cls x).map (portEquiv (radialIso O).symm (radialIso O').symm).toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      mem_mapCls_radial_iff, hx, radialDrop_outPort, Cobordism.mem_cls]
    exact Iff.rfl
  unfold mapGenus mapEuler
  rw [h, mapWeight_radial, hx, circleCount_map,
    show (portEquiv (radialIso O).symm (radialIso O').symm).toEmbedding =
      (Equiv.sumCongr (Equiv.refl (Fin k))
        (Equiv.sumCongr (radialIso O).symm.loop (radialIso O').symm.loop)).toEmbedding from rfl,
    pointCount_map]
  unfold Cobordism.weight partWeight
  omega

/-- The planar operation of the radial diagram returns the cobordism in its hole, with the loops
of its two ends renamed. -/
theorem radial_map_eq_transport :
    C = ((radial k).map fun _ => C).transport (radialIso O) (radialIso O') := by
  rw [Cobordism.eq_transport_iff]
  refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
  · change C.rel.r x y ↔ ((radial k).mapGlue fun _ => C).r
      ((radial k).outPort _ _ ((portEquiv (radialIso O) (radialIso O')).symm x))
      ((radial k).outPort _ _ ((portEquiv (radialIso O) (radialIso O')).symm y))
    rw [mapGlue_radial_iff, radialDrop_outPort, radialDrop_outPort, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  · exact (mapGenus_radial C x).symm
  · exact (Fin.sum_univ_one fun _ => C.closed).symm

end Radial

/-- (L4) The radial diagram acts as the identity on cobordisms, up to the renaming of loops. -/
theorem exists_radial_map_iso (k : ℕ) :
    ∃ (ρ : ∀ O : Smoothing k, Cobordism ((radial k).smoothing fun _ => O) O)
      (ρ' : ∀ O : Smoothing k, Cobordism O ((radial k).smoothing fun _ => O)),
      (∀ O, (ρ O).comp (ρ' O) = Cobordism.id _) ∧ (∀ O, (ρ' O).comp (ρ O) = Cobordism.id _) ∧
        ∀ (O O' : Smoothing k) (C : Cobordism O O'),
          (ρ O).comp C = ((radial k).map fun _ => C).comp (ρ O') :=
  ⟨fun O => Cobordism.ofIso (radialIso O), fun O => Cobordism.ofIso (radialIso O).symm,
    fun O => Cobordism.ofIso_comp_ofIso_symm (radialIso O),
    fun O => Cobordism.ofIso_symm_comp_ofIso (radialIso O),
    fun _ _ C => Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ (radial_map_eq_transport C)⟩

end ArcDiagram

end BarNatan
