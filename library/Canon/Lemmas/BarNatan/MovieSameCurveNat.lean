/-
The product cobordisms that match the curves of a smoothing of a composite tangle diagram with
the curves of the smoothing composed from the smoothings of its pieces are natural.
-/
import Canon.Lemmas.BarNatan.MovieSameCurve
import Canon.Lemmas.BarNatan.MovieOfRel
import Canon.Lemmas.BarNatan.PlanarAssoc
import Canon.Lemmas.BarNatan.PlanarUnit
import Canon.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.WireAct

/-!
# Naturality of the matching of curves of a composite diagram

A tangle diagram without ends is composed by a planar arc diagram `D` from tangle diagrams `P i`
in the disk placed into its holes.  A smoothing of the composite diagram and the smoothing that
`D` composes from the smoothings of the pieces have the same closed curves, matched by
`BarNatan.ArcDiagram.SameCurve`.  The product cobordisms of these matchings intertwine the
cobordism between two smoothings of the composite diagram with the cobordism that `D` composes
from the cobordisms between the smoothings of the pieces.

The matching is the composite of three renamings of loops, each of which is natural for the
planar operation on cobordisms: the renumbering of the holes of the substituted arc diagram,
a renumbering of its closed arcs, and the renaming given by the associativity of planar
composition.

## Main results

* `BarNatan.ArcDiagram.loopPermIso`, `BarNatan.ArcDiagram.map_eq_transport_loopPermIso`: the
  planar operation on cobordisms is not affected by a renumbering of the closed arcs of the
  diagram.
* `BarNatan.ArcDiagram.subst_map_eq_transport_nestIso`: associativity of planar composition on
  cobordisms, with its renaming of the loops made explicit.
* `BarNatan.ArcDiagram.homMk_cubeCob_comp_sameCurve`: the naturality of the matching of curves.
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

/-! ### Renumbering the closed arcs of a diagram -/

section LoopPerm

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  (X : ArcDiagram ι ks k) (π : Equiv.Perm (Fin X.loops))

/-- The renaming of the loops of a composed smoothing that renumbers the closed arcs of the
diagram by the permutation `π`. -/
def loopPermIso (O : ∀ i, Smoothing (ks i)) : (X.smoothing O).Iso (X.smoothing O) where
  pair_eq := fun _ => rfl
  loop := Equiv.sumCongr π (Equiv.refl _)

variable (O O' : ∀ i, Smoothing (ks i))

/-- The places of the surface built in a diagram, the closed arcs of the diagram being
renumbered. -/
private def loopPermVertex : X.MapVertex O O' ≃ X.MapVertex O O' :=
  Equiv.sumCongr (portEquiv (X.loopPermIso π O) (X.loopPermIso π O')) (Equiv.refl _)

/-- The renumbering of the closed arcs acts on a port of the result through the renaming of the
ports. -/
private theorem loopPermVertex_outPort (x : Port (X.smoothing O) (X.smoothing O')) :
    X.loopPermVertex π O O' (X.outPort O O' x) =
      X.outPort O O' (portEquiv (X.loopPermIso π O) (X.loopPermIso π O') x) := rfl

/-- The renumbering of the closed arcs fixes the vertical lines over the marked points. -/
private theorem loopPermVertex_endVertex (x : ArcEnd ι ks k) :
    X.loopPermVertex π O O' (X.endVertex O O' x) = X.endVertex O O' x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- The renumbering of the closed arcs fixes the vertical lines over the marked points of the
diagram and of the smoothings placed into its holes. -/
private theorem loopPermVertex_seamVertex
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    X.loopPermVertex π O O' (X.seamVertex O O' z) = X.seamVertex O O' z := by
  rcases z with x | ⟨i, p | y⟩
  · exact X.loopPermVertex_endVertex π O O' x
  · rfl
  · exact y.1.elim0

/-- Renumbering the closed arcs by a permutation and then by its inverse does nothing. -/
private theorem loopPermVertex_symm_apply (u : X.MapVertex O O') :
    X.loopPermVertex π.symm O O' (X.loopPermVertex π O O' u) = u := by
  rcases u with (q | (n | l) | (n | l)) | ⟨i, p⟩
  · rfl
  · exact congrArg (fun m => Sum.inl (Sum.inr (Sum.inl (Sum.inl m)))) (π.symm_apply_apply n)
  · rfl
  · exact congrArg (fun m => Sum.inl (Sum.inr (Sum.inr (Sum.inl m)))) (π.symm_apply_apply n)
  · rfl
  · rfl

variable (C : ∀ i, Cobordism (O i) (O' i))

/-- Adjacent places stay adjacent when the closed arcs of the diagram are renumbered. -/
private theorem mapAdj_loopPermVertex {u v : X.MapVertex O O'} (h : X.mapAdj C u v) :
    X.mapAdj C (X.loopPermVertex π O O' u) (X.loopPermVertex π O O' v) := by
  rcases h with ⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
    ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
  · exact Or.inl ⟨i, p, p', rfl, rfl, h⟩
  · exact Or.inr (Or.inl ⟨x, X.loopPermVertex_endVertex π O O' x,
      X.loopPermVertex_endVertex π O O' _⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨π l, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨γ, z, hz, rfl, X.loopPermVertex_seamVertex π O O' z⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨γ, z, hz, rfl, X.loopPermVertex_seamVertex π O O' z⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, rfl, rfl⟩)))))))

/-- The components of the surface are not affected by the renumbering of the closed arcs of the
diagram. -/
private theorem mapGlue_loopPermVertex_iff (u v : X.MapVertex O O') :
    (X.mapGlue C).r (X.loopPermVertex π O O' u) (X.loopPermVertex π O O' v) ↔
      (X.mapGlue C).r u v :=
  eqvGen_equiv_iff (X.loopPermVertex π O O') (fun u v => ⟨fun h => by
    have h' := X.mapAdj_loopPermVertex π.symm O O' C h
    rwa [loopPermVertex_symm_apply, loopPermVertex_symm_apply] at h',
    X.mapAdj_loopPermVertex π O O' C⟩) u v

/-- The renumbering of the closed arcs carries the component through a place onto the component
through its image. -/
private theorem mapCls_loopPermVertex (u : X.MapVertex O O') :
    X.mapCls C (X.loopPermVertex π O O' u) =
      (X.mapCls C u).map (X.loopPermVertex π O O').toEmbedding := by
  ext w
  rw [mem_mapCls, Finset.mem_map_equiv, mem_mapCls]
  have h := X.mapGlue_loopPermVertex_iff π O O' C u ((X.loopPermVertex π O O').symm w)
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- The weight of a component of the surface is not affected by the renumbering of the closed
arcs of the diagram. -/
private theorem mapWeight_loopPermVertex (K : Finset (X.MapVertex O O')) :
    X.mapWeight C (K.map (X.loopPermVertex π O O').toEmbedding) = X.mapWeight C K := by
  unfold mapWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Finset.univ.filter fun p =>
      X.holePort O O' i p ∈ K.map (X.loopPermVertex π O O').toEmbedding) =
      Finset.univ.filter fun p => X.holePort O O' i p ∈ K := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.mem_map' (X.loopPermVertex π O O').toEmbedding (a := X.holePort O O' i p)
  rw [h]

/-- The genus of a component of the surface is not affected by the renumbering of the closed
arcs of the diagram. -/
private theorem mapGenus_loopPermVertex (K : Finset (X.MapVertex O O')) :
    X.mapGenus C (K.map (X.loopPermVertex π O O').toEmbedding) = X.mapGenus C K := by
  unfold mapGenus mapEuler
  have h : (Finset.univ.filter fun x =>
      X.outPort O O' x ∈ K.map (X.loopPermVertex π O O').toEmbedding) =
      (Finset.univ.filter fun x => X.outPort O O' x ∈ K).map
        (portEquiv (X.loopPermIso π O) (X.loopPermIso π O')).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    have h1 : (X.loopPermVertex π O O').symm (X.outPort O O' x) =
        X.outPort O O' ((portEquiv (X.loopPermIso π O) (X.loopPermIso π O')).symm x) := by
      rw [Equiv.symm_apply_eq, loopPermVertex_outPort, Equiv.apply_symm_apply]
    rw [h1]
  rw [h, mapWeight_loopPermVertex, circleCount_map,
    show (portEquiv (X.loopPermIso π O) (X.loopPermIso π O')).toEmbedding =
      (Equiv.sumCongr (Equiv.refl (Fin k))
        (Equiv.sumCongr (X.loopPermIso π O).loop (X.loopPermIso π O').loop)).toEmbedding from rfl,
    pointCount_map]

/-- The planar operation of a diagram on cobordisms is not affected by the renumbering of the
closed arcs of the diagram at the bottom and at the top. -/
theorem map_eq_transport_loopPermIso :
    X.map C = (X.map C).transport (X.loopPermIso π O) (X.loopPermIso π O') := by
  rw [Cobordism.eq_transport_iff]
  refine ⟨fun x y => ?_, fun x => ?_, rfl⟩
  · have h := X.mapGlue_loopPermVertex_iff π O O' C
      (X.outPort O O' ((portEquiv (X.loopPermIso π O) (X.loopPermIso π O')).symm x))
      (X.outPort O O' ((portEquiv (X.loopPermIso π O) (X.loopPermIso π O')).symm y))
    rw [loopPermVertex_outPort, loopPermVertex_outPort, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h
    exact h
  · change X.mapGenus C (X.mapCls C (X.outPort O O' x)) =
      X.mapGenus C (X.mapCls C
        (X.outPort O O' ((portEquiv (X.loopPermIso π O) (X.loopPermIso π O')).symm x)))
    have h : X.outPort O O' x = X.loopPermVertex π O O'
        (X.outPort O O' ((portEquiv (X.loopPermIso π O) (X.loopPermIso π O')).symm x)) := by
      rw [loopPermVertex_outPort, Equiv.apply_symm_apply]
    rw [h, mapCls_loopPermVertex, mapGenus_loopPermVertex]

end LoopPerm

/-! ### Associativity of planar composition, as a renaming -/

section Assoc

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))

/-- **Associativity of planar composition, as a renaming.**  For planar arc diagrams `D` and
`E i`, the cobordism obtained by placing cobordisms into the holes of `D.subst E` is the
cobordism obtained in two stages, read through the renaming of the loops
`BarNatan.ArcDiagram.nestIso` at the bottom and at the top. -/
theorem subst_map_eq_transport_nestIso (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable)
    {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)} (C : ∀ x, Cobordism (O x) (O' x)) :
    (D.subst E).map C = (D.nestedMap E C).transport
      (nestIso D E (fun i => (hE i).smoothing_pair) hD.smoothing_pair
        (hD.subst hE).smoothing_pair O)
      (nestIso D E (fun i => (hE i).smoothing_pair) hD.smoothing_pair
        (hD.subst hE).smoothing_pair O') := by
  have hls : ∀ x : Σ i, κ i, Even (ls x.1 x.2) := fun x => (O x).even
  have hks : ∀ i, Even (ks i) := fun i => ((E i).smoothing fun j => O ⟨i, j⟩).even
  obtain ⟨t, ht⟩ := hD.exists_isCheckerboard hks
  have hu : ∀ i, ∃ u : ArcEnd (κ i) (ls i) (ks i) → Bool, (E i).IsCheckerboard u :=
    fun i => (hE i).exists_isCheckerboard fun j => hls ⟨i, j⟩
  choose u hu using hu
  obtain ⟨v, hv⟩ := (hD.subst hE).exists_isCheckerboard hls
  have hE' : ∀ i P q, ((E i).smoothing P).pair q = (E i).smoothingPair P q :=
    fun i => (hE i).smoothing_pair
  have hD' := hD.smoothing_pair
  have hDE := (hD.subst hE).smoothing_pair
  refine Cobordism.eq_transport_of_weight (nestIso D E hE' hD' hDE O) (nestIso D E hE' hD' hDE O')
    (D.nestedMap E C) ((D.subst E).map C) (fun x y => ?_) (fun x => ?_)
    (nestedMap_closed D E C).symm
  · have hx : Sum.map id (Sum.map (nestLoopEquiv D E O hE') (nestLoopEquiv D E O' hE'))
        ((portEquiv (nestIso D E hE' hD' hDE O) (nestIso D E hE' hD' hDE O')).symm x) = x :=
      (portEquiv (nestIso D E hE' hD' hDE O) (nestIso D E hE' hD' hDE O')).apply_symm_apply x
    have hy : Sum.map id (Sum.map (nestLoopEquiv D E O hE') (nestLoopEquiv D E O' hE'))
        ((portEquiv (nestIso D E hE' hD' hDE O) (nestIso D E hE' hD' hDE O')).symm y) = y :=
      (portEquiv (nestIso D E hE' hD' hDE O) (nestIso D E hE' hD' hDE O')).apply_symm_apply y
    have h := nestedMap_rel_iff D E C hE' hD' hDE
      ((portEquiv (nestIso D E hE' hD' hDE O) (nestIso D E hE' hD' hDE O')).symm x)
      ((portEquiv (nestIso D E hE' hD' hDE O) (nestIso D E hE' hD' hDE O')).symm y)
    rw [hx, hy] at h
    exact h.symm
  · have hx : Sum.map id (Sum.map (nestLoopEquiv D E O hE') (nestLoopEquiv D E O' hE'))
        ((portEquiv (nestIso D E hE' hD' hDE O) (nestIso D E hE' hD' hDE O')).symm x) = x :=
      (portEquiv (nestIso D E hE' hD' hDE O) (nestIso D E hE' hD' hDE O')).apply_symm_apply x
    have h := nestedMap_weight D E C hE' t ht u hu v hv hD' hDE
      ((portEquiv (nestIso D E hE' hD' hDE O) (nestIso D E hE' hD' hDE O')).symm x)
    rw [hx] at h
    exact h.symm

end Assoc

/-! ### The composite diagram and the substituted arc diagram -/

section Act

variable {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0) {hD : D.IsDrawable}
  (P : ∀ i, TangleDiagram (ks i))

/-- The renaming `a` of the loops, from the smoothing of the composite diagram in the state `s₁`
to the smoothing obtained from the substituted arc diagram and the smoothed crossings `O`, keeps
the numbers of the closed arcs and carries a closed curve through crossings to the curve
through the same darts. -/
private def IsActIso (s₁ : (D.wireAct hD P).State)
    (O : (Σ i, Fin (P i).numCrossings) → Smoothing 4)
    (a : ((D.wireAct hD P).smoothing s₁).Iso ((D.subst fun i => (P i).arcs).smoothing O)) : Prop :=
  (∀ n : Fin (D.wireAct hD P).arcs.loops, a.loop (Sum.inl n) = Sum.inl n) ∧
    ∀ γ : (D.wireAct hD P).arcs.SubstLoop fun c =>
        (crossingSmoothing ((D.wireAct hD P).oddOver c) (s₁ c)).toArcDiagram,
      ∃ γ' : (D.subst fun i => (P i).arcs).SubstLoop fun x => (O x).toArcDiagram,
        a.loop (Sum.inr (Sum.inr γ)) = Sum.inr (Sum.inr γ') ∧
          ∀ z, Quotient.mk _ (D.actSubstEnd P z) = γ'.1 ↔ Quotient.mk _ z = γ.1

/-- The cobordism between the smoothings of the composite diagram in the states `s₁` and `t₁`
is, up to renamings of the loops that keep the closed arcs and the darts of the closed curves,
the cobordism that the substituted arc diagram composes from the cobordisms at the crossings of
the pieces between the states `s` and `t`. -/
private def ActNat (s t s₁ t₁ : (D.wireAct hD P).State) : Prop :=
  ∃ (a : ((D.wireAct hD P).smoothing s₁).Iso
      ((D.subst fun i => (P i).arcs).smoothing (D.pieceCrossing P s)))
    (b : ((D.wireAct hD P).smoothing t₁).Iso
      ((D.subst fun i => (P i).arcs).smoothing (D.pieceCrossing P t))),
    IsActIso D P s₁ (D.pieceCrossing P s) a ∧ IsActIso D P t₁ (D.pieceCrossing P t) b ∧
      (D.wireAct hD P).cubeCob s₁ t₁ =
        ((D.subst fun i => (P i).arcs).map (O := D.pieceCrossing P s)
          (O' := D.pieceCrossing P t) fun x =>
            crossingCob ((P x.1).oddOver x.2) (s (finSigmaFinEquiv x))
              (t (finSigmaFinEquiv x))).transport a.symm b.symm

/-- The cobordism between two smoothings of the composite diagram is, up to renamings of the
loops, the cobordism that the substituted arc diagram composes from the cobordisms at the
crossings of the pieces. -/
private theorem actNat_self (s t : (D.wireAct hD P).State) : ActNat D P s t s t := by
  have h : ActNat D P s t
      (fun j : Fin (∑ i, (P i).numCrossings) => s (finSigmaFinEquiv (finSigmaFinEquiv.symm j)))
      (fun j : Fin (∑ i, (P i).numCrossings) =>
        t (finSigmaFinEquiv (finSigmaFinEquiv.symm j))) :=
    ⟨reindexIso finSigmaFinEquiv (D.subst fun i => (P i).arcs) (D.pieceCrossing P s),
      reindexIso finSigmaFinEquiv (D.subst fun i => (P i).arcs) (D.pieceCrossing P t),
      ⟨fun n => rfl, fun γ => ⟨_, rfl, fun z => mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ⟩⟩,
      ⟨fun n => rfl, fun γ => ⟨_, rfl, fun z => mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ⟩⟩,
      reindex_map_eq_transport finSigmaFinEquiv (D.subst fun i => (P i).arcs)
        (D.pieceCrossing P s) (D.pieceCrossing P t) (fun x =>
          crossingCob ((P x.1).oddOver x.2) (s (finSigmaFinEquiv x)) (t (finSigmaFinEquiv x)))⟩
  have hs : (fun j : Fin (∑ i, (P i).numCrossings) =>
      s (finSigmaFinEquiv (finSigmaFinEquiv.symm j))) = s :=
    funext fun j => congrArg s (finSigmaFinEquiv.apply_symm_apply j)
  have ht : (fun j : Fin (∑ i, (P i).numCrossings) =>
      t (finSigmaFinEquiv (finSigmaFinEquiv.symm j))) = t :=
    funext fun j => congrArg t (finSigmaFinEquiv.apply_symm_apply j)
  rw [hs, ht] at h
  exact h

/-- A renaming that keeps the darts of the closed curves carries a closed curve through
crossings of the composite diagram to its image under `actSubstLoop`. -/
private theorem IsActIso.loop_curve {s : (D.wireAct hD P).State}
    {a : ((D.wireAct hD P).smoothing s).Iso
      ((D.subst fun i => (P i).arcs).smoothing (D.pieceCrossing P s))}
    (ha : IsActIso D P s (D.pieceCrossing P s) a)
    (γ : (D.wireAct hD P).arcs.SubstLoop fun c =>
      (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram) :
    a.loop (Sum.inr (Sum.inr γ)) = Sum.inr (Sum.inr (D.actSubstLoop P s γ)) := by
  obtain ⟨γ', h1, h2⟩ := ha.2 γ
  rw [h1]
  obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
  have h3 := (h2 z).2 hz
  have h4 : Quotient.mk _ (D.actSubstEnd P z) = (D.actSubstLoop P s γ).1 :=
    (mk_eq_closedCurveEquiv_iff _ _ _ _ (D.actSubstEnd P) (D.actSubstEnd_substArc P s)
      (D.actSubstEnd_substSeam P) z γ).2 hz
  exact congrArg (fun c => Sum.inr (Sum.inr c)) (Subtype.ext (h3.symm.trans h4))

end Act

/-! ### The matching of curves as a renaming of loops -/

section Total

variable {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0) (hD : D.IsDrawable)
  (P : ∀ i, TangleDiagram (ks i))
  (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃ D.SubstLoop fun i => (P i).arcs)

/-- The numbering of the closed arcs of a composite diagram: the closed arcs of `D`, then the
closed arcs of the pieces in turn, then the closed curves made of arcs of `D` and of the pieces
in the order given by `ν`. -/
private def loopNumber :
    Fin D.loops ⊕ (Σ i, Fin (P i).arcs.loops) ⊕ (D.SubstLoop fun i => (P i).arcs) ≃
      Fin (D.subst fun i => (P i).arcs).loops :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr finSigmaFinEquiv ν.symm)).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv))

/-- A closed arc of `D` keeps its number. -/
private theorem loopNumber_inl (l : Fin D.loops) :
    ((loopNumber D P ν (Sum.inl l) : Fin _) : ℕ) = l := rfl

/-- The closed arcs of the pieces are numbered after those of `D`. -/
private theorem loopNumber_inr_inl (x : Σ i, Fin (P i).arcs.loops) :
    ((loopNumber D P ν (Sum.inr (Sum.inl x)) : Fin _) : ℕ) =
      D.loops + (finSigmaFinEquiv x : ℕ) := rfl

/-- The closed curves made of arcs of `D` and of the pieces are numbered last, in the order
given by `ν`. -/
private theorem loopNumber_inr_inr (γ : D.SubstLoop fun i => (P i).arcs) :
    ((loopNumber D P ν (Sum.inr (Sum.inr γ)) : Fin _) : ℕ) =
      D.loops + ∑ i, (P i).arcs.loops + (ν.symm γ : ℕ) := rfl

/-- The renaming of the loops between the smoothing of a composite diagram and the smoothing
composed from the smoothings of the pieces: the renaming `a` to the smoothing obtained from the
substituted arc diagram, the renumbering of its closed arcs, and the renaming given by the
associativity of planar composition. -/
private noncomputable def totalIso (s : (D.wireAct hD P).State)
    (a : ((D.wireAct hD P).smoothing s).Iso
      ((D.subst fun i => (P i).arcs).smoothing (D.pieceCrossing P s))) :
    ((D.wireAct hD P).smoothing s).Iso
      (D.smoothing fun i => (P i).smoothing (D.pieceState P s i)) :=
  (a.trans ((D.subst fun i => (P i).arcs).loopPermIso
      ((loopNumber D P ν).symm.trans (substLoopsEquiv D fun i => (P i).arcs))
      (D.pieceCrossing P s))).trans
    (nestIso D (fun i => (P i).arcs) (fun i => (P i).planar.smoothing_pair) hD.smoothing_pair
      (hD.subst fun i => (P i).planar).smoothing_pair (D.pieceCrossing P s)).symm

variable {s : (D.wireAct hD P).State}
  {a : ((D.wireAct hD P).smoothing s).Iso
    ((D.subst fun i => (P i).arcs).smoothing (D.pieceCrossing P s))}

/-- The renaming `totalIso` on a closed arc of the composite diagram. -/
private theorem totalIso_loop_inl (ha : IsActIso D P s (D.pieceCrossing P s) a)
    (n : Fin (D.wireAct hD P).arcs.loops) :
    (totalIso D hD P ν s a).loop (Sum.inl n) =
      countToNestLoop D (fun i => (P i).arcs) (D.pieceCrossing P s)
        (fun i => (P i).planar.smoothing_pair) ((loopNumber D P ν).symm n) := by
  change flatToNestLoop D (fun i => (P i).arcs) (D.pieceCrossing P s)
    (fun i => (P i).planar.smoothing_pair) (Sum.map _ id (a.loop (Sum.inl n))) = _
  rw [ha.1 n]
  change countToNestLoop D (fun i => (P i).arcs) (D.pieceCrossing P s)
    (fun i => (P i).planar.smoothing_pair) ((substLoopsEquiv D fun i => (P i).arcs).symm
      (substLoopsEquiv D (fun i => (P i).arcs) ((loopNumber D P ν).symm n))) = _
  rw [Equiv.symm_apply_apply]

/-- The renaming `totalIso` on a closed curve through crossings of the composite diagram. -/
private theorem totalIso_loop_curve (ha : IsActIso D P s (D.pieceCrossing P s) a)
    (γ : (D.wireAct hD P).arcs.SubstLoop fun c =>
      (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram) :
    (totalIso D hD P ν s a).loop (Sum.inr (Sum.inr γ)) =
      nestCurveLoop D (fun i => (P i).arcs) (D.pieceCrossing P s)
        ((curveLoopEquiv D (fun i => (P i).arcs) (D.pieceCrossing P s)
          (fun i => (P i).planar.smoothing_pair)).symm (Sum.inl (D.actSubstLoop P s γ))) := by
  change flatToNestLoop D (fun i => (P i).arcs) (D.pieceCrossing P s)
    (fun i => (P i).planar.smoothing_pair) (Sum.map _ id (a.loop (Sum.inr (Sum.inr γ)))) = _
  rw [ha.loop_curve D P γ]
  rfl

/-- The renaming `totalIso` matches every closed curve of the smoothing of the composite diagram
with the same curve of the smoothing composed from the smoothings of the pieces. -/
private theorem sameCurve_totalIso (ha : IsActIso D P s (D.pieceCrossing P s) a)
    (l : ((D.wireAct hD P).smoothing s).Loop) :
    D.SameCurve P ν s l ((totalIso D hD P ν s a).loop l) := by
  have hE : ∀ i Q q, ((P i).arcs.smoothing Q).pair q = (P i).arcs.smoothingPair Q q :=
    fun i => (P i).planar.smoothing_pair
  have hsymm : ∀ c, flatLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s) c =
      nestLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s)
        ((curveLoopEquiv D (fun i => (P i).arcs) (D.pieceCrossing P s) hE).symm c) := by
    intro c
    rw [← flatLoopClass_curveLoopEquiv D (fun i => (P i).arcs) (D.pieceCrossing P s) hE,
      Equiv.apply_symm_apply]
  rcases l with n | u | γ
  · rw [totalIso_loop_inl D hD P ν ha n]
    obtain ⟨w, rfl⟩ := (loopNumber D P ν).surjective n
    rw [Equiv.symm_apply_apply]
    rcases w with l0 | x | γ₀
    · exact loopNumber_inl D P ν l0
    · exact loopNumber_inr_inl D P ν x
    · have h4 := hsymm (Sum.inr γ₀)
      change D.SameCurve P ν s _ (nestCurveLoop D (fun i => (P i).arcs) (D.pieceCrossing P s)
        ((curveLoopEquiv D (fun i => (P i).arcs) (D.pieceCrossing P s) hE).symm (Sum.inr γ₀)))
      rcases hc : (curveLoopEquiv D (fun i => (P i).arcs) (D.pieceCrossing P s) hE).symm
        (Sum.inr γ₀) with δ | ⟨i, δ⟩
      · rw [hc] at h4
        refine (D.sameCurve_inl_inr_inr_iff P ν s _ δ).2
          ⟨ν.symm γ₀, loopNumber_inr_inr D P ν γ₀, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact h4
      · rw [hc] at h4
        exact absurd h4 (flatLoopClass_inr_ne_nestLoopClass_inr D (fun i => (P i).arcs)
          (D.pieceCrossing P s) hE γ₀ i δ)
  · exact u.2.elim0
  · rw [totalIso_loop_curve D hD P ν ha γ]
    have h4 := hsymm (Sum.inl (D.actSubstLoop P s γ))
    rcases hc : (curveLoopEquiv D (fun i => (P i).arcs) (D.pieceCrossing P s) hE).symm
      (Sum.inl (D.actSubstLoop P s γ)) with δ | ⟨i, δ⟩
    · rw [hc] at h4
      exact (D.sameCurve_inr_inr_inr_inr_iff P ν s γ δ).2 h4
    · rw [hc] at h4
      exact (D.sameCurve_inr_inr_inner_iff P ν s γ i δ).2 h4

/-- The product cobordism along `SameCurve` is the product cobordism of the renaming
`totalIso`. -/
private theorem ofRel_sameCurve_eq_ofIso (ha : IsActIso D P s (D.pieceCrossing P s) a) :
    Cobordism.ofRel (D.SameCurve P ν s) = Cobordism.ofIso (totalIso D hD P ν s a) :=
  Cobordism.ofRel_eq_ofIso _ fun l _ =>
    ⟨fun h => ((D.existsUnique_sameCurve P ν s).1 l).unique
      (sameCurve_totalIso D hD P ν ha l) h,
      fun h => h ▸ sameCurve_totalIso D hD P ν ha l⟩

end Total

/-! ### Naturality -/

section Main

variable {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0) (hD : D.IsDrawable)
  (P : ∀ i, TangleDiagram (ks i))
  (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃ D.SubstLoop fun i => (P i).arcs)

/-- On cobordisms, the operation of a planar arc diagram places them into the cylinders over its
holes. -/
private theorem coblMap_homMk_eq {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {O O' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (O i) (O' i)) :
    D.coblMap hD (X := fun i => Cob3l.of (O i)) (Y := fun i => Cob3l.of (O' i))
      (fun i => Cob3l.homMk (C i)) = Cob3l.homMk (D.map C) :=
  (D.coblMap_eq_cobLift_map hD _).trans
    (multiLift_map_embedding (fun i => localRel (ks i)) (D.cobQuot hD) (D.killsRel_cobQuot hD)
      (fun i => Cob3.of (O i)) (fun i => Cob3.of (O' i)) (fun i => Cob3.homMk (C i)))

/-- **Naturality of the matching of curves.**  The product cobordisms along `SameCurve` carry
the cobordism between two smoothings of a composite diagram to the cobordism that the planar
arc diagram `D` composes from the cobordisms between the smoothings of the pieces. -/
theorem homMk_cubeCob_comp_sameCurve (s t : (D.wireAct hD P).State) :
    Cob3l.homMk ((D.wireAct hD P).cubeCob s t) ≫ Cob3l.homMk (Cobordism.ofRel (D.SameCurve P ν t)) =
      Cob3l.homMk (Cobordism.ofRel (D.SameCurve P ν s)) ≫
        D.coblMap hD (X := fun i => Cob3l.of ((P i).smoothing (D.pieceState P s i)))
          (Y := fun i => Cob3l.of ((P i).smoothing (D.pieceState P t i)))
          (fun i => Cob3l.homMk ((P i).cubeCob (D.pieceState P s i) (D.pieceState P t i))) := by
  obtain ⟨a, b, ha, hb, hnat⟩ := actNat_self D P s t
  have h1 := subst_map_eq_transport_nestIso D (fun i => (P i).arcs) hD (fun i => (P i).planar)
    (O := D.pieceCrossing P s) (O' := D.pieceCrossing P t) fun x =>
      crossingCob ((P x.1).oddOver x.2) (s (finSigmaFinEquiv x)) (t (finSigmaFinEquiv x))
  have h2 := (D.subst fun i => (P i).arcs).map_eq_transport_loopPermIso
    ((loopNumber D P ν).symm.trans (substLoopsEquiv D fun i => (P i).arcs))
    (D.pieceCrossing P s) (D.pieceCrossing P t) fun x =>
      crossingCob ((P x.1).oddOver x.2) (s (finSigmaFinEquiv x)) (t (finSigmaFinEquiv x))
  have h3 := congrArg (Cobordism.transport a b) hnat
  rw [Cobordism.transport_transport, Smoothing.Iso.symm_trans, Smoothing.Iso.symm_trans,
    Cobordism.transport_refl] at h3
  have h4 := congrArg (Cobordism.transport
    (nestIso D (fun i => (P i).arcs) (fun i => (P i).planar.smoothing_pair) hD.smoothing_pair
      (hD.subst fun i => (P i).planar).smoothing_pair (D.pieceCrossing P s)).symm
    (nestIso D (fun i => (P i).arcs) (fun i => (P i).planar.smoothing_pair) hD.smoothing_pair
      (hD.subst fun i => (P i).planar).smoothing_pair (D.pieceCrossing P t)).symm) h1
  rw [Cobordism.transport_transport, Smoothing.Iso.trans_symm, Smoothing.Iso.trans_symm,
    Cobordism.transport_refl] at h4
  have hM : (D.map fun i => (P i).cubeCob (D.pieceState P s i) (D.pieceState P t i)) =
      ((D.wireAct hD P).cubeCob s t).transport (totalIso D hD P ν s a)
        (totalIso D hD P ν t b) := by
    refine h4.symm.trans ?_
    rw [h2, ← h3, Cobordism.transport_transport, Cobordism.transport_transport]
    rfl
  have key : ((D.wireAct hD P).cubeCob s t).comp (Cobordism.ofRel (D.SameCurve P ν t)) =
      (Cobordism.ofRel (D.SameCurve P ν s)).comp
        (D.map fun i => (P i).cubeCob (D.pieceState P s i) (D.pieceState P t i)) := by
    rw [ofRel_sameCurve_eq_ofIso D hD P ν ha, ofRel_sameCurve_eq_ofIso D hD P ν hb]
    exact (Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ hM).symm
  have hc : D.coblMap hD (X := fun i => Cob3l.of ((P i).smoothing (D.pieceState P s i)))
      (Y := fun i => Cob3l.of ((P i).smoothing (D.pieceState P t i)))
      (fun i => Cob3l.homMk ((P i).cubeCob (D.pieceState P s i) (D.pieceState P t i))) =
      Cob3l.homMk (D.map fun i => (P i).cubeCob (D.pieceState P s i) (D.pieceState P t i)) :=
    coblMap_homMk_eq D hD _
  exact (Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk key).trans
    ((Cob3l.homMk_comp _ _).symm.trans
      (congrArg (fun m => Cob3l.homMk (Cobordism.ofRel (D.SameCurve P ν s)) ≫ m) hc.symm)))

end Main

end ArcDiagram

end BarNatan
