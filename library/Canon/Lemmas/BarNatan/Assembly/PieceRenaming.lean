/-
Renaming the loops of the smoothings in the holes of a diagram.
-/
import Canon.Lemmas.BarNatan.Assembly.SmoothingCurves

/-!
# Renaming the loops in the holes

The planar operation of a diagram on cobordisms commutes with renaming the loops of the
smoothings in its holes.

## Main definitions and results

* `BarNatan.ArcDiagram.mapIso`: the renaming of the loops of a composed smoothing that renamings
  of the loops in the holes induce.
* `BarNatan.ArcDiagram.map_transport`: the planar operation on renamed cobordisms.
-/

namespace BarNatan

namespace ArcDiagram

variable {k : ℕ} {ι : Type} {ks : ι → ℕ} [Fintype ι] [DecidableEq ι] (D : ArcDiagram ι ks k)
  {O₁ O₂ O₁' O₂' : ∀ i, Smoothing (ks i)}

omit [Fintype ι] [DecidableEq ι] in
theorem substArc_eq_of_iso (a : ∀ i, (O₁ i).Iso (O₁' i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    substArc D (fun i => (O₁ i).toArcDiagram) z = substArc D (fun i => (O₁' i).toArcDiagram) z := by
  rcases z with x | ⟨i, q | y⟩
  · rfl
  · exact congrArg (fun q => (Sum.inr ⟨i, Sum.inl q⟩ : SubstEnd ι ks k (fun _ => Fin 0)
      (fun _ i => i.elim0))) ((a i).pair_eq q)
  · exact y.1.elim0

theorem smoothingPair_eq_of_iso (a : ∀ i, (O₁ i).Iso (O₁' i)) :
    D.smoothingPair O₁ = D.smoothingPair O₁' := by
  funext q
  have h1 := through_inl_inl D O₁ q
  rw [show substArc D (fun i => (O₁ i).toArcDiagram) = substArc D (fun i => (O₁' i).toArcDiagram)
    from funext (D.substArc_eq_of_iso a), through_inl_inl] at h1
  exact (Sum.inl_injective (Sum.inl_injective h1)).symm

/-- Renamings of the loops of the smoothings in the holes rename the loops of the composed
smoothing. -/
def mapIso (a : ∀ i, (O₁ i).Iso (O₁' i)) : (D.smoothing O₁).Iso (D.smoothing O₁') where
  pair_eq q := by simp only [ArcDiagram.smoothing, D.smoothingPair_eq_of_iso a]
  loop := Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.sigmaCongrRight fun i => (a i).loop)
    (closedCurveEquiv (substArc_involutive D fun i => (O₁' i).toArcDiagram) substSeam_involutive
      (substArc_involutive D fun i => (O₁ i).toArcDiagram) substSeam_involutive (Equiv.refl _)
      (D.substArc_eq_of_iso a) fun _ => rfl))

variable (a : ∀ i, (O₁ i).Iso (O₁' i)) (b : ∀ i, (O₂ i).Iso (O₂' i))

/-- The places of the surface built in a diagram, the loops in its holes being renamed. -/
def mapIsoVertex : D.MapVertex O₁ O₂ ≃ D.MapVertex O₁' O₂' :=
  Equiv.sumCongr (portEquiv (D.mapIso a) (D.mapIso b))
    (Equiv.sigmaCongrRight fun i => portEquiv (a i) (b i))

theorem mapIsoVertex_outPort (x : Port (D.smoothing O₁) (D.smoothing O₂)) :
    D.mapIsoVertex a b (D.outPort O₁ O₂ x) =
      D.outPort O₁' O₂' (portEquiv (D.mapIso a) (D.mapIso b) x) := rfl

theorem mapIsoVertex_endVertex (x : ArcEnd ι ks k) :
    D.mapIsoVertex a b (D.endVertex O₁ O₂ x) = D.endVertex O₁' O₂' x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

theorem mapIsoVertex_seamVertex
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    D.mapIsoVertex a b (D.seamVertex O₁ O₂ z) = D.seamVertex O₁' O₂' z := by
  rcases z with x | ⟨i, p | y⟩
  · exact D.mapIsoVertex_endVertex a b x
  · rfl
  · exact y.1.elim0

variable (C : ∀ i, Cobordism (O₁ i) (O₂ i))

theorem mapAdj_mapIsoVertex_iff (u v : D.MapVertex O₁ O₂) :
    D.mapAdj (fun i => (C i).transport (a i) (b i)) (D.mapIsoVertex a b u)
      (D.mapIsoVertex a b v) ↔ D.mapAdj C u v := by
  have hΨ := (D.mapIsoVertex a b).injective
  have hcl := fun (O O' : ∀ i, Smoothing (ks i)) (c : ∀ i, (O i).Iso (O' i)) =>
    mk_eq_closedCurveEquiv_iff (substArc_involutive D fun i => (O' i).toArcDiagram)
      substSeam_involutive (substArc_involutive D fun i => (O i).toArcDiagram)
      substSeam_involutive (Equiv.refl _) (D.substArc_eq_of_iso c) fun _ => rfl
  constructor
  · rintro (⟨i, p, p', hu, hv, h⟩ | ⟨x, hu, hv⟩ | ⟨l, hu, hv⟩ | ⟨i, l, hu, hv⟩ |
      ⟨i, l, hu, hv⟩ | ⟨γ, z, hz, hu, hv⟩ | ⟨γ, z, hz, hu, hv⟩ | ⟨q, hu, hv⟩ | ⟨q, hu, hv⟩)
    · obtain ⟨p, rfl⟩ := (portEquiv (a i) (b i)).surjective p
      obtain ⟨p', rfl⟩ := (portEquiv (a i) (b i)).surjective p'
      obtain rfl : u = D.holePort _ _ i p := hΨ hu
      obtain rfl : v = D.holePort _ _ i p' := hΨ hv
      rw [Cobordism.transport_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
      exact Or.inl ⟨i, p, p', rfl, rfl, h⟩
    · obtain rfl : u = D.endVertex _ _ x := hΨ (hu.trans (D.mapIsoVertex_endVertex a b x).symm)
      obtain rfl : v = D.endVertex _ _ (D.pair x) :=
        hΨ (hv.trans (D.mapIsoVertex_endVertex a b _).symm)
      exact Or.inr (Or.inl ⟨x, rfl, rfl⟩)
    · obtain rfl : u = D.botLoop _ _ (Sum.inl l) := hΨ hu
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
    · obtain ⟨γ, rfl⟩ := (closedCurveEquiv (substArc_involutive D fun i => (O₁' i).toArcDiagram)
        substSeam_involutive (substArc_involutive D fun i => (O₁ i).toArcDiagram)
        substSeam_involutive (Equiv.refl _) (D.substArc_eq_of_iso a) fun _ => rfl).surjective γ
      obtain rfl : u = D.botLoop _ _ (Sum.inr (Sum.inr γ)) := hΨ hu
      obtain rfl : v = D.seamVertex _ _ z := hΨ (hv.trans (D.mapIsoVertex_seamVertex a b z).symm)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨γ, z, (hcl _ _ a z γ).1 hz, rfl, rfl⟩)))))
    · obtain ⟨γ, rfl⟩ := (closedCurveEquiv (substArc_involutive D fun i => (O₂' i).toArcDiagram)
        substSeam_involutive (substArc_involutive D fun i => (O₂ i).toArcDiagram)
        substSeam_involutive (Equiv.refl _) (D.substArc_eq_of_iso b) fun _ => rfl).surjective γ
      obtain rfl : u = D.topLoop _ _ (Sum.inr (Sum.inr γ)) := hΨ hu
      obtain rfl : v = D.seamVertex _ _ z := hΨ (hv.trans (D.mapIsoVertex_seamVertex a b z).symm)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨γ, z, (hcl _ _ b z γ).1 hz, rfl, rfl⟩))))))
    · obtain rfl : u = D.outPort _ _ (Sum.inl q) := hΨ hu
      obtain rfl : v = D.outPort _ _ (Sum.inl ((D.smoothing O₁).pair q)) := hΨ (hv.trans
        (congrArg (fun q => D.outPort O₁' O₂' (Sum.inl q)) ((D.mapIso a).pair_eq q).symm))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl, rfl⟩)))))))
    · obtain rfl : u = D.outPort _ _ (Sum.inl q) := hΨ hu
      obtain rfl : v = D.outPort _ _ (Sum.inl ((D.smoothing O₂).pair q)) := hΨ (hv.trans
        (congrArg (fun q => D.outPort O₁' O₂' (Sum.inl q)) ((D.mapIso b).pair_eq q).symm))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, rfl, rfl⟩)))))))
  · rintro (⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
      ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
      ⟨q, rfl, rfl⟩)
    · refine Or.inl ⟨i, _, _, rfl, rfl, ?_⟩
      rw [Cobordism.transport_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact h
    · exact Or.inr (Or.inl ⟨x, D.mapIsoVertex_endVertex a b x, D.mapIsoVertex_endVertex a b _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, (a i).loop l, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, (b i).loop l, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, z, (hcl _ _ a z γ).2 hz, rfl, D.mapIsoVertex_seamVertex a b z⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, z, (hcl _ _ b z γ).2 hz, rfl, D.mapIsoVertex_seamVertex a b z⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl,
        congrArg (fun q => D.outPort O₁' O₂' (Sum.inl q)) ((D.mapIso a).pair_eq q)⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, rfl,
        congrArg (fun q => D.outPort O₁' O₂' (Sum.inl q)) ((D.mapIso b).pair_eq q)⟩)))))))

theorem mapGlue_mapIsoVertex_iff (u v : D.MapVertex O₁ O₂) :
    (D.mapGlue fun i => (C i).transport (a i) (b i)).r (D.mapIsoVertex a b u)
      (D.mapIsoVertex a b v) ↔ (D.mapGlue C).r u v :=
  eqvGen_equiv_iff (D.mapIsoVertex a b) (D.mapAdj_mapIsoVertex_iff a b C) u v

theorem mapCls_mapIsoVertex (u : D.MapVertex O₁ O₂) :
    D.mapCls (fun i => (C i).transport (a i) (b i)) (D.mapIsoVertex a b u) =
      (D.mapCls C u).map (D.mapIsoVertex a b).toEmbedding := by
  ext w
  rw [mem_mapCls, Finset.mem_map_equiv, mem_mapCls]
  have h := D.mapGlue_mapIsoVertex_iff a b C u ((D.mapIsoVertex a b).symm w)
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem mapWeight_mapIsoVertex (K : Finset (D.MapVertex O₁ O₂)) :
    D.mapWeight (fun i => (C i).transport (a i) (b i))
      (K.map (D.mapIsoVertex a b).toEmbedding) = D.mapWeight C K := by
  unfold mapWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Finset.univ.filter fun p =>
      D.holePort O₁' O₂' i p ∈ K.map (D.mapIsoVertex a b).toEmbedding) =
      (Finset.univ.filter fun p => D.holePort O₁ O₂ i p ∈ K).map
        (portEquiv (a i) (b i)).toEmbedding := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    exact Iff.rfl
  rw [h]
  exact Cobordism.sum_partWeight_transport (a i) (b i) (C i) _

theorem mapGenus_mapIsoVertex (K : Finset (D.MapVertex O₁ O₂)) :
    D.mapGenus (fun i => (C i).transport (a i) (b i))
      (K.map (D.mapIsoVertex a b).toEmbedding) = D.mapGenus C K := by
  unfold mapGenus mapEuler
  have h : (Finset.univ.filter fun x =>
      D.outPort O₁' O₂' x ∈ K.map (D.mapIsoVertex a b).toEmbedding) =
      (Finset.univ.filter fun x => D.outPort O₁ O₂ x ∈ K).map
        (portEquiv (D.mapIso a) (D.mapIso b)).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    exact Iff.rfl
  rw [h, mapWeight_mapIsoVertex, circleCount_map,
    show (portEquiv (D.mapIso a) (D.mapIso b)).toEmbedding = (Equiv.sumCongr (Equiv.refl (Fin k))
      (Equiv.sumCongr (D.mapIso a).loop (D.mapIso b).loop)).toEmbedding from rfl, pointCount_map]

/-- **The planar operation on cobordisms with renamed loops.** -/
theorem map_transport : (D.map fun i => (C i).transport (a i) (b i)) =
    (D.map C).transport (D.mapIso a) (D.mapIso b) := by
  rw [Cobordism.eq_transport_iff]
  refine ⟨fun x y => ?_, fun x => ?_, rfl⟩
  · have h := D.mapGlue_mapIsoVertex_iff a b C
      (D.outPort _ _ ((portEquiv (D.mapIso a) (D.mapIso b)).symm x))
      (D.outPort _ _ ((portEquiv (D.mapIso a) (D.mapIso b)).symm y))
    rw [mapIsoVertex_outPort, mapIsoVertex_outPort, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h
    exact h
  · change D.mapGenus _ (D.mapCls _ (D.outPort _ _ x)) = D.mapGenus C (D.mapCls C
      (D.outPort _ _ ((portEquiv (D.mapIso a) (D.mapIso b)).symm x)))
    rw [← mapGenus_mapIsoVertex D a b, ← mapCls_mapIsoVertex, mapIsoVertex_outPort,
      Equiv.apply_symm_apply]

end ArcDiagram

end BarNatan
