/-
The inverse of the transport on connected diagrams in a basis.
-/
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.StackSeries
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.MixExp

/-!
# The inverse of the transport

For vectors with coordinates, reading coloured diagrams with the vectors is inverted by expanding
every leg in the coordinates, and a weighted gluing by that of the opposite weight.  So the
transport is a bijection from the connected series without struts of one internal degree to the
connected symplectic Jacobi diagrams of that degree.

## Main definitions and results

* `DiagramSpace.connectedYProj`: the connected diagrams without struts of one internal degree.
* `SymplecticJacobi.Space.coordMap`: the expansion of the legs in coordinates.
* `SymplecticJacobi.Series.bijOn_chiInverseSPhi`: the bijection.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts SymplecticJacobi

variable {C : Type} {g : ℕ}

/-- Gluing some legs of a connected graph without struts keeps it connected. -/
theorem SymplecticJacobi.connected_glue {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] {G : Diagram V L} (hG : G.LegsOnVertices) (cG : G.Connected) {m : L → L}
    (hm : ∀ l, m (m l) = l) (h : G.GlueValid m) : (G.glue m h).Connected := by
  have hsurj : ∀ z : V ⊕ {l // m l = l}, ∃ a, gluedVertex hG m a = z := by
    rintro (v | ⟨l, hl⟩)
    · exact ⟨Sum.inl v, rfl⟩
    · exact ⟨Sum.inr l, by rw [gluedVertex, dif_pos hl]⟩
  refine ⟨cG.1.map (gluedVertex hG m), fun z z' => ?_⟩
  obtain ⟨a, rfl⟩ := hsurj z
  obtain ⟨b, rfl⟩ := hsurj z'
  exact linked_gluedVertex hG hm h (cG.2 a b)

namespace DiagramSpace

variable (C) in
/-- The projection to the connected diagrams without struts with `k` trivalent vertices. -/
def connectedYProj (k : ℕ) : DiagramSpace ℚ C →ₗ[ℚ] DiagramSpace ℚ C :=
  keep ℚ connected_stable ∘ₗ keepY C ∘ₗ keep ℚ (vertexCount_stable k)

open Classical in
theorem connectedYProj_of (k : ℕ) {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C) : connectedYProj C k (of ℚ G col) =
      if G.Connected ∧ G.LegsOnVertices ∧ Fintype.card V = k then of ℚ G col else 0 := by
  rw [connectedYProj, LinearMap.comp_apply, LinearMap.comp_apply, keep_of, Nat.card_eq_fintype_card]
  by_cases hk : Fintype.card V = k
  · rw [if_pos hk, keep_of]
    by_cases hY : G.LegsOnVertices
    · rw [if_pos ((isSubstantial_univ_iff _ _).2 hY), keep_of]
      simp [hk, hY]
    · rw [if_neg (mt (isSubstantial_univ_iff _ _).1 hY), map_zero, if_neg (fun h => hY h.2.1)]
  · rw [if_neg hk, map_zero, map_zero, if_neg (fun h => hk h.2.2)]

theorem connectedYProj_idem (k : ℕ) (x : DiagramSpace ℚ C) :
    connectedYProj C k (connectedYProj C k x) = connectedYProj C k x := by
  refine LinearMap.congr_fun (f := (connectedYProj C k).comp (connectedYProj C k))
    (g := connectedYProj C k) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, connectedYProj_of]
  split_ifs with h
  · rw [connectedYProj_of, if_pos h]
  · exact map_zero _

theorem keepY_connectedYProj (k : ℕ) (x : DiagramSpace ℚ C) :
    keepY C (connectedYProj C k x) = connectedYProj C k x := by
  refine LinearMap.congr_fun (f := (keepY C).comp (connectedYProj C k))
    (g := connectedYProj C k) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, connectedYProj_of]
  split_ifs with h
  · rw [keep_of, if_pos ((isSubstantial_univ_iff _ _).2 h.2.1)]
  · exact map_zero _

theorem keep_connectedYProj (k : ℕ) (x : DiagramSpace ℚ C) :
    keep ℚ (vertexCount_stable k) (connectedYProj C k x) = connectedYProj C k x := by
  refine LinearMap.congr_fun (f := (keep ℚ (vertexCount_stable k)).comp (connectedYProj C k))
    (g := connectedYProj C k) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, connectedYProj_of]
  split_ifs with h
  · rw [keep_of, if_pos (by rw [Nat.card_eq_fintype_card]; exact h.2.2)]
  · exact map_zero _

/-- The sign keeps the connected diagrams without struts. -/
theorem connectedYProj_signed (k : ℕ) (x : DiagramSpace ℚ C) :
    connectedYProj C k (signed (connectedYProj C k x)) = signed (connectedYProj C k x) := by
  refine LinearMap.congr_fun (f := (connectedYProj C k).comp (signed.comp (connectedYProj C k)))
    (g := signed.comp (connectedYProj C k)) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, connectedYProj_of]
  split_ifs with h
  · rw [signed_of, map_smul, connectedYProj_of, if_pos h]
  · simp

/-- A gluing keeps the connected diagrams without struts. -/
theorem connectedYProj_glueExp (k : ℕ) (w : Sym2 C → ℚ) (x : DiagramSpace ℚ C) :
    connectedYProj C k (glueExp 0 w (connectedYProj C k x)) =
      glueExp 0 w (connectedYProj C k x) := by
  classical
  refine LinearMap.congr_fun (f := (connectedYProj C k).comp ((glueExp 0 w).comp
    (connectedYProj C k))) (g := (glueExp 0 w).comp (connectedYProj C k))
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, connectedYProj_of]
  split_ifs with h
  swap
  · simp
  rw [glueExp_of, glueExpAt_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, Jacobi.Space.contract_cls_of_legsOnVertices h.2.1 m.2, ofSpace_cls,
    connectedYProj_of, if_pos]
  exact ⟨connected_glue h.2.1 h.1 m.2 _, Diagram.LegsOnVertices.glue h.2.1 m.2 _, h.2.2⟩

/-- The sign is an involution. -/
theorem signed_signed (x : DiagramSpace ℚ C) : signed (signed x) = x := by
  refine LinearMap.congr_fun (f := signed.comp signed) (g := LinearMap.id)
    (hom_ext fun n L _ _ G col => ?_) x
  rw [LinearMap.comp_apply, LinearMap.id_apply, signed_of, map_smul, signed_of, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end DiagramSpace

namespace SymplecticJacobi.Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Fintype C]

open Classical in
/-- The expansion of the legs of a symplectic Jacobi diagram in coordinates. -/
def coordMap (coord : H →ₗ[ℚ] C → ℚ) : SymplecticJacobi.Space H →ₗ[ℚ] DiagramSpace ℚ C :=
  lift (fun L _ _ d => (DiagramSpace.mixAt fun l => coord (d l)).comp strutFree)
    (fun L L' _ _ _ _ e d x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, strutFree_relabelLegs,
        DiagramSpace.mixAt_relabelLegs]
      rfl)
    (fun L _ _ d l a b => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, Function.apply_update (fun _ => coord),
        map_add, DiagramSpace.mixAt_apply, ← Finset.sum_add_distrib, ← add_smul]
      refine Finset.sum_congr rfl fun f _ => congrArg (· • _) ?_
      simp only [Function.apply_update (fun i (y : C → ℚ) => y (f i)), Pi.add_apply,
        Finset.prod_update_of_mem (Finset.mem_univ l), add_mul])
    (fun L _ _ d l r a => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, Function.apply_update (fun _ => coord),
        map_smul, DiagramSpace.mixAt_apply, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun f _ => congrArg (· • _) ?_
      simp only [Function.apply_update (fun i (y : C → ℚ) => y (f i)), Pi.smul_apply, smul_eq_mul,
        Finset.prod_update_of_mem (Finset.mem_univ l), mul_assoc])
    fun n m D d hD => by
      rw [LinearMap.comp_apply, strutFree_of, if_neg hD, map_zero]

variable (coord : H →ₗ[ℚ] C → ℚ) (c : C → H)

theorem coordMap_ofSpace {L : Type} [Fintype L] [DecidableEq L] (d : L → H)
    (x : Jacobi.Space ℚ L) :
    coordMap coord (ofSpace d x) = DiagramSpace.mixAt (fun l => coord (d l)) (strutFree x) := by
  classical
  rw [ofSpace_eq_fin d (Fintype.equivFin L)]
  have h : (coordMap coord).comp (ofSpace (d ∘ (Fintype.equivFin L).symm)) =
      (DiagramSpace.mixAt fun l => coord (d ((Fintype.equivFin L).symm l))).comp strutFree :=
    Jacobi.Space.hom_ext fun n D => by
      rw [LinearMap.comp_apply, ofSpace_of, coordMap, lift_ofFin]
      rfl
  refine (LinearMap.congr_fun h _).trans ?_
  rw [LinearMap.comp_apply, strutFree_relabelLegs, DiagramSpace.mixAt_relabelLegs]
  simp [Function.comp_def]

/-- Expanding a diagram read with the vectors gives it back. -/
theorem coordMap_colourMap [DecidableEq C] (hc : ∀ i, coord (c i) = Pi.single i 1)
    (x : DiagramSpace ℚ C) :
    coordMap coord (colourMap c x) = DiagramSpace.keepY C x := by
  refine LinearMap.congr_fun (f := (coordMap coord).comp (colourMap c))
    (g := DiagramSpace.keepY C) (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  rw [LinearMap.comp_apply, ← DiagramSpace.ofSpace_cls col G, colourMap_ofSpace,
    coordMap_ofSpace, DiagramSpace.keepY_ofSpace, strutFree_strutFree]
  simp only [Function.comp_apply, hc]
  convert DiagramSpace.mixAt_single col (strutFree (G.cls ℚ))

/-- Only the graphs without struts give an element. -/
theorem ofSpace_strutFree {L : Type} [Fintype L] [DecidableEq L] (d : L → H)
    (x : Jacobi.Space ℚ L) : ofSpace d (strutFree x) = ofSpace d x := by
  rw [ofSpace_eq_fin d (Fintype.equivFin L), ofSpace_eq_fin d (Fintype.equivFin L),
    ← strutFree_relabelLegs]
  refine LinearMap.congr_fun (f := (ofSpace _).comp strutFree) (g := ofSpace _)
    (Jacobi.Space.hom_ext fun n D => ?_) _
  rw [LinearMap.comp_apply, strutFree_of]
  split_ifs with h
  · rfl
  · rw [map_zero, ofSpace_of, ofFin_eq_zero h]

/-- An element is linear in each colour, so colours given by coordinates expand. -/
theorem ofSpace_sum_colours {L : Type} [Fintype L] [hL : DecidableEq L] (v : L → C → ℚ)
    (x : Jacobi.Space ℚ L) :
    ofSpace (fun l => ∑ i, v l i • c i) x = ∑ f : L → C, (∏ l, v l (f l)) • ofSpace (c ∘ f) x := by
  let F : MultilinearMap ℚ (fun _ : L => H) (SymplecticJacobi.Space H) :=
    { toFun := fun d => ofSpace d x
      map_update_add' := fun {inst} d l a b => by
        cases Subsingleton.elim inst hL
        rw [ofSpace_update_add, LinearMap.add_apply]
      map_update_smul' := fun {inst} d l r a => by
        cases Subsingleton.elim inst hL
        rw [ofSpace_update_smul, LinearMap.smul_apply] }
  have h1 : F (fun l => ∑ i, v l i • c i) = ∑ f : L → C, F (fun l => v l (f l) • c (f l)) :=
    MultilinearMap.map_sum F (fun l i => v l i • c i)
  refine h1.trans (Finset.sum_congr rfl fun f _ => ?_)
  exact MultilinearMap.map_smul_univ F (fun l => v l (f l)) (fun l => c (f l))

open Classical in
/-- Reading an expanded diagram gives it back. -/
theorem colourMap_coordMap (hv : ∀ v, ∑ i, coord v i • c i = v) (y : SymplecticJacobi.Space H) :
    colourMap c (coordMap coord y) = y := by
  refine LinearMap.congr_fun (f := (colourMap c).comp (coordMap coord)) (g := LinearMap.id)
    (hom_ext fun n m D d => ?_) y
  rw [LinearMap.comp_apply, LinearMap.id_apply, ← ofSpace_of, coordMap_ofSpace,
    DiagramSpace.mixAt_apply, map_sum]
  simp only [map_smul, colourMap_ofSpace]
  rw [← ofSpace_sum_colours, ofSpace_strutFree, ofSpace_strutFree]
  simp only [hv]

/-- The expansion of a connected diagram consists of connected diagrams. -/
theorem connectedYProj_coordMap {k : ℕ} {y : SymplecticJacobi.Space H}
    (hy : y ∈ connectedPart H k) :
    DiagramSpace.connectedYProj C k (coordMap coord y) = coordMap coord y := by
  classical
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, D, d, hD, rfl⟩ := hy
    by_cases hY : D.LegsOnVertices
    swap
    · simp [ofFin_eq_zero hY]
    rw [← ofSpace_of, coordMap_ofSpace, strutFree_of, if_pos hY, DiagramSpace.mixAt_apply,
      map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, DiagramSpace.ofSpace_of, DiagramSpace.connectedYProj_of,
      if_pos ⟨hD, hY, Fintype.card_fin k⟩]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul r a _ ha => simp only [map_smul, ha]

omit [Fintype C] in
/-- Connected diagrams without struts are read as connected diagrams. -/
theorem colourMap_connectedYProj_mem (k : ℕ) (x : DiagramSpace ℚ C) :
    colourMap c (DiagramSpace.connectedYProj C k x) ∈ connectedPart H k := by
  classical
  have key : (connectedPart H k).mkQ.comp
      ((colourMap c).comp (DiagramSpace.connectedYProj C k)) = 0 := by
    refine DiagramSpace.hom_ext fun n L _ _ G col => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, DiagramSpace.connectedYProj_of]
    split_ifs with h
    · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← DiagramSpace.ofSpace_cls col G,
        colourMap_ofSpace]
      rw [Diagram.cls_fin, strutFree_of, if_pos h.2.1, ← Diagram.cls_fin]
      exact ofSpace_cls_mem_connectedPart _ h.1 h.2.2
    · simp
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun key x)

end SymplecticJacobi.Space

namespace SymplecticJacobi.Series

open DiagramSpace (connectedYProj signed keepY)

variable {H : Type} [AddCommGroup H] [Module ℚ H] (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin g → H)

/-- The connected part without struts of one internal degree of a series, degree by degree. -/
theorem component_connectedPart_yPart_iDegreePart (k d : ℕ)
    (x : JacobiSeries ℚ (Fin g ⊕ Fin g)) :
    GradedCompletion.component _ d (JacobiSeries.connectedPart ℚ _
        (JacobiSeries.yPart ℚ _ (JacobiSeries.iDegreePart ℚ _ k x))) =
      connectedYProj _ k (GradedCompletion.component _ d x) := by
  rw [JacobiSeries.connectedPart, GradedCompletion.component_mapL, JacobiSeries.yPart,
    GradedCompletion.component_mapL, JacobiSeries.iDegreePart, GradedCompletion.component_mapL]
  rfl

/-- A connected diagram without struts with `k` trivalent vertices has degree at most `2 k`. -/
theorem degreeTrunc_connectedYProj {k N : ℕ} (hN : 2 * k < N)
    (x : DiagramSpace ℚ (Fin g ⊕ Fin g)) :
    DiagramSpace.degreeTrunc ℚ _ N (connectedYProj _ k x) = connectedYProj _ k x := by
  refine LinearMap.congr_fun (f := (DiagramSpace.degreeTrunc ℚ _ N).comp (connectedYProj _ k))
    (g := connectedYProj _ k) (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, DiagramSpace.connectedYProj_of]
  split_ifs with h
  · rw [DiagramSpace.degreeTrunc_of, if_pos]
    have := h.2.1.card_le
    have := h.2.2
    simp only [Fintype.card_fin] at *
    omega
  · exact map_zero _

/-- **The transport is a bijection on connected diagrams** of each internal degree, for vectors
that are a basis. -/
theorem bijOn_chiInverseSPhi (coord : H →ₗ[ℚ] Fin g ⊕ Fin g → ℚ)
    (hc : ∀ i, coord (Sum.elim β α i) = Pi.single i 1)
    (hv : ∀ v, ∑ i, coord v i • Sum.elim β α i = v) (k : ℕ) :
    Set.BijOn (fun d => (Series.chiInverseSPhi ω α β d).component k)
      (LinearMap.range (JacobiSeries.connectedPart ℚ _ ∘ₗ JacobiSeries.yPart ℚ _ ∘ₗ
        JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin g) k) :
          Set (JacobiSeries ℚ (Fin g ⊕ Fin g)))
      (Space.connectedPart H k : Set (SymplecticJacobi.Space H)) := by
  set c := Sum.elim β α with hc'
  set w := Space.transportWeight ω α β with hw
  have htrunc : ∀ x : JacobiSeries ℚ (Fin g ⊕ Fin g),
      JacobiSeries.truncation (JacobiSeries.connectedPart ℚ _
      (JacobiSeries.yPart ℚ _ (JacobiSeries.iDegreePart ℚ _ k x))) (2 * k + 1) =
      connectedYProj _ k (JacobiSeries.truncation x (2 * k + 1)) := fun x => by
    simp only [JacobiSeries.truncation, map_sum, component_connectedPart_yPart_iDegreePart]
  have hmem : ∀ z, Space.chiInverseSPhi ω α β (connectedYProj _ k z) ∈
      Space.connectedPart H k := fun z => by
    rw [Space.chiInverseSPhi_eq_colourMap, DiagramSpace.keepY_connectedYProj,
      ← DiagramSpace.connectedYProj_signed, ← DiagramSpace.connectedYProj_glueExp]
    exact Space.colourMap_connectedYProj_mem _ _ _
  have hval : ∀ x, (Series.chiInverseSPhi ω α β (JacobiSeries.connectedPart ℚ _
      (JacobiSeries.yPart ℚ _ (JacobiSeries.iDegreePart ℚ _ k x)))).component k =
      Space.chiInverseSPhi ω α β (connectedYProj _ k (JacobiSeries.truncation x (2 * k + 1))) :=
    fun x => by
      rw [component_chiInverseSPhi ω α β _ k (Nat.lt_succ_self _), htrunc,
        Space.degreeProj_of_mem k (Space.connectedPart_le_degreePart k (hmem _)), if_pos rfl]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    change (Series.chiInverseSPhi ω α β _).component k ∈ _
    simp only [LinearMap.comp_apply]
    rw [hval]
    exact hmem _
  · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ h
    simp only [LinearMap.comp_apply] at h ⊢
    rw [hval, hval, ← sub_eq_zero, ← map_sub, ← map_sub,
      Space.chiInverseSPhi_eq_colourMap, DiagramSpace.keepY_connectedYProj] at h
    set z := connectedYProj _ k (JacobiSeries.truncation x (2 * k + 1) -
      JacobiSeries.truncation x' (2 * k + 1)) with hz
    have h0 := congrArg (fun y => signed (DiagramSpace.glueExp 0 (-w)
      (Space.coordMap coord y))) h
    simp only [map_zero] at h0
    rw [Space.coordMap_colourMap coord _ hc, hz, ← DiagramSpace.connectedYProj_signed,
      ← DiagramSpace.connectedYProj_glueExp, DiagramSpace.keepY_connectedYProj,
      DiagramSpace.connectedYProj_glueExp, DiagramSpace.glueExp_glueExp, ← hw, add_neg_cancel,
      DiagramSpace.glueExp_zero, DiagramSpace.connectedYProj_signed, DiagramSpace.signed_signed,
      map_sub, sub_eq_zero] at h0
    refine GradedCompletion.ext fun d => ?_
    rw [component_connectedPart_yPart_iDegreePart, component_connectedPart_yPart_iDegreePart]
    rcases lt_or_ge d (2 * k + 1) with hd | hd
    · have := congrArg (DiagramSpace.degreeProj d) h0
      rw [← htrunc, ← htrunc, JacobiSeries.degreeProj_truncation _ hd,
        JacobiSeries.degreeProj_truncation _ hd,
        component_connectedPart_yPart_iDegreePart,
        component_connectedPart_yPart_iDegreePart] at this
      exact this
    · have hz : ∀ y : JacobiSeries ℚ (Fin g ⊕ Fin g),
          connectedYProj _ k (GradedCompletion.component _ d y) = 0 := fun y => by
        rw [← degreeTrunc_connectedYProj (Nat.lt_succ_self (2 * k)),
          ← component_connectedPart_yPart_iDegreePart]
        simp only [DiagramSpace.degreeTrunc, LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun i hi => DiagramSpace.degreeProj_eq_zero
          (by have := Finset.mem_range.mp hi; omega) (GradedCompletion.component_mem d _)
      rw [hz, hz]
  · intro y hy
    set z := signed (DiagramSpace.glueExp 0 (-w) (Space.coordMap coord y)) with hz
    have hp : connectedYProj _ k z = z := by
      rw [hz, ← Space.connectedYProj_coordMap coord hy, ← DiagramSpace.connectedYProj_glueExp,
        DiagramSpace.connectedYProj_signed]
    set x : JacobiSeries ℚ (Fin g ⊕ Fin g) := ∑ j ∈ Finset.range (2 * k + 1),
      GradedCompletion.ofHomogeneous _ j ⟨DiagramSpace.degreeProj j z,
        DiagramSpace.degreeProj_mem j z⟩ with hx
    have hxt : connectedYProj _ k (JacobiSeries.truncation x (2 * k + 1)) = z := by
      have : JacobiSeries.truncation x (2 * k + 1) =
          DiagramSpace.degreeTrunc ℚ _ (2 * k + 1) z := by
        simp only [JacobiSeries.truncation, DiagramSpace.degreeTrunc, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [hx, map_sum, GradedCompletion.component_ofHomogeneous]
        rw [Finset.sum_ite_eq, if_pos hi]
      rw [this, ← hp, degreeTrunc_connectedYProj (Nat.lt_succ_self _),
        DiagramSpace.connectedYProj_idem]
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    change (Series.chiInverseSPhi ω α β _).component k = _
    simp only [LinearMap.comp_apply]
    rw [hval, hxt, Space.chiInverseSPhi_eq_colourMap, ← hp, DiagramSpace.keepY_connectedYProj,
      hp, hz, DiagramSpace.signed_signed, DiagramSpace.glueExp_glueExp, ← hw, neg_add_cancel,
      DiagramSpace.glueExp_zero, Space.colourMap_coordMap coord c hv]

end SymplecticJacobi.Series

end FiniteTypeFoundations

end
