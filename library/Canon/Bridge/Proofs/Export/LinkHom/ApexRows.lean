/-
The rows and columns at the retract of the chain map cut at the apex.
-/
import Canon.Bridge.Proofs.Export.LinkHom.ApexReduction
import Canon.Lemmas.BarNatan.ReducedEntry
import Canon.Lemmas.BarNatan.TriangleEntryValues

/-!
# The chain map cut at the apex on the retract

Where the orthogonal layer comes last, the inclusion of the retract before the chain map cut at
the apex has as entries the signed disks to the states into which the slide includes; where it
comes first, the chain map before the projection of the retract has those from these states.  The
identities between the disks are decided on the models.

## Main results

* `ClarkMorrisonWalker.Triangle.sum_retract_comp_apexMap`;
* `ClarkMorrisonWalker.Triangle.sum_apexMap_comp_retract`.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory BarNatan BarNatan.TangleDiagram

namespace ClarkMorrisonWalker.Triangle

variable (h : Equiv.Perm (Fin 3))

/-- The states around the circle. -/
theorem apex_circle_states :
    apexEdge h false ≠ triangleCircle (heights h) ∧ triangleCircle (heights h) ≠ apexEdge h true ∧
      IsCubeEdge (apexEdge h false) (straightState h) ∧
      IsCubeEdge (straightState h) (apexEdge h true) := by
  revert h
  decide +kernel

/-- The states of the retract are those that are not contracted. -/
theorem isRetractState_iff_not_contracted (v : Fin 3 → Bool) :
    IsRetractState h v ↔
      ¬ (v = apexEdge h false ∨ v = triangleCircle (heights h) ∨ v = apexEdge h true) := by
  revert h v
  decide +kernel

/-- The matching is an involution of the states of the retract that fixes the straight state. -/
theorem slideState_retract (v : Fin 3 → Bool) (hv : IsRetractState h v) :
    IsRetractState h (slideState h v) ∧ slideState h (slideState h v) = v ∧
      (slideState h v = straightState h ↔ v = straightState h) := by
  revert h v
  decide +kernel

set_option synthInstance.maxSize 512 in
/-- Only the straight state has an edge to or from a contracted state beyond the circle. -/
theorem retract_edges (v : Fin 3 → Bool) (hv : IsRetractState h v) :
    (triangleCircle (heights h) (apex h) = false →
      ¬ IsCubeEdge v (triangleCircle (heights h)) ∧
        (IsCubeEdge v (apexEdge h true) → v = straightState h)) ∧
      (triangleCircle (heights h) (apex h) = true →
        ¬ IsCubeEdge (triangleCircle (heights h)) v ∧
          (IsCubeEdge (apexEdge h false) v → v = straightState h)) := by
  revert h v
  decide +kernel

/-- The two signs of the correction, against the sign of the straight state. -/
theorem apex_signs :
    slideState h (straightState h) = straightState h ∧
      apexSign h (straightState h) = (if triangleCircle (heights h) (apex h) then -1 else 1) ∧
      (triangleCircle (heights h) (apex h) = false →
        cubeSign (inferInstance : LinearOrder (Fin 3)) (straightState h) (apexEdge h true) *
          cubeSign inferInstance (triangleCircle (heights h)) (apexEdge h true) = -1) := by
  revert h
  decide +kernel

/-- The identities between the cobordisms at the circle and the straight state of one model, and
the matching with the other. -/
def ApexCheck (Q Q' : CobCube 6 3) : Prop :=
  let b := apexEdge h false
  let c := triangleCircle (heights h)
  let t := apexEdge h true
  let p := straightState h
  0 ∈ ((Cobordism.disks (Q.X p) (Q.X c)).compSearch (Cobordism.disks (Q.X c) (Q.X b))).closed ∧
    0 ∈ ((Cobordism.disks (Q.X t) (Q.X c)).compSearch (Cobordism.disks (Q.X c) (Q.X p))).closed ∧
    (Q.cob p t).compSearch (Cobordism.disks (Q.X t) (Q.X c)) = Cobordism.disks (Q.X p) (Q.X c) ∧
    (Cobordism.disks (Q.X c) (Q.X b)).compSearch (Q.cob b p) =
      Cobordism.disks (Q.X c) (Q.X p) ∧
    (Cobordism.disks (Q.X p) (Q'.X p)).compSearch (Cobordism.disks (Q'.X p) (Q'.X c)) =
      Cobordism.disks (Q.X p) (Q'.X c) ∧
    (Cobordism.disks (Q.X c) (Q.X p)).compSearch (Cobordism.disks (Q.X p) (Q'.X p)) =
      Cobordism.disks (Q.X c) (Q'.X p)

instance (Q Q' : CobCube 6 3) : Decidable (ApexCheck h Q Q') := by
  unfold ApexCheck
  infer_instance

set_option maxRecDepth 100000 in
/-- The models of the two triangles satisfy the identities. -/
theorem apexCheck_triangle :
    ApexCheck h (triCubeL (heights h)) (triCubeR (heights h)) ∧
      ApexCheck h (triCubeR (heights h)) (triCubeL (heights h)) := by
  revert h
  decide +kernel

/-- The identities between morphisms at the circle and the straight state of one side. -/
structure IsApexSide {X Y : (Fin 3 → Bool) → Smoothing 6}
    (e : ∀ s t, Cob3l.of (X s) ⟶ Cob3l.of (X t)) : Prop where
  /-- Disks to the circle followed by the cap are a sphere. -/
  sphere_in : Cob3l.homMk (Cobordism.disks (X (straightState h)) (X (triangleCircle (heights h)))) ≫
    Cob3l.homMk (Cobordism.disks (X (triangleCircle (heights h))) (X (apexEdge h false))) = 0
  /-- The cup followed by disks from the circle is a sphere. -/
  sphere_out : Cob3l.homMk (Cobordism.disks (X (apexEdge h true)) (X (triangleCircle (heights h)))) ≫
    Cob3l.homMk (Cobordism.disks (X (triangleCircle (heights h))) (X (straightState h))) = 0
  /-- A saddle followed by the cup is made of disks. -/
  saddle_cup : e (straightState h) (apexEdge h true) ≫
      Cob3l.homMk (Cobordism.disks (X (apexEdge h true)) (X (triangleCircle (heights h)))) =
    Cob3l.homMk (Cobordism.disks (X (straightState h)) (X (triangleCircle (heights h))))
  /-- The cap followed by a saddle is made of disks. -/
  cap_saddle : Cob3l.homMk (Cobordism.disks (X (triangleCircle (heights h))) (X (apexEdge h false))) ≫
      e (apexEdge h false) (straightState h) =
    Cob3l.homMk (Cobordism.disks (X (triangleCircle (heights h))) (X (straightState h)))
  /-- The matching followed by disks to the circle is made of disks. -/
  ident_disks : Cob3l.homMk (Cobordism.disks (X (straightState h)) (Y (straightState h))) ≫
      Cob3l.homMk (Cobordism.disks (Y (straightState h)) (Y (triangleCircle (heights h)))) =
    Cob3l.homMk (Cobordism.disks (X (straightState h)) (Y (triangleCircle (heights h))))
  /-- Disks from the circle followed by the matching are made of disks. -/
  disks_ident : Cob3l.homMk (Cobordism.disks (X (triangleCircle (heights h))) (X (straightState h))) ≫
      Cob3l.homMk (Cobordism.disks (X (straightState h)) (Y (straightState h))) =
    Cob3l.homMk (Cobordism.disks (X (triangleCircle (heights h))) (Y (straightState h)))

/-- A composite that corresponds to one with a sphere is zero. -/
theorem comp_eq_zero {T : TangleDiagram 6} {V : T.State → Smoothing 6} (hV : T.IsModel V)
    {s u t : T.State}
    (h0 : 0 ∈ ((Cobordism.disks (V (T.overState s)) (V (T.overState u))).compSearch
      (Cobordism.disks (V (T.overState u)) (V (T.overState t)))).closed) :
    Cob3l.homMk (Cobordism.disks (T.smoothing s) (T.smoothing u)) ≫
      Cob3l.homMk (Cobordism.disks (T.smoothing u) (T.smoothing t)) = 0 := by
  rw [← cancel_mono (hV.vertexIso t).hom, Category.assoc, hV.vertexIso_disks hV,
    ← Category.assoc, hV.vertexIso_disks hV, Category.assoc, Cob3l.homMk_comp,
    Cobordism.comp_eq_compSearch, Cob3l.homMk_eq_zero_of_sphere _ h0, Limits.comp_zero,
    Limits.zero_comp]

/-- The two sides satisfy the identities. -/
theorem isApexSide :
    IsApexSide h (Y := (TangleDiagram.triangle' h).smoothing)
        (TangleDiagram.triangle h).cubeEdgeMap ∧
      IsApexSide h (Y := (TangleDiagram.triangle h).smoothing)
        (TangleDiagram.triangle' h).cubeEdgeMap := by
  obtain ⟨-, -, hbp, hpt⟩ := apex_circle_states h
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b4, b5, b6⟩ := apexCheck_triangle h
  have hL := triangle_isModel h
  have hR := triangle'_isModel h
  refine ⟨⟨comp_eq_zero hL a1, comp_eq_zero hL a2,
      TriangleEntryValues.comp_eq_disks hL hL hL ?_ (hL.vertexIso_disks hL _ _) a3,
      TriangleEntryValues.comp_eq_disks hL hL hL (hL.vertexIso_disks hL _ _) ?_ a4,
      TriangleEntryValues.comp_eq_disks hL hR hR (hL.vertexIso_disks hR _ _)
        (hR.vertexIso_disks hR _ _) a5,
      TriangleEntryValues.comp_eq_disks hL hL hR (hL.vertexIso_disks hL _ _)
        (hL.vertexIso_disks hR _ _) a6⟩,
    ⟨comp_eq_zero hR b1, comp_eq_zero hR b2,
      TriangleEntryValues.comp_eq_disks hR hR hR ?_ (hR.vertexIso_disks hR _ _) b3,
      TriangleEntryValues.comp_eq_disks hR hR hR (hR.vertexIso_disks hR _ _) ?_ b4,
      TriangleEntryValues.comp_eq_disks hR hL hL (hR.vertexIso_disks hL _ _)
        (hL.vertexIso_disks hL _ _) b5,
      TriangleEntryValues.comp_eq_disks hR hR hL (hR.vertexIso_disks hR _ _)
        (hR.vertexIso_disks hL _ _) b6⟩⟩
  · rw [hL.vertexIso_naturality]
    exact congrArg (fun C => _ ≫ Cob3l.homMk C) (triModelL_cob_eq _ _ (isCubeEdge_beq _ _ _ hpt))
  · rw [hL.vertexIso_naturality]
    exact congrArg (fun C => _ ≫ Cob3l.homMk C) (triModelL_cob_eq _ _ (isCubeEdge_beq _ _ _ hbp))
  · rw [hR.vertexIso_naturality]
    exact congrArg (fun C => _ ≫ Cob3l.homMk C) (triModelR_cob_eq _ _ (isCubeEdge_beq _ _ _ hpt))
  · rw [hR.vertexIso_naturality]
    exact congrArg (fun C => _ ≫ Cob3l.homMk C) (triModelR_cob_eq _ _ (isCubeEdge_beq _ _ _ hbp))

variable {h} {X Y : (Fin 3 → Bool) → Smoothing 6}
  {e : ∀ s t, Cob3l.of (X s) ⟶ Cob3l.of (X t)} {e' : ∀ s t, Cob3l.of (Y s) ⟶ Cob3l.of (Y t)}

/-- The matching of the states that are not contracted. -/
noncomputable abbrev matching (h : Equiv.Perm (Fin 3)) (X Y : (Fin 3 → Bool) → Smoothing 6) :
    cubeSum X ⟶ cubeSum Y :=
  circleIdent X Y (apexEdge h false) (triangleCircle (heights h)) (apexEdge h true) (slideState h)
    (apexSign h)

theorem matching_eq_zero {s t : Fin 3 → Bool}
    (hst : ¬ (IsRetractState h s ∧ t = slideState h s)) : matching h X Y s t = 0 :=
  if_neg fun e => hst ⟨(isRetractState_iff_not_contracted h s).2 e.1, e.2⟩

theorem matching_self {s : Fin 3 → Bool} (hs : IsRetractState h s) :
    matching h X Y s (slideState h s) =
      apexSign h s • Cob3l.homMk (Cobordism.disks (X s) (Y (slideState h s))) :=
  if_pos ⟨(isRetractState_iff_not_contracted h s).1 hs, rfl⟩

/-- The homotopy of the circle. -/
noncomputable abbrev contraction (h : Equiv.Perm (Fin 3)) (X : (Fin 3 → Bool) → Smoothing 6) :
    cubeSum X ⟶ cubeSum X :=
  circleHomotopy X inferInstance (apexEdge h false) (triangleCircle (heights h)) (apexEdge h true)

/-- The row of a state of the retract: the matching before the other inclusion. -/
theorem matching_comp_sub_apply {s : Fin 3 → Bool} (hs : IsRetractState h s)
    (M : cubeSum Y ⟶ cubeSum Y) (t : Fin 3 → Bool) :
    (matching h X Y ≫ M) s t =
      apexSign h s • (Cob3l.homMk (Cobordism.disks (X s) (Y (slideState h s))) ≫
        M (slideState h s) t) := by
  rw [Mat_.comp_apply, Finset.sum_eq_single (slideState h s) (fun v _ hv => by
    rw [matching_eq_zero fun e => hv e.2, Limits.zero_comp])
    fun e => absurd (Finset.mem_univ _) e, matching_self hs, Preadditive.zsmul_comp]

/-- The inclusion of the retract before a reduced map, generally. -/
theorem sum_retract_comp_reduced (hX : IsApexSide h (Y := Y) e) (hY : IsApexSide h (Y := X) e')
    (ha : triangleCircle (heights h) (apex h) = false)
    {s : Fin 3 → Bool} (hs : IsRetractState h s) (t : Fin 3 → Bool) :
    ∑ u, (cubeDelta (fun u => Cob3l.of (X u)) s u +
        if s = straightState h ∧ u = triangleCircle (heights h) then
          Cob3l.homMk (Cobordism.disks (X s) (X u)) else 0) ≫
        reducedHom (cubeDiff e inferInstance) (contraction h X) (cubeDiff e' inferInstance)
          (contraction h Y) (matching h X Y) u t =
      if t = slideState h s ∨ (s = straightState h ∧ t = triangleCircle (heights h)) then
        apexSign h s • Cob3l.homMk (Cobordism.disks (X s) (Y t)) else 0 := by
  obtain ⟨hbc, hct, -, hpt⟩ := apex_circle_states h
  have hall := isRetractState_iff_not_contracted h
  have hsc := (hall s).1 hs
  obtain ⟨hτ, -, hτp⟩ := slideState_retract h s hs
  obtain ⟨hτs, hε, hsign⟩ := apex_signs h
  rw [if_neg (by rw [ha]; exact Bool.false_ne_true)] at hε
  have row : reducedHom (cubeDiff e inferInstance) (contraction h X) (cubeDiff e' inferInstance)
      (contraction h Y) (matching h X Y) s t =
      (matching h X Y ≫ (𝟙 _ - cubeDiff e' inferInstance ≫ contraction h Y)) s t := by
    unfold reducedHom
    rw [contraction, circleHomotopy_eq_capCupMat X, sub_capCupMat_comp_apply _ _ hct,
      if_neg fun e => hsc (.inr (.inl e)), if_neg fun e => hsc (.inr (.inr e)), sub_zero]
  rw [Finset.sum_eq_single s]
  rotate_left
  · intro u _ hu
    rw [cubeDelta_of_ne _ (Ne.symm hu), zero_add]
    split_ifs with hp
    · obtain ⟨rfl, rfl⟩ := hp
      unfold reducedHom
      rw [contraction, circleHomotopy_eq_capCupMat X, sub_capCupMat_comp_apply _ _ hct, if_pos rfl,
        Mat_.comp_apply, Finset.sum_eq_zero fun v _ => by
          rw [matching_eq_zero fun e => (hall _).1 e.1 (.inr (.inl rfl)), Limits.zero_comp],
        zero_sub, Preadditive.zsmul_comp, Preadditive.comp_neg, Preadditive.comp_zsmul,
        ← Category.assoc, hX.sphere_in, Limits.zero_comp, smul_zero, neg_zero]
    · exact Limits.zero_comp
  · exact fun e => absurd (Finset.mem_univ _) e
  rw [cubeDelta_self, if_neg fun e => hsc (.inr (.inl e.2)), add_zero, Category.id_comp, row,
    matching_comp_sub_apply hs, Mat_.sub_apply', contraction, circleHomotopy_eq_capCupMat,
    comp_capCupMat_apply _ hbc]
  by_cases htτ : t = slideState h s
  · subst htτ
    rw [if_neg fun e => (hall _).1 hτ (.inl e), if_neg fun e => (hall _).1 hτ (.inr (.inl e)),
      sub_zero, if_pos (Or.inl rfl), Mat_.id_apply_self]
    exact congrArg _ (Category.comp_id _)
  rw [Mat_.id_apply_of_ne _ _ _ (Ne.symm htτ), zero_sub]
  obtain ⟨hnc, htop⟩ := (retract_edges h _ hτ).1 ha
  by_cases hslide : t = slideState h s ∨ (s = straightState h ∧ t = triangleCircle (heights h))
  · obtain ⟨rfl, rfl⟩ := hslide.resolve_left htτ
    rw [if_pos hslide, if_neg hbc.symm, if_pos rfl, hε, hτs, cubeDiff, cubeEdge_eq _ _ hpt,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hY.saddle_cup, hsign ha,
      neg_one_zsmul, neg_neg, hX.ident_disks]
  rw [if_neg hslide]
  refine (congrArg (apexSign h s • ·) ?_).trans (smul_zero _)
  refine (congrArg (_ ≫ ·) ?_).trans Limits.comp_zero
  by_cases htb : t = apexEdge h false
  · rw [if_pos htb, cubeDiff, cubeEdge_eq_zero _ _ hnc, Limits.zero_comp, neg_zero]
  rw [if_neg htb]
  by_cases htc : t = triangleCircle (heights h)
  · rw [if_pos htc, cubeDiff, cubeEdge_eq_zero _ _ fun e => hslide
      (Or.inr ⟨hτp.1 (htop e), htc⟩), Limits.zero_comp, neg_zero]
  · rw [if_neg htc, neg_zero]

/-- A reduced map before the projection of the retract, generally; the result does not depend on
the coefficient of the correction. -/
theorem sum_reduced_comp_retract (hX : IsApexSide h (Y := Y) e) (hY : IsApexSide h (Y := X) e')
    (ha : triangleCircle (heights h) (apex h) = true) (z : ℤ)
    (s : Fin 3 → Bool) {t : Fin 3 → Bool} (ht : IsRetractState h t) :
    ∑ u, reducedHom (cubeDiff e inferInstance) (contraction h X) (cubeDiff e' inferInstance)
          (contraction h Y) (matching h X Y) s u ≫
        (cubeDelta (fun u => Cob3l.of (Y u)) u t +
          if u = triangleCircle (heights h) ∧ t = straightState h then
            z • Cob3l.homMk (Cobordism.disks (Y u) (Y t)) else 0) =
      if IsRetractState h s ∧ t = slideState h s then
        apexSign h s • Cob3l.homMk (Cobordism.disks (X s) (Y t))
      else if s = triangleCircle (heights h) ∧ t = straightState h then
        (cubeSign inferInstance (apexEdge h false) (triangleCircle (heights h)) *
            cubeSign inferInstance (apexEdge h false) (straightState h)) •
          Cob3l.homMk (Cobordism.disks (X s) (Y t))
      else 0 := by
  obtain ⟨hbc, hct, hbp, -⟩ := apex_circle_states h
  have hall := isRetractState_iff_not_contracted h
  have htc := (hall t).1 ht
  obtain ⟨hτ, hττ, hτp⟩ := slideState_retract h t ht
  obtain ⟨hτs, hε, -⟩ := apex_signs h
  rw [if_pos ha] at hε
  have uniq : ∀ a, IsRetractState h a → slideState h a = t → a = slideState h t := fun a har e => by
    rw [← e, (slideState_retract h a har).2.1]
  -- the column of the matching
  have col : ∀ (M : cubeSum X ⟶ cubeSum X), (M ≫ matching h X Y) s t =
      apexSign h (slideState h t) • (M s (slideState h t) ≫
        Cob3l.homMk (Cobordism.disks (X (slideState h t)) (Y t))) := fun M => by
    rw [Mat_.comp_apply, Finset.sum_eq_single (slideState h t) (fun v _ hv => by
      rw [matching_eq_zero fun e => hv (uniq v e.1 e.2.symm), Limits.comp_zero])
      fun e => absurd (Finset.mem_univ _) e]
    generalize hg : matching h X Y (slideState h t) t = g
    have := matching_self (X := X) (Y := Y) hτ
    rw [hττ] at this
    rw [← hg, this, Preadditive.comp_zsmul]
  have colt : reducedHom (cubeDiff e inferInstance) (contraction h X) (cubeDiff e' inferInstance)
      (contraction h Y) (matching h X Y) s t =
      ((𝟙 _ - contraction h X ≫ cubeDiff e inferInstance) ≫ matching h X Y) s t := by
    unfold reducedHom
    rw [← Category.assoc, contraction, contraction, circleHomotopy_eq_capCupMat Y,
      comp_sub_capCupMat_apply _ _ hbc, if_neg fun e => htc (.inl e),
      if_neg fun e => htc (.inr (.inl e)), sub_zero]
  rw [Finset.sum_eq_single t]
  rotate_left
  · intro u _ hu
    rw [cubeDelta_of_ne _ hu, zero_add]
    split_ifs with hp
    · obtain ⟨rfl, rfl⟩ := hp
      unfold reducedHom
      rw [← Category.assoc, contraction, contraction, circleHomotopy_eq_capCupMat Y,
        comp_sub_capCupMat_apply _ _ hbc, if_neg hbc.symm, if_pos rfl, Mat_.comp_apply,
        Finset.sum_eq_zero fun v _ => by
          rw [matching_eq_zero (s := v) (t := triangleCircle (heights h)) fun e =>
            (hall (triangleCircle (heights h))).1
              (by rw [e.2]; exact (slideState_retract h v e.1).1) (.inr (.inl rfl)),
            Limits.comp_zero],
        zero_sub, Preadditive.comp_zsmul, Preadditive.comp_zsmul, Preadditive.neg_comp,
        Preadditive.zsmul_comp, Category.assoc, hY.sphere_out, Limits.comp_zero, smul_zero,
        neg_zero, smul_zero]
    · exact Limits.comp_zero
  · exact fun e => absurd (Finset.mem_univ _) e
  rw [cubeDelta_self, if_neg fun e => htc (.inr (.inl e.1)), add_zero, Category.comp_id, colt, col,
    Mat_.sub_apply', contraction, circleHomotopy_eq_capCupMat, capCupMat_comp_apply _ hct]
  by_cases hsτ : s = slideState h t
  · subst hsτ
    rw [if_neg fun e => (hall _).1 hτ (.inr (.inl e)), if_neg fun e => (hall _).1 hτ (.inr (.inr e)),
      sub_zero, if_pos ⟨hτ, hττ.symm⟩, Mat_.id_apply_self]
    exact congrArg _ (Category.id_comp _)
  rw [Mat_.id_apply_of_ne _ _ _ hsτ, zero_sub,
    if_neg (show ¬ (IsRetractState h s ∧ t = slideState h s) from
      fun e => hsτ (uniq s e.1 e.2.symm))]
  obtain ⟨hnc, hbot⟩ := (retract_edges h _ hτ).2 ha
  by_cases hsc : s = triangleCircle (heights h) ∧ t = straightState h
  · obtain ⟨rfl, rfl⟩ := hsc
    rw [if_pos (show triangleCircle (heights h) = triangleCircle (heights h) ∧
        straightState h = straightState h from ⟨rfl, rfl⟩), hτs, hε,
      if_pos (show triangleCircle (heights h) = triangleCircle (heights h) from rfl), cubeDiff, cubeEdge_eq _ _ hbp,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hX.cap_saddle,
      Preadditive.neg_comp, Preadditive.zsmul_comp, hX.disks_ident, neg_one_zsmul, neg_neg]
  rw [if_neg hsc]
  refine (congrArg (apexSign h _ • ·) ?_).trans (smul_zero _)
  refine (congrArg (· ≫ _) ?_).trans Limits.zero_comp
  by_cases hsC : s = triangleCircle (heights h)
  · rw [if_pos hsC, cubeDiff, cubeEdge_eq_zero _ _ fun e => hsc
      ⟨hsC, hττ ▸ ((slideState_retract h _ hτ).2.2.2 (hbot e))⟩, Limits.comp_zero, neg_zero]
  rw [if_neg hsC]
  by_cases hst : s = apexEdge h true
  · rw [if_pos hst, cubeDiff, cubeEdge_eq_zero _ _ hnc, Limits.comp_zero, neg_zero]
  · rw [if_neg hst, neg_zero]

variable (h)

/-- **The inclusion of the retract before the chain map cut at the apex.** -/
theorem sum_retract_comp_apexMap (ha : triangleCircle (heights h) (apex h) = false)
    {s : Fin 3 → Bool} (hs : IsRetractState h s) (t : Fin 3 → Bool) :
    ∑ u : Fin 3 → Bool,
        (cubeDelta (fun u => Cob3l.of ((TangleDiagram.triangle h).smoothing u)) s u +
          if s = straightState h ∧ u = triangleCircle (heights h) then
            Cob3l.homMk (Cobordism.disks ((TangleDiagram.triangle h).smoothing s)
              ((TangleDiagram.triangle h).smoothing u))
          else 0) ≫ apexMap h u t =
      if t = slideState h s ∨ (s = straightState h ∧ t = triangleCircle (heights h)) then
        apexSign h s • Cob3l.homMk (Cobordism.disks ((TangleDiagram.triangle h).smoothing s)
          ((TangleDiagram.triangle' h).smoothing t))
      else 0 :=
  sum_retract_comp_reduced (isApexSide h).1 (isApexSide h).2 ha hs t

/-- **The chain map cut at the apex before the projection of the retract.** -/
theorem sum_apexMap_comp_retract (ha : triangleCircle (heights h) (apex h) = true) (z : ℤ)
    (s : Fin 3 → Bool) {t : Fin 3 → Bool} (ht : IsRetractState h t) :
    ∑ u : Fin 3 → Bool, apexMap h s u ≫
        (cubeDelta (fun u => Cob3l.of ((TangleDiagram.triangle' h).smoothing u)) u t +
          if u = triangleCircle (heights h) ∧ t = straightState h then
            z • Cob3l.homMk (Cobordism.disks ((TangleDiagram.triangle' h).smoothing u)
              ((TangleDiagram.triangle' h).smoothing t))
          else 0) =
      if IsRetractState h s ∧ t = slideState h s then
        apexSign h s • Cob3l.homMk (Cobordism.disks ((TangleDiagram.triangle h).smoothing s)
          ((TangleDiagram.triangle' h).smoothing t))
      else if s = triangleCircle (heights h) ∧ t = straightState h then
        (cubeSign inferInstance (apexEdge h false) (triangleCircle (heights h)) *
            cubeSign inferInstance (apexEdge h false) (straightState h)) •
          Cob3l.homMk (Cobordism.disks ((TangleDiagram.triangle h).smoothing s)
            ((TangleDiagram.triangle' h).smoothing t))
      else 0 :=
  sum_reduced_comp_retract (isApexSide h).1 (isApexSide h).2 ha z s ht

end ClarkMorrisonWalker.Triangle
