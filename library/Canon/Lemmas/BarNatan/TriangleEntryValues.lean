/-
The chain maps of the third Reidemeister move on the smoothings that are not contracted.
-/
import Canon.BarNatan.ReidemeisterEntry
import Canon.Lemmas.BarNatan.CubeReorder
import Canon.Lemmas.BarNatan.ReducedEntry
import Canon.Lemmas.BarNatan.ReidemeisterThreeReduction
import Canon.Lemmas.BarNatan.TriangleConeIdent

/-!
# The chain maps of the third Reidemeister move on the smoothings that are not contracted

Each of the two triangles retracts onto its five smoothings that are not contracted, by the
inclusion `1 - d h` and the projection `1 - h d`.  The chain map `(1 - h d) ι (1 - d' h')` carries
the one inclusion to `ι` followed by the other, and the other projection to the projection
followed by `ι`.  These composites are evaluated: besides product cobordisms and the
identification they have at most one entry, a disk cobordism between the smoothing with the
circle and the one opposite to it in its face of the cube, in the configuration in which the apex
crossing has the smoothing `0` in the state with the circle for the inclusions, and in which it
has the smoothing `1` there for the projections.

## Main results

* `BarNatan.sum_retract_comp_triangleEntry`, `BarNatan.sum_triangleEntry_comp_retract`: the
  inclusion before and the projection after the chain map of the third move.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- The state opposite to the state with the circle in the face of the cube in which the apex
crossing is smoothed as there. -/
def triangleOpposite (o : Fin 3 → Bool) : Fin 3 → Bool :=
  fun c => if c = triangleApex o then triangleCircle o c else !triangleCircle o c

/-- The sign of the term that the projection of a triangle has at the state opposite to the
circle. -/
def triangleOppositeSign (o : Fin 3 → Bool) : ℤ :=
  if o 0 = o 1 then -1 else 1

/-- The state is one of the three that the homotopy of the circle of a triangle contracts. -/
abbrev IsContractedState (o : Fin 3 → Bool) (s : Fin 3 → Bool) : Prop :=
  s = triangleEdge o false ∨ s = triangleCircle o ∨ s = triangleEdge o true

namespace TriangleEntryValues

variable (o : Fin 3 → Bool)

/-- The over strands of three strands at three heights: one strand is above or below both others. -/
theorem oddOver_cases (h : Equiv.Perm (Fin 3)) :
    (triangle h).oddOver (0 : Fin 3) = (triangle h).oddOver (1 : Fin 3) ∨
      (triangle h).oddOver (1 : Fin 3) = (triangle h).oddOver (2 : Fin 3) := by
  revert h
  decide +kernel

/-- The face of the cube with the circle, and the state opposite to the circle in it. -/
theorem face (hv : o 0 = o 1 ∨ o 1 = o 2) :
    triangleEdge o false ≠ triangleCircle o ∧ triangleCircle o ≠ triangleEdge o true ∧
      triangleEdge o false ≠ triangleEdge o true ∧
      IsCubeEdge (triangleEdge o false) (triangleCircle o) ∧
      IsCubeEdge (triangleCircle o) (triangleEdge o true) ∧
      IsCubeEdge (triangleEdge o false) (triangleOpposite o) ∧
      IsCubeEdge (triangleOpposite o) (triangleEdge o true) ∧
      ¬ IsContractedState o (triangleOpposite o) := by
  revert o
  decide +kernel

/-- The identification of the retained states is an involution that keeps the signs and fixes the
state opposite to the circle. -/
theorem ident_retained (hv : o 0 = o 1 ∨ o 1 = o 2) (a : Fin 3 → Bool)
    (ha : ¬ IsContractedState o a) :
    ¬ IsContractedState o (triangleIdent o a) ∧ triangleIdent o (triangleIdent o a) = a ∧
      triangleSign o (triangleIdent o a) = triangleSign o a ∧
      (triangleIdent o a = triangleOpposite o ↔ a = triangleOpposite o) := by
  revert o a
  decide +kernel

/-- The identification fixes the state opposite to the circle. -/
theorem ident_opposite (hv : o 0 = o 1 ∨ o 1 = o 2) :
    triangleIdent o (triangleOpposite o) = triangleOpposite o := by
  revert o
  decide +kernel

/-- If the apex crossing has the smoothing `0` in the state with the circle, the only retained
state with an edge into the contracted ones above `bot` is the state opposite to the circle. -/
theorem into_circle (hv : o 0 = o 1 ∨ o 1 = o 2) (ha : triangleCircle o (triangleApex o) = false) :
    triangleSign o (triangleOpposite o) = 1 ∧
      cubeSign (inferInstance : LinearOrder (Fin 3)) (triangleOpposite o) (triangleEdge o true) *
        cubeSign inferInstance (triangleCircle o) (triangleEdge o true) = -1 ∧
      ∀ s, ¬ IsContractedState o s → ¬ IsCubeEdge s (triangleCircle o) ∧
        (IsCubeEdge s (triangleEdge o true) → s = triangleOpposite o) := by
  revert o
  decide +kernel

/-- If the apex crossing has the smoothing `1` in the state with the circle, the only retained
state with an edge out of the contracted ones below `top` is the state opposite to the circle. -/
theorem out_of_circle (hv : o 0 = o 1 ∨ o 1 = o 2) (ha : triangleCircle o (triangleApex o) = true) :
    triangleSign o (triangleOpposite o) = -1 ∧
      cubeSign (inferInstance : LinearOrder (Fin 3)) (triangleEdge o false) (triangleCircle o) *
        cubeSign inferInstance (triangleEdge o false) (triangleOpposite o) =
          -triangleOppositeSign o ∧
      ∀ t, ¬ IsContractedState o t → ¬ IsCubeEdge (triangleCircle o) t ∧
        (IsCubeEdge (triangleEdge o false) t → t = triangleOpposite o) := by
  revert o
  decide +kernel

/-- The identities between the cobordisms about the circle of one model of a triangle and the
state opposite to it, and the identification with another model. -/
def OppositeCheck (Q Q' : CobCube 6 3) : Prop :=
  let b := triangleEdge o false
  let c := triangleCircle o
  let t := triangleEdge o true
  let p := triangleOpposite o
  0 ∈ ((Cobordism.disks (Q.X t) (Q.X c)).compSearch (Cobordism.disks (Q.X c) (Q.X b))).closed ∧
    (Q.cob p t).compSearch (Cobordism.disks (Q.X t) (Q.X c)) = Cobordism.disks (Q.X p) (Q.X c) ∧
    (Cobordism.disks (Q.X c) (Q.X b)).compSearch (Q.cob b p) =
      Cobordism.disks (Q.X c) (Q.X p) ∧
    (Cobordism.disks (Q.X p) (Q'.X p)).compSearch (Cobordism.disks (Q'.X p) (Q'.X c)) =
      Cobordism.disks (Q.X p) (Q'.X c) ∧
    (Cobordism.disks (Q.X c) (Q.X p)).compSearch (Cobordism.disks (Q.X p) (Q'.X p)) =
      Cobordism.disks (Q.X c) (Q'.X p)

/-- The identities hold for cubes with one circle. -/
theorem oppositeCheck_of_hasCircle {Q Q' : CobCube 6 3} {x y x' y' : Fin 6}
    (hQ : Q.HasCircle (triangleEdge o false) (triangleCircle o) (triangleEdge o true) x y)
    (hQ' : Q'.HasCircle (triangleEdge o false) (triangleCircle o) (triangleEdge o true) x' y')
    (hbp : IsCubeEdge (triangleEdge o false) (triangleOpposite o))
    (hpt : IsCubeEdge (triangleOpposite o) (triangleEdge o true))
    (hne : triangleOpposite o ≠ triangleCircle o)
    (h : ∀ q, (Q.X (triangleOpposite o)).pair q = (Q'.X (triangleOpposite o)).pair q) :
    OppositeCheck o Q Q' := by
  have := hQ.isEmpty _ hne
  have := hQ'.isEmpty _ hne
  exact ⟨hQ.sideCheck.2.2.2.2.1, hQ.edge_comp_cup hne hpt, hQ.cap_comp_edge hne hbp,
    hQ'.comp_disks_into hne h hpt, hQ.disks_out_comp hne (fun q => (h q).symm) hbp⟩

/-- The models of the two triangles satisfy the identities. -/
theorem oppositeCheck_triangle (hv : o 0 = o 1 ∨ o 1 = o 2) :
    OppositeCheck o (triCubeL o) (triCubeR o) ∧ OppositeCheck o (triCubeR o) (triCubeL o) := by
  obtain ⟨-, -, -, hb, ht, hbp, hpt, hp⟩ := face o hv
  obtain ⟨_, _, hL⟩ := triCubeL_hasCircle o hb ht
  obtain ⟨_, _, hR⟩ := triCubeR_hasCircle o hb ht
  have hne : triangleOpposite o ≠ triangleCircle o := fun h => hp (Or.inr (Or.inl h))
  have h := (triangleIdent_spec o hv _ hp).2.2.2.2
  rw [ident_opposite o hv] at h
  exact ⟨oppositeCheck_of_hasCircle o hL hR hbp hpt hne h,
    oppositeCheck_of_hasCircle o hR hL hbp hpt hne fun q => (h q).symm⟩

/-- The identities between morphisms that the two inclusions and the two projections need. -/
structure IsSide (X : (Fin 3 → Bool) → Smoothing 6)
    (e : ∀ s t, Cob3l.of (X s) ⟶ Cob3l.of (X t)) (Y : (Fin 3 → Bool) → Smoothing 6) : Prop where
  /-- The over strands are those of three strands at three heights. -/
  valid : o 0 = o 1 ∨ o 1 = o 2
  /-- The cup followed by the cap is a sphere. -/
  sphere : Cob3l.homMk (Cobordism.disks (X (triangleEdge o true)) (X (triangleCircle o))) ≫
    Cob3l.homMk (Cobordism.disks (X (triangleCircle o)) (X (triangleEdge o false))) = 0
  /-- A saddle followed by the cup is made of disks. -/
  saddle_cup : e (triangleOpposite o) (triangleEdge o true) ≫
      Cob3l.homMk (Cobordism.disks (X (triangleEdge o true)) (X (triangleCircle o))) =
    Cob3l.homMk (Cobordism.disks (X (triangleOpposite o)) (X (triangleCircle o)))
  /-- The cap followed by a saddle is made of disks. -/
  cap_saddle : Cob3l.homMk (Cobordism.disks (X (triangleCircle o)) (X (triangleEdge o false))) ≫
      e (triangleEdge o false) (triangleOpposite o) =
    Cob3l.homMk (Cobordism.disks (X (triangleCircle o)) (X (triangleOpposite o)))
  /-- The identification followed by disks to the circle is made of disks. -/
  ident_disks : Cob3l.homMk (Cobordism.disks (X (triangleOpposite o)) (Y (triangleOpposite o))) ≫
      Cob3l.homMk (Cobordism.disks (Y (triangleOpposite o)) (Y (triangleCircle o))) =
    Cob3l.homMk (Cobordism.disks (X (triangleOpposite o)) (Y (triangleCircle o)))
  /-- Disks from the circle followed by the identification are made of disks. -/
  disks_ident : Cob3l.homMk (Cobordism.disks (X (triangleCircle o)) (X (triangleOpposite o))) ≫
      Cob3l.homMk (Cobordism.disks (X (triangleOpposite o)) (Y (triangleOpposite o))) =
    Cob3l.homMk (Cobordism.disks (X (triangleCircle o)) (Y (triangleOpposite o)))

/-- Composites that correspond to composites between models of smoothings. -/
theorem comp_eq_disks {T T' T'' : TangleDiagram 6} {V : T.State → Smoothing 6}
    {V' : T'.State → Smoothing 6} {V'' : T''.State → Smoothing 6} (hV : T.IsModel V)
    (hV' : T'.IsModel V') (hV'' : T''.IsModel V'') {s : T.State} {u : T'.State} {t : T''.State}
    {f : Cob3l.of (T.smoothing s) ⟶ Cob3l.of (T'.smoothing u)}
    {g : Cob3l.of (T'.smoothing u) ⟶ Cob3l.of (T''.smoothing t)}
    {C : Cobordism (V (T.overState s)) (V' (T'.overState u))}
    {C' : Cobordism (V' (T'.overState u)) (V'' (T''.overState t))}
    (hf : f ≫ (hV'.vertexIso u).hom = (hV.vertexIso s).hom ≫ Cob3l.homMk C)
    (hg : g ≫ (hV''.vertexIso t).hom = (hV'.vertexIso u).hom ≫ Cob3l.homMk C')
    (h : C.compSearch C' = Cobordism.disks _ _) :
    f ≫ g = Cob3l.homMk (Cobordism.disks (T.smoothing s) (T''.smoothing t)) := by
  rw [← cancel_mono (hV''.vertexIso t).hom, Category.assoc, hg, ← Category.assoc, hf,
    Category.assoc, Cob3l.homMk_comp, Cobordism.comp_eq_compSearch, h, hV.vertexIso_disks hV'']

/-- A cube of models with the checked identities gives a side. -/
theorem isSide_of_isModel {T T' : TangleDiagram 6} {V : T.State → Smoothing 6}
    {V' : T'.State → Smoothing 6} (hV : T.IsModel V) (hV' : T'.IsModel V')
    {b c t p : T.State} {c' p' : T'.State}
    {A : Cobordism (V (T.overState p)) (V (T.overState t))}
    {B : Cobordism (V (T.overState b)) (V (T.overState p))}
    (hA : hV.cob (T.overState p) (T.overState t) = A)
    (hB : hV.cob (T.overState b) (T.overState p) = B)
    (h0 : 0 ∈ ((Cobordism.disks (V (T.overState t)) (V (T.overState c))).compSearch
      (Cobordism.disks (V (T.overState c)) (V (T.overState b)))).closed)
    (h1 : A.compSearch (Cobordism.disks _ (V (T.overState c))) = Cobordism.disks _ _)
    (h2 : (Cobordism.disks (V (T.overState c)) _).compSearch B = Cobordism.disks _ _)
    (h3 : (Cobordism.disks (V (T.overState p)) (V' (T'.overState p'))).compSearch
      (Cobordism.disks _ (V' (T'.overState c'))) = Cobordism.disks _ _)
    (h4 : (Cobordism.disks (V (T.overState c)) (V (T.overState p))).compSearch
      (Cobordism.disks _ (V' (T'.overState p'))) = Cobordism.disks _ _) :
    (Cob3l.homMk (Cobordism.disks (T.smoothing t) (T.smoothing c)) ≫
        Cob3l.homMk (Cobordism.disks (T.smoothing c) (T.smoothing b)) = 0) ∧
      (T.cubeEdgeMap p t ≫ Cob3l.homMk (Cobordism.disks (T.smoothing t) (T.smoothing c)) =
        Cob3l.homMk (Cobordism.disks (T.smoothing p) (T.smoothing c))) ∧
      (Cob3l.homMk (Cobordism.disks (T.smoothing c) (T.smoothing b)) ≫ T.cubeEdgeMap b p =
        Cob3l.homMk (Cobordism.disks (T.smoothing c) (T.smoothing p))) ∧
      (Cob3l.homMk (Cobordism.disks (T.smoothing p) (T'.smoothing p')) ≫
          Cob3l.homMk (Cobordism.disks (T'.smoothing p') (T'.smoothing c')) =
        Cob3l.homMk (Cobordism.disks (T.smoothing p) (T'.smoothing c'))) ∧
      Cob3l.homMk (Cobordism.disks (T.smoothing c) (T.smoothing p)) ≫
          Cob3l.homMk (Cobordism.disks (T.smoothing p) (T'.smoothing p')) =
        Cob3l.homMk (Cobordism.disks (T.smoothing c) (T'.smoothing p')) := by
  refine ⟨?_, comp_eq_disks hV hV hV ?_ (hV.vertexIso_disks hV t c) h1,
    comp_eq_disks hV hV hV (hV.vertexIso_disks hV c b) ?_ h2,
    comp_eq_disks hV hV' hV' (hV.vertexIso_disks hV' p p') (hV'.vertexIso_disks hV' p' c') h3,
    comp_eq_disks hV hV hV' (hV.vertexIso_disks hV c p) (hV.vertexIso_disks hV' p p') h4⟩
  · rw [← cancel_mono (hV.vertexIso b).hom, Category.assoc, hV.vertexIso_disks hV,
      ← Category.assoc, hV.vertexIso_disks hV, Category.assoc, Cob3l.homMk_comp,
      Cobordism.comp_eq_compSearch, Cob3l.homMk_eq_zero_of_sphere _ h0, Limits.comp_zero,
      Limits.zero_comp]
  · rw [hV.vertexIso_naturality, hA]
  · rw [hV.vertexIso_naturality, hB]

/-- The two sides of the third move satisfy the identities. -/
theorem isSide_triangle (h : Equiv.Perm (Fin 3)) :
    IsSide (triangle h).oddOver (triangle h).smoothing (triangle h).cubeEdgeMap
      (triangle' h).smoothing := by
  obtain ⟨-, -, -, -, -, hbp, hpt, -⟩ := face (triangle h).oddOver (oddOver_cases h)
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    (oppositeCheck_triangle (triangle h).oddOver (oddOver_cases h)).1
  obtain ⟨g0, g1, g2, g3, g4⟩ := isSide_of_isModel (triangle_isModel h) (triangle'_isModel h)
    (triModelL_cob_eq _ _ (isCubeEdge_beq _ _ _ hpt))
    (triModelL_cob_eq _ _ (isCubeEdge_beq _ _ _ hbp)) h0 h1 h2 h3 h4
  exact ⟨oddOver_cases h, g0, g1, g2, g3, g4⟩

/-- The two sides of the third move, exchanged, satisfy the identities. -/
theorem isSide_triangle' (h : Equiv.Perm (Fin 3)) :
    IsSide (triangle h).oddOver (triangle' h).smoothing (triangle' h).cubeEdgeMap
      (triangle h).smoothing := by
  obtain ⟨-, -, -, -, -, hbp, hpt, -⟩ := face (triangle h).oddOver (oddOver_cases h)
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    (oppositeCheck_triangle (triangle h).oddOver (oddOver_cases h)).2
  obtain ⟨g0, g1, g2, g3, g4⟩ := isSide_of_isModel (triangle'_isModel h) (triangle_isModel h)
    (triModelR_cob_eq _ _ (isCubeEdge_beq _ _ _ hpt))
    (triModelR_cob_eq _ _ (isCubeEdge_beq _ _ _ hbp)) h0 h1 h2 h3 h4
  exact ⟨oddOver_cases h, g0, g1, g2, g3, g4⟩

variable {o} {X Y : (Fin 3 → Bool) → Smoothing 6}
  {e : ∀ s t, Cob3l.of (X s) ⟶ Cob3l.of (X t)} {e' : ∀ s t, Cob3l.of (Y s) ⟶ Cob3l.of (Y t)}

variable (o X) in
/-- The homotopy of the circle of a triangle. -/
noncomputable abbrev contraction : cubeSum X ⟶ cubeSum X :=
  circleHomotopy X inferInstance (triangleEdge o false) (triangleCircle o) (triangleEdge o true)

variable (o X Y) in
/-- The identification of the smoothings of two triangles that are not contracted. -/
noncomputable abbrev identification : cubeSum X ⟶ cubeSum Y :=
  circleIdent X Y (triangleEdge o false) (triangleCircle o) (triangleEdge o true) (triangleIdent o)
    (triangleSign o)

/-- The identification has no entry out of a contracted state. -/
theorem identification_of_contracted {s : Fin 3 → Bool} (hs : IsContractedState o s)
    (t : Fin 3 → Bool) : identification o X Y s t = 0 :=
  if_neg fun h => h.1 hs

/-- The identification has no entry into a contracted state. -/
theorem identification_to_contracted (hv : o 0 = o 1 ∨ o 1 = o 2) (s : Fin 3 → Bool)
    {t : Fin 3 → Bool} (ht : IsContractedState o t) : identification o X Y s t = 0 := by
  unfold identification circleIdent
  rw [if_neg]
  rintro ⟨h1, rfl⟩
  exact (ident_retained o hv s h1).1 ht

/-- The homotopy of the circle squares to zero. -/
theorem contraction_comp_contraction (hX : IsSide o X e Y) :
    contraction o X ≫ contraction o X = 0 := by
  obtain ⟨hbc, hct, hbt, -⟩ := face o hX.valid
  refine Mat_.hom_ext _ _ fun s t => ?_
  rw [contraction, circleHomotopy_eq_capCupMat, capCupMat_comp_apply _ hct]
  split_ifs with hs hs'
  · rw [capCupMat, if_neg, Limits.comp_zero]
    · rfl
    · exact fun h => h.elim (fun h => hbc h.1) fun h => hbt h.1
  · rw [hs']
    by_cases ht : t = triangleEdge o false
    · rw [ht, capCupMat, if_pos (Or.inl ⟨rfl, rfl⟩), Preadditive.zsmul_comp,
        Preadditive.comp_zsmul, hX.sphere, smul_zero, smul_zero]
      rfl
    · rw [capCupMat, if_neg, Limits.comp_zero]
      · rfl
      · exact fun h => h.elim (fun h => ht h.2) fun h => hct h.1
  · rfl

/-- The homotopy of the circle followed by the identification is zero. -/
theorem contraction_comp_identification (hv : o 0 = o 1 ∨ o 1 = o 2) :
    contraction o X ≫ identification o X Y = 0 := by
  refine Mat_.hom_ext _ _ fun s t => ?_
  rw [contraction, circleHomotopy_eq_capCupMat, capCupMat_comp_apply _ (face o hv).2.1]
  split_ifs <;>
    first
    | rfl
    | rw [identification_of_contracted (by simp [IsContractedState]), Limits.comp_zero]; rfl

/-- The identification followed by the homotopy of the circle is zero. -/
theorem identification_comp_contraction (hv : o 0 = o 1 ∨ o 1 = o 2) :
    identification o X Y ≫ contraction o Y = 0 := by
  refine Mat_.hom_ext _ _ fun s t => ?_
  rw [contraction, circleHomotopy_eq_capCupMat, comp_capCupMat_apply _ (face o hv).1]
  split_ifs <;>
    first
    | rfl
    | rw [identification_to_contracted hv _ (by simp [IsContractedState]), Limits.zero_comp]; rfl

/-- The inclusion before a reduced map is the identification and the other inclusion. -/
theorem sub_comp_reducedHom_apply (hX : IsSide o X e Y) {s : Fin 3 → Bool}
    (hs : ¬ IsContractedState o s) (t : Fin 3 → Bool) :
    ((𝟙 _ - cubeDiff e inferInstance ≫ contraction o X) ≫
        reducedHom (cubeDiff e inferInstance) (contraction o X) (cubeDiff e' inferInstance)
          (contraction o Y) (identification o X Y)) s t =
      (identification o X Y ≫ (𝟙 _ - cubeDiff e' inferInstance ≫ contraction o Y)) s t := by
  have hh : ∀ {Z} (f : cubeSum X ⟶ Z), contraction o X ≫ contraction o X ≫ f = 0 := fun f => by
    rw [← Category.assoc, contraction_comp_contraction hX, Limits.zero_comp]
  have hι : ∀ {Z} (f : cubeSum Y ⟶ Z), contraction o X ≫ identification o X Y ≫ f = 0 :=
    fun f => by rw [← Category.assoc, contraction_comp_identification hX.valid, Limits.zero_comp]
  have key : (𝟙 _ - cubeDiff e inferInstance ≫ contraction o X) ≫
        reducedHom (cubeDiff e inferInstance) (contraction o X) (cubeDiff e' inferInstance)
          (contraction o Y) (identification o X Y) =
      identification o X Y ≫ (𝟙 _ - cubeDiff e' inferInstance ≫ contraction o Y) -
        contraction o X ≫ (cubeDiff e inferInstance ≫ identification o X Y ≫
          (𝟙 _ - cubeDiff e' inferInstance ≫ contraction o Y)) := by
    simp only [reducedHom, Preadditive.sub_comp, Category.assoc, Category.id_comp,
      Preadditive.comp_sub, hh, hι, Limits.comp_zero, sub_zero]
    abel
  have h0 : ∀ M : cubeSum X ⟶ cubeSum Y, (contraction o X ≫ M) s t = 0 := fun M => by
    rw [contraction, circleHomotopy_eq_capCupMat, capCupMat_comp_apply _ (face o hX.valid).2.1,
      if_neg fun h => hs (.inr (.inl h)), if_neg fun h => hs (.inr (.inr h))]
  rw [key, Mat_.sub_apply', h0, sub_zero]

/-- A reduced map before the projection is the other projection and the identification. -/
theorem reducedHom_comp_sub_apply (hY : IsSide o Y e' X) (s : Fin 3 → Bool) {t : Fin 3 → Bool}
    (ht : ¬ IsContractedState o t) :
    (reducedHom (cubeDiff e inferInstance) (contraction o X) (cubeDiff e' inferInstance)
          (contraction o Y) (identification o X Y) ≫
        (𝟙 _ - contraction o Y ≫ cubeDiff e' inferInstance)) s t =
      ((𝟙 _ - contraction o X ≫ cubeDiff e inferInstance) ≫ identification o X Y) s t := by
  have hh : ∀ {Z} (f : cubeSum Y ⟶ Z), contraction o Y ≫ contraction o Y ≫ f = 0 := fun f => by
    rw [← Category.assoc, contraction_comp_contraction hY, Limits.zero_comp]
  have hι : ∀ {Z} (f : cubeSum Y ⟶ Z), identification o X Y ≫ contraction o Y ≫ f = 0 :=
    fun f => by rw [← Category.assoc, identification_comp_contraction hY.valid, Limits.zero_comp]
  have key : reducedHom (cubeDiff e inferInstance) (contraction o X) (cubeDiff e' inferInstance)
          (contraction o Y) (identification o X Y) ≫
        (𝟙 _ - contraction o Y ≫ cubeDiff e' inferInstance) =
      (𝟙 _ - contraction o X ≫ cubeDiff e inferInstance) ≫ identification o X Y -
        (((𝟙 _ - contraction o X ≫ cubeDiff e inferInstance) ≫ identification o X Y) ≫
          cubeDiff e' inferInstance) ≫ contraction o Y := by
    simp only [reducedHom, Preadditive.sub_comp, Category.assoc, Category.id_comp,
      Preadditive.comp_sub, Category.comp_id, hh, hι, Limits.comp_zero, sub_zero]
  have h0 : ∀ M : cubeSum X ⟶ cubeSum Y, (M ≫ contraction o Y) s t = 0 := fun M => by
    rw [contraction, circleHomotopy_eq_capCupMat, comp_capCupMat_apply _ (face o hY.valid).1,
      if_neg fun h => ht (.inl h), if_neg fun h => ht (.inr (.inl h))]
  rw [key, Mat_.sub_apply', h0, sub_zero]

/-- The inclusion: the identity and one cobordism made of disks to the circle. -/
theorem sub_diff_comp_contraction_apply (hX : IsSide o X e Y)
    (ha : triangleCircle o (triangleApex o) = false) {s : Fin 3 → Bool}
    (hs : ¬ IsContractedState o s) (u : Fin 3 → Bool) :
    (𝟙 (cubeSum X) - cubeDiff e inferInstance ≫ contraction o X) s u =
      cubeDelta (fun u => Cob3l.of (X u)) s u +
        if s = triangleOpposite o ∧ u = triangleCircle o then
          Cob3l.homMk (Cobordism.disks (X s) (X u)) else 0 := by
  obtain ⟨hbc, hct, -, -, -, -, hpt, -⟩ := face o hX.valid
  obtain ⟨-, hsign, hinto⟩ := into_circle o hX.valid ha
  rw [Mat_.sub_apply', contraction, circleHomotopy_eq_capCupMat, comp_capCupMat_apply _ hbc,
    sub_eq_add_neg]
  refine congrArg₂ (· + ·) ((Mat_.id_apply (cubeSum X) _ _).trans (by unfold cubeDelta; congr)) ?_
  by_cases hu : u = triangleCircle o
  · obtain rfl := hu
    rw [if_neg hbc.symm, if_pos rfl]
    by_cases hp : s = triangleOpposite o
    · obtain rfl := hp
      rw [if_pos ⟨rfl, rfl⟩, cubeDiff, cubeEdge_eq _ _ hpt, Preadditive.zsmul_comp,
        Preadditive.comp_zsmul, smul_smul, hX.saddle_cup, hsign, neg_one_zsmul, neg_neg]
    · rw [if_neg (fun h => hp h.1 : ¬ (s = triangleOpposite o ∧ _)), cubeDiff,
        cubeEdge_eq_zero _ _ fun h => hp ((hinto s hs).2 h), Limits.zero_comp, neg_zero]
  · rw [if_neg (fun h => hu h.2 : ¬ (s = triangleOpposite o ∧ u = triangleCircle o))]
    by_cases hb : u = triangleEdge o false
    · rw [if_pos hb, cubeDiff, cubeEdge_eq_zero _ _ (hinto s hs).1, Limits.zero_comp, neg_zero]
    · rw [if_neg hb, if_neg hu, neg_zero]

/-- The projection: the identity and one cobordism made of disks from the circle. -/
theorem sub_contraction_comp_diff_apply (hX : IsSide o X e Y)
    (ha : triangleCircle o (triangleApex o) = true) (u : Fin 3 → Bool) {t : Fin 3 → Bool}
    (ht : ¬ IsContractedState o t) :
    (𝟙 (cubeSum X) - contraction o X ≫ cubeDiff e inferInstance) u t =
      cubeDelta (fun u => Cob3l.of (X u)) u t +
        if u = triangleCircle o ∧ t = triangleOpposite o then
          triangleOppositeSign o • Cob3l.homMk (Cobordism.disks (X u) (X t)) else 0 := by
  obtain ⟨-, hct, -, -, -, hbp, -, -⟩ := face o hX.valid
  obtain ⟨-, hsign, hout⟩ := out_of_circle o hX.valid ha
  rw [Mat_.sub_apply', contraction, circleHomotopy_eq_capCupMat, capCupMat_comp_apply _ hct,
    sub_eq_add_neg]
  refine congrArg₂ (· + ·) ((Mat_.id_apply (cubeSum X) _ _).trans (by unfold cubeDelta; congr)) ?_
  by_cases hu : u = triangleCircle o
  · obtain rfl := hu
    rw [if_pos rfl]
    by_cases hp : t = triangleOpposite o
    · obtain rfl := hp
      rw [if_pos ⟨rfl, rfl⟩, cubeDiff, cubeEdge_eq _ _ hbp, Preadditive.zsmul_comp,
        Preadditive.comp_zsmul, smul_smul, hX.cap_saddle, hsign, neg_zsmul, neg_neg]
    · rw [if_neg (fun h => hp h.2 : ¬ (_ ∧ t = triangleOpposite o)), cubeDiff,
        cubeEdge_eq_zero _ _ fun h => hp ((hout t ht).2 h), Limits.comp_zero, neg_zero]
  · rw [if_neg (fun h => hu h.1 : ¬ (u = triangleCircle o ∧ t = triangleOpposite o)), if_neg hu]
    by_cases hb : u = triangleEdge o true
    · rw [if_pos hb, cubeDiff, cubeEdge_eq_zero _ _ (hout t ht).1, Limits.comp_zero, neg_zero]
    · rw [if_neg hb, neg_zero]

/-- The identification followed by the inclusion. -/
theorem identification_comp_sub_apply (hX : IsSide o X e Y) (hY : IsSide o Y e' X)
    (ha : triangleCircle o (triangleApex o) = false) {s : Fin 3 → Bool}
    (hs : ¬ IsContractedState o s) (t : Fin 3 → Bool) :
    (identification o X Y ≫ (𝟙 _ - cubeDiff e' inferInstance ≫ contraction o Y)) s t =
      if t = triangleIdent o s ∨ (s = triangleOpposite o ∧ t = triangleCircle o) then
        triangleSign o s • Cob3l.homMk (Cobordism.disks (X s) (Y t)) else 0 := by
  obtain ⟨hτ, -, -, hτp⟩ := ident_retained o hX.valid s hs
  obtain ⟨hε, -, -⟩ := into_circle o hX.valid ha
  rw [Mat_.comp_apply, Finset.sum_eq_single (triangleIdent o s)
    (fun u _ hu => by rw [identification, circleIdent, if_neg fun h => hu h.2, Limits.zero_comp])
    fun h => absurd (Finset.mem_univ _) h, sub_diff_comp_contraction_apply hY ha hτ,
    identification, circleIdent, if_pos ⟨hs, rfl⟩]
  by_cases ht : t = triangleIdent o s
  · obtain rfl := ht
    rw [if_pos (Or.inl rfl), if_neg fun h => hτ (.inr (.inl h.2)), add_zero, cubeDelta_self,
      Category.comp_id]
  · rw [cubeDelta_of_ne _ (Ne.symm ht), zero_add]
    by_cases hp : s = triangleOpposite o ∧ t = triangleCircle o
    · obtain ⟨rfl, rfl⟩ := hp
      rw [if_pos (Or.inr ⟨rfl, rfl⟩), if_pos ⟨ident_opposite o hX.valid, rfl⟩, hε, one_zsmul,
        one_zsmul]
      rw [ident_opposite o hX.valid]
      exact hX.ident_disks
    · rw [if_neg, if_neg, Limits.comp_zero]
      exacts [fun h => h.elim ht hp, fun h => hp ⟨hτp.1 h.1, h.2⟩]

/-- The projection followed by the identification. -/
theorem sub_comp_identification_apply (hX : IsSide o X e Y)
    (ha : triangleCircle o (triangleApex o) = true) (s : Fin 3 → Bool) {t : Fin 3 → Bool}
    (ht : ¬ IsContractedState o t) :
    ((𝟙 _ - contraction o X ≫ cubeDiff e inferInstance) ≫ identification o X Y) s t =
      if ¬ IsContractedState o s ∧ t = triangleIdent o s then
        triangleSign o s • Cob3l.homMk (Cobordism.disks (X s) (Y t))
      else if s = triangleCircle o ∧ t = triangleOpposite o then
        (-triangleOppositeSign o) • Cob3l.homMk (Cobordism.disks (X s) (Y t))
      else 0 := by
  obtain ⟨hτ, hττ, -, hτp⟩ := ident_retained o hX.valid t ht
  obtain ⟨hε, -, -⟩ := out_of_circle o hX.valid ha
  have hid : identification o X Y (triangleIdent o t) t =
      triangleSign o (triangleIdent o t) • Cob3l.homMk (Cobordism.disks _ _) :=
    if_pos ⟨hτ, hττ.symm⟩
  rw [Mat_.comp_apply, Finset.sum_eq_single (triangleIdent o t)
    (fun u _ hu => by
      rw [identification, circleIdent, if_neg fun h => hu ?_, Limits.comp_zero]
      rw [h.2, (ident_retained o hX.valid u h.1).2.1])
    fun h => absurd (Finset.mem_univ _) h, sub_contraction_comp_diff_apply hX ha _ hτ, hid]
  by_cases hs : ¬ IsContractedState o s ∧ t = triangleIdent o s
  · have hst : triangleIdent o t = s := by rw [hs.2, (ident_retained o hX.valid s hs.1).2.1]
    obtain rfl := hst
    rw [if_neg, if_pos hs, add_zero, cubeDelta_self, Category.id_comp]
    exact fun h => hs.1 (.inr (.inl h.1))
  · rw [if_neg hs, cubeDelta_of_ne, zero_add]
    swap
    · rintro rfl
      exact hs ⟨hτ, hττ.symm⟩
    by_cases hp : s = triangleCircle o ∧ t = triangleOpposite o
    · obtain ⟨rfl, rfl⟩ := hp
      clear hid
      rw [if_pos ⟨rfl, ident_opposite o hX.valid⟩, if_pos ⟨rfl, rfl⟩, ident_opposite o hX.valid,
        hε,
        Preadditive.zsmul_comp, Preadditive.comp_zsmul, hX.disks_ident, smul_smul, mul_neg_one]
    · rw [if_neg hp, if_neg, Limits.zero_comp]
      exact fun h => hp ⟨h.1, hτp.1 h.2⟩

/-- The inclusion before a reduced map, evaluated. -/
theorem sum_retract_comp_reducedHom (hX : IsSide o X e Y) (hY : IsSide o Y e' X)
    (ha : triangleCircle o (triangleApex o) = false) {s : Fin 3 → Bool}
    (hs : ¬ IsContractedState o s) (t : Fin 3 → Bool)
    {F : ∀ u t, Cob3l.of (X u) ⟶ Cob3l.of (Y t)}
    (hF : ∀ u, F u t = reducedHom (cubeDiff e inferInstance) (contraction o X)
      (cubeDiff e' inferInstance) (contraction o Y) (identification o X Y) u t) :
    ∑ u, (cubeDelta (fun u => Cob3l.of (X u)) s u +
        if s = triangleOpposite o ∧ u = triangleCircle o then
          Cob3l.homMk (Cobordism.disks (X s) (X u)) else 0) ≫ F u t =
      if t = triangleIdent o s ∨ (s = triangleOpposite o ∧ t = triangleCircle o) then
        triangleSign o s • Cob3l.homMk (Cobordism.disks (X s) (Y t)) else 0 := by
  refine Eq.trans ?_ (identification_comp_sub_apply hX hY ha hs t)
  refine Eq.trans ?_ (sub_comp_reducedHom_apply hX hs t)
  rw [Mat_.comp_apply]
  exact Finset.sum_congr rfl fun u _ => congrArg₂ (· ≫ ·)
    (sub_diff_comp_contraction_apply hX ha hs u).symm (hF u)

/-- A reduced map before the projection, evaluated. -/
theorem sum_reducedHom_comp_retract (hX : IsSide o X e Y) (hY : IsSide o Y e' X)
    (ha : triangleCircle o (triangleApex o) = true) (s : Fin 3 → Bool) {t : Fin 3 → Bool}
    (ht : ¬ IsContractedState o t) {F : ∀ s u, Cob3l.of (X s) ⟶ Cob3l.of (Y u)}
    (hF : ∀ u, F s u = reducedHom (cubeDiff e inferInstance) (contraction o X)
      (cubeDiff e' inferInstance) (contraction o Y) (identification o X Y) s u) :
    ∑ u, F s u ≫ (cubeDelta (fun u => Cob3l.of (Y u)) u t +
        if u = triangleCircle o ∧ t = triangleOpposite o then
          triangleOppositeSign o • Cob3l.homMk (Cobordism.disks (Y u) (Y t)) else 0) =
      if ¬ IsContractedState o s ∧ t = triangleIdent o s then
        triangleSign o s • Cob3l.homMk (Cobordism.disks (X s) (Y t))
      else if s = triangleCircle o ∧ t = triangleOpposite o then
        (-triangleOppositeSign o) • Cob3l.homMk (Cobordism.disks (X s) (Y t))
      else 0 := by
  refine Eq.trans ?_ (sub_comp_identification_apply hX ha s ht)
  refine Eq.trans ?_ (reducedHom_comp_sub_apply hY s ht)
  rw [Mat_.comp_apply]
  exact Finset.sum_congr rfl fun u _ => congrArg₂ (· ≫ ·) (hF u)
    (sub_contraction_comp_diff_apply hY ha u ht).symm

end TriangleEntryValues

open TriangleEntryValues

variable (h : Equiv.Perm (Fin 3))

/-- **The inclusion of the first triangle before the chain map of the third move** is the
identification followed by the inclusion of the second, when the apex crossing has the smoothing
`0` in the state with the circle. -/
theorem sum_retract_comp_triangleEntry (ha : triangleCircle (TangleDiagram.oddOver (triangle h))
    (triangleApex (TangleDiagram.oddOver (triangle h))) = false)
    {s : Fin 3 → Bool} (hs : ¬ IsContractedState (TangleDiagram.oddOver (triangle h)) s) (t : Fin 3
        → Bool) :
    ∑ u : Fin 3 → Bool, (cubeDelta (fun u => Cob3l.of ((triangle h).smoothing u)) s u +
        if s = triangleOpposite (TangleDiagram.oddOver (triangle h)) ∧ u = triangleCircle
            (TangleDiagram.oddOver (triangle h)) then
          Cob3l.homMk (Cobordism.disks ((triangle h).smoothing s) ((triangle h).smoothing u))
        else 0) ≫ triangleEntry h u t =
      if t = triangleIdent (TangleDiagram.oddOver (triangle h)) s ∨ (s = triangleOpposite
          (TangleDiagram.oddOver (triangle h)) ∧ t = triangleCircle (TangleDiagram.oddOver
              (triangle h))) then
        triangleSign (TangleDiagram.oddOver (triangle h)) s •
          Cob3l.homMk (Cobordism.disks ((triangle h).smoothing s) ((triangle' h).smoothing t))
      else 0 :=
  sum_retract_comp_reducedHom (isSide_triangle h) (isSide_triangle' h) ha hs t fun _ =>
    congrFun (congrFun (triangleEntry_eq h) _) _

/-- **The chain map of the third move before the projection of the second triangle** is the
projection of the first followed by the identification, when the apex crossing has the smoothing
`1` in the state with the circle. -/
theorem sum_triangleEntry_comp_retract (ha : triangleCircle (TangleDiagram.oddOver (triangle h))
    (triangleApex (TangleDiagram.oddOver (triangle h))) = true)
    (s : Fin 3 → Bool) {t : Fin 3 → Bool} (ht : ¬ IsContractedState (TangleDiagram.oddOver
        (triangle h)) t) :
    ∑ u : Fin 3 → Bool, triangleEntry h s u ≫
        (cubeDelta (fun u => Cob3l.of ((triangle' h).smoothing u)) u t +
          if u = triangleCircle (TangleDiagram.oddOver (triangle h)) ∧ t = triangleOpposite
              (TangleDiagram.oddOver (triangle h)) then
            triangleOppositeSign (TangleDiagram.oddOver (triangle h)) •
              Cob3l.homMk (Cobordism.disks ((triangle' h).smoothing u) ((triangle' h).smoothing t))
          else 0) =
      if ¬ IsContractedState (TangleDiagram.oddOver (triangle h)) s ∧ t = triangleIdent
          (TangleDiagram.oddOver (triangle h)) s then
        triangleSign (TangleDiagram.oddOver (triangle h)) s •
          Cob3l.homMk (Cobordism.disks ((triangle h).smoothing s) ((triangle' h).smoothing t))
      else if s = triangleCircle (TangleDiagram.oddOver (triangle h)) ∧ t = triangleOpposite
          (TangleDiagram.oddOver (triangle h)) then
        (-triangleOppositeSign (TangleDiagram.oddOver (triangle h))) •
          Cob3l.homMk (Cobordism.disks ((triangle h).smoothing s) ((triangle' h).smoothing t))
      else 0 :=
  sum_reducedHom_comp_retract (isSide_triangle h) (isSide_triangle' h) ha s ht fun _ =>
    congrFun (congrFun (triangleEntry_eq h) _) _

end BarNatan
