/-
A tangle diagram closed with its mirror image.
-/
import Canon.BarNatan.DottedKob.Proofs.Bend.MirrorCube
import Canon.BarNatan.DottedKob.Proofs.Bend.Pair
import Canon.Lemmas.BarNatan.Bend.Pairing
import Canon.Lemmas.BarNatan.Bend.Pieces

/-!
# A tangle diagram closed with its mirror image

The ends of an oriented tangle diagram are joined to those of its mirror image
(`BarNatan.closing`).  Each smoothing of the diagram, joined to its own mirror image, gets a
morphism from the empty smoothing, the bent product cobordism (`BarNatan.coevaluation`).  A map of
the cube of the diagram, composed with it, can be traded for a map of the cube of the mirror image
(`BarNatan.coevaluation_comp_closingMap`).
-/

open CategoryTheory

namespace BarNatan

open Cobordism FurtherTheory.CobordismDual

variable {s s' : List Bool}

/-- A state of a diagram in the hole `0` and one of a diagram in the other hole. -/
def pairState {X : OrientedTangleDiagram s} {Z : OrientedTangleDiagram s'} (a : X.State)
    (b : Z.State) : ∀ j, (pieces X (fun _ : Fin 1 => Z) j).State :=
  Fin.cons (α := fun j => (pieces X (fun _ : Fin 1 => Z) j).State) a fun _ => b

/-- The smoothings of a diagram in the hole `0` and of one in the other hole. -/
abbrev pairSmoothing (X : OrientedTangleDiagram s) (Z : OrientedTangleDiagram s') (a : X.State)
    (b : Z.State) (j : Fin (1 + 1)) :
    Smoothing (withActiveString s (fun _ : Fin 1 => s') j).length :=
  (pieces X (fun _ : Fin 1 => Z) j).smoothing (pairState a b j)

variable (X Y : OrientedTangleDiagram s) (E : Smoothing 0) [IsEmpty E.Loop] (R : Type) [CommRing R]

/-- The bent product cobordism of a smoothing of a diagram, from the empty smoothing to the closed
curves of this smoothing joined to its mirror image. -/
noncomputable def coevaluation (a : X.State) : Cob3Dotl.of R E ⟶
    Cob3Dotl.of R ((closing s).smoothing (pairSmoothing X X.mirrored a (X.mirrorState a))) :=
  Cob3Dotl.homMk R (.ofCobordism (ArcDiagram.bend
    (O := pairSmoothing X X.mirrored a (X.mirrorState a)) (X.smoothingMirror a) E
    (Cobordism.id (X.smoothing a))))

/-- The morphism composed from a morphism between smoothings in the hole `0` and one in the other
hole of the diagram that joins two mirrored diagrams. -/
noncomputable abbrev closingMap {X Y : OrientedTangleDiagram s}
    {Z Z' : OrientedTangleDiagram (mirrorString s)} {a : X.State} {a' : Y.State} {b : Z.State}
    {b' : Z'.State} (f : Cob3Dotl.of R (X.smoothing a) ⟶ Cob3Dotl.of R (Y.smoothing a'))
    (g : Cob3Dotl.of R (Z.smoothing b) ⟶ Cob3Dotl.of R (Z'.smoothing b')) :
    Cob3Dotl.of R ((closing s).smoothing (pairSmoothing X Z a b)) ⟶
      Cob3Dotl.of R ((closing s).smoothing (pairSmoothing Y Z' a' b')) :=
  (closing s).pairMap R (isDrawable_closing s) (O := pairSmoothing X Z a b)
    (O' := pairSmoothing Y Z' a' b') f g

/-- **The maps of the cube slide round the bent product cobordisms.** -/
theorem coevaluation_comp_closingMap (a a₂ : X.State) :
    coevaluation X E R a ≫ closingMap R (Z := X.mirrored) (Z' := X.mirrored)
        (Cob3Dotl.homMk R (.ofCobordism (X.cubeCob a a₂))) (𝟙 _) =
      coevaluation X E R a₂ ≫ closingMap R (𝟙 _) (Cob3Dotl.homMk R
        (.ofCobordism (X.mirrored.cubeCob (X.mirrorState a₂) (X.mirrorState a)))) := by
  let C : ∀ i, Cobordism (pairSmoothing X X.mirrored a (X.mirrorState a) i)
      (pairSmoothing X X.mirrored a₂ (X.mirrorState a) i) := fun i => match i with
    | 0 => X.cubeCob a a₂
    | 1 => Cobordism.id _
  let C' : ∀ i, Cobordism (pairSmoothing X X.mirrored a₂ (X.mirrorState a₂) i)
      (pairSmoothing X X.mirrored a₂ (X.mirrorState a) i) := fun i => match i with
    | 0 => Cobordism.id _
    | 1 => X.mirrored.cubeCob (X.mirrorState a₂) (X.mirrorState a)
  have h1 := (closing s).pairMap_homMk R (isDrawable_closing s) C
  have h2 := (closing s).pairMap_homMk R (isDrawable_closing s) C'
  rw [← Cob3Dotl.homMk_id, ← Cob3Dotl.homMk_id]
  refine (congrArg (coevaluation X E R a ≫ ·) h1).trans (Eq.trans ?_
    (congrArg (coevaluation X E R a₂ ≫ ·) h2).symm)
  refine (Cob3Dotl.homMk_ofCobordism_comp R _ _).trans (Eq.trans ?_
    (Cob3Dotl.homMk_ofCobordism_comp R _ _).symm)
  have h3 : Cobordism.IsRenumbered (X.smoothingMirror a) (X.smoothingMirror a)
    (Cobordism.id (X.smoothing a)) (Cobordism.id (X.mirrored.smoothing (X.mirrorState a))) :=
    isRenumbered_id _
  have h4 : X.cubeCob a a₂ = (X.cubeCob a a₂).comp (Cobordism.id (X.smoothing a₂)) :=
    (Cobordism.comp_id _).symm
  have h5 : ∀ l : (X.smoothing a₂).Loop, ∃ x, ((X.cubeCob a a₂).glue
      (Cobordism.id (X.smoothing a₂))).r (Sum.inr (Sum.inr (Sum.inl l))) (keepPort _ x) :=
    fun l => ⟨Sum.inr (Sum.inr l), glue_upPort _ _ (p := Sum.inr (Sum.inl l))
      (q := Sum.inr (Sum.inr l)) ((id_rel_inr_iff _ _ _).2 rfl)⟩
  have key := ArcDiagram.bend_comp_map_eq (P := pairSmoothing X X.mirrored a (X.mirrorState a))
    (Q := pairSmoothing X X.mirrored a₂ (X.mirrorState a₂))
    (M := pairSmoothing X X.mirrored a₂ (X.mirrorState a)) E (isDrawable_closing s)
    (m := X.smoothingMirror a) (m₂ := X.smoothingMirror a₂) (m' := X.smoothingMirror a) (C := C)
    (C' := C') (G := X.cubeCob a a₂) h3 (X.isRenumbered_cubeCob a a₂) h4 h5
  exact congrArg (fun F => Cob3Dotl.homMk R (.ofCobordism F)) key

section State

variable {X : OrientedTangleDiagram s} {Z : OrientedTangleDiagram s'}

/-- The families of states of the pieces are the pairs of states. -/
def pairStateEquiv : X.State × Z.State ≃ ∀ j, (pieces X (fun _ : Fin 1 => Z) j).State where
  toFun p := pairState p.1 p.2
  invFun t := (t 0, t 1)
  left_inv _ := rfl
  right_inv t := funext fun j => by fin_cases j <;> rfl

/-- A sum over the families of states of the pieces whose terms vanish unless exactly one of the
two states is the given one. -/
theorem sum_pairState {M : Type*} [AddCommMonoid M] (a : X.State) (b : Z.State)
    (Ψ : (∀ j, (pieces X (fun _ : Fin 1 => Z) j).State) → M)
    (h : ∀ a₂ b₂, (a₂ = a ↔ b₂ = b) → Ψ (pairState a₂ b₂) = 0) :
    ∑ t, Ψ t = ∑ a₂, Ψ (pairState a₂ b) + ∑ b₂, Ψ (pairState a b₂) := by
  rw [← Equiv.sum_comp pairStateEquiv Ψ, Fintype.sum_prod_type,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ (fun a₂ => Ψ (pairState a₂ b)) (Finset.mem_univ a),
    h a b (iff_of_true rfl rfl), zero_add, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a₂ ha₂ => ?_) rfl
  exact Finset.sum_eq_single b (fun b₂ _ hb₂ => h a₂ b₂ (iff_of_false (Finset.ne_of_mem_erase ha₂)
    hb₂)) fun hb => (hb (Finset.mem_univ b)).elim

/-- An edge of the cube of the pieces keeps one of the two states. -/
theorem eq_iff_ne_of_isCubeEdge {a a₂ : X.State} {b b₂ : Z.State}
    (h : IsCubeEdge (cubeJoin (pairState (X := X) (Z := Z) a b)) (cubeJoin (pairState a₂ b₂))) :
    ¬(a₂ = a ↔ b₂ = b) := by
  obtain ⟨i, c, hc, ht⟩ := (isCubeEdge_cubeJoin_iff _ _).1 h
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  fin_cases i
  · intro hab
    have h2 : b₂ = b := h1.trans (Function.update_of_ne one_ne_zero _ _)
    have h3 := congrFun (h0.trans (Function.update_self _ _ _)) c
    rw [Function.update_self] at h3
    have h4 : a c = true := (hab.2 h2) ▸ h3
    exact Bool.false_ne_true (hc.symm.trans h4)
  · intro hab
    have h2 : a₂ = a := h0.trans (Function.update_of_ne zero_ne_one _ _)
    have h3 := congrFun (h1.trans (Function.update_self _ _ _)) c
    rw [Function.update_self] at h3
    have h4 : b c = true := (hab.1 h2) ▸ h3
    exact Bool.false_ne_true (hc.symm.trans h4)

end State

section Edge

variable (R : Type) [CommRing R]

/-- The image over the dotted cobordisms of the signed map of the cube of a diagram. -/
noncomputable abbrev dottedCubeEdge {k : ℕ} (X : TangleDiagram k) (a a₂ : X.State) :
    Cob3Dotl.of R (X.smoothing a) ⟶ Cob3Dotl.of R (X.smoothing a₂) :=
  Cob3l.toDottedHom R (cubeEdge X.cubeEdgeMap inferInstance a a₂)

variable {X : OrientedTangleDiagram s} {Z : OrientedTangleDiagram (mirrorString s)}

/-- The image over the dotted cobordisms of the morphism composed from maps of the two cubes. -/
theorem toDottedHom_coblMap_cubeEdgeMap (a a₂ : X.State) (b b₂ : Z.State) :
    Cob3l.toDottedHom R ((closing s).coblMap (isDrawable_closing s) fun j =>
        (pieces X (fun _ : Fin 1 => Z) j).cubeEdgeMap (pairState a b j) (pairState a₂ b₂ j)) =
      closingMap R (X := X) (Y := X) (Z := Z) (Z' := Z)
        (Cob3l.toDottedHom R (X.cubeEdgeMap a a₂)) (Cob3l.toDottedHom R (Z.cubeEdgeMap b b₂)) :=
  (closing s).toDottedHom_coblMap R (isDrawable_closing s) (O := pairSmoothing X Z a b)
    (O' := pairSmoothing X Z a₂ b₂) fun j =>
      (pieces X (fun _ : Fin 1 => Z) j).cubeEdgeMap (pairState a b j) (pairState a₂ b₂ j)

/-- Changing the state in the hole `0`. -/
theorem updateHead_pairState (a a₂ : X.State) (b : Z.State) :
    updateHead (fun _ : Fin 1 => Z) (pairState a b) a₂ = pairState a₂ b := by
  funext j
  fin_cases j
  · exact Function.update_self _ _ _
  · exact Function.update_of_ne one_ne_zero _ _

/-- Changing the state in the other hole. -/
theorem updateTail_pairState (a : X.State) (b b₂ : Z.State) :
    updateTail (L := X) (fun _ : Fin 1 => Z) (pairState a b) 0 b₂ = pairState a b₂ := by
  funext j
  fin_cases j
  · exact Function.update_of_ne zero_ne_one _ _
  · exact Function.update_self _ _ _

/-- The edges of the cube of the pieces that change the state in the hole `0`. -/
theorem isCubeEdge_pairState_head (a a₂ : X.State) (b : Z.State) :
    IsCubeEdge (cubeJoin (pairState (X := X) (Z := Z) a b)) (cubeJoin (pairState a₂ b)) ↔
      IsCubeEdge a a₂ := by
  constructor
  · intro h
    obtain ⟨i, c, hc, ht⟩ := (isCubeEdge_cubeJoin_iff _ _).1 h
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    fin_cases i
    · have h2 : a₂ = Function.update a c true := h0.trans (Function.update_self _ _ _)
      exact h2 ▸ isCubeEdge_update hc
    · exact (eq_iff_ne_of_isCubeEdge h
        (iff_of_true (h0.trans (Function.update_of_ne zero_ne_one _ _)) rfl)).elim
  · intro h
    obtain ⟨c, hc, rfl⟩ := h.exists_update
    exact (isCubeEdge_cubeJoin_iff _ _).2 ⟨0, c, hc, (updateHead_pairState a _ b).symm⟩

/-- The edges of the cube of the pieces that change the state in the other hole. -/
theorem isCubeEdge_pairState_tail (a : X.State) (b b₂ : Z.State) :
    IsCubeEdge (cubeJoin (pairState (X := X) (Z := Z) a b)) (cubeJoin (pairState a b₂)) ↔
      IsCubeEdge b b₂ := by
  constructor
  · intro h
    obtain ⟨i, c, hc, ht⟩ := (isCubeEdge_cubeJoin_iff _ _).1 h
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    fin_cases i
    · exact (eq_iff_ne_of_isCubeEdge h
        (iff_of_true rfl (h1.trans (Function.update_of_ne one_ne_zero _ _)))).elim
    · have h2 : b₂ = Function.update b c true := h1.trans (Function.update_self _ _ _)
      exact h2 ▸ isCubeEdge_update hc
  · intro h
    obtain ⟨c, hc, rfl⟩ := h.exists_update
    exact (isCubeEdge_cubeJoin_iff _ _).2 ⟨1, c, hc, (updateTail_pairState a b _).symm⟩

/-- An edge of the cube of the composite diagram that changes the state in the hole `0`. -/
theorem toDottedHom_pieceEdge_head (a a₂ : X.State) (b : Z.State) :
    Cob3l.toDottedHom R (pieceEdge (closing s) (isDrawable_closing s)
      (fun _ : Fin 1 => Z) X (pairState a b) (pairState a₂ b)) =
      closingMap R (X := X) (Y := X) (Z := Z) (Z' := Z) (dottedCubeEdge R X.toTangleDiagram a a₂)
        (𝟙 _) := by
  by_cases h : IsCubeEdge a a₂
  · have h1 := pieceEdge_eq (closing s) (isDrawable_closing s) (fun _ : Fin 1 => Z)
      ((isCubeEdge_pairState_head a a₂ b).2 h)
    have h2 : Cob3l.toDottedHom R (Z.cubeEdgeMap b b) = 𝟙 (Cob3Dotl.of R (Z.smoothing b)) := by
      rw [Z.cubeEdgeMap_self fun s q => Z.planar.smoothing_pair _ q]
      exact (Cob3l.toDotted R _).map_id _
    have h3 : cubeSign ((closing s).actOrder (isDrawable_closing s) (pieces X fun _ : Fin 1 => Z))
        (cubeJoin (pairState (X := X) (Z := Z) a b)) (cubeJoin (pairState a₂ b)) =
        cubeSign inferInstance a a₂ := by
      obtain ⟨c, hc, rfl⟩ := h.exists_update
      have h4 := cubeSign_updateHead (closing s) (isDrawable_closing s) (fun _ : Fin 1 => Z)
        (pairState a b) c hc
      rw [updateHead_pairState] at h4
      exact h4
    have h5 : dottedCubeEdge R X.toTangleDiagram a a₂ =
        (cubeSign inferInstance a a₂ : ℤ) • Cob3l.toDottedHom R (X.cubeEdgeMap a a₂) := by
      unfold dottedCubeEdge
      rw [cubeEdge_eq _ _ h, map_zsmul]
    have h6 := ((closing s).pairLeft R (isDrawable_closing s) (O := pairSmoothing X Z a b)
      (O' := pairSmoothing X Z a₂ b) (𝟙 _)).map_zsmul (cubeSign inferInstance a a₂)
      (Cob3l.toDottedHom R (X.cubeEdgeMap a a₂))
    rw [h3] at h1
    rw [h5]
    refine (congrArg (Cob3l.toDottedHom R) h1).trans (((Cob3l.toDottedHom R).map_zsmul _ _).trans
      (Eq.trans ?_ h6.symm))
    exact congrArg (cubeSign inferInstance a a₂ • ·) ((toDottedHom_coblMap_cubeEdgeMap R a a₂ b
      b).trans (congrArg (closingMap R _) h2))
  · have h1 := pieceEdge_eq_zero (closing s) (isDrawable_closing s) (fun _ : Fin 1 => Z)
      (fun h' => h ((isCubeEdge_pairState_head a a₂ b).1 h'))
    have h5 : dottedCubeEdge R X.toTangleDiagram a a₂ = 0 := by
      unfold dottedCubeEdge
      rw [cubeEdge_eq_zero _ _ h, map_zero]
    rw [h5]
    exact (congrArg (Cob3l.toDottedHom R) h1).trans ((Cob3l.toDottedHom R).map_zero.trans
      ((closing s).pairLeft R (isDrawable_closing s) (O := pairSmoothing X Z a b)
        (O' := pairSmoothing X Z a₂ b) (𝟙 _)).map_zero.symm)

/-- An edge of the cube of the composite diagram that changes the state in the other hole. -/
theorem toDottedHom_pieceEdge_tail (a : X.State) (b b₂ : Z.State) :
    Cob3l.toDottedHom R (pieceEdge (closing s) (isDrawable_closing s)
      (fun _ : Fin 1 => Z) X (pairState a b) (pairState a b₂)) =
      (-1 : ℤ) ^ cubeHeight a • closingMap R (X := X) (Y := X) (Z := Z) (Z' := Z) (𝟙 _)
        (dottedCubeEdge R Z.toTangleDiagram b b₂) := by
  by_cases h : IsCubeEdge b b₂
  · have h1 := pieceEdge_eq (closing s) (isDrawable_closing s) (fun _ : Fin 1 => Z)
      ((isCubeEdge_pairState_tail a b b₂).2 h)
    have h2 : Cob3l.toDottedHom R (X.cubeEdgeMap a a) = 𝟙 (Cob3Dotl.of R (X.smoothing a)) := by
      rw [X.cubeEdgeMap_self fun s q => X.planar.smoothing_pair _ q]
      exact (Cob3l.toDotted R _).map_id _
    have h3 : cubeSign ((closing s).actOrder (isDrawable_closing s) (pieces X fun _ : Fin 1 => Z))
        (cubeJoin (pairState (X := X) (Z := Z) a b)) (cubeJoin (pairState a b₂)) =
        (-1) ^ cubeHeight a * cubeSign inferInstance b b₂ := by
      obtain ⟨c, hc, rfl⟩ := h.exists_update
      have h4 := cubeSign_updateTail (closing s) (isDrawable_closing s) (fun _ : Fin 1 => Z)
        (pairState a b) 0 c hc
      rw [updateTail_pairState, Finset.filter_eq_empty_iff.2 fun x _ => Fin.not_lt_zero x,
        Finset.sum_empty, add_zero] at h4
      exact h4
    have h5 : dottedCubeEdge R Z.toTangleDiagram b b₂ =
        (cubeSign inferInstance b b₂ : ℤ) • Cob3l.toDottedHom R (Z.cubeEdgeMap b b₂) := by
      unfold dottedCubeEdge
      rw [cubeEdge_eq _ _ h, map_zsmul]
    have h6 := ((closing s).pairRight R (isDrawable_closing s) (O := pairSmoothing X Z a b)
      (O' := pairSmoothing X Z a b₂) (𝟙 _)).map_zsmul (cubeSign inferInstance b b₂)
      (Cob3l.toDottedHom R (Z.cubeEdgeMap b b₂))
    rw [h3] at h1
    rw [h5]
    refine (congrArg (Cob3l.toDottedHom R) h1).trans (((Cob3l.toDottedHom R).map_zsmul _ _).trans
      (Eq.trans ?_ (congrArg ((-1 : ℤ) ^ cubeHeight a • ·) h6.symm)))
    refine (mul_smul _ _ _).trans (congrArg (fun x => (-1 : ℤ) ^ cubeHeight a •
      (cubeSign inferInstance b b₂ : ℤ) • x) ?_)
    exact (toDottedHom_coblMap_cubeEdgeMap R a a b b₂).trans
      (congrArg (fun f => closingMap R f (Cob3l.toDottedHom R (Z.cubeEdgeMap b b₂))) h2)
  · have h1 := pieceEdge_eq_zero (closing s) (isDrawable_closing s) (fun _ : Fin 1 => Z)
      (fun h' => h ((isCubeEdge_pairState_tail a b b₂).1 h'))
    have h5 : dottedCubeEdge R Z.toTangleDiagram b b₂ = 0 := by
      unfold dottedCubeEdge
      rw [cubeEdge_eq_zero _ _ h, map_zero]
    rw [h5]
    exact (congrArg (Cob3l.toDottedHom R) h1).trans ((Cob3l.toDottedHom R).map_zero.trans
      ((smul_zero _).symm.trans (congrArg ((-1 : ℤ) ^ cubeHeight a • ·)
      ((closing s).pairRight R (isDrawable_closing s) (O := pairSmoothing X Z a b)
        (O' := pairSmoothing X Z a b₂) (𝟙 _)).map_zero.symm)))

end Edge

end BarNatan
