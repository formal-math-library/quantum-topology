/-
Chain maps between tangle diagrams, read off the diagrams closed with a mirror image.
-/
import Canon.BarNatan.DottedKob.Proofs.Bend.Dual

/-!
# Chain maps read off closed diagrams

Let `X` and `Y` be oriented tangle diagrams with the same ends.  A family of morphisms between
their smoothings is null-homotopic over the dotted cobordisms as soon as the family that it induces
between the two diagrams joined to the mirror image of `X` is
(`BarNatan.exists_homotopy_of_closing`).  So an equality up to homotopy of chain maps between
brackets of tangles can be read off link diagrams.
-/

open CategoryTheory

namespace BarNatan

open Cobordism FurtherTheory.CobordismDual

variable {s : List Bool} {X Y : OrientedTangleDiagram s} (R : Type) [CommRing R]

/-- The states of a diagram seen in a mirror are those of the diagram. -/
def mirrorStateEquiv (X : OrientedTangleDiagram s) : X.State ≃ X.mirrored.State where
  toFun := X.mirrorState
  invFun u c := !u c
  left_inv _ := funext fun _ => Bool.not_not _
  right_inv _ := funext fun _ => Bool.not_not _

/-- The heights of a state and of the state seen in a mirror add up to the number of crossings. -/
theorem cubeHeight_add_cubeHeight_mirrorState (a : X.State) :
    cubeHeight a + cubeHeight (X.mirrorState a) = X.numCrossings := by
  have h : ∀ {ι : Type} [Fintype ι] (a : ι → Bool),
      cubeHeight a + cubeHeight (fun c => !a c) = Fintype.card ι := fun {ι} _ a => by
    unfold cubeHeight
    rw [← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (a · = true)]
    simp
  exact (h a).trans (Fintype.card_fin _)

/-- The edges of the cube of a diagram seen in a mirror. -/
theorem isCubeEdge_mirrorState_iff (a b : X.State) :
    IsCubeEdge (X.mirrorState b) (X.mirrorState a) ↔ IsCubeEdge a b :=
  isCubeEdge_not_iff a b

/-- The bent product cobordisms, with signs, are closed for the differential of a diagram beside its
mirror image. -/
theorem zsmul_coevaluation_comp_closingMap (E : Smoothing 0) [IsEmpty E.Loop] {σ : X.State → ℤ}
    (hσ : ∀ a b, IsCubeEdge a b → σ a * cubeSign inferInstance a b +
      σ b * ((-1) ^ cubeHeight b * cubeSign inferInstance (X.mirrorState b) (X.mirrorState a)) = 0)
    (a a₂ : X.State) :
    (σ a • coevaluation X E R a) ≫ closingMap R (Z := X.mirrored) (Z' := X.mirrored)
        (dottedCubeEdge R X.toTangleDiagram a a₂) (𝟙 _) +
      (σ a₂ • coevaluation X E R a₂) ≫ ((-1 : ℤ) ^ cubeHeight a₂ • closingMap R (𝟙 _)
        (dottedCubeEdge R X.mirrored.toTangleDiagram (X.mirrorState a₂) (X.mirrorState a))) =
      0 := by
  have key := coevaluation_comp_closingMap X E R a a₂
  let F := closingMap R (Z := X.mirrored) (Z' := X.mirrored) (b := X.mirrorState a)
    (Cob3Dotl.homMk R (.ofCobordism (X.cubeCob a a₂))) (𝟙 _)
  let F' := closingMap R (X := X) (Y := X) (a := a₂) (𝟙 _)
    (Cob3Dotl.homMk R (.ofCobordism (X.mirrored.cubeCob (X.mirrorState a₂) (X.mirrorState a))))
  by_cases h : IsCubeEdge a a₂
  · have h1 : dottedCubeEdge R X.toTangleDiagram a a₂ = (cubeSign inferInstance a a₂ : ℤ) •
        Cob3Dotl.homMk R (.ofCobordism (X.cubeCob a a₂)) := by
      unfold dottedCubeEdge
      rw [cubeEdge_eq _ _ h, map_zsmul]
      exact congrArg _ (X.toDotted_map_cubeEdgeMap R a a₂)
    have h2 : dottedCubeEdge R X.mirrored.toTangleDiagram (X.mirrorState a₂) (X.mirrorState a) =
        (cubeSign inferInstance (X.mirrorState a₂) (X.mirrorState a) : ℤ) • Cob3Dotl.homMk R
          (.ofCobordism (X.mirrored.cubeCob (X.mirrorState a₂) (X.mirrorState a))) := by
      unfold dottedCubeEdge
      rw [cubeEdge_eq _ _ ((isCubeEdge_mirrorState_iff a a₂).2 h), map_zsmul]
      exact congrArg _ (X.mirrored.toDotted_map_cubeEdgeMap R _ _)
    have h3 : closingMap R (Z := X.mirrored) (Z' := X.mirrored) (b := X.mirrorState a)
        (dottedCubeEdge R X.toTangleDiagram a a₂) (𝟙 _) =
          (cubeSign inferInstance a a₂ : ℤ) • F := by
      rw [h1]
      exact ((closing s).pairLeft R (isDrawable_closing s)
        (O := pairSmoothing X X.mirrored a (X.mirrorState a))
        (O' := pairSmoothing X X.mirrored a₂ (X.mirrorState a)) (𝟙 _)).map_zsmul _ _
    have h4 : closingMap R (X := X) (Y := X) (a := a₂) (𝟙 _)
        (dottedCubeEdge R X.mirrored.toTangleDiagram (X.mirrorState a₂) (X.mirrorState a)) =
        (cubeSign inferInstance (X.mirrorState a₂) (X.mirrorState a) : ℤ) • F' := by
      rw [h2]
      exact ((closing s).pairRight R (isDrawable_closing s)
        (O := pairSmoothing X X.mirrored a₂ (X.mirrorState a₂))
        (O' := pairSmoothing X X.mirrored a₂ (X.mirrorState a)) (𝟙 _)).map_zsmul _ _
    rw [h3, h4, smul_smul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, smul_smul, smul_smul, show coevaluation X E R a ≫ F =
        coevaluation X E R a₂ ≫ F' from key, ← add_smul]
    refine (congrArg (· • (coevaluation X E R a₂ ≫ F')) ?_).trans (zero_smul ℤ _)
    have h5 := hσ a a₂ h
    linear_combination h5
  · have h1 : dottedCubeEdge R X.toTangleDiagram a a₂ = 0 := by
      unfold dottedCubeEdge
      rw [cubeEdge_eq_zero _ _ h, map_zero]
    have h2 : dottedCubeEdge R X.mirrored.toTangleDiagram (X.mirrorState a₂) (X.mirrorState a) =
        0 := by
      unfold dottedCubeEdge
      rw [cubeEdge_eq_zero _ _ fun h' => h ((isCubeEdge_mirrorState_iff a a₂).1 h'), map_zero]
    have h3 : closingMap R (Z := X.mirrored) (Z' := X.mirrored) (b := X.mirrorState a)
        (dottedCubeEdge R X.toTangleDiagram a a₂) (𝟙 _) = 0 := by
      rw [h1]
      exact ((closing s).pairLeft R (isDrawable_closing s)
        (O := pairSmoothing X X.mirrored a (X.mirrorState a))
        (O' := pairSmoothing X X.mirrored a₂ (X.mirrorState a)) (𝟙 _)).map_zero
    have h4 : closingMap R (X := X) (Y := X) (a := a₂) (𝟙 _)
        (dottedCubeEdge R X.mirrored.toTangleDiagram (X.mirrorState a₂) (X.mirrorState a)) =
        0 := by
      rw [h2]
      exact ((closing s).pairRight R (isDrawable_closing s)
        (O := pairSmoothing X X.mirrored a₂ (X.mirrorState a₂))
        (O' := pairSmoothing X X.mirrored a₂ (X.mirrorState a)) (𝟙 _)).map_zero
    rw [h3, h4, smul_zero, Limits.comp_zero, Limits.comp_zero, add_zero]

section ClosingMap

variable {W : OrientedTangleDiagram s} {Z Z' Z'' : OrientedTangleDiagram (mirrorString s)}
  {a : X.State} {a' : Y.State} {a'' : W.State} {b : Z.State} {b' : Z'.State} {b'' : Z''.State}

/-- The morphisms composed from pairs of morphisms compose hole by hole. -/
theorem closingMap_comp (f : Cob3Dotl.of R (X.smoothing a) ⟶ Cob3Dotl.of R (Y.smoothing a'))
    (g : Cob3Dotl.of R (Z.smoothing b) ⟶ Cob3Dotl.of R (Z'.smoothing b'))
    (f' : Cob3Dotl.of R (Y.smoothing a') ⟶ Cob3Dotl.of R (W.smoothing a''))
    (g' : Cob3Dotl.of R (Z'.smoothing b') ⟶ Cob3Dotl.of R (Z''.smoothing b'')) :
    closingMap R f g ≫ closingMap R f' g' = closingMap R (f ≫ f') (g ≫ g') :=
  (closing s).pairMap_comp R (isDrawable_closing s) (O := pairSmoothing X Z a b)
    (O' := pairSmoothing Y Z' a' b') (O'' := pairSmoothing W Z'' a'' b'') f g f' g'

/-- The morphism composed from a morphism in the hole `0` and the identity in the other hole, as an
additive map. -/
noncomputable def closingHom (a : X.State) (a' : Y.State) (b : Z.State) :
    (Cob3Dotl.of R (X.smoothing a) ⟶ Cob3Dotl.of R (Y.smoothing a')) →+
      (Cob3Dotl.of R ((closing s).smoothing (pairSmoothing X Z a b)) ⟶
        Cob3Dotl.of R ((closing s).smoothing (pairSmoothing Y Z a' b))) :=
  (closing s).pairLeft R (isDrawable_closing s) (O := pairSmoothing X Z a b)
    (O' := pairSmoothing Y Z a' b) (𝟙 _)

theorem closingHom_apply (f : Cob3Dotl.of R (X.smoothing a) ⟶ Cob3Dotl.of R (Y.smoothing a')) :
    closingHom R a a' b f = closingMap R f (𝟙 (Cob3Dotl.of R (Z.smoothing b))) := rfl

end ClosingMap

/-- **Bending is a bijection** on the morphisms between the smoothings of two diagrams. -/
theorem bijective_coevaluation_comp_closingHom (E : Smoothing 0) [IsEmpty E.Loop] (a : X.State)
    (a' : Y.State) : Function.Bijective fun g : Cob3Dotl.of R (X.smoothing a) ⟶
      Cob3Dotl.of R (Y.smoothing a') =>
        coevaluation X E R a ≫ closingHom R a a' (X.mirrorState a) g := by
  have h := ArcDiagram.bijective_bend_comp_pairMap R
    (O := pairSmoothing X X.mirrored a (X.mirrorState a))
    (O' := pairSmoothing Y X.mirrored a' (X.mirrorState a)) (X.smoothingMirror a)
    (X.smoothingMirror a) E (isDrawable_closing s)
    (G := Cobordism.id (X.mirrored.smoothing (X.mirrorState a))) (isRenumbered_id _)
  exact (congrArg (fun k => Function.Bijective fun g : Cob3Dotl.of R (X.smoothing a) ⟶
      Cob3Dotl.of R (Y.smoothing a') =>
    coevaluation X E R a ≫ closingMap R (b := X.mirrorState a) g k)
    (Cob3Dotl.homMk_id R (X.mirrored.smoothing (X.mirrorState a)))).mp h

/-- **Homotopies are seen on closed diagrams.**  Let `f` be a family of morphisms between the
smoothings of `X` and of `Y`.  If `K` is a null-homotopy, over the dotted cobordisms, of the family
that `f` induces between `X` and `Y` joined to the mirror image of `X`, then `f` itself is
null-homotopic over the dotted cobordisms. -/
theorem exists_homotopy_of_closing
    (f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (ν : Fin (Fintype.card ((closing s).SubstLoop fun j =>
        (pieces X (fun _ : Fin 1 => X.mirrored) j).arcs)) ≃
      (closing s).SubstLoop fun j => (pieces X (fun _ : Fin 1 => X.mirrored) j).arcs)
    (ν' : Fin (Fintype.card ((closing s).SubstLoop fun j =>
        (pieces Y (fun _ : Fin 1 => X.mirrored) j).arcs)) ≃
      (closing s).SubstLoop fun j => (pieces Y (fun _ : Fin 1 => X.mirrored) j).arcs)
    (K : ∀ (a : ((closing s).wireAct (isDrawable_closing s)
          (pieces X fun _ : Fin 1 => X.mirrored)).State)
        (a' : ((closing s).wireAct (isDrawable_closing s)
          (pieces Y fun _ : Fin 1 => X.mirrored)).State),
      Cob3Dotl.of R (((closing s).wireAct (isDrawable_closing s)
          (pieces X fun _ : Fin 1 => X.mirrored)).smoothing a) ⟶
        Cob3Dotl.of R (((closing s).wireAct (isDrawable_closing s)
          (pieces Y fun _ : Fin 1 => X.mirrored)).smoothing a'))
    (hK : ∀ a a', cubeHeight a' + X.numNegative = cubeHeight a + Y.numNegative →
      Cob3l.toDottedHom R (wireActEntry (closing s) (isDrawable_closing s) f
          (fun _ : Fin 1 => X.mirrored) ν ν' a a') =
        ∑ b, dottedCubeEdge R _ a b ≫ K b a' + ∑ b', K a b' ≫ dottedCubeEdge R _ b' a') :
    ∃ H : ∀ (a : X.State) (a' : Y.State),
      Cob3Dotl.of R (X.smoothing a) ⟶ Cob3Dotl.of R (Y.smoothing a'),
    ∀ a a', cubeHeight a' + X.numNegative = cubeHeight a + Y.numNegative →
      Cob3l.toDottedHom R (f a a') = ∑ a₂, dottedCubeEdge R X.toTangleDiagram a a₂ ≫ H a₂ a' +
        ∑ a₂, H a a₂ ≫ dottedCubeEdge R Y.toTangleDiagram a₂ a' := by
  obtain ⟨h, hh⟩ := exists_pieces_homotopy (closing s) (isDrawable_closing s) f
    (fun _ : Fin 1 => X.mirrored) ν ν' (Cob3l.toDotted R _) K
  let E : Smoothing 0 := ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Fin 0⟩
  have : IsEmpty E.Loop := Fin.isEmpty
  have neg_one_pow_mul_self : ∀ n : ℕ, (-1 : ℤ) ^ n * (-1) ^ n = 1 := fun n => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  obtain ⟨σ, hσ, hσ'⟩ := exists_sign_mul_cubeSign_not (ι := X.Crossing) inferInstance
  refine exists_eq_sum_comp_add_sum_comp (x := fun a : X.State => Cob3Dotl.of R (X.smoothing a))
    (y := fun a' : Y.State => Cob3Dotl.of R (Y.smoothing a'))
    (P := fun a c => Cob3Dotl.of R ((closing s).smoothing
      (pairSmoothing X X.mirrored a (X.mirrorState c))))
    (Q := fun a' c => Cob3Dotl.of R ((closing s).smoothing
      (pairSmoothing Y X.mirrored a' (X.mirrorState c))))
    (E := Cob3Dotl.of R E)
    (fun a a₂ => dottedCubeEdge R X.toTangleDiagram a a₂)
    (fun a a₂ => dottedCubeEdge R Y.toTangleDiagram a a₂)
    (fun a a₂ c => closingMap R (dottedCubeEdge R X.toTangleDiagram a a₂) (𝟙 _))
    (fun a c c₂ => (-1 : ℤ) ^ cubeHeight a • closingMap R (𝟙 _)
      (dottedCubeEdge R X.mirrored.toTangleDiagram (X.mirrorState c) (X.mirrorState c₂)))
    (fun a a₂ c => closingMap R (dottedCubeEdge R Y.toTangleDiagram a a₂) (𝟙 _))
    (fun a c c₂ => (-1 : ℤ) ^ cubeHeight a • closingMap R (𝟙 _)
      (dottedCubeEdge R X.mirrored.toTangleDiagram (X.mirrorState c) (X.mirrorState c₂)))
    (fun a a' c => closingHom R a a' (X.mirrorState c))
    (fun a a' => (-1) ^ (cubeHeight a + cubeHeight a'))
    (fun a a₂ a' c g => ?_) (fun a a₂ a' c g => ?_) (fun a a' c c₂ g => ?_)
    (fun a => σ a • coevaluation X E R a) (fun a a' => ?_)
    (zsmul_coevaluation_comp_closingMap R E hσ')
    (fun a a' => cubeHeight a' + X.numNegative = cubeHeight a + Y.numNegative)
    (fun a => (-1) ^ ((X.numNegative + Y.numNegative) * cubeHeight (X.mirrorState a)))
    (fun a => neg_one_pow_mul_self _) (fun a a₂ a' haa' => ?_)
    (fun a a' => Cob3l.toDottedHom R (f a a'))
    (fun a c a' c' => entrySign (fun _ : Fin 1 => X.mirrored) (X.numNegative + Y.numNegative)
      (pairState a (X.mirrorState c)) • Cob3l.toDottedHom R ((closing s).coblMap
        (isDrawable_closing s) (actFamily f (fun _ : Fin 1 => X.mirrored)
          (pairState a (X.mirrorState c)) (pairState a' (X.mirrorState c')))))
    (fun a c a' c' => h (pairState a (X.mirrorState c)) (pairState a' (X.mirrorState c')))
    (fun a b a' hab => ?_) (fun a a' => ?_) (fun a b a' hba' => ?_)
  · rw [closingHom_apply, closingHom_apply, closingMap_comp, Category.comp_id]
  · rw [closingHom_apply, closingHom_apply, closingMap_comp, Category.comp_id]
  · rw [closingHom_apply, closingHom_apply, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      closingMap_comp, closingMap_comp, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id, smul_smul, pow_add, mul_right_comm, neg_one_pow_mul_self, one_mul]
  · have h1 : Function.Bijective fun x : Cob3Dotl.of R E ⟶ Cob3Dotl.of R ((closing s).smoothing
        (pairSmoothing Y X.mirrored a' (X.mirrorState a))) => σ a • x :=
      Function.Involutive.bijective fun x => by rw [smul_smul, hσ, one_smul]
    have h2 := h1.comp (bijective_coevaluation_comp_closingHom R E a a')
    exact (congrArg Function.Bijective (funext fun g => Preadditive.zsmul_comp _ _ _)).mpr h2
  · by_cases h1 : IsCubeEdge a a₂
    · have h2 := h1.2
      have h3 := ((isCubeEdge_mirrorState_iff a a₂).2 h1).2
      have h4 : (-1 : ℤ) ^ (cubeHeight a + cubeHeight a') =
          (-1) ^ (X.numNegative + Y.numNegative) := by
        have h5 : cubeHeight a + cubeHeight a' + 2 * X.numNegative =
          X.numNegative + Y.numNegative + 2 * cubeHeight a := by omega
        have h6 := congrArg (fun n => (-1 : ℤ) ^ n) h5
        simpa [pow_add, pow_mul] using h6
      refine Or.inr ?_
      rw [h2, h3, mul_add, mul_one, pow_add, ← h4, add_right_comm, pow_succ (-1 : ℤ)]
      ring
    · refine Or.inl ?_
      unfold dottedCubeEdge
      rw [cubeEdge_eq_zero _ _ h1, map_zero]
  · have h1 := ((closing s).isSlotAdditive_coblOp (isDrawable_closing s)).map_eq_zero
      (actFamily f (fun _ : Fin 1 => X.mirrored) (pairState a (X.mirrorState a))
        (pairState a' (X.mirrorState b))) 1
      (cubeDelta_of_ne (fun v => Cob3l.of (X.mirrored.smoothing v)) fun h =>
        hab ((mirrorStateEquiv X).injective h))
    exact (congrArg _ ((congrArg (Cob3l.toDottedHom R) h1).trans
      (Cob3l.toDottedHom R).map_zero)).trans (zsmul_zero _)
  · have h1 : entrySign (fun _ : Fin 1 => X.mirrored) (X.numNegative + Y.numNegative)
        (pairState a (X.mirrorState a)) =
        (-1) ^ ((X.numNegative + Y.numNegative) * cubeHeight (X.mirrorState a)) :=
      congrArg (fun n => (-1 : ℤ) ^ ((X.numNegative + Y.numNegative) * n))
        (Fintype.sum_unique (ι := Fin 1) _)
    have h2 := (closing s).toDottedHom_coblMap R (isDrawable_closing s)
      (O := pairSmoothing X X.mirrored a (X.mirrorState a))
      (O' := pairSmoothing Y X.mirrored a' (X.mirrorState a))
      (actFamily f (fun _ : Fin 1 => X.mirrored) (pairState a (X.mirrorState a))
        (pairState a' (X.mirrorState a)))
    have h3 : Cob3l.toDottedHom R (cubeDelta (fun v => Cob3l.of (X.mirrored.smoothing v))
        (X.mirrorState a) (X.mirrorState a)) = 𝟙 _ :=
      (congrArg (Cob3l.toDottedHom R) (cubeDelta_self _ _)).trans ((Cob3l.toDotted R _).map_id _)
    exact congrArg₂ (fun (n : ℤ) (x : Cob3Dotl.of R ((closing s).smoothing
      (pairSmoothing X X.mirrored a (X.mirrorState a))) ⟶ Cob3Dotl.of R ((closing s).smoothing
        (pairSmoothing Y X.mirrored a' (X.mirrorState a)))) => n • x) h1
      (h2.trans (congrArg (closingMap R (Cob3l.toDottedHom R (f a a'))) h3))
  · have h1 : ∀ (u : ∀ j, (pieces X (fun _ : Fin 1 => X.mirrored) j).State)
        (u' : ∀ j, (pieces Y (fun _ : Fin 1 => X.mirrored) j).State),
        ∑ j, cubeHeight (u' j) + X.numNegative = ∑ j, cubeHeight (u j) + Y.numNegative →
        entrySign (fun _ : Fin 1 => X.mirrored) (X.numNegative + Y.numNegative) u •
            (Cob3l.toDotted R _).map ((closing s).coblMap (isDrawable_closing s)
              (actFamily f (fun _ : Fin 1 => X.mirrored) u u')) =
          ∑ t, (Cob3l.toDotted R _).map (pieceEdge (closing s) (isDrawable_closing s)
              (fun _ : Fin 1 => X.mirrored) X u t) ≫ h t u' +
            ∑ t', h u t' ≫ (Cob3l.toDotted R _).map (pieceEdge (closing s) (isDrawable_closing s)
              (fun _ : Fin 1 => X.mirrored) Y t' u') := by
      intro u u' huu'
      obtain ⟨A, rfl⟩ := ((closing s).pieceStateEquiv (isDrawable_closing s)
        (pieces X fun _ : Fin 1 => X.mirrored)).surjective u
      obtain ⟨A', rfl⟩ := ((closing s).pieceStateEquiv (isDrawable_closing s)
        (pieces Y fun _ : Fin 1 => X.mirrored)).surjective u'
      refine hh A A' (hK A A' ?_)
      rw [(closing s).cubeHeight_eq_sum_pieceState (isDrawable_closing s)
        (pieces Y fun _ : Fin 1 => X.mirrored), (closing s).cubeHeight_eq_sum_pieceState
          (isDrawable_closing s) (pieces X fun _ : Fin 1 => X.mirrored)]
      exact huu'
    refine (h1 (pairState a (X.mirrorState a)) (pairState a' (X.mirrorState b)) ?_).trans
      (congrArg₂ (· + ·) ?_ ?_)
    · have h2 := cubeHeight_add_cubeHeight_mirrorState a
      have h3 := cubeHeight_add_cubeHeight_mirrorState b
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      change cubeHeight a' + cubeHeight (X.mirrorState b) + X.numNegative =
        cubeHeight a + cubeHeight (X.mirrorState a) + Y.numNegative
      omega
    · refine (sum_pairState a (X.mirrorState a) _ fun a₂ b₂ hab => ?_).trans (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun a₂ _ => ?_) ((Equiv.sum_comp (mirrorStateEquiv X) _).symm.trans
          (Finset.sum_congr rfl fun b₂ _ => ?_)))
      · have h2 := pieceEdge_eq_zero (closing s) (isDrawable_closing s)
          (fun _ : Fin 1 => X.mirrored) (L := X) (u := pairState a (X.mirrorState a))
          (t := pairState a₂ b₂) fun h' => eq_iff_ne_of_isCubeEdge h' hab
        rw [h2, Functor.map_zero, Limits.zero_comp]
      · exact congrArg (· ≫ h _ _) (toDottedHom_pieceEdge_head R a a₂ (X.mirrorState a))
      · exact congrArg (· ≫ h _ _)
          (toDottedHom_pieceEdge_tail R a (X.mirrorState a) (X.mirrorState b₂))
    · refine (sum_pairState a' (X.mirrorState b) _ fun a₂ b₂ hab => ?_).trans (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun a₂ _ => ?_) ((Equiv.sum_comp (mirrorStateEquiv X) _).symm.trans
          (Finset.sum_congr rfl fun b₂ _ => ?_)))
      · have h2 := pieceEdge_eq_zero (closing s) (isDrawable_closing s)
          (fun _ : Fin 1 => X.mirrored) (L := Y) (u := pairState a₂ b₂)
          (t := pairState a' (X.mirrorState b)) fun h' => eq_iff_ne_of_isCubeEdge h'
            (eq_comm.trans (hab.trans eq_comm))
        rw [h2, Functor.map_zero, Limits.comp_zero]
      · exact congrArg (h _ _ ≫ ·) (toDottedHom_pieceEdge_head R a₂ a' (X.mirrorState b))
      · exact congrArg (h _ _ ≫ ·)
          (toDottedHom_pieceEdge_tail R a' (X.mirrorState b₂) (X.mirrorState b))

end BarNatan
