/-
Composing in two stages with the holes and the closed curves of the result named in any way.
-/
import Canon.Lemmas.BarNatan.Assembly.NestCurves
import Canon.Lemmas.BarNatan.PlanarOperationAssoc

/-!
# Composing in two stages

The diagram obtained by placing diagrams `E i` into the holes of `D`, its holes named along a
bijection `τ` and its closed curves along a bijection `ε`, composes smoothings and morphisms as the
`E i` and `D` do in two stages, up to a renaming of the loops that keeps the curves.

## Main definitions and results

* `BarNatan.ArcDiagram.reindexJoint`: the curves of the result.
* `BarNatan.ArcDiagram.nestRenaming`: the renaming of the loops.
* `BarNatan.ArcDiagram.nestRenaming_outer`, `BarNatan.ArcDiagram.nestRenaming_middle`,
  `BarNatan.ArcDiagram.nestRenaming_inner`: it keeps the curves.
* `BarNatan.ArcDiagram.coblMap_comp_nestRenaming`: it is natural in the morphisms.
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

variable {k : ℕ} {ι : Type} {ks : ι → ℕ} [Fintype ι] [DecidableEq ι]

section Rename

variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] (τ : ι ≃ ι') (X : ArcDiagram ι ks k)
  (hX : X.IsDrawable) (O : ∀ i, Smoothing (ks i))

/-- Renaming the holes keeps the curve through every marked point. -/
theorem reindexIso_curveAt (hX' : (X.reindex τ).IsDrawable)
    (z : SubstEnd ι' (fun j => ks (τ.symm j)) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (reindexIso τ X O).curve (((X.reindex τ).smoothingJoint hX' fun j => O (τ.symm j)).curveAt z) =
      (X.smoothingJoint hX O).curveAt (reindexSubstEnd τ z) := by
  refine curve_curveAt hX' hX (reindexIso τ X O) (reindexSubstEnd τ) (fun {z z'} h => ?_)
    (fun _ => rfl) (fun γ z hz => ⟨_, rfl, ?_⟩) z
  · exact (curveSetoid_equiv_iff _ _ _ _ (reindexSubstEnd τ) (reindexSubstEnd_substArc τ X O)
      (reindexSubstEnd_substSeam τ) z z').2 h
  · exact (mk_eq_closedCurveEquiv_iff _ _ _ _ (reindexSubstEnd τ) (reindexSubstEnd_substArc τ X O)
      (reindexSubstEnd_substSeam τ) z γ).2 hz

/-- Renumbering the closed arcs keeps the curve through every marked point. -/
theorem loopPermIso_curveAt (π : Equiv.Perm (Fin X.loops))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (X.loopPermIso π O).curve ((X.smoothingJoint hX O).curveAt z) =
      (X.smoothingJoint hX O).curveAt z :=
  curve_curveAt hX hX (X.loopPermIso π O) id (fun h => h) (fun _ => rfl)
    (fun γ _ hz => ⟨γ, rfl, hz⟩) z

end Rename

variable {κ : ι → Type} {ls : ∀ i, κ i → ℕ} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] (τ : (Σ i, κ i) ≃ ι')
  (ε : (Fin D.loops ⊕ Σ i, Fin (E i).loops) ⊕ SubstLoop D E ≃ Fin (D.subst E).loops)

/-- The curves of the diagram obtained by placing the `E i` into the holes of `D`, with its holes
named along `τ` and its closed curves along `ε`. -/
def reindexJoint : Joint D E (fun i => Fin (E i).loops) ((D.subst E).reindex τ).pair
    (Fin (D.subst E).loops) where
  inc := fun x => substIncl (reindexEndSymm τ x)
  inc_injective := fun x y h => by
    have h' := congrArg (reindexEnd τ) (substIncl_injective h)
    rwa [reindexEnd_reindexEndSymm, reindexEnd_reindexEndSymm] at h'
  seam_inc := fun _ => substSeam_substIncl _
  exists_inc := fun _ h => by
    obtain ⟨x, rfl⟩ := exists_substIncl_eq h
    exact ⟨reindexEnd τ x, congrArg substIncl (reindexEndSymm_reindexEnd τ x)⟩
  inc_pair := fun x => (congrArg substIncl (reindexEndSymm_reindexEnd τ _)).trans
    (substIncl_subst_pair D E _)
  label := ε

variable (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable)

include hD hE in
theorem isDrawable_reindex_subst : ((D.subst E).reindex τ).IsDrawable :=
  (isDrawable_reindex τ _).2 (hD.subst hE)

/-- The renaming of the loops from a smoothing composed by the diagram with its holes named along
`τ` and its closed curves along `ε` to the smoothing composed in two stages. -/
noncomputable def nestRenaming (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) :
    (((D.subst E).reindex τ).smoothing fun c => O (τ.symm c)).Iso (D.nestedSmoothing E O) :=
  (reindexIso τ (D.subst E) O).trans
    (((D.subst E).loopPermIso (ε.symm.trans (D.nestLabel E)) O).trans
      (nestIso D E (fun i => (hE i).smoothing_pair) hD.smoothing_pair
        (hD.subst hE).smoothing_pair O).symm)

section Curve

variable (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))

theorem nestRenaming_curve_eq (c c')
    (h : ((D.subst E).loopPermIso (ε.symm.trans (D.nestLabel E)) O).curve
      ((reindexIso τ (D.subst E) O).curve c) =
      (nestIso D E (fun i => (hE i).smoothing_pair) hD.smoothing_pair
        (hD.subst hE).smoothing_pair O).curve c') :
    (D.nestRenaming E τ ε hD hE O).curve c = c' := by
  unfold nestRenaming
  rw [Smoothing.Iso.curve_trans, Smoothing.Iso.curve_trans, h, Smoothing.Iso.curve_symm_curve]

/-- The renaming of the holes and the renumbering of the closed arcs on the curve through a marked
point of `D` or of an `E i`. -/
theorem loopPermIso_reindexIso_curveAt (z : SubstEnd ι ks k κ ls) :
    ((D.subst E).loopPermIso (ε.symm.trans (D.nestLabel E)) O).curve
      ((reindexIso τ (D.subst E) O).curve
        ((((D.subst E).reindex τ).smoothingJoint (D.isDrawable_reindex_subst E τ hD hE) _).outer
          ((D.reindexJoint E τ ε).curveAt z))) =
      ((D.subst E).smoothingJoint (hD.subst hE) O).outer
        ((D.substJoint E (D.nestLabel E)).curveAt z) := by
  rcases (D.reindexJoint E τ ε).curveAt_cases z with ⟨x, hz, h⟩ | ⟨γ, hz, h⟩
  · rw [h, ← (D.substJoint E (D.nestLabel E)).curveAt_congr hz]
    show _ = ((D.subst E).smoothingJoint (hD.subst hE) O).outer
      ((D.substJoint E (D.nestLabel E)).curveAt (substIncl (reindexEndSymm τ x)))
    rw [show (D.substJoint E (D.nestLabel E)).curveAt (substIncl (reindexEndSymm τ x)) =
      Curves.thru (reindexEndSymm τ x) from (D.substJoint E (D.nestLabel E)).curveAt_inc _]
    refine (congrArg _ (reindexIso_curveAt τ (D.subst E) (hD.subst hE) O _ (Sum.inl x))).trans ?_
    refine (loopPermIso_curveAt (D.subst E) (hD.subst hE) O _ _).trans ?_
    rcases x with q | ⟨c, p⟩ <;> rfl
  · rw [h, (D.substJoint E (D.nestLabel E)).curveAt_of_mk_eq hz]
    show Curves.closed (Sum.inl (D.nestLabel E (ε.symm (ε (Sum.inr γ))))) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- The renaming of the loops keeps the curves of `D`. -/
theorem nestRenaming_outer (c : Curves D.pair (Fin D.loops)) :
    (D.nestRenaming E τ ε hD hE O).curve
      ((((D.subst E).reindex τ).smoothingJoint (D.isDrawable_reindex_subst E τ hD hE) _).outer
        ((D.reindexJoint E τ ε).outer c)) = (D.smoothingJoint hD _).outer c := by
  refine D.nestRenaming_curve_eq E τ ε hD hE O _ _
    (Eq.trans ?_ (nestIso_outer D E hD hE O c).symm)
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · exact D.loopPermIso_reindexIso_curveAt E τ ε hD hE O (Sum.inl x)
  · show Curves.closed (Sum.inl (D.nestLabel E (ε.symm (ε (Sum.inl (Sum.inl l)))))) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- The renaming of the loops keeps the curves of the `E i`. -/
theorem nestRenaming_middle (i : ι) (c : Curves (E i).pair (Fin (E i).loops)) :
    (D.nestRenaming E τ ε hD hE O).curve
      ((((D.subst E).reindex τ).smoothingJoint (D.isDrawable_reindex_subst E τ hD hE) _).outer
        ((D.reindexJoint E τ ε).inner ⟨i, c⟩)) =
      (D.smoothingJoint hD _).inner ⟨i, ((E i).smoothingJoint (hE i) _).outer c⟩ := by
  refine D.nestRenaming_curve_eq E τ ε hD hE O _ _
    (Eq.trans ?_ (nestIso_middle D E hD hE O i c).symm)
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · exact D.loopPermIso_reindexIso_curveAt E τ ε hD hE O (Sum.inr ⟨i, x⟩)
  · show Curves.closed (Sum.inl (D.nestLabel E (ε.symm (ε (Sum.inl (Sum.inr ⟨i, l⟩)))))) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- The renaming of the loops keeps the curves of the smoothings. -/
theorem nestRenaming_inner (c : ι') (x : (O (τ.symm c)).Curve) :
    (D.nestRenaming E τ ε hD hE O).curve
      ((((D.subst E).reindex τ).smoothingJoint (D.isDrawable_reindex_subst E τ hD hE)
        fun c => O (τ.symm c)).inner ⟨c, x⟩) =
      (D.smoothingJoint hD fun i => (E i).smoothing fun j => O ⟨i, j⟩).inner
        ⟨(τ.symm c).1, ((E (τ.symm c).1).smoothingJoint (hE _) fun j => O ⟨_, j⟩).inner
          ⟨(τ.symm c).2, x⟩⟩ := by
  refine D.nestRenaming_curve_eq E τ ε hD hE O _ _
    (Eq.trans ?_ (nestIso_inner D E hD hE O (τ.symm c).1 (τ.symm c).2 x).symm)
  rcases x.exists_rep with ⟨q, rfl⟩ | ⟨l, rfl⟩
  · exact (congrArg _ (reindexIso_curveAt τ (D.subst E) (hD.subst hE) O
      (D.isDrawable_reindex_subst E τ hD hE) (Sum.inr ⟨c, Sum.inl q⟩))).trans
      (loopPermIso_curveAt (D.subst E) (hD.subst hE) O _ _)
  · rfl

end Curve

section Natural

variable {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)}

/-- The cobordism composed in two stages is the one composed by the diagram with its holes named
along `τ`, with the loops renamed. -/
theorem nestedMap_eq_transport_nestRenaming (C : ∀ x, Cobordism (O x) (O' x)) :
    D.nestedMap E C = (((D.subst E).reindex τ).map fun c => C (τ.symm c)).transport
      (D.nestRenaming E τ ε hD hE O) (D.nestRenaming E τ ε hD hE O') := by
  have h1 : (((D.subst E).reindex τ).map fun c => C (τ.symm c)).transport
      (reindexIso τ (D.subst E) O) (reindexIso τ (D.subst E) O') = (D.subst E).map C := by
    rw [reindex_map_eq_transport, Cobordism.transport_transport, Smoothing.Iso.symm_trans,
      Smoothing.Iso.symm_trans, Cobordism.transport_refl]
  have h2 := subst_map_eq_transport_nestIso D E hD hE C
  unfold nestRenaming
  rw [← Cobordism.transport_transport, h1, ← Cobordism.transport_transport,
    ← map_eq_transport_loopPermIso, h2, Cobordism.transport_transport, Smoothing.Iso.trans_symm,
    Smoothing.Iso.trans_symm, Cobordism.transport_refl]

/-- **Composing in two stages is natural**: the renamings of the loops carry the morphism composed
by the diagram with its holes named along `τ` to the morphism composed in two stages. -/
theorem coblMap_comp_nestRenaming (φ : ∀ x, Cob3l.of (O x) ⟶ Cob3l.of (O' x)) :
    ((D.subst E).reindex τ).coblMap (D.isDrawable_reindex_subst E τ hD hE)
        (X := fun c => Cob3l.of (O (τ.symm c))) (Y := fun c => Cob3l.of (O' (τ.symm c)))
        (fun c => φ (τ.symm c)) ≫ Cob3l.homMk (Cobordism.ofIso (D.nestRenaming E τ ε hD hE O')) =
      Cob3l.homMk (Cobordism.ofIso (D.nestRenaming E τ ε hD hE O)) ≫
        D.coblMap hD (X := fun i => Cob3l.of ((E i).smoothing fun j => O ⟨i, j⟩))
          (Y := fun i => Cob3l.of ((E i).smoothing fun j => O' ⟨i, j⟩))
          (fun i => (E i).coblMap (hE i) (X := fun j => Cob3l.of (O ⟨i, j⟩))
            (Y := fun j => Cob3l.of (O' ⟨i, j⟩)) fun j => φ ⟨i, j⟩) := by
  let G : (∀ x : Σ i, κ i, Cob3l (ls x.1 x.2)) ⥤ Cob3l k :=
    Functor.pi' (fun c => Pi.eval (fun x : Σ i, κ i => Cob3l (ls x.1 x.2)) (τ.symm c)) ⋙
      ((D.subst E).reindex τ).coblOp (D.isDrawable_reindex_subst E τ hD hE)
  have hG : IsSlotAdditive G := by
    intro X Y f x g h
    obtain ⟨c, rfl⟩ := τ.symm.surjective x
    have key : ∀ g' : X (τ.symm c) ⟶ Y (τ.symm c), G.map (Function.update f (τ.symm c) g' : X ⟶ Y) =
        (((D.subst E).reindex τ).coblOp (D.isDrawable_reindex_subst E τ hD hE)).map
          (X := fun c => X (τ.symm c)) (Y := fun c => Y (τ.symm c))
          (Function.update (fun c => f (τ.symm c)) c g') := fun g' =>
      congrArg (((D.subst E).reindex τ).coblOp (D.isDrawable_reindex_subst E τ hD hE)).map
        (Function.update_comp_eq_of_injective' f τ.symm.injective c g')
    rw [key, key, key]
    exact ((D.subst E).reindex τ).isSlotAdditive_coblOp _ _ _ _ _ _ _
  refine Cob3l.naturality_of_homMk (G := G) (G' := D.coblNested hD E hE) hG
    (D.isSlotAdditive_coblNested hD E hE)
    (fun X => Cob3l.homMk (Cobordism.ofIso (D.nestRenaming E τ ε hD hE fun x => (X x).smoothing)))
    (fun P P' C => ?_) (X := fun x => Cob3l.of (O x)) (Y := fun x => Cob3l.of (O' x)) φ
  have h1 : G.map (X := fun x => Cob3l.of (P x)) (Y := fun x => Cob3l.of (P' x))
      (fun x => Cob3l.homMk (C x)) =
      Cob3l.homMk (((D.subst E).reindex τ).map fun c => C (τ.symm c)) :=
    ((D.subst E).reindex τ).coblOp_map (D.isDrawable_reindex_subst E τ hD hE)
      fun c => C (τ.symm c)
  have h2 : (D.coblNested hD E hE).map (X := fun x => Cob3l.of (P x))
      (Y := fun x => Cob3l.of (P' x)) (fun x => Cob3l.homMk (C x)) =
      Cob3l.homMk (D.nestedMap E C) := by
    refine Eq.trans (congrArg (fun φ : ∀ i, Cob3l.of ((E i).smoothing fun j => P ⟨i, j⟩) ⟶
      Cob3l.of ((E i).smoothing fun j => P' ⟨i, j⟩) => (D.coblOp hD).map
        (X := fun i => Cob3l.of ((E i).smoothing fun j => P ⟨i, j⟩))
        (Y := fun i => Cob3l.of ((E i).smoothing fun j => P' ⟨i, j⟩)) φ)
      (funext fun i => (E i).coblOp_map (hE i) fun j => C ⟨i, j⟩)) ?_
    exact D.coblOp_map hD fun i => (E i).map fun j => C ⟨i, j⟩
  exact (congrArg (· ≫ Cob3l.homMk (Cobordism.ofIso (D.nestRenaming E τ ε hD hE P'))) h1).trans
    ((Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk (Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _
      (D.nestedMap_eq_transport_nestRenaming E τ ε hD hE C)).symm).trans
        ((Cob3l.homMk_comp _ _).symm.trans (congrArg
          (Cob3l.homMk (Cobordism.ofIso (D.nestRenaming E τ ε hD hE P)) ≫ ·) h2.symm))))

end Natural

end ArcDiagram

end BarNatan
