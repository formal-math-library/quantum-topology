/-
The family of triangulations with smoothed coordinates.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Decorated.TensorData
import Canon.Lemmas.DefectTQFT.SmoothBord.EmptyDual
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.DualGluing
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothedDualSum
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedExistence

/-!
# The family of smoothed triangulations

The ordered triangulations with smoothed coordinates are the states of the closed manifolds, and the
decorated duals of the triangulated bordisms triangulate their classes.

## Main definitions and results

* `DefectTQFT.DualLabels.HasDualModels.family`: the family.
* `DefectTQFT.DualLabels.HasDualModels.tensorData`: its disjoint unions.
* `DefectTQFT.DualLabels.HasDualModels.triangulates_braiding`: the symmetry.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace DefectTQFT.DualLabels.HasDualModels

variable {m : ℕ} {L : Fin (m + 2) → Type u} {F : (adjacencyLevel.{u} (m + 1)).Maps L}
  {A : DualLabels L} (hA : A.HasDualModels F)

/-- The smoothed triangulations of closed manifolds and bordisms. -/
def family : TriangulationFamily (BordismB.ClosedOrientedManifold m) (DecoratedClosed F) where
  State := SmoothedTriangulation
  nonempty X := by
    obtain ⟨τ⟩ := nonempty_orderedTriangulation X
    exact ⟨τ.exists_smoothedTriangulation.choose⟩
  obj s := s.dual hA
  Triangulates {X Y} f s t φ := ∃ (W : BordismB X Y) (u : SmoothedBordism W s t),
    u.toBordismTriangulation.IsFull ∧ BordismB.Hom.mk W = f ∧ (u.dual hA).toHom = φ
  exists_triangulates {X Y} f s t := by
    obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
    obtain ⟨T, hT⟩ := exists_bordismTriangulation W s.toOrderedTriangulation
      t.toOrderedTriangulation
    obtain ⟨u, rfl⟩ := T.exists_smoothedBordism
    exact ⟨_, W, u, hT, rfl, rfl⟩
  comp := by
    rintro X Y Z f g s t r φ φ' ⟨W₁, u₁, h₁, rfl, rfl⟩ ⟨W₂, u₂, h₂, rfl, rfl⟩
    have hG := BordismB.isGluing_glue W₁ W₂
    obtain ⟨u, hu, e⟩ := SmoothedBordism.exists_comp hG u₁ u₂ h₁ h₂ hA
    exact ⟨_, u, hu, (BordismB.Hom.comp_eq_of_isComp
      ⟨W₁, W₂, _, _, _, rfl, rfl, rfl, hG⟩).symm, e⟩

variable {X Y Z X' Y' : BordismB.ClosedOrientedManifold m} {W : BordismB X Y} {W' : BordismB X' Y'}
  {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y} {s' : SmoothedTriangulation X'}
  {t' : SmoothedTriangulation Y'}

/-- The disjoint union of two triangulated bordisms has the product of their duals as dual. -/
theorem exists_tensor {u : SmoothedBordism W s t} {u' : SmoothedBordism W' s' t'}
    (hu : u.toBordismTriangulation.IsFull) (hu' : u'.toBordismTriangulation.IsFull) :
    ∃ v : SmoothedBordism (W.sum W') (s.sum s') (t.sum t'), v.toBordismTriangulation.IsFull ∧
      (v.dual hA).toHom = (s.dualSum s' hA).inv ≫ ((u.dual hA).toHom ⊗ₘ (u'.dual hA).toHom) ≫
        (t.dualSum t' hA).hom := by
  obtain ⟨h, v, hv, e⟩ := SmoothedBordism.exists_sum hA hu hu' (V := W.sum W') (r := t.sum t')
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) (fun _ => rfl) (fun _ => rfl)
    (EndIso.refl _ fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (Equiv.refl _)
    (strictMono_sumMap u.strictMono_inVertex u'.strictMono_inVertex)
    (strictMono_sumMap u.strictMono_outVertex u'.strictMono_outVertex)
    strictMono_inlV strictMono_inrV
  exact ⟨v, hv, e⟩

section Sum

variable (s : SmoothedTriangulation X) (t : SmoothedTriangulation Y)

/-- The coordinates of the first part, on it. -/
theorem sum_coord_inl_inlV (x : X.carrier) (v : Fin s.toTriangulation.numVertices) :
    (s.sum t).coord (.inl x) (inlV v) = s.coord x v :=
  strictMono_inlV.injective.extend_apply _ _ v

/-- The coordinates of the second part vanish on the first. -/
theorem sum_coord_inl_inrV (x : X.carrier) (v : Fin t.toTriangulation.numVertices) :
    (s.sum t).coord (.inl x) (inrV v) = 0 :=
  Function.extend_apply' _ _ _ fun ⟨_, h⟩ => inlV_ne_inrV _ _ h

/-- The coordinates of the first part vanish on the second. -/
theorem sum_coord_inr_inlV (y : Y.carrier) (v : Fin s.toTriangulation.numVertices) :
    (s.sum t).coord (.inr y) (inlV v) = 0 :=
  Function.extend_apply' _ _ _ fun ⟨_, h⟩ => inlV_ne_inrV _ _ h.symm

/-- The coordinates of the second part, on it. -/
theorem sum_coord_inr_inrV (y : Y.carrier) (v : Fin t.toTriangulation.numVertices) :
    (s.sum t).coord (.inr y) (inrV v) = t.coord y v :=
  strictMono_inrV.injective.extend_apply _ _ v

/-- Regrouping a disjoint union keeps the smoothed coordinates. -/
theorem sum_coord_assoc (r : SmoothedTriangulation Z) (x : (X.carrier ⊕ Y.carrier) ⊕ Z.carrier)
    (v : Fin ((s.toTriangulation.sum t.toTriangulation).sum r.toTriangulation).numVertices) :
    (s.sum (t.sum r)).coord (Equiv.sumAssoc _ _ _ x) (sumAssocEquiv _ _ _ v) =
      ((s.sum t).sum r).coord x v := by
  rcases exists_inlV_or_inrV v with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rcases exists_inlV_or_inrV v with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · refine (congrArg _ (sumAssocEquiv_inlV_inlV v)).trans ?_
      rcases x with (x | x) | x
      · exact (sum_coord_inl_inlV _ _ _ _).trans
          ((sum_coord_inl_inlV (s.sum t) r _ _).trans (sum_coord_inl_inlV _ _ _ _)).symm
      · exact (sum_coord_inr_inlV _ _ _ _).trans
          ((sum_coord_inl_inlV (s.sum t) r _ _).trans (sum_coord_inr_inlV _ _ _ _)).symm
      · exact (sum_coord_inr_inlV _ _ _ _).trans (sum_coord_inr_inlV (s.sum t) r _ _).symm
    · refine (congrArg _ (sumAssocEquiv_inlV_inrV v)).trans ?_
      rcases x with (x | x) | x
      · exact (sum_coord_inl_inrV _ _ _ _).trans
          ((sum_coord_inl_inlV (s.sum t) r _ _).trans (sum_coord_inl_inrV _ _ _ _)).symm
      · exact ((sum_coord_inr_inrV s (t.sum r) _ _).trans (sum_coord_inl_inlV _ _ _ _)).trans
          ((sum_coord_inl_inlV (s.sum t) r _ _).trans (sum_coord_inr_inrV _ _ _ _)).symm
      · exact ((sum_coord_inr_inrV s (t.sum r) _ _).trans (sum_coord_inr_inlV _ _ _ _)).trans
          (sum_coord_inr_inlV (s.sum t) r _ _).symm
  · refine (congrArg _ (sumAssocEquiv_inrV v)).trans ?_
    rcases x with (x | x) | x
    · exact (sum_coord_inl_inrV s (t.sum r) _ _).trans (sum_coord_inl_inrV (s.sum t) r _ _).symm
    · exact ((sum_coord_inr_inrV s (t.sum r) _ _).trans (sum_coord_inl_inrV _ _ _ _)).trans
        (sum_coord_inl_inrV (s.sum t) r _ _).symm
    · exact ((sum_coord_inr_inrV s (t.sum r) _ _).trans (sum_coord_inr_inrV _ _ _ _)).trans
        (sum_coord_inr_inrV (s.sum t) r _ _).symm

/-- Exchanging the parts of a disjoint union keeps the smoothed coordinates. -/
theorem sum_coord_swap (x : X.carrier ⊕ Y.carrier)
    (v : Fin (s.toTriangulation.sum t.toTriangulation).numVertices) :
    (s.sum t).coord x v = (t.sum s).coord x.swap (sumSwapEquiv _ _ v) := by
  rcases exists_inlV_or_inrV v with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · refine Eq.trans ?_ (congrArg _ (sumSwapEquiv_inlV v)).symm
    rcases x with x | x
    · exact (sum_coord_inl_inlV _ _ _ _).trans (sum_coord_inr_inrV _ _ _ _).symm
    · exact (sum_coord_inr_inlV _ _ _ _).trans (sum_coord_inl_inrV _ _ _ _).symm
  · refine Eq.trans ?_ (congrArg _ (sumSwapEquiv_inrV v)).symm
    rcases x with x | x
    · exact (sum_coord_inl_inrV _ _ _ _).trans (sum_coord_inr_inlV _ _ _ _).symm
    · exact (sum_coord_inr_inrV _ _ _ _).trans (sum_coord_inl_inlV _ _ _ _).symm

end Sum

/-- Every smoothed triangulation extends over the cylinder. -/
theorem exists_cylinder (s : SmoothedTriangulation X) :
    ∃ u : SmoothedBordism (BordismB.cylinder X) s s, u.toBordismTriangulation.IsFull := by
  obtain ⟨T, hT⟩ := exists_bordismTriangulation (BordismB.cylinder X) s.toOrderedTriangulation
    s.toOrderedTriangulation
  obtain ⟨u, rfl⟩ := T.exists_smoothedBordism
  exact ⟨u, hT⟩

/-- Some reassociated cylinders triangulate the associator. -/
theorem triangulates_associator (s : SmoothedTriangulation X) (t : SmoothedTriangulation Y)
    (r : SmoothedTriangulation Z) :
    ∃ c d e, hA.family.Triangulates (𝟙 X) s s c ∧ hA.family.Triangulates (𝟙 Y) t t d ∧
      hA.family.Triangulates (𝟙 Z) r r e ∧
      hA.family.Triangulates (α_ X Y Z).hom ((s.sum t).sum r) (s.sum (t.sum r))
      ((SmoothedTriangulation.dualSum (s.sum t) r hA).inv ≫ (s.dualSum t hA).inv ▷ r.dual hA ≫
        (α_ (s.dual hA) (t.dual hA) (r.dual hA)).hom ≫ (c ⊗ₘ (d ⊗ₘ e)) ≫
          s.dual hA ◁ (t.dualSum r hA).hom ≫ (s.dualSum (t.sum r) hA).hom) := by
  obtain ⟨F, hF⟩ := exists_cylinder s
  obtain ⟨G, hG⟩ := exists_cylinder t
  obtain ⟨H, hH⟩ := exists_cylinder r
  obtain ⟨v, hv, e⟩ := hA.exists_tensor hF hG
  obtain ⟨h, w, hw, e'⟩ := SmoothedBordism.exists_sum hA hv hH
    (V := (((BordismB.cylinder X).sum (BordismB.cylinder Y)).sum (BordismB.cylinder Z)).relabelOut
        (BordismB.ClosedOrientedManifold.sumAssoc X Y Z)
        (BordismB.ClosedOrientedManifold.preserves_sumAssoc X Y Z)) (r := s.sum (t.sum r))
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    (BordismB.ClosedOrientedManifold.sumAssoc X Y Z)
    (BordismB.ClosedOrientedManifold.preserves_sumAssoc X Y Z) (fun _ => rfl)
    (fun p => congrArg (fun y => (((BordismB.cylinder X).sum (BordismB.cylinder Y)).sum
      (BordismB.cylinder Z)).outCollar (p.1, y)) (Equiv.symm_apply_apply _ p.2).symm)
    ((sumAssocEndIso s.toTriangulation t.toTriangulation r.toTriangulation).symm
      (Equiv.sumAssoc _ _ _).symm (Equiv.symm_apply_apply _))
    (fun x => by rcases x with x | x | x <;> rfl) (fun x v => (congrArg₂ (s.sum (t.sum r)).coord
      (Equiv.apply_symm_apply (Equiv.sumAssoc _ _ _) x).symm
      (Equiv.apply_symm_apply (sumAssocEquiv _ _ _) v).symm).trans (sum_coord_assoc s t r _ _))
    (Equiv.refl _)
    (strictMono_sumMap v.strictMono_inVertex H.strictMono_inVertex)
    ((strictMono_sumMap v.strictMono_outVertex H.strictMono_outVertex).comp fun _ _ h => h)
    strictMono_inlV strictMono_inrV
  refine ⟨_, _, _, ⟨_, F, hF, rfl, rfl⟩, ⟨_, G, hG, rfl, rfl⟩, ⟨_, H, hH, rfl, rfl⟩, _, w, hw,
    mk_associator X Y Z, e'.trans (congrArg (_ ≫ ·) ?_)⟩
  rw [e]
  refine (congrArg (_ ≫ ·) (Category.comp_id _).symm).trans
    (tensorHom_comp_comp_eq _ _ _ _ _ _ (𝟙 _) _ _ ?_)
  rw [Category.comp_id]
  refine ((congrArg (· ≫ _) ((congrArg (DecoratedClosed.sumHom _)
    (DecoratedClosed.id_eq_homeoHom _)).trans (DecoratedClosed.sumHom_homeoHom _ _ _ _))).trans
      (DecoratedClosed.homeoHom_comp _ _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((congrArg (· ≫ _) ((congrArg (DecoratedClosed.sumHom · _)
    (DecoratedClosed.id_eq_homeoHom _)).trans (DecoratedClosed.sumHom_homeoHom _ _ _ _))).trans
      (DecoratedClosed.homeoHom_comp _ _ _ _))).symm
  refine Eq.trans ?_ (DecoratedClosed.homeoHom_comp _ _ _ _).symm
  exact DecoratedClosed.homeoHom_congr fun x => by rcases x with (x | x) | x <;> rfl

/-- A triangulation of the empty manifold. -/
def unitState : SmoothedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m)) :=
  (nonempty_orderedTriangulation _).some.exists_smoothedTriangulation.choose

section Empty

variable (s t : SmoothedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m)))

instance : IsEmpty (s.dual hA).carrier :=
  inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty m).carrier)

instance : IsEmpty (𝟙_ (DecoratedClosed F)).carrier :=
  inferInstanceAs (IsEmpty (DecoratedClosed.empty F).carrier)

/-- The dual of the empty manifold is the unit. -/
def unitIso : 𝟙_ (DecoratedClosed F) ≅ s.dual hA :=
  DecoratedClosed.homeoIso .empty ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

variable {s t}

/-- The dual of a bordism without points is the identity, up to the choice of its ends. -/
theorem toHom_dual_of_isEmpty {W : BordismB (𝟙_ (BordismB.ClosedOrientedManifold m))
      (𝟙_ (BordismB.ClosedOrientedManifold m))} [IsEmpty W.carrier] (u : SmoothedBordism W s t) :
    (u.dual hA).toHom = (hA.unitIso s).inv ≫ (hA.unitIso t).hom := by
  have : IsEmpty (u.dual hA).carrier := inferInstanceAs (IsEmpty W.carrier)
  have (e : (s.dual hA).carrier ≃ₜ (t.dual hA).carrier) (he) :
      IsEmpty (DecoratedBord.ofHomeo (M := s.dual hA) (N := t.dual hA) e he).carrier :=
    ⟨fun x => isEmptyElim x.1⟩
  exact (DecoratedBord.toHom_eq_of_isEmpty _ _).trans (DecoratedClosed.homeoHom_comp _ _ _ _).symm

end Empty

/-- The dual of a cylinder on the empty manifold is the identity. -/
theorem toHom_dual_unitState (u : SmoothedBordism
    (BordismB.cylinder (𝟙_ (BordismB.ClosedOrientedManifold m))) unitState unitState) :
    (u.dual hA).toHom = 𝟙 _ := by
  have : IsEmpty (BordismB.cylinder (𝟙_ (BordismB.ClosedOrientedManifold m))).carrier :=
    EmptyModel.isEmpty_cylinder m
  exact (hA.toHom_dual_of_isEmpty u).trans (Iso.inv_hom_id _)

/-- Some cylinder beside the empty state triangulates the left unitor. -/
theorem triangulates_leftUnitor (s : SmoothedTriangulation X) :
    ∃ c, hA.family.Triangulates (𝟙 X) s s c ∧
      hA.family.Triangulates (λ_ X).hom (unitState.sum s) s
      ((unitState.dualSum s hA).inv ≫ (hA.unitIso unitState).inv ▷ s.dual hA ≫
        (λ_ (s.dual hA)).hom ≫ c) := by
  obtain ⟨F, hF⟩ := exists_cylinder s
  obtain ⟨F₀, hF₀⟩ := exists_cylinder (unitState (m := m))
  have : IsEmpty (BordismB.ClosedOrientedManifold.empty m).carrier := inferInstance
  obtain ⟨h, w, hw, e⟩ := SmoothedBordism.exists_sum hA hF₀ hF
    (V := ((BordismB.cylinder (BordismB.ClosedOrientedManifold.empty m)).sum
      (BordismB.cylinder X)).relabelOut (BordismB.ClosedOrientedManifold.emptySum X)
        (BordismB.ClosedOrientedManifold.preserves_emptySum X)) (r := s)
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    (BordismB.ClosedOrientedManifold.emptySum X)
    (BordismB.ClosedOrientedManifold.preserves_emptySum X) (fun _ => rfl)
    (fun p => congrArg (fun y => ((BordismB.cylinder (BordismB.ClosedOrientedManifold.empty m)).sum
      (BordismB.cylinder X)).outCollar (p.1, y))
        ((BordismB.ClosedOrientedManifold.emptySum X).symm_apply_apply p.2).symm)
    (emptySumEndIso _ _) (fun _ => rfl) (fun x v => (sum_coord_inr_inrV unitState s x v).symm)
    (Equiv.refl _) (strictMono_sumMap F₀.strictMono_inVertex F.strictMono_inVertex)
    ((strictMono_sumMap F₀.strictMono_outVertex F.strictMono_outVertex).comp strictMono_inrV)
    strictMono_inlV strictMono_inrV
  refine ⟨_, ⟨_, F, hF, rfl, rfl⟩, _, w, hw, mk_leftUnitor X, e.trans (congrArg (_ ≫ ·) ?_)⟩
  rw [hA.toHom_dual_unitState, id_tensorHom]
  have he : DecoratedClosed.homeoHom (N := s.dual hA) _ h =
      (hA.unitIso unitState).inv ▷ s.dual hA ≫ (λ_ (s.dual hA)).hom := by
    refine Eq.trans ?_ ((congrArg (· ≫ _) ((congrArg (DecoratedClosed.sumHom _)
      (DecoratedClosed.id_eq_homeoHom _)).trans (DecoratedClosed.sumHom_homeoHom _ _ _ _))).trans
        (DecoratedClosed.homeoHom_comp _ _ _ _)).symm
    exact DecoratedClosed.homeoHom_congr fun x => by
      rcases x with x | x
      exacts [isEmptyElim (show (BordismB.ClosedOrientedManifold.empty m).carrier from x), rfl]
  exact (congrArg (_ ≫ ·) he).trans ((whisker_exchange_assoc _ _ _).trans
    (congrArg (_ ≫ ·) (leftUnitor_naturality _)))

/-- Some cylinder beside the empty state triangulates the right unitor. -/
theorem triangulates_rightUnitor (s : SmoothedTriangulation X) :
    ∃ c, hA.family.Triangulates (𝟙 X) s s c ∧
      hA.family.Triangulates (ρ_ X).hom (s.sum unitState) s
      ((s.dualSum unitState hA).inv ≫ s.dual hA ◁ (hA.unitIso unitState).inv ≫
        (ρ_ (s.dual hA)).hom ≫ c) := by
  obtain ⟨F, hF⟩ := exists_cylinder s
  obtain ⟨F₀, hF₀⟩ := exists_cylinder (unitState (m := m))
  have : IsEmpty (BordismB.ClosedOrientedManifold.empty m).carrier := inferInstance
  obtain ⟨h, w, hw, e⟩ := SmoothedBordism.exists_sum hA hF hF₀
    (V := ((BordismB.cylinder X).sum
      (BordismB.cylinder (BordismB.ClosedOrientedManifold.empty m))).relabelOut
        (BordismB.ClosedOrientedManifold.sumEmpty X)
        (BordismB.ClosedOrientedManifold.preserves_sumEmpty X)) (r := s)
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    (BordismB.ClosedOrientedManifold.sumEmpty X)
    (BordismB.ClosedOrientedManifold.preserves_sumEmpty X) (fun _ => rfl)
    (fun p => congrArg (fun y => ((BordismB.cylinder X).sum
      (BordismB.cylinder (BordismB.ClosedOrientedManifold.empty m))).outCollar (p.1, y))
        ((BordismB.ClosedOrientedManifold.sumEmpty X).symm_apply_apply p.2).symm)
    (sumEmptyEndIso _ _) (fun _ => rfl) (fun x v => (sum_coord_inl_inlV s unitState x v).symm)
    (Equiv.refl _) (strictMono_sumMap F.strictMono_inVertex F₀.strictMono_inVertex)
    ((strictMono_sumMap F.strictMono_outVertex F₀.strictMono_outVertex).comp strictMono_inlV)
    strictMono_inlV strictMono_inrV
  refine ⟨_, ⟨_, F, hF, rfl, rfl⟩, _, w, hw, mk_rightUnitor X, e.trans (congrArg (_ ≫ ·) ?_)⟩
  rw [hA.toHom_dual_unitState, tensorHom_id]
  have he : DecoratedClosed.homeoHom (N := s.dual hA) _ h =
      s.dual hA ◁ (hA.unitIso unitState).inv ≫ (ρ_ (s.dual hA)).hom := by
    refine Eq.trans ?_ ((congrArg (· ≫ _) ((congrArg (DecoratedClosed.sumHom · _)
      (DecoratedClosed.id_eq_homeoHom _)).trans (DecoratedClosed.sumHom_homeoHom _ _ _ _))).trans
        (DecoratedClosed.homeoHom_comp _ _ _ _)).symm
    exact DecoratedClosed.homeoHom_congr fun x => by
      rcases x with x | x
      exacts [rfl, isEmptyElim (show (BordismB.ClosedOrientedManifold.empty m).carrier from x)]
  exact (congrArg (_ ≫ ·) he).trans ((whisker_exchange_assoc _ _ _).symm.trans
    (congrArg (_ ≫ ·) (rightUnitor_naturality _)))

/-- Disjoint union of smoothed triangulations and the empty triangulation. -/
def tensorData : hA.family.TensorData where
  unit := unitState
  tensor s t := s.sum t
  εIso := hA.unitIso unitState
  μIso s t := s.dualSum t hA
  triangulates_unit := by
    obtain ⟨u, hu⟩ := exists_cylinder (unitState (m := m))
    exact ⟨_, u, hu, rfl, hA.toHom_dual_unitState u⟩
  triangulates_tensor := by
    rintro X Y X' Y' f g s t s' t' φ φ' ⟨W, u, hu, rfl, rfl⟩ ⟨W', u', hu', rfl, rfl⟩
    obtain ⟨v, hv, e⟩ := hA.exists_tensor hu hu'
    exact ⟨_, v, hv, rfl, e⟩
  triangulates_associator := hA.triangulates_associator
  triangulates_leftUnitor := hA.triangulates_leftUnitor
  triangulates_rightUnitor := hA.triangulates_rightUnitor

open scoped Manifold ContDiff in
/-- The disjoint union of two triangulated cylinders, renumbered and with another outgoing end. -/
theorem exists_relabelOut {T : BordismTriangulation (BordismB.cylinder X) s.toOrderedTriangulation
      s.toOrderedTriangulation} {T' : BordismTriangulation (BordismB.cylinder Y)
      t.toOrderedTriangulation t.toOrderedTriangulation} (hT : T.IsFull) (hT' : T'.IsFull)
    {r : SmoothedTriangulation Z} (g : (X.sum Y).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Z.carrier)
    (hg : (X.sum Y).orientation.Preserves Z.orientation g)
    {φ : Z.carrier → (X.sum Y).carrier}
    (E : EndIso r.toTriangulation (s.sum t).toTriangulation φ) (hφ : ∀ x, g.symm x = φ x)
    (hE : ∀ x v, r.coord x v = (s.sum t).coord (φ x) (E.e v)) {n : ℕ}
    (σ : Fin (T.toTriangulation.sum T'.toTriangulation).numVertices ≃ Fin n)
    (hσ₀ : StrictMono fun v => σ (sumMap T.inVertex T'.inVertex v))
    (hσ₁ : StrictMono fun v => σ (sumMap T.outVertex T'.outVertex (E.e v)))
    (hl : StrictMono fun v => σ (inlV v)) (hr : StrictMono fun v => σ (inrV v)) :
    ∃ (h : DecoratedClosed.IsIso ((s.dual hA).sum (t.dual hA)) (r.dual hA) g.toHomeomorph) (c : _)
      (d : _), hA.family.Triangulates (𝟙 X) s s c ∧ hA.family.Triangulates (𝟙 Y) t t d ∧
      hA.family.Triangulates (BordismB.Hom.mk (((BordismB.cylinder X).sum
        (BordismB.cylinder Y)).relabelOut g hg) : X ⊗ Y ⟶ Z) (s.sum t) r
          ((s.dualSum t hA).inv ≫ (c ⊗ₘ d) ≫ DecoratedClosed.homeoHom _ h) := by
  obtain ⟨u, rfl⟩ := T.exists_smoothedBordism
  obtain ⟨u', rfl⟩ := T'.exists_smoothedBordism
  obtain ⟨h, v, hv, e⟩ := SmoothedBordism.exists_sum hA hT hT'
    (V := ((BordismB.cylinder X).sum (BordismB.cylinder Y)).relabelOut g hg) (r := r)
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) g hg (fun _ => rfl)
    (fun p => congrArg (fun y => ((BordismB.cylinder X).sum (BordismB.cylinder Y)).outCollar
      (p.1, y)) (g.symm_apply_apply p.2).symm) E hφ hE σ hσ₀ hσ₁ hl hr
  exact ⟨h, _, _, ⟨_, u, hT, rfl, rfl⟩, ⟨_, u', hT', rfl, rfl⟩, _, v, hv, rfl, e⟩

/-- Some cylinders composed with the symmetry triangulate the symmetry. -/
theorem triangulates_braiding (s : SmoothedTriangulation X) (t : SmoothedTriangulation Y) :
    ∃ c d, hA.family.Triangulates (𝟙 X) s s c ∧ hA.family.Triangulates (𝟙 Y) t t d ∧
      hA.family.Triangulates (β_ X Y).hom (s.sum t) (t.sum s) ((s.dualSum t hA).inv ≫
        (β_ (s.dual hA) (t.dual hA)).hom ≫ (d ⊗ₘ c) ≫ (t.dualSum s hA).hom) := by
  obtain ⟨F₁⟩ := exists_triangulation_fullEnds (BordismB.cylinder X) s.isOfClass s.isOfClass
  obtain ⟨F₂⟩ := exists_triangulation_fullEnds (BordismB.cylinder Y) t.isOfClass t.isOfClass
  have hsw : ∀ a : Fin s.toTriangulation.numVertices,
      (sumSwapEndIso t.toTriangulation s.toTriangulation).e.symm (inlV a) = inrV a :=
    fun a => (Equiv.symm_apply_eq _).2 (sumSwapEquiv_inrV a).symm
  have hsw' : ∀ a : Fin t.toTriangulation.numVertices,
      (sumSwapEndIso t.toTriangulation s.toTriangulation).e.symm (inrV a) = inlV a :=
    fun a => (Equiv.symm_apply_eq _).2 (sumSwapEquiv_inlV a).symm
  obtain ⟨A₁, A₂, σ, s₀, s₁, sl, sr⟩ := F₁.exists_renumber_sum F₂ (Equiv.refl _)
    (sumSwapEndIso t.toTriangulation s.toTriangulation).e strictMono_inlV strictMono_inrV
    (fun a b hab => (hsw a).trans_lt ((strictMono_inrV hab).trans_eq (hsw b).symm))
    (fun a b hab => (hsw' a).trans_lt ((strictMono_inlV hab).trans_eq (hsw' b).symm))
  obtain ⟨h, c, d, hc, hd, e⟩ := hA.exists_relabelOut (r := t.sum s)
    (A₁.isFull_toBordismTriangulation (τ₁ := s.toOrderedTriangulation)
      (τ₂ := s.toOrderedTriangulation))
    (A₂.isFull_toBordismTriangulation (τ₁ := t.toOrderedTriangulation)
      (τ₂ := t.toOrderedTriangulation)) (BordismB.ClosedOrientedManifold.sumComm X Y)
    (BordismB.ClosedOrientedManifold.preserves_sumComm X Y)
    (sumSwapEndIso t.toTriangulation s.toTriangulation)
    (fun x => by rcases x with x | x <;> rfl) (sum_coord_swap t s) σ s₀ s₁ sl sr
  refine ⟨c, d, hc, hd, ?_⟩
  have he : DecoratedClosed.homeoHom (N := (t.sum s).dual hA) _ h =
      (β_ (s.dual hA) (t.dual hA)).hom ≫ (t.dualSum s hA).hom := by
    refine Eq.trans ?_ (DecoratedClosed.homeoHom_comp _ _ _ _).symm
    exact DecoratedClosed.homeoHom_congr fun x => by rcases x with x | x <;> rfl
  exact (congrArg₂ (fun f φ => hA.family.Triangulates (X := X ⊗ Y) (Y := Y ⊗ X) f (s.sum t)
    (t.sum s) φ) (mk_braiding X Y) (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) he).trans
      (BraidedCategory.braiding_naturality_assoc _ _ _)))).mp e

end DefectTQFT.DualLabels.HasDualModels

end
