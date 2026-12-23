import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.Rectification.FibreTransport
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal

/-!
# The fat slice and the slice over a vertex

Over a quasicategory the slice over a vertex and the fat slice over it are homotopy equivalent
over the base.  So on the parts over a subcomplex a cocone whose diagram comes from the subcomplex
is a colimit cocone on the fat slice as soon as it restricts to one on the slice.

## Main definitions and results

* `InfinityCat.altSliceOver.ofSlim`, the comparison.
* `InfinityCat.altSliceOver.exists_inverse_ofSlim`.
* `InfinityCat.altSliceOver.isColimitCylinder_preimage_iff`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Canon (IsHomotopic)

noncomputable section

namespace SSet.IsColimitCylinder

variable {K K' X : SSet.{u}} [Quasicategory X]

/-- A cocone restricted along homotopic maps has the same colimit if its diagram inverts the
tracks of the homotopy. -/
theorem precomp_iff_of_homotopy {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₁ ≫ k = SSet.const z)
    (H : K' ⊗ Δ[1] ⟶ K)
    (hH : ∀ x, IsEquivalenceEdge_o (Edge.mk'
      ((ι₀ ≫ k).app (op ⦋1⦌) (H.app _ (K'.σ 0 x, stdSimplex.objMk₁ 1))))) :
    IsColimitCylinder ((ι₀ ≫ H) ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder ((ι₁ ≫ H) ▷ Δ[1] ≫ k) z := by
  let D : (K' ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ H) (fst _ _ ≫ snd _ _)
  let L : Homotopy ((ι₀ ≫ H) ▷ Δ[1] ≫ k) ((ι₁ ≫ H) ▷ Δ[1] ≫ k) := Homotopy.ofCylinder (D ≫ k)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  have hconst : ∀ e : K _⦋1⦌, (SSet.const z : K ⟶ X).app (op ⦋1⦌) e = X.σ 0 z := fun _ =>
    congrArg (fun θ => X.map θ z) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have hend : ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ yonedaEquiv.symm (Edge.id z).edge := by
    have e : ι₁ ▷ Δ[1] ≫ D = H ≫ ι₁ :=
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
    show ι₁ ▷ Δ[1] ≫ D ≫ k = _
    rw [reassoc_of% e, hk, comp_const]
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_
    show X.map _ z = X.map (stdSimplex.objEquiv p.2).op (X.map _ z)
    rw [← Functor.map_comp_apply]
    exact congrArg (fun θ => X.map θ z) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have hL : L.IsInvertible := fun ⟨x, s⟩ => by
    have track : ∀ j : Fin 2, s = stdSimplex.obj₀Equiv.symm j →
        (L.track (x, s)).edge = k.app (op ⦋1⦌) (H.app _ (K'.σ 0 x, stdSimplex.objMk₁ 1),
          stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ j)) := by
      rintro j rfl
      exact congrArg (k.app (op ⦋1⦌)) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · refine isEquivalenceEdge_of_edge_eq ((track 0 rfl).trans ?_).symm (hH x)
      exact congrArg (k.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
    · refine isEquivalenceEdge_of_edge_eq ((track 1 rfl).trans ?_).symm (isEquivalenceEdge_σ z)
      refine Eq.trans (congrArg (k.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))) ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hk (op ⦋1⦌)) _).trans (hconst _)
  exact iff_of_homotopy L hL (Edge.id z)
    (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (Edge.id_edge z).symm (isEquivalenceEdge_σ z))
    hend

end SSet.IsColimitCylinder

namespace InfinityCat.altSliceOver

variable {W : SSet.{u}} (x : W _⦋0⦌)

/-- The cylinder of the slice over a vertex collapsing onto it. -/
def slimCocone : overVertex x ⊗ Δ[1] ⟶ W :=
  overVertex.collapse x ≫ overVertex.forget x

theorem ι₀_collapse : ι₀ ≫ overVertex.collapse x = 𝟙 (overVertex x) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun w => Subtype.ext ?_
  show W.map _ w.1 = w.1
  refine (congrArg (fun f => W.map (Quiver.Hom.op f) w.1) ?_).trans (W.map_id_apply _ _)
  ext i : 3
  induction i using Fin.lastCases with
  | last => exact overVertex.collapseExtend_last _
  | cast i =>
    show (overVertex.collapseExtend _).toOrderHom i.castSucc = i.castSucc
    rw [overVertex.collapseExtend_castSucc]
    exact if_pos rfl

theorem ι₀_slimCocone : ι₀ ≫ slimCocone x = overVertex.forget x := by
  rw [slimCocone, ← Category.assoc, ι₀_collapse, Category.id_comp]

theorem ι₁_collapse :
    ι₁ ≫ overVertex.collapse x = SSet.const (overVertex.idVertex x) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun w => ?_
  exact overVertex.collapse_app_one x w _ fun _ => rfl

theorem ι₁_slimCocone : ι₁ ≫ slimCocone x = SSet.const x := by
  rw [slimCocone, ← Category.assoc, ι₁_collapse, const_comp, overVertex.forget_idVertex]

theorem yonedaEquiv_symm_eq_const : (yonedaEquiv.symm x : Δ[0] ⟶ W) = SSet.const x :=
  (Equiv.symm_apply_eq _).2 (yonedaEquiv_const x).symm

/-- The map from the slice over a vertex to the fat slice, given by the collapsing cylinder. -/
def ofSlim : overVertex x ⟶ altSliceOver (yonedaEquiv.symm x) :=
  altSliceOver.lift ((fst _ _ ▷ Δ[1]) ≫ slimCocone x) (overVertex.forget x)
    (by rw [ι₀_comp_assoc, ι₀_slimCocone])
    (by rw [ι₁_comp_assoc, ι₁_slimCocone, comp_const, yonedaEquiv_symm_eq_const, comp_const])

theorem ofSlim_forget : ofSlim x ≫ forget _ = overVertex.forget x :=
  lift_forget _ _ _ _

/-- The cylinder of the comparison map. -/
theorem ofSlim_cocone : ofSlim x ▷ Δ[1] ≫ cocone x = slimCocone x := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨a, e⟩ => ?_
  change (slimCocone x).app m (((yonedaEquiv (n := m.unop)).symm a).app m
    (stdSimplex.objEquiv.symm (𝟙 m.unop)), e) = _
  exact congrArg (fun w => (slimCocone x).app m (w, e))
    (Functor.map_id_apply (overVertex x) _ a)

/-- The map of the empty part. -/
def ofEmpty {A T : SSet.{u}} : ((⊥ : A.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ T where
  app _ := ↾fun z => z.1.2.elim
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun z => z.1.2.elim

/-- The maps with a homotopy over the base to each other, as a relation. -/
def IsHomotopicOver {A B S : SSet.{u}} (π : B ⟶ S) (f g : A ⟶ B) : Prop :=
  ∃ H : A ⊗ Δ[1] ⟶ B, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ H ≫ π = fst _ _ ≫ f ≫ π

/-- The smaller of two points. -/
def intervalMin : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun z => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun i => min (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i)
      monotone' := fun _ _ h => min_le_min ((stdSimplex.asOrderHom z.1).monotone h)
        ((stdSimplex.asOrderHom z.2).monotone h) })
  naturality _ _ _ := rfl

/-- The pairs of the smaller of two points and the second. -/
def minLeft : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift intervalMin (snd _ _)

/-- The pairs of the second of two points and the smaller. -/
def minRight : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (snd _ _) intervalMin

theorem minLeft_app {m : SimplexCategoryᵒᵖ} (r t : (Δ[1] : SSet.{u}).obj m) :
    minLeft.app m (r, t) = (intervalMin.app m (r, t), t) :=
  rfl

theorem minRight_app {m : SimplexCategoryᵒᵖ} (r t : (Δ[1] : SSet.{u}).obj m) :
    minRight.app m (r, t) = (t, intervalMin.app m (r, t)) :=
  rfl

theorem intervalMin_const_zero_left {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m) :
    intervalMin.app m (stdSimplex.const 1 0 m, t) = stdSimplex.const 1 0 m :=
  stdSimplex.ext _ _ fun _ => min_eq_left (Fin.zero_le _)

theorem intervalMin_const_zero_right {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m) :
    intervalMin.app m (t, stdSimplex.const 1 0 m) = stdSimplex.const 1 0 m :=
  stdSimplex.ext _ _ fun _ => min_eq_right (Fin.zero_le _)

theorem intervalMin_const_one_left {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m) :
    intervalMin.app m (stdSimplex.const 1 1 m, t) = t :=
  stdSimplex.ext _ _ fun _ => min_eq_right (Fin.le_last _)

theorem const_app_eq_const {A : SSet.{u}} (c : Fin 2) {m : SimplexCategoryᵒᵖ} (a : A.obj m) :
    (SSet.const (stdSimplex.obj₀Equiv.symm c) : A ⟶ Δ[1]).app m a = stdSimplex.const 1 c m :=
  stdSimplex.ext _ _ fun _ => rfl

theorem ι_app_eq {A : SSet.{u}} {m : SimplexCategoryᵒᵖ} (a : A.obj m) :
    (ι₀ : A ⟶ A ⊗ Δ[1]).app m a = ((a, stdSimplex.const 1 0 m) : (A ⊗ Δ[1]).obj m) ∧
      (ι₁ : A ⟶ A ⊗ Δ[1]).app m a = ((a, stdSimplex.const 1 1 m) : (A ⊗ Δ[1]).obj m) :=
  ⟨Prod.ext rfl (const_app_eq_const 0 a), Prod.ext rfl (const_app_eq_const 1 a)⟩

/-- A square of paths to the vertex gives, read along a map of the square to itself, a homotopy
of maps to the fat slice over the base. -/
theorem exists_squareHomotopy {A : SSet.{u}} (M : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ W)
    (M₁ : ι₁ ▷ Δ[1] ≫ M = SSet.const x) (M₁' : ι₁ ≫ M = SSet.const x)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1])
    (h₀ : ∀ m (r : (Δ[1] : SSet.{u}).obj m), σ.app m (r, stdSimplex.const 1 0 m) =
      (stdSimplex.const 1 0 m, stdSimplex.const 1 0 m))
    (h₁ : ∀ m (r : (Δ[1] : SSet.{u}).obj m),
      (σ.app m (r, stdSimplex.const 1 1 m)).1 = stdSimplex.const 1 1 m ∨
        (σ.app m (r, stdSimplex.const 1 1 m)).2 = stdSimplex.const 1 1 m) :
    ∃ H : A ⊗ Δ[1] ⟶ altSliceOver (yonedaEquiv.symm x),
      H ≫ forget _ = fst _ _ ≫ ι₀ ≫ ι₀ ≫ M ∧
        ∀ m (a : A.obj m) (r t : (Δ[1] : SSet.{u}).obj m),
          (cocone x).app m (H.app m (a, r), t) =
            M.app m ((a, (σ.app m (r, t)).1), (σ.app m (r, t)).2) := by
  let E : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ W :=
    { app := fun m => ↾fun (z : ((A ⊗ Δ[1]) ⊗ Δ[1]).obj m) =>
        M.app m ((z.1.1, (σ.app m (z.1.2, z.2)).1), (σ.app m (z.1.2, z.2)).2)
      naturality := fun m m' f => ConcreteCategory.hom_ext _ _
        fun (z : ((A ⊗ Δ[1]) ⊗ Δ[1]).obj m) => by
        have hσ := NatTrans.naturality_apply σ f ((z.1.2, z.2) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m)
        refine Eq.trans ?_ (NatTrans.naturality_apply M f
          (((z.1.1, (σ.app m (z.1.2, z.2)).1), (σ.app m (z.1.2, z.2)).2) :
            ((A ⊗ Δ[1]) ⊗ Δ[1]).obj m))
        exact congrArg (fun w : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m' =>
          M.app m' ((A.map f z.1.1, w.1), w.2)) hσ }
  have e₀ : ι₀ ≫ E = fst _ _ ≫ ι₀ ≫ ι₀ ≫ M := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun (z : (A ⊗ Δ[1]).obj m) => ?_
    refine (congrArg (E.app m) (ι_app_eq z).1).trans (Eq.trans ?_
      (congrArg (M.app m) ((congrArg ((ι₀ : A ⊗ Δ[1] ⟶ _).app m) (ι_app_eq z.1).1).trans
        (ι_app_eq _).1)).symm)
    exact congrArg (fun w : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m => M.app m ((z.1, w.1), w.2))
      (h₀ m z.2)
  have e₁ : ι₁ ≫ E = SSet.const x := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun (z : (A ⊗ Δ[1]).obj m) => ?_
    refine (congrArg (E.app m) (ι_app_eq z).2).trans ?_
    show M.app m ((z.1, (σ.app m (z.2, stdSimplex.const 1 1 m)).1),
      (σ.app m (z.2, stdSimplex.const 1 1 m)).2) = _
    rcases h₁ m z.2 with h | h <;> rw [h]
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app M₁ m)
        ((z.1, (σ.app m (z.2, stdSimplex.const 1 1 m)).2) : (A ⊗ Δ[1]).obj m))
      exact congrArg (fun w => M.app m (w, (σ.app m (z.2, stdSimplex.const 1 1 m)).2))
        (ι_app_eq z.1).2.symm
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app M₁' m)
        ((z.1, (σ.app m (z.2, stdSimplex.const 1 1 m)).1) : (A ⊗ Δ[1]).obj m))
      exact congrArg (M.app m) (ι_app_eq (A := A ⊗ Δ[1])
        ((z.1, (σ.app m (z.2, stdSimplex.const 1 1 m)).1) : (A ⊗ Δ[1]).obj m)).2.symm
  refine ⟨altSliceOver.lift ((fst _ _ ▷ Δ[1]) ≫ E) (fst _ _ ≫ ι₀ ≫ ι₀ ≫ M)
    (by rw [ι₀_comp_assoc, e₀])
    (by rw [ι₁_comp_assoc, e₁, comp_const, yonedaEquiv_symm_eq_const, comp_const]),
    lift_forget _ _ _ _, fun m a r t => ?_⟩
  change E.app m (((yonedaEquiv (n := m.unop)).symm ((a, r) : (A ⊗ Δ[1]).obj m)).app m
    (stdSimplex.objEquiv.symm (𝟙 m.unop)), t) = _
  exact congrArg (fun w : (A ⊗ Δ[1]).obj m => E.app m (w, t))
    (Functor.map_id_apply (A ⊗ Δ[1]) m ((a, r) : (A ⊗ Δ[1]).obj m))

section squareHomotopy

variable {A : SSet.{u}} (L : A ⊗ Δ[1] ⟶ overVertex x)
  (H H' : A ⊗ Δ[1] ⟶ altSliceOver (yonedaEquiv.symm x))

theorem squareHomotopy_start
    (e : ∀ m (a : A.obj m) (r t : (Δ[1] : SSet.{u}).obj m), (cocone x).app m (H.app m (a, r), t) =
      (L ▷ Δ[1] ≫ slimCocone x).app m ((a, (minLeft.app m (r, t)).1), (minLeft.app m (r, t)).2)) :
    (ι₀ ≫ H) ▷ Δ[1] ≫ cocone x = ((ι₀ ≫ L) ≫ ofSlim x) ▷ Δ[1] ≫ cocone x := by
  rw [comp_whiskerRight_assoc (ι₀ ≫ L), ofSlim_cocone]
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun (z : (A ⊗ Δ[1]).obj m) => ?_
  have h := e m z.1 (stdSimplex.const 1 0 m) z.2
  rw [minLeft_app, intervalMin_const_zero_left] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (fun w => (cocone x).app m (H.app m w, z.2)) (ι_app_eq z.1).1
  · exact congrArg (fun w => (slimCocone x).app m (L.app m w, z.2)) (ι_app_eq z.1).1.symm

theorem squareHomotopy_end
    (e : ∀ m (a : A.obj m) (r t : (Δ[1] : SSet.{u}).obj m), (cocone x).app m (H.app m (a, r), t) =
      (L ▷ Δ[1] ≫ slimCocone x).app m ((a, (minLeft.app m (r, t)).1), (minLeft.app m (r, t)).2))
    (e' : ∀ m (a : A.obj m) (r t : (Δ[1] : SSet.{u}).obj m), (cocone x).app m (H'.app m (a, r), t) =
      (L ▷ Δ[1] ≫ slimCocone x).app m ((a, (minRight.app m (r, t)).1), (minRight.app m (r, t)).2)) :
    (ι₁ ≫ H') ▷ Δ[1] ≫ cocone x = (ι₁ ≫ H) ▷ Δ[1] ≫ cocone x := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun (z : (A ⊗ Δ[1]).obj m) => ?_
  have h := e m z.1 (stdSimplex.const 1 1 m) z.2
  have h' := e' m z.1 (stdSimplex.const 1 1 m) z.2
  rw [minLeft_app, intervalMin_const_one_left] at h
  rw [minRight_app, intervalMin_const_one_left] at h'
  refine Eq.trans ?_ ((h'.trans h.symm).trans ?_)
  · exact congrArg (fun w => (cocone x).app m (H'.app m w, z.2)) (ι_app_eq z.1).2
  · exact congrArg (fun w => (cocone x).app m (H.app m w, z.2)) (ι_app_eq z.1).2.symm

end squareHomotopy

theorem squareHomotopy_start' (L : altSliceOver (yonedaEquiv.symm x) ⊗ Δ[1] ⟶ overVertex x)
    (H : altSliceOver (yonedaEquiv.symm x) ⊗ Δ[1] ⟶ altSliceOver (yonedaEquiv.symm x))
    (h₀ : ι₀ ≫ L ▷ Δ[1] ≫ slimCocone x = cocone x)
    (e : ∀ m a (r t : (Δ[1] : SSet.{u}).obj m), (cocone x).app m (H.app m (a, r), t) =
      (L ▷ Δ[1] ≫ slimCocone x).app m ((a, (minRight.app m (r, t)).1), (minRight.app m (r, t)).2)) :
    (ι₀ ≫ H) ▷ Δ[1] ≫ cocone x =
      (𝟙 (altSliceOver (yonedaEquiv.symm x))) ▷ Δ[1] ≫ cocone x := by
  rw [id_whiskerRight, Category.id_comp]
  conv_rhs => rw [← h₀]
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun (z : (altSliceOver (yonedaEquiv.symm x) ⊗ Δ[1]).obj m) => ?_
  have h := e m z.1 (stdSimplex.const 1 0 m) z.2
  rw [minRight_app, intervalMin_const_zero_left] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (fun w => (cocone x).app m (H.app m w, z.2)) (ι_app_eq z.1).1
  · exact congrArg ((L ▷ Δ[1] ≫ slimCocone x).app m) (ι_app_eq z).1.symm

variable [Quasicategory W]

theorem isRightFibration_overVertex : IsRightFibration (overVertex.forget x) := fun n i hi σ₀ τ h =>
  have := isRightFibration_overVertex_forget x n i hi
  have sq : CommSq σ₀ Λ[n + 1, i].ι (overVertex.forget x) τ := ⟨h⟩
  ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- Two lifts of one homotopy to the slice over a vertex with the same end have starts that are
homotopic over the base. -/
theorem exists_homotopy_starts {A : SSet.{u}} {G G' : A ⊗ Δ[1] ⟶ overVertex x}
    (h : G ≫ overVertex.forget x = G' ≫ overVertex.forget x) (h₁ : ι₁ ≫ G = ι₁ ≫ G') :
    IsHomotopicOver (overVertex.forget x) (ι₀ ≫ G) (ι₀ ≫ G') := by
  let P := ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd A Δ[1]) : (A ⊗ Δ[1]).Subcomplex)
  obtain ⟨T, hT, hTP, -⟩ := exists_homotopy_lift (isRightFibration_overVertex x) P.ι
    (fst _ _ ▷ Δ[1] ≫ G ≫ overVertex.forget x) (glueEnds G G') (fst _ _ ≫ ι₁ ≫ G)
    (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
      fun (z : ((P : SSet.{u}) ⊗ Δ[1]).obj m) => by
      show (overVertex.forget x).app m (if stdSimplex.asOrderHom z.1.1.2 0 = 0
          then G.app m ((z.1.1.1, z.2) : (A ⊗ Δ[1]).obj m)
          else G'.app m ((z.1.1.1, z.2) : (A ⊗ Δ[1]).obj m)) = _
      split
      · rfl
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h m)
          ((z.1.1.1, z.2) : (A ⊗ Δ[1]).obj m)).symm)
    (by rw [ι₁_comp_assoc, Category.assoc, Category.assoc])
    (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun (z : (P : SSet.{u}).obj m) => by
      show (ι₁ ≫ G).app m z.1.1 =
        if stdSimplex.asOrderHom z.1.2 0 = 0 then (ι₁ ≫ G).app m z.1.1
          else (ι₁ ≫ G').app m z.1.1
      rw [h₁]
      split <;> rfl)
  have mem : ∀ (c : Fin 2) (m) (y : A.obj m),
      ((y, (SSet.const (stdSimplex.obj₀Equiv.symm c) : A ⟶ Δ[1]).app m y) :
        (A ⊗ Δ[1]).obj m) ∈ P.obj m := by
    intro c m y hsurj
    obtain ⟨a, ha⟩ := hsurj (if c = 0 then 1 else 0)
    replace ha : c = if c = 0 then 1 else 0 := ha
    fin_cases c <;> simp at ha
  have hval : ∀ (c : Fin 2) (m) (y : A.obj m),
      (ι₀ ≫ T).app m (y, (SSet.const (stdSimplex.obj₀Equiv.symm c) : A ⟶ Δ[1]).app m y) =
        if c = 0 then (ι₀ ≫ G).app m y else (ι₀ ≫ G').app m y := fun c m y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hTP m)
      ((⟨_, mem c m y⟩, (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
        A ⊗ Δ[1] ⟶ Δ[1]).app m
          (y, (SSet.const (stdSimplex.obj₀Equiv.symm c) : A ⟶ Δ[1]).app m y)) :
        ((P : SSet.{u}) ⊗ Δ[1]).obj m)
  refine ⟨ι₀ ≫ T, SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => ?_,
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => ?_, ?_⟩
  · exact (hval 0 m y).trans (if_pos rfl)
  · exact (hval 1 m y).trans (if_neg (by decide))
  · rw [Category.assoc, hT, ι₀_comp_assoc, Category.assoc]

/-- Over the base the comparison has an inverse up to homotopy: on the slice one homotopy, on
the fat slice two homotopies with a common end. -/
theorem exists_inverse_ofSlim :
    ∃ (ψ : altSliceOver (yonedaEquiv.symm x) ⟶ overVertex x)
      (d : altSliceOver (yonedaEquiv.symm x) ⟶ altSliceOver (yonedaEquiv.symm x)),
      ψ ≫ overVertex.forget x = forget _ ∧
        IsHomotopicOver (overVertex.forget x) (ofSlim x ≫ ψ) (𝟙 _) ∧
        IsHomotopicOver (forget _) (ψ ≫ ofSlim x) d ∧
        IsHomotopicOver (forget _) (𝟙 _) d := by
  obtain ⟨L, hL, -, hL₁⟩ := exists_homotopy_lift (isRightFibration_overVertex x)
    (⊥ : (altSliceOver (yonedaEquiv.symm x)).Subcomplex).ι (cocone x) ofEmpty
    (SSet.const (overVertex.idVertex x))
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.1.2.elim)
    (by rw [ι₁_cocone, const_comp, overVertex.forget_idVertex])
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.elim)
  have hψ : (ι₀ ≫ L) ≫ overVertex.forget x = forget _ := by rw [Category.assoc, hL, ι₀_cocone]
  have hid : ι₁ ≫ slimCocone x = SSet.const x := ι₁_slimCocone x
  have M₁ : ι₁ ▷ Δ[1] ≫ L ▷ Δ[1] ≫ slimCocone x = SSet.const x := by
    rw [← comp_whiskerRight_assoc, hL₁]
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
    show W.map _ (W.map _ (W.map _ (W.map _ x))) = W.map _ x
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    exact congrArg (fun θ => W.map θ x) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _))
  have M₀' : ι₀ ≫ L ▷ Δ[1] ≫ slimCocone x = cocone x := by
    rw [ι₀_comp_assoc, ι₀_slimCocone, hL]
  have M₁' : ι₁ ≫ L ▷ Δ[1] ≫ slimCocone x = SSet.const x := by
    rw [ι₁_comp_assoc, hid, comp_const]
  have hbase : ι₀ ≫ ι₀ ≫ L ▷ Δ[1] ≫ slimCocone x = forget (yonedaEquiv.symm x) := by
    rw [M₀', ι₀_cocone]
  obtain ⟨H₁, hH₁, e₁⟩ := exists_squareHomotopy x _ M₁ M₁' minLeft
    (fun m r => Prod.ext (intervalMin_const_zero_right r) rfl) (fun m r => Or.inr rfl)
  obtain ⟨H₂, hH₂, e₂⟩ := exists_squareHomotopy x _ M₁ M₁' minRight
    (fun m r => Prod.ext rfl (intervalMin_const_zero_right r)) (fun m r => Or.inl rfl)
  rw [hbase] at hH₁ hH₂
  refine ⟨ι₀ ≫ L, ι₁ ≫ H₁, hψ, ?_, ⟨H₁, ?_, rfl, ?_⟩, ⟨H₂, ?_, ?_, ?_⟩⟩
  · have hG : (ofSlim x ▷ Δ[1] ≫ L) ≫ overVertex.forget x =
        overVertex.collapse x ≫ overVertex.forget x := by
      rw [Category.assoc, hL, ofSlim_cocone, slimCocone]
    have h := exists_homotopy_starts x hG
      (by rw [ι₁_comp_assoc, hL₁, comp_const, ι₁_collapse])
    rw [ι₀_comp_assoc] at h
    rwa [ι₀_collapse] at h
  · exact hom_ext_cocone (squareHomotopy_start x L H₁ e₁)
  · rw [hH₁, Category.assoc, ofSlim_forget, hψ]
  · exact hom_ext_cocone (squareHomotopy_start' x L H₂ M₀' e₂)
  · exact hom_ext_cocone (squareHomotopy_end x L H₁ H₂ e₁ e₂)
  · rw [hH₂, Category.id_comp]

omit [Quasicategory W] in
theorem mem_preimage_of_over (D : W.Subcomplex) {A B : SSet.{u}} {α : A ⟶ W} {β : B ⟶ W}
    {f : A ⟶ B} (h : f ≫ β = α) {m : SimplexCategoryᵒᵖ} {a : A.obj m}
    (ha : a ∈ (D.preimage α).obj m) : f.app m a ∈ (D.preimage β).obj m := by
  subst h
  exact ha

/-- A map over the base on the parts over a subcomplex. -/
def mapOn (D : W.Subcomplex) {A B : SSet.{u}} {α : A ⟶ W} {β : B ⟶ W} (f : A ⟶ B)
    (h : f ≫ β = α) : ((D.preimage α) : SSet.{u}) ⟶ (D.preimage β : SSet.{u}) :=
  Subcomplex.lift ((D.preimage α).ι ≫ f) (by
    rintro m _ ⟨a, rfl⟩
    exact mem_preimage_of_over D h a.2)

omit [Quasicategory W] in
theorem mapOn_ι (D : W.Subcomplex) {A B : SSet.{u}} {α : A ⟶ W} {β : B ⟶ W} (f : A ⟶ B)
    (h : f ≫ β = α) : mapOn D f h ≫ (D.preimage β).ι = (D.preimage α).ι ≫ f :=
  Subcomplex.lift_ι _ _

omit [Quasicategory W] in
theorem mapOn_fromPreimage (D : W.Subcomplex) {A B : SSet.{u}} {α : A ⟶ W} {β : B ⟶ W}
    (f : A ⟶ B) (h : f ≫ β = α) : mapOn D f h ≫ D.fromPreimage β = D.fromPreimage α := by
  subst h
  rfl

/-- The comparison on the parts over a subcomplex. -/
def ofSlimOn (D : W.Subcomplex) :
    ((D.preimage (overVertex.forget x)) : SSet.{u}) ⟶
      (D.preimage (forget (yonedaEquiv.symm x)) : SSet.{u}) :=
  mapOn D (ofSlim x) (ofSlim_forget x)

/-- On the parts over a subcomplex, a cocone whose diagram factors through the subcomplex is a
colimit cocone on the fat slice exactly when it is one on the slice. -/
theorem isColimitCylinder_preimage_iff (D : W.Subcomplex) [Quasicategory (D : SSet.{u})]
    {Y : SSet.{u}} [Quasicategory Y]
    {k : (D.preimage (forget (yonedaEquiv.symm x)) : SSet.{u}) ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (hk : ι₁ ≫ k = SSet.const z) (f : (D : SSet.{u}) ⟶ Y)
    (hf : ι₀ ≫ k = D.fromPreimage (forget _) ≫ f) :
    IsColimitCylinder (ofSlimOn x D ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder k z := by
  obtain ⟨ψ, d, hψ, hS, hd₁, hd₂⟩ := exists_inverse_ofSlim x
  let S := D.preimage (overVertex.forget x)
  let T := D.preimage (forget (yonedaEquiv.symm x))
  let ψD : (T : SSet.{u}) ⟶ S := mapOn D ψ hψ
  -- homotopies over the base restrict to the parts
  have restr : ∀ {A B : SSet.{u}} {α : A ⟶ W} {β : B ⟶ W} {H : A ⊗ Δ[1] ⟶ B},
      H ≫ β = fst _ _ ≫ α → ∃ H' : (D.preimage α : SSet.{u}) ⊗ Δ[1] ⟶ D.preimage β,
        H' ≫ (D.preimage β).ι = (D.preimage α).ι ▷ Δ[1] ≫ H := by
    intro A B α β H h
    refine ⟨Subcomplex.lift ((D.preimage α).ι ▷ Δ[1] ≫ H) ?_, Subcomplex.lift_ι _ _⟩
    rintro m _ ⟨⟨a, t⟩, rfl⟩
    exact mem_preimage_of_over D h (a := ((a.1, t) : (A ⊗ Δ[1]).obj m)) a.2
  have hψD : ψD ≫ D.fromPreimage _ = D.fromPreimage _ := mapOn_fromPreimage D ψ hψ
  -- the inverse is final
  have hfinal : IsColimitCylinder (ψD ▷ Δ[1] ≫ ofSlimOn x D ▷ Δ[1] ≫ k) z ↔
      IsColimitCylinder (ofSlimOn x D ▷ Δ[1] ≫ k) z := by
    refine IsColimitCylinder.precomp_iff_over
      ((isRightFibration_overVertex_forget x).fromPreimage D) ψD (fun s => ?_)
      (by rw [ι₁_comp_assoc, hk, comp_const])
    let ω := coconeSpace_o.apex s
    have hφ : ofSlimOn x D ≫ D.fromPreimage _ = D.fromPreimage (overVertex.forget x) :=
      mapOn_fromPreimage D _ (ofSlim_forget x)
    let a := baseChange.map ω (π := ψD ≫ D.fromPreimage _) (π' := D.fromPreimage _) ψD rfl
    let b := baseChange.map ω (π := D.fromPreimage (overVertex.forget x))
      (π' := ψD ≫ D.fromPreimage _) (ofSlimOn x D) (by rw [hψD, hφ])
    -- a homotopy over the base gives one of base changes
    have bc : ∀ {A B : SSet.{u}} {π : A ⟶ (D : SSet.{u})} {π' : B ⟶ (D : SSet.{u})}
        {f g : A ⟶ B} (hf : f ≫ π' = π) (hg : g ≫ π' = π) (H : A ⊗ Δ[1] ⟶ B),
        ι₀ ≫ H = f → ι₁ ≫ H = g → H ≫ π' = fst _ _ ≫ π →
          IsHomotopic (baseChange.map ω f hf) (baseChange.map ω g hg) := by
      intro A B π π' f g hf hg H h₀ h₁ hH
      subst h₀ h₁
      refine Canon.IsHomotopic.of_homotopy (Subcomplex.lift
        (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
            (fst _ _ ≫ (baseChange.complex ω π).ι ≫ fst _ _) (snd _ _) ≫ H)
          (fst _ _ ≫ (baseChange.complex ω π).ι ≫ snd _ _)) ?_) ?_ ?_
      · rintro m _ ⟨⟨⟨⟨p, q⟩, hpq⟩, t⟩, rfl⟩
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH m)
          ((p, t) : (A ⊗ Δ[1]).obj m)).trans ((baseChange.mem_complex ω).1 hpq)
      all_goals exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
    refine Canon.IsWeakEquivalence.of_isHomotopic (f := a) (g := b) ?_ ?_
    · obtain ⟨H₁, h₁₀, h₁₁, h₁p⟩ := hd₁
      obtain ⟨H₂, h₂₀, h₂₁, h₂p⟩ := hd₂
      rw [Category.assoc ψ (ofSlim x), ofSlim_forget, hψ] at h₁p
      rw [Category.id_comp] at h₂p
      obtain ⟨H₁', e₁⟩ := restr h₁p
      obtain ⟨H₂', e₂⟩ := restr h₂p
      have over : ∀ {H : (T : SSet.{u}) ⊗ Δ[1] ⟶ T}
          {H₀ : _ ⊗ Δ[1] ⟶ altSliceOver (yonedaEquiv.symm x)},
          H ≫ T.ι = T.ι ▷ Δ[1] ≫ H₀ → H₀ ≫ forget _ = fst _ _ ≫ forget _ →
            H ≫ ψD ≫ D.fromPreimage _ = fst _ _ ≫ ψD ≫ D.fromPreimage _ := by
        intro H H₀ e h
        refine (cancel_mono D.ι).1 ?_
        rw [hψD, Category.assoc, Subcomplex.fromPreimage_ι, Category.assoc,
          Subcomplex.fromPreimage_ι, ← Category.assoc, e, Category.assoc, h,
          whiskerRight_fst_assoc]
      have hab : baseChange.map ω (π := ψD ≫ D.fromPreimage _) (π' := ψD ≫ D.fromPreimage _)
          (ψD ≫ ofSlimOn x D) (by rw [Category.assoc, hψD, hφ, hψD]) = a ≫ b :=
        SSet.hom_ext fun _ => rfl
      have hid : baseChange.map ω (π := ψD ≫ D.fromPreimage _) (π' := ψD ≫ D.fromPreimage _)
          (𝟙 _) (Category.id_comp _) = 𝟙 _ := SSet.hom_ext fun _ => rfl
      have i₀ : ι₀ ≫ H₁' = ψD ≫ ofSlimOn x D := (cancel_mono T.ι).1 (by
        rw [Category.assoc, e₁, ι₀_comp_assoc, h₁₀, Category.assoc, ofSlimOn, mapOn_ι,
          ← Category.assoc ψD, mapOn_ι, Category.assoc])
      have j₀ : ι₀ ≫ H₂' = 𝟙 _ := (cancel_mono T.ι).1 (by
        rw [Category.assoc, e₂, ι₀_comp_assoc, h₂₀, Category.comp_id, Category.id_comp])
      have ij : ι₁ ≫ H₁' = ι₁ ≫ H₂' := (cancel_mono T.ι).1 (by
        rw [Category.assoc, e₁, ι₁_comp_assoc, h₁₁, Category.assoc, e₂, ι₁_comp_assoc, h₂₁])
      have hov : (ι₁ ≫ H₁') ≫ ψD ≫ D.fromPreimage _ = ψD ≫ D.fromPreimage _ := by
        rw [Category.assoc, over e₁ h₁p, ι₁_fst_assoc]
      rw [← hab, ← hid]
      exact (bc _ hov H₁' i₀ rfl (over e₁ h₁p)).trans
        (bc (Category.id_comp _) hov H₂' j₀ ij.symm (over e₂ h₂p)).symm
    · obtain ⟨H, h₀, h₁, hp⟩ := hS
      rw [Category.assoc, hψ, ofSlim_forget] at hp
      obtain ⟨H', e⟩ := restr hp
      have hba : baseChange.map ω (π := D.fromPreimage (overVertex.forget x))
          (π' := D.fromPreimage (overVertex.forget x)) (ofSlimOn x D ≫ ψD)
          (by rw [Category.assoc, hψD, hφ]) = b ≫ a := SSet.hom_ext fun _ => rfl
      have hid : baseChange.map ω (π := D.fromPreimage (overVertex.forget x))
          (π' := D.fromPreimage (overVertex.forget x)) (𝟙 _) (Category.id_comp _) = 𝟙 _ :=
        SSet.hom_ext fun _ => rfl
      rw [← hba, ← hid]
      refine bc _ _ H' ((cancel_mono S.ι).1 ?_) ((cancel_mono S.ι).1 ?_) ((cancel_mono D.ι).1 ?_)
      · rw [Category.assoc, e, ι₀_comp_assoc, h₀, Category.assoc, mapOn_ι,
          ← Category.assoc (ofSlimOn x D), ofSlimOn, mapOn_ι, Category.assoc]
      · rw [Category.assoc, e, ι₁_comp_assoc, h₁, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, Subcomplex.fromPreimage_ι, Category.assoc, Subcomplex.fromPreimage_ι,
          ← Category.assoc, e, Category.assoc, hp, whiskerRight_fst_assoc]
  rw [← hfinal, ← comp_whiskerRight_assoc]
  -- the diagram inverts the homotopies
  have step : ∀ (H : (T : SSet.{u}) ⊗ Δ[1] ⟶ T),
      H ≫ D.fromPreimage _ = fst _ _ ≫ D.fromPreimage _ →
        (IsColimitCylinder ((ι₀ ≫ H) ▷ Δ[1] ≫ k) z ↔
          IsColimitCylinder ((ι₁ ≫ H) ▷ Δ[1] ≫ k) z) := fun H hH =>
    IsColimitCylinder.precomp_iff_of_homotopy hk H fun w => by
      refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
        (isEquivalenceEdge_σ (f.app _ ((D.fromPreimage _).app _ w)))
      have e : (H ≫ D.fromPreimage _).app (op ⦋1⦌) ((T : SSet.{u}).σ 0 w, stdSimplex.objMk₁ 1) =
          (D : SSet.{u}).σ 0 ((D.fromPreimage _).app _ w) := by
        rw [hH]
        exact σ_naturality_apply (D.fromPreimage _) 0 w
      rw [hf]
      exact ((congrArg (f.app _) e).trans (σ_naturality_apply f 0 _)).symm
  obtain ⟨H₁, h₁₀, h₁₁, h₁p⟩ := hd₁
  obtain ⟨H₂, h₂₀, h₂₁, h₂p⟩ := hd₂
  rw [Category.assoc ψ (ofSlim x), ofSlim_forget, hψ] at h₁p
  rw [Category.id_comp] at h₂p
  obtain ⟨H₁', e₁⟩ := restr h₁p
  obtain ⟨H₂', e₂⟩ := restr h₂p
  have over : ∀ {H : (T : SSet.{u}) ⊗ Δ[1] ⟶ T} {H₀ : _ ⊗ Δ[1] ⟶ altSliceOver (yonedaEquiv.symm x)},
      H ≫ T.ι = T.ι ▷ Δ[1] ≫ H₀ → H₀ ≫ forget _ = fst _ _ ≫ forget _ →
        H ≫ D.fromPreimage _ = fst _ _ ≫ D.fromPreimage _ := by
    intro H H₀ e h
    refine (cancel_mono D.ι).1 ?_
    rw [Category.assoc, Subcomplex.fromPreimage_ι, Category.assoc, Subcomplex.fromPreimage_ι,
      ← Category.assoc, e, Category.assoc, h, whiskerRight_fst_assoc]
  have i₀ : ι₀ ≫ H₁' = ψD ≫ ofSlimOn x D := (cancel_mono T.ι).1 (by
    rw [Category.assoc, e₁, ι₀_comp_assoc, h₁₀, Category.assoc, ofSlimOn, mapOn_ι,
      ← Category.assoc ψD, mapOn_ι, Category.assoc])
  have j₀ : ι₀ ≫ H₂' = 𝟙 _ := (cancel_mono T.ι).1 (by
    rw [Category.assoc, e₂, ι₀_comp_assoc, h₂₀, Category.comp_id, Category.id_comp])
  have ij : ι₁ ≫ H₁' = ι₁ ≫ H₂' := (cancel_mono T.ι).1 (by
    rw [Category.assoc, e₁, ι₁_comp_assoc, h₁₁, Category.assoc, e₂, ι₁_comp_assoc, h₂₁])
  have r₁ := step H₁' (over e₁ h₁p)
  have r₂ := step H₂' (over e₂ h₂p)
  rw [i₀, ij] at r₁
  rw [j₀, id_whiskerRight, Category.id_comp] at r₂
  exact r₁.trans r₂.symm

end InfinityCat.altSliceOver
