import Canon.InfinityCat.OperadFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Lifting up to homotopy through a square of isofibrations

Let `f : X ⟶ Y` lie over `f' : X' ⟶ Y'` along isofibrations `p : X ⟶ X'` and `q : Y ⟶ Y'`.  If
both `f` and `f'` lift maps relative to monomorphisms up to invertible homotopy, then `f` does so
compatibly with given lifts along `f'`: two lifts along `f'` are joined by a homotopy of lifts,
which `p` and `q` let one lift.  This is the step of inductions on cells.

## Main results

* `InfinityCat.CatLimits.exists_homotopy_of_lifts`: two lifts of one map are homotopic as lifts.
* `InfinityCat.CatLimits.exists_lift_over`: lifts along `f` over given lifts along `f'`.
-/

universe v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

open SSet (yonedaEquiv yonedaEquiv_comp)

namespace InfinityCat.CatLimits

variable {X Y X' Y' Z W : SSet.{v}}

/-- Compatible maps on three simplicial subsets give a map on their union. -/
theorem exists_desc_union₃ {T S : SSet.{v}} (A B C : T.Subcomplex) (f : (A : SSet.{v}) ⟶ S)
    (g : (B : SSet.{v}) ⟶ S) (h : (C : SSet.{v}) ⟶ S)
    (hfg : ∀ m (y : T.obj m) ha hb, f.app m ⟨y, ha⟩ = g.app m ⟨y, hb⟩)
    (hfh : ∀ m (y : T.obj m) ha hc, f.app m ⟨y, ha⟩ = h.app m ⟨y, hc⟩)
    (hgh : ∀ m (y : T.obj m) hb hc, g.app m ⟨y, hb⟩ = h.app m ⟨y, hc⟩) :
    ∃ k : ((A ⊔ B ⊔ C : T.Subcomplex) : SSet.{v}) ⟶ S,
      (∀ m y hy ha, k.app m ⟨y, hy⟩ = f.app m ⟨y, ha⟩) ∧
      (∀ m y hy hb, k.app m ⟨y, hy⟩ = g.app m ⟨y, hb⟩) ∧
      ∀ m y hy hc, k.app m ⟨y, hy⟩ = h.app m ⟨y, hc⟩ := by
  classical
  have hex : ∀ m (y : ((A ⊔ B ⊔ C : T.Subcomplex) : SSet.{v}).obj m), ∃ s : S.obj m,
      (∀ ha, f.app m ⟨y.1, ha⟩ = s) ∧ (∀ hb, g.app m ⟨y.1, hb⟩ = s) ∧
        ∀ hc, h.app m ⟨y.1, hc⟩ = s := by
    rintro m ⟨y, (ha | hb) | hc⟩
    · exact ⟨_, fun _ => rfl, fun hb => (hfg m y ha hb).symm, fun hc => (hfh m y ha hc).symm⟩
    · exact ⟨_, fun ha => hfg m y ha hb, fun _ => rfl, fun hc => (hgh m y hb hc).symm⟩
    · exact ⟨_, fun ha => hfh m y ha hc, fun hb => hgh m y hb hc, fun _ => rfl⟩
  choose k hkf hkg hkh using hex
  refine ⟨{ app := fun m => ↾fun y => k m y, naturality := fun m m' θ => ?_ },
    fun m y hy ha => (hkf m ⟨y, hy⟩ ha).symm, fun m y hy hb => (hkg m ⟨y, hy⟩ hb).symm,
    fun m y hy hc => (hkh m ⟨y, hy⟩ hc).symm⟩
  ext ⟨y, hy⟩
  rcases hy with (ha | hb) | hc
  · exact ((hkf m' ⟨T.map θ y, _⟩ (A.map θ ha)).symm.trans
      (NatTrans.naturality_apply f θ ⟨y, ha⟩)).trans (congrArg (S.map θ) (hkf m ⟨y, _⟩ ha))
  · exact ((hkg m' ⟨T.map θ y, _⟩ (B.map θ hb)).symm.trans
      (NatTrans.naturality_apply g θ ⟨y, hb⟩)).trans (congrArg (S.map θ) (hkg m ⟨y, _⟩ hb))
  · exact ((hkh m' ⟨T.map θ y, _⟩ (C.map θ hc)).symm.trans
      (NatTrans.naturality_apply h θ ⟨y, hc⟩)).trans (congrArg (S.map θ) (hkh m ⟨y, _⟩ hc))

/-- The part of a product over a simplicial subset of the first factor. -/
noncomputable abbrev overFst (A : X.Subcomplex) (Y : SSet.{v}) :
    (A.preimage (fst X Y) : SSet.{v}) ⟶ (A : SSet.{v}) :=
  Subcomplex.lift ((A.preimage (fst X Y)).ι ≫ fst X Y) (by rintro m _ ⟨z, rfl⟩; exact z.2)

/-- The two ends of the walking isomorphism are disjoint. -/
theorem notMem_ofSimplex_x₁ {m : SimplexCategoryᵒᵖ} {j : coherentIso.{v}.obj m}
    (h : j ∈ (Subcomplex.ofSimplex coherentIso.x₀).obj m) :
    j ∉ (Subcomplex.ofSimplex coherentIso.x₁).obj m := by
  intro h'
  obtain ⟨m⟩ := m
  obtain ⟨θ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  obtain ⟨θ', hθ'⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h'
  have := congrArg (fun s : coherentIso.{v}.obj (op m) => s.obj 0) hθ'
  exact absurd this (fun e => by cases e)

/-- An end of the walking isomorphism, as the constant map at it. -/
theorem eq_const_of_mem_ofSimplex {j₀ : X _⦋0⦌} {T : SSet.{v}} {m : SimplexCategoryᵒᵖ}
    {j : X.obj m} (h : j ∈ (Subcomplex.ofSimplex j₀).obj m) (t : T.obj m) :
    (SSet.const j₀ : T ⟶ X).app m t = j := by
  obtain ⟨θ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  exact congrArg (fun φ => X.map φ j₀) (Subsingleton.elim _ _)

/-- The edge of the walking isomorphism, as a map from the interval. -/
noncomputable abbrev isoEdge : (Δ[1] : SSet.{v}) ⟶ coherentIso.{v} :=
  yonedaEquiv.symm coherentIso.hom.edge

/-- The edge of the walking isomorphism runs from `x₀` to `x₁`. -/
theorem isoEdge_app_zero {T : SSet.{v}} {m : SimplexCategoryᵒᵖ} (t : T.obj m) (i : Fin 2) :
    isoEdge.app m ((SSet.const (stdSimplex.obj₀Equiv.symm i) : T ⟶ Δ[1]).app m t) =
      (SSet.const (if i = 0 then coherentIso.x₀ else coherentIso.x₁) :
        T ⟶ coherentIso.{v}).app m t := by
  have key : isoEdge.{v}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      if i = 0 then coherentIso.x₀ else coherentIso.x₁ := by
    fin_cases i <;> exact ComposableArrows.ext₀ rfl
  rw [← key]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (SSet.const_comp (stdSimplex.obj₀Equiv.symm i) isoEdge.{v}) m) t

/-- A constant map takes its values in the simplicial subset generated by its value. -/
theorem const_mem_ofSimplex {T : SSet.{v}} (x : X _⦋0⦌) {m : SimplexCategoryᵒᵖ} (t : T.obj m) :
    (SSet.const x : T ⟶ X).app m t ∈ (Subcomplex.ofSimplex x).obj m :=
  (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩

/-- A map out of the walking isomorphism sends its edge to an equivalence. -/
theorem isEquivalenceEdge_map_hom (g : coherentIso.{v} ⟶ X) :
    IsEquivalenceEdge_o (Edge.mk' (g.app _ coherentIso.hom.edge)) :=
  isEquivalenceEdge_of_edge_eq (e := coherentIso.hom.map g) rfl
    ⟨coherentIso.invStructHom.map g⟩

/-- The map of the identity edge is the edge of the walking isomorphism. -/
theorem isoEdge_app_id :
    isoEdge.{v}.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _)) = coherentIso.hom.edge :=
  (yonedaEquiv_symm_app_objEquiv_symm _ (𝟙 ⦋1⦌)).trans (Functor.map_id_apply _ _ _)

/-- A degeneracy of a vertex is the value of the constant map. -/
theorem σ_eq_const_app {T : SSet.{v}} (x : X _⦋0⦌) (t : T _⦋1⦌) :
    X.σ 0 x = (SSet.const x : T ⟶ X).app _ t :=
  congrArg (fun φ => X.map (Quiver.Hom.op φ) x) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)

/-- A simplicial subset with all vertices added. -/
def withVertices (A : W.Subcomplex) : W.Subcomplex where
  obj m := {y | y ∈ A.obj m ∨ ∃ x, y = W.map (SimplexCategory.const m.unop ⦋0⦌ 0).op x}
  map θ y hy := hy.imp (fun hy => A.map θ hy) fun ⟨x, hx⟩ => ⟨x, by
    rw [hx, ← Functor.map_comp_apply]
    exact congrArg (fun φ => W.map φ x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))⟩

/-- A simplicial subset lies in the one with all vertices added. -/
theorem le_withVertices (A : W.Subcomplex) : A ≤ withVertices A :=
  Subfunctor.le_def _ _ |>.2 fun _ _ hy => Or.inl hy

/-- A vertex, as a map from the point, takes it as its value. -/
theorem map_const_zero (x : W _⦋0⦌) :
    W.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- Every vertex lies in a simplicial subset with all vertices added. -/
theorem vertex_mem_withVertices (A : W.Subcomplex) (x : W _⦋0⦌) :
    x ∈ (withVertices A).obj _ :=
  Or.inr ⟨x, (map_const_zero x).symm⟩

/-- Two maps out of a simplicial subset with all vertices added are equal if they agree on the
subset and at the vertices outside it. -/
theorem withVertices_hom_ext {A : W.Subcomplex} {F : SSet.{v}}
    {u u' : (withVertices A : SSet.{v}) ⟶ F}
    (hA : Subcomplex.homOfLE (le_withVertices A) ≫ u =
      Subcomplex.homOfLE (le_withVertices A) ≫ u')
    (hx : ∀ x, x ∉ A.obj _ → u.app _ ⟨x, vertex_mem_withVertices A x⟩ =
      u'.app _ ⟨x, vertex_mem_withVertices A x⟩) : u = u' := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨y, hy⟩ => ?_
  rcases hy with hy | ⟨x, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hA m) (⟨y, hy⟩ : (A : SSet.{v}).obj m)
  · by_cases hxA : x ∈ A.obj _
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hA m)
        (⟨_, A.map (SimplexCategory.const m.unop ⦋0⦌ 0).op hxA⟩ : (A : SSet.{v}).obj m)
    · let z : (withVertices A : SSet.{v}) _⦋0⦌ := ⟨x, vertex_mem_withVertices A x⟩
      exact (NatTrans.naturality_apply u (SimplexCategory.const m.unop ⦋0⦌ 0).op z).trans
        ((congrArg (F.map _) (hx x hxA)).trans
          (NatTrans.naturality_apply u' (SimplexCategory.const m.unop ⦋0⦌ 0).op z).symm)

/-- A map on a simplicial subset and values at the vertices outside give a map on the subset with
all vertices added. -/
theorem exists_withVertices_extension {A : W.Subcomplex} {F : SSet.{v}}
    (u₀ : (A : SSet.{v}) ⟶ F) (E : W _⦋0⦌ → F _⦋0⦌) :
    ∃ u : (withVertices A : SSet.{v}) ⟶ F, Subcomplex.homOfLE (le_withVertices A) ≫ u = u₀ ∧
      ∀ x, x ∉ A.obj _ → u.app _ ⟨x, vertex_mem_withVertices A x⟩ = E x := by
  classical
  let r : ∀ m : SimplexCategoryᵒᵖ, m.unop ⟶ ⦋0⦌ := fun m => SimplexCategory.const m.unop ⦋0⦌ 0
  have hex : ∀ m (y : (withVertices A : SSet.{v}).obj m), ∃ s : F.obj m,
      (∀ hy, u₀.app m ⟨y.1, hy⟩ = s) ∧
        ∀ x, x ∉ A.obj _ → y.1 = W.map (r m).op x → F.map (r m).op (E x) = s := by
    rintro m ⟨y, hy⟩
    have hout : ∀ x, x ∉ A.obj _ → y = W.map (r m).op x →
        y ∉ A.obj m ∧ W.map (SimplexCategory.const ⦋0⦌ m.unop 0).op y = x := by
      intro x hx e
      have h₁ : W.map (SimplexCategory.const ⦋0⦌ m.unop 0).op y = x := by
        rw [e, ← Functor.map_comp_apply, ← op_comp]
        exact (congrArg (fun φ => W.map (Quiver.Hom.op φ) x)
          (Subsingleton.elim _ (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).trans (map_const_zero x)
      exact ⟨fun h => hx (h₁ ▸ A.map _ h), h₁⟩
    by_cases hyA : y ∈ A.obj m
    · exact ⟨u₀.app m ⟨y, hyA⟩, fun _ => rfl, fun x hx e => absurd hyA (hout x hx e).1⟩
    · obtain ⟨x, hx⟩ := hy.resolve_left hyA
      have hxA : x ∉ A.obj _ := fun h => hyA (hx ▸ A.map _ h)
      refine ⟨F.map (r m).op (E x), fun h => absurd h hyA, fun x' hx' e => ?_⟩
      rw [← (hout x hxA hx).2, ← (hout x' hx' e).2]
  choose s hs₁ hs₂ using hex
  refine ⟨{ app := fun m => ↾fun y => s m y, naturality := fun m m' θ => ?_ }, ?_, fun x hx => ?_⟩
  · ext ⟨y, hy⟩
    by_cases hA : y ∈ A.obj m
    · exact ((hs₁ m' ⟨W.map θ y, _⟩ (A.map θ hA)).symm.trans
        (NatTrans.naturality_apply u₀ θ ⟨y, hA⟩)).trans (congrArg (F.map θ) (hs₁ m ⟨y, hy⟩ hA))
    · obtain ⟨x, rfl⟩ := hy.resolve_left hA
      have hxA : x ∉ A.obj _ := fun h => hA (A.map _ h)
      have e : (r m).op ≫ θ = (r m').op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
      refine (hs₂ m' ⟨W.map θ _, _⟩ x hxA ?_).symm.trans ?_
      · exact (Functor.map_comp_apply W _ θ x).symm.trans (congrArg (fun φ => W.map φ x) e)
      · exact ((congrArg (fun φ => F.map φ (E x)) e).symm.trans
          (Functor.map_comp_apply F _ θ (E x))).trans (congrArg (F.map θ) (hs₂ m ⟨_, hy⟩ x hxA rfl))
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨y, hy⟩ => ?_
    exact (hs₁ m ⟨y, Or.inl hy⟩ hy).symm
  · exact ((hs₂ _ ⟨x, _⟩ x hx (map_const_zero x).symm).symm).trans (map_const_zero (E x))

/-- An edge, as a point of the simplicial set of arrows. -/
noncomputable def arrowPoint (e : X _⦋1⦌) : ((ihom (Δ[1] : SSet.{v})).obj X) _⦋0⦌ :=
  yonedaEquiv (MonoidalClosed.curry (fst _ _ ≫ yonedaEquiv.symm e))

/-- The edge of an arrow point. -/
theorem cylinderEdge_arrowPoint (e : X _⦋1⦌) :
    cylinderEdge (MonoidalClosed.uncurry (yonedaEquiv.symm (arrowPoint e)))
      (stdSimplex.obj₀Equiv.symm 0) = e := by
  rw [arrowPoint, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  exact (yonedaEquiv_symm_app_objEquiv_symm e _).trans (X.map_id_apply _ _)

/-- A vertex, as a map from the point, has it as its value. -/
theorem symm_app_point (y : X _⦋0⦌) :
    (SSet.yonedaEquiv.symm y).app _ (stdSimplex.obj₀Equiv.symm 0) = y := by
  refine (congrArg ((SSet.yonedaEquiv.symm y).app _) (?_ : stdSimplex.obj₀Equiv.symm 0 =
    stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).trans ((yonedaEquiv_symm_app_objEquiv_symm y _).trans
      (X.map_id_apply _ _))
  exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- Maps out of the cylinder on a point are determined by their edges. -/
theorem cylinder_point_hom_ext {a b : (Δ[1] : SSet.{v}) ⊗ Δ[0] ⟶ X}
    (h : cylinderEdge a (stdSimplex.obj₀Equiv.symm 0) =
      cylinderEdge b (stdSimplex.obj₀Equiv.symm 0)) : a = b := by
  have key : lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from _) ≫ a =
      lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from _) ≫ b := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_comp]
    have e : yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from _)) =
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          (Δ[0] : SSet.{v}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) :=
      Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
    rw [e]
    exact h
  have hid : fst (Δ[1] : SSet.{v}) Δ[0] ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  calc a = fst _ _ ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ a := by
        rw [← Category.assoc, hid, Category.id_comp]
    _ = fst _ _ ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ b := by rw [key]
    _ = b := by rw [← Category.assoc, hid, Category.id_comp]

/-- The edge traced by a vertex under a family of arrows is the edge of its value. -/
theorem cylinderEdge_uncurry (u : W ⟶ (ihom (Δ[1] : SSet.{v})).obj X) (x : W _⦋0⦌) :
    cylinderEdge (MonoidalClosed.uncurry u) x = cylinderEdge (MonoidalClosed.uncurry
      (SSet.yonedaEquiv.symm (u.app _ x))) (stdSimplex.obj₀Equiv.symm 0) := by
  have h := cylinderEdge_whiskerLeft (SSet.yonedaEquiv.symm x : Δ[0] ⟶ W)
    (MonoidalClosed.uncurry u) (stdSimplex.obj₀Equiv.symm 0)
  refine ((congrArg (cylinderEdge _) (symm_app_point x).symm).trans h.symm).trans ?_
  exact congrArg (fun φ => cylinderEdge φ _) ((MonoidalClosed.uncurry_natural_left _ u).symm.trans
    (congrArg MonoidalClosed.uncurry (yonedaEquiv_symm_comp x u)))

/-- A vertex of the simplicial set of arrows is determined by its edge. -/
theorem arrow_ext {a b : ((ihom (Δ[1] : SSet.{v})).obj X) _⦋0⦌}
    (h : cylinderEdge (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm a))
        (stdSimplex.obj₀Equiv.symm 0) =
      cylinderEdge (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm b))
        (stdSimplex.obj₀Equiv.symm 0)) : a = b :=
  SSet.yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective (cylinder_point_hom_ext h))

/-- Along an isofibration invertible homotopies lift forwards, relative to any simplicial
subset. -/
theorem exists_cylinder_lift_of_isofibration {p : X ⟶ X'} (hp : IsIsofibration p)
    (A : W.Subcomplex) (f₀ : W ⟶ X) (h : Δ[1] ⊗ (A : SSet.{v}) ⟶ X)
    (hh : IsPointwiseInvertible h) (h₀ : atTime 0 (A : SSet.{v}) ≫ h = A.ι ≫ f₀)
    (H' : Δ[1] ⊗ W ⟶ X') (hH' : IsPointwiseInvertible H') (w₀ : atTime 0 W ≫ H' = f₀ ≫ p)
    (w : h ≫ p = (Δ[1] : SSet.{v}) ◁ A.ι ≫ H') :
    ∃ H : Δ[1] ⊗ W ⟶ X, atTime 0 W ≫ H = f₀ ∧ (Δ[1] : SSet.{v}) ◁ A.ι ≫ H = h ∧
      H ≫ p = H' ∧ IsPointwiseInvertible H := by
  obtain ⟨hX, hX', hpi, hlift⟩ := hp
  have hsrc : ∀ {T S : SSet.{v}} (g : (Δ[1] : SSet.{v}) ⊗ T ⟶ S) (x : T _⦋0⦌),
      (atTime 0 T ≫ g).app _ x = S.δ 1 (cylinderEdge g x) := by
    intro T S g x
    refine (congrArg (g.app _) ?_).trans (NatTrans.naturality_apply g (SimplexCategory.δ 1).op
      ((stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), T.σ 0 x) : ((Δ[1] : SSet.{v}) ⊗ T) _⦋1⦌))
    exact Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (T.δ_comp_σ_succ_apply (i := 0) x).symm
  have hedge : ∀ x : W _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = f₀.app _ x ∧
      p.app _ e = cylinderEdge H' x ∧ IsEquivalenceEdge_o (Edge.mk' e) := by
    intro x
    have hs : X'.δ 1 (cylinderEdge H' x) = p.app _ (f₀.app _ x) :=
      (hsrc H' x).symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app w₀ (op ⦋0⦌)) x)
    obtain ⟨x', e, he, hpe⟩ := hlift (f₀.app _ x) _ (Edge.mk (cylinderEdge H' x) hs rfl)
      (isEquivalenceEdge_of_edge_eq (e := Edge.mk' (cylinderEdge H' x)) rfl (hH' x))
    exact ⟨e.edge, e.src_eq, hpe, isEquivalenceEdge_of_edge_eq (e := e) rfl he⟩
  choose e he₀ hep heinv using hedge
  obtain ⟨u, hu, huE⟩ := exists_withVertices_extension (MonoidalClosed.curry h)
    fun x => arrowPoint (e x)
  let j : (A : SSet.{v}) ⟶ (withVertices A : SSet.{v}) :=
    Subcomplex.homOfLE (le_withVertices A)
  have hjι : j ≫ (withVertices A).ι = A.ι := Subcomplex.homOfLE_ι _
  have hval : ∀ x (hx : x ∉ A.obj _),
      cylinderEdge (MonoidalClosed.uncurry u) ⟨x, vertex_mem_withVertices A x⟩ = e x := by
    intro x hx
    refine (cylinderEdge_uncurry u _).trans ?_
    rw [huE x hx, cylinderEdge_arrowPoint]
  have huA : (Δ[1] : SSet.{v}) ◁ j ≫ MonoidalClosed.uncurry u = h := by
    rw [← MonoidalClosed.uncurry_natural_left, hu, MonoidalClosed.uncurry_curry]
  have hinv : IsPointwiseInvertible (MonoidalClosed.uncurry u) := by
    rintro ⟨x, hx⟩
    by_cases hA : x ∈ A.obj _
    · have e₁ : cylinderEdge h ⟨x, hA⟩ = cylinderEdge (MonoidalClosed.uncurry u) ⟨x, hx⟩ :=
        (congrArg (fun φ => cylinderEdge φ (⟨x, hA⟩ : (A : SSet.{v}) _⦋0⦌)) huA.symm).trans
          (cylinderEdge_whiskerLeft j _ _)
      exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) e₁ (hh ⟨x, hA⟩)
    · rw [hval x hA]
      exact heinv x
  have hu₀ : atTime 0 _ ≫ MonoidalClosed.uncurry u = (withVertices A).ι ≫ f₀ := by
    refine withVertices_hom_ext ?_ fun x hx => ?_
    · change j ≫ _ = j ≫ _
      rw [← Category.assoc, ← Category.assoc j, hjι, show j ≫ atTime 0 _ =
        atTime 0 _ ≫ (Δ[1] : SSet.{v}) ◁ j from rfl, Category.assoc, huA, h₀]
    · exact (hsrc _ _).trans ((congrArg (X.δ 1) (hval x hx)).trans (he₀ x))
  have hup : MonoidalClosed.uncurry u ≫ p = (Δ[1] : SSet.{v}) ◁ (withVertices A).ι ≫ H' := by
    rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_curry
      ((Δ[1] : SSet.{v}) ◁ (withVertices A).ι ≫ H')]
    refine congrArg MonoidalClosed.uncurry (withVertices_hom_ext ?_ fun x hx => ?_)
    · change j ≫ _ = j ≫ _
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← Category.assoc,
        huA, w, ← MonoidalCategory.whiskerLeft_comp_assoc, hjι]
    · refine arrow_ext ((cylinderEdge_uncurry _ _).symm.trans
        (Eq.trans ?_ (cylinderEdge_uncurry _ _)))
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
      refine ((congrArg (p.app _) (hval x hx)).trans (hep x)).trans ?_
      exact (cylinderEdge_whiskerLeft (withVertices A).ι H'
        ⟨x, vertex_mem_withVertices A x⟩).symm
  obtain ⟨H, hH₀, hHA, hHp, hH⟩ := exists_cylinder_lift hasEquivalenceHornLifts (withVertices A)
    (fun b hb => absurd (vertex_mem_withVertices A b) hb) f₀ _ hinv hu₀ H' w₀ hup
  refine ⟨H, hH₀, ?_, hHp, hH⟩
  rw [← hjι, MonoidalCategory.whiskerLeft_comp_assoc, hHA, huA]

/-- The two ends of the interval are disjoint. -/
theorem notMem_ofSimplex_one {m : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{v}).obj m}
    (h : t ∈ (Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (0 : Fin 2) :
      (Δ[1] : SSet.{v}) _⦋0⦌)).obj m) :
    t ∉ (Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (1 : Fin 2) :
      (Δ[1] : SSet.{v}) _⦋0⦌)).obj m := by
  intro h'
  obtain ⟨θ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  obtain ⟨θ', hθ'⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h'
  have := congrArg (fun y => stdSimplex.asOrderHom y 0) hθ'
  exact absurd this (by exact Fin.zero_ne_one.symm)

/-- Pointwise invertible maps stay so after a map. -/
theorem isPointwiseInvertible_comp {h : Δ[1] ⊗ W ⟶ X} (hh : IsPointwiseInvertible h)
    (g : X ⟶ Y) : IsPointwiseInvertible (h ≫ g) := fun c =>
  isEquivalenceEdge_of_edge_eq (e := Edge.mk' (g.app _ (cylinderEdge h c))) rfl
    (isEquivalenceEdge_mk'_app (hh c) g)

/-- Constant cylinders are pointwise invertible. -/
theorem isPointwiseInvertible_snd (a : W ⟶ X) :
    IsPointwiseInvertible (snd (Δ[1] : SSet.{v}) W ≫ a) := fun c =>
  isEquivalenceEdge_of_edge_eq (e := Edge.mk' (X.σ 0 (a.app _ c))) (σ_naturality_apply a 0 c).symm
    (isEquivalenceEdge_σ _)

/-- Lifts up to homotopy, with cylinders whose first factor is the interval. -/
theorem exists_flipped_lift {f : X ⟶ Y} (hf : HasHomotopyLifts f) (R : W.Subcomplex)
    (a : (R : SSet.{v}) ⟶ X) (b : W ⟶ Y) (K : Δ[1] ⊗ (R : SSet.{v}) ⟶ Y)
    (hK : IsPointwiseInvertible K) (hK₀ : atTime 0 _ ≫ K = a ≫ f)
    (hK₁ : atTime 1 _ ≫ K = R.ι ≫ b) :
    ∃ (z : W ⟶ X) (L : Δ[1] ⊗ W ⟶ Y), IsPointwiseInvertible L ∧ atTime 0 W ≫ L = z ≫ f ∧
      atTime 1 W ≫ L = b ∧ R.ι ≫ z = a ∧ (Δ[1] : SSet.{v}) ◁ R.ι ≫ L = K := by
  let H : Homotopy (a ≫ f) (R.ι ≫ b) := Homotopy.ofCylinder ((β_ _ _).hom ≫ K) hK₀ hK₁
  obtain ⟨z, L, hL, hz, hLK⟩ := hf R.ι a b H (Homotopy.isInvertible_of_isPointwiseInvertible (by
    change IsPointwiseInvertible ((β_ _ _).hom ≫ (β_ _ _).hom ≫ K)
    rwa [SymmetricCategory.symmetry_assoc]))
  refine ⟨z, (β_ _ _).hom ≫ L.h, hL.isPointwiseInvertible, L.atTime_zero, L.atTime_one, hz, ?_⟩
  rw [BraidedCategory.braiding_naturality_right_assoc, hLK]
  exact SymmetricCategory.symmetry_assoc _ _ _

/-- The part of a cylinder on a product that lies over a simplicial subset of its last factor. -/
noncomputable abbrev cylinderOver (R : W.Subcomplex) (T U : SSet.{v}) :
    ((R.preimage (snd T (U ⊗ W) ≫ snd U W)) : SSet.{v}) ⟶ U ⊗ (R : SSet.{v}) :=
  lift ((R.preimage (snd T (U ⊗ W) ≫ snd U W)).ι ≫ snd _ _ ≫ fst _ _)
    (Subcomplex.lift ((R.preimage (snd T (U ⊗ W) ≫ snd U W)).ι ≫ snd _ _ ≫ snd _ _)
      (by rintro m _ ⟨y, rfl⟩; exact y.2))

/-- Two lifts of a map relative to a simplicial subset are joined by a homotopy of lifts relative
to it. -/
theorem exists_homotopy_of_lifts {f : X ⟶ Y} (hf : HasHomotopyLifts f) (R : W.Subcomplex)
    (a : (R : SSet.{v}) ⟶ X) (b : W ⟶ Y) (K : Δ[1] ⊗ (R : SSet.{v}) ⟶ Y)
    (z₀ z₁ : W ⟶ X) (L₀ L₁ : Δ[1] ⊗ W ⟶ Y)
    (hL₀ : IsPointwiseInvertible L₀) (hL₁ : IsPointwiseInvertible L₁)
    (h₀₀ : atTime 0 W ≫ L₀ = z₀ ≫ f) (h₀₁ : atTime 1 W ≫ L₀ = b)
    (h₁₀ : atTime 0 W ≫ L₁ = z₁ ≫ f) (h₁₁ : atTime 1 W ≫ L₁ = b)
    (hz₀ : R.ι ≫ z₀ = a) (hz₁ : R.ι ≫ z₁ = a)
    (hK₀ : (Δ[1] : SSet.{v}) ◁ R.ι ≫ L₀ = K) (hK₁ : (Δ[1] : SSet.{v}) ◁ R.ι ≫ L₁ = K) :
    ∃ (S : Δ[1] ⊗ W ⟶ X) (T : (Δ[1] : SSet.{v}) ⊗ (Δ[1] ⊗ W) ⟶ Y),
      IsPointwiseInvertible S ∧ IsPointwiseInvertible T ∧
      atTime 0 W ≫ S = z₀ ∧ atTime 1 W ≫ S = z₁ ∧
      (Δ[1] : SSet.{v}) ◁ R.ι ≫ S = snd _ _ ≫ a ∧
      atTime 0 _ ≫ T = L₀ ∧ atTime 1 _ ≫ T = L₁ ∧
      (Δ[1] : SSet.{v}) ◁ ((Δ[1] : SSet.{v}) ◁ R.ι) ≫ T = snd _ _ ≫ K ∧
      (Δ[1] : SSet.{v}) ◁ atTime 0 W ≫ T = S ≫ f ∧
      (Δ[1] : SSet.{v}) ◁ atTime 1 W ≫ T = snd _ _ ≫ b := by
  let J := coherentIso.{v}
  let A₀ : (W ⊗ J).Subcomplex := (Subcomplex.ofSimplex coherentIso.x₀).preimage (snd W J)
  let A₁ : (W ⊗ J).Subcomplex := (Subcomplex.ofSimplex coherentIso.x₁).preimage (snd W J)
  let A₂ : (W ⊗ J).Subcomplex := R.preimage (fst W J)
  let A := A₀ ⊔ A₁ ⊔ A₂
  obtain ⟨aA, ha₀, ha₁, ha₂⟩ := exists_desc_union₃ A₀ A₁ A₂ (A₀.ι ≫ fst _ _ ≫ z₀)
    (A₁.ι ≫ fst _ _ ≫ z₁) (overFst R J ≫ a)
    (fun m y h h' => absurd h' (notMem_ofSimplex_x₁ h))
    (fun m y h h' => ConcreteCategory.congr_hom (NatTrans.congr_app hz₀ m)
      (⟨y.1, h'⟩ : (R : SSet.{v}).obj m))
    (fun m y h h' => ConcreteCategory.congr_hom (NatTrans.congr_app hz₁ m)
      (⟨y.1, h'⟩ : (R : SSet.{v}).obj m))
  let π := snd (Δ[1] : SSet.{v}) (W ⊗ J)
  let κ₂ : (A₂.preimage π : SSet.{v}) ⟶ Δ[1] ⊗ (R : SSet.{v}) :=
    lift ((A₂.preimage π).ι ≫ fst _ _) (Subcomplex.lift ((A₂.preimage π).ι ≫ snd _ _ ≫ fst _ _)
      (by rintro m _ ⟨y, rfl⟩; exact y.2))
  obtain ⟨k, hk₀, hk₁, hk₂⟩ := exists_desc_union₃ (A₀.preimage π) (A₁.preimage π) (A₂.preimage π)
    ((A₀.preimage π).ι ≫ (Δ[1] : SSet.{v}) ◁ fst W J ≫ L₀)
    ((A₁.preimage π).ι ≫ (Δ[1] : SSet.{v}) ◁ fst W J ≫ L₁) (κ₂ ≫ K)
    (fun m y h h' => absurd h' (notMem_ofSimplex_x₁ h))
    (fun m y h h' => ConcreteCategory.congr_hom (NatTrans.congr_app hK₀ m)
      ((y.1, (⟨y.2.1, h'⟩ : (R : SSet.{v}).obj m)) : (Δ[1] ⊗ (R : SSet.{v})).obj m))
    (fun m y h h' => ConcreteCategory.congr_hom (NatTrans.congr_app hK₁ m)
      ((y.1, (⟨y.2.1, h'⟩ : (R : SSet.{v}).obj m)) : (Δ[1] ⊗ (R : SSet.{v})).obj m))
  let KA : Δ[1] ⊗ (A : SSet.{v}) ⟶ Y := Subcomplex.lift ((Δ[1] : SSet.{v}) ◁ A.ι) (by
    rintro m _ ⟨y, rfl⟩; exact y.2.2) ≫ k
  have hKA : IsPointwiseInvertible KA := by
    rintro ⟨⟨w, j⟩, (hj | hj) | hw⟩
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (cylinderEdge L₀ w)) ?_ (hL₀ w)
      exact (hk₀ (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _), (W ⊗ J).σ 0 (w, j)) _
        (A₀.map (SimplexCategory.σ 0).op hj)).symm
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (cylinderEdge L₁ w)) ?_ (hL₁ w)
      exact (hk₁ (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _), (W ⊗ J).σ 0 (w, j)) _
        (A₁.map (SimplexCategory.σ 0).op hj)).symm
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (cylinderEdge L₀ w)) ?_ (hL₀ w)
      refine Eq.trans ?_ (hk₂ (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _), (W ⊗ J).σ 0 (w, j)) _
        (A₂.map (SimplexCategory.σ 0).op hw)).symm
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hK₀ _)
        ((stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), (R : SSet.{v}).σ 0 ⟨w, hw⟩) :
          (Δ[1] ⊗ (R : SSet.{v})) _⦋1⦌)
  obtain ⟨z₂, L₂, hL₂, h₂₀, h₂₁, hz₂, hL₂K⟩ := exists_flipped_lift hf A aA (fst W J ≫ b) KA hKA
    (by
      ext m ⟨⟨w, j⟩, (hj | hj) | hw⟩
      · refine (hk₀ _ _ _ hj).trans (Eq.trans ?_ (congrArg (f.app m) (ha₀ _ _ _ hj)).symm)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀₀ m) w
      · refine (hk₁ _ _ _ hj).trans (Eq.trans ?_ (congrArg (f.app m) (ha₁ _ _ _ hj)).symm)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁₀ m) w
      · refine (hk₂ _ _ _ hw).trans (Eq.trans ?_ (congrArg (f.app m) (ha₂ _ _ _ hw)).symm)
        rw [← hK₀]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀₀ m) w).trans
          (congrArg (f.app m) (ConcreteCategory.congr_hom (NatTrans.congr_app hz₀ m)
            (⟨w, hw⟩ : (R : SSet.{v}).obj m))))
    (by
      ext m ⟨⟨w, j⟩, (hj | hj) | hw⟩
      · exact (hk₀ _ _ _ hj).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₀₁ m) w)
      · exact (hk₁ _ _ _ hj).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₁₁ m) w)
      · refine (hk₂ _ _ _ hw).trans ?_
        rw [← hK₀]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀₁ m) w)
  let S : Δ[1] ⊗ W ⟶ X := lift (snd _ _) (fst _ _ ≫ isoEdge) ≫ z₂
  let T : (Δ[1] : SSet.{v}) ⊗ (Δ[1] ⊗ W) ⟶ Y :=
    lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _ ≫ isoEdge)) ≫ L₂
  have hzA : ∀ m (y : (W ⊗ J).obj m) (hy : y ∈ A.obj m), z₂.app m y = aA.app m ⟨y, hy⟩ :=
    fun m y hy => ConcreteCategory.congr_hom (NatTrans.congr_app hz₂ m)
      (⟨y, hy⟩ : (A : SSet.{v}).obj m)
  have hLA : ∀ m (t : (Δ[1] : SSet.{v}).obj m) (y : (W ⊗ J).obj m) (hy : y ∈ A.obj m),
      L₂.app m (t, y) = k.app m ⟨(t, y), hy⟩ :=
    fun m t y hy => ConcreteCategory.congr_hom (NatTrans.congr_app hL₂K m)
      ((t, (⟨y, hy⟩ : (A : SSet.{v}).obj m)) : (Δ[1] ⊗ (A : SSet.{v})).obj m)
  refine ⟨S, T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    refine isEquivalenceEdge_of_edge_eq ?_
      (isEquivalenceEdge_map_hom (lift (SSet.const w) (𝟙 coherentIso.{v}) ≫ z₂))
    exact congrArg (z₂.app _) (Prod.ext (σ_eq_const_app (T := coherentIso.{v}) w coherentIso.hom.edge).symm isoEdge_app_id.symm)
  · rintro ⟨t, w⟩
    refine isEquivalenceEdge_of_edge_eq ?_ (isEquivalenceEdge_map_hom
      (lift (SSet.const t) (lift (SSet.const w) (𝟙 coherentIso.{v})) ≫ L₂))
    exact congrArg (L₂.app _) (Prod.ext (σ_eq_const_app (T := coherentIso.{v}) t coherentIso.hom.edge).symm
      (Prod.ext (σ_eq_const_app (T := coherentIso.{v}) w coherentIso.hom.edge).symm isoEdge_app_id.symm))
  · ext m w
    refine (congrArg (fun j => z₂.app m (w, j)) (isoEdge_app_zero w 0)).trans ?_
    exact (hzA m _ (Or.inl (Or.inl (const_mem_ofSimplex _ w)))).trans
      (ha₀ m _ _ (const_mem_ofSimplex _ w))
  · ext m w
    refine (congrArg (fun j => z₂.app m (w, j)) (isoEdge_app_zero w 1)).trans ?_
    exact (hzA m _ (Or.inl (Or.inr (const_mem_ofSimplex _ w)))).trans
      (ha₁ m _ _ (const_mem_ofSimplex _ w))
  · ext m ⟨s, r⟩
    exact (hzA m _ (Or.inr r.2)).trans (ha₂ m (r.1, isoEdge.app m s) _ r.2)
  · ext m ⟨t, w⟩
    refine (congrArg (fun j => L₂.app m (t, (w, j))) (isoEdge_app_zero (T := Δ[1] ⊗ W) (t, w) 0)).trans ?_
    exact (hLA m t (w, _) (Or.inl (Or.inl (const_mem_ofSimplex (T := Δ[1] ⊗ W) _ (t, w))))).trans
      (hk₀ m _ _ (const_mem_ofSimplex (T := Δ[1] ⊗ W) _ (t, w)))
  · ext m ⟨t, w⟩
    refine (congrArg (fun j => L₂.app m (t, (w, j))) (isoEdge_app_zero (T := Δ[1] ⊗ W) (t, w) 1)).trans ?_
    exact (hLA m t (w, _) (Or.inl (Or.inr (const_mem_ofSimplex (T := Δ[1] ⊗ W) _ (t, w))))).trans
      (hk₁ m _ _ (const_mem_ofSimplex (T := Δ[1] ⊗ W) _ (t, w)))
  · ext m ⟨s, t, r⟩
    exact (hLA m t (r.1, isoEdge.app m s) (Or.inr r.2)).trans (hk₂ m _ _ r.2)
  · ext m ⟨s, w⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂₀ m)
      ((w, isoEdge.app m s) : (W ⊗ J).obj m)
  · ext m ⟨s, w⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂₁ m)
      ((w, isoEdge.app m s) : (W ⊗ J).obj m)

/-- Over given lifts along `f'` there are lifts along `f`, relative to a simplicial subset, when
the comparison maps to `f'` are isofibrations. -/
theorem exists_lift_over {p : X ⟶ X'} {q : Y ⟶ Y'} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (w : f ≫ q = p ≫ f') (hp : IsIsofibration p) (hq : IsIsofibration q)
    (hf : HasHomotopyLifts f) (hf' : HasHomotopyLifts f') (R : W.Subcomplex)
    (a : (R : SSet.{v}) ⟶ X) (b : W ⟶ Y) (K : Δ[1] ⊗ (R : SSet.{v}) ⟶ Y)
    (hK : IsPointwiseInvertible K) (hK₀ : atTime 0 _ ≫ K = a ≫ f)
    (hK₁ : atTime 1 _ ≫ K = R.ι ≫ b) (z' : W ⟶ X') (L' : Δ[1] ⊗ W ⟶ Y')
    (hL' : IsPointwiseInvertible L') (h'₀ : atTime 0 W ≫ L' = z' ≫ f')
    (h'₁ : atTime 1 W ≫ L' = b ≫ q) (hz' : R.ι ≫ z' = a ≫ p)
    (hL'K : (Δ[1] : SSet.{v}) ◁ R.ι ≫ L' = K ≫ q) :
    ∃ (z : W ⟶ X) (L : Δ[1] ⊗ W ⟶ Y), IsPointwiseInvertible L ∧ atTime 0 W ≫ L = z ≫ f ∧
      atTime 1 W ≫ L = b ∧ R.ι ≫ z = a ∧ (Δ[1] : SSet.{v}) ◁ R.ι ≫ L = K ∧
      z ≫ p = z' ∧ L ≫ q = L' := by
  obtain ⟨z₀, L₀, hL₀, h₀₀, h₀₁, hz₀, hL₀K⟩ := exists_flipped_lift hf R a b K hK hK₀ hK₁
  obtain ⟨S, T, hS, hT, hS₀, hS₁, hSR, hT₀, hT₁, hTR, hTS, hTb⟩ :=
    exists_homotopy_of_lifts hf' R (a ≫ p) (b ≫ q) (K ≫ q) (z₀ ≫ p) z' (L₀ ≫ q) L'
      (isPointwiseInvertible_comp hL₀ q) hL'
      (by rw [← Category.assoc, h₀₀, Category.assoc, w, Category.assoc])
      (by rw [← Category.assoc, h₀₁]) h'₀ h'₁ (by rw [← Category.assoc, hz₀]) hz'
      (by rw [← Category.assoc, hL₀K]) hL'K
  obtain ⟨HX, hX₀, hXR, hXp, hX⟩ := exists_cylinder_lift_of_isofibration hp R z₀ (snd _ _ ≫ a)
    (isPointwiseInvertible_snd a) (by rw [← Category.assoc, lift_snd, Category.id_comp, hz₀])
    S hS hS₀ (by rw [hSR, Category.assoc])
  let P₀ : ((Δ[1] : SSet.{v}) ⊗ W).Subcomplex :=
    (Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).preimage (fst _ _)
  let P₁ : ((Δ[1] : SSet.{v}) ⊗ W).Subcomplex :=
    (Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).preimage (fst _ _)
  let P₂ : ((Δ[1] : SSet.{v}) ⊗ W).Subcomplex := R.preimage (snd _ _)
  let P := P₀ ⊔ P₁ ⊔ P₂
  let π := snd (Δ[1] : SSet.{v}) (Δ[1] ⊗ W)
  obtain ⟨k, hk₀, hk₁, hk₂⟩ := exists_desc_union₃ (P₀.preimage π) (P₁.preimage π) (P₂.preimage π)
    ((P₀.preimage π).ι ≫ (Δ[1] : SSet.{v}) ◁ snd _ W ≫ HX ≫ f)
    ((P₁.preimage π).ι ≫ π ≫ snd _ W ≫ b)
    (cylinderOver R (Δ[1] : SSet.{v}) Δ[1] ≫ K)
    (fun m y h h' => absurd h' (notMem_ofSimplex_one h))
    (fun m y h h' => by
      refine (congrArg (f.app m) (ConcreteCategory.congr_hom (NatTrans.congr_app hXR m)
        ((y.1, (⟨y.2.2, h'⟩ : (R : SSet.{v}).obj m)) :
          (Δ[1] ⊗ (R : SSet.{v})).obj m))).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hK₀ m)
        (⟨y.2.2, h'⟩ : (R : SSet.{v}).obj m)).symm.trans ?_
      exact congrArg (K.app m) (Prod.ext (eq_const_of_mem_ofSimplex (T := (R : SSet.{v})) h
        ⟨y.2.2, h'⟩) rfl))
    (fun m y h h' => by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hK₁ m)
        (⟨y.2.2, h'⟩ : (R : SSet.{v}).obj m)).symm.trans ?_
      exact congrArg (K.app m) (Prod.ext (eq_const_of_mem_ofSimplex (T := (R : SSet.{v})) h
        ⟨y.2.2, h'⟩) rfl))
  let h : Δ[1] ⊗ (P : SSet.{v}) ⟶ Y := Subcomplex.lift ((Δ[1] : SSet.{v}) ◁ P.ι) (by
    rintro m _ ⟨y, rfl⟩; exact y.2.2) ≫ k
  have hh : IsPointwiseInvertible h := by
    rintro ⟨⟨t, w⟩, (ht | ht) | hw⟩
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (cylinderEdge (HX ≫ f) w)) ?_
        (isPointwiseInvertible_comp hX f w)
      exact (hk₀ (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _), ((Δ[1] : SSet.{v}) ⊗ W).σ 0 (t, w)) _
        (P₀.map (SimplexCategory.σ 0).op ht)).symm
    · refine isEquivalenceEdge_of_edge_eq
        (e := Edge.mk' (cylinderEdge (snd (Δ[1] : SSet.{v}) W ≫ b) w)) ?_
        (isPointwiseInvertible_snd b w)
      exact (hk₁ (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _), ((Δ[1] : SSet.{v}) ⊗ W).σ 0 (t, w)) _
        (P₁.map (SimplexCategory.σ 0).op ht)).symm
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (cylinderEdge
        (snd (Δ[1] : SSet.{v}) (Δ[1] ⊗ (R : SSet.{v})) ≫ K) (t, ⟨w, hw⟩))) ?_
        (isPointwiseInvertible_snd K _)
      exact (hk₂ (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _), ((Δ[1] : SSet.{v}) ⊗ W).σ 0 (t, w)) _
        (P₂.map (SimplexCategory.σ 0).op hw)).symm
  obtain ⟨H, hH₀, hHP, hHq, hH⟩ := exists_cylinder_lift_of_isofibration hq P L₀ h hh (by
      ext m ⟨⟨t, w⟩, (ht | ht) | hw⟩
      · refine (hk₀ _ _ _ ht).trans ?_
        refine (congrArg (f.app m)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hX₀ m) w)).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₀₀ m) w).symm.trans ?_
        exact congrArg (L₀.app m) (Prod.ext (eq_const_of_mem_ofSimplex ht _) rfl)
      · refine (hk₁ _ _ _ ht).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₀₁ m) w).symm.trans ?_
        exact congrArg (L₀.app m) (Prod.ext (eq_const_of_mem_ofSimplex ht _) rfl)
      · refine (hk₂ _ _ _ hw).trans ?_
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hL₀K m)
          ((t, (⟨w, hw⟩ : (R : SSet.{v}).obj m)) : (Δ[1] ⊗ (R : SSet.{v})).obj m)).symm)
    T hT hT₀ (by
      ext m ⟨s, ⟨t, w'⟩, (ht | ht) | hw⟩
      · refine (congrArg (q.app m) (hk₀ m _ _ ht)).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app w m) (HX.app m ((s, w') : (Δ[1] ⊗ W).obj m))).trans ?_
        refine (congrArg (f'.app m)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hXp m)
          ((s, w') : (Δ[1] ⊗ W).obj m))).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hTS m)
          ((s, w') : (Δ[1] ⊗ W).obj m)).symm.trans ?_
        exact congrArg (fun z => T.app m (s, (z, w'))) (eq_const_of_mem_ofSimplex ht w')
      · refine (congrArg (q.app m) (hk₁ m _ _ ht)).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hTb m)
          ((s, w') : (Δ[1] ⊗ W).obj m)).symm.trans ?_
        exact congrArg (fun z => T.app m (s, (z, w'))) (eq_const_of_mem_ofSimplex ht w')
      · refine (congrArg (q.app m) (hk₂ m _ _ hw)).trans ?_
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hTR m)
          ((s, t, (⟨w', hw⟩ : (R : SSet.{v}).obj m)) :
            ((Δ[1] : SSet.{v}) ⊗ (Δ[1] ⊗ (R : SSet.{v}))).obj m)).symm)
  have hHA : ∀ m (s : (Δ[1] : SSet.{v}).obj m) (y : ((Δ[1] : SSet.{v}) ⊗ W).obj m)
      (hy : y ∈ P.obj m), H.app m (s, y) = k.app m ⟨(s, y), hy⟩ :=
    fun m s y hy => ConcreteCategory.congr_hom (NatTrans.congr_app hHP m)
      ((s, (⟨y, hy⟩ : (P : SSet.{v}).obj m)) : (Δ[1] ⊗ (P : SSet.{v})).obj m)
  have := hq.1
  refine ⟨atTime 1 W ≫ HX, atTime 1 _ ≫ H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun c => hH.isEquivalenceEdge_atTime_one _ (by rw [hH₀]; exact hL₀ c)
  · ext m c
    exact (hHA m _ _ (Or.inl (Or.inl (const_mem_ofSimplex _ c)))).trans
      (hk₀ m _ _ (const_mem_ofSimplex _ c))
  · ext m c
    exact (hHA m _ _ (Or.inl (Or.inr (const_mem_ofSimplex _ c)))).trans
      (hk₁ m _ _ (const_mem_ofSimplex _ c))
  · ext m r
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hXR m)
      ((_, r) : (Δ[1] ⊗ (R : SSet.{v})).obj m)
  · ext m ⟨t, r⟩
    exact (hHA m _ (t, r.1) (Or.inr r.2)).trans (hk₂ m _ _ r.2)
  · rw [Category.assoc, hXp, hS₁]
  · rw [Category.assoc, hHq, hT₁]

end InfinityCat.CatLimits
