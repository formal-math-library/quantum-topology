import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Composition

/-!
# Adjointable morphisms of a product

When a bisimplicial space is levelwise equivalent to a product, a morphism with adjointable first
component and with second component an identity is adjointable: it lies in the homotopy fibre of
the second projection over an object, which is levelwise equivalent to the first factor.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.objectFibre`: the homotopy fibre over an object.
* `CobordismLow.DimensionTwo.DualPart.isAdjointable_of_pairing`
* `CobordismLow.DimensionTwo.DualPart.isAdjointable_of_components`: a morphism of a product with
  adjointable components is adjointable.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory Limits HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CobordismLow.DimensionTwo.DualPart

/-- The homotopy fibre of the second projection of a product of Kan complexes over a point is
equivalent to the first factor. -/
theorem isWeakEquivalence_fst_hoPullback_snd (X Y : SSet.{u}) [SSet.KanComplex X] (y : Y _⦋0⦌) :
    IsWeakEquivalence
      (hoPullback.fst (snd X Y) (SSet.const y : Δ[0] ⟶ Y) ≫ fst X Y) := by
  have := fibration_snd X Y
  let b : X ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from X
  have w : lift (𝟙 X) (SSet.const y) ≫ snd X Y = b ≫ (SSet.const y : Δ[0] ⟶ Y) := by
    simp [SSet.comp_const]
  have h : IsPullback (lift (𝟙 X) (SSet.const y)) b (snd X Y) (SSet.const y : Δ[0] ⟶ Y) := by
    refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => s.fst ≫ fst X Y) (fun s => ?_)
      (fun s => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m hm _ => ?_⟩⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      rw [Category.assoc, lift_snd, s.condition, SSet.comp_const, SSet.comp_const]
    · rw [← hm, Category.assoc, lift_fst, Category.comp_id]
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_of_fibration_fst h) ?_
  rw [hoPullback.lift_fst_assoc, lift_fst]
  exact isWeakEquivalence_id X

variable {Y Y₁ Y₂ : SimplicialObject (SimplicialObject SSet.{u})}

/-- A point of level `(0, 0)`, at every level. -/
def degeneracyPoint (z : levelPoint Y₂ 0) (a b : SimplexCategoryᵒᵖ) :
    ((Y₂.obj a).obj b) _⦋0⦌ :=
  ((Y₂.obj a).map (SimplexCategory.const b.unop ⦋0⦌ 0).op).app (op ⦋0⦌)
    (((Y₂.map (SimplexCategory.const a.unop ⦋0⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) z)

/-- Degenerate points are preserved by the maps in the second direction. -/
theorem map_right_degeneracyPoint (z : levelPoint Y₂ 0) (a : SimplexCategoryᵒᵖ)
    {b c : SimplexCategoryᵒᵖ} (θ : b ⟶ c) :
    ((Y₂.obj a).map θ).app (op ⦋0⦌) (degeneracyPoint z a b) = degeneracyPoint z a c := by
  rw [degeneracyPoint, ← NatTrans.comp_app_apply, ← Functor.map_comp]
  refine congrArg (fun e : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ c =>
    ((Y₂.obj a).map e).app (op ⦋0⦌) _) ?_
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- Degenerate points are preserved by the maps in the first direction. -/
theorem map_left_degeneracyPoint (z : levelPoint Y₂ 0) {a d : SimplexCategoryᵒᵖ} (θ : a ⟶ d)
    (b : SimplexCategoryᵒᵖ) :
    ((Y₂.map θ).app b).app (op ⦋0⦌) (degeneracyPoint z a b) = degeneracyPoint z d b := by
  rw [degeneracyPoint, ← NatTrans.comp_app_apply, (Y₂.map θ).naturality,
    NatTrans.comp_app_apply, degeneracyPoint]
  refine congrArg (((Y₂.obj d).map (SimplexCategory.const b.unop ⦋0⦌ 0).op).app (op ⦋0⦌)) ?_
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app, ← Functor.map_comp]
  refine congrArg (fun e : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ d =>
    ((Y₂.map e).app (op ⦋0⦌)).app (op ⦋0⦌) z) ?_
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

variable (p : Y ⟶ Y₁) (q : Y ⟶ Y₂) (z : levelPoint Y₂ 0)

/-- The homotopy fibre, at every level, of a map over an object of the target. -/
noncomputable def objectFibre : SimplicialObject (SimplicialObject SSet.{u}) where
  obj a :=
    { obj := fun b => hoPullback ((q.app a).app b)
        (SSet.const (degeneracyPoint z a b) : Δ[0] ⟶ _)
      map := fun {b c} θ => hoPullback.map ((Y.obj a).map θ) (𝟙 Δ[0]) ((Y₂.obj a).map θ)
        ((q.app a).naturality θ).symm
        (by rw [SSet.const_comp, Category.id_comp, map_right_degeneracyPoint])
      map_id := fun b => by simp
      map_comp := fun θ η => by
        rw [hoPullback.map_comp]
        simp only [CategoryTheory.Functor.map_comp, Category.comp_id] }
  map {a d} θ :=
    { app := fun b => hoPullback.map ((Y.map θ).app b) (𝟙 Δ[0]) ((Y₂.map θ).app b)
        (by rw [← NatTrans.comp_app, ← NatTrans.comp_app, q.naturality])
        (by rw [SSet.const_comp, Category.id_comp, map_left_degeneracyPoint])
      naturality := fun b c η => by
        dsimp only
        refine hoPullback.hom_ext ?_ ?_ ?_
        · simp only [Category.assoc, hoPullback.map_fst, hoPullback.map_fst_assoc,
            (Y.map θ).naturality η]
        · simp only [Category.assoc, hoPullback.map_snd, hoPullback.map_snd_assoc]
        · simp only [Category.assoc, hoPullback.map_path, hoPullback.map_path_assoc,
            ← CategoryTheory.Functor.map_comp, (Y₂.map θ).naturality η] }
  map_id a := by
    refine NatTrans.ext (funext fun b => ?_)
    simp
  map_comp θ η := by
    refine NatTrans.ext (funext fun b => ?_)
    simp only [NatTrans.comp_app, CategoryTheory.Functor.map_comp]
    refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp

/-- The inclusion of the homotopy fibre over an object. -/
noncomputable def objectFibreι : objectFibre q z ⟶ Y where
  app a :=
    { app := fun b => hoPullback.fst _ _
      naturality := fun b c η => by simp [objectFibre] }
  naturality a d θ := by
    refine NatTrans.ext (funext fun b => ?_)
    simp [objectFibre]

variable (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
  (hY₁ : ∀ a b, SSet.KanComplex ((Y₁.obj a).obj b))
  (hY₂ : ∀ a b, SSet.KanComplex ((Y₂.obj a).obj b))
  (hpq : ∀ a b, IsWeakEquivalence (lift ((p.app a).app b) ((q.app a).app b)))

include hY hY₂ in
/-- The homotopy fibre over an object has Kan levels. -/
theorem kanComplex_objectFibre (a b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((objectFibre q z).obj a).obj b) := by
  have := hY a b
  have := hY₂ a b
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact kanComplex_hoPullback _ _

include hY hY₁ hY₂ hpq in
/-- In a product the homotopy fibre over an object of the second factor is the first factor. -/
theorem isWeakEquivalence_objectFibreι_comp (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((objectFibreι q z ≫ p).app a).app b) := by
  have := hY a b
  have := hY₁ a b
  have := hY₂ a b
  have := kanComplex_tensor ((Y₁.obj a).obj b) ((Y₂.obj a).obj b)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let c : Δ[0] ⟶ (Y₂.obj a).obj b := SSet.const (degeneracyPoint z a b)
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := (q.app a).app b) (g := c)
    (f' := snd _ _) (g' := c) (hpq a b) (isWeakEquivalence_id Δ[0])
    (isWeakEquivalence_id ((Y₂.obj a).obj b)) (by simp) (by simp)
  have h := hm.comp (isWeakEquivalence_fst_hoPullback_snd ((Y₁.obj a).obj b) _
    (degeneracyPoint z a b))
  rw [hoPullback.map_fst_assoc, lift_fst] at h
  exact h

include hY hY₁ hY₂ hpq in
/-- In a product, a morphism with adjointable first component and identity second component is
adjointable. -/
theorem isAdjointable_of_pairing {e : levelPoint Y 1} (hp : IsAdjointable Y₁ (mapPoint p e))
    (hq : SSet.π₀.mk (mapPoint q e) = SSet.π₀.mk (degenerateSimplex Y₂ 1 z)) :
    IsAdjointable Y e := by
  have := hY₂ (op ⦋1⦌) (op ⦋0⦌)
  have ez : degeneracyPoint z (op ⦋1⦌) (op ⦋0⦌) = degenerateSimplex Y₂ 1 z := by
    rw [degeneracyPoint]
    have : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌ : SimplexCategoryᵒᵖ) := by
      rw [SimplexCategory.const_eq_id, op_id]
    rw [this, (Y₂.obj _).map_id]
    rfl
  obtain ⟨c, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge (mapPoint q e)
    (degeneracyPoint z (op ⦋1⦌) (op ⦋0⦌))).2
      (nonempty_edge_of_π₀_mk_eq _ (hq.trans (congrArg SSet.π₀.mk ez.symm)))
  let e' : levelPoint (objectFibre q z) 1 := SSet.yonedaEquiv (hoPullback.mk
    (SSet.const e) (𝟙 Δ[0]) c (by rw [SSet.const_comp]; exact h₀.symm)
    (by rw [Category.id_comp]; exact h₁.symm))
  have he : mapPoint (objectFibreι q z) e' = e := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv (hoPullback.mk_fst ..)).trans ?_
    exact SSet.yonedaEquiv_const e
  have h : IsAdjointable (objectFibre q z) e' := by
    refine IsAdjointable.of_map (objectFibreι q z ≫ p) (kanComplex_objectFibre q z hY hY₂) hY₁
      (isWeakEquivalence_objectFibreι_comp p q z hY hY₁ hY₂ hpq) ?_
    rw [← he] at hp
    exact hp
  exact he ▸ h.map (objectFibreι q z)

include hpq in
/-- In a product, points with components in the same path components are in one path
component. -/
theorem π₀_eq_of_components {a : ℕ} {x y : levelPoint Y a}
    (hp : SSet.π₀.mk (mapPoint p x) = SSet.π₀.mk (mapPoint p y))
    (hq : SSet.π₀.mk (mapPoint q x) = SSet.π₀.mk (mapPoint q y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  refine (hpq (op ⦋a⦌) (op ⦋0⦌)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact π₀_mk_prod_eq hp hq

include hpq in
/-- In a product, a pair of points is the pair of components of a point, up to paths. -/
theorem exists_components {a : ℕ} (x : levelPoint Y₁ a) (y : levelPoint Y₂ a) :
    ∃ s : levelPoint Y a, SSet.π₀.mk (mapPoint p s) = SSet.π₀.mk x ∧
      SSet.π₀.mk (mapPoint q s) = SSet.π₀.mk y := by
  obtain ⟨c, hc⟩ := (hpq (op ⦋a⦌) (op ⦋0⦌)).bijective_mapπ₀.2
    (SSet.π₀.mk (X := (Y₁.obj (op ⦋a⦌)).obj (op ⦋0⦌) ⊗ (Y₂.obj (op ⦋a⦌)).obj (op ⦋0⦌)) (x, y))
  obtain ⟨s, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  exact ⟨s, π₀_mk_app_eq (fst _ _) hc, π₀_mk_app_eq (snd _ _) hc⟩

/-- The edge between two vertices of a degenerate triangle. -/
theorem edgeOf_levelMap_σ (x : levelPoint Y 1) :
    (edgeOf Y (levelMap (SimplexCategory.σ (1 : Fin 2)) x) 0 1 = x ∧
      edgeOf Y (levelMap (SimplexCategory.σ (1 : Fin 2)) x) 1 2 =
        degenerateSimplex Y 1 (endOf x) ∧
      edgeOf Y (levelMap (SimplexCategory.σ (1 : Fin 2)) x) 0 2 = x) ∧
    edgeOf Y (levelMap (SimplexCategory.σ (0 : Fin 2)) x) 0 1 =
        degenerateSimplex Y 1 (startOf x) ∧
      edgeOf Y (levelMap (SimplexCategory.σ (0 : Fin 2)) x) 1 2 = x ∧
      edgeOf Y (levelMap (SimplexCategory.σ (0 : Fin 2)) x) 0 2 = x := by
  have h : ∀ (θ : ⦋2⦌ ⟶ ⦋1⦌) (i j : Fin 3) (φ : ⦋1⦌ ⟶ ⦋1⦌),
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left ≫ θ = φ →
      edgeOf Y (levelMap θ x) i j = levelMap φ x := fun θ i j φ e =>
    IsPinned.levelMap_levelMap e x
  have hid : levelMap (𝟙 (⦋1⦌ : SimplexCategory)) x = x := by
    show ((Y.map (𝟙 _ : ⦋1⦌ ⟶ ⦋1⦌).op).app (op ⦋0⦌)).app (op ⦋0⦌) x = x
    rw [op_id, Y.map_id]
    rfl
  have hc : ∀ i : Fin 2,
      levelMap (SimplexCategory.const ⦋1⦌ ⦋1⦌ i) x =
        degenerateSimplex Y 1 (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) x) := fun i =>
    (IsPinned.levelMap_levelMap (φ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      (θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (SimplexCategory.const_comp ⦋1⦌ _ 0) x).symm
  refine ⟨⟨(h _ 0 1 _ (by decide)).trans hid, ?_, (h _ 0 2 _ (by decide)).trans hid⟩, ?_,
    (h _ 1 2 _ (by decide)).trans hid, (h _ 0 2 _ (by decide)).trans hid⟩
  · refine (h _ 1 2 (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) (by decide)).trans ((hc 1).trans ?_)
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => degenerateSimplex Y 1 (levelMap θ x)) (by decide)
  · refine (h _ 0 1 (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) (by decide)).trans ((hc 0).trans ?_)
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => degenerateSimplex Y 1 (levelMap θ x)) (by decide)

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))

include hY hY₁ hY₂ hpq hrows hcols hc₁ hc₂ in
/-- In a product, a morphism with adjointable components is adjointable. -/
theorem isAdjointable_of_components {e : levelPoint Y 1}
    (hp : IsAdjointable Y₁ (mapPoint p e)) (hq : IsAdjointable Y₂ (mapPoint q e)) :
    IsAdjointable Y e := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_components p q hpq
    (levelMap (SimplexCategory.σ (1 : Fin 2)) (mapPoint p e))
    (levelMap (SimplexCategory.σ (0 : Fin 2)) (mapPoint q e))
  obtain ⟨⟨a₀, a₁, a₂⟩, -⟩ := edgeOf_levelMap_σ (Y := Y₁) (mapPoint p e)
  obtain ⟨-, b₀, b₁, b₂⟩ := edgeOf_levelMap_σ (Y := Y₂) (mapPoint q e)
  have side : ∀ {Y' : SimplicialObject (SimplicialObject SSet.{u})} (r : Y ⟶ Y')
      {x : levelPoint Y' 2} {c : levelPoint Y' 1} {i j : Fin 3},
      SSet.π₀.mk (mapPoint r s) = SSet.π₀.mk x → edgeOf Y' x i j = c →
      SSet.π₀.mk (mapPoint r (edgeOf Y s i j)) = SSet.π₀.mk c := fun r _ _ i j h h' =>
    (congrArg SSet.π₀.mk (edgeOf_map r s i j).symm).trans
      ((IsMarked.π₀_levelMap_eq _ h).trans (congrArg SSet.π₀.mk h'))
  have hqp : ∀ a b, IsWeakEquivalence (lift ((q.app a).app b) ((p.app a).app b)) := fun a b => by
    have h := (hpq a b).comp (isWeakEquivalence_of_isIso (β_ _ _).hom)
    rwa [show lift ((p.app a).app b) ((q.app a).app b) ≫ (β_ _ _).hom =
      lift ((q.app a).app b) ((p.app a).app b) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)] at h
  have key : IsAdjointable Y (edgeOf Y s 0 2) := isAdjointable_composite hrows hcols hc₁ hc₂
    (isAdjointable_of_pairing p q _ hY hY₁ hY₂ hpq (hp.congr (side p hs₁ a₀).symm)
      (side q hs₂ b₀))
    (isAdjointable_of_pairing q p _ hY hY₂ hY₁ hqp (hq.congr (side q hs₂ b₁).symm)
      (side p hs₁ a₁))
  exact key.congr (π₀_eq_of_components p q hpq (side p hs₁ a₂) (side q hs₂ b₂))

end CobordismLow.DimensionTwo.DualPart
