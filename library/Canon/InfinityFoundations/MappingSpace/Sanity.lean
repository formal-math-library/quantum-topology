import Canon.InfinityFoundations.MappingSpace
import Canon.AlgebraicTopology.Quasicategory.MappingSpace
import Canon.AlgebraicTopology.Quasicategory.JoinSlice.Sanity
import Canon.Lemmas.Quasicategory.MapSpace
import Canon.Lemmas.SatakeTheory.DisjointAction.SliceFibration

/-!
# Tests of the right and left mapping spaces and of their comparison maps

The projection of the slice under a vertex is a left fibration, and for the nerve of a category it
is the forgetful functor of the category under an object.  The simplices of the right and left
mapping spaces are the cones with a constant base, so their vertices are the edges from `x` to `y`;
the comparison maps send such an edge to itself and are monomorphisms, and the fibres of the fat
slices are the mapping space.  The projection and the comparison maps of slices are the only natural
maps that are not constant.  A triangle with one edge collapsed tells the right, the left and the
whole mapping space apart.
-/

namespace InfinityFoundations.MappingSpaceSanity

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inl inr inl' inr'
  tensorObjOf tensorHomOf inl_comp_tensorHom inr_comp_tensorHom)
open SSet.JoinSliceSanity (toZero)
open FoundationalLemmas.CoCartesianSlice (leg₀ ofLeg₀ leg₀_injective leg₀_ofLeg₀ leg₀_map extend₀_δ
  map_first_leg₀ extend₀ extend₀_zero extend₀_succ)

variable {C : SSet.{u}}

/-! ### The ordinal sum with a point -/

/-- The base of a cone over is the face opposite to the last vertex. -/
lemma inl'_over (n : SimplexCategory) :
    inl' n ⦋0⦌ = SimplexCategory.δ (Fin.last (n.len + 1)) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  exact Fin.ext ((congrArg Fin.val (AugmentedSimplexCategory.inl'_eval n ⦋0⦌ i)).trans
    (congrArg Fin.val (Fin.succAbove_last_apply i)).symm)

/-- The point of a cone over is the last vertex. -/
lemma inr'_over (n : SimplexCategory) :
    inr' n ⦋0⦌ = SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ (Fin.last _) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  refine Fin.ext ((congrArg Fin.val (AugmentedSimplexCategory.inr'_eval n ⦋0⦌ i)).trans ?_)
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  rfl

/-- The point of a cone under is the first vertex. -/
lemma inl'_under (n : SimplexCategory) :
    inl' ⦋0⦌ n = SimplexCategory.const ⦋0⦌ (tensorObjOf ⦋0⦌ n) 0 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  refine Fin.ext ((congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋0⦌ n i)).trans ?_)
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  rfl

/-! ### Cones determine the simplices of the slices over and under a vertex -/

/-- A simplex over `y` is determined by its cone. -/
lemma coneOver_injective (y : C _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (coneOver : (SSet.sliceOverVertex y).obj n → _) := by
  intro s t h
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_))
  obtain rfl : σ = (equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj (Δ[0] : SSet.{u}))).map
        (toZero b.unop).op conePoint := by
    obtain ⟨_ | _⟩ := b
    · exact (SSet.stdSimplex.objEquiv.subsingleton :
        Subsingleton ((Δ[0] : SSet.{u}).obj _)).elim _ _
    · exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  refine (NatTrans.naturality_apply s.1 (toZero b.unop).op conePoint).trans ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply t.1 (toZero b.unop).op conePoint).symm
  exact congrArg _ h

/-- A simplex under `x` is determined by its cone. -/
lemma coneUnder_injective (x : C _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (coneUnder : (SSet.sliceUnderVertex x).obj n → _) := by
  intro s t h
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_))
  obtain rfl : σ = (equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj (Δ[0] : SSet.{u}))).map
        (toZero b.unop).op conePoint := by
    obtain ⟨_ | _⟩ := b
    · exact (SSet.stdSimplex.objEquiv.subsingleton :
        Subsingleton ((Δ[0] : SSet.{u}).obj _)).elim _ _
    · exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  refine (NatTrans.naturality_apply s.1 (toZero b.unop).op conePoint).trans ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply t.1 (toZero b.unop).op conePoint).symm
  exact congrArg _ h

/-- Every simplex of one dimension more with last vertex `y` is the cone of a simplex over `y`. -/
lemma coneOver_surjective {y : C _⦋0⦌} {n : SimplexCategory}
    (σ : C.obj (op (tensorObjOf n ⦋0⦌))) (hσ : C.map (inr' n ⦋0⦌).op σ = y) :
    ∃ s : (SSet.sliceOverVertex y).obj (op n), coneOver s = σ := by
  let C' := equivAugmentedSimplicialObject.inverse.obj
    ((SimplicialObject.trivAugmentation _).obj C)
  refine ⟨⟨{ app := fun b ↦ ↾fun _ ↦ C'.map (WithInitial.of n ◁ toZero b.unop).op σ
             naturality := fun b b' g ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ ?_ }, ?_⟩, ?_⟩
  · change C'.map (WithInitial.of n ◁ toZero b'.unop).op σ =
      C'.map (WithInitial.of n ◁ g.unop).op (C'.map (WithInitial.of n ◁ toZero b.unop).op σ)
    refine Eq.trans ?_ (Functor.map_comp_apply C' _ _ _)
    rw [← op_comp, ← MonoidalCategory.whiskerLeft_comp, Subsingleton.elim (g.unop ≫ _) _]
  · rintro ⟨b⟩ τ
    cases b with
    | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    | of k =>
      change C'.map (inr (WithInitial.of n) (WithInitial.of k)).op
        (C'.map (WithInitial.of n ◁ toZero (WithInitial.of k)).op σ) = _
      refine (Functor.map_comp_apply C' _ _ _).symm.trans ?_
      have key : inr (WithInitial.of n) (WithInitial.of k) ≫
          WithInitial.of n ◁ toZero (WithInitial.of k) =
            toZero (WithInitial.of k) ≫ inr (WithInitial.of n) (WithInitial.of ⦋0⦌) := by
        rw [← MonoidalCategory.id_tensorHom, inr_comp_tensorHom]
      rw [← op_comp, key, op_comp]
      refine (Functor.map_comp_apply C' _ _ _).trans ?_
      exact congrArg (C.map (SimplexCategory.const k ⦋0⦌ 0).op) hσ
  · change C'.map (WithInitial.of n ◁ toZero (WithInitial.of ⦋0⦌)).op σ = σ
    rw [Subsingleton.elim (toZero _) (𝟙 _), MonoidalCategory.whiskerLeft_id, op_id]
    exact Functor.map_id_apply C' (op (WithInitial.of n ⊗ WithInitial.of ⦋0⦌)) σ

/-- Every simplex of one dimension more with first vertex `x` is the cone of a simplex under
`x`. -/
lemma coneUnder_surjective {x : C _⦋0⦌} {n : SimplexCategory}
    (σ : C.obj (op (tensorObjOf ⦋0⦌ n))) (hσ : C.map (inl' ⦋0⦌ n).op σ = x) :
    ∃ s : (SSet.sliceUnderVertex x).obj (op n), coneUnder s = σ := by
  let C' := equivAugmentedSimplicialObject.inverse.obj
    ((SimplicialObject.trivAugmentation _).obj C)
  refine ⟨⟨{ app := fun b ↦ ↾fun _ ↦ C'.map (toZero b.unop ▷ WithInitial.of n).op σ
             naturality := fun b b' g ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ ?_ }, ?_⟩, ?_⟩
  · change C'.map (toZero b'.unop ▷ WithInitial.of n).op σ =
      C'.map (g.unop ▷ WithInitial.of n).op (C'.map (toZero b.unop ▷ WithInitial.of n).op σ)
    refine Eq.trans ?_ (Functor.map_comp_apply C' _ _ _)
    rw [← op_comp, ← MonoidalCategory.comp_whiskerRight, Subsingleton.elim (g.unop ≫ _) _]
  · rintro ⟨b⟩ τ
    cases b with
    | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    | of k =>
      change C'.map (inl (WithInitial.of k) (WithInitial.of n)).op
        (C'.map (toZero (WithInitial.of k) ▷ WithInitial.of n).op σ) = _
      refine (Functor.map_comp_apply C' _ _ _).symm.trans ?_
      have key : inl (WithInitial.of k) (WithInitial.of n) ≫
          toZero (WithInitial.of k) ▷ WithInitial.of n =
            toZero (WithInitial.of k) ≫ inl (WithInitial.of ⦋0⦌) (WithInitial.of n) := by
        rw [← MonoidalCategory.tensorHom_id, inl_comp_tensorHom]
      rw [← op_comp, key, op_comp]
      refine (Functor.map_comp_apply C' _ _ _).trans ?_
      exact congrArg (C.map (SimplexCategory.const k ⦋0⦌ 0).op) hσ
  · change C'.map (toZero (WithInitial.of ⦋0⦌) ▷ WithInitial.of n).op σ = σ
    rw [Subsingleton.elim (toZero _) (𝟙 _), MonoidalCategory.id_whiskerRight, op_id]
    exact Functor.map_id_apply C' (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of n)) σ

/-! ### The projection of the slice under a vertex -/

/-- A vertex of the slice under `x` goes to the target of its edge. -/
theorem forget_vertex (x : C _⦋0⦌) (v : (SSet.sliceUnderVertex x) _⦋0⦌) :
    (sliceUnderVertexForget x).app (op ⦋0⦌) v = C.δ 0 (coneUnder v : C _⦋1⦌) := by
  refine (coneUnder_base v).trans ?_
  exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ C.map f.op (coneUnder v : C _⦋1⦌))
    (SimplexCategory.Hom.ext_zero_left _ _ rfl)

/-- An `n`-simplex of the slice under `x` goes to the face of its cone opposite to the first
vertex. -/
theorem forget_eq_face (x : C _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (v : (SSet.sliceUnderVertex x).obj n) (i : Fin (n.unop.len + 1)) :
    C.map (SimplexCategory.const ⦋0⦌ n.unop i).op ((sliceUnderVertexForget x).app n v) =
      C.map (SimplexCategory.const ⦋0⦌ (tensorObjOf ⦋0⦌ n.unop)
        ((inr' ⦋0⦌ n.unop).toOrderHom i)).op (coneUnder v) := by
  rw [coneUnder_base, ← Functor.map_comp_apply]
  rfl

/-- The vertices in the image are the targets of the edges out of `x`. -/
theorem exists_forget_eq_iff (x y : C _⦋0⦌) :
    (∃ v, (sliceUnderVertexForget x).app (op ⦋0⦌) v = y) ↔
      ∃ e : C _⦋1⦌, C.δ 1 e = x ∧ C.δ 0 e = y := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, (SSet.sliceUnderVertex_vertex_iff x _).1 ⟨v, rfl⟩, (forget_vertex x v).symm⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨v, rfl⟩ := (SSet.sliceUnderVertex_vertex_iff x e).2 he
    exact ⟨v, forget_vertex x v⟩

/-- The final vertex of the interval has nothing but itself under it. -/
theorem not_exists_forget_eq_zero :
    ¬ ∃ v, (sliceUnderVertexForget (SSet.stdSimplex.obj₀Equiv.symm 1 :
      (Δ[1] : SSet.{u}) _⦋0⦌)).app (op ⦋0⦌) v = SSet.stdSimplex.obj₀Equiv.symm 0 := by
  rw [exists_forget_eq_iff]
  rintro ⟨e, h₁, h₀⟩
  have h := (SSet.stdSimplex.asOrderHom e).monotone (Fin.zero_le 1)
  have h10 : (1 : Fin 2) ≤ 0 :=
    ((congrArg SSet.stdSimplex.obj₀Equiv h₁).trans (Equiv.apply_symm_apply _ _)).symm.le.trans
      (h.trans ((congrArg SSet.stdSimplex.obj₀Equiv h₀).trans (Equiv.apply_symm_apply _ _)).le)
  exact absurd h10 (by decide)

/-! ### Simplices of a fibre -/

/-- A simplex of a fibre product is determined by its two projections. -/
lemma pullback_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {n : SimplexCategory}
    {a b : (pullback f g).obj (op n)}
    (h₁ : (pullback.fst f g).app (op n) a = (pullback.fst f g).app (op n) b)
    (h₂ : (pullback.snd f g).app (op n) a = (pullback.snd f g).app (op n) b) : a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

/-- A compatible pair of simplices gives one of the fibre product. -/
lemma pullback_exists {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) {n : SimplexCategory}
    (a : X.obj (op n)) (b : Y.obj (op n)) (h : f.app _ a = g.app _ b) :
    ∃ c, (pullback.fst f g).app (op n) c = a ∧ (pullback.snd f g).app (op n) c = b := by
  refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b)
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]; exact h))), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- The only simplex of each dimension of the point. -/
def pointSimplex (n : SimplexCategory) : (Δ[0] : SSet.{u}).obj (op n) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n ⦋0⦌ 0)

/-- The point has one simplex in each dimension. -/
lemma pointSimplex_eq {n : SimplexCategory} (a : (Δ[0] : SSet.{u}).obj (op n)) :
    a = pointSimplex n :=
  (SSet.stdSimplex.objEquiv.subsingleton : Subsingleton ((Δ[0] : SSet.{u}).obj _)).elim _ _

/-! ### The simplices of the right and left mapping spaces -/

/-- The cone of a simplex of the right mapping space. -/
noncomputable def rightCone {x y : C _⦋0⦌} {n : SimplexCategory}
    (v : (rightMappingSpace x y).obj (op n)) : C.obj (op (tensorObjOf n ⦋0⦌)) :=
  coneOver ((pullback.fst (Export.sliceOverVertexForget y)
    (SSet.const x : Δ[0] ⟶ C)).app (op n) v)

/-- The cone of a simplex of the left mapping space. -/
noncomputable def leftCone {x y : C _⦋0⦌} {n : SimplexCategory}
    (v : (leftMappingSpace x y).obj (op n)) : C.obj (op (tensorObjOf ⦋0⦌ n)) :=
  coneUnder ((pullback.fst (sliceUnderVertexForget x)
    (SSet.const y : Δ[0] ⟶ C)).app (op n) v)

/-- The simplices of `Hom^R(x, y)` are the cones with last vertex `y` and base constant at `x`. -/
theorem rightCone_bijOn (x y : C _⦋0⦌) (n : SimplexCategory) :
    Function.Injective (rightCone : (rightMappingSpace x y).obj (op n) → _) ∧
      ∀ σ : C.obj (op (tensorObjOf n ⦋0⦌)),
        (∃ v : (rightMappingSpace x y).obj (op n), rightCone v = σ) ↔
          C.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ (Fin.last _)).op σ = y ∧
            C.map (SimplexCategory.δ (Fin.last (n.len + 1))).op σ =
              C.map (SimplexCategory.const n ⦋0⦌ 0).op x := by
  refine ⟨fun a b h ↦ pullback_ext (coneOver_injective y _ h)
    ((pointSimplex_eq _).trans (pointSimplex_eq _).symm), fun σ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨v, rfl⟩
    rw [← inr'_over, ← inl'_over]
    refine ⟨coneOver_vertex _, (coneOver_base _).symm.trans ?_⟩
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition
        (f := Export.sliceOverVertexForget y) (g := (SSet.const x : Δ[0] ⟶ C))) (op n)) v
  · rintro ⟨h₁, h₂⟩
    rw [← inr'_over] at h₁
    rw [← inl'_over] at h₂
    obtain ⟨s, rfl⟩ := coneOver_surjective σ h₁
    obtain ⟨v, hv, -⟩ := pullback_exists (Export.sliceOverVertexForget y)
      (SSet.const x : Δ[0] ⟶ C) s (pointSimplex n) ((coneOver_base s).trans h₂)
    exact ⟨v, congrArg coneOver hv⟩

/-- The simplices of `Hom^L(x, y)` are the cones with first vertex `x` and base constant at `y`. -/
theorem leftCone_bijOn (x y : C _⦋0⦌) (n : SimplexCategory) :
    Function.Injective (leftCone : (leftMappingSpace x y).obj (op n) → _) ∧
      ∀ σ : C.obj (op (tensorObjOf ⦋0⦌ n)),
        (∃ v : (leftMappingSpace x y).obj (op n), leftCone v = σ) ↔
          C.map (SimplexCategory.const ⦋0⦌ (tensorObjOf ⦋0⦌ n) 0).op σ = x ∧
            C.map (inr' ⦋0⦌ n).op σ = C.map (SimplexCategory.const n ⦋0⦌ 0).op y := by
  refine ⟨fun a b h ↦ pullback_ext (coneUnder_injective x _ h)
    ((pointSimplex_eq _).trans (pointSimplex_eq _).symm), fun σ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨v, rfl⟩
    rw [← inl'_under]
    refine ⟨coneUnder_vertex _, (coneUnder_base _).symm.trans ?_⟩
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition
        (f := sliceUnderVertexForget x) (g := (SSet.const y : Δ[0] ⟶ C))) (op n)) v
  · rintro ⟨h₁, h₂⟩
    rw [← inl'_under] at h₁
    obtain ⟨s, rfl⟩ := coneUnder_surjective σ h₁
    obtain ⟨v, hv, -⟩ := pullback_exists (sliceUnderVertexForget x)
      (SSet.const y : Δ[0] ⟶ C) s (pointSimplex n) ((coneUnder_base s).trans h₂)
    exact ⟨v, congrArg coneUnder hv⟩

/-- The ordinal sum of an operator with a point fixes the added last vertex. -/
lemma tensorHomOf_eq_addTop {m n : SimplexCategory} (θ : m ⟶ n) :
    tensorHomOf θ (𝟙 ⦋0⦌) = SimplexCategory.addTop.map θ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  induction i using Fin.lastCases (n := m.len + 1) with
  | last =>
    have h := congrArg (fun f ↦ f.toOrderHom 0) (inr_comp_tensorHom
      (x₁ := WithInitial.of m) (y₁ := WithInitial.of n) θ (𝟙 (WithInitial.of ⦋0⦌)))
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg _ (congrArg (fun f ↦ f.toOrderHom 0) (inr'_over m)).symm
    · exact (congrArg (fun f ↦ f.toOrderHom 0) (inr'_over n)).trans
        (SimplexCategory.addTop_map_apply_last θ).symm
  | cast i =>
    have h := congrArg (fun f ↦ f.toOrderHom i) (inl_comp_tensorHom
      (x₁ := WithInitial.of m) (y₁ := WithInitial.of n) θ (𝟙 (WithInitial.of ⦋0⦌)))
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg _ ((congrArg (fun f ↦ f.toOrderHom i) (inl'_over m)).trans
        (Fin.succAbove_last_apply i)).symm
    · exact ((congrArg (fun f ↦ f.toOrderHom (θ.toOrderHom i)) (inl'_over n)).trans
        (Fin.succAbove_last_apply _)).trans (SimplexCategory.addTop_map_apply_castSucc θ i).symm

/-- `Hom^R(x, y)` is the subcomplex of the décalage that describes it by its simplices. -/
theorem nonempty_rightMappingSpace_iso_homR (x y : C _⦋0⦌) :
    Nonempty (rightMappingSpace x y ≅ (SSet.homR C x y).toSSet) := by
  refine ⟨NatIso.ofComponents (fun n ↦ (Equiv.ofBijective
    (fun v : (rightMappingSpace x y).obj (op n.unop) ↦ (⟨rightCone v,
      ((rightCone_bijOn x y n.unop).2 _).1 ⟨v, rfl⟩⟩ :
        (SSet.homR C x y).toSSet.obj (op n.unop)))
      ⟨fun a b h ↦ (rightCone_bijOn x y n.unop).1 (congrArg Subtype.val h), fun σ ↦ ?_⟩).toIso)
    fun {m n} θ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext ?_⟩
  · obtain ⟨v, hv⟩ := ((rightCone_bijOn x y n.unop).2 σ.1).2 σ.2
    exact ⟨v, Subtype.ext hv⟩
  · change rightCone ((rightMappingSpace x y).map θ v) =
      C.map (SimplexCategory.addTop.map θ.unop).op (rightCone v)
    rw [← tensorHomOf_eq_addTop]
    exact congrArg coneOver (NatTrans.naturality_apply
      (pullback.fst (Export.sliceOverVertexForget y) (SSet.const x : Δ[0] ⟶ C)) θ v)

/-- The comparison of `[n + 1]` with the ordinal sum `[0] ⊕ [n]`. -/
def castUnder (n : SimplexCategory) : ⦋n.len + 1⦌ ⟶ tensorObjOf ⦋0⦌ n :=
  SimplexCategory.mkHom ⟨fun i ↦ i.cast (by simp), fun _ _ h ↦ h⟩

/-- The comparison of the ordinal sum `[0] ⊕ [n]` with `[n + 1]`. -/
def uncastUnder (n : SimplexCategory) : tensorObjOf ⦋0⦌ n ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.mkHom ⟨fun i ↦ i.cast (by simp), fun _ _ h ↦ h⟩

/-- The two comparisons are inverse. -/
lemma castUnder_uncastUnder (n : SimplexCategory) :
    castUnder n ≫ uncastUnder n = 𝟙 _ ∧ uncastUnder n ≫ castUnder n = 𝟙 _ :=
  ⟨SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)),
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))⟩

/-- The base of a cone under is the face opposite to the first vertex. -/
lemma inr'_under (n : SimplexCategory) :
    inr' ⦋0⦌ n = SimplexCategory.δ (0 : Fin (n.len + 2)) ≫ castUnder n := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  rw [AugmentedSimplexCategory.inr'_eval]
  refine Fin.ext ?_
  change 1 + i.val = (Fin.succAbove 0 i).val
  rw [Fin.succAbove_zero, Fin.val_succ]
  omega

/-- The point of a cone under, through the comparison. -/
lemma inl'_under_cast (n : SimplexCategory) :
    inl' ⦋0⦌ n = SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0 ≫ castUnder n := by
  refine (inl'_under n).trans (SimplexCategory.Hom.ext_zero_left _ _ ?_)
  exact Fin.ext rfl

/-- The ordinal sum of a point with an operator fixes the added first vertex. -/
lemma castUnder_natural {m n : SimplexCategory} (θ : m ⟶ n) :
    castUnder m ≫ tensorHomOf (𝟙 ⦋0⦌) θ = SimplexCategory.addBottom.map θ ≫ castUnder n := by
  have hl : inl' ⦋0⦌ m ≫ tensorHomOf (𝟙 ⦋0⦌) θ = 𝟙 _ ≫ inl' ⦋0⦌ n :=
    inl_comp_tensorHom (x₂ := WithInitial.of m) (y₂ := WithInitial.of n)
      (𝟙 (WithInitial.of ⦋0⦌)) θ
  have hr : inr' ⦋0⦌ m ≫ tensorHomOf (𝟙 ⦋0⦌) θ = θ ≫ inr' ⦋0⦌ n :=
    inr_comp_tensorHom (x₂ := WithInitial.of m) (y₂ := WithInitial.of n)
      (𝟙 (WithInitial.of ⦋0⦌)) θ
  rw [inl'_under_cast, inl'_under_cast, Category.assoc, Category.id_comp] at hl
  rw [inr'_under, inr'_under, Category.assoc] at hr
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  induction i using Fin.cases (n := m.len + 1) with
  | zero =>
    refine (congrArg (fun f : ⦋0⦌ ⟶ tensorObjOf ⦋0⦌ n ↦ f.toOrderHom 0) hl).trans ?_
    exact (congrArg (castUnder n).toOrderHom (SimplexCategory.addBottom_map_apply_zero θ)).symm
  | succ i =>
    refine Eq.trans ?_ ((congrArg (fun f : m ⟶ tensorObjOf ⦋0⦌ n ↦ f.toOrderHom i) hr).trans ?_)
    · exact congrArg (fun j ↦ (tensorHomOf (𝟙 ⦋0⦌) θ).toOrderHom ((castUnder m).toOrderHom j))
        (congrFun Fin.succAbove_zero i).symm
    · exact congrArg (castUnder n).toOrderHom ((congrFun Fin.succAbove_zero _).trans
        (SimplexCategory.addBottom_map_apply_succ θ i).symm)

/-- The simplex of one dimension more of a simplex of `Hom^L(x, y)` lies in the subcomplex that
describes it by its simplices. -/
lemma leftCone_mem_homL {x y : C _⦋0⦌} {n : SimplexCategory}
    (v : (leftMappingSpace x y).obj (op n)) :
    C.map (castUnder n).op (leftCone v) ∈ (SSet.homL C x y).obj (op n) := by
  obtain ⟨h₀, h₁⟩ := ((leftCone_bijOn x y n).2 _).1 ⟨v, rfl⟩
  rw [← inl'_under, inl'_under_cast] at h₀
  rw [inr'_under] at h₁
  refine ⟨?_, ?_⟩
  · exact ((Functor.map_comp_apply C _ _ _).symm.trans h₀)
  · exact ((Functor.map_comp_apply C _ _ _).symm.trans h₁)

/-- `Hom^L(x, y)` is the subcomplex of the décalage that describes it by its simplices. -/
theorem nonempty_leftMappingSpace_iso_homL (x y : C _⦋0⦌) :
    Nonempty (leftMappingSpace x y ≅ (SSet.homL C x y).toSSet) := by
  refine ⟨NatIso.ofComponents (fun n ↦ (Equiv.ofBijective
    (fun v : (leftMappingSpace x y).obj (op n.unop) ↦ (⟨C.map (castUnder n.unop).op (leftCone v),
      leftCone_mem_homL v⟩ : (SSet.homL C x y).toSSet.obj (op n.unop)))
      ⟨fun a b h ↦ (leftCone_bijOn x y n.unop).1 ?_, fun σ ↦ ?_⟩).toIso)
    fun {m n} θ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext ?_⟩
  · have h' := congrArg (C.map (uncastUnder n.unop).op) (congrArg Subtype.val h)
    simp only [← Functor.map_comp_apply, ← op_comp, (castUnder_uncastUnder n.unop).2, op_id,
      Functor.map_id_apply] at h'
    exact h'
  · have e : ∀ {k : SimplexCategory} (f : k ⟶ ⦋n.unop.len + 1⦌),
        C.map (f ≫ castUnder n.unop).op (C.map (uncastUnder n.unop).op σ.1) = C.map f.op σ.1 := by
      intro k f
      refine (Functor.map_comp_apply C _ _ _).symm.trans ?_
      rw [← op_comp, Category.assoc, (castUnder_uncastUnder n.unop).1, Category.comp_id]
    obtain ⟨v, hv⟩ := ((leftCone_bijOn x y n.unop).2 (C.map (uncastUnder n.unop).op σ.1)).2
      ⟨by rw [← inl'_under, inl'_under_cast]; exact (e _).trans σ.2.1,
       by rw [inr'_under]; exact (e _).trans σ.2.2⟩
    refine ⟨v, Subtype.ext ?_⟩
    change C.map (castUnder n.unop).op (leftCone v) = σ.1
    rw [hv]
    have h' := e (𝟙 _)
    rw [Category.id_comp, op_id] at h'
    exact h'.trans (Functor.map_id_apply C _ _)
  · change C.map (castUnder n.unop).op (leftCone ((leftMappingSpace x y).map θ v)) =
      C.map (SimplexCategory.addBottom.map θ.unop).op (C.map (castUnder m.unop).op (leftCone v))
    have h : leftCone ((leftMappingSpace x y).map θ v) =
        C.map (tensorHomOf (𝟙 ⦋0⦌) θ.unop).op (leftCone v) := by
      refine (congrArg coneUnder (NatTrans.naturality_apply
        (pullback.fst (sliceUnderVertexForget x) (SSet.const y : Δ[0] ⟶ C)) θ v)).trans ?_
      rfl
    rw [h]
    refine (Functor.map_comp_apply C _ _ _).symm.trans
      (Eq.trans ?_ (Functor.map_comp_apply C _ _ _))
    exact congrArg (fun f ↦ C.map (Quiver.Hom.op f) (leftCone v)) (castUnder_natural θ.unop)

/-- The vertices of `Hom^R(x, y)` are the edges from `x` to `y`. -/
theorem exists_rightCone_eq_iff (x y : C _⦋0⦌) (e : C _⦋1⦌) :
    (∃ v : (rightMappingSpace x y) _⦋0⦌, rightCone v = e) ↔ C.δ 1 e = x ∧ C.δ 0 e = y := by
  refine ((rightCone_bijOn x y ⦋0⦌).2 e).trans (and_comm.trans (and_congr ?_ ?_))
  · rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]
    rfl
  · rw [show SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ (Fin.last _) = SimplexCategory.δ 0 from
      SimplexCategory.Hom.ext_zero_left _ _ rfl]
    rfl

/-- The vertices of `Hom^L(x, y)` are the edges from `x` to `y`. -/
theorem exists_leftCone_eq_iff (x y : C _⦋0⦌) (e : C _⦋1⦌) :
    (∃ v : (leftMappingSpace x y) _⦋0⦌, leftCone v = e) ↔ C.δ 1 e = x ∧ C.δ 0 e = y := by
  refine ((leftCone_bijOn x y ⦋0⦌).2 e).trans (and_congr ?_ ?_)
  · rw [show SimplexCategory.const ⦋0⦌ (tensorObjOf ⦋0⦌ ⦋0⦌) 0 = SimplexCategory.δ 1 from
      SimplexCategory.Hom.ext_zero_left _ _ rfl]
    rfl
  · rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply,
      show inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 0 from SimplexCategory.Hom.ext_zero_left _ _ rfl]
    rfl

/-- In the interval there is a right and a left morphism from `0` to `1` and none back. -/
theorem interval_vertices :
    Nonempty ((rightMappingSpace (C := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 0)
        (SSet.stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌) ∧
      Nonempty ((leftMappingSpace (C := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 0)
        (SSet.stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌) ∧
      IsEmpty ((rightMappingSpace (C := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 1)
        (SSet.stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌) ∧
      IsEmpty ((leftMappingSpace (C := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 1)
        (SSet.stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌) := by
  have none : ∀ e : (Δ[1] : SSet.{u}) _⦋1⦌,
      ¬ ((Δ[1] : SSet.{u}).δ 1 e = SSet.stdSimplex.obj₀Equiv.symm 1 ∧
        (Δ[1] : SSet.{u}).δ 0 e = SSet.stdSimplex.obj₀Equiv.symm 0) := by
    rintro e ⟨h₁, h₀⟩
    have h := (SSet.stdSimplex.asOrderHom e).monotone (Fin.zero_le 1)
    have h10 : (1 : Fin 2) ≤ 0 :=
      ((congrArg SSet.stdSimplex.obj₀Equiv h₁).trans (Equiv.apply_symm_apply _ _)).symm.le.trans
        (h.trans ((congrArg SSet.stdSimplex.obj₀Equiv h₀).trans (Equiv.apply_symm_apply _ _)).le)
    exact absurd h10 (by decide)
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  have he : (Δ[1] : SSet.{u}).δ 1 e = SSet.stdSimplex.obj₀Equiv.symm 0 ∧
      (Δ[1] : SSet.{u}).δ 0 e = SSet.stdSimplex.obj₀Equiv.symm 1 :=
    ⟨SSet.stdSimplex.obj₀Equiv.injective rfl, SSet.stdSimplex.obj₀Equiv.injective rfl⟩
  obtain ⟨v, -⟩ := (exists_rightCone_eq_iff _ _ e).2 he
  obtain ⟨w, -⟩ := (exists_leftCone_eq_iff _ _ e).2 he
  exact ⟨⟨v⟩, ⟨w⟩, ⟨fun v ↦ none _ ((exists_rightCone_eq_iff _ _ _).1 ⟨v, rfl⟩)⟩,
    ⟨fun v ↦ none _ ((exists_leftCone_eq_iff _ _ _).1 ⟨v, rfl⟩)⟩⟩

/-! ### The slice under an object -/

/-- The simplex of one dimension more of a simplex of the slice under a vertex is its cone. -/
lemma leg₀_eq (x : C _⦋0⦌) {n : SimplexCategory} (s : (SSet.sliceUnderVertex x).obj (op n)) :
    leg₀ (SSet.const x) s = C.map (castUnder n).op (coneUnder s) :=
  congrArg (fun p ↦ C.map (castUnder n).op (s.1.app (op (WithInitial.of ⦋0⦌)) p))
    ((SSet.stdSimplex.objEquiv.subsingleton :
      Subsingleton ((Δ[0] : SSet.{u}).obj (op ⦋0⦌))).elim _ _)

/-- The projection is the face of the cone opposite to the first vertex. -/
theorem forget_eq_δ_zero (x : C _⦋0⦌) {n : ℕ} (s : (SSet.sliceUnderVertex x) _⦋n⦌) :
    (sliceUnderVertexForget x).app _ s = C.δ 0 (leg₀ (SSet.const x) s) := by
  refine (coneUnder_base s).trans ?_
  rw [leg₀_eq, SimplicialObject.δ_def]
  refine Eq.trans ?_ (Functor.map_comp_apply C _ _ _)
  exact congrArg (fun f : ⦋n⦌ ⟶ tensorObjOf ⦋0⦌ ⦋n⦌ ↦ C.map f.op (coneUnder s)) (inr'_under ⦋n⦌)

/-- The cone of a face is a face of the cone. -/
lemma leg₀_δ (x : C _⦋0⦌) {n : ℕ} (s : (SSet.sliceUnderVertex x) _⦋n + 1⦌) (i : Fin (n + 2)) :
    leg₀ (SSet.const x) ((SSet.sliceUnderVertex x).δ i s) =
      C.δ i.succ (leg₀ (SSet.const x) s : C _⦋n + 2⦌) :=
  (leg₀_map (SSet.const x) (SimplexCategory.δ i) s).trans
    (congrArg (fun f : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ ↦ C.map f.op (leg₀ (SSet.const x) s)) (extend₀_δ i))

/-- The projection of the slice under an object of an infinity-category is a left fibration. -/
theorem leftFibrations_sliceUnderVertexForget [C.Quasicategory] (x : C _⦋0⦌) :
    SSet.leftFibrations (sliceUnderVertexForget x) := by
  rintro _ _ _ ⟨i, hi⟩
  rename_i n
  constructor
  intro u v sq
  have : SSet.InnerFibration (SSet.stdSimplex.isTerminalObj₀.from C) :=
    (SSet.quasicategory_iff_of_isTerminal _ SSet.stdSimplex.isTerminalObj₀).1 inferInstance
  let T : C _⦋n + 1⦌ := SSet.yonedaEquiv v
  let η : ∀ j, j ≠ i → (SSet.sliceUnderVertex x) _⦋n⦌ :=
    fun j hj ↦ SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ u)
  have hη : ∀ j hj, C.δ 0 (leg₀ (SSet.const x) (η j hj)) = C.δ j T := fun j hj ↦ by
    rw [← forget_eq_δ_zero, ← SSet.yonedaEquiv_comp, Category.assoc, sq.w, SSet.horn.ι_ι_assoc,
      InfinityCat.yonedaEquiv_δ_comp]
  let B : Fin (n + 2) → C _⦋n + 1⦌ := fun j ↦ if hj : j = i then T else leg₀ _ (η j hj)
  have hB : ∀ j (hj : j ≠ i), B j = leg₀ _ (η j hj) := fun j hj ↦ dif_neg hj
  have hBB : ∀ j k (_ : j ≠ i) (_ : k ≠ i) (h : j < k), C.δ k (B j) =
      C.δ (j.succ.castPred (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.2 h))) (B k) := by
    intro j k hj hk h
    obtain _ | n := n
    · exact absurd hk (by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt h)
    have e : (SSet.sliceUnderVertex x).δ k (η j.castSucc hj) =
        (SSet.sliceUnderVertex x).δ j (η k.succ hk) := by
      have := SSet.horn.IsCompatible.of_hom u j.castSucc k.succ hj hk h
      rw [← InfinityCat.yonedaEquiv_δ_comp, ← InfinityCat.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv this
    rw [hB _ hj, hB _ hk]
    exact (leg₀_δ x _ k).symm.trans ((congrArg (leg₀ (SSet.const x)) e).trans (leg₀_δ x _ j))
  obtain ⟨σ, hσ, -⟩ := SatakeTheory.DisjointAction.exists_simplex_of_inner_faces
    (p := SSet.stdSimplex.isTerminalObj₀.from C) (i := i.succ)
    (Fin.succ_pos i) (Fin.succ_lt_succ_iff.2 hi) (Fin.cases T B) (pointSimplex _)
    (fun j k hj hk h ↦ by
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
      have hk' : k ≠ i := fun e ↦ hk (congrArg Fin.succ e)
      rw [Fin.pred_succ]
      induction j using Fin.cases with
      | zero =>
        change C.δ k T = C.δ 0 (B k)
        rw [hB k hk']
        exact (hη k hk').symm
      | succ j =>
        exact hBB j k (fun e ↦ hj (congrArg Fin.succ e)) hk' (Fin.succ_lt_succ_iff.1 h))
    (fun j _ ↦ (pointSimplex_eq _).trans (pointSimplex_eq _).symm)
  have hσB : ∀ j (hj : j ≠ i), C.δ j.succ σ = leg₀ _ (η j hj) := fun j hj ↦
    (hσ j.succ fun e ↦ hj (Fin.succ_injective _ e)).trans (hB j hj)
  have hσx : C.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0).op σ =
      SSet.yonedaEquiv (SSet.const x : Δ[0] ⟶ C) := by
    obtain ⟨j, hj⟩ := exists_ne i
    refine Eq.trans ?_ (map_first_leg₀ (SSet.const x) (η j hj))
    rw [← hσB j hj, SimplicialObject.δ_def, ← Functor.map_comp_apply]
    refine congrArg (fun f : ⦋0⦌ ⟶ ⦋n + 2⦌ ↦ C.map f.op σ)
      (SimplexCategory.Hom.ext_zero_left _ _ ?_)
    exact (Fin.succ_succAbove_zero j).symm
  let l : (SSet.sliceUnderVertex x) _⦋n + 1⦌ := ofLeg₀ (n := ⦋n + 1⦌) (SSet.const x) σ hσx
  have hl : leg₀ (SSet.const x) l = σ := leg₀_ofLeg₀ _ _ _
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm l, fac_left := SSet.horn.hom_ext' fun j hj ↦
      SSet.yonedaEquiv.injective (leg₀_injective (SSet.const x) ?_),
             fac_right := SSet.yonedaEquiv.injective ?_ }⟩⟩
  · rw [SSet.horn.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    refine (leg₀_δ x l j).trans ?_
    rw [hl]
    exact hσB j hj
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, forget_eq_δ_zero, hl]
    exact hσ 0 (Fin.succ_ne_zero i).symm

section Nerve

variable {D : Type (max u v)} [Category.{v} D] {X : D}

/-- A chain of objects under `X`, as a chain that starts at `X`. -/
def underCone {n : ℕ} (F : ComposableArrows (Under X) n) : ComposableArrows D (n + 1) :=
  ComposableArrows.precomp (F ⋙ Under.forget X) (F.obj 0).hom

/-- The arrow from `X` to an object of the chain. -/
lemma underCone_map_zero {n : ℕ} (F : ComposableArrows (Under X) n) (k : Fin (n + 1)) :
    (underCone F).map (homOfLE (Fin.zero_le k.succ)) = (F.obj k).hom := by
  obtain ⟨_ | k, hk⟩ := k
  · rfl
  · exact Under.w (F.map (homOfLE (Fin.zero_le ⟨k + 1, hk⟩)))

/-- The chain without its start. -/
lemma underCone_map_succ {n : ℕ} (F : ComposableArrows (Under X) n) {i j : Fin (n + 1)}
    (h : i ≤ j) :
    (underCone F).map (homOfLE (Fin.succ_le_succ_iff.2 h)) = (F.map (homOfLE h)).right := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  rfl

/-- Renaming the ends of an arrow of a chain. -/
lemma chain_map_eq {n : ℕ} (G : ComposableArrows D n) {a b a' b' : Fin (n + 1)} (ha : a = a')
    (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    G.map (homOfLE h) = eqToHom (congrArg G.obj ha) ≫ G.map (homOfLE h') ≫
      eqToHom (congrArg G.obj hb).symm := by
  subst ha hb
  simp

/-- The chain that starts at `X` is natural. -/
lemma comp_underCone {m n : SimplexCategory} (θ : m ⟶ n) (F : ComposableArrows (Under X) n.len) :
    (extend₀ θ).toOrderHom.monotone.functor ⋙ underCone F =
      underCone (n := m.len) (θ.toOrderHom.monotone.functor ⋙ F) := by
  have hobj : ∀ i, ((extend₀ θ).toOrderHom.monotone.functor ⋙ underCone F).obj i =
      (underCone (n := m.len) (θ.toOrderHom.monotone.functor ⋙ F)).obj i := fun i ↦ by
    induction i using Fin.cases with
    | zero => exact congrArg (underCone F).obj (extend₀_zero θ)
    | succ i => exact congrArg (underCone F).obj (extend₀_succ θ i)
  refine CategoryTheory.Functor.ext hobj fun i j g ↦ ?_
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        eqToHom_trans, eqToHom_refl]
    | succ j =>
      refine (chain_map_eq (underCone F) (extend₀_zero θ) (extend₀_succ θ j)
        ((extend₀ θ).toOrderHom.monotone (Fin.zero_le _)) (Fin.zero_le _)).trans ?_
      rw [underCone_map_zero]
      exact congrArg (fun h ↦ eqToHom _ ≫ h ≫ eqToHom _)
        (underCone_map_zero (n := m.len) (θ.toOrderHom.monotone.functor ⋙ F) j).symm
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd (leOfHom g) (by simp)
    | succ j =>
      have hij : i ≤ j := Fin.succ_le_succ_iff.1 (leOfHom g)
      refine (chain_map_eq (underCone F) (extend₀_succ θ i) (extend₀_succ θ j)
        ((extend₀ θ).toOrderHom.monotone (leOfHom g))
        (Fin.succ_le_succ_iff.2 (θ.toOrderHom.monotone hij))).trans ?_
      rw [underCone_map_succ F (θ.toOrderHom.monotone hij)]
      exact congrArg (fun h ↦ eqToHom _ ≫ h ≫ eqToHom _)
        (underCone_map_succ (n := m.len) (θ.toOrderHom.monotone.functor ⋙ F) hij).symm

/-- Objects under `X` with the same arrow are equal. -/
lemma under_ext {a b : Under X} (h : a.right = b.right) (w : a.hom ≫ eqToHom h = b.hom) :
    a = b := by
  obtain ⟨⟨⟨⟩⟩, a, f⟩ := a
  obtain ⟨⟨⟨⟩⟩, b, g⟩ := b
  obtain rfl : a = b := h
  obtain rfl : f = g := (Category.comp_id f).symm.trans w
  rfl

/-- A chain under `X` is determined by the chain that starts at `X`. -/
lemma underCone_injective {n : ℕ} :
    Function.Injective (underCone : ComposableArrows (Under X) n → ComposableArrows D (n + 1)) := by
  intro F G h
  have hobj : ∀ k, F.obj k = G.obj k := fun k ↦ by
    have e := CategoryTheory.Functor.congr_hom h (homOfLE (Fin.zero_le k.succ))
    rw [underCone_map_zero, underCone_map_zero] at e
    have er : (F.obj k).right = (G.obj k).right := CategoryTheory.Functor.congr_obj h k.succ
    have e' : (F.obj k).hom = (G.obj k).hom ≫ eqToHom er.symm := e.trans (Category.id_comp _)
    refine under_ext er ?_
    rw [e', Category.assoc, eqToHom_trans, eqToHom_refl]
    exact Category.comp_id _
  refine CategoryTheory.Functor.ext hobj fun i j g ↦ Under.UnderMorphism.ext ?_
  have e := CategoryTheory.Functor.congr_hom h (homOfLE (Fin.succ_le_succ_iff.2 (leOfHom g)))
  rw [underCone_map_succ, underCone_map_succ] at e
  refine e.trans ?_
  simp [Under.eqToHom_right]
  rfl

/-- Every chain that starts at `X` comes from a chain under `X`. -/
lemma exists_underCone_eq {n : ℕ} (G : ComposableArrows D (n + 1)) (h : G.obj 0 = X) :
    ∃ F : ComposableArrows (Under X) n, underCone F = G := by
  subst h
  refine ⟨CategoryTheory.Functor.toUnder G.δ₀ _ (fun k ↦ G.map (homOfLE (Fin.zero_le k.succ)))
    fun g ↦ ?_, ?_⟩
  · exact (G.map_comp _ _).symm.trans (congrArg G.map (Subsingleton.elim _ _))
  · exact ComposableArrows.ext_succ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A chain under `X` as a simplex of the slice of the nerve. -/
noncomputable def underSimplex {n : SimplexCategory} (F : (nerve (Under X)).obj (op n)) :
    (SSet.sliceUnderVertex (C := nerve D) (nerveEquiv.symm X)).obj (op n) :=
  ofLeg₀ _ (underCone (F : ComposableArrows (Under X) n.len)) (ComposableArrows.ext₀ rfl)

/-- The cone of the simplex of a chain under `X` is the chain that starts at `X`. -/
lemma leg₀_underSimplex {n : SimplexCategory} (F : (nerve (Under X)).obj (op n)) :
    leg₀ (SSet.const (nerveEquiv.symm X) : Δ[0] ⟶ nerve D) (underSimplex F) =
      underCone (F : ComposableArrows (Under X) n.len) :=
  leg₀_ofLeg₀ _ _ _

/-- The slice of the nerve of a category under an object is the nerve of the category under that
object, and its projection is the forgetful functor. -/
theorem exists_iso_nerve_under (X : D) :
    ∃ e : nerve (Under X) ≅ SSet.sliceUnderVertex (C := nerve D) (nerveEquiv.symm X),
      e.hom ≫ sliceUnderVertexForget (C := nerve D) (nerveEquiv.symm X) =
        nerveMap (Under.forget X) := by
  refine ⟨NatIso.ofComponents (fun n ↦ (Equiv.ofBijective
    (fun F : (nerve (Under X)).obj (op n.unop) ↦ underSimplex F)
      ⟨fun F G h ↦ ?_, fun s ↦ ?_⟩).toIso)
      fun {m n} θ ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_, ?_⟩
  · have h' := congrArg (leg₀ _) h
    rw [leg₀_underSimplex, leg₀_underSimplex] at h'
    exact underCone_injective h'
  · obtain ⟨F, hF⟩ := exists_underCone_eq (X := X) (leg₀ _ s)
      (congrArg (fun G : ComposableArrows D 0 ↦ G.obj 0) (map_first_leg₀ _ s))
    exact ⟨F, leg₀_injective _ ((leg₀_underSimplex _).trans hF)⟩
  · refine leg₀_injective (SSet.const (nerveEquiv.symm X) : Δ[0] ⟶ nerve D) ?_
    refine (leg₀_underSimplex _).trans (Eq.trans ?_ (leg₀_map _ θ.unop _).symm)
    exact (comp_underCone θ.unop F).symm.trans
      (congrArg ((nerve D).map (extend₀ θ.unop).op) (leg₀_underSimplex F).symm)
  · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n =>
    refine (forget_eq_δ_zero _ (underSimplex F)).trans ?_
    rw [leg₀_underSimplex]
    rfl

end Nerve

/-! ### The fibres of the fat slices are the mapping space -/

/-- The prism of the fat slice over read as the prism `Δ[1] × Δ[n]`. -/
def unprismOver (n : SimplexCategory) :
    (SSet.stdSimplex.{u}.obj n ⊗ Δ[0]) ⊗ Δ[1] ⟶ Δ[1] ⊗ SSet.stdSimplex.obj n :=
  lift (snd _ _) (fst _ _ ≫ fst _ _)

/-- The prism of the fat slice under read as the prism `Δ[1] × Δ[n]`. -/
def unprismUnder (n : SimplexCategory) :
    (Δ[0] ⊗ SSet.stdSimplex.{u}.obj n) ⊗ Δ[1] ⟶ Δ[1] ⊗ SSet.stdSimplex.obj n :=
  lift (snd _ _) (fst _ _ ≫ snd _ _)

/-- The two readings of the prism over are inverse. -/
lemma prismOver_unprism (n : SimplexCategory) :
    prismOver.{u} n ≫ unprismOver n = 𝟙 _ ∧ unprismOver.{u} n ≫ prismOver n = 𝟙 _ := by
  constructor <;> apply CartesianMonoidalCategory.hom_ext
  · simp [prismOver, unprismOver]
  · simp [prismOver, unprismOver]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [prismOver, unprismOver]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp [prismOver, unprismOver]

/-- The two readings of the prism under are inverse. -/
lemma prismUnder_unprism (n : SimplexCategory) :
    prismUnder.{u} n ≫ unprismUnder n = 𝟙 _ ∧ unprismUnder.{u} n ≫ prismUnder n = 𝟙 _ := by
  constructor <;> apply CartesianMonoidalCategory.hom_ext
  · simp [prismUnder, unprismUnder]
  · simp [prismUnder, unprismUnder]
  · apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [prismUnder, unprismUnder]
  · simp [prismUnder, unprismUnder]

/-- The arrows of the image of a simplex of the fibre of the fat slice over. -/
lemma arrows_fatSliceOver (x y : C _⦋0⦌) (n : SimplexCategory) (a) :
    SSet.mapSpace.arrows
        (SSet.yonedaEquiv.symm ((fatSliceOverFibreToMapSpace x y).app (op n) a)) =
      prismOver n ≫ ((pullback.fst (InfinityCat.altSliceOver.forget (SSet.const y : Δ[0] ⟶ C))
        (SSet.const x : Δ[0] ⟶ C)).app (op n) a).1.1 := by
  have h : SSet.yonedaEquiv.symm ((fatSliceOverFibreToMapSpace x y).app (op n) a) ≫
      pullback.fst _ _ = MonoidalClosed.curry (prismOver n ≫
        ((pullback.fst (InfinityCat.altSliceOver.forget (SSet.const y : Δ[0] ⟶ C))
          (SSet.const x : Δ[0] ⟶ C)).app (op n) a).1.1) := by
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    have e : fatSliceOverFibreToMapSpace x y ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ fatSliceOverArrow (SSet.const y) := pullback.lift_fst _ _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op n)) a
  exact (congrArg MonoidalClosed.uncurry h).trans (MonoidalClosed.uncurry_curry _)

/-- The arrows of the image of a simplex of the fibre of the fat slice under. -/
lemma arrows_fatSliceUnder (x y : C _⦋0⦌) (n : SimplexCategory) (a) :
    SSet.mapSpace.arrows
        (SSet.yonedaEquiv.symm ((fatSliceUnderFibreToMapSpace x y).app (op n) a)) =
      prismUnder n ≫ ((pullback.fst (InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ C))
        (SSet.const y : Δ[0] ⟶ C)).app (op n) a).1.1 := by
  have h : SSet.yonedaEquiv.symm ((fatSliceUnderFibreToMapSpace x y).app (op n) a) ≫
      pullback.fst _ _ = MonoidalClosed.curry (prismUnder n ≫
        ((pullback.fst (InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ C))
          (SSet.const y : Δ[0] ⟶ C)).app (op n) a).1.1) := by
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    have e : fatSliceUnderFibreToMapSpace x y ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ fatSliceUnderArrow (SSet.const x) := pullback.lift_fst _ _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op n)) a
  exact (congrArg MonoidalClosed.uncurry h).trans (MonoidalClosed.uncurry_curry _)

/-- The simplices of the fibre over `x` of the fat slice over `y` are those of `Map(x, y)`. -/
theorem fatSliceOverFibreToMapSpace_bijective (x y : C _⦋0⦌) (n : SimplexCategory) :
    Function.Bijective ((fatSliceOverFibreToMapSpace x y).app (op n)) := by
  refine ⟨fun a b h ↦ pullback_ext (Subtype.ext (Prod.ext ?_ ?_))
    ((pointSimplex_eq _).trans (pointSimplex_eq _).symm), fun w ↦ ?_⟩
  · have h' := (arrows_fatSliceOver x y n a).symm.trans ((congrArg (fun w ↦
      SSet.mapSpace.arrows (SSet.yonedaEquiv.symm w)) h).trans (arrows_fatSliceOver x y n b))
    have h'' := congrArg (unprismOver n ≫ ·) h'
    dsimp only at h''
    rwa [← Category.assoc, ← Category.assoc, (prismOver_unprism n).2, Category.id_comp,
      Category.id_comp] at h''
  · apply SSet.yonedaEquiv.injective
    have hp := fun c ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := InfinityCat.altSliceOver.forget (SSet.const y : Δ[0] ⟶ C))
      (g := (SSet.const x : Δ[0] ⟶ C))) (op n)) c
    let p := pullback.snd (InfinityCat.altSliceOver.forget (SSet.const y : Δ[0] ⟶ C))
      (SSet.const x : Δ[0] ⟶ C)
    exact ((hp a).trans (congrArg ((SSet.const x : Δ[0] ⟶ C).app (op n))
      ((pointSimplex_eq (p.app _ a)).trans (pointSimplex_eq (p.app _ b)).symm))).trans (hp b).symm
  · let g := SSet.mapSpace.arrows (SSet.yonedaEquiv.symm w)
    have e₀ : SSet.ι₀ ≫ unprismOver n = fst (SSet.stdSimplex.{u}.obj n) Δ[0] ≫
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [unprismOver, SSet.comp_const]
    have e₁ : SSet.ι₁ ≫ unprismOver n = fst (SSet.stdSimplex.{u}.obj n) Δ[0] ≫
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [unprismOver, SSet.comp_const]
    let s : (InfinityCat.altSliceOver (SSet.const y : Δ[0] ⟶ C)).obj (op n) :=
      ⟨⟨unprismOver n ≫ g, SSet.const x⟩,
        by dsimp only; rw [← Category.assoc, e₀, Category.assoc,
          SSet.mapSpace.lift_const_zero_comp_arrows],
        by dsimp only; rw [← Category.assoc, e₁, Category.assoc,
          SSet.mapSpace.lift_const_one_comp_arrows, SSet.comp_const, SSet.comp_const]⟩
    obtain ⟨a, ha, -⟩ := pullback_exists
      (InfinityCat.altSliceOver.forget (SSet.const y : Δ[0] ⟶ C)) (SSet.const x : Δ[0] ⟶ C) s
      (pointSimplex n) rfl
    refine ⟨a, SSet.yonedaEquiv.symm.injective (SSet.mapSpace.hom_ext ?_)⟩
    refine (arrows_fatSliceOver x y n a).trans ?_
    rw [ha]
    change prismOver n ≫ unprismOver n ≫ g = g
    rw [← Category.assoc, (prismOver_unprism n).1, Category.id_comp]

/-- The simplices of the fibre over `y` of the fat slice under `x` are those of `Map(x, y)`. -/
theorem fatSliceUnderFibreToMapSpace_bijective (x y : C _⦋0⦌) (n : SimplexCategory) :
    Function.Bijective ((fatSliceUnderFibreToMapSpace x y).app (op n)) := by
  refine ⟨fun a b h ↦ pullback_ext (Subtype.ext (Prod.ext ?_ ?_))
    ((pointSimplex_eq _).trans (pointSimplex_eq _).symm), fun w ↦ ?_⟩
  · have h' := (arrows_fatSliceUnder x y n a).symm.trans ((congrArg (fun w ↦
      SSet.mapSpace.arrows (SSet.yonedaEquiv.symm w)) h).trans (arrows_fatSliceUnder x y n b))
    have h'' := congrArg (unprismUnder n ≫ ·) h'
    dsimp only at h''
    rwa [← Category.assoc, ← Category.assoc, (prismUnder_unprism n).2, Category.id_comp,
      Category.id_comp] at h''
  · apply SSet.yonedaEquiv.injective
    have hp := fun c ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ C))
      (g := (SSet.const y : Δ[0] ⟶ C))) (op n)) c
    let p := pullback.snd (InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ C))
      (SSet.const y : Δ[0] ⟶ C)
    exact ((hp a).trans (congrArg ((SSet.const y : Δ[0] ⟶ C).app (op n))
      ((pointSimplex_eq (p.app _ a)).trans (pointSimplex_eq (p.app _ b)).symm))).trans (hp b).symm
  · let g := SSet.mapSpace.arrows (SSet.yonedaEquiv.symm w)
    have e₀ : SSet.ι₀ ≫ unprismUnder n = snd Δ[0] (SSet.stdSimplex.{u}.obj n) ≫
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [unprismUnder, SSet.comp_const]
    have e₁ : SSet.ι₁ ≫ unprismUnder n = snd Δ[0] (SSet.stdSimplex.{u}.obj n) ≫
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [unprismUnder, SSet.comp_const]
    let s : (InfinityCat.altSlice (SSet.const x : Δ[0] ⟶ C)).obj (op n) :=
      ⟨⟨unprismUnder n ≫ g, SSet.const y⟩,
        by dsimp only; rw [← Category.assoc, e₀, Category.assoc,
          SSet.mapSpace.lift_const_zero_comp_arrows, SSet.comp_const, SSet.comp_const],
        by dsimp only; rw [← Category.assoc, e₁, Category.assoc,
          SSet.mapSpace.lift_const_one_comp_arrows]⟩
    obtain ⟨a, ha, -⟩ := pullback_exists
      (InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ C)) (SSet.const y : Δ[0] ⟶ C) s
      (pointSimplex n) rfl
    refine ⟨a, SSet.yonedaEquiv.symm.injective (SSet.mapSpace.hom_ext ?_)⟩
    refine (arrows_fatSliceUnder x y n a).trans ?_
    rw [ha]
    change prismUnder n ≫ unprismUnder n ≫ g = g
    rw [← Category.assoc, (prismUnder_unprism n).1, Category.id_comp]

/-- The fibre over `x` of the fat slice over `y` is the mapping space. -/
theorem isIso_fatSliceOverFibreToMapSpace (x y : C _⦋0⦌) :
    IsIso (fatSliceOverFibreToMapSpace x y) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun n ↦
    (isIso_iff_bijective _).2 (fatSliceOverFibreToMapSpace_bijective x y n.unop)

/-- The fibre over `y` of the fat slice under `x` is the mapping space. -/
theorem isIso_fatSliceUnderFibreToMapSpace (x y : C _⦋0⦌) :
    IsIso (fatSliceUnderFibreToMapSpace x y) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun n ↦
    (isIso_iff_bijective _).2 (fatSliceUnderFibreToMapSpace_bijective x y n.unop)

/-- The fibre of the fat slice over `y` is identified with the mapping space. -/
theorem exists_iso_fatSliceOverFibre (x y : C _⦋0⦌) :
    ∃ e : fatSliceOverFibre x y ≅ SSet.mapSpace C x y, e.hom = fatSliceOverFibreToMapSpace x y :=
  have := isIso_fatSliceOverFibreToMapSpace x y
  ⟨asIso (fatSliceOverFibreToMapSpace x y), rfl⟩

/-- The fibre of the fat slice under `x` is identified with the mapping space. -/
theorem exists_iso_fatSliceUnderFibre (x y : C _⦋0⦌) :
    ∃ e : fatSliceUnderFibre x y ≅ SSet.mapSpace C x y, e.hom = fatSliceUnderFibreToMapSpace x y :=
  have := isIso_fatSliceUnderFibreToMapSpace x y
  ⟨asIso (fatSliceUnderFibreToMapSpace x y), rfl⟩

/-! ### The comparison maps -/

/-- A simplex of the cone lying in the prism: `i ↦ (i, 0)`, the cone point to `(n, 1)`. -/
def shuffleOver (n : SimplexCategory) : SSet.stdSimplex.{u}.obj (tensorObjOf n ⦋0⦌) ⟶
    (SSet.stdSimplex.obj n ⊗ Δ[0]) ⊗ Δ[1] :=
  lift (lift (SSet.stdSimplex.map (SimplexCategory.σ (Fin.last n.len)))
      (SSet.stdSimplex.isTerminalObj₀.from _))
    (SSet.stdSimplex.map (SimplexCategory.mkHom
      { toFun := fun i : Fin (n.len + 0 + 1 + 1) ↦ if i.val ≤ n.len then (0 : Fin 2) else 1
        monotone' := fun i j hij ↦ by
          have := Fin.le_def.1 hij
          dsimp only
          split_ifs <;> (first | (exact Fin.zero_le _) | (exact le_rfl) | omega) }))

/-- The collapse retracts the prism onto that simplex. -/
theorem shuffleOver_collapse (n : SimplexCategory) :
    shuffleOver.{u} n ≫ collapseOver n = 𝟙 _ := by
  ext m z
  refine (congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ ((SSet.stdSimplex.objEquiv z).toOrderHom) (funext fun i ↦ ?_)))).trans
      (Equiv.symm_apply_apply _ _)
  change (if (if ((SSet.stdSimplex.objEquiv z).toOrderHom i).val ≤ n.len then (0 : Fin 2) else 1)
      = 0 then (inl' n ⦋0⦌).toOrderHom (Fin.predAbove (Fin.last n.len)
        ((SSet.stdSimplex.objEquiv z).toOrderHom i)) else (inr' n ⦋0⦌).toOrderHom 0) = _
  refine Fin.ext ?_
  by_cases h : ((SSet.stdSimplex.objEquiv z).toOrderHom i).val ≤ n.len
  · rw [if_pos h, if_pos rfl, AugmentedSimplexCategory.inl'_eval]
    simp [Fin.predAbove, Fin.lt_def, Nat.not_lt.2 h]
  · rw [if_neg h, if_neg (show ¬(1 : Fin 2) = 0 by decide), AugmentedSimplexCategory.inr'_eval]
    have := ((SSet.stdSimplex.objEquiv z).toOrderHom i).isLt
    simp only [SimplexCategory.len_mk] at this
    simp
    omega

/-- A simplex of the cone lying in the prism: the cone point to `(0, 0)`, `i ↦ (i, 1)`. -/
def shuffleUnder (n : SimplexCategory) : SSet.stdSimplex.{u}.obj (tensorObjOf ⦋0⦌ n) ⟶
    (Δ[0] ⊗ SSet.stdSimplex.obj n) ⊗ Δ[1] :=
  lift (lift (SSet.stdSimplex.isTerminalObj₀.from _)
      (SSet.stdSimplex.map (SimplexCategory.mkHom
        { toFun := fun i : Fin (0 + n.len + 1 + 1) ↦ (⟨i.val - 1, by omega⟩ : Fin (n.len + 1))
          monotone' := fun i j hij ↦ by
            have := Fin.le_def.1 hij
            exact Fin.le_def.2 (by dsimp only; omega) })))
    (SSet.stdSimplex.map (SimplexCategory.mkHom
      { toFun := fun i : Fin (0 + n.len + 1 + 1) ↦ if i.val = 0 then (0 : Fin 2) else 1
        monotone' := fun i j hij ↦ by
          have := Fin.le_def.1 hij
          dsimp only
          split_ifs <;> (first | (exact Fin.zero_le _) | (exact le_rfl) | omega) }))

/-- The collapse retracts the prism onto that simplex. -/
theorem shuffleUnder_collapse (n : SimplexCategory) :
    shuffleUnder.{u} n ≫ collapseUnder n = 𝟙 _ := by
  ext m z
  refine (congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ ((SSet.stdSimplex.objEquiv z).toOrderHom) (funext fun i ↦ ?_)))).trans
      (Equiv.symm_apply_apply _ _)
  change (if (if ((SSet.stdSimplex.objEquiv z).toOrderHom i).val = 0 then (0 : Fin 2) else 1)
      = 0 then (inl' ⦋0⦌ n).toOrderHom 0 else (inr' ⦋0⦌ n).toOrderHom
        ⟨((SSet.stdSimplex.objEquiv z).toOrderHom i).val - 1, _⟩) = _
  refine Fin.ext ?_
  by_cases h : ((SSet.stdSimplex.objEquiv z).toOrderHom i).val = 0
  · rw [if_pos h, if_pos rfl, AugmentedSimplexCategory.inl'_eval]
    simp [h]
  · rw [if_neg h, if_neg (show ¬(1 : Fin 2) = 0 by decide), AugmentedSimplexCategory.inr'_eval]
    simp
    omega

/-- The cone of a simplex of the slice over is recovered from its image in the fat slice. -/
theorem cone_of_sliceOverToFat (y : C _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (s : (SSet.sliceOverVertex y).obj n) :
    shuffleOver n.unop ≫ ((sliceOverToFat y).app n s).1.1 =
      SSet.yonedaEquiv.symm (coneOver s) := by
  change shuffleOver n.unop ≫ collapseOver n.unop ≫ _ = _
  rw [← Category.assoc, shuffleOver_collapse, Category.id_comp]

/-- The cone of a simplex of the slice under is recovered from its image in the fat slice. -/
theorem cone_of_sliceUnderToFat (x : C _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (s : (SSet.sliceUnderVertex x).obj n) :
    shuffleUnder n.unop ≫ ((sliceUnderToFat x).app n s).1.1 =
      SSet.yonedaEquiv.symm (coneUnder s) := by
  change shuffleUnder n.unop ≫ collapseUnder n.unop ≫ _ = _
  rw [← Category.assoc, shuffleUnder_collapse, Category.id_comp]

/-- A simplex of `Hom^R(x, y)` goes to its cone, read on the prism. -/
theorem arrows_rightToMapSpace (x y : C _⦋0⦌) (n : SimplexCategory)
    (v : (rightMappingSpace x y).obj (op n)) :
    SSet.mapSpace.arrows (SSet.yonedaEquiv.symm ((rightToMapSpace x y).app (op n) v)) =
      prismOver n ≫ collapseOver n ≫ SSet.yonedaEquiv.symm (rightCone v) :=
  (arrows_fatSliceOver x y n _).trans (congrArg (fun t ↦ prismOver n ≫ t.1.1)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
      (f := InfinityCat.altSliceOver.forget (SSet.const y : Δ[0] ⟶ C))
      (g := (SSet.const x : Δ[0] ⟶ C))
      (pullback.fst (Export.sliceOverVertexForget y) (SSet.const x : Δ[0] ⟶ C) ≫ sliceOverToFat y)
      (pullback.snd _ _ ≫ 𝟙 _) (by
        rw [Category.assoc, sliceOverToFat_forget, pullback.condition]
        simp)) (op n)) v))

/-- A simplex of `Hom^L(x, y)` goes to its cone, read on the prism. -/
theorem arrows_leftToMapSpace (x y : C _⦋0⦌) (n : SimplexCategory)
    (v : (leftMappingSpace x y).obj (op n)) :
    SSet.mapSpace.arrows (SSet.yonedaEquiv.symm ((leftToMapSpace x y).app (op n) v)) =
      prismUnder n ≫ collapseUnder n ≫ SSet.yonedaEquiv.symm (leftCone v) :=
  (arrows_fatSliceUnder x y n _).trans (congrArg (fun t ↦ prismUnder n ≫ t.1.1)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
      (f := InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ C))
      (g := (SSet.const y : Δ[0] ⟶ C))
      (pullback.fst (sliceUnderVertexForget x) (SSet.const y : Δ[0] ⟶ C) ≫ sliceUnderToFat x)
      (pullback.snd _ _ ≫ 𝟙 _) (by
        rw [Category.assoc, sliceUnderToFat_forget, pullback.condition]
        simp)) (op n)) v))

/-- The simplex `(0, 0), …, (0, n), (1, n)` of the prism of the image of a simplex of `Hom^R(x, y)`
is the cone of that simplex. -/
theorem cone_of_rightToMapSpace (x y : C _⦋0⦌) (n : SimplexCategory)
    (v : (rightMappingSpace x y).obj (op n)) :
    (shuffleOver n ≫ unprismOver n) ≫
        SSet.mapSpace.arrows (SSet.yonedaEquiv.symm ((rightToMapSpace x y).app (op n) v)) =
      SSet.yonedaEquiv.symm (rightCone v) := by
  rw [arrows_rightToMapSpace, Category.assoc, ← Category.assoc (unprismOver n),
    (prismOver_unprism n).2, Category.id_comp, ← Category.assoc, shuffleOver_collapse,
    Category.id_comp]

/-- The simplex `(0, 0), (1, 0), …, (1, n)` of the prism of the image of a simplex of `Hom^L(x, y)`
is the cone of that simplex. -/
theorem cone_of_leftToMapSpace (x y : C _⦋0⦌) (n : SimplexCategory)
    (v : (leftMappingSpace x y).obj (op n)) :
    (shuffleUnder n ≫ unprismUnder n) ≫
        SSet.mapSpace.arrows (SSet.yonedaEquiv.symm ((leftToMapSpace x y).app (op n) v)) =
      SSet.yonedaEquiv.symm (leftCone v) := by
  rw [arrows_leftToMapSpace, Category.assoc, ← Category.assoc (unprismUnder n),
    (prismUnder_unprism n).2, Category.id_comp, ← Category.assoc, shuffleUnder_collapse,
    Category.id_comp]

/-- `Hom^R(x, y) ⟶ Map(x, y)` is injective in every dimension. -/
theorem rightToMapSpace_injective (x y : C _⦋0⦌) (n : SimplexCategory) :
    Function.Injective ((rightToMapSpace x y).app (op n)) := fun a b h ↦
  (rightCone_bijOn x y n).1 (SSet.yonedaEquiv.symm.injective (by
    rw [← cone_of_rightToMapSpace, h, cone_of_rightToMapSpace]))

/-- `Hom^L(x, y) ⟶ Map(x, y)` is injective in every dimension. -/
theorem leftToMapSpace_injective (x y : C _⦋0⦌) (n : SimplexCategory) :
    Function.Injective ((leftToMapSpace x y).app (op n)) := fun a b h ↦
  (leftCone_bijOn x y n).1 (SSet.yonedaEquiv.symm.injective (by
    rw [← cone_of_leftToMapSpace, h, cone_of_leftToMapSpace]))

/-- A vertex of `Hom^R(x, y)` goes to the same edge. -/
theorem edge_rightToMapSpace (x y : C _⦋0⦌) (v : (rightMappingSpace x y) _⦋0⦌) :
    (SSet.mapSpace.edge (SSet.yonedaEquiv.symm ((rightToMapSpace x y).app (op ⦋0⦌) v))).edge =
      rightCone v := by
  refine (congrArg (fun g ↦ SSet.yonedaEquiv (lift (𝟙 Δ[1])
      (SSet.stdSimplex.isTerminalObj₀.from _) ≫ g)) (arrows_rightToMapSpace x y ⦋0⦌ v)).trans ?_
  have key : lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ prismOver ⦋0⦌ ≫
      collapseOver ⦋0⦌ = 𝟙 (Δ[1] : SSet.{u}) := by
    ext m z
    refine (congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ ((SSet.stdSimplex.objEquiv z).toOrderHom) (funext fun i ↦ ?_)))).trans
        (Equiv.symm_apply_apply _ _)
    change (if (SSet.stdSimplex.objEquiv z).toOrderHom i = (0 : Fin 2)
      then (inl' ⦋0⦌ ⦋0⦌).toOrderHom 0 else (inr' ⦋0⦌ ⦋0⦌).toOrderHom 0) = _
    generalize (SSet.stdSimplex.objEquiv z).toOrderHom i = k
    change Fin 2 at k
    fin_cases k <;> rfl
  rw [← Category.assoc (prismOver _), ← Category.assoc, key]
  erw [Category.id_comp]
  exact Equiv.apply_symm_apply _ _

/-- A vertex of `Hom^L(x, y)` goes to the same edge. -/
theorem edge_leftToMapSpace (x y : C _⦋0⦌) (v : (leftMappingSpace x y) _⦋0⦌) :
    (SSet.mapSpace.edge (SSet.yonedaEquiv.symm ((leftToMapSpace x y).app (op ⦋0⦌) v))).edge =
      leftCone v := by
  refine (congrArg (fun g ↦ SSet.yonedaEquiv (lift (𝟙 Δ[1])
      (SSet.stdSimplex.isTerminalObj₀.from _) ≫ g)) (arrows_leftToMapSpace x y ⦋0⦌ v)).trans ?_
  have key : lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ prismUnder ⦋0⦌ ≫
      collapseUnder ⦋0⦌ = 𝟙 (Δ[1] : SSet.{u}) := by
    ext m z
    refine (congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ ((SSet.stdSimplex.objEquiv z).toOrderHom) (funext fun i ↦ ?_)))).trans
        (Equiv.symm_apply_apply _ _)
    change (if (SSet.stdSimplex.objEquiv z).toOrderHom i = (0 : Fin 2)
      then (inl' ⦋0⦌ ⦋0⦌).toOrderHom 0 else (inr' ⦋0⦌ ⦋0⦌).toOrderHom 0) = _
    generalize (SSet.stdSimplex.objEquiv z).toOrderHom i = k
    change Fin 2 at k
    fin_cases k <;> rfl
  rw [← Category.assoc (prismUnder _), ← Category.assoc, key]
  erw [Category.id_comp]
  exact Equiv.apply_symm_apply _ _

/-! ### Vertices of the fat slices and of their fibres -/

/-- A vertex of the slice over `y` goes to a vertex of the fat slice lying over the source of
its edge. -/
theorem sliceOverToFat_vertex {C : SSet.{u}} (y : C _⦋0⦌) (v : (SSet.sliceOverVertex y) _⦋0⦌) :
    (InfinityCat.altSliceOver.forget (SSet.const y : Δ[0] ⟶ C)).app (op ⦋0⦌)
        ((sliceOverToFat y).app (op ⦋0⦌) v) = C.δ 1 (coneOver v : C _⦋1⦌) := by
  refine ((Equiv.apply_symm_apply _ _).trans (coneOver_base v)).trans ?_
  exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ C.map f.op (coneOver v : C _⦋1⦌))
    (SimplexCategory.Hom.ext_zero_left _ _ rfl)

/-- A vertex of the slice under `x` goes to a vertex of the fat slice lying over the target of
its edge. -/
theorem sliceUnderToFat_vertex {C : SSet.{u}} (x : C _⦋0⦌)
    (v : (SSet.sliceUnderVertex x) _⦋0⦌) :
    (InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ C)).app (op ⦋0⦌)
        ((sliceUnderToFat x).app (op ⦋0⦌) v) = C.δ 0 (coneUnder v : C _⦋1⦌) :=
  (Equiv.apply_symm_apply _ _).trans (forget_vertex x v)

/-- In the interval the fibres of the fat slices contain an arrow from `0` to `1` and none
back. -/
theorem interval_fat_vertices :
    Nonempty ((fatSliceOverFibre (C := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 0)
        (SSet.stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌) ∧
      Nonempty ((fatSliceUnderFibre (C := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 0)
        (SSet.stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌) ∧
      IsEmpty ((fatSliceOverFibre (C := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 1)
        (SSet.stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌) ∧
      IsEmpty ((fatSliceUnderFibre (C := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 1)
        (SSet.stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌) := by
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let o : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  obtain ⟨⟨v⟩, -⟩ := interval_vertices.{u}
  let w := (rightToMapSpace z o).app (op ⦋0⦌) v
  obtain ⟨a, -⟩ := (fatSliceOverFibreToMapSpace_bijective z o ⦋0⦌).2 w
  obtain ⟨b, -⟩ := (fatSliceUnderFibreToMapSpace_bijective z o ⦋0⦌).2 w
  have none : IsEmpty ((SSet.mapSpace (Δ[1] : SSet.{u}) o z) _⦋0⦌) := ⟨fun w ↦ by
    let e := SSet.mapSpace.edge (SSet.yonedaEquiv.symm w)
    have h := (SSet.stdSimplex.asOrderHom e.edge).monotone (Fin.zero_le 1)
    have h10 : (1 : Fin 2) ≤ 0 :=
      ((congrArg SSet.stdSimplex.obj₀Equiv e.src_eq).trans
        (Equiv.apply_symm_apply _ _)).symm.le.trans (h.trans
          ((congrArg SSet.stdSimplex.obj₀Equiv e.tgt_eq).trans (Equiv.apply_symm_apply _ _)).le)
    exact absurd h10 (by decide)⟩
  exact ⟨⟨a⟩, ⟨b⟩, ⟨fun a ↦ none.false ((fatSliceOverFibreToMapSpace o z).app (op ⦋0⦌) a)⟩,
    ⟨fun b ↦ none.false ((fatSliceUnderFibreToMapSpace o z).app (op ⦋0⦌) b)⟩⟩

/-! ### The projections and the comparison maps are the only natural ones -/

/-- The whole cone, as a simplex of its slice over the cone point. -/
lemma exists_coneOver_eq_id (n : SimplexCategory) :
    ∃ s : (SSet.sliceOverVertex (C := SSet.stdSimplex.{u}.obj (tensorObjOf n ⦋0⦌))
        (SSet.stdSimplex.objEquiv.symm (inr' n ⦋0⦌))).obj (op n),
      coneOver s = SSet.stdSimplex.objEquiv.symm (𝟙 _) :=
  coneOver_surjective _ (congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id (inr' n ⦋0⦌)))

/-- The whole cone, as a simplex of its slice under the cone point. -/
lemma exists_coneUnder_eq_id (n : SimplexCategory) :
    ∃ s : (SSet.sliceUnderVertex (C := SSet.stdSimplex.{u}.obj (tensorObjOf ⦋0⦌ n))
        (SSet.stdSimplex.objEquiv.symm (inl' ⦋0⦌ n))).obj (op n),
      coneUnder s = SSet.stdSimplex.objEquiv.symm (𝟙 _) :=
  coneUnder_surjective _ (congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id (inl' ⦋0⦌ n)))

/-- A natural family of operators from `[n]` to the cone over is the inclusion of the base or
constant at the cone point. -/
lemma natural_operator_over (b : ∀ n : SimplexCategory, n ⟶ tensorObjOf n ⦋0⦌)
    (hb : ∀ {m n : SimplexCategory} (θ : m ⟶ n), θ ≫ b n = b m ≫ tensorHomOf θ (𝟙 ⦋0⦌)) :
    (∀ n, b n = inl' n ⦋0⦌) ∨ ∀ n, b n = SimplexCategory.const n ⦋0⦌ 0 ≫ inr' n ⦋0⦌ := by
  have hl : ∀ {m n : SimplexCategory} (θ : m ⟶ n),
      inl' m ⦋0⦌ ≫ tensorHomOf θ (𝟙 ⦋0⦌) = θ ≫ inl' n ⦋0⦌ := fun {m n} θ ↦
    inl_comp_tensorHom (x₁ := WithInitial.of m) (y₁ := WithInitial.of n) θ
      (𝟙 (WithInitial.of ⦋0⦌))
  have hr : ∀ {m n : SimplexCategory} (θ : m ⟶ n),
      inr' m ⦋0⦌ ≫ tensorHomOf θ (𝟙 ⦋0⦌) = inr' n ⦋0⦌ := fun {m n} θ ↦
    (inr_comp_tensorHom (x₁ := WithInitial.of m) (y₁ := WithInitial.of n) θ
      (𝟙 (WithInitial.of ⦋0⦌))).trans (Category.id_comp _)
  have h₀ : b ⦋0⦌ = inl' ⦋0⦌ ⦋0⦌ ∨ b ⦋0⦌ = inr' ⦋0⦌ ⦋0⦌ := by
    obtain h | h := Fin.exists_fin_two.1 ⟨(b ⦋0⦌).toOrderHom 0, rfl⟩
    · exact .inl (SimplexCategory.Hom.ext_zero_left _ _ h)
    · exact .inr (SimplexCategory.Hom.ext_zero_left _ _ h)
  refine h₀.imp (fun h n ↦ ?_) (fun h n ↦ ?_)
  all_goals
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
    have e := hb (SimplexCategory.const ⦋0⦌ n i)
    rw [h] at e
  · exact congrArg (fun f ↦ f.toOrderHom 0) (e.trans (hl _))
  · exact congrArg (fun f ↦ f.toOrderHom 0) (e.trans (hr _))

/-- A natural family of operators from `[n]` to the cone under is the inclusion of the base or
constant at the cone point. -/
lemma natural_operator_under (b : ∀ n : SimplexCategory, n ⟶ tensorObjOf ⦋0⦌ n)
    (hb : ∀ {m n : SimplexCategory} (θ : m ⟶ n), θ ≫ b n = b m ≫ tensorHomOf (𝟙 ⦋0⦌) θ) :
    (∀ n, b n = inr' ⦋0⦌ n) ∨ ∀ n, b n = SimplexCategory.const n ⦋0⦌ 0 ≫ inl' ⦋0⦌ n := by
  have hl : ∀ {m n : SimplexCategory} (θ : m ⟶ n),
      inl' ⦋0⦌ m ≫ tensorHomOf (𝟙 ⦋0⦌) θ = inl' ⦋0⦌ n := fun {m n} θ ↦
    (inl_comp_tensorHom (x₂ := WithInitial.of m) (y₂ := WithInitial.of n)
      (𝟙 (WithInitial.of ⦋0⦌)) θ).trans (Category.id_comp _)
  have hr : ∀ {m n : SimplexCategory} (θ : m ⟶ n),
      inr' ⦋0⦌ m ≫ tensorHomOf (𝟙 ⦋0⦌) θ = θ ≫ inr' ⦋0⦌ n := fun {m n} θ ↦
    inr_comp_tensorHom (x₂ := WithInitial.of m) (y₂ := WithInitial.of n)
      (𝟙 (WithInitial.of ⦋0⦌)) θ
  have h₀ : b ⦋0⦌ = inr' ⦋0⦌ ⦋0⦌ ∨ b ⦋0⦌ = inl' ⦋0⦌ ⦋0⦌ := by
    obtain h | h := Fin.exists_fin_two.1 ⟨(b ⦋0⦌).toOrderHom 0, rfl⟩
    · exact .inr (SimplexCategory.Hom.ext_zero_left _ _ h)
    · exact .inl (SimplexCategory.Hom.ext_zero_left _ _ h)
  refine h₀.imp (fun h n ↦ ?_) (fun h n ↦ ?_)
  all_goals
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
    have e := hb (SimplexCategory.const ⦋0⦌ n i)
    rw [h] at e
  · exact congrArg (fun f ↦ f.toOrderHom 0) (e.trans (hr _))
  · exact congrArg (fun f ↦ f.toOrderHom 0) (e.trans (hl _))

/-- A map from the slices over a vertex to the simplicial set that is natural in both is the
projection or constant at the vertex. -/
theorem natural_forget_over (Φ : ∀ {C : SSet.{u}} (y : C _⦋0⦌), SSet.sliceOverVertex y ⟶ C)
    (natural : ∀ {C C' : SSet.{u}} (g : C ⟶ C') {y : C _⦋0⦌} {y' : C' _⦋0⦌} {n : SimplexCategoryᵒᵖ}
      (s : (SSet.sliceOverVertex y).obj n) (s' : (SSet.sliceOverVertex y').obj n),
      coneOver s' = g.app _ (coneOver s) → (Φ y').app n s' = g.app n ((Φ y).app n s)) :
    (∀ {C : SSet.{u}} (y : C _⦋0⦌), Φ y = Export.sliceOverVertexForget y) ∨
      ∀ {C : SSet.{u}} (y : C _⦋0⦌), Φ y = SSet.const y := by
  choose t ht using exists_coneOver_eq_id.{u}
  let b (n : SimplexCategory) : n ⟶ tensorObjOf n ⦋0⦌ :=
    SSet.stdSimplex.objEquiv ((Φ _).app (op n) (t n))
  have hb : ∀ {C : SSet.{u}} {y : C _⦋0⦌} {n : SimplexCategory}
      (s : (SSet.sliceOverVertex y).obj (op n)),
      (Φ y).app (op n) s = C.map (b n).op (coneOver s) := fun {C y n} s ↦ by
    refine natural (SSet.yonedaEquiv.symm (coneOver s)) (t n) s ?_
    rw [ht]
    exact (SSet.yonedaEquiv.apply_symm_apply (coneOver s)).symm
  refine (natural_operator_over b fun {m n} θ ↦ ?_).imp (fun h C y ↦ ?_) (fun h C y ↦ ?_)
  · apply SSet.stdSimplex.objEquiv.symm.injective
    refine (NatTrans.naturality_apply (Φ _) θ.op (t n)).symm.trans ((hb _).trans ?_)
    exact congrArg ((SSet.stdSimplex.obj _).map (b m).op)
      (congrArg ((SSet.stdSimplex.obj _).map (tensorHomOf θ (𝟙 ⦋0⦌)).op) (ht n))
  · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ (hb s).trans ?_
    rw [h]
    exact (coneOver_base s).symm
  · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ (hb s).trans ?_
    rw [h, op_comp, Functor.map_comp_apply, coneOver_vertex]
    rfl

/-- A map from the slices under a vertex to the simplicial set that is natural in both is the
projection or constant at the vertex. -/
theorem natural_forget_under (Φ : ∀ {C : SSet.{u}} (x : C _⦋0⦌), SSet.sliceUnderVertex x ⟶ C)
    (natural : ∀ {C C' : SSet.{u}} (g : C ⟶ C') {x : C _⦋0⦌} {x' : C' _⦋0⦌} {n : SimplexCategoryᵒᵖ}
      (s : (SSet.sliceUnderVertex x).obj n) (s' : (SSet.sliceUnderVertex x').obj n),
      coneUnder s' = g.app _ (coneUnder s) → (Φ x').app n s' = g.app n ((Φ x).app n s)) :
    (∀ {C : SSet.{u}} (x : C _⦋0⦌), Φ x = sliceUnderVertexForget x) ∨
      ∀ {C : SSet.{u}} (x : C _⦋0⦌), Φ x = SSet.const x := by
  choose t ht using exists_coneUnder_eq_id.{u}
  let b (n : SimplexCategory) : n ⟶ tensorObjOf ⦋0⦌ n :=
    SSet.stdSimplex.objEquiv ((Φ _).app (op n) (t n))
  have hb : ∀ {C : SSet.{u}} {x : C _⦋0⦌} {n : SimplexCategory}
      (s : (SSet.sliceUnderVertex x).obj (op n)),
      (Φ x).app (op n) s = C.map (b n).op (coneUnder s) := fun {C x n} s ↦ by
    refine natural (SSet.yonedaEquiv.symm (coneUnder s)) (t n) s ?_
    rw [ht]
    exact (SSet.yonedaEquiv.apply_symm_apply (coneUnder s)).symm
  refine (natural_operator_under b fun {m n} θ ↦ ?_).imp (fun h C x ↦ ?_) (fun h C x ↦ ?_)
  · apply SSet.stdSimplex.objEquiv.symm.injective
    refine (NatTrans.naturality_apply (Φ _) θ.op (t n)).symm.trans ((hb _).trans ?_)
    exact congrArg ((SSet.stdSimplex.obj _).map (b m).op)
      (congrArg ((SSet.stdSimplex.obj _).map (tensorHomOf (𝟙 ⦋0⦌) θ).op) (ht n))
  · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ (hb s).trans ?_
    rw [h]
    exact (coneUnder_base s).symm
  · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ (hb s).trans ?_
    rw [h, op_comp, Functor.map_comp_apply, coneUnder_vertex]
    rfl

/-- Maps out of a prism into a simplex agree when they agree at both ends. -/
lemma prism_hom_ext {A : SSet.{u}} {n : SimplexCategory} {f g : A ⊗ Δ[1] ⟶ SSet.stdSimplex.obj n}
    (h₀ : SSet.ι₀ ≫ f = SSet.ι₀ ≫ g) (h₁ : SSet.ι₁ ≫ f = SSet.ι₁ ≫ g) : f = g := by
  induction n using SimplexCategory.rec with | _ n =>
  refine SSet.JoinSliceSanity.hom_ext_stdSimplex fun v ↦ ?_
  obtain ⟨a, t⟩ := v
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases t
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) a
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) a

/-- The map of an operator is the one that classifies it. -/
lemma yonedaEquiv_symm_objEquiv {m n : SimplexCategory} (f : m ⟶ n) :
    SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.{u}.symm f) = SSet.stdSimplex.map f :=
  SSet.yonedaEquiv.injective ((SSet.yonedaEquiv.apply_symm_apply _).trans
    (congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp f).symm))

/-- The collapse over is the only map of the prism to the cone that includes the base at time `0`
and is the cone point at time `1`. -/
theorem eq_collapseOver (n : SimplexCategory) (f : (SSet.stdSimplex.{u}.obj n ⊗ Δ[0]) ⊗ Δ[1] ⟶
      SSet.stdSimplex.obj (tensorObjOf n ⦋0⦌))
    (h₀ : SSet.ι₀ ≫ f = fst _ Δ[0] ≫ SSet.stdSimplex.map (inl' n ⦋0⦌))
    (h₁ : SSet.ι₁ ≫ f = snd _ Δ[0] ≫ SSet.stdSimplex.map (inr' n ⦋0⦌)) : f = collapseOver n :=
  prism_hom_ext (h₀.trans (ι₀_collapseOver n).symm) (h₁.trans (ι₁_collapseOver n).symm)

/-- The collapse under is the only map of the prism to the cone that is the cone point at time `0`
and includes the base at time `1`. -/
theorem eq_collapseUnder (n : SimplexCategory) (f : (Δ[0] ⊗ SSet.stdSimplex.{u}.obj n) ⊗ Δ[1] ⟶
      SSet.stdSimplex.obj (tensorObjOf ⦋0⦌ n))
    (h₀ : SSet.ι₀ ≫ f = fst Δ[0] _ ≫ SSet.stdSimplex.map (inl' ⦋0⦌ n))
    (h₁ : SSet.ι₁ ≫ f = snd Δ[0] _ ≫ SSet.stdSimplex.map (inr' ⦋0⦌ n)) : f = collapseUnder n :=
  prism_hom_ext (h₀.trans (ι₀_collapseUnder n).symm) (h₁.trans (ι₁_collapseUnder n).symm)

/-- A map from the slices to the fat slices over a vertex that is natural in both is the comparison
map or constant at the identity of the vertex. -/
theorem natural_sliceOverToFat
    (Φ : ∀ {C : SSet.{u}} (y : C _⦋0⦌),
      SSet.sliceOverVertex y ⟶ InfinityCat.altSliceOver (SSet.const y : Δ[0] ⟶ C))
    (natural : ∀ {C C' : SSet.{u}} (g : C ⟶ C') {y : C _⦋0⦌} {y' : C' _⦋0⦌} {n : SimplexCategoryᵒᵖ}
      (s : (SSet.sliceOverVertex y).obj n) (s' : (SSet.sliceOverVertex y').obj n),
      coneOver s' = g.app _ (coneOver s) → ((Φ y').app n s').1.1 = ((Φ y).app n s).1.1 ≫ g) :
    (∀ {C : SSet.{u}} (y : C _⦋0⦌), Φ y = sliceOverToFat y) ∨
      ∀ {C : SSet.{u}} (y : C _⦋0⦌) (n : SimplexCategoryᵒᵖ) (s : (SSet.sliceOverVertex y).obj n),
        ((Φ y).app n s).1.1 = SSet.const y := by
  have base : ∀ {C : SSet.{u}} {y : C _⦋0⦌} {n : SimplexCategoryᵒᵖ}
      (a : (InfinityCat.altSliceOver (SSet.const y : Δ[0] ⟶ C)).obj n),
      a.1.2 = lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ SSet.ι₀ ≫ a.1.1 := fun a ↦ by
    rw [a.2.1, lift_fst_assoc, Category.id_comp]
  obtain h | h := natural_forget_over (fun y ↦ Φ y ≫ InfinityCat.altSliceOver.forget (SSet.const y))
    fun {C C'} g {y y' n} s s' hs ↦ by
      change SSet.yonedaEquiv ((Φ y').app n s').1.2 = g.app n (SSet.yonedaEquiv ((Φ y).app n s).1.2)
      rw [base, natural g s s' hs, ← SSet.yonedaEquiv_comp, base ((Φ y).app n s)]
      simp only [Category.assoc]
  all_goals
    choose t ht using exists_coneOver_eq_id.{u}
    have hf : ∀ {C : SSet.{u}} {y : C _⦋0⦌} {n : SimplexCategory}
        (s : (SSet.sliceOverVertex y).obj (op n)), ((Φ y).app (op n) s).1.1 =
          ((Φ _).app (op n) (t n)).1.1 ≫ SSet.yonedaEquiv.symm (coneOver s) := fun {C y n} s ↦ by
      refine natural (SSet.yonedaEquiv.symm (coneOver s)) (t n) s ?_
      rw [ht]
      exact (SSet.yonedaEquiv.apply_symm_apply (coneOver s)).symm
    have hp : ∀ {C : SSet.{u}} {y : C _⦋0⦌} {n : SimplexCategory}
        (s : (SSet.sliceOverVertex y).obj (op n)), ((Φ y).app (op n) s).1.2 =
          SSet.yonedaEquiv.symm ((Φ y ≫ InfinityCat.altSliceOver.forget _).app (op n) s) :=
      fun s ↦ (SSet.yonedaEquiv.symm_apply_apply _).symm
  · refine .inl fun {C} y ↦ SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦
      Subtype.ext (Prod.ext ((hf s).trans ?_) ((hp s).trans (by rw [h]; rfl)))
    refine congrArg (· ≫ SSet.yonedaEquiv.symm (coneOver s))
      (eq_collapseOver _ _ ?_ ?_)
    · refine ((Φ _).app _ (t _)).2.1.trans (congrArg (fst _ _ ≫ ·) ((hp _).trans ?_))
      rw [h, ← yonedaEquiv_symm_objEquiv]
      refine congrArg SSet.yonedaEquiv.symm ((coneOver_base _).trans ?_)
      rw [ht]
      exact congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id (inl' n.unop ⦋0⦌))
    · refine ((Φ _).app _ (t _)).2.2.trans (congrArg (snd _ _ ≫ ·) ?_)
      rw [← yonedaEquiv_symm_objEquiv, yonedaEquiv_symm_vertex]
  · refine .inr fun {C} y n s ↦ (hf s).trans ?_
    have e : ((Φ _).app _ (t n.unop)).1.1 = SSet.const _ := prism_hom_ext
      (((Φ _).app _ (t _)).2.1.trans ((congrArg (fst _ _ ≫ ·) ((hp _).trans (by
        rw [h]
        exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv.apply_symm_apply _)))).trans
          ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)))
      (((Φ _).app _ (t _)).2.2.trans ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm))
    rw [e, SSet.const_comp]
    exact congrArg SSet.const (coneOver_vertex s)

/-- A map from the slices to the fat slices under a vertex that is natural in both is the comparison
map or constant at the identity of the vertex. -/
theorem natural_sliceUnderToFat
    (Φ : ∀ {C : SSet.{u}} (x : C _⦋0⦌),
      SSet.sliceUnderVertex x ⟶ InfinityCat.altSlice (SSet.const x : Δ[0] ⟶ C))
    (natural : ∀ {C C' : SSet.{u}} (g : C ⟶ C') {x : C _⦋0⦌} {x' : C' _⦋0⦌} {n : SimplexCategoryᵒᵖ}
      (s : (SSet.sliceUnderVertex x).obj n) (s' : (SSet.sliceUnderVertex x').obj n),
      coneUnder s' = g.app _ (coneUnder s) → ((Φ x').app n s').1.1 = ((Φ x).app n s).1.1 ≫ g) :
    (∀ {C : SSet.{u}} (x : C _⦋0⦌), Φ x = sliceUnderToFat x) ∨
      ∀ {C : SSet.{u}} (x : C _⦋0⦌) (n : SimplexCategoryᵒᵖ) (s : (SSet.sliceUnderVertex x).obj n),
        ((Φ x).app n s).1.1 = SSet.const x := by
  have base : ∀ {C : SSet.{u}} {x : C _⦋0⦌} {n : SimplexCategoryᵒᵖ}
      (a : (InfinityCat.altSlice (SSet.const x : Δ[0] ⟶ C)).obj n),
      a.1.2 = lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ SSet.ι₁ ≫ a.1.1 := fun a ↦ by
    rw [a.2.2, lift_snd_assoc, Category.id_comp]
  obtain h | h := natural_forget_under (fun x ↦ Φ x ≫ InfinityCat.altSlice.forget (SSet.const x))
    fun {C C'} g {x x' n} s s' hs ↦ by
      change SSet.yonedaEquiv ((Φ x').app n s').1.2 = g.app n (SSet.yonedaEquiv ((Φ x).app n s).1.2)
      rw [base, natural g s s' hs, ← SSet.yonedaEquiv_comp, base ((Φ x).app n s)]
      simp only [Category.assoc]
  all_goals
    choose t ht using exists_coneUnder_eq_id.{u}
    have hf : ∀ {C : SSet.{u}} {x : C _⦋0⦌} {n : SimplexCategory}
        (s : (SSet.sliceUnderVertex x).obj (op n)), ((Φ x).app (op n) s).1.1 =
          ((Φ _).app (op n) (t n)).1.1 ≫ SSet.yonedaEquiv.symm (coneUnder s) := fun {C x n} s ↦ by
      refine natural (SSet.yonedaEquiv.symm (coneUnder s)) (t n) s ?_
      rw [ht]
      exact (SSet.yonedaEquiv.apply_symm_apply (coneUnder s)).symm
    have hp : ∀ {C : SSet.{u}} {x : C _⦋0⦌} {n : SimplexCategory}
        (s : (SSet.sliceUnderVertex x).obj (op n)), ((Φ x).app (op n) s).1.2 =
          SSet.yonedaEquiv.symm ((Φ x ≫ InfinityCat.altSlice.forget _).app (op n) s) :=
      fun s ↦ (SSet.yonedaEquiv.symm_apply_apply _).symm
  · refine .inl fun {C} x ↦ SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦
      Subtype.ext (Prod.ext ((hf s).trans ?_) ((hp s).trans (by rw [h]; rfl)))
    refine congrArg (· ≫ SSet.yonedaEquiv.symm (coneUnder s))
      (eq_collapseUnder _ _ ?_ ?_)
    · refine ((Φ _).app _ (t _)).2.1.trans (congrArg (fst _ _ ≫ ·) ?_)
      rw [← yonedaEquiv_symm_objEquiv, yonedaEquiv_symm_vertex]
    · refine ((Φ _).app _ (t _)).2.2.trans (congrArg (snd _ _ ≫ ·) ((hp _).trans ?_))
      rw [h, ← yonedaEquiv_symm_objEquiv]
      refine congrArg SSet.yonedaEquiv.symm ((coneUnder_base _).trans ?_)
      rw [ht]
      exact congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id (inr' ⦋0⦌ n.unop))
  · refine .inr fun {C} x n s ↦ (hf s).trans ?_
    have e : ((Φ _).app _ (t n.unop)).1.1 = SSet.const _ := prism_hom_ext
      (((Φ _).app _ (t _)).2.1.trans ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm))
      (((Φ _).app _ (t _)).2.2.trans ((congrArg (snd _ _ ≫ ·) ((hp _).trans (by
        rw [h]
        exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv.apply_symm_apply _)))).trans
          ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)))
    rw [e, SSet.const_comp]
    exact congrArg SSet.const (coneUnder_vertex s)

/-! ### The right and the left mapping space, and the mapping space, differ -/

/-- Some edge joins two different vertices. -/
def HasArc (K : SSet.{u}) : Prop :=
  ∃ e : K _⦋1⦌, K.δ 0 e ≠ K.δ 1 e

/-- A map that is injective on vertices keeps such an edge. -/
lemma HasArc.map {K L : SSet.{u}} (h : HasArc K) (f : K ⟶ L)
    (hf : Function.Injective (f.app (op ⦋0⦌))) : HasArc L := by
  obtain ⟨e, he⟩ := h
  refine ⟨f.app _ e, fun h ↦ he (hf ?_)⟩
  exact (NatTrans.naturality_apply f _ e).trans (h.trans (NatTrans.naturality_apply f _ e).symm)

/-- An isomorphism keeps such an edge. -/
lemma HasArc.of_iso {K L : SSet.{u}} (h : HasArc K) (e : K ≅ L) : HasArc L :=
  h.map e.hom ((isIso_iff_bijective (e.hom.app (op ⦋0⦌))).1 inferInstance).1

/-- The triangle with its edge from `i` to `i + 1` collapsed. -/
noncomputable abbrev collapsed (i : Fin 2) : SSet.{u} :=
  (SSet.collapsedSimplex.{u} 2 i).right

/-- The two vertices of the collapsed triangle. -/
noncomputable abbrev collapsedEnd (i e : Fin 2) : (collapsed.{u} i) _⦋0⦌ :=
  Quot.mk _ (.inr e)

/-- A simplex of the triangle as one of the collapsed triangle. -/
noncomputable abbrev toCollapsed (i : Fin 2) {n : SimplexCategory} (f : n ⟶ ⦋2⦌) :
    (collapsed.{u} i).obj (op n) :=
  Quot.mk _ (.inl (SSet.stdSimplex.objEquiv.symm f))

/-- The vertex of the collapsed triangle to which a vertex of the triangle goes. -/
def side (i : Fin 2) (k : Fin 3) : Fin 2 :=
  if k.val ≤ i.val then 0 else 1

/-- The vertices of a simplex of the collapsed triangle. -/
def sides (i : Fin 2) {n : SimplexCategory} :
    (collapsed.{u} i).obj (op n) → Fin (n.len + 1) → Fin 2 :=
  Quot.lift (Sum.elim (fun a k ↦ side i ((SSet.stdSimplex.objEquiv a).toOrderHom k))
      fun e _ ↦ e) (by
    rintro _ _ ⟨a, e, rfl, rfl, h⟩
    exact funext fun k ↦ congrArg (fun f ↦ f.toOrderHom k) h)

open Classical in
/-- The simplex of the triangle that gives a simplex of the collapsed triangle, if the latter is not
constant. -/
noncomputable def lifted (i : Fin 2) {n : SimplexCategory} :
    (collapsed.{u} i).obj (op n) → Option (n ⟶ ⦋2⦌) :=
  Quot.lift (Sum.elim (fun a ↦
      if ∃ e, ∀ k, side i ((SSet.stdSimplex.objEquiv a).toOrderHom k) = e then none
      else some (SSet.stdSimplex.objEquiv a)) fun _ ↦ none) (by
    rintro _ _ ⟨a, e, rfl, rfl, h⟩
    exact if_pos ⟨e, fun k ↦ congrArg (fun f ↦ f.toOrderHom k) h⟩)

/-- Two simplices of the triangle that meet both vertices of the collapsed triangle stay
different. -/
lemma toCollapsed_injective {i : Fin 2} {n : SimplexCategory} {f g : n ⟶ ⦋2⦌}
    {j k : Fin (n.len + 1)}
    (hf : side i (f.toOrderHom j) ≠ side i (f.toOrderHom k))
    (hg : side i (g.toOrderHom j) ≠ side i (g.toOrderHom k))
    (h : toCollapsed.{u} i f = toCollapsed i g) : f = g := by
  have e : ∀ f : n ⟶ ⦋2⦌, side i (f.toOrderHom j) ≠ side i (f.toOrderHom k) →
      lifted i (toCollapsed.{u} i f) = some f := fun f hf ↦
    if_neg fun ⟨_, he⟩ ↦ hf ((he j).trans (he k).symm)
  exact Option.some.inj ((e f hf).symm.trans ((congrArg (lifted i) h).trans (e g hg)))

/-- A simplex of the triangle all of whose vertices go to `e` is constant in the collapsed
triangle. -/
lemma toCollapsed_eq {i e : Fin 2} {n : SimplexCategory} {f : n ⟶ ⦋2⦌}
    (h : ∀ k, side i (f.toOrderHom k) = e) : toCollapsed.{u} i f = Quot.mk _ (.inr e) :=
  Quot.sound ⟨_, e, rfl, rfl, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))⟩

/-- With its first edge collapsed, the triangle is an edge of the right mapping space between two
different edges. -/
lemma hasArc_homR :
    HasArc (SSet.homR (collapsed.{u} 1) (collapsedEnd 1 0) (collapsedEnd 1 1)).toSSet := by
  refine ⟨⟨toCollapsed 1 (𝟙 _), toCollapsed_eq (by decide), toCollapsed_eq (by decide)⟩, fun h ↦ ?_⟩
  have e : SimplexCategory.addTop.map (SimplexCategory.δ 0) =
      SimplexCategory.addTop.map (SimplexCategory.δ 1) :=
    toCollapsed_injective (i := 1) (j := 0) (k := 1) (by decide) (by decide)
      (congrArg Subtype.val h)
  exact absurd (congrArg (fun f ↦ f.toOrderHom 0) e) (by decide)

/-- With its last edge collapsed, the triangle is an edge of the left mapping space between two
different edges. -/
lemma hasArc_homL :
    HasArc (SSet.homL (collapsed.{u} 0) (collapsedEnd 0 0) (collapsedEnd 0 1)).toSSet := by
  refine ⟨⟨toCollapsed 0 (𝟙 _), toCollapsed_eq (by decide), toCollapsed_eq (by decide)⟩, fun h ↦ ?_⟩
  have e : SimplexCategory.addBottom.map (SimplexCategory.δ 0) =
      SimplexCategory.addBottom.map (SimplexCategory.δ 1) :=
    toCollapsed_injective (i := 0) (j := 0) (k := 1) (by decide) (by decide)
      (congrArg Subtype.val h)
  exact absurd (congrArg (fun f ↦ f.toOrderHom 1) e) (by decide)

/-- With its first edge collapsed, the triangle gives no edge of the left mapping space between two
different edges. -/
lemma not_hasArc_homL :
    ¬ HasArc (SSet.homL (collapsed.{u} 1) (collapsedEnd 1 0) (collapsedEnd 1 1)).toSSet := by
  rintro ⟨⟨s, _, hs⟩, h⟩
  refine h (Subtype.ext ?_)
  obtain ⟨f | e⟩ := s
  · obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective f
    have h₂ : ∀ k : Fin 3, side 1 k = 1 → k = 2 := by decide
    have hf : ∀ k : Fin 2, f.toOrderHom k.succ = (2 : Fin 3) := fun k ↦
      h₂ _ (congrFun (congrArg (sides 1) hs) k)
    refine congrArg (toCollapsed.{u} 1)
      (a₁ := SimplexCategory.addBottom.map (SimplexCategory.δ 0) ≫ f)
      (a₂ := SimplexCategory.addBottom.map (SimplexCategory.δ 1) ≫ f)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_)))
    change Fin 2 at k
    fin_cases k
    · rfl
    · exact (hf 1).trans (hf 0).symm
  · rfl

/-- With its last edge collapsed, the triangle gives no edge of the right mapping space between two
different edges. -/
lemma not_hasArc_homR :
    ¬ HasArc (SSet.homR (collapsed.{u} 0) (collapsedEnd 0 0) (collapsedEnd 0 1)).toSSet := by
  rintro ⟨⟨s, _, hs⟩, h⟩
  refine h (Subtype.ext ?_)
  obtain ⟨f | e⟩ := s
  · obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective f
    have h₀ : ∀ k : Fin 3, side 0 k = 0 → k = 0 := by decide
    have hf : ∀ k : Fin 2, f.toOrderHom k.castSucc = (0 : Fin 3) := fun k ↦
      (congrArg f.toOrderHom (Fin.succAbove_last_apply k).symm).trans
        (h₀ _ (congrFun (congrArg (sides 0) hs) k))
    refine congrArg (toCollapsed.{u} 0) (a₁ := SimplexCategory.addTop.map (SimplexCategory.δ 0) ≫ f)
      (a₂ := SimplexCategory.addTop.map (SimplexCategory.δ 1) ≫ f)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_)))
    change Fin 2 at k
    fin_cases k
    · exact (hf 1).trans (hf 0).symm
    · rfl
  · rfl

/-- The right and the left mapping space are in general not isomorphic. -/
theorem exists_rightMappingSpace_not_iso_left :
    ∃ (C : SSet.{u}) (x y : C _⦋0⦌), IsEmpty (rightMappingSpace x y ≅ leftMappingSpace x y) := by
  refine ⟨collapsed 1, collapsedEnd 1 0, collapsedEnd 1 1, ⟨fun e ↦ not_hasArc_homL.{u} ?_⟩⟩
  obtain ⟨r⟩ := nonempty_rightMappingSpace_iso_homR (collapsedEnd.{u} 1 0) (collapsedEnd 1 1)
  obtain ⟨l⟩ := nonempty_leftMappingSpace_iso_homL (collapsedEnd.{u} 1 0) (collapsedEnd 1 1)
  exact hasArc_homR.of_iso (r.symm ≪≫ e ≪≫ l)

/-- The mapping space is the fibre of the fat slice over a vertex, and in general not that of the
slice. -/
theorem mapSpace_eq_fatSliceOverFibre :
    (∀ {C : SSet.{u}} (x y : C _⦋0⦌), IsIso (fatSliceOverFibreToMapSpace x y)) ∧
      ∃ (C : SSet.{u}) (x y : C _⦋0⦌), IsEmpty (rightMappingSpace x y ≅ SSet.mapSpace C x y) := by
  refine ⟨isIso_fatSliceOverFibreToMapSpace, collapsed 0, collapsedEnd 0 0, collapsedEnd 0 1,
    ⟨fun e ↦ not_hasArc_homR.{u} ?_⟩⟩
  obtain ⟨r⟩ := nonempty_rightMappingSpace_iso_homR (collapsedEnd.{u} 0 0) (collapsedEnd 0 1)
  obtain ⟨l⟩ := nonempty_leftMappingSpace_iso_homL (collapsedEnd.{u} 0 0) (collapsedEnd 0 1)
  exact ((hasArc_homL.of_iso l.symm).map _ (leftToMapSpace_injective _ _ _)).of_iso (e.symm ≪≫ r)

/-- The mapping space is the fibre of the fat slice under a vertex, and in general not that of the
slice. -/
theorem mapSpace_eq_fatSliceUnderFibre :
    (∀ {C : SSet.{u}} (x y : C _⦋0⦌), IsIso (fatSliceUnderFibreToMapSpace x y)) ∧
      ∃ (C : SSet.{u}) (x y : C _⦋0⦌), IsEmpty (leftMappingSpace x y ≅ SSet.mapSpace C x y) := by
  refine ⟨isIso_fatSliceUnderFibreToMapSpace, collapsed 1, collapsedEnd 1 0, collapsedEnd 1 1,
    ⟨fun e ↦ not_hasArc_homL.{u} ?_⟩⟩
  obtain ⟨r⟩ := nonempty_rightMappingSpace_iso_homR (collapsedEnd.{u} 1 0) (collapsedEnd 1 1)
  obtain ⟨l⟩ := nonempty_leftMappingSpace_iso_homL (collapsedEnd.{u} 1 0) (collapsedEnd 1 1)
  exact ((hasArc_homR.of_iso r.symm).map _ (rightToMapSpace_injective _ _ _)).of_iso (e.symm ≪≫ l)

end InfinityFoundations.MappingSpaceSanity
