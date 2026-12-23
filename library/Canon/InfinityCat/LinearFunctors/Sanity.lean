/-
Tests of linear functors between tensored infinity-categories.
-/
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MonoidalFunctorModule.Sanity
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.OrderedActionFibre
import Canon.Lemmas.InfinityCat.ProductWithOrder.Edges
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LinearFunctors.FromAction.Comparison
import Canon.Lemmas.InfinityCat.LinearFunctors.PreservedColimits
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SSet.MapsToColimitNerve

/-!
# Tests of linear functors between tensored infinity-categories

Identities and composites are linear.  Over the point, the nerve of a preorder `L` times the
base is tensored by the trivial action, and the maps given by constants are linear.  Of the
truth values the constant at falsity preserves small colimits and the one at truth does not.
From `ℕ∞` to the truth values the map `x ↦ (x = ⊤)` is linear and preserves finite colimits, not
all small ones.
An inequality between two constants is a morphism of linear functors, and between integers it is
one of colimit-preserving linear functors.  For the natural numbers acting on themselves by
multiplication, doubling is linear and halving, a map over the monoid, is not.  The forgetful
functor gives the underlying functors, is not constant on morphisms and from the point reaches
every functor of underlying infinity-categories, and a smaller collection of shapes allows more
functors.  The tensored infinity-categories come from those tensored over the operad of left
modules, and for these linear functors are the maps over this operad that preserve coCartesian edges
and are the identity on what acts.
-/

namespace InfinityCat.LinearFunctorsSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

variable {A M N P : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A} {r'' : P ⟶ A}

/-- The identity is linear. -/
theorem isLinearFunctor_id (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) :
    IsLinearFunctor p r r (𝟙 M) :=
  ⟨Category.id_comp _, fun _ h => h⟩

/-- A composite of linear functors is linear. -/
theorem isLinearFunctor_comp {F : M ⟶ N} {G : N ⟶ P} (hF : IsLinearFunctor p r r' F)
    (hG : IsLinearFunctor p r' r'' G) : IsLinearFunctor p r r'' (F ≫ G) :=
  ⟨by rw [Category.assoc, hG.1, hF.1], fun e he => hG.2 _ (hF.2 e he)⟩

/-- Monoidal functors are the maps that are linear over the base with the trivial action. -/
theorem isLinearFunctor_base_iff {A B : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (q : B ⟶ NDelta.{u} 1)
    (f : A ⟶ B) : IsLinearFunctor (𝟙 _) p q f ↔ IsMonoidalFunctor p q f := by
  simp only [IsLinearFunctor, IsMonoidalFunctor, Category.comp_id]

/-- The map that adds a marked vertex keeps all edges coCartesian and is not linear, as it is not
over the base. -/
theorem not_isLinearFunctor_addMarked :
    (∀ e, IsCoCartesianEdge (𝟙 (NDelta.{u} 1) ≫ 𝟙 _) ((NDelta.addMarked.{u}).app _ e)) ∧
      ¬ IsLinearFunctor (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _) NDelta.addMarked :=
  ⟨by simpa only [Category.comp_id] using
      MonoidalFunctorModuleSanity.not_isMonoidalFunctor_addMarked.1,
    fun h => MonoidalFunctorModuleSanity.not_isMonoidalFunctor_addMarked.2
      ((isLinearFunctor_base_iff _ _ _).1 h)⟩

/-- The algebra at the point is a map over the base that is not linear. -/
theorem not_isLinearFunctor_pointAlg :
    TypeFam.constMap (Φ := DeltaN.cut.{1} 1) (TypeFam.isPullback_deltaProj 1) PUnit (𝟭 _) ≫
        TypeFam.deltaProj 1 = 𝟙 (NDelta.{1} 1) ∧
      ¬ IsLinearFunctor (𝟙 (NDelta.{1} 1)) (𝟙 _) (TypeFam.deltaProj 1)
        (TypeFam.constMap (Φ := DeltaN.cut.{1} 1) (TypeFam.isPullback_deltaProj 1) PUnit
          (𝟭 _)) :=
  ⟨TypeFam.constMap_snd _ PUnit (𝟭 _), fun h =>
    MonoidalFunctorModuleSanity.not_isMonoidalFunctor_pointAlg.2
      ((isLinearFunctor_base_iff _ _ _).1 h)⟩

/-- The identity between two copies of the base, put at different points of an infinity-category
with the trivial action, lies over `N(Δᵒᵖ)` and is not linear. -/
theorem not_isLinearFunctor_copies :
    ¬ IsLinearFunctor (snd (nerve (ULift.{u} (Fin 2))) (NDelta.{u} 1))
      (lift (SSet.const (nerveEquiv.symm (ULift.up 0))) (𝟙 _))
      (lift (SSet.const (nerveEquiv.symm (ULift.up 1))) (𝟙 _)) (𝟙 (NDelta.{u} 1)) := fun h => by
  have h0 := congrArg (fun f : NDelta.{u} 1 ⟶ nerve (ULift.{u} (Fin 2)) ⊗ NDelta.{u} 1 =>
    nerveEquiv ((f ≫ fst _ _).app _ (NDelta.pt fun _ => ⦋0⦌))) h.1
  simp at h0
  exact absurd (congrArg ULift.down h0) (by decide)

/-- Over the base itself only `[0]` lies in the underlying infinity-category. -/
theorem pt_mem_tensoredUnderlying_iff (n : ℕ) :
    NDelta.pt.{u} (fun _ : Fin 1 => SimplexCategory.mk n) ∈
        (tensoredUnderlying (𝟙 (NDelta.{u} 1)) (𝟙 _)).obj (op ⦋0⦌) ↔ n = 0 := by
  rw [vertex_mem_fibre_iff]
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  have h' : NDelta.pt.{u} (fun _ : Fin 1 => SimplexCategory.mk n) =
      NDelta.pt fun _ => ⦋0⦌ := h
  exact congrArg (fun x => ((nerveEquiv x).unop.shape 0).len) h'

/-- The vertices are the linear functors. -/
theorem vertex_mem_linearFunctors_iff (F : M ⟶ N) :
    homVertexEquiv M N F ∈ (linearFunctors p r r').obj (op ⦋0⦌) ↔ IsLinearFunctor p r r' F := by
  have hfib : homVertexEquiv M N F ∈
      (fibre ((ihom M).map r') (homVertexEquiv M A r)).obj (op ⦋0⦌) ↔ F ≫ r' = r := by
    rw [vertex_mem_fibre_iff]
    exact (homVertexEquiv M A).apply_eq_iff_eq (x := F ≫ r')
  constructor
  · rintro ⟨-, h⟩
    have := (vertex_mem_fullSubcomplex_iff _).1 h
    rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at this
  · intro h
    refine ⟨hfib.2 h.1, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply]

/-- The algebra at the point, a map over the base, is not a vertex of the linear functors. -/
theorem pointAlg_not_mem :
    TypeFam.constMap (Φ := DeltaN.cut.{1} 1) (TypeFam.isPullback_deltaProj 1) PUnit (𝟭 _) ≫
        TypeFam.deltaProj 1 = 𝟙 (NDelta.{1} 1) ∧
      homVertexEquiv _ _ (TypeFam.constMap (Φ := DeltaN.cut.{1} 1)
          (TypeFam.isPullback_deltaProj 1) PUnit (𝟭 _)) ∉
        (linearFunctors (𝟙 (NDelta.{1} 1)) (𝟙 _) (TypeFam.deltaProj 1)).obj (op ⦋0⦌) :=
  ⟨not_isLinearFunctor_pointAlg.1, fun h =>
    not_isLinearFunctor_pointAlg.2 ((vertex_mem_linearFunctors_iff _).1 h)⟩

/-- All simplices of the linear functors lie over the identity of `A`. -/
theorem simplices_over {Δ : SimplexCategoryᵒᵖ} (σ : ((ihom M).obj N).obj Δ)
    (h : σ ∈ (linearFunctors p r r').obj Δ) :
    ((linearFunctors p r r').ι ≫ (ihom M).map r').app Δ ⟨σ, h⟩ =
      (SSet.const (homVertexEquiv M A r) :
        (linearFunctors p r r' : SSet.{u}) ⟶ (ihom M).obj A).app Δ ⟨σ, h⟩ := by
  have hle : linearFunctors p r r' ≤ fibre ((ihom M).map r') (homVertexEquiv M A r) := inf_le_left
  exact congrArg (fun φ => φ.app Δ (⟨σ, hle _ h⟩ :
    (fibre ((ihom M).map r') (homVertexEquiv M A r)).obj Δ))
    (fibre_ι_comp ((ihom M).map r') (homVertexEquiv M A r))

/-- The vertices are the linear functors whose underlying functor preserves small colimits. -/
theorem vertex_mem_cocontinuousLinearFunctors_iff (F : M ⟶ N) :
    homVertexEquiv M N F ∈ (cocontinuousLinearFunctors.{w} p r r').obj (op ⦋0⦌) ↔
      ∃ h : IsLinearFunctor p r r' F, SSet.PreservesSmallColimits.{w} h.underlying := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨x, hx, rfl⟩ : ∃ x : M ⟶ N, (∃ h : IsLinearFunctor p r r' x,
        SSet.PreservesSmallColimits.{w} h.underlying) ∧ x = F :=
      ⟨_, (vertex_mem_fullSubcomplex_iff _).1 h, Equiv.symm_apply_apply _ _⟩
    exact hx
  · intro h
    refine ⟨(vertex_mem_linearFunctors_iff F).2 h.1, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    exact h

/-- The identity of an infinity-category tensored over `A` is a colimit-preserving linear
functor. -/
theorem id_mem (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) :
    homVertexEquiv M M (𝟙 M) ∈ (cocontinuousLinearFunctors.{w} p r r).obj (op ⦋0⦌) := by
  refine (vertex_mem_cocontinuousLinearFunctors_iff _).2 ⟨isLinearFunctor_id p r, ?_⟩
  rw [show (isLinearFunctor_id p r).underlying = 𝟙 _ by
    rw [← cancel_mono (tensoredUnderlying p r).ι, IsLinearFunctor.underlying, fibreMap,
      Subcomplex.lift_ι, Category.comp_id, Category.id_comp]]
  exact SSet.FoundationsSanity.preservesSmallColimits_id _

/-! ### Trivial actions of the point -/

/-- The constant map between trivial actions of the point on nerves of preorders is linear. -/
theorem isLinearFunctor_const {L L' : Type u} [Preorder L] [Preorder L'] (b : L') :
    IsLinearFunctor (𝟙 (NDelta.{u} 1)) (snd (nerve L) (NDelta.{u} 1))
      (snd (nerve L') (NDelta.{u} 1))
      (lift (SSet.const (nerveEquiv.symm b)) (snd (nerve L) (NDelta.{u} 1))) := by
  refine ⟨lift_snd _ _, fun e _ => ?_⟩
  rw [Category.comp_id]
  have := (quasicategory_iff_of_isTerminal
    (isTerminalTensorUnit.from (nerve L')) isTerminalTensorUnit).1 inferInstance
  refine IsCoCartesianEdge.of_isPullback
    (IsPullback.of_is_product (tensorProductIsBinaryProduct (nerve L') (NDelta.{u} 1))
      isTerminalTensorUnit) ?_
  have : InnerFibration (isTerminalTensorUnit.from
      ((pair (nerve L') (NDelta.{u} 1)).obj ⟨WalkingPair.left⟩)) := this
  have : (𝟙_ SSet.{u}).Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 (𝟙_ SSet.{u}))
    isTerminalTensorUnit).2 ⟨innerFibrations.id_mem _⟩
  intro n σ₀ τ w hd
  exact SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge σ₀ τ w (hornInitialEdge n)
    rfl rfl ⟨(Edge.InvStruct.invStructId (show (nerve L') _⦋0⦌ from nerveEquiv.symm b)).ofEq
      hd.symm⟩

/-- A map between nerves of preorders is linear for the trivial actions of the point. -/
theorem isLinearFunctor_whiskerRight {L L' : Type u} [Preorder L] [Preorder L']
    (g : nerve L ⟶ nerve L') :
    IsLinearFunctor (𝟙 (NDelta.{u} 1)) (snd (nerve L) (NDelta.{u} 1))
      (snd (nerve L') (NDelta.{u} 1)) (g ▷ NDelta.{u} 1) := by
  refine ⟨whiskerRight_snd _ _, fun e he => ?_⟩
  rw [Category.comp_id] at he ⊢
  exact ProductWithOrder.isCoCartesianEdge_whiskerRight g he

/-- The underlying infinity-category of the trivial action of the point on a preorder. -/
noncomputable def trivialUnderlyingIso (L : Type u) [Preorder L] :
    (tensoredUnderlying (𝟙 (NDelta.{u} 1)) (snd (nerve L) (NDelta.{u} 1)) : SSet.{u}) ≅
      nerve L where
  hom := (tensoredUnderlying (𝟙 (NDelta.{u} 1)) (snd (nerve L) (NDelta.{u} 1))).ι ≫ fst _ _
  inv := Subcomplex.lift (lift (𝟙 _) (SSet.const (NDelta.pt fun _ => ⦋0⦌)))
    (range_le_fibre _ _ _ (by rw [Category.comp_id, lift_snd]))
  hom_inv_id := by
    have hU := fibre_ι_comp (snd (nerve L) (NDelta.{u} 1) ≫ 𝟙 _) (NDelta.pt fun _ => ⦋0⦌)
    rw [Category.comp_id] at hU
    rw [← cancel_mono (tensoredUnderlying (𝟙 (NDelta.{u} 1)) (snd (nerve L) (NDelta.{u} 1))).ι,
      Category.id_comp, Category.assoc, Subcomplex.lift_ι]
    ext1
    · simp
    · rw [Category.assoc, lift_snd, comp_const]
      exact hU.symm
  inv_hom_id := by rw [Subcomplex.lift_ι_assoc, lift_fst]

/-- The underlying functor of such a map is the map itself, up to these isomorphisms. -/
theorem underlying_whiskerRight {L L' : Type u} [Preorder L] [Preorder L']
    (g : nerve L ⟶ nerve L') :
    (isLinearFunctor_whiskerRight g).underlying =
      (trivialUnderlyingIso L).hom ≫ g ≫ (trivialUnderlyingIso L').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  simp [trivialUnderlyingIso, IsLinearFunctor.underlying, fibreMap]

/-- The underlying functor of a constant map between trivial actions is the constant functor,
up to the isomorphism of the fibre with the preorder. -/
theorem underlying_const {L : Type u} [Preorder L] (b : L) :
    ∃ e : (tensoredUnderlying (𝟙 (NDelta.{u} 1)) (snd (nerve L) (NDelta.{u} 1)) : SSet.{u}) ≅
        nerve L,
      e.inv ≫ (isLinearFunctor_const (L := L) b).underlying ≫ e.hom =
        SSet.const (nerveEquiv.symm b) :=
  ⟨trivialUnderlyingIso L, by
    simp [trivialUnderlyingIso, IsLinearFunctor.underlying, fibreMap]
    rfl⟩

/-- The underlying functor of a constant map preserves small colimits exactly when the constant
functor of the preorder does. -/
theorem preservesSmallColimits_underlying_const_iff {L : Type u} [Preorder L] (b : L) :
    SSet.PreservesSmallColimits.{w} (isLinearFunctor_const (L := L) b).underlying ↔
      SSet.PreservesSmallColimits.{w}
        (SSet.const (nerveEquiv.symm b) : nerve L ⟶ nerve L) := by
  obtain ⟨e, he⟩ := underlying_const b
  have hiso : ∀ {X Y : SSet.{u}} (F : X ≅ Y), SSet.PreservesSmallColimits.{w} F.hom :=
    fun F K _ p c hc => SSet.mapsToColimit_of_isIso F.hom hc
  rw [← he]
  refine ⟨fun h => SSet.FoundationsSanity.PreservesSmallColimits.comp (hiso e.symm)
    (SSet.FoundationsSanity.PreservesSmallColimits.comp h (hiso e)), fun h => ?_⟩
  have := SSet.FoundationsSanity.PreservesSmallColimits.comp
    (SSet.FoundationsSanity.PreservesSmallColimits.comp (hiso e) h) (hiso e.symm)
  simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc] using this

/-- **Two linear functors, one of which preserves colimits.**  Of the truth values with the
trivial action of the point, both constants are linear and only the one at falsity preserves
small colimits. -/
theorem const_mem_iff (b : ULift.{u} Prop) :
    IsLinearFunctor (𝟙 (NDelta.{u} 1)) (snd (nerve (ULift.{u} Prop)) (NDelta.{u} 1))
        (snd (nerve (ULift.{u} Prop)) (NDelta.{u} 1))
        (lift (SSet.const (nerveEquiv.symm b))
          (snd (nerve (ULift.{u} Prop)) (NDelta.{u} 1))) ∧
      (homVertexEquiv _ _ (lift (SSet.const (nerveEquiv.symm b))
          (snd (nerve (ULift.{u} Prop)) (NDelta.{u} 1))) ∈
        (cocontinuousLinearFunctors.{w} (𝟙 (NDelta.{u} 1))
          (snd (nerve (ULift.{u} Prop)) (NDelta.{u} 1))
          (snd (nerve (ULift.{u} Prop)) (NDelta.{u} 1))).obj (op ⦋0⦌) ↔ ¬ b.down) := by
  refine ⟨isLinearFunctor_const b, ?_⟩
  have key : SSet.PreservesSmallColimits.{w} (SSet.const (nerveEquiv.symm b) :
      nerve (ULift.{u} Prop) ⟶ nerve (ULift.{u} Prop)) ↔ ¬ b.down := by
    rw [SSet.FoundationsSanity.preservesSmallColimits_nerve_iff]
    constructor
    · intro h hb
      have h0 : IsLUB (∅ : Set (ULift.{u} Prop)) (ULift.up False) :=
        ⟨fun x hx => hx.elim, fun x _ => False.elim⟩
      have h1 := (h ∅ (ULift.up False) inferInstance h0).2
        (show ULift.up False ∈ upperBounds _ by simp [upperBounds])
      exact h1 hb
    · intro hb s a _ _
      refine ⟨?_, fun x _ hb' => absurd hb' ?_⟩
      · rintro _ ⟨y, -, rfl⟩ hy
        exact absurd hy hb
      · exact hb
  rw [vertex_mem_cocontinuousLinearFunctors_iff, exists_prop_of_true (isLinearFunctor_const b),
    ← key]
  exact preservesSmallColimits_underlying_const_iff b

/-- The underlying functor of a constant map sends every object to the constant. -/
theorem underlying_const_pt (L : Type u) [Preorder L] (x b : L)
    (h : IsLinearFunctor (𝟙 (NDelta.{u} 1)) (snd (nerve L) (NDelta.{u} 1))
      (snd (nerve L) (NDelta.{u} 1))
      (lift (SSet.const (nerveEquiv.symm b)) (snd (nerve L) (NDelta.{u} 1)))) :
    ∃ hx : ((nerveEquiv.symm x, NDelta.pt fun _ => ⦋0⦌) :
        (nerve L ⊗ NDelta.{u} 1) _⦋0⦌) ∈
          (tensoredUnderlying (𝟙 (NDelta.{u} 1)) (snd (nerve L) (NDelta.{u} 1))).obj (op ⦋0⦌),
      (h.underlying.app _ ⟨_, hx⟩).1 = (nerveEquiv.symm b, NDelta.pt fun _ => ⦋0⦌) :=
  ⟨(vertex_mem_fibre_iff _ _ _).2 rfl, rfl⟩

/-- Composing with a projection, curried, is the constant map at the vertex of a map. -/
theorem curry_fst_comp {X T : SSet.{u}} (F : X ⟶ T) :
    MonoidalClosed.curry (fst X (Δ[1] : SSet.{u}) ≫ F) = SSet.const (homVertexEquiv X T F) := by
  apply SSet.hom_ext
  intro ⟨⟨k⟩⟩
  rfl

/-- **The subcategories are full.**  An inequality `b ≤ b'` is an edge of the infinity-category
of linear functors from the constant at `b` to the constant at `b'`, and of the colimit-preserving
ones if both constants are objects of it. -/
theorem exists_edge_const {L : Type u} [Preorder L] {b b' : L} (hb : b ≤ b') :
    ∃ e : ((ihom (nerve L ⊗ NDelta.{u} 1)).obj (nerve L ⊗ NDelta.{u} 1)) _⦋1⦌,
      ((ihom (nerve L ⊗ NDelta.{u} 1)).obj (nerve L ⊗ NDelta.{u} 1)).δ 1 e =
        homVertexEquiv _ _ (lift (SSet.const (nerveEquiv.symm b)) (snd _ _)) ∧
      ((ihom (nerve L ⊗ NDelta.{u} 1)).obj (nerve L ⊗ NDelta.{u} 1)).δ 0 e =
        homVertexEquiv _ _ (lift (SSet.const (nerveEquiv.symm b')) (snd _ _)) ∧
      e ∈ (linearFunctors (𝟙 (NDelta.{u} 1)) (snd (nerve L) _) (snd (nerve L) _)).obj (op ⦋1⦌) ∧
      ((∀ c ∈ [b, b'], homVertexEquiv _ _ (lift (SSet.const (nerveEquiv.symm c)) (snd _ _)) ∈
          (cocontinuousLinearFunctors.{w} (𝟙 (NDelta.{u} 1)) (snd (nerve L) _)
            (snd (nerve L) _)).obj (op ⦋0⦌)) →
        e ∈ (cocontinuousLinearFunctors.{w} (𝟙 (NDelta.{u} 1)) (snd (nerve L) _)
          (snd (nerve L) _)).obj (op ⦋1⦌)) := by
  let ε : Δ[1] ⟶ nerve L := yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE hb))
  let g := MonoidalClosed.curry (lift (snd (nerve L ⊗ NDelta.{u} 1) Δ[1] ≫ ε)
    (fst _ _ ≫ snd (nerve L) (NDelta.{u} 1)))
  have hv : ∀ r : Fin 2, g.app _ (stdSimplex.obj₀Equiv.symm r) =
      homVertexEquiv _ _ (lift (SSet.const (nerveEquiv.symm (![b, b'] r))) (snd _ _)) := fun r => by
    rw [← Equiv.symm_apply_eq, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, lift_snd_assoc, const_comp]
      congr 1
      refine nerveEquiv.injective ?_
      fin_cases r <;> rfl
    · simp only [Category.assoc, lift_snd, lift_fst_assoc, Category.id_comp]
  have hover : Subcomplex.range g ≤ fibre ((ihom _).map (snd (nerve L) (NDelta.{u} 1)))
      (homVertexEquiv _ _ (snd (nerve L) (NDelta.{u} 1))) := by
    refine range_le_fibre _ _ g ?_
    rw [← MonoidalClosed.curry_natural_right, lift_snd, curry_fst_comp]
  have hlin : Subcomplex.range g ≤
      linearFunctors (𝟙 (NDelta.{u} 1)) (snd (nerve L) _) (snd (nerve L) _) := by
    refine le_inf hover (range_le_fullSubcomplex g fun v => ?_)
    obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    rw [Set.mem_ofPred_eq, hv r, Equiv.symm_apply_apply]
    exact isLinearFunctor_const _
  refine ⟨yonedaEquiv g, ?_, ?_, hlin _ ⟨_, rfl⟩, fun h => ?_⟩
  · refine ((yonedaEquiv_symm_app_zero (yonedaEquiv g)).symm.trans ?_ : _ = _)
    rw [Equiv.symm_apply_apply]
    exact hv 0
  · refine ((yonedaEquiv_symm_app_one (yonedaEquiv g)).symm.trans ?_ : _ = _)
    rw [Equiv.symm_apply_apply]
    exact hv 1
  · refine le_inf hlin (range_le_fullSubcomplex g fun v => ?_) _ ⟨_, rfl⟩
    obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hc := h (![b, b'] r) (by fin_cases r <;> simp)
    rw [Set.mem_ofPred_eq, hv r, Equiv.symm_apply_apply]
    exact (vertex_mem_cocontinuousLinearFunctors_iff _).1 hc

/-- With no least element every constant preserves small colimits: the inequality `0 ≤ 1` of
integers is an edge between two different colimit-preserving linear functors. -/
theorem exists_edge_cocontinuous :
    ∃ e : ((ihom (nerve (ULift.{u} ℤ) ⊗ NDelta.{u} 1)).obj
        (nerve (ULift.{u} ℤ) ⊗ NDelta.{u} 1)) _⦋1⦌,
      ((ihom (nerve (ULift.{u} ℤ) ⊗ NDelta.{u} 1)).obj
          (nerve (ULift.{u} ℤ) ⊗ NDelta.{u} 1)).δ 1 e ≠
        ((ihom (nerve (ULift.{u} ℤ) ⊗ NDelta.{u} 1)).obj
          (nerve (ULift.{u} ℤ) ⊗ NDelta.{u} 1)).δ 0 e ∧
      e ∈ (cocontinuousLinearFunctors.{w} (𝟙 (NDelta.{u} 1)) (snd (nerve (ULift.{u} ℤ)) _)
        (snd (nerve (ULift.{u} ℤ)) _)).obj (op ⦋1⦌) := by
  obtain ⟨e, h₁, h₀, -, he⟩ := exists_edge_const.{w} (show ULift.up.{u} (0 : ℤ) ≤ ULift.up 1 from
    show (0 : ℤ) ≤ 1 from zero_le_one)
  refine ⟨e, fun h => ?_, he fun c _ => ?_⟩
  · rw [h₁, h₀, (homVertexEquiv _ _).apply_eq_iff_eq] at h
    have := congrArg (fun f : nerve (ULift.{u} ℤ) ⊗ NDelta.{u} 1 ⟶
        nerve (ULift.{u} ℤ) ⊗ NDelta.{u} 1 => nerveEquiv ((f ≫ fst _ _).app _
      ((nerveEquiv.symm (ULift.up.{u} (0 : ℤ)), NDelta.pt fun _ => ⦋0⦌) :
        (nerve (ULift.{u} ℤ) ⊗ NDelta.{u} 1) _⦋0⦌))) h
    exact absurd (congrArg ULift.down this) (by decide)
  · have hc : SSet.PreservesSmallColimits.{w} (SSet.const (nerveEquiv.symm c) :
        nerve (ULift.{u} ℤ) ⟶ nerve (ULift.{u} ℤ)) := by
      rw [SSet.FoundationsSanity.preservesSmallColimits_nerve_iff]
      intro s a _ ha
      rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · exact absurd (show a.down ≤ a.down - 1 from ha.2 (show ULift.up (a.down - 1) ∈
          upperBounds _ by simp [upperBounds])) (by omega)
      · exact ⟨fun z ⟨_, _, hz⟩ => hz ▸ le_rfl, fun z hz => hz ⟨y, hy, rfl⟩⟩
    exact (vertex_mem_cocontinuousLinearFunctors_iff _).2
      ⟨isLinearFunctor_const c, (preservesSmallColimits_underlying_const_iff c).2 hc⟩

/-! ### An action that is not trivial -/

section Action

open ActionBar MonoidBar

/-- The natural numbers act on themselves by multiplication.  Doubling is linear; halving lies
over the monoid and is not linear, as half of `2 * 1` is not `2` times the half of `1`. -/
theorem linear_double_not_halfDown :
    IsLinearFunctor (orderedBarProj ℕ) (toMonoid ℕ ℕ) (toMonoid ℕ ℕ)
        (linearMap double double_smul) ∧
      nerveMap (rightFunctor double_smul double_halfDown) ≫ toMonoid ℕ ℕ = toMonoid ℕ ℕ ∧
      ¬ IsLinearFunctor (orderedBarProj ℕ) (toMonoid ℕ ℕ) (toMonoid ℕ ℕ)
        (nerveMap (rightFunctor double_smul double_halfDown)) := by
  refine ⟨isLinearFunctor_linearMap double double_smul, (nerveMap_comp' _ _).symm, fun h => ?_⟩
  have he : IsCoCartesianEdge (toMonoid ℕ ℕ ≫ orderedBarProj ℕ)
      (ComposableArrows.mk₁ (actHom (2 : ℕ) (1 : ℕ))) :=
    (OrderedElements.isCoCartesianEdge_iff (functor ℕ ℕ) (actHom 2 1)).2
      (Prod.ext (funext fun i => Fin.elim0 i)
        (congrArg (· • (1 : ℕ)) (segProd_succ (fun _ : Fin 1 => (2 : ℕ)) 0 Nat.one_pos)))
  have h₂ := h.2 _ he
  rw [nerveMap_app_mk₁] at h₂
  have h₃ := ((congrArg Prod.snd
    ((OrderedElements.isCoCartesianEdge_iff (functor ℕ ℕ) _).1 h₂)).symm.trans
      (congrArg (· • halfDown 1) (segProd_succ (fun _ : Fin 1 => (2 : ℕ)) 0 Nat.one_pos)))
  exact absurd h₃ (by decide)

/-- The elements of the action over `[0]` are the natural numbers. -/
def underlyingElements : OrderedElements.Fibre (functor ℕ ℕ) ActionBar.zero.{0} ⥤ ℕ where
  obj x := x.val.2
  map f := homOfLE f.down.2

/-- A natural number as an element of the action over `[0]`. -/
def elementsOfNat : ℕ ⥤ OrderedElements.Fibre (functor ℕ ℕ) ActionBar.zero.{0} where
  obj n := ⟨(fun i => Fin.elim0 i, n)⟩
  map f := ⟨⟨fun i => Fin.elim0 i, leOfHom f⟩⟩

/-- The underlying infinity-category of the natural numbers acted on by multiplication is the
nerve of their order, although the monoid is not trivial. -/
theorem underlying_nat :
    Nonempty ((tensoredUnderlying (orderedBarProj ℕ) (toMonoid ℕ ℕ) : SSet.{0}) ≅ nerve ℕ) := by
  have h₁ : underlyingElements ⋙ elementsOfNat = 𝟭 _ :=
    CategoryTheory.Functor.ext
      (fun x => OrderedElements.Fibre.ext (Prod.ext (funext fun i => Fin.elim0 i) rfl))
      fun _ _ _ => Subsingleton.elim _ _
  have h₂ : elementsOfNat ⋙ underlyingElements = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  have : IsIso (ActionBar.underlyingMap (M := ℕ) (P := ℕ)) := OrderedElements.isIso_toFibre _ _
  refine ⟨(asIso ActionBar.underlyingMap).symm ≪≫
    ⟨nerveMap underlyingElements, nerveMap elementsOfNat, ?_, ?_⟩⟩
  · rw [← nerveMap_comp', h₁]; rfl
  · rw [← nerveMap_comp', h₂]; rfl

end Action

section Forget

open FurtherTheory MonoidalClosed

/-- The forgetful functor sends a linear functor to its underlying functor. -/
theorem forget_vertex {F : M ⟶ N} (h : IsLinearFunctor p r r' F)
    (hm : homVertexEquiv M N F ∈ (linearFunctors p r r').obj (op ⦋0⦌)) :
    (linearFunctorsForget p r r').app _ ⟨homVertexEquiv M N F, hm⟩ =
      homVertexEquiv _ _ h.underlying := by
  refine (Equiv.symm_apply_eq _).1 ((homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).trans ?_)
  rw [linearFunctorsForget, uncurry_curry, ← cancel_mono (tensoredUnderlying p r').ι]
  simp only [Category.assoc, Subcomplex.lift_ι, IsLinearFunctor.underlying, fibreMap]
  set z : (linearFunctors p r r' : SSet.{u}) _⦋0⦌ := ⟨homVertexEquiv M N F, hm⟩
  have hz : lift (𝟙 (tensoredUnderlying p r : SSet.{u})) (SSet.const z) ≫
      (tensoredUnderlying p r).ι ▷ _ = (tensoredUnderlying p r).ι ≫
        lift (𝟙 M) (SSet.const z) := by ext1 <;> simp
  rw [reassoc_of% hz, ← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  exact congrArg ((tensoredUnderlying p r).ι ≫ ·) ((homVertexEquiv M N).symm_apply_apply F)

/-- A linear functor lies in the full subcategory given by a collection of shapes exactly when its
image under the forgetful functor preserves the colimits of these shapes. -/
theorem vertex_mem_preserving_iff (K : Set SSet.{u}) {F : M ⟶ N}
    (hm : homVertexEquiv M N F ∈ (linearFunctors p r r').obj (op ⦋0⦌)) :
    homVertexEquiv M N F ∈ (linearFunctorsPreserving p r r' K).obj (op ⦋0⦌) ↔
      ∀ S ∈ K, ∀ (d : S ⟶ tensoredUnderlying p r) (c : (SSet.coconeSpace d) _⦋0⦌),
        SSet.IsColimitCocone c → SSet.MapsToColimit ((homVertexEquiv _ _).symm
          ((linearFunctorsForget p r r').app _ ⟨homVertexEquiv M N F, hm⟩)) c := by
  have hF := (vertex_mem_linearFunctors_iff F).1 hm
  rw [forget_vertex hF hm, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ : ∃ x : M ⟶ N, (∃ h : IsLinearFunctor p r r' x,
        ∀ S ∈ K, ∀ (d : S ⟶ tensoredUnderlying p r) (c : (SSet.coconeSpace d) _⦋0⦌),
          SSet.IsColimitCocone c → SSet.MapsToColimit h.underlying c) ∧ x = F :=
      ⟨_, (vertex_mem_fullSubcomplex_iff _).1 h, Equiv.symm_apply_apply _ _⟩
    exact hx'
  · intro h
    refine ⟨hm, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    exact ⟨hF, h⟩

/-- For the shapes with small sets of simplices these are the colimit-preserving linear
functors. -/
theorem preserving_small_eq :
    linearFunctorsPreserving p r r' {S | ∀ n, Small.{w} (S.obj n)} =
      cocontinuousLinearFunctors.{w} p r r' := by
  rfl

/-- Asking the colimits of all small shapes of the constant at truth, the general definition does
not contain it either. -/
theorem const_true_not_mem_preserving_small :
    homVertexEquiv _ _ (lift (SSet.const (nerveEquiv.symm (ULift.up.{u} True)))
        (snd (nerve (ULift.{u} Prop)) (NDelta.{u} 1))) ∉
      (linearFunctorsPreserving (𝟙 (NDelta.{u} 1)) (snd (nerve (ULift.{u} Prop)) _)
        (snd (nerve (ULift.{u} Prop)) _) {S | ∀ n, Small.{w} (S.obj n)}).obj (op ⦋0⦌) := by
  rw [preserving_small_eq]
  exact fun h => (const_mem_iff.{w} (ULift.up.{u} True)).2.1 h trivial

/-- No shape imposes no condition. -/
theorem preserving_empty : linearFunctorsPreserving p r r' ∅ = linearFunctors p r r' := by
  refine le_antisymm inf_le_left fun Δ σ hσ => ⟨hσ, fun v => ?_⟩
  have := (linearFunctors p r r').map v.op hσ
  exact ⟨(vertex_mem_fullSubcomplex_iff _).1 this.2, fun S hS => hS.elim⟩

/-- More shapes give fewer functors. -/
theorem preserving_antitone {K K' : Set SSet.{u}} (h : K ⊆ K') :
    linearFunctorsPreserving p r r' K' ≤ linearFunctorsPreserving p r r' K :=
  fun _ _ hσ => ⟨hσ.1, fun v =>
    ⟨(hσ.2 v).choose, fun S hS => (hσ.2 v).choose_spec S (h hS)⟩⟩

/-- **The collection of shapes matters.**  The constant at truth preserves the colimits of the
diagrams of non-empty shape and not all small colimits. -/
theorem const_true_mem_preserving_nonempty :
    homVertexEquiv _ _ (lift (SSet.const (nerveEquiv.symm (ULift.up.{u} True)))
        (snd (nerve (ULift.{u} Prop)) (NDelta.{u} 1))) ∈
      (linearFunctorsPreserving (𝟙 (NDelta.{u} 1)) (snd (nerve (ULift.{u} Prop)) _)
        (snd (nerve (ULift.{u} Prop)) _) {S | Nonempty (S _⦋0⦌)}).obj (op ⦋0⦌) ∧
    homVertexEquiv _ _ (lift (SSet.const (nerveEquiv.symm (ULift.up.{u} True)))
        (snd (nerve (ULift.{u} Prop)) (NDelta.{u} 1))) ∉
      (cocontinuousLinearFunctors.{w} (𝟙 (NDelta.{u} 1)) (snd (nerve (ULift.{u} Prop)) _)
        (snd (nerve (ULift.{u} Prop)) _)).obj (op ⦋0⦌) := by
  refine ⟨?_, fun h => (const_mem_iff.{w} (ULift.up.{u} True)).2.1 h trivial⟩
  have hF := isLinearFunctor_const (L := ULift.{u} Prop) (ULift.up.{u} True)
  refine ⟨(vertex_mem_linearFunctors_iff _).2 hF, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
  rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  refine ⟨hF, fun S hS d c hc => ?_⟩
  obtain ⟨k₀⟩ := hS
  obtain ⟨e, he⟩ := underlying_const (L := ULift.{u} Prop) (ULift.up.{u} True)
  rw [show hF.underlying = e.hom ≫ SSet.const (nerveEquiv.symm (ULift.up.{u} True)) ≫ e.inv by
    rw [← he]; simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]]
  refine (SSet.mapsToColimit_of_isIso e.hom hc).comp fun c' hc' => ?_
  refine SSet.MapsToColimit.comp ?_ fun c'' hc'' => SSet.mapsToColimit_of_isIso e.inv hc''
  rw [mapsToColimit_nerve_iff_isLUB]
  refine ⟨fun _ _ _ => trivial, fun b hb => ?_⟩
  exact hb ⟨k₀, rfl⟩

/-- **Finite colimits are not enough.**  For the trivial actions of the point on `ℕ∞` and on the
truth values, the linear functor of `x ↦ (x = ⊤)` preserves the colimits of the diagrams with
finitely many vertices and not all small colimits. -/
theorem enat_eq_top_mem_preserving_finite (f : ℕ∞ →o Prop) (hf : ∀ x, f x ↔ x = ⊤) :
    homVertexEquiv _ _ (nerveMap f.monotone.functor ▷ NDelta.{0} 1) ∈
        (linearFunctorsPreserving (𝟙 (NDelta.{0} 1)) (snd (nerve ℕ∞) _) (snd (nerve Prop) _)
          {S | Finite (S _⦋0⦌)}).obj (op ⦋0⦌) ∧
      homVertexEquiv _ _ (nerveMap f.monotone.functor ▷ NDelta.{0} 1) ∉
        (cocontinuousLinearFunctors.{0} (𝟙 (NDelta.{0} 1)) (snd (nerve ℕ∞) _)
          (snd (nerve Prop) _)).obj (op ⦋0⦌) := by
  obtain rfl : f = ⟨fun x => x = ⊤, FoundationsSanity.monotone_enat_eq_top⟩ :=
    OrderHom.ext _ _ (funext fun x => propext (hf x))
  have h := isLinearFunctor_whiskerRight
    (nerveMap FoundationsSanity.monotone_enat_eq_top.functor)
  constructor
  · refine ⟨(vertex_mem_linearFunctors_iff _).2 h, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    refine ⟨h, fun S hS d c hc => ?_⟩
    have : Finite (S _⦋0⦌) := hS
    rw [underlying_whiskerRight]
    exact (SSet.mapsToColimit_of_isIso _ hc).comp fun c' hc' =>
      (FoundationsSanity.mapsToColimit_enat_eq_top_of_finite hc').comp fun c'' hc'' =>
        SSet.mapsToColimit_of_isIso _ hc''
  · rw [vertex_mem_cocontinuousLinearFunctors_iff, exists_prop_of_true h, underlying_whiskerRight]
    intro hp
    refine FoundationsSanity.not_preservesSmallColimits_enat_eq_top fun K hK d c hc => ?_
    have := (SSet.mapsToColimit_of_isIso (trivialUnderlyingIso ℕ∞).inv hc).comp fun c' hc' =>
      (hp K hK _ c' hc').comp fun c'' hc'' =>
        SSet.mapsToColimit_of_isIso (trivialUnderlyingIso Prop).hom hc''
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] using this

/-- **The forgetful functor on morphisms.**  An edge of linear functors goes to an edge between the
underlying functors of its ends. -/
theorem forget_edge_ends {F : M ⟶ N} (h : IsLinearFunctor p r r' F)
    (e : (linearFunctors p r r' : SSet.{u}) _⦋1⦌) (i : Fin 2)
    (he : ((linearFunctors p r r' : SSet.{u}).δ i e).1 = homVertexEquiv M N F) :
    ((ihom (tensoredUnderlying p r : SSet.{u})).obj (tensoredUnderlying p r')).δ i
        ((linearFunctorsForget p r r').app _ e) = homVertexEquiv _ _ h.underlying := by
  refine (SSet.δ_naturality_apply (linearFunctorsForget p r r') i e).symm.trans ?_
  have hm := (vertex_mem_linearFunctors_iff F).2 h
  rw [show (linearFunctors p r r' : SSet.{u}).δ i e = ⟨homVertexEquiv M N F, hm⟩ from
    Subtype.ext he]
  exact forget_vertex h hm

/-- An edge between linear functors with different underlying functors goes to an edge that is not
a loop: the forgetful functor is not constant on morphisms. -/
theorem forget_edge_ne {F G : M ⟶ N} (hF : IsLinearFunctor p r r' F)
    (hG : IsLinearFunctor p r r' G) (e : (linearFunctors p r r' : SSet.{u}) _⦋1⦌)
    (h₁ : ((linearFunctors p r r' : SSet.{u}).δ 1 e).1 = homVertexEquiv M N F)
    (h₀ : ((linearFunctors p r r' : SSet.{u}).δ 0 e).1 = homVertexEquiv M N G)
    (hne : hF.underlying ≠ hG.underlying) :
    ((ihom (tensoredUnderlying p r : SSet.{u})).obj (tensoredUnderlying p r')).δ 1
        ((linearFunctorsForget p r r').app _ e) ≠
      ((ihom (tensoredUnderlying p r : SSet.{u})).obj (tensoredUnderlying p r')).δ 0
        ((linearFunctorsForget p r r').app _ e) := fun h => by
  rw [forget_edge_ends hF e 1 h₁, forget_edge_ends hG e 0 h₀] at h
  exact hne ((homVertexEquiv _ _).injective h)

/-- Such an edge exists: two constants at different integers have different underlying functors and
the inequality between them is an edge of linear functors. -/
theorem underlying_const_ne :
    (isLinearFunctor_const (L := ULift.{u} ℤ) (ULift.up.{u} (0 : ℤ))).underlying ≠
      (isLinearFunctor_const (L := ULift.{u} ℤ) (ULift.up.{u} (1 : ℤ))).underlying := by
  intro hu
  let U := tensoredUnderlying (𝟙 (NDelta.{u} 1)) (snd (nerve (ULift.{u} ℤ)) (NDelta.{u} 1))
  have key : ∀ b : ULift.{u} ℤ, (isLinearFunctor_const (L := ULift.{u} ℤ) b).underlying ≫ U.ι ≫
      fst _ _ = SSet.const (nerveEquiv.symm b) := fun b => by
    rw [IsLinearFunctor.underlying, fibreMap, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      lift_fst]
    rfl
  have hconst : (SSet.const (nerveEquiv.symm (ULift.up.{u} (0 : ℤ))) :
      (U : SSet.{u}) ⟶ nerve (ULift.{u} ℤ)) = SSet.const (nerveEquiv.symm (ULift.up 1)) := by
    rw [← key, ← key, hu]
  have hx : ((nerveEquiv.symm (ULift.up.{u} (0 : ℤ)), NDelta.pt fun _ => ⦋0⦌) :
      (nerve (ULift.{u} ℤ) ⊗ NDelta.{u} 1) _⦋0⦌) ∈ U.obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 rfl
  have h0 : nerveEquiv.symm (ULift.up.{u} (0 : ℤ)) = nerveEquiv.symm (ULift.up 1) :=
    congrArg (fun f : (U : SSet.{u}) ⟶ nerve (ULift.{u} ℤ) => f.app (op ⦋0⦌) ⟨_, hx⟩) hconst
  exact absurd (congrArg ULift.down (nerveEquiv.symm.injective h0)) (by decide)

/-- The inequality `0 ≤ 1` of integers is an edge of linear functors that the forgetful functor
sends to an edge between two different functors. -/
theorem exists_forget_edge :
    ∃ f : ((ihom (tensoredUnderlying (𝟙 (NDelta.{u} 1))
            (snd (nerve (ULift.{u} ℤ)) (NDelta.{u} 1)) : SSet.{u})).obj
          (tensoredUnderlying (𝟙 (NDelta.{u} 1))
            (snd (nerve (ULift.{u} ℤ)) (NDelta.{u} 1)) : SSet.{u})) _⦋1⦌,
      (∃ e, (linearFunctorsForget (𝟙 (NDelta.{u} 1)) (snd (nerve (ULift.{u} ℤ)) (NDelta.{u} 1))
        (snd (nerve (ULift.{u} ℤ)) (NDelta.{u} 1))).app _ e = f) ∧
      ((ihom (tensoredUnderlying (𝟙 (NDelta.{u} 1))
            (snd (nerve (ULift.{u} ℤ)) (NDelta.{u} 1)) : SSet.{u})).obj
          (tensoredUnderlying (𝟙 (NDelta.{u} 1))
            (snd (nerve (ULift.{u} ℤ)) (NDelta.{u} 1)) : SSet.{u})).δ 1 f ≠
        ((ihom (tensoredUnderlying (𝟙 (NDelta.{u} 1))
            (snd (nerve (ULift.{u} ℤ)) (NDelta.{u} 1)) : SSet.{u})).obj
          (tensoredUnderlying (𝟙 (NDelta.{u} 1))
            (snd (nerve (ULift.{u} ℤ)) (NDelta.{u} 1)) : SSet.{u})).δ 0 f := by
  obtain ⟨e, h₁, h₀, he, -⟩ := exists_edge_const.{0} (show ULift.up.{u} (0 : ℤ) ≤ ULift.up 1 from
    show (0 : ℤ) ≤ 1 from zero_le_one)
  exact ⟨_, ⟨⟨e, he⟩, rfl⟩, forget_edge_ne (p := 𝟙 (NDelta.{u} 1))
    (isLinearFunctor_const (ULift.up.{u} (0 : ℤ))) (isLinearFunctor_const (ULift.up.{u} (1 : ℤ)))
    ⟨e, he⟩ h₁ h₀ underlying_const_ne⟩

/-- Every functor of underlying infinity-categories out of the trivial action on the point comes
from a linear functor. -/
theorem forget_surjective_point (L : Type u) [Preorder L] :
    Function.Surjective ((linearFunctorsForget (𝟙 (NDelta.{u} 1))
      (snd (nerve PUnit.{u + 1}) (NDelta.{u} 1))
      (snd (nerve L) (NDelta.{u} 1))).app (op ⦋0⦌)) := by
  intro x
  obtain ⟨φ, rfl⟩ := (homVertexEquiv _ _).surjective x
  let U := tensoredUnderlying (𝟙 (NDelta.{u} 1)) (snd (nerve PUnit.{u + 1}) (NDelta.{u} 1))
  let v : (U : SSet.{u}) _⦋0⦌ :=
    ⟨(nerveEquiv.symm PUnit.unit, NDelta.pt fun _ => ⦋0⦌), (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  have hU : U.ι ≫ snd (nerve PUnit.{u + 1}) (NDelta.{u} 1) =
      SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    have := fibre_ι_comp (snd (nerve PUnit.{u + 1}) (NDelta.{u} 1) ≫ 𝟙 _)
      (NDelta.pt fun _ => ⦋0⦌)
    rwa [Category.comp_id] at this
  have hid : 𝟙 (U : SSet.{u}) = SSet.const v := by
    rw [← cancel_mono U.ι, Category.id_comp, const_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (hU.trans ?_)
    · ext Δ y
    · rw [const_comp]; rfl
  have hφ : ∀ ψ : (U : SSet.{u}) ⟶
      tensoredUnderlying (𝟙 (NDelta.{u} 1)) (snd (nerve L) (NDelta.{u} 1)),
      ψ = SSet.const (ψ.app _ v) := fun ψ => by
    rw [← const_comp, ← hid, Category.id_comp]
  set w := φ.app _ v
  have h := isLinearFunctor_const (L := PUnit.{u + 1}) (nerveEquiv w.1.1)
  refine ⟨⟨_, (vertex_mem_linearFunctors_iff _).2 h⟩, ?_⟩
  rw [forget_vertex h]
  refine congrArg _ ((hφ _).trans ((congrArg SSet.const (Subtype.ext ?_)).trans (hφ φ).symm))
  refine Prod.ext ?_ ?_
  · exact (nerveEquiv.symm_apply_apply w.1.1)
  · exact ((vertex_mem_fibre_iff _ _ _).1 w.2).symm

/-- Composition with a linear functor carries a section over a map to `A` to one over the same
map, and one whose edges are coCartesian over `N(Δᵒᵖ)` to one of the same sort. -/
theorem comp_section {X : SSet.{u}} {t : X ⟶ A} {F : M ⟶ N} (h : IsLinearFunctor p r r' F)
    {s : X ⟶ M} (hs : s ≫ r = t) :
    (s ≫ F) ≫ r' = t ∧ ∀ e : X _⦋1⦌, IsCoCartesianEdge (r ≫ p) (s.app _ e) →
      IsCoCartesianEdge (r' ≫ p) ((s ≫ F).app _ e) :=
  ⟨by rw [Category.assoc, h.1, hs], fun _ he => h.2 _ he⟩

end Forget

section Operad

open MonoidalClosed (uncurry)

/-- **Tensored infinity-categories come from the operad `LM^⊗` of left modules.**  Up to equivalence
over `N(Δᵒᵖ)`, the infinity-categories `r : M ⟶ A` tensored over monoidal ones are the maps
`N^⊛ ⟶ C^⊛` that left tensored infinity-categories `q : N^⊗ ⟶ LM^⊗` give, as in the source. -/
theorem isLeftTensored_iff_operadic :
    IsLeftTensored p r ↔ IsIsofibration r ∧ ∃ (N : SSet.{u}) (q : N ⟶ lmNerve.{u}),
      SSet.IsLeftTensored q ∧ ∃ a b,
        IsEquivalenceOver (operadicTensored q ≫ operadicMonoidal q) (r ≫ p) a ∧
        IsEquivalenceOver (operadicMonoidal q) p b ∧
        AreNaturallyEquivalentOver p (a ≫ r) (operadicTensored q ≫ b) :=
  isLeftTensored_iff_exists_operadicTensored

variable {M N : SSet.{u}} {q : M ⟶ lmNerve.{u}} {q' : N ⟶ lmNerve.{u}}

/-- **Linear functors are the monoidal functors over the operad `LM^⊗` of left modules.**  Let `M^⊗`
and `N^⊗` be left tensored infinity-categories, given as in the source by families over `LM^⊗`, and
`φ` a monoidal functor of the monoidal infinity-categories `C^⊗` and `D^⊗` that act on them, which
in the source is the identification of both with one.  A functor `H : M^⊛ ⟶ N^⊛` is linear exactly
when it is equivalent over `D^⊛` to the functor `F^⊛` given by a map `F : M^⊗ ⟶ N^⊗` over `LM^⊗`
that preserves coCartesian edges and restricts to `φ`. -/
theorem isLinearFunctor_iff_operadic (hq : SSet.IsLeftTensored q) (hq' : SSet.IsLeftTensored q')
    {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'} (hφ : φ ≫ lmAlgebraProj q' = lmAlgebraProj q)
    (hφ' : ∀ e, IsCoCartesianEdge (lmAlgebraProj q) e →
      IsCoCartesianEdge (lmAlgebraProj q') (φ.app _ e))
    (H : (lmNaturalInert q : SSet.{u}) ⟶ lmNaturalInert q') :
    IsLinearFunctor (operadicMonoidal q') (operadicTensored q ≫ operadicMonoidalMap φ hφ)
        (operadicTensored q') H ↔
      ∃ (F : M ⟶ N) (h : F ≫ q' = q)
        (hF : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app _ e))
        (hF' : pullback.fst q assToLM ≫ F = φ ≫ pullback.fst q' assToLM),
        AreNaturallyEquivalentOver (operadicTensored q')
          (IsOperadicLinearFunctor.tensored ⟨h, hF, hF'⟩) H :=
  (isLinearFunctor_iff_exists_isOperadicLinearFunctor hq hq' hφ hφ' H).trans
    ⟨fun ⟨F, hF, h⟩ => ⟨F, hF.1, hF.2.1, hF.2.2, h⟩,
      fun ⟨F, h, hF, hF', h'⟩ => ⟨F, ⟨h, hF, hF'⟩, h'⟩⟩

/-- **The infinity-categories of linear functors agree.**  The maps `F : M^⊗ ⟶ N^⊗` over `LM^⊗` that
preserve coCartesian edges and restrict to `φ` form an infinity-category equivalent to that of the
linear functors `M^⊛ ⟶ N^⊛`; the equivalence applies `F` to the inert edges that are the objects of
`M^⊛`. -/
theorem exists_equivalence_operadic (hq : SSet.IsLeftTensored q) (hq' : SSet.IsLeftTensored q')
    {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'} (hφ : φ ≫ lmAlgebraProj q' = lmAlgebraProj q)
    (hφ' : ∀ e, IsCoCartesianEdge (lmAlgebraProj q) e →
      IsCoCartesianEdge (lmAlgebraProj q') (φ.app _ e)) :
    ∃ R : (operadicLinearFunctors q q' φ : SSet.{u}) ⟶
        linearFunctors (operadicMonoidal q') (operadicTensored q ≫ operadicMonoidalMap φ hφ)
          (operadicTensored q'),
      uncurry (uncurry (R ≫ Subcomplex.ι _) ≫ inertArrow q') =
        (α_ _ _ _).inv ≫ uncurry (inertArrow q) ▷ _ ≫ uncurry (Subcomplex.ι _) ∧
      IsEquivalence R :=
  exists_isEquivalence_linearFunctors hq hq' hφ hφ'

/-- The functor underlying `F^⊛` is the functor `M ⟶ N` of the modules that `F` gives. -/
theorem exists_underlying_operadic (hq : SSet.IsLeftTensored q) (hq' : SSet.IsLeftTensored q')
    {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'} (hφ : φ ≫ lmAlgebraProj q' = lmAlgebraProj q)
    {F : M ⟶ N} (hF : IsOperadicLinearFunctor q q' φ F)
    (h : IsLinearFunctor (operadicMonoidal q') (operadicTensored q ≫ operadicMonoidalMap φ hφ)
      (operadicTensored q') hF.tensored) :
    ∃ (a : (tensoredUnderlying (operadicMonoidal q')
          (operadicTensored q ≫ operadicMonoidalMap φ hφ) : SSet.{u}) ⟶ lmModuleFiber q)
      (b : (tensoredUnderlying (operadicMonoidal q') (operadicTensored q') : SSet.{u}) ⟶
        lmModuleFiber q'),
      IsEquivalence a ∧ IsEquivalence b ∧ h.underlying ≫ b = a ≫ hF.onModules :=
  hF.exists_underlying_comp ((ComplementaryLemmas.isCocartesianFibration_iff q).1 hq.1)
    ((ComplementaryLemmas.isCocartesianFibration_iff q').1 hq'.1)
    (by rw [Category.assoc, LinearFunctors.operadicMonoidalMap_operadicMonoidal]) rfl h

/-- The linear functors that preserve the colimits of the shapes in `K` agree as well. -/
theorem exists_equivalence_preserving_operadic (hq : SSet.IsLeftTensored q)
    (hq' : SSet.IsLeftTensored q') {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'}
    (hφ : φ ≫ lmAlgebraProj q' = lmAlgebraProj q)
    (hφ' : ∀ e, IsCoCartesianEdge (lmAlgebraProj q) e →
      IsCoCartesianEdge (lmAlgebraProj q') (φ.app _ e)) (K : Set SSet.{u}) :
    ∃ R : ((operadicLinearFunctors q q' φ ⊓ fullSubcomplex ((ihom M).obj N)
        {x | ∃ h : IsOperadicLinearFunctor q q' φ ((homVertexEquiv M N).symm x), ∀ S ∈ K,
          ∀ (d : S ⟶ lmModuleFiber q) (c : (SSet.coconeSpace d) _⦋0⦌),
            SSet.IsColimitCocone c → SSet.MapsToColimit h.onModules c} :
        ((ihom M).obj N).Subcomplex) : SSet.{u}) ⟶
      FurtherTheory.linearFunctorsPreserving (operadicMonoidal q')
        (operadicTensored q ≫ operadicMonoidalMap φ hφ) (operadicTensored q') K,
      IsEquivalence R :=
  exists_isEquivalence_linearFunctorsPreserving hq hq' hφ hφ' K

end Operad

end InfinityCat.LinearFunctorsSanity
