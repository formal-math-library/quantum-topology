import Canon.InfinityCat.PresentableFibration
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley.Sanity
import Canon.AlgebraicTopology.Quasicategory.TangentBundle
import Canon.CategoryTheory.InfinityTwo.Seq
import Canon.InfinityCat.CoCartesian.Sanity
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.PresentableFibrationCriterion
import Canon.Lemmas.SSet.CompactIso
import Canon.Lemmas.SSet.NerveOp

/-!
# Tests for Cartesian and presentable fibrations

Over a point a presentable fibration is a presentable infinity-category, so the identity of the
point is one and the map of the empty simplicial set is none.  The inclusion of the last vertex
of the interval is not a Cartesian fibration, the opposite of a Cartesian fibration is
coCartesian, and two orders over the interval show that neither kind of transport follows from
the other and presentable fibres.  The projection of a product of complete lattices is a
presentable fibration, associated functors preserve small colimits, and a presentable fibration
is one in the sense of `SSet.IsPresentableFibration`, and the Cartesian fibrations agree with
`SSet.IsCartesianFibration`.
-/

namespace InfinityCat.PresentableFibrationSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat.PresentableCategorySanity

variable {X S : SSet.{u}}

/-- Every edge is Cartesian for the identity. -/
theorem isCartesianEdge_id (e : X _⦋1⦌) : SSet.IsCartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => CommSq.HasLift.mk' ⟨τ, sq.w.symm.trans (Category.comp_id _), Category.comp_id _⟩

/-- The Cartesian fibrations are those of `SSet.IsCartesianFibration`, whose Cartesian edges are
given by filling horns at the last vertex. -/
theorem isCartesianFibration_iff_sset {p : X ⟶ S} :
    IsCartesianFibration p ↔ SSet.IsCartesianFibration p :=
  and_congr_right fun _ => forall₃_congr fun _ _ _ => exists_congr fun e =>
    and_congr_right fun _ => and_congr_right fun _ =>
      (isCartesianEdge_iff_isCoCartesianEdge_op e).symm

/-- The identity is a Cartesian fibration. -/
theorem isCartesianFibration_id : IsCartesianFibration (𝟙 X) :=
  ⟨⟨MorphismProperty.id_mem _ _⟩, fun _ f hf => ⟨f, hf, rfl, (isCartesianEdge_iff_isCoCartesianEdge_op f).1 (isCartesianEdge_id f)⟩⟩

/-- A composition of Cartesian fibrations is a Cartesian fibration. -/
theorem isCartesianFibration_comp {T : SSet.{u}} {p : X ⟶ S} {q : S ⟶ T}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) :
    IsCartesianFibration (p ≫ q) := by
  refine ⟨⟨MorphismProperty.comp_mem _ _ _ hp.1.mem hq.1.mem⟩, fun y f hf => ?_⟩
  obtain ⟨g, hg, rfl, hgc⟩ := hq.2 (p.app _ y) f hf
  obtain ⟨e, he, rfl, hec⟩ := hp.2 y g hg
  refine ⟨e, he, rfl, (isCartesianEdge_iff_isCoCartesianEdge_op e).1 fun n σ τ hσ sq => ?_⟩
  replace hec := (isCartesianEdge_iff_isCoCartesianEdge_op e).2 hec
  replace hgc := (isCartesianEdge_iff_isCoCartesianEdge_op _).2 hgc
  have h₁ := hgc n (σ ≫ p) τ (congrArg (p.app _) hσ) ⟨(Category.assoc _ _ _).trans sq.w⟩
  let sq₁ : CommSq (σ ≫ p) (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι q τ :=
    ⟨(Category.assoc _ _ _).trans sq.w⟩
  have : sq₁.HasLift := h₁
  let sq₂ : CommSq σ (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι p sq₁.lift :=
    ⟨sq₁.fac_left.symm⟩
  have : sq₂.HasLift := hec n σ sq₁.lift hσ sq₂
  exact .mk' ⟨sq₂.lift, sq₂.fac_left,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) sq₂.fac_right).trans sq₁.fac_right)⟩

/-- A base change of a Cartesian fibration is a Cartesian fibration. -/
theorem isCartesianFibration_of_isPullback {X' S' : SSet.{u}} {g' : X' ⟶ X} {q : X' ⟶ S'}
    {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback g' q p g) (hp : IsCartesianFibration p) :
    IsCartesianFibration q := by
  refine ⟨⟨MorphismProperty.of_isPullback sq hp.1.mem⟩, fun y f hf => ?_⟩
  have hy : S.δ 0 (g.app _ f) = p.app _ (g'.app _ y) := by
    rw [← SSet.δ_naturality_apply, hf]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) y).symm
  obtain ⟨e₀, he₀, hpe, hc⟩ := hp.2 _ _ hy
  have w : SSet.yonedaEquiv.symm e₀ ≫ p = SSet.yonedaEquiv.symm f ≫ g := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hpe]
  let e : X' _⦋1⦌ := SSet.yonedaEquiv (sq.lift _ _ w)
  have hg : g'.app _ e = e₀ := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  have hq : q.app _ e = f := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]
  have : Limits.PreservesLimit (Limits.cospan p g) opFunctor.{u} :=
    inferInstanceAs (Limits.PreservesLimit _ opEquivalence.{u}.functor)
  refine ⟨e, ?_, hq, CoCartesianSanity.isCoCartesianEdge_of_isPullback (sq.map opFunctor) _ ?_⟩
  · refine SSet.yonedaEquiv.symm.injective (sq.hom_ext ?_ ?_) <;>
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] <;> congr 1
    · rw [SSet.δ_naturality_apply, hg, he₀]
    · rw [SSet.δ_naturality_apply, hq, hf]
  · rw [← hg] at hc
    exact hc

/-- The opposite of a Cartesian fibration is a coCartesian fibration. -/
theorem isCoCartesianFibration_op {p : X ⟶ S} (h : IsCartesianFibration p) :
    IsCoCartesianFibration (opFunctor.map p) := by
  refine ⟨@SSet.JoyalHorn.innerFibration_op _ _ p h.1, fun x f hf => ?_⟩
  rw [op_δ] at hf
  obtain ⟨e, hy, he, hc⟩ := h.2 (opObjEquiv x) (opObjEquiv f) hf
  refine ⟨opObjEquiv.symm e, ?_, ?_, hc⟩
  · rw [op_δ]; exact hy
  · exact he

/-- Every vertex of the base of a presentable fibration is the image of a vertex. -/
theorem exists_app_eq {p : X ⟶ S} (h : IsPresentableFibration.{w} p) (s : S _⦋0⦌) :
    ∃ x, p.app _ x = s := by
  obtain ⟨_, hs⟩ := h.isPresentable s
  obtain ⟨⟨x, hx⟩⟩ := IsPresentable.nonempty hs
  refine ⟨x, ?_⟩
  obtain ⟨⟨f⟩, hf⟩ := hx
  rw [← hf, Subsingleton.elim f (SimplexCategory.isTerminalZero.from _)]
  rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.isTerminalZero.from _) (𝟙 ⦋0⦌)]
  exact CategoryTheory.Functor.map_id_apply S (Opposite.op ⦋0⦌) s

/-- All of the point lies over its vertex. -/
theorem fibre_id_point (s : (Δ[0] : SSet.{u}) _⦋0⦌) : fibre (𝟙 (Δ[0] : SSet.{u})) s = ⊤ :=
  top_unique fun Δ _ _ => (Subcomplex.mem_ofSimplex_obj_iff s _).2
    ⟨SimplexCategory.isTerminalZero.from Δ.unop, Subsingleton.elim _ _⟩

/-- The identity of the point is a presentable fibration. -/
theorem isPresentableFibration_id_point :
    IsPresentableFibration.{w} (𝟙 (Δ[0] : SSet.{u})) :=
  ⟨isCartesianFibration_id,
    ⟨⟨MorphismProperty.id_mem _ _⟩,
      fun _ f hf => ⟨f, hf, rfl, fun _ σ τ w _ => ⟨τ, w.symm.trans (Category.comp_id σ),
        Category.comp_id τ⟩⟩⟩,
    fun s => by
      let i : (fibre (𝟙 (Δ[0] : SSet.{u})) s : SSet.{u}) ≅ Δ[0] :=
        eqToIso (congrArg Subfunctor.toFunctor (fibre_id_point s)) ≪≫ Subcomplex.topIso _
      have := quasicategory_of_iso i.symm
      refine ⟨this, isPresentable_of_contractible ?_⟩
      have h : IsIso (toUnit (fibre (𝟙 (Δ[0] : SSet.{u})) s : SSet.{u})) := by
        rw [toUnit_unique (toUnit _) (i.hom ≫ toUnit _)]
        have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
          Limits.isIso_of_isTerminal stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
        infer_instance
      exact MorphismProperty.rlp_of_isIso _ _⟩

/-- The inclusion of the empty subcomplex of the point is no presentable fibration: the fibre
has no object. -/
theorem not_isPresentableFibration_empty :
    ¬ IsPresentableFibration.{w} (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := fun h =>
  (exists_app_eq h (stdSimplex.obj₀Equiv.symm 0)).elim fun x _ => x.2.elim

/-- The last vertex of the interval is no Cartesian fibration: the edge into it has no lift. -/
theorem not_isCartesianFibration_last_vertex :
    ¬ IsCartesianFibration (nerveMap (OrderHom.toFunctor
      ⟨fun _ : Fin 1 => (1 : Fin 2), fun _ _ _ => le_rfl⟩)) := fun h => by
  obtain ⟨e, -, he, -⟩ := h.2 (ComposableArrows.mk₀ (0 : Fin 1))
    (ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)))
    (ComposableArrows.ext₀ rfl)
  exact one_ne_zero (congrArg (fun z : ComposableArrows (Fin 2) 1 => z.obj 0) he :
    (1 : Fin 2) = 0)

/-- Two chains of two elements over the interval, the lower one mapping only to the top of the
upper one, are no presentable fibration: nothing maps to the bottom of the upper one. -/
theorem not_isPresentableFibration_noCartesianLift :
    ¬ IsPresentableFibration.{0} (nerveMap (OrderHom.toFunctor
      ⟨fun x : {x : Fin 2 × Fin 3 // x.2.val ≠ x.1.val} => x.1.1,
      fun a b (h : a.1 ≤ b.1) => h.1⟩)) := fun h => by
  let y : {x : Fin 2 × Fin 3 // x.2.val ≠ x.1.val} := ⟨(1, 0), by decide⟩
  obtain ⟨e, he₀, he, -⟩ := h.isCartesianFibration.2 (ComposableArrows.mk₀ y)
    (ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)))
    (ComposableArrows.ext₀ rfl)
  have h₀ : (e.obj 0).1.1 = 0 := congrArg (fun z : ComposableArrows (Fin 2) 1 => z.obj 0) he
  have h₁ : e.obj 1 = y := congrArg
    (fun z : ComposableArrows {x : Fin 2 × Fin 3 // x.2.val ≠ x.1.val} 0 => z.obj 0) he₀
  have hle : e.obj 0 ≤ e.obj 1 := leOfHom (e.map' 0 1)
  have key : ∀ a : {x : Fin 2 × Fin 3 // x.2.val ≠ x.1.val}, a.1.1 = 0 → ¬ a ≤ y := by decide
  exact key _ h₀ (h₁ ▸ hle)

/-- Two chains of two elements over the interval, only the bottom of the lower one mapping to
the upper one, are no presentable fibration: nothing leaves the top of the lower one. -/
theorem not_isPresentableFibration_noCoCartesianLift :
    ¬ IsPresentableFibration.{0} (nerveMap (OrderHom.toFunctor
      ⟨fun x : {x : Fin 2 × Fin 3 // x.2.val ≠ x.1.val + 1} => x.1.1,
      fun a b (h : a.1 ≤ b.1) => h.1⟩)) := fun h => by
  let y : {x : Fin 2 × Fin 3 // x.2.val ≠ x.1.val + 1} := ⟨(0, 2), by decide⟩
  obtain ⟨e, he₀, he, -⟩ := h.isCoCartesianFibration.2 (ComposableArrows.mk₀ y)
    (ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)))
    (ComposableArrows.ext₀ rfl)
  have h₁ : (e.obj 1).1.1 = 1 := congrArg (fun z : ComposableArrows (Fin 2) 1 => z.obj 1) he
  have h₀ : e.obj 0 = y := congrArg
    (fun z : ComposableArrows {x : Fin 2 × Fin 3 // x.2.val ≠ x.1.val + 1} 0 => z.obj 0) he₀
  have hle : e.obj 0 ≤ e.obj 1 := leOfHom (e.map' 0 1)
  have key : ∀ a : {x : Fin 2 × Fin 3 // x.2.val ≠ x.1.val + 1}, a.1.1 = 1 → ¬ y ≤ a := by decide
  exact key _ h₁ (h₀ ▸ hle)


section Lattices

attribute [local instance 2000] Preorder.smallCategory

/-- An isomorphism carries presentability along. -/
theorem isPresentable_of_iso {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (e : X ≅ Y)
    (h : IsPresentable.{w} X) : IsPresentable.{w} Y := by
  obtain ⟨hc, hl, κ, T, hκ, hT⟩ := h
  obtain ⟨T', hT'⟩ := exists_generators_of_iso e ⟨T, hT⟩
  exact ⟨exists_isColimitCocone_of_iso e hc, exists_small_isWeakEquivalence_homSpace_of_iso e hl,
    κ, T', hκ, hT'⟩

/-- The projection of a product of complete lattices to the first is a presentable fibration. -/
theorem isPresentableFibration_lattice (P L : Type) [CompleteLattice P] [CompleteLattice L] :
    IsPresentableFibration.{1}
      (nerveMap (OrderHom.toFunctor (⟨Prod.fst, monotone_fst⟩ : P × L →o P))) := by
  refine isPresentableFibration_of_isCoCartesianFibration_op ?_ ?_ fun s => ?_
  · exact (CoCartesianSanity.isCoCartesianFibration_nerveMap_monotone_iff _ _).2 fun x p h =>
      ⟨(p, x.2), ⟨h, le_rfl⟩, rfl, fun z hz hp => ⟨hp, hz.2⟩⟩
  · refine IsCoCartesianFibration.of_isPullback (t := (nerveOpIso (P × L)).hom)
      (g := (nerveOpIso P).hom)
      (IsPullback.of_horiz_isIso
        ⟨(opFunctor_map_nerveMap_comp_nerveOpIso_hom (monotone_fst (α := P) (β := L))).symm⟩) ?_
    exact (CoCartesianSanity.isCoCartesianFibration_nerveMap_monotone_iff _ _).2 fun x p h =>
      ⟨OrderDual.toDual (OrderDual.ofDual p, (OrderDual.ofDual x).2), ⟨h, le_rfl⟩, rfl,
        fun z hz hp => ⟨hp, hz.2⟩⟩
  · obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective s
    let i : L → P × L := fun l => (s, l)
    have hi : Monotone i := fun _ _ h => ⟨le_rfl, h⟩
    let f := nerveMap (monotone_fst (α := P) (β := L)).functor
    have hmem : Subcomplex.range (nerveMap hi.functor) ≤ fibre f (nerveEquiv.symm s) :=
      range_le_fibre _ _ _ (SSet.nerve_hom_ext_of_vertices fun _ => ComposableArrows.ext₀ rfl)
    let e : nerve L ≅ (fibre f (nerveEquiv.symm s) : SSet.{0}) :=
      { hom := Subcomplex.lift (nerveMap hi.functor) hmem
        inv := (fibre _ _).ι ≫ nerveMap (monotone_snd (α := P) (β := L)).functor
        hom_inv_id := SSet.nerve_hom_ext_of_vertices fun _ => ComposableArrows.ext₀ rfl
        inv_hom_id := by
          refine (cancel_mono (fibre _ _).ι).1
            (SSet.nerve_hom_ext_of_vertices fun k => ComposableArrows.ext₀ ?_)
          exact Prod.ext (congrArg (fun z : (nerve P) _⦋0⦌ => (nerveEquiv z : P))
            ((vertex_mem_fibre_iff _ _ _).1 k.2)).symm rfl }
    have := quasicategory_of_iso e
    exact ⟨this, isPresentable_of_iso e (isPresentable_succ_nerve_of_completeLattice L)⟩

end Lattices

/-- The functors associated to the edges of the base preserve small colimits. -/
theorem preservesSmallColimits_of_isAssociatedFunctor {p : X ⟶ S}
    (h : IsPresentableFibration.{w} p) {s t : S _⦋0⦌} (f : Edge s t)
    (T : (fibre p s : SSet.{u}) ⟶ fibre p t) (hT : IsAssociatedFunctor p f T) :
    SSet.PreservesSmallColimits.{w} T :=
  have := h.isCoCartesianFibration.1
  preservesSmallColimits_associatedFunctor f (h.isPresentable s).1 (h.isPresentable t).1 T hT
    fun y hy => (isCartesianFibration_iff_sset.1 h.isCartesianFibration).2 y f.edge (f.tgt_eq.trans hy.symm)

/-- A presentable fibration is one in the sense of `SSet.IsPresentableFibration`. -/
theorem isPresentableFibration_sset {p : X ⟶ S} (h : IsPresentableFibration.{w} p) :
    SSet.IsPresentableFibration.{w} p := by
  refine ⟨⟨h.isCoCartesianFibration.1, fun f y hy => ?_, fun f x hx => ?_⟩, fun d => ?_⟩
  · obtain ⟨e, he, hpe, hc⟩ :=
      (isCartesianFibration_iff_sset.1 h.isCartesianFibration).2 y f hy.symm
    exact ⟨e, hc, he, hpe⟩
  · obtain ⟨e, he, hpe, hc⟩ := h.isCoCartesianFibration.2 x f hx.symm
    exact ⟨e, (isCocartesianEdge_iff_isCoCartesianEdge _ _).2 hc, he, hpe⟩
  · obtain ⟨hq, hp⟩ := h.isPresentable d
    have e := (AmbiBCSanity.fiberIsoFibre p d).symm
    have := quasicategory_of_iso e
    exact IsPresentable.isPresentable_sset (isPresentable_of_iso e hp)

end InfinityCat.PresentableFibrationSanity
