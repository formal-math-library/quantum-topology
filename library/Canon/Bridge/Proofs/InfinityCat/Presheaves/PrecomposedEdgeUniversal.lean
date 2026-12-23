import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.MappingUnit
import Canon.Bridge.Proofs.InfinityCat.Presheaves.InitialUniversal
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.Quasicategory.MapSpace
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# Universal arrows into a coherent nerve given by one morphism

Let `G : X ⟶ N C` be a map into the coherent nerve of a simplicial category whose mapping objects
are Kan complexes, and let `ξ : W ⟶ m` be a morphism to the value of `G` at `x`.  Suppose that
for each object `y` a space `M` weakly equivalent to `Map(x, y)` is sent by `G` to the constant
family at `n = G y` precomposed at the bottom with a map `e : M ⟶ Hom(m, n)`.  Then the edge of
`ξ` is a universal arrow to `G` as soon as all `e` followed by composition with `ξ` are weak
equivalences.  For `G` the nerve of a simplicial functor this applies with `M` the mapping
object and `e` the functor.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1 and Theorem 2.2.0.1.

## Main results

* `InfinityCat.isUniversalArrow_of_nerveMap`
* `InfinityCat.isUniversalArrow_mapOfEnriched`: the nerve of a simplicial functor.
* `InfinityCat.isUniversalArrow_ofOrderFunctor`: the nerve of a functor on an ordinary category.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet CoherentNerve
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.KanExtensions (isConstantAtZero_const)

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The constant map at a morphism, into the lifted mapping object. -/
def constHom {W m : C} (ξ : W ⟶ m) (L : SSet.{max u v}) : L ⟶ liftedHom W m where
  app d := ↾fun _ => ULift.up (constSimplex ξ d)
  naturality d d' θ := by
    ext x
    exact ULift.ext _ _ (map_constSimplex ξ θ).symm

/-- Composition with a morphism, between lifted mapping objects. -/
abbrev liftedPrecomp {W m : C} (ξ : W ⟶ m) (n : C) : liftedHom m n ⟶ liftedHom W n :=
  SSet.uliftFunctor.{u, v}.map (sPrecomp ξ n)

/-- The edge of the coherent nerve of a morphism: the constant edge at the target, precomposed
at the start. -/
def precomposedEdge {W m : C} (ξ : W ⟶ m) : (SimplicialNerve C) _⦋1⦌ :=
  SSet.yonedaEquiv (BottomAction.nerveMap (constHom ξ (Δ[1] : SSet.{max u v}))
    (isConstantAtZero_const m (𝟙 _)))

/-- The constant family of the edge of a morphism. -/
theorem snd_precomposedEdge {W m : C} (ξ : W ⟶ m) (M : SSet.{max u v}) :
    snd M Δ[1] ≫ SSet.yonedaEquiv.symm (precomposedEdge ξ) =
      BottomAction.nerveMap (constHom ξ (M ⊗ Δ[1]))
        (isConstantAtZero_const m (snd M Δ[1])) := by
  rw [precomposedEdge, Equiv.symm_apply_apply, BottomAction.comp_nerveMap]
  exact BottomAction.nerveMap_congr _ _ _ rfl (SSet.comp_const _ _) (Category.comp_id _)

end CoherentNerve

namespace InfinityCat

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [∀ P Q : C, KanComplex (sHom P Q)]
  {X : SSet.{max u v}} [Quasicategory X] (G : X ⟶ SimplicialNerve C) {x : X _⦋0⦌} {W m : C}

/-- The edge of a morphism to a value of `G` is a universal arrow to `G` if, on spaces weakly
equivalent to the mapping spaces out of `x`, `G` is precomposition at the bottom with maps whose
composites with the morphism are weak equivalences. -/
theorem isUniversalArrow_of_nerveMap (ξ : W ⟶ m)
    (η : SSet.Edge (CoherentNerve.vertexOf W) (G.app _ x)) (hη : η.edge = precomposedEdge ξ)
    (hx : G.app _ x = CoherentNerve.vertexOf m)
    (h : ∀ y : X _⦋0⦌, ∃ (n : C) (_ : G.app _ y = CoherentNerve.vertexOf n)
      (M : SSet.{max u v}) (ν : M ⟶ SSet.mapSpace X x y) (e : M ⟶ liftedHom m n),
      Canon.IsWeakEquivalence ν ∧
        MapSpace.family ν ≫ G = BottomAction.nerveMap (fst M Δ[1] ≫ e)
          (isConstantAtZero_const n (snd M Δ[1])) ∧
        Canon.IsWeakEquivalence (e ≫ liftedPrecomp ξ n)) :
    IsUniversalArrow G η := by
  have : Quasicategory (SimplicialNerve C) := CoherentNerve.quasicategory_simplicialNerve
  intro y
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap η y
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨n, hy, M, ν, e, hν, hνG, hcmp⟩ := h y
  obtain ⟨νD, hνD, hνDw⟩ : ∃ νD : liftedHom W n ⟶
      SSet.mapSpace (SimplicialNerve C) (CoherentNerve.vertexOf W) (G.app _ y),
      MapSpace.family νD = BottomAction.nerveMap (fst (liftedHom W n) Δ[1])
        (isConstantAtZero_const n (snd (liftedHom W n) Δ[1])) ∧
        Canon.IsWeakEquivalence νD := by
    rw [hy]
    exact KanExtensions.exists_mappingUnit W n
  -- the middle face
  let ψ : M ⟶ liftedHom W n := e ≫ liftedPrecomp ξ n
  have hψ : MapSpace.family (ψ ≫ νD) = BottomAction.nerveMap (fst M Δ[1] ≫ ψ)
      (isConstantAtZero_const n (snd M Δ[1])) := by
    rw [MapSpace.family_comp, hνD, BottomAction.comp_nerveMap]
    exact BottomAction.nerveMap_congr _ _ _
      (CartesianMonoidalCategory.whiskerRight_fst _ _) (SSet.comp_const _ _)
      (CartesianMonoidalCategory.whiskerRight_snd _ _)
  -- the triangle: the base collapses the first edge, the mark is the first vertex
  let base : M ⊗ Δ[2] ⟶ SimplicialNerve C :=
    (M ◁ SSet.stdSimplex.map (SimplexCategory.σ 0)) ≫ MapSpace.family ν ≫ G
  let τ : M ⊗ Δ[2] ⟶ Δ[1] := snd M Δ[2] ≫ SSet.stdSimplex.map (SimplexCategory.σ 1)
  have hbase : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => m) ⟨⟩ (fun _ => base) τ := by
    refine ⟨fun _ d z hz => ?_, fun _ _ _ _ => rfl⟩
    have key : ∀ i : Fin 3, (SimplexCategory.σ (1 : Fin 2)).toOrderHom i = 0 →
        (SimplexCategory.σ (0 : Fin 2)).toOrderHom i = 0 := by decide
    refine (KanExtensions.app_of_forall_zero.{v, u} (MapSpace.family ν ≫ G) (z := G.app _ x)
      (by rw [MapSpace.ι₀_family_assoc, SSet.const_comp])
      ((M ◁ SSet.stdSimplex.map (SimplexCategory.σ 0)).app d z) fun a => key _ (hz a)).trans ?_
    rw [hx]
  let σ : M ⊗ Δ[2] ⟶ SimplicialNerve C := BottomAction.nerveMap (constHom ξ _) hbase
  have h₂ : (M ◁ SSet.stdSimplex.δ 2) ≫ σ = snd M Δ[1] ≫ SSet.yonedaEquiv.symm η.edge := by
    have k₁ : ∀ i : Fin 2, (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) = i := by decide
    have k₀ : ∀ i : Fin 2, (SimplexCategory.σ (0 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) = 0 := by decide
    rw [hη, snd_precomposedEdge, BottomAction.comp_nerveMap]
    refine BottomAction.nerveMap_congr _ _ _ rfl ?_ ?_
    · ext d z
      refine (KanExtensions.app_of_forall_zero.{v, u} (MapSpace.family ν ≫ G) (z := G.app _ x)
        (by rw [MapSpace.ι₀_family_assoc, SSet.const_comp])
        ((M ◁ SSet.stdSimplex.map (SimplexCategory.σ 0)).app d
          ((M ◁ SSet.stdSimplex.δ 2).app d z)) fun a => k₀ _).trans ?_
      rw [hx]
      rfl
    · ext d z
      exact stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => k₁ _)))
  have h₀ : (M ◁ SSet.stdSimplex.δ 0) ≫ σ = MapSpace.family ν ≫ G := by
    have k₁ : ∀ i : Fin 2, (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom i) = 1 := by decide
    have k₀ : ∀ i : Fin 2, (SimplexCategory.σ (0 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom i) = i := by decide
    ext d z
    refine (BottomAction.nerveMap_app_of_one (constHom ξ _) hbase
      ((M ◁ SSet.stdSimplex.δ 0).app d z) fun a => k₁ _).trans ?_
    exact congrArg ((MapSpace.family ν ≫ G).app d) (Prod.ext rfl (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => k₀ _)))))
  have h₁ : (M ◁ SSet.stdSimplex.δ 1) ≫ σ = MapSpace.family (ψ ≫ νD) := by
    have k₁ : ∀ i : Fin 2, (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) = i := by decide
    have k₀ : ∀ i : Fin 2, (SimplexCategory.σ (0 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) = i := by decide
    have hb : (M ◁ SSet.stdSimplex.δ 1) ≫ base = BottomAction.nerveMap (fst M Δ[1] ≫ e)
        (isConstantAtZero_const n (snd M Δ[1])) := by
      rw [← hνG]
      ext d z
      exact congrArg ((MapSpace.family ν ≫ G).app d) (Prod.ext rfl (stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => k₀ _)))))
    have hτ : (M ◁ SSet.stdSimplex.δ 1) ≫ τ = snd M Δ[1] := by
      ext d z
      exact stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => k₁ _)))
    have hm : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => m) ⟨⟩
        (fun _ => BottomAction.nerveMap (fst M Δ[1] ≫ e)
          (isConstantAtZero_const n (snd M Δ[1]))) (snd M Δ[1]) := by
      have := hbase.comp (M ◁ SSet.stdSimplex.δ 1)
      rw [← hb, ← hτ]
      exact this
    rw [hψ, BottomAction.comp_nerveMap]
    refine (BottomAction.nerveMap_congr _ _ hm rfl hb hτ).trans ?_
    exact BottomAction.nerveMap_nerveMap _ _ _ _ (fun d z => rfl) hm
  -- the two maps to the mapping space are homotopic
  have key : MapSpace.cls (ν ≫ φ) = MapSpace.cls (ψ ≫ νD) :=
    (hφ.cls_comp ν).symm.trans ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, h₂, h₀, h₁⟩)
  obtain ⟨H⟩ := (MapSpace.nonempty_homotopy_iff _ _).2 key.symm
  have hφw : HigherCat.IsWeakEquivalence φ :=
    ((HigherCat.Bridge.isWeakEquivalence_iff ν).1 hν).of_comp_left
      (((HigherCat.Bridge.isWeakEquivalence_iff _).1 (hcmp.comp hνDw)).of_homotopyClass_eq
        (HigherCat.HomotopyClass.mk_eq_of_homotopy H))
  have : KanComplex (SSet.mapSpace X x y) := SSet.kanComplex_homSpace_of_quasicategory _ _
  have : KanComplex (SSet.mapSpace (SimplicialNerve C) (CoherentNerve.vertexOf W) (G.app _ y)) :=
    SSet.kanComplex_homSpace_of_quasicategory _ _
  exact Export.isHomotopyEquivalence_of_isWeakEquivalence
    ((HigherCat.Bridge.isWeakEquivalence_iff φ).2 hφw)

end InfinityCat

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {L : SSet.{max u v}}

/-- Composition with the leg of a constant family changes nothing. -/
theorem sigma_sComp_leg_const (n : C) {m' : C} (τ : L ⟶ Δ[1]) {d : SimplexCategoryᵒᵖ}
    (x : L.obj d) {a b : ULift.{v} (Fin (d.unop.len + 1))} (ha : thr τ x a = 0)
    (hb : thr τ x b = 1) {d' : SimplexCategoryᵒᵖ} (w : (Chains a b).obj d')
    (q : (sHom m' n).obj d') :
    let h : L ⟶ SimplicialNerve C := SSet.const (vertexOf n)
    (⟨m', (h.app d x).obj ⟨b⟩, sComp q (((isConstantAtZero_const n τ).isBottomed x).leg ha hb w
      ⟨⟩)⟩ : Σ P Q : C, (sHom P Q).obj d') = ⟨m', n, q⟩ := by
  intro h
  have hl : ((isConstantAtZero_const n τ).isBottomed x).leg ha hb w ⟨⟩ = sId n d' :=
    eq_of_heq ((Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (mk_sCast _ _ _ |>.trans
      (vertexOf_sigma n _ _
        (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)))).2)).2)
  exact congrArg (fun z => (⟨m', n, z⟩ : Σ P Q : C, (sHom P Q).obj d'))
    ((congrArg (sComp _) hl).trans (sComp_id _))

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]

/-- A simplicial functor on the lifted mapping objects. -/
abbrev liftedMap (F : EnrichedFunctor SSet.{v} C D) (Z S : C) :
    liftedHom Z S ⟶ liftedHom (F.obj Z) (F.obj S) :=
  SSet.uliftFunctor.{u, v}.map (F.map Z S)

/-- The nerve of a simplicial functor sends a constant family precomposed at the bottom to the
constant family precomposed with the image. -/
theorem nerveMap_comp_mapOfEnriched (F : EnrichedFunctor SSet.{v} C D) {Z S : C} (τ : L ⟶ Δ[1])
    (e : L ⟶ liftedHom Z S) :
    BottomAction.nerveMap e (isConstantAtZero_const S τ) ≫ mapOfEnriched F =
      BottomAction.nerveMap (e ≫ liftedMap F Z S) (isConstantAtZero_const (F.obj S) τ) := by
  refine (BottomAction.nerveMap_eq _ _ _ (fun d x hx => ?_) (fun d x hx => ?_)
    fun d x a b ha hb d' w => ?_).symm
  · change (mapOfEnriched F).app d ((BottomAction.nerveMap e _).app d x) = _
    rw [BottomAction.nerveMap_app_of_zero e _ x hx, NatTrans.naturality_apply,
      eq_vertexOf_obj ((mapOfEnriched F).app _ (vertexOf Z))]
    rfl
  · change _ = (mapOfEnriched F).app d ((BottomAction.nerveMap e _).app d x)
    rw [BottomAction.nerveMap_app_of_one e _ x hx]
    refine Eq.trans ?_ (NatTrans.naturality_apply (mapOfEnriched F)
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf S)).symm
    rw [eq_vertexOf_obj ((mapOfEnriched F).app _ (vertexOf S))]
    rfl
  · let Φ : (Σ P Q : C, (sHom P Q).obj d') → Σ P Q : D, (sHom P Q).obj d' :=
      fun z => ⟨F.obj z.1, F.obj z.2.1, (F.map z.1 z.2.1).app d' z.2.2⟩
    refine (sigma_sComp_leg_const (F.obj S) τ x ha hb w _).trans ?_
    refine (rfl : _ = Φ ⟨Z, S, (BottomAction.ofHom e x).app
      (BottomAction.lastZeros (thr τ x) ha w)⟩).trans (Eq.trans (congrArg Φ ?_) (rfl : Φ ⟨_, _,
      (((BottomAction.nerveMap e (isConstantAtZero_const S τ)).app d x).map ⟨a⟩ ⟨b⟩).app d' w⟩ = _))
    refine (sigma_sComp_leg_const S τ x ha hb w _).symm.trans ?_
    exact ((BottomAction.functor_sigma (BottomAction.ofHom e x)
      ((isConstantAtZero_const S τ).isBottomed x) a b (ha ▸ Fin.zero_le _) w).trans
      ((BottomTransfer.self Z).sigma_bottomApp_zero_one ha hb _ _ _)).symm

end CoherentNerve

namespace InfinityCat

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] [∀ P Q : C, KanComplex (sHom P Q)] [∀ P Q : D, KanComplex (sHom P Q)]

/-- The edge of `ξ : W ⟶ F Z` is a universal arrow to the nerve of the simplicial functor `F` if
`φ ↦ ξ ≫ F φ` is a weak equivalence on mapping objects. -/
theorem isUniversalArrow_mapOfEnriched (F : EnrichedFunctor SSet.{v} C D) {Z : C} {W : D}
    (ξ : W ⟶ F.obj Z)
    (η : SSet.Edge (CoherentNerve.vertexOf W)
      ((mapOfEnriched F).app _ (CoherentNerve.vertexOf Z)))
    (hη : η.edge = precomposedEdge ξ)
    (h : ∀ S : C, Canon.IsWeakEquivalence (liftedMap F Z S ≫ liftedPrecomp ξ (F.obj S))) :
    IsUniversalArrow (mapOfEnriched F) η := by
  have : Quasicategory (SimplicialNerve C) := CoherentNerve.quasicategory_simplicialNerve
  refine isUniversalArrow_of_nerveMap (mapOfEnriched F) ξ η hη
    (CoherentNerve.eq_vertexOf_obj _) fun y => ?_
  obtain ⟨S, rfl⟩ := CoherentNerve.exists_eq_vertexOf y
  obtain ⟨ν, hν, hνw⟩ := KanExtensions.exists_mappingUnit Z S
  refine ⟨F.obj S, CoherentNerve.eq_vertexOf_obj _, _, ν, liftedMap F Z S, hνw, ?_, h S⟩
  rw [hν, nerveMap_comp_mapOfEnriched]

section Category

section Nerve

variable {A : Type u} [Category.{u} A]

/-- The cylinder of the morphisms between two objects of a category, in its nerve. -/
def morphismsCylinder (X Y : A) :
    ((Functor.const SimplexCategoryᵒᵖ).obj (X ⟶ Y) : SSet.{u}) ⊗ Δ[1] ⟶ nerve A where
  app d := ↾fun z => ((SimplexCategory.toCat.map (stdSimplex.objEquiv z.2)).toFunctor ⋙
    ComposableArrows.mk₁ z.1 : ComposableArrows A d.unop.len)
  naturality _ _ _ := rfl

/-- The cylinder of the morphisms starts at the source. -/
theorem ι₀_morphismsCylinder (X Y : A) :
    SSet.ι₀ ≫ morphismsCylinder X Y = SSet.const (ComposableArrows.mk₀ X) := by
  ext d z
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact ((ComposableArrows.mk₁ z).map_id (0 : Fin 2)).trans
    ((ComposableArrows.mk₀ X).map_id (0 : Fin 1)).symm

/-- The cylinder of the morphisms ends at the target. -/
theorem ι₁_morphismsCylinder (X Y : A) :
    SSet.ι₁ ≫ morphismsCylinder X Y = SSet.const (ComposableArrows.mk₀ Y) := by
  ext d z
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact ((ComposableArrows.mk₁ z).map_id (1 : Fin 2)).trans
    ((ComposableArrows.mk₀ Y).map_id (0 : Fin 1)).symm

/-- The morphisms between two objects are the mapping space of the nerve. -/
theorem exists_mapSpace_nerve (X Y : A) :
    ∃ ν : ((Functor.const SimplexCategoryᵒᵖ).obj (X ⟶ Y) : SSet.{u}) ⟶
        SSet.mapSpace (nerve A) (ComposableArrows.mk₀ X) (ComposableArrows.mk₀ Y),
      MapSpace.family ν = morphismsCylinder X Y ∧ Canon.IsWeakEquivalence ν := by
  obtain ⟨ν, hν⟩ := MapSpace.exists_family_eq (morphismsCylinder X Y)
    (ι₀_morphismsCylinder X Y) (ι₁_morphismsCylinder X Y)
  refine ⟨ν, hν, ?_⟩
  let M : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (X ⟶ Y)
  let pt : (X ⟶ Y) → (Δ[0] ⟶ M) := fun h => SSet.yonedaEquiv.symm h
  have hpt : ∀ h : X ⟶ Y, (mapSpace.edge (pt h ≫ ν)).edge = ComposableArrows.mk₁ h := fun h => by
    have h' := congrArg (fun k => (lift (SSet.const (X := Δ[1]) h) (𝟙 Δ[1]) ≫ k).app _
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) hν
    refine Eq.trans ?_ (h'.trans ?_)
    · rfl
    · exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  have key : ∀ d : SimplexCategoryᵒᵖ, Function.Bijective (ν.app d) := by
    rintro ⟨⟨n⟩⟩
    let v : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hz : ∀ h : X ⟶ Y, SSet.yonedaEquiv.symm (ν.app (op ⦋n⦌) h) =
        stdSimplex.isTerminalObj₀.from Δ[n] ≫ pt h ≫ ν := fun h => by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    refine ⟨fun h h' e => ?_, fun z => ?_⟩
    · have e' := congrArg (fun g => (SSet.const v : Δ[0] ⟶ Δ[n]) ≫ g)
        ((hz h).symm.trans ((congrArg SSet.yonedaEquiv.symm e).trans (hz h')))
      have hc : (SSet.const v : Δ[0] ⟶ Δ[n]) ≫ stdSimplex.isTerminalObj₀.from Δ[n] = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have hc' : ∀ k : Δ[0] ⟶ SSet.mapSpace (nerve A) (ComposableArrows.mk₀ X)
          (ComposableArrows.mk₀ Y),
          (SSet.const v : Δ[0] ⟶ Δ[n]) ≫ stdSimplex.isTerminalObj₀.from Δ[n] ≫ k = k := fun k => by
        rw [← Category.assoc, hc, Category.id_comp]
      replace e' := (hc' (pt h ≫ ν)).symm.trans (e'.trans (hc' (pt h' ≫ ν)))
      have e'' := congrArg (fun g => (mapSpace.edge g).edge) e'
      rw [hpt, hpt] at e''
      exact (Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv e'')
    · let g := SSet.yonedaEquiv.symm z
      let e := mapSpace.edge ((SSet.const v : Δ[0] ⟶ Δ[n]) ≫ g)
      obtain ⟨h, hh⟩ : ∃ h : X ⟶ Y, e.edge = ComposableArrows.mk₁ h := by
        obtain ⟨P, Q, f, hf⟩ := ComposableArrows.mk₁_surjective (e.edge : ComposableArrows A 1)
        have hP : P = X := (congrArg (fun F : ComposableArrows A 1 => F.obj 0) hf).symm.trans
          (congrArg (fun F : ComposableArrows A 0 => F.obj 0) e.src_eq)
        have hQ : Q = Y := (congrArg (fun F : ComposableArrows A 1 => F.obj 1) hf).symm.trans
          (congrArg (fun F : ComposableArrows A 0 => F.obj 0) e.tgt_eq)
        subst hP hQ
        exact ⟨f, hf⟩
      refine ⟨h, SSet.yonedaEquiv.symm.injective ((hz h).trans (Eq.trans ?_
        (mapSpace.nerve_eq_from_comp g v).symm))⟩
      exact congrArg (_ ≫ ·) (mapSpace.edge_bijective.1 (SSet.Edge.ext ((hpt h).trans hh.symm)))
  have : IsIso ν := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun d => (isIso_iff_bijective _).2 (key d)
  exact Canon.IsWeakEquivalence.of_isIso ν

end Nerve

variable {A : Type (max u v)} [Category.{max u v} A]

variable (G : nerve A ⟶ SimplicialNerve D) (F : A ⥤ D)

/-- The edge of `ξ : W ⟶ F X` is a universal arrow to the nerve of the functor `F` on an ordinary
category if, for every `Y`, the composites of `ξ` with the images of the morphisms `X ⟶ Y` form
a weak equivalence to the mapping object from `W` to `F Y`. -/
theorem isUniversalArrow_ofOrderFunctor
    (hG : ∀ (d : SimplexCategoryᵒᵖ) (σ : (nerve A).obj d), G.app d σ =
      ofOrderFunctor (down.{v} _ ⋙ (σ : ComposableArrows A d.unop.len) ⋙ F))
    {X : A} {W : D} (ξ : W ⟶ F.obj X)
    (η : SSet.Edge (CoherentNerve.vertexOf W) (G.app _ (ComposableArrows.mk₀ X)))
    (hη : η.edge = precomposedEdge ξ)
    (h : ∀ Y : A, Canon.IsWeakEquivalence (show
        ((Functor.const SimplexCategoryᵒᵖ).obj (X ⟶ Y) : SSet.{max u v}) ⟶
          liftedHom W (F.obj Y) from
      { app := fun d => ↾fun g => ULift.up (constSimplex (ξ ≫ F.map g) d)
        naturality := fun d d' θ => by
          ext g
          exact ULift.ext _ _ (map_constSimplex _ θ).symm })) :
    IsUniversalArrow G η := by
  have hv : ∀ Z : A, G.app (op ⦋0⦌) (ComposableArrows.mk₀ Z) =
      CoherentNerve.vertexOf (F.obj Z) :=
    fun Z => (CoherentNerve.eq_vertexOf_obj _).trans (congrArg CoherentNerve.vertexOf
      ((congrArg (fun T : EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin 1))) D => T.obj ⟨⟨0⟩⟩) (hG (op ⦋0⦌) _)).trans rfl))
  refine isUniversalArrow_of_nerveMap G ξ η hη (hv X) fun y => ?_
  obtain ⟨Y, rfl⟩ := ComposableArrows.mk₀_surjective y
  obtain ⟨ν, hν, hνw⟩ := exists_mapSpace_nerve X Y
  let e : ((Functor.const SimplexCategoryᵒᵖ).obj (X ⟶ Y) : SSet.{max u v}) ⟶
      liftedHom (F.obj X) (F.obj Y) :=
    { app := fun d => ↾fun g => ULift.up (constSimplex (F.map g) d)
      naturality := fun d d' θ => by
        ext g
        exact ULift.ext _ _ (map_constSimplex _ θ).symm }
  refine ⟨F.obj Y, hv Y, _, ν, e, hνw, ?_, ?_⟩
  · refine (BottomAction.nerveMap_eq _ _ _ (fun d x hx => ?_) (fun d x hx => ?_)
      fun d x a b ha hb d' w => ?_).symm
    · refine (KanExtensions.app_of_forall_zero.{v, u} _
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) (MapSpace.ι₀_family ν)).trans
          (SSet.const_comp _ _))) x hx).trans ?_
      rw [hv]
    · refine Eq.trans ?_ (KanExtensions.app_of_forall_one.{v, u} _
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) (MapSpace.ι₁_family ν)).trans
          (SSet.const_comp _ _))) x hx).symm
      rw [hv]
      rfl
    · refine (sigma_sComp_leg_const (F.obj Y) _ x ha hb w _).trans ?_
      rw [hν]
      change _ = (⟨(G.app d ((morphismsCylinder X Y).app d x)).obj ⟨a⟩, _,
        ((G.app d ((morphismsCylinder X Y).app d x)).map ⟨a⟩ ⟨b⟩).app d' w⟩ :
          Σ P Q : D, (sHom P Q).obj d')
      rw [hG]
      have hab : a ≤ b := SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0)
      have hend : ∀ (p q : Fin 2) (_ : p = 0) (_ : q = 1) (r : p ≤ q),
          (⟨F.obj X, F.obj Y, constSimplex (F.map x.1) d'⟩ : Σ P Q : D, (sHom P Q).obj d') =
            ⟨_, _, constSimplex (F.map ((ComposableArrows.mk₁ x.1).map (homOfLE r))) d'⟩ := by
        rintro p q rfl rfl r
        rfl
      exact hend _ _ ha hb ((stdSimplex.objEquiv x.2).toOrderHom.monotone hab)
  · convert h Y using 1
    ext d g
    exact ULift.ext _ _ (sComp_constSimplex ξ (F.map g) d)

end Category

end InfinityCat
