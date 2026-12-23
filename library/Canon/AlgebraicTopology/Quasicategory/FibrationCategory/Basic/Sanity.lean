import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Basic

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

namespace FibrationCategorySanity

variable {X Y : SSet.{u}}

/-- Agreement (Example 7.5.9, fibrations part): in an ∞-category with a final object and all
pull-backs, the class of all maps is a class of fibrations. -/
theorem isClassOfFibrations_univ [Quasicategory X] {e : X _⦋0⦌} (he : IsHomTerminal X e)
    (hpb : ∀ ⦃x y y' : X _⦋0⦌⦄ (f : Edge x y) (v : Edge y' y), ∃ (x' : X _⦋0⦌) (f' : Edge x' y')
      (u : Edge x' x) (h : Edge x' y) (τ₁ : Edge.CompStruct f' v h) (τ₂ : Edge.CompStruct u f h),
      IsPullbackSquare τ₁ τ₂) :
    IsClassOfFibrations e (Set.univ : Set (X _⦋1⦌)) where
  quasicategory := inferInstance
  isHomTerminal := he
  id_mem _ := trivial
  comp_mem := by intros; trivial
  exists_isPullbackSquare := by intro x y y' f v _ _ _ _; exact hpb f v
  mem_of_isPullbackSquare := by intros; trivial

/-- Non-instance: the empty class is never a class of fibrations (identities are fibrations). -/
theorem not_isClassOfFibrations_empty (e : X _⦋0⦌) :
    ¬ IsClassOfFibrations e (∅ : Set (X _⦋1⦌)) := by
  intro h
  simpa using h.id_mem e

/-- Degenerate case: the final object is fibrant for any class of fibrations. -/
theorem isFibrantVertex_final {e : X _⦋0⦌} {F : Set (X _⦋1⦌)} (h : IsClassOfFibrations e F) :
    IsFibrantVertex F e e :=
  ⟨Edge.id e, h.id_mem e⟩

/-- The vertex `i` of `N(Fin 3)`. -/
abbrev v3 (i : Fin 3) : (nerve (Fin 3)) _⦋0⦌ := nerveEquiv.symm i

/-- The edges of `N(Fin 3)` that are identities or `1 ⟶ 2`. -/
def factorW : Set ((nerve (Fin 3)) _⦋1⦌) :=
  {s | ComposableArrows.left (n := 1) s = ComposableArrows.right (n := 1) s ∨
    (ComposableArrows.left (n := 1) s = 1 ∧ ComposableArrows.right (n := 1) s = 2)}

/-- The edges of `N(Fin 3)` that are identities or `0 ⟶ 1`. -/
def factorF : Set ((nerve (Fin 3)) _⦋1⦌) :=
  {s | ComposableArrows.left (n := 1) s = ComposableArrows.right (n := 1) s ∨
    (ComposableArrows.left (n := 1) s = 0 ∧ ComposableArrows.right (n := 1) s = 1)}

/-- The edges of `N(Fin 3)` that are identities or end at `2`. -/
def intoTwo : Set ((nerve (Fin 3)) _⦋1⦌) :=
  {s | ComposableArrows.left (n := 1) s = ComposableArrows.right (n := 1) s ∨
    ComposableArrows.right (n := 1) s = 2}

/-- Agreement (Example 7.5.9, trivial homotopy theory): an ∞-category with a final object and
all pull-backs, every map being a weak equivalence and a fibration, is a fibration category. -/
theorem isFibrationCategory_univ [Quasicategory X] {e : X _⦋0⦌} (he : IsHomTerminal X e)
    (hpb : ∀ ⦃x y y' : X _⦋0⦌⦄ (f : Edge x y) (v : Edge y' y), ∃ (x' : X _⦋0⦌) (f' : Edge x' y')
      (u : Edge x' x) (h : Edge x' y) (τ₁ : Edge.CompStruct f' v h) (τ₂ : Edge.CompStruct u f h),
      IsPullbackSquare τ₁ τ₂) :
    (FibrationData.mk e Set.univ Set.univ).IsFibrationCategory where
  toIsClassOfFibrations := isClassOfFibrations_univ he hpb
  id_mem_weakEquivalences _ := trivial
  twoOutOfThree := by intros; exact ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  weakEquivalences_of_isPullbackSquare := by intros; trivial
  factorization := by
    intro x y f _
    exact ⟨x, Edge.id x, f, trivial, trivial, ⟨Edge.CompStruct.idComp f⟩⟩

/-- Non-instance (the factorisation is weak equivalence *then* fibration): in `N(Fin 3)` with
final object `2`, `W` = identities and `1 ⟶ 2`, `Fib` = identities and `0 ⟶ 1`, the map
`0 ⟶ 2` is `(1 ⟶ 2) ∘ (0 ⟶ 1)`, a fibration followed by a weak equivalence, but not a weak
equivalence followed by a fibration; so this is not a fibration category. -/
theorem not_isFibrationCategory_of_factorization :
    ¬ (FibrationData.mk (v3 2) factorW factorF).IsFibrationCategory := by
  intro h
  obtain ⟨x', w, p, hw, hp, -⟩ := h.factorization
    (nerve.edgeMk (homOfLE (show (0 : Fin 3) ≤ 2 by decide)))
    ⟨Edge.id _, Or.inl (by rw [nerve.left_edge, nerve.right_edge])⟩
  simp only [factorW, factorF, Set.mem_ofPred_eq] at hw hp
  rw [nerve.left_edge w, nerve.right_edge w] at hw
  rw [nerve.left_edge p, nerve.right_edge p] at hp
  simp only [Equiv.apply_symm_apply] at hw hp
  revert hw hp
  generalize nerveEquiv x' = a
  revert a
  decide

/-- Non-instance (2-out-of-3, not mere closure under composition): in `N(Fin 3)`, the identities
and the maps into `2` are closed under composition, but `1 ⟶ 2` and `0 ⟶ 2` lie in it while
`0 ⟶ 1` does not; so they are not the weak equivalences of a fibration category. -/
theorem not_isFibrationCategory_of_twoOutOfThree (F : Set ((nerve (Fin 3)) _⦋1⦌)) :
    ¬ (FibrationData.mk (v3 2) intoTwo F).IsFibrationCategory := by
  intro h
  have key := (h.twoOutOfThree ((nerve.nonempty_compStruct_iff
    (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
    (homOfLE (show (0 : Fin 3) ≤ 2 by decide))).2 (Subsingleton.elim _ _))).2.2
  simp only [intoTwo, Set.mem_ofPred_eq, nerve.left_edge, nerve.right_edge,
    Equiv.apply_symm_apply] at key
  revert key
  decide

/-- The identity functor of any ∞-category with weak equivalences and fibrations is
left exact. -/
theorem isLeftExact_id {S : FibrationData X} (hS : S.IsFibrationCategory) :
    S.IsLeftExact S (𝟙 X) where
  isHomTerminal_map := hS.isHomTerminal
  map_mem_fibrations := by intro _ _ _ _ _ hp; exact hp
  map_mem_weakEquivalences := by intro _ _ _ _ _ _ hw; exact hw
  isPullbackSquare_map := by intro _ _ _ _ _ _ _ _ _ _ _ h _ _ _; exact h

/-- Non-instance: no functor out of a fibration category is left exact into data without
fibrations (the identity of the final object, a fibration between fibrant objects, must go to
a fibration). -/
theorem not_isLeftExact_of_fibrations_eq_empty {S : FibrationData X}
    (hS : S.IsFibrationCategory) {T : FibrationData Y} (hT : T.fibrations = ∅) (F : X ⟶ Y) :
    ¬ S.IsLeftExact T F := by
  intro h
  have hf := isFibrantVertex_final hS.toIsClassOfFibrations
  have key := h.map_mem_fibrations (Edge.id S.final) hf hf (hS.id_mem _)
  rw [hT] at key
  exact key

/-- Test (dual): the identity functor of any ∞-category with weak equivalences and
cofibrations is right exact. -/
theorem isRightExact_id {S : FibrationData X.op} (hS : S.IsFibrationCategory) :
    FibrationData.IsRightExact S S (𝟙 X) := by
  unfold FibrationData.IsRightExact
  rw [CategoryTheory.Functor.map_id]
  exact isLeftExact_id hS

/-- Non-instance (dual): no functor out of a cofibration category is right exact into data
without cofibrations. -/
theorem not_isRightExact_of_fibrations_eq_empty {S : FibrationData X.op}
    (hS : S.IsFibrationCategory) {T : FibrationData Y.op} (hT : T.fibrations = ∅) (F : X ⟶ Y) :
    ¬ FibrationData.IsRightExact S T F :=
  not_isLeftExact_of_fibrations_eq_empty hS hT (opFunctor.map F)

/-- The vertex `i` of `N(Fin 2)`. -/
abbrev v2 (i : Fin 2) : (nerve (Fin 2)) _⦋0⦌ := nerveEquiv.symm i

/-- The edges of `N(Fin 2)` that are identities. -/
def idEdges2 : Set ((nerve (Fin 2)) _⦋1⦌) :=
  {s | ComposableArrows.left (n := 1) s = ComposableArrows.right (n := 1) s}

/-- Characterisation (fullness): in `N(Fin 2)` with final object `1` and only identities as
fibrations, `0` is not fibrant, so the edge `0 ⟶ 1` is not in `C^f` although its target is. -/
theorem edge_not_mem_fibrantSubcomplex (W : Set ((nerve (Fin 2)) _⦋1⦌)) :
    (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge ∉
      (FibrationData.mk (v2 1) W idEdges2).fibrantSubcomplex.obj (op ⦋1⦌) := by
  intro h
  have h0 := (show ∀ i : ⦋0⦌ ⟶ ⦋1⦌, _ from h) (SimplexCategory.δ 1)
  change FibrationData.IsFibrant _ ((nerve (Fin 2)).δ 1 _) at h0
  rw [(nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).src_eq] at h0
  obtain ⟨t, ht⟩ := h0
  simp only [idEdges2, Set.mem_ofPred_eq] at ht
  rw [nerve.left_edge t, nerve.right_edge t] at ht
  simp only [Equiv.apply_symm_apply] at ht
  exact absurd ht (by decide)

/-- Characterisation (direction of fibrancy): in `N(Fin 2)` with final object `1` and every map a
fibration, every vertex has a fibration to `1`, so every simplex lies in `C^f`. -/
theorem mem_fibrantSubcomplex_univ (W : Set ((nerve (Fin 2)) _⦋1⦌)) (n : SimplexCategoryᵒᵖ)
    (σ : (nerve (Fin 2)).obj n) :
    σ ∈ (FibrationData.mk (v2 1) W Set.univ).fibrantSubcomplex.obj n :=
  show ∀ i : ⦋0⦌ ⟶ n.unop, _ from fun i =>
    ⟨nerve.homEquiv.symm (homOfLE (by rw [Equiv.apply_symm_apply]; exact Fin.le_last _)),
      trivial⟩

/-- Degenerate case: for a class of fibrations, the final object of `C^f` is fibrant in `C^f`
(its identity is a fibration of `C^f`). -/
theorem fibrantObjects_final_isFibrant {S : FibrationData X}
    (h : IsClassOfFibrations S.final S.fibrations) :
    (S.fibrantObjects (isFibrantVertex_final h)).IsFibrant
      (S.fibrantObjects (isFibrantVertex_final h)).final :=
  ⟨Edge.id _, h.id_mem S.final⟩

/-- Characterisation: the comparison `ī` is determined only up to isomorphism, and any functor
isomorphic to a comparison is one. -/
theorem isFibrantLocalizationComparison_of_iso {S : FibrationData X} [hX : Quasicategory X]
    [hf : Quasicategory S.fibrantSubcomplex.toSSet] {Lf L : QCat.{u}}
    {γf : (⟨S.fibrantSubcomplex.toSSet, hf⟩ : QCat.{u}) ⟶ Lf} {γ : (⟨X, hX⟩ : QCat.{u}) ⟶ L}
    {ι ι' : Lf ⟶ L} (h : S.IsFibrantLocalizationComparison γf γ ι)
    (e : @Iso _ (Bicategory.homCategory Lf L) ι' ι) :
    S.IsFibrantLocalizationComparison γf γ ι' :=
  ⟨h.1, h.2.1, h.2.2.map fun i => Bicategory.whiskerLeftIso γf e ≪≫ i⟩

/-- Degenerate case: the empty class induces the empty class on `X/x`. -/
theorem sliceEdges_empty (x : X _⦋0⦌) : sliceEdges x (∅ : Set (X _⦋1⦌)) = ∅ :=
  Set.ext fun _ => Iff.rfl

/-- Degenerate case: the class of all edges induces the class of all edges on `X/x`. -/
theorem sliceEdges_univ (x : X _⦋0⦌) : sliceEdges x (Set.univ : Set (X _⦋1⦌)) = Set.univ :=
  Set.ext fun _ => Iff.rfl

/-- Characterisation: the trivial fibrations of `X/x` are the edges over trivial fibrations. -/
theorem sliceEdges_inter (x : X _⦋0⦌) (W F : Set (X _⦋1⦌)) :
    sliceEdges x (W ∩ F) = sliceEdges x W ∩ sliceEdges x F :=
  Set.ext fun _ => Iff.rfl

section SliceFace

open MonoidalCategory
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion)

set_option quotPrecheck false in
/-- `X` trivially augmented, as a presheaf on `Δ₊`. -/
local notation "⟪" X "⟫" => equivAugmentedSimplicialObject.inverse.obj
  ((SimplicialObject.trivAugmentation _).obj X)

/-- The map of `Δ₊` to its terminal object `⦋0⦌`. -/
def augToZero (a : AugmentedSimplexCategory) : a ⟶ WithInitial.of ⦋0⦌ :=
  match a with
  | WithInitial.star => WithInitial.starInitial.to _
  | WithInitial.of n => (SimplexCategory.const n ⦋0⦌ 0 : n ⟶ ⦋0⦌)

/-- `⦋0⦌` is terminal in `Δ₊`. -/
theorem augToZero_unique {a : AugmentedSimplexCategory} (f : a ⟶ WithInitial.of ⦋0⦌) :
    f = augToZero a := by
  rcases a with n | _
  · change n ⟶ ⦋0⦌ at f
    exact SimplexCategory.eq_const_to_zero f
  · exact WithInitial.starInitial.hom_ext _ _

/-- The presheaf `Hom(−, ⦋0⦌ ⊗ ⦋0⦌) = Hom(−, ⦋1⦌)` on `Δ₊`. -/
abbrev sideTarget : AugmentedSimplexCategoryᵒᵖ ⥤ Type u :=
  yoneda.obj (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋0⦌) ⋙ CategoryTheory.uliftFunctor.{u, 0}

/-- The side map `P ⋆ Q ⟶ Hom(−, ⦋1⦌)` of the join of presheaves on `Δ₊`, sending
`P_a × Q_b` to `a ⊕ b ⟶ ⦋0⦌ ⊕ ⦋0⦌` (`0` on `a`, `1` on `b`), from the Kan extension. -/
noncomputable def sideMap (P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u) :
    Augmented.presheafJoin.obj (P, Q) ⟶ sideTarget.{u} :=
  Functor.descOfIsLeftKanExtension _ ((Functor.lanUnit (tensor AugmentedSimplexCategoryᵒᵖ)).app
    ((MonoidalCategory.externalProductBifunctor _ _ _).obj (P, Q))) _
    { app j := ↾fun _ ↦ ULift.up (augToZero j.1.unop ⊗ₘ augToZero j.2.unop)
      naturality j j' g := by
        ext p
        apply ULift.ext
        change augToZero j'.1.unop ⊗ₘ augToZero j'.2.unop =
          (g.1.unop ⊗ₘ g.2.unop) ≫ (augToZero j.1.unop ⊗ₘ augToZero j.2.unop)
        rw [tensorHom_comp_tensorHom]
        congr 1 <;> exact (augToZero_unique _).symm }

/-- The side map on the structure maps of the join. -/
theorem sideMap_ι (P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u)
    (a b : AugmentedSimplexCategoryᵒᵖ) (x : P.obj a) (y : Q.obj b) :
    (sideMap P Q).app (a ⊗ b) (Augmented.presheafJoinι P Q a b (x, y)) =
      ULift.up (augToZero a.unop ⊗ₘ augToZero b.unop) :=
  ConcreteCategory.congr_hom (Functor.descOfIsLeftKanExtension_fac_app _
    ((Functor.lanUnit (tensor AugmentedSimplexCategoryᵒᵖ)).app
      ((MonoidalCategory.externalProductBifunctor _ _ _).obj (P, Q))) _ _ (a, b))
        ((x, y) : P.obj a × Q.obj b)

/-- The side map `A ⋆ B ⟶ Δ¹` of simplicial sets (`A` to `0`, `B` to `1`). -/
noncomputable def joinSide (A B : SSet.{u}) : join.obj (A, B) ⟶ Δ[1] where
  app n := ↾fun t ↦ stdSimplex.objEquiv.symm
    (((sideMap ⟪A⟫ ⟪B⟫).app (op (WithInitial.of n.unop)) t).down : n.unop ⟶ ⦋1⦌)
  naturality n m θ := by
    ext t
    exact congrArg stdSimplex.objEquiv.symm (congrArg ULift.down
      (NatTrans.naturality_apply (sideMap ⟪A⟫ ⟪B⟫) (inclusion.map θ.unop).op t))

/-- The edge `0 ⟶ 1` of `N(Fin 2)` as a map `Δ¹ ⟶ N(Fin 2)`. -/
noncomputable abbrev edge01 : Δ[1] ⟶ nerve (Fin 2) :=
  yonedaEquiv.symm (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge

/-- The map `Δ¹ ⋆ Δ⁰ ⟶ Δ¹ ⟶ N(Fin 2)` (the 2-simplex `0 ≤ 0 ≤ 1`) sends the cone point
to `1`. -/
theorem coneVertex_sliceEdge01 :
    yonedaEquiv ((joinInr Δ[0]).app Δ[1] ≫ joinSide Δ[1] Δ[0] ≫ edge01) = v2 1 := by
  change edge01.app _ ((joinSide Δ[1] Δ[0]).app _
    (((joinInr Δ[0]).app Δ[1]).app _ (yonedaEquiv (𝟙 Δ[0])))) = _
  have h1 : (((joinInr Δ[0]).app Δ[1]).app _ (yonedaEquiv (𝟙 Δ[0]))) =
    Augmented.presheafJoinι ⟪Δ[1]⟫ ⟪Δ[0]⟫ (op WithInitial.star) (op (WithInitial.of ⦋0⦌))
      (Limits.Types.terminalIso.inv PUnit.unit, yonedaEquiv (𝟙 Δ[0])) := rfl
  rw [h1]
  have h2 := sideMap_ι ⟪Δ[1]⟫ ⟪Δ[0]⟫ (op WithInitial.star) (op (WithInitial.of ⦋0⦌))
    (Limits.Types.terminalIso.inv PUnit.unit) (yonedaEquiv (𝟙 Δ[0]))
  change edge01.app _ (stdSimplex.objEquiv.symm (((sideMap ⟪Δ[1]⟫ ⟪Δ[0]⟫).app
    (op WithInitial.star ⊗ op (WithInitial.of ⦋0⦌)) _).down : ⦋0⦌ ⟶ ⦋1⦌)) = _
  rw [h2]
  refine (Equiv.eq_symm_apply _).mpr ?_
  rfl

/-- The edge of the slice `N(Fin 2)/1` given by the 2-simplex `0 ≤ 0 ≤ 1` of `N(Fin 2)`
(`Δ¹ ⋆ Δ⁰ ⟶ Δ¹ ⟶ N(Fin 2)`, `Δ¹` to `0` and the cone point to `1`): its face `{0, 1}` is the
identity of `0`, its cone leg `{0, 2}` the edge `0 ⟶ 1`. -/
noncomputable def sliceEdge01 :
    (slice (yonedaEquiv.symm (v2 1) : Δ[0] ⟶ nerve (Fin 2))) _⦋1⦌ :=
  ⟨joinSide Δ[1] Δ[0] ≫ edge01,
    yonedaEquiv.injective (coneVertex_sliceEdge01.trans (Equiv.apply_symm_apply _ _).symm)⟩

/-- The joining edge `0 ⋆ pt` of `Δ¹ ⋆ Δ⁰`, i.e. the cone leg `{0, 2}`. -/
noncomputable def coneLeg : (join.obj (Δ[1], Δ[0])) _⦋1⦌ :=
  Augmented.presheafJoinι ⟪Δ[1]⟫ ⟪Δ[0]⟫ (op (WithInitial.of ⦋0⦌)) (op (WithInitial.of ⦋0⦌))
    (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0), yonedaEquiv (𝟙 Δ[0]))

/-- Characterisation (the projection takes the face `{0, 1}`): in `N(Fin 2)` over `x = 1`, the
slice edge given by the 2-simplex `0 ≤ 0 ≤ 1` lies in the class induced by the identities, while
its cone leg `{0, 2}` (the edge `0 ⟶ 1`) is not an identity. -/
theorem sliceEdge01_mem_sliceEdges :
    sliceEdge01 ∈ sliceEdges (v2 1) idEdges2 ∧ sliceEdge01.1.app _ coneLeg ∉ idEdges2 := by
  refine ⟨?_, ?_⟩
  · change ComposableArrows.left (n := 1) (edge01.app _ ((joinSide Δ[1] Δ[0]).app _
      (((joinInl Δ[1]).app Δ[0]).app _ (yonedaEquiv (𝟙 Δ[1]))))) =
        ComposableArrows.right (n := 1) (edge01.app _ ((joinSide Δ[1] Δ[0]).app _
      (((joinInl Δ[1]).app Δ[0]).app _ (yonedaEquiv (𝟙 Δ[1])))))
    have h1 : (((joinInl Δ[1]).app Δ[0]).app _ (yonedaEquiv (𝟙 Δ[1]))) =
      Augmented.presheafJoinι ⟪Δ[1]⟫ ⟪Δ[0]⟫ (op (WithInitial.of ⦋1⦌)) (op WithInitial.star)
        (yonedaEquiv (𝟙 Δ[1]), Limits.Types.terminalIso.inv PUnit.unit) := rfl
    rw [h1]
    have h2 := sideMap_ι ⟪Δ[1]⟫ ⟪Δ[0]⟫ (op (WithInitial.of ⦋1⦌)) (op WithInitial.star)
      (yonedaEquiv (𝟙 Δ[1])) (Limits.Types.terminalIso.inv PUnit.unit)
    change ComposableArrows.left (n := 1) (edge01.app _ (stdSimplex.objEquiv.symm
      (((sideMap ⟪Δ[1]⟫ ⟪Δ[0]⟫).app (op (WithInitial.of ⦋1⦌) ⊗ op WithInitial.star) _).down :
        ⦋1⦌ ⟶ ⦋1⦌))) = ComposableArrows.right (n := 1) (edge01.app _ (stdSimplex.objEquiv.symm
      (((sideMap ⟪Δ[1]⟫ ⟪Δ[0]⟫).app (op (WithInitial.of ⦋1⦌) ⊗ op WithInitial.star) _).down :
        ⦋1⦌ ⟶ ⦋1⦌)))
    rw [h2]
    rfl
  · have h2 := sideMap_ι ⟪Δ[1]⟫ ⟪Δ[0]⟫ (op (WithInitial.of ⦋0⦌)) (op (WithInitial.of ⦋0⦌))
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) (yonedaEquiv (𝟙 Δ[0]))
    change ComposableArrows.left (n := 1) (edge01.app _ (stdSimplex.objEquiv.symm
      (((sideMap ⟪Δ[1]⟫ ⟪Δ[0]⟫).app (op (WithInitial.of ⦋0⦌) ⊗ op (WithInitial.of ⦋0⦌))
        coneLeg).down : ⦋1⦌ ⟶ ⦋1⦌))) ≠ ComposableArrows.right (n := 1) (edge01.app _
      (stdSimplex.objEquiv.symm (((sideMap ⟪Δ[1]⟫ ⟪Δ[0]⟫).app (op (WithInitial.of ⦋0⦌) ⊗
        op (WithInitial.of ⦋0⦌)) coneLeg).down : ⦋1⦌ ⟶ ⦋1⦌)))
    rw [coneLeg, h2]
    exact fun h => absurd (h : (0 : Fin 2) = 1) (by decide)

end SliceFace

/-- A slice edge constant at `x` (factoring through `Δ⁰ ⟶ X`) projects to `id_x`. -/
theorem sliceEdge_proj_const (x : X _⦋0⦌) (k : join.obj (Δ[1], Δ[0]) ⟶ Δ[0]) :
    yonedaEquiv ((joinInl Δ[1]).app Δ[0] ≫ k ≫ yonedaEquiv.symm x) = (Edge.id x).edge := by
  have hk : ((joinInl Δ[1]).app Δ[0] ≫ k : Δ[1] ⟶ Δ[0]) =
      SSet.stdSimplex.map (SimplexCategory.σ 0) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine (congrArg yonedaEquiv ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ yonedaEquiv.symm x) hk))).trans ?_
  rw [yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
  rfl

/-- The same, for a map given up to a factorisation through `Δ⁰ ⟶ X`. -/
theorem sliceEdge_proj_const' (x : X _⦋0⦌) (m : join.obj (Δ[1], Δ[0]) ⟶ X)
    (k : join.obj (Δ[1], Δ[0]) ⟶ Δ[0]) (hm : m = k ≫ yonedaEquiv.symm x) :
    yonedaEquiv ((joinInl Δ[1]).app Δ[0] ≫ m) = (Edge.id x).edge :=
  hm ▸ sliceEdge_proj_const x k

/-- Characterisation: the final object `1_x` of `X/x` lies over `x` (its restriction to the first
factor `Δ⁰ ⟶ Δ⁰ ⋆ Δ⁰` is `x`). -/
theorem sliceFinal_lies_over (x : X _⦋0⦌) :
    yonedaEquiv ((joinInl Δ[0]).app Δ[0] ≫ ((sliceFinal x).1 : join.obj (Δ[0], Δ[0]) ⟶ X)) =
      x :=
  (congrArg yonedaEquiv ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ yonedaEquiv.symm x) (SSet.stdSimplex.isTerminalObj₀.hom_ext
      ((joinInl Δ[0]).app Δ[0] ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]))).trans
        (Category.id_comp _)))).trans (Equiv.apply_symm_apply _ _)

/-- Degenerate case: for a class of fibrations `Fib`, the final object `1_x` of the slice is
fibrant for `sliceData S x` (its identity lies over `id_x ∈ Fib`); in particular whenever `x` is
fibrant, as in 7.6.12. -/
theorem sliceData_isFibrant_final {S : FibrationData X}
    (h : IsClassOfFibrations S.final S.fibrations) (x : X _⦋0⦌) :
    (sliceData S x).IsFibrant (sliceData S x).final := by
  refine ⟨Edge.id _, ?_⟩
  have e := sliceEdge_proj_const' x (Edge.id (sliceFinal x)).edge.1
    (join.map ((SSet.stdSimplex.map (SimplexCategory.σ 0), 𝟙 Δ[0]) :
      (Δ[1], Δ[0]) ⟶ (Δ[0], Δ[0])) ≫ SSet.stdSimplex.isTerminalObj₀.from _)
    rfl
  exact (congrArg (· ∈ S.fibrations) e).mpr (h.id_mem x)

end FibrationCategorySanity

end SSet
