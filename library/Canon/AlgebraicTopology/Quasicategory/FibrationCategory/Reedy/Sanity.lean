import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Basic.Sanity
import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Reedy
import Canon.Lemmas.AdditionalLemmas.ReedyPoint.MatchingMap
import Canon.Lemmas.AdditionalLemmas.ReedyPoint.Transport
import Canon.Lemmas.InfinityCat.Limits.PullbackSquareFactor
import Canon.Lemmas.Quasicategory.NerveLimit

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

namespace SSet.FibrationData.ReedySanity

variable {C : SSet.{u}} (S : FibrationData C)

/-- Over the empty category every presheaf is Reedy fibrant. -/
theorem isReedyFibrant_of_isEmpty [C.Quasicategory] {I : Type u} [SmallCategory I] [IsEmpty I]
    (F : nerve Iᵒᵖ ⟶ C) : S.IsReedyFibrant F :=
  fun i ↦ isEmptyElim i

/-- With no fibrations, no presheaf on a nonempty category is Reedy fibrant: the condition bites
at every object, the minimal ones included, and representability at the boundary is required. -/
theorem not_isReedyFibrant_of_fibrations_eq_empty [C.Quasicategory] {I : Type u}
    [SmallCategory I] (hS : S.fibrations = ∅) (i : I) (F : nerve Iᵒᵖ ⟶ C) :
    ¬ S.IsReedyFibrant F := by
  intro h
  obtain ⟨_, hm⟩ := h i
  rw [hS] at hm
  exact hm

/-- When every edge is a fibration, Reedy fibrancy is representability at every boundary. -/
theorem isReedyFibrant_iff_of_fibrations_eq_univ [C.Quasicategory] {I : Type u}
    [SmallCategory I] (hS : S.fibrations = Set.univ) (F : nerve Iᵒᵖ ⟶ C) :
    S.IsReedyFibrant F ↔ ∀ i, IsRepresentableAtBoundary F i := by
  refine ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, ?_⟩⟩
  rw [hS]
  trivial

/-- Orientation of the arrow presheaf `SSet.arrowPresheaf φ` of `φ : F ⟶ G`: the object `(i, 1)`
of `I × [1]` is sent to the vertex `0` of `Δ¹`, so `Φ(i, 1) = F(i)` is the source. -/
theorem isoNerve_inv_arrowIndexFlip_one {I : Type u} [SmallCategory I] (i : I) :
    (stdSimplex.isoNerve.{u} 1).inv.app (op ⦋0⦌) ((nerveMap (arrowIndexFlip I)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (op ((i, ULift.up 1) : I × ULift.{u} (Fin 2))))) =
      stdSimplex.obj₀Equiv.symm 0 := by
  refine stdSimplex.ext _ _ fun j ↦ ?_
  fin_cases j
  rfl

/-- Orientation of the arrow presheaf `SSet.arrowPresheaf φ` of `φ : F ⟶ G`: the object `(i, 0)`
of `I × [1]` is sent to the vertex `1` of `Δ¹`, so `Φ(i, 0) = G(i)` is the target. -/
theorem isoNerve_inv_arrowIndexFlip_zero {I : Type u} [SmallCategory I] (i : I) :
    (stdSimplex.isoNerve.{u} 1).inv.app (op ⦋0⦌) ((nerveMap (arrowIndexFlip I)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (op ((i, ULift.up 0) : I × ULift.{u} (Fin 2))))) =
      stdSimplex.obj₀Equiv.symm 1 := by
  refine stdSimplex.ext _ _ fun j ↦ ?_
  fin_cases j
  rfl

/-- A Reedy fibration has a Reedy fibrant source (Cisinski's standing hypothesis). -/
theorem isReedyFibrant_source_of_isReedyFibration [C.Quasicategory] {I : Type u}
    [SmallCategory I] {φ : ((ihom (nerve Iᵒᵖ)).obj C) _⦋1⦌} (h : S.IsReedyFibration φ) :
    S.IsReedyFibrant (edgeEndpoint φ 0) :=
  h.1

/-- When every edge is a fibration, a Reedy fibration is an edge between Reedy fibrant presheaves
whose relative matching objects `∂F(i) ×_{∂G(i)} G(i)` (the boundary limits of the arrow presheaf
at the objects `(i, 1)`) all exist. -/
theorem isReedyFibration_iff_of_fibrations_eq_univ [C.Quasicategory] {I : Type u}
    [SmallCategory I] (hS : S.fibrations = Set.univ) (φ : ((ihom (nerve Iᵒᵖ)).obj C) _⦋1⦌) :
    S.IsReedyFibration φ ↔ S.IsReedyFibrant (edgeEndpoint φ 0) ∧
      S.IsReedyFibrant (edgeEndpoint φ 1) ∧
        ∀ i : I, IsRepresentableAtBoundary (arrowPresheaf φ) (i, ULift.up 1) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun i ↦ (h.2.2 i).1⟩,
    fun h ↦ ⟨h.1, h.2.1, fun i ↦ ⟨h.2.2 i, ?_⟩⟩⟩
  rw [hS]
  trivial

/-- With no fibrations, there is no Reedy fibration of presheaves on a nonempty category. -/
theorem not_isReedyFibration_of_fibrations_eq_empty [C.Quasicategory] {I : Type u}
    [SmallCategory I] (hS : S.fibrations = ∅) (i : I) (φ : ((ihom (nerve Iᵒᵖ)).obj C) _⦋1⦌) :
    ¬ S.IsReedyFibration φ := fun h ↦
  not_isReedyFibrant_of_fibrations_eq_empty S hS i _ (isReedyFibrant_source_of_isReedyFibration S h)

/-- For a class of fibrations, a fibration `x ⟶ e` to the final object is a fibration between
fibrant objects (`e` is fibrant through its identity). -/
theorem isFibration_of_mem_final (hS : IsClassOfFibrations S.final S.fibrations) {x : C _⦋0⦌}
    (t : Edge x S.final) (ht : t.edge ∈ S.fibrations) : S.IsFibration t :=
  ⟨⟨t, ht⟩, ⟨Edge.id _, hS.id_mem _⟩, ht⟩

/-- For a class of fibrations, the identity of a fibrant object is a fibration. -/
theorem isFibration_id (hS : IsClassOfFibrations S.final S.fibrations) {x : C _⦋0⦌}
    (hx : S.IsFibrant x) : S.IsFibration (Edge.id x) :=
  ⟨hx, hx, hS.id_mem x⟩

/-- An edge out of a non-fibrant object is never a fibration, even if it lies in `Fib`. -/
theorem not_isFibration_of_not_isFibrant_source {x y : C _⦋0⦌} (f : Edge x y)
    (hx : ¬ S.IsFibrant x) : ¬ S.IsFibration f :=
  fun h ↦ hx h.1

/-- Evaluating the image of an edge `c` under `C ≅ Hom(Δ⁰, C)` at the vertex of `Δ⁰` gives `c`. -/
theorem evalAt_toEHomStdSimplexZero (x : (Δ[0] : SSet.{u}) _⦋0⦌) (c : C _⦋1⦌) :
    (evalAt C x).app _ (C.toEHomStdSimplexZero.app _ c) = c := by
  exact Functor.map_id_apply C _ c

/-- Presheaves on `Δ⁰`: an edge of `Hom(Δ⁰, C) ≅ C` is a fibrewise weak equivalence iff it is a
weak equivalence of `C`. -/
theorem mem_fibrewiseWeakEquivalences_stdSimplex_zero (c : C _⦋1⦌) :
    C.toEHomStdSimplexZero.app _ c ∈ S.fibrewiseWeakEquivalences Δ[0] ↔
      c ∈ S.weakEquivalences :=
  ⟨fun h ↦ cast (congrArg (· ∈ S.weakEquivalences) (evalAt_toEHomStdSimplexZero _ c))
      (h (stdSimplex.obj₀Equiv.symm 0)),
    fun h x ↦ cast (congrArg (· ∈ S.weakEquivalences) (evalAt_toEHomStdSimplexZero x c)).symm h⟩

/-- If `X` has no vertices, every edge of `Hom(X, C)` is a fibrewise weak equivalence. -/
theorem mem_fibrewiseWeakEquivalences_of_isEmpty (X : SSet.{u}) [IsEmpty (X _⦋0⦌)]
    (φ : ((ihom X).obj C) _⦋1⦌) : φ ∈ S.fibrewiseWeakEquivalences X :=
  fun x ↦ isEmptyElim x

/-- If `W` contains the identities, the identity edges (degenerate edges) of `Hom(X, C)` are
fibrewise weak equivalences. -/
theorem σ_mem_fibrewiseWeakEquivalences (hW : ∀ c : C _⦋0⦌, C.σ 0 c ∈ S.weakEquivalences)
    (X : SSet.{u}) (v : ((ihom X).obj C) _⦋0⦌) :
    ((ihom X).obj C).σ 0 v ∈ S.fibrewiseWeakEquivalences X := fun x ↦
  Eq.mpr (congrArg (· ∈ S.weakEquivalences) (σ_naturality_apply (evalAt C x) 0 v)) (hW _)

/-- Presheaves on `Δ⁰`: an edge of `Hom(Δ⁰, C) ≅ C` is a fibrewise fibration iff it is a
fibration of `C`. -/
theorem mem_fibrewiseFibrations_stdSimplex_zero (c : C _⦋1⦌) :
    C.toEHomStdSimplexZero.app _ c ∈ S.fibrewiseFibrations Δ[0] ↔ c ∈ S.fibrations :=
  ⟨fun h ↦ cast (congrArg (· ∈ S.fibrations) (evalAt_toEHomStdSimplexZero _ c))
      (h (stdSimplex.obj₀Equiv.symm 0)),
    fun h x ↦ cast (congrArg (· ∈ S.fibrations) (evalAt_toEHomStdSimplexZero x c)).symm h⟩

/-- If `X` has no vertices, every edge of `Hom(X, C)` is a fibrewise fibration. -/
theorem mem_fibrewiseFibrations_of_isEmpty (X : SSet.{u}) [IsEmpty (X _⦋0⦌)]
    (φ : ((ihom X).obj C) _⦋1⦌) : φ ∈ S.fibrewiseFibrations X :=
  fun x ↦ isEmptyElim x

/-- For a class of fibrations, the identity edges of `Hom(X, C)` are fibrewise fibrations. -/
theorem σ_mem_fibrewiseFibrations (hS : IsClassOfFibrations S.final S.fibrations)
    (X : SSet.{u}) (v : ((ihom X).obj C) _⦋0⦌) :
    ((ihom X).obj C).σ 0 v ∈ S.fibrewiseFibrations X := fun x ↦
  Eq.mpr (congrArg (· ∈ S.fibrations) (σ_naturality_apply (evalAt C x) 0 v)) (hS.id_mem _)

/-- The final object of `Hom(N(I)ᵒᵖ, C)` takes the value `e` at every object. -/
theorem evalAt_reedyFibrationData_final [C.Quasicategory] (I : Type u) [SmallCategory I]
    (x : (nerve Iᵒᵖ) _⦋0⦌) : (evalAt C x).app _ (S.reedyFibrationData I).final = S.final := by
  change (evalAt C x).app _ (yonedaEquiv (curry (fst (nerve Iᵒᵖ) Δ[0] ≫ const S.final))) = _
  rw [← yonedaEquiv_comp]
  have : curry (fst (nerve Iᵒᵖ) Δ[0] ≫ const S.final) ≫ evalAt C x = const S.final := by
    rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
      show lift (const x) (curry (fst (nerve Iᵒᵖ) Δ[0] ≫ const S.final)) =
        lift (const x) (𝟙 Δ[0]) ≫ (nerve Iᵒᵖ ◁ curry (fst (nerve Iᵒᵖ) Δ[0] ≫ const S.final)) by
          rw [lift_whiskerLeft, Category.id_comp],
      Category.assoc, whiskerLeft_curry_ihom_ev_app, comp_const, comp_const]
  rw [this, yonedaEquiv_const]

/-- The identity of every presheaf, Reedy fibrant or not, is a fibration of the Reedy structure. -/
theorem id_mem_reedyFibrationData_fibrations [C.Quasicategory] (I : Type u) [SmallCategory I]
    (F : ((ihom (nerve Iᵒᵖ)).obj C) _⦋0⦌) :
    (Edge.id F).edge ∈ (S.reedyFibrationData I).fibrations :=
  Or.inr ⟨F, .id F, Or.inl ⟨.compId _⟩, rfl⟩

/-- Reedy fibrations are fibrations of the Reedy structure. -/
theorem mem_reedyFibrationData_fibrations_of_isReedyFibration [C.Quasicategory] (I : Type u)
    [SmallCategory I] {φ : ((ihom (nerve Iᵒᵖ)).obj C) _⦋1⦌} (h : S.IsReedyFibration φ) :
    φ ∈ (S.reedyFibrationData I).fibrations :=
  Or.inl h

/-- A fibration of the Reedy structure between two different presheaves is a Reedy fibration; in
particular both presheaves are Reedy fibrant. -/
theorem isReedyFibration_of_mem_reedyFibrationData_fibrations [C.Quasicategory] (I : Type u)
    [SmallCategory I] {F G : ((ihom (nerve Iᵒᵖ)).obj C) _⦋0⦌} (f : Edge F G) (hne : F ≠ G)
    (h : f.edge ∈ (S.reedyFibrationData I).fibrations) : S.IsReedyFibration f.edge := by
  refine h.resolve_right ?_
  rintro ⟨H, g, -, hg⟩
  exact hne ((f.src_eq.symm.trans ((congrArg _ hg.symm).trans g.src_eq)).trans
    (g.tgt_eq.symm.trans ((congrArg _ hg).trans f.tgt_eq)))

/-- If `W` contains the identities, so do the weak equivalences of the Reedy structure. -/
theorem σ_mem_reedyFibrationData_weakEquivalences [C.Quasicategory] (I : Type u)
    [SmallCategory I] (hW : ∀ c : C _⦋0⦌, C.σ 0 c ∈ S.weakEquivalences)
    (v : ((ihom (nerve Iᵒᵖ)).obj C) _⦋0⦌) :
    ((ihom (nerve Iᵒᵖ)).obj C).σ 0 v ∈ (S.reedyFibrationData I).weakEquivalences :=
  σ_mem_fibrewiseWeakEquivalences S hW _ v

end SSet.FibrationData.ReedySanity

namespace AdditionalLemmas.ReedyOneObject

open SSet InfinityCat ReedyPoint

variable {I : Type u} [SmallCategory I] [Unique I] [Quiver.IsThin I] {C : SSet.{u}}
  [C.Quasicategory] {S : FibrationData C}

/-- Over one object a presheaf is Reedy fibrant exactly if its value is fibrant. -/
theorem isReedyFibrant_iff (hS : IsClassOfFibrations S.final S.fibrations) (F : nerve Iᵒᵖ ⟶ C) :
    S.IsReedyFibrant F ↔
      S.IsFibrant (F.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (default : I)))) := by
  have hK : IsInitial (nerve (Over.Boundary (default : I))ᵒᵖ) :=
    haveI : IsEmpty (Over.Boundary (default : I))ᵒᵖ := ⟨fun X =>
      not_lt_zero (lt_of_lt_of_eq X.unop.property (objLength_eq_zero (default : I)))⟩
    isInitialNerve _
  have key (h : IsRepresentableAtBoundary F (default : I)) :
      (toBoundaryValue F default h).edge ∈ S.fibrations ↔
        S.IsFibrant (F.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (default : I)))) :=
    mem_iff_isFibrantVertex hS ((isHomTerminal_coneSpace_iff_of_isInitial hK _ _).1 h.choose_spec) _
  constructor
  · intro h
    obtain ⟨h', hm⟩ := h default
    exact (key h').1 hm
  · intro h i
    obtain rfl : i = default := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ := exists_coneApex_eq_of_isInitial hK (restrictOverBoundary F default) S.final
    exact ⟨⟨c, (isHomTerminal_coneSpace_iff_of_isInitial hK _ _).2 (hc ▸ hS.isHomTerminal)⟩,
      (key _).2 h⟩

/-- Over one object the Reedy fibrations are the fibrations between fibrant objects. -/
theorem isReedyFibration_iff (hS : IsClassOfFibrations S.final S.fibrations)
    (φ : ((ihom (nerve Iᵒᵖ)).obj C) _⦋1⦌) {x y : C _⦋0⦌} (f : Edge x y)
    (hf : f.edge =
      (evalAt C (ComposableArrows.mk₀ (op (default : I)) : (nerve Iᵒᵖ) _⦋0⦌)).app _ φ) :
    S.IsReedyFibration φ ↔ S.IsFibration f := by
  have hx := isReedyFibrant_iff hS (edgeEndpoint φ 0)
  have hy := isReedyFibrant_iff hS (edgeEndpoint φ 1)
  have h := edgeEndpoint_eq f hf
  replace hx := hx.trans (iff_of_eq (congrArg S.IsFibrant h.1))
  replace hy := hy.trans (iff_of_eq (congrArg S.IsFibrant h.2))
  refine and_congr hx ⟨fun ⟨ha, hm⟩ => ⟨hy.1 ha, ?_⟩, fun ⟨ha, hm⟩ => ⟨hy.2 ha, fun i => ?_⟩⟩
  · obtain ⟨h', hm⟩ := hm default
    exact (toBoundaryValue_mem_iff hS φ f default hf (hy.1 ha) h').1 hm
  · obtain rfl : i = default := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ := exists_isLimitCone_of_isTerminal (isTerminalBoundary default)
      (restrictOverBoundary (arrowPresheaf φ) (default, ULift.up 1))
    exact ⟨⟨c, hc⟩, (toBoundaryValue_mem_iff hS φ f default hf ha _).2 hm⟩

/-- Over one object the fibrations of the Reedy structure are, at the values of presheaves, the
fibrations between fibrant objects and the edges homotopic to identities. -/
theorem mem_fibrations_iff (hS : IsClassOfFibrations S.final S.fibrations)
    (e : (ihom (nerve Iᵒᵖ)).obj C ≅ C)
    (he : e.hom = evalAt C (ComposableArrows.mk₀ (op (default : I)) : (nerve Iᵒᵖ) _⦋0⦌))
    (φ : ((ihom (nerve Iᵒᵖ)).obj C) _⦋1⦌) :
    φ ∈ (S.reedyFibrationData I).fibrations ↔
      e.hom.app _ φ ∈ (betweenFibrant S).fibrations := by
  refine or_congr ?_ ⟨?_, ?_⟩
  · have hf := isReedyFibration_iff hS φ (Edge.mk (e.hom.app _ φ) rfl rfl)
      (congrArg (fun t : (ihom (nerve Iᵒᵖ)).obj C ⟶ C => t.app _ φ) he)
    refine hf.trans ⟨fun h => ⟨_, _, _, h, rfl⟩, ?_⟩
    rintro ⟨x, y, f, h, hf'⟩
    obtain rfl : x = _ := f.src_eq.symm.trans (congrArg _ hf')
    obtain rfl : y = _ := f.tgt_eq.symm.trans (congrArg _ hf')
    obtain rfl : f = Edge.mk (e.hom.app _ φ) rfl rfl := Edge.ext hf'
    exact h
  · rintro ⟨F, f, hf, rfl⟩
    refine ⟨_, f.map e.hom, ?_, rfl⟩
    rw [← id_map, homotopic_map_iff]
    exact hf
  · rintro ⟨x, f, hf, h⟩
    obtain ⟨F, rfl⟩ : ∃ F, e.hom.app _ F = x := ⟨e.inv.app _ x, Iso.inv_hom_id_app_apply ..⟩
    obtain ⟨f, rfl⟩ := exists_edge_map_eq e f
    rw [← id_map, homotopic_map_iff] at hf
    exact ⟨F, f, hf, injective_app e _ h⟩

/-- **The Reedy structure over one object is a fibration category** when the given one is
(Theorem 7.4.20 for a point), whether all objects are fibrant or not. -/
theorem isFibrationCategory_reedyFibrationData (hS : S.IsFibrationCategory) :
    (S.reedyFibrationData I).IsFibrationCategory := by
  have hK : IsTerminal (nerve Iᵒᵖ) := by
    letI : Unique Iᵒᵖ := ⟨⟨op default⟩, fun x => Opposite.unop_injective (Subsingleton.elim _ _)⟩
    haveI : Quiver.IsThin Iᵒᵖ := fun _ _ =>
      ⟨fun _ _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩
    exact isTerminalNerve _
  let x₀ : (nerve Iᵒᵖ) _⦋0⦌ := ComposableArrows.mk₀ (op (default : I))
  have := isIso_evalAt_of_isTerminal hK C x₀
  refine isFibrationCategory_of_iso (T := betweenFibrant S) (asIso (evalAt C x₀))
    ((evalAt_app_diagramVertex _ _).trans (SSet.const_app_vertex _ _))
    (fun φ => ⟨fun h => h x₀, fun h x => ?_⟩)
    (mem_fibrations_iff hS.toIsClassOfFibrations _ rfl) (isFibrationCategory_betweenFibrant hS)
  obtain rfl : x = x₀ := SSet.yonedaEquiv.symm.injective (hK.hom_ext (SSet.yonedaEquiv.symm x) _)
  exact h

section Arrow

open SSet.FibrationCategorySanity
open SSet.Truncated.HomotopyCategory (homMk homMk_id)

/-- In the nerve of a preorder a vertex with edges to the two middle vertices of a Cartesian square
has an edge to its first vertex. -/
theorem nonempty_edge_of_isPullbackSquare {P : Type} [Preorder P] {x' x y' y w : (nerve P) _⦋0⦌}
    {f' : Edge x' y'} {v : Edge y' y} {u : Edge x' x} {f : Edge x y} {h : Edge x' y}
    {τ₁ : Edge.CompStruct f' v h} {τ₂ : Edge.CompStruct u f h} (hp : IsPullbackSquare τ₁ τ₂)
    (a : Edge w x) (b : Edge w y') : Nonempty (Edge w x') := by
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  have hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) :=
    (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z)
      (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂).2 hp
  have e₁ : ((unitSquareEdge 0 0 0 1).map z).edge = f'.edge := by
    rw [← ((unitSquareTriangle 0 1).map z).d₂, ← τ₁.d₂]
    exact congrArg _ h₁
  have e₂ : ((unitSquareEdge 0 0 1 0).map z).edge = u.edge := by
    rw [← ((unitSquareTriangle 1 0).map z).d₂, ← τ₂.d₂]
    exact congrArg _ h₂
  have hx' := ((unitSquareEdge 0 0 0 1).map z).src_eq.symm.trans ((congrArg _ e₁).trans f'.src_eq)
  have hy' := ((unitSquareEdge 0 0 0 1).map z).tgt_eq.symm.trans ((congrArg _ e₁).trans f'.tgt_eq)
  have hx := ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg _ e₂).trans u.tgt_eq)
  let a' : hoObj w ⟶ hoObj (z.app _ (unitSquareVertex 1 0)) :=
    homMk (a.ofEq rfl hx.symm).toTruncated
  let b' : hoObj w ⟶ hoObj (z.app _ (unitSquareVertex 0 1)) :=
    homMk (b.ofEq rfl hy'.symm).toTruncated
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (a' ≫ homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated)
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (b' ≫ homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated)
  obtain rfl : c = d := nerve.homEquiv.injective (Subsingleton.elim _ _)
  obtain ⟨k, -⟩ := exists_comp_top_eq_and_comp_left_eq hz _ _ (hc.symm.trans hd)
  obtain ⟨k, -⟩ := TwoCells.exists_homMk_eq k
  exact ⟨k.ofEq rfl hx'⟩

/-- An edge of `N({0 ⟶ 1})` is among the identities exactly if its ends agree. -/
theorem edge_mem_idEdges2_iff {x y : (nerve (Fin 2)) _⦋0⦌} (f : Edge x y) :
    f.edge ∈ idEdges2 ↔ x = y := by
  have h₀ := nerve.left_edge f
  have h₁ := nerve.right_edge f
  exact ⟨fun h => nerveEquiv.injective (h₀.symm.trans (h.trans h₁)),
    fun h => h₀.trans ((congrArg nerveEquiv h).trans h₁.symm)⟩

/-- The arrow `0 ⟶ 1` with final object `1`, all maps weak equivalences and only the identities
fibrations: the object `0` is not fibrant. -/
def arrowData : FibrationData (nerve (Fin 2)) := ⟨v2 1, Set.univ, idEdges2⟩

/-- The fibrant objects of the arrow. -/
theorem isFibrant_arrowData_iff (x : (nerve (Fin 2)) _⦋0⦌) : arrowData.IsFibrant x ↔ x = v2 1 :=
  ⟨fun ⟨t, ht⟩ => (edge_mem_idEdges2_iff t).1 ht,
    fun h => h ▸ ⟨.id _, (edge_mem_idEdges2_iff _).2 rfl⟩⟩

/-- The arrow is a fibration category. -/
theorem isFibrationCategory_arrowData : arrowData.IsFibrationCategory where
  quasicategory := inferInstance
  isHomTerminal := (NerveLimit.isHomTerminal_nerve_iff (1 : Fin 2)).2 Fin.le_last
  id_mem x := (edge_mem_idEdges2_iff _).2 rfl
  comp_mem x y z f g h _ hf hg := (edge_mem_idEdges2_iff _).2
    (((edge_mem_idEdges2_iff _).1 hf).trans ((edge_mem_idEdges2_iff _).1 hg))
  exists_isPullbackSquare x y y' f v hf hx hy hy' := by
    obtain rfl := (isFibrant_arrowData_iff x).1 hx
    obtain rfl := (isFibrant_arrowData_iff y).1 hy
    obtain rfl := (isFibrant_arrowData_iff y').1 hy'
    obtain rfl : f = .id _ := nerve.homEquiv.injective (Subsingleton.elim _ _)
    obtain rfl : v = .id _ := nerve.homEquiv.injective (Subsingleton.elim _ _)
    refine ⟨_, _, _, _, _, _, isPullbackSquare_compId (.id (v2 1)) ?_⟩
    have e : homMk (Edge.id (v2 1)).toTruncated = 𝟙 _ := homMk_id _
    rw [isInvertibleEdge_iff_isIso_homMk, e]
    infer_instance
  mem_of_isPullbackSquare x' x y' y f' v u f h τ₁ τ₂ hp hf hx hy hy' := by
    obtain rfl := (isFibrant_arrowData_iff x).1 hx
    obtain rfl := (isFibrant_arrowData_iff y').1 hy'
    obtain ⟨k⟩ := nonempty_edge_of_isPullbackSquare hp (.id _) (.id _)
    exact (edge_mem_idEdges2_iff _).2 (nerveEquiv.injective
      (le_antisymm (leOfHom (nerve.homEquiv f')) (leOfHom (nerve.homEquiv k))))
  id_mem_weakEquivalences _ := trivial
  twoOutOfThree _ _ _ _ _ _ _ := ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  weakEquivalences_of_isPullbackSquare := by intros; trivial
  factorization x y f hy := ⟨y, f, .id y, trivial, (edge_mem_idEdges2_iff _).2 rfl, ⟨.compId f⟩⟩

/-- The Reedy structure of the arrow over one object is a fibration category. -/
theorem isFibrationCategory_reedyFibrationData_arrowData :
    (arrowData.reedyFibrationData (Fin 1)).IsFibrationCategory :=
  isFibrationCategory_reedyFibrationData isFibrationCategory_arrowData

/-- The identity of the presheaf with value `0` over one object is one of its fibrations, but no
Reedy fibration, as `0` is not fibrant. -/
theorem id_mem_fibrations_and_not_isReedyFibration :
    let F : ((ihom (nerve (Fin 1)ᵒᵖ)).obj (nerve (Fin 2))) _⦋0⦌ := diagramVertex (SSet.const (v2 0))
    (Edge.id F).edge ∈ (arrowData.reedyFibrationData (Fin 1)).fibrations ∧
      ¬ arrowData.IsReedyFibration (Edge.id F).edge := by
  intro F
  refine ⟨SSet.FibrationData.ReedySanity.id_mem_reedyFibrationData_fibrations _ _ F, fun h => ?_⟩
  have h' := ((isReedyFibration_iff isFibrationCategory_arrowData.toIsClassOfFibrations _
    ((Edge.id F).map (evalAt _ _)) rfl).1 h).1
  rw [isFibrant_arrowData_iff] at h'
  have h₀ := ((evalAt_app_diagramVertex _ _).trans (SSet.const_app_vertex _ _)).symm.trans h'
  exact absurd (nerveEquiv.symm.injective h₀) (by decide)

end Arrow

end AdditionalLemmas.ReedyOneObject
