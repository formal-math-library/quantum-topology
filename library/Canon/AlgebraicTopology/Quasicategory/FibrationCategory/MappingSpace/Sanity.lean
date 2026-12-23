import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.MappingSpace
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
import Canon.AlgebraicTopology.Quasicategory.HomotopyGroups

universe w u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra

namespace SSet.MappingSpaceSanity

open HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.Basic ThinTools Model

/-- The vertex `0` of `N(Fin 2)`. -/
abbrev bot2 : (nerve (Fin 2)) _⦋0⦌ := nerveEquiv.symm 0

/-- `0` is not a final object of `N(Fin 2)` (there is no edge `1 ⟶ 0`). -/
theorem not_isHomTerminal_bot2 : ¬ IsHomTerminal (nerve (Fin 2)) bot2 := fun h => by
  obtain ⟨s, h₁, h₀⟩ := exists_edge_of_homSpace
    (Classical.choice (nonempty_of_trivialFibrations (h top2)))
  have h := rel_of_edge (thinNerve (Fin 2)) (Edge.mk s h₁ h₀)
  change nerveEquiv top2 ≤ nerveEquiv bot2 at h
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact absurd h (by decide)

/-- Test (thin case): in `N(Fin 2)`, the loop space of the final object `1` at its identity is
`1` itself. -/
theorem loopSpace_obj_top2 (L : LoopSpace (Edge.id top2)) : L.obj = top2 := by
  have h₁ : (thinNerve (Fin 2)).R (coneApex L.pointCone) (coneApex L.cone) :=
    rel_apex_of_isLimitCone (thinNerve (Fin 2)) L.isLimitCone L.pointCone
  rw [L.coneApex_pointCone] at h₁
  apply nerveEquiv.injective
  refine le_antisymm ?_ h₁
  change nerveEquiv (coneApex L.cone) ≤ nerveEquiv (nerveEquiv.symm (1 : Fin 2))
  rw [Equiv.apply_symm_apply]
  exact Fin.le_last _

/-- Non-instance: there is no loop space at the identity of the non-final vertex `0`. -/
theorem isEmpty_loopSpace_bot2 : IsEmpty (LoopSpace (Edge.id bot2)) :=
  ⟨fun L => not_isHomTerminal_bot2 L.isHomTerminal⟩

/-- The vertices of the identity edge of `1`. -/
theorem vtx_id_top2 (j : Fin 2) : vtx (Edge.id top2).edge j = top2 := by
  rw [Edge.id_edge, SimplicialObject.σ, vtx_map, vtx_zero]

/-- Every vertex of the cospan `1 ⟶ 1 ⟵ 1` is `1`. -/
theorem hornCospan_id_top2 (k : (Λ[2, 2] : SSet.{0}) _⦋0⦌) :
    (hornCospan (Edge.id top2) (Edge.id top2)).app _ k = top2 := by
  rcases horn₂₂_vertex k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [hornCospan_ι₀₂, vtx_id_top2]
  · rw [hornCospan_ι₁₂, vtx_id_top2]

/-- `1` is the top of `N(Fin 2)`. -/
theorem le_top2 (w : (nerve (Fin 2)) _⦋0⦌) : (thinNerve (Fin 2)).R w top2 :=
  show nerveEquiv w ≤ nerveEquiv (nerveEquiv.symm (1 : Fin 2)) by
    rw [Equiv.apply_symm_apply]; exact Fin.le_last _

/-- The cone with apex `1` over the cospan `1 ⟶ 1 ⟵ 1` of `N(Fin 2)`. -/
noncomputable def loopCone2 : (coneSpace (hornCospan (Edge.id top2) (Edge.id top2))) _⦋0⦌ :=
  mkCone _ (thinNerve (Fin 2)) top2 fun k => by
    rw [hornCospan_id_top2]; exact (thinNerve (Fin 2)).refl _

/-- The apex of `loopCone2`. -/
theorem coneApex_loopCone2 : coneApex loopCone2 = top2 := coneApex_mkCone _ _ _ _

/-- The triangles of the squares of `loopCone2` are degenerate at `1`. -/
theorem squareTriangle_loopCone2 (e : Δ[1] ⟶ (Λ[2, 2] : SSet.{0})) (i : Fin 2) :
    squareTriangle (coneSquare loopCone2 e) i = (nerve (Fin 2)).σ 0 (Edge.id top2).edge := by
  refine (thinNerve (Fin 2)).sep.ext fun j => ?_
  rw [vtx_squareTriangle, SimplicialObject.σ, vtx_map, vtx_id_top2]
  obtain ⟨a, ha⟩ := stdSimplex.obj₀Equiv.symm.surjective
    (vtx (stdSimplex.triangle 0 (1 - i) 1 (Fin.zero_le _) (Fin.le_last _) : Δ[1] _⦋2⦌) j)
  rw [← ha]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · rw [coneSquare_app_zero, coneApex_loopCone2]
  · rw [coneSquare_app_one, hornCospan_id_top2]

/-- DEGENERATE witness: the loop space `Ω(1, 1_1)` of the final object of `N(Fin 2)`, the
pull-back `1 ×_1 1 = 1`, a limit cone with apex `1`; its point is the identity of `1`
(`Ω(∗) = ∗`). Every loop space in the nerve of a 1-category is trivial (a map out of a final
object is mono), so this is not a model of the loop space.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Proposition 7.10.1.
See more: Groth, A short course on ∞-categories, arXiv:1007.2925, Definition 5.8.
Catalogue: ht-con-loop-space-in-an-category-with-finite-limits. -/
noncomputable def loopSpaceTop2 : LoopSpace (Edge.id top2) where
  isHomTerminal := isHomTerminal_top2
  cone := loopCone2
  isLimitCone := isLimitCone_of_thin _ (thinNerve (Fin 2)) loopCone2 fun w => by
    rw [coneApex_loopCone2]; exact le_top2 _
  pointCone := loopCone2
  coneApex_pointCone := coneApex_loopCone2
  squareTriangle_pointCone i := ⟨squareTriangle_loopCone2 _ i, squareTriangle_loopCone2 _ i⟩
  pointEdge := Edge.id loopCone2

/-- Degenerate: `Ω⁰(y, f)` exists for every point `f`, final or not, and is `y`. -/
theorem iteratedLoopSpace_zero {X : SSet.{u}} {e y : X _⦋0⦌} (f : Edge e y) :
    Nonempty (IteratedLoopSpace 0 f) ∧
      ∀ L : IteratedLoopSpace 0 f, IteratedLoopSpace.obj 0 y f L = y :=
  ⟨⟨PUnit.unit⟩, fun _ => rfl⟩

/-- Characterisation: the point of `Ω⁰(y, f)` is `f`, and the point of `Ω^{n+1}(y, f)` is the
point of `Ωⁿ(Ω(y, f), f)` at the point of `Ω(y, f)`; for `n = 1` it is the point of the loop
space itself. -/
theorem iteratedLoopSpace_point {X : SSet.{u}} {e y : X _⦋0⦌} (f : Edge e y) :
    (∀ L : IteratedLoopSpace 0 f, IteratedLoopSpace.point 0 y f L = f) ∧
    (∀ L : LoopSpace f, IteratedLoopSpace.point 1 y f ⟨L, PUnit.unit⟩ = L.point) ∧
    ∀ (n : ℕ) (L : LoopSpace f) (L' : IteratedLoopSpace n L.point),
      IteratedLoopSpace.point (n + 1) y f ⟨L, L'⟩ = IteratedLoopSpace.point n L.obj L.point L' :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The Kan complex at a vertex of `S = N_Δ(Kan)`. -/
noncomputable abbrev spaceOf (v : infinityCategoryOfSpaces.{0} _⦋0⦌) : SSet.{0} :=
  (v.obj ⟨ULift.up 0⟩).obj

/-- The Kan complex at the target of an edge of `S`. -/
noncomputable abbrev tgtSpace (f : infinityCategoryOfSpaces.{0} _⦋1⦌) : SSet.{0} :=
  (f.obj ⟨ULift.up 1⟩).obj

/-- The Kan complex at the source of an edge of `S`. -/
noncomputable abbrev srcSpace (f : infinityCategoryOfSpaces.{0} _⦋1⦌) : SSet.{0} :=
  (f.obj ⟨ULift.up 0⟩).obj

/-- The map of Kan complexes `srcSpace f ⟶ tgtSpace f` at a vertex `p` of the thickening hom. -/
noncomputable def edgeMap (f : infinityCategoryOfSpaces.{0} _⦋1⦌)
    (p : (⟨ULift.up 0⟩ ⟶[SSet.{0}] (⟨ULift.up 1⟩ : SimplicialThickening (ULift (Fin 2)))) _⦋0⦌) :
    srcSpace f ⟶ tgtSpace f :=
  (SimplicialCategory.homEquiv' _ _).symm ((f.map _ _).app _ p)

/-- `Ω` at level `n` (`C = S`): for a point `f : e ⟶ y` of `S`, with basepoint
`k = f(z)` of `y`, `π₀ Ωⁿ(y, f) ≃ πₙ(y, k)`. -/
def LoopSpaceTest (n : ℕ) : Prop :=
  ∀ {e y : infinityCategoryOfSpaces.{0} _⦋0⦌} (f : Edge e y)
    (p : (⟨ULift.up 0⟩ ⟶[SSet.{0}] (⟨ULift.up 1⟩ : SimplicialThickening (ULift (Fin 2)))) _⦋0⦌)
    (z : (srcSpace f.edge) _⦋0⦌) (L : IteratedLoopSpace n f),
    Nonempty (π₀ (spaceOf (IteratedLoopSpace.obj n y f L)) ≃
      PointedSSet.homotopyGroup (Under.mk ((unitHomEquiv _).symm ((edgeMap f.edge p).app _ z))) n)

/-- Test (`C = S`, `n = 0`): `π₀ Ω⁰(y, f) = π₀ y = π₀(y, f(z))`. -/
theorem loopSpaceTest_zero : LoopSpaceTest 0 := by
  intro e y f p z L
  obtain ⟨f, hs, rfl⟩ := f
  exact ⟨Equiv.refl _⟩

/-- The vertex `i` of `Δ[1]`. -/
abbrev v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

instance : (Δ[0] : SSet.{u}).Quasicategory where
  hornFilling' _ _ _ _ _ :=
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

instance : (Δ[1] : SSet.{u}).Quasicategory where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (S := nerve (ULift.{u} (Fin 2)))
      (σ₀ ≫ (stdSimplex.isoNerve 1).hom) h0 hn
    exact ⟨σ ≫ (stdSimplex.isoNerve 1).inv, by rw [← Category.assoc, ← hσ]; simp⟩

theorem le_of_edge_stdSimplex_one (s : (Δ[1] : SSet.{u}) _⦋1⦌) :
    stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 1 s) ≤
      stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 0 s) := by
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  exact f.toOrderHom.monotone (by decide)

/-- The functor `ho(Δ[1]) ⥤ Fin 2`. -/
noncomputable def hoStdSimplexOne : hoFunctor.obj (Δ[1] : SSet.{u}) ⥤ Fin 2 :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj Δ[1]) (fun x => stdSimplex.obj₀Equiv x)
    (fun {_ _} e => homOfLE (by obtain ⟨s, rfl, rfl⟩ := e; exact le_of_edge_stdSimplex_one s))
    (fun _ => rfl) (fun _ => rfl)

theorem evalAt_homEquiv' {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (evalAt Y x).app _ (SimplicialCategory.homEquiv' _ _ f) = f.app _ x := by
  have key : ∀ g : ⦋0⦌ ⟶ ⦋0⦌, X.map g.op x = x := fun g ↦ by
    rw [Subsingleton.elim g (𝟙 _)]; simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
  exact congrArg (f.app _) (key (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))

/-- A morphism of `ho(Fun(X, Δ[1]))` from `f` to `g` gives `f(x) ≤ g(x)` at every vertex. -/
theorem le_of_hom {X : SSet.{u}} {f g : X ⟶ Δ[1]}
    (α : (hoFunctor.obj.equiv ((ihom X).obj Δ[1])).symm (SimplicialCategory.homEquiv' _ _ f) ⟶
      (hoFunctor.obj.equiv ((ihom X).obj Δ[1])).symm (SimplicialCategory.homEquiv' _ _ g))
    (x : X _⦋0⦌) : stdSimplex.obj₀Equiv (f.app _ x) ≤ stdSimplex.obj₀Equiv (g.app _ x) := by
  have h := leOfHom (hoStdSimplexOne.map ((hoFunctor.map (evalAt Δ[1] x)).toFunctor.map α))
  change stdSimplex.obj₀Equiv ((evalAt _ x).app _ (SimplicialCategory.homEquiv' _ _ f)) ≤
    stdSimplex.obj₀Equiv ((evalAt _ x).app _ (SimplicialCategory.homEquiv' _ _ g)) at h
  rwa [evalAt_homEquiv', evalAt_homEquiv'] at h

/-- Degenerate: the identity of an ∞-category is a right Bousfield localisation. -/
theorem isRightBousfieldLocalization_id (C : QCat.{u}) : QCat.IsRightBousfieldLocalization (𝟙 C) :=
  ⟨𝟙 C, Bicategory.Adjunction.id C, fun A =>
    ⟨Functor.Full.of_iso (Bicategory.rightUnitorNatIso A C).symm,
      Functor.Faithful.of_iso (Bicategory.rightUnitorNatIso A C).symm⟩⟩

/-- Non-instance: `1 : Δ[0] ⟶ Δ[1]` is not a right Bousfield localisation. It is a right adjoint,
but its left adjoint `Δ[1] ⟶ Δ[0]` identifies `0` and `1` while `ho(Δ[1])` has no map `1 ⟶ 0`. -/
theorem not_isRightBousfieldLocalization_const_one :
    ¬ QCat.IsRightBousfieldLocalization (ObjectProperty.homMk (const (v 1)) :
      (⟨Δ[0], inferInstance⟩ : QCat.{u}) ⟶ ⟨Δ[1], inferInstance⟩) := by
  rintro ⟨F, -, hF⟩
  have := (hF ⟨Δ[0], inferInstance⟩).1
  let P := (Bicategory.postcomposing (⟨Δ[0], inferInstance⟩ : QCat.{u}) _ _).obj F
  let a : (⟨Δ[0], inferInstance⟩ : QCat.{u}) ⟶ ⟨Δ[1], inferInstance⟩ :=
    ObjectProperty.homMk (const (v 1))
  let b : (⟨Δ[0], inferInstance⟩ : QCat.{u}) ⟶ ⟨Δ[1], inferInstance⟩ :=
    ObjectProperty.homMk (const (v 0))
  have hab : P.obj a = P.obj b := ObjectProperty.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨α, -⟩ := P.map_surjective (eqToHom hab)
  have h := le_of_hom (f := const (v 1)) (g := const (v 0)) (CatEnrichedOrdinary.Hom.base α)
    (stdSimplex.obj₀Equiv.symm 0)
  simp at h
  exact absurd h (by decide)

/-- Characterisation: a right Bousfield localisation is a right adjoint. -/
theorem IsRightBousfieldLocalization.isRightAdjoint {C L : QCat.{u}} {γ : C ⟶ L}
    (h : QCat.IsRightBousfieldLocalization γ) : Bicategory.IsRightAdjoint γ := by
  obtain ⟨F, adj, -⟩ := h
  exact Bicategory.IsRightAdjoint.mk adj

variable {C : Type (w + 1)} [Category.{w} C] [ModelCategory C]

/-- Characterisation (a): `Map(X, -)` sends the final object `⊤_ C` to a final vertex of
`N(Kan)`. -/
theorem MappingSpace.isHomTerminal_final {X : C} (M : MappingSpace C X) :
    IsHomTerminal _ ((nerveMap M.functor).app _ (fibrantObjectsFibrationData C).final) :=
  M.isHomotopyContinuous.1.isHomTerminal_map

/-- Characterisation (b): the bijection `π₀ Map(X, Y) ≃ Hom_{ho(C)}(X, Y)` turns `Map(X, g')` after
`Map(X, g)` into postcomposition with `g` then `g'`. -/
theorem MappingSpace.π₀Equiv_comp {X : C} (M : MappingSpace C X) {Y Y' Y'' : FibrantObject C}
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (a : π₀ (M.functor.obj Y).obj) :
    M.π₀Equiv Y'' (mapπ₀ (M.functor.map g').hom (mapπ₀ (M.functor.map g).hom a)) =
      M.π₀Equiv Y a ≫ (HomotopicalAlgebra.weakEquivalences C).Q.map g.hom ≫
        (HomotopicalAlgebra.weakEquivalences C).Q.map g'.hom := by
  rw [M.π₀Equiv_naturality, M.π₀Equiv_naturality, Category.assoc]

open SSet.modelCategoryQuillen in
/-- Characterisation (M10): every vertex `K` of `N(Kan)` is fibrant for the Kan–Quillen
structure: `K ⟶ Δ[0]` is a Kan fibration (lies in `J.rlp`) because `K` is a Kan complex. -/
theorem kanQuillenFibrationData_isFibrant
    (K : (nerve (ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y)) _⦋0⦌) :
    kanQuillenFibrationData.IsFibrant K := by
  obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective K
  refine ⟨nerve.edgeMk (ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from K.obj) :
    K ⟶ ⟨Δ[0], _⟩), ?_⟩
  exact (SSet.modelCategoryQuillen.fibration_iff _).1
    ((isFibrant_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from K.obj)
      stdSimplex.isTerminalObj₀).1 K.property)

open SSet.modelCategoryQuillen in
/-- Characterisation: an isomorphism of Kan complexes is a fibration of `N(Kan)` (it has the
right lifting property against the horn inclusions `J`). -/
theorem kanQuillenFibrationData_mem_fibrations_of_iso
    {K K' : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y} (e : K ≅ K') :
    (nerve.edgeMk e.hom).edge ∈ kanQuillenFibrationData.fibrations := by
  have : IsIso e.hom.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map e.hom))
  change J.rlp e.hom.hom
  intro _ _ _ _
  infer_instance

/-- Characterisation: every vertex `Y` of `N(C_f)` is fibrant (`Y ⟶ ⊤_ C` is a fibration). -/
theorem fibrantObjectsFibrationData_isFibrant (Y : (nerve (FibrantObject C)) _⦋0⦌) :
    (fibrantObjectsFibrationData C).IsFibrant Y := by
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective Y
  exact ⟨nerve.edgeMk (ObjectProperty.homMk (terminal.from Y.obj) : Y ⟶ ⟨⊤_ C, _⟩),
    (isFibrant_iff_of_isTerminal (terminal.from Y.obj) terminalIsTerminal).1 Y.property⟩

/-- Characterisation (M11): the weak equivalences of `N(C_f)` have the 2-out-of-3 property on
composable edges `f`, `g`, `g ∘ f`, from that of the weak equivalences of `C`. -/
theorem fibrantObjectsFibrationData_twoOutOfThree {Y Y' Y'' : FibrantObject C} (f : Y ⟶ Y')
    (g : Y' ⟶ Y'') :
    ((nerve.edgeMk f).edge ∈ (fibrantObjectsFibrationData C).weakEquivalences →
      (nerve.edgeMk g).edge ∈ (fibrantObjectsFibrationData C).weakEquivalences →
        (nerve.edgeMk (f ≫ g)).edge ∈ (fibrantObjectsFibrationData C).weakEquivalences) ∧
    ((nerve.edgeMk f).edge ∈ (fibrantObjectsFibrationData C).weakEquivalences →
      (nerve.edgeMk (f ≫ g)).edge ∈ (fibrantObjectsFibrationData C).weakEquivalences →
        (nerve.edgeMk g).edge ∈ (fibrantObjectsFibrationData C).weakEquivalences) ∧
    ((nerve.edgeMk g).edge ∈ (fibrantObjectsFibrationData C).weakEquivalences →
      (nerve.edgeMk (f ≫ g)).edge ∈ (fibrantObjectsFibrationData C).weakEquivalences →
        (nerve.edgeMk f).edge ∈ (fibrantObjectsFibrationData C).weakEquivalences) := by
  refine ⟨fun (hf : WeakEquivalence f.hom) (hg : WeakEquivalence g.hom) => ?_,
    fun (hf : WeakEquivalence f.hom) (hfg : WeakEquivalence (f.hom ≫ g.hom)) => ?_,
    fun (hg : WeakEquivalence g.hom) (hfg : WeakEquivalence (f.hom ≫ g.hom)) => ?_⟩
  · exact (inferInstance : WeakEquivalence (f.hom ≫ g.hom))
  · exact weakEquivalence_of_precomp f.hom g.hom
  · exact weakEquivalence_of_postcomp f.hom g.hom

/-- Characterisation (b): for a weak equivalence `g : Y ⟶ Y'` of fibrant objects,
`π₀ Map(X, g)` is bijective (it is postcomposition with the isomorphism `Q g` of `ho(C)`). -/
theorem MappingSpace.bijective_mapπ₀ {X : C} (M : MappingSpace C X) {Y Y' : FibrantObject C}
    (g : Y ⟶ Y') [WeakEquivalence g.hom] : Function.Bijective (mapπ₀ (M.functor.map g).hom) := by
  have : IsIso ((HomotopicalAlgebra.weakEquivalences C).Q.map g.hom) :=
    MorphismProperty.Q_inverts _ _ ((weakEquivalence_iff _).1 inferInstance)
  have h : mapπ₀ (M.functor.map g).hom =
      (M.π₀Equiv Y').symm ∘ (fun a => a ≫ (HomotopicalAlgebra.weakEquivalences C).Q.map g.hom) ∘
        M.π₀Equiv Y := by
    funext a
    simp [← M.π₀Equiv_naturality]
  rw [h]
  refine (M.π₀Equiv Y').symm.bijective.comp (Function.Bijective.comp ⟨fun a b hab => ?_,
    fun b => ⟨b ≫ inv ((HomotopicalAlgebra.weakEquivalences C).Q.map g.hom), by simp⟩⟩
      (M.π₀Equiv Y).bijective)
  exact (cancel_mono _).1 hab

open SSet.modelCategoryQuillen in
/-- Characterisation (a): `Map(X, -)` sends a trivial fibration `p : Y ⟶ Y'` of fibrant objects
to a Kan fibration which is a weak homotopy equivalence (left exactness of its nerve). -/
theorem MappingSpace.map_trivialFibration {X : C} (M : MappingSpace C X) {Y Y' : FibrantObject C}
    (p : Y ⟶ Y') [Fibration p.hom] [WeakEquivalence p.hom] :
    IsWeakEquivalence (M.functor.map p).hom ∧ J.rlp (M.functor.map p).hom :=
  ⟨M.isHomotopyContinuous.1.map_mem_weakEquivalences (nerve.edgeMk p)
      (fibrantObjectsFibrationData_isFibrant _) (fibrantObjectsFibrationData_isFibrant _)
      (inferInstanceAs (Fibration p.hom)) (inferInstanceAs (WeakEquivalence p.hom)),
    M.isHomotopyContinuous.1.map_mem_fibrations (nerve.edgeMk p)
      (fibrantObjectsFibrationData_isFibrant _) (fibrantObjectsFibrationData_isFibrant _)
      (inferInstanceAs (Fibration p.hom))⟩

section IsDerived

/-- The hom-categories of `QCat`. -/
local instance homCategoryQCat (a b : QCat.{u}) : Category (a ⟶ b) := Bicategory.homCategory a b

/-- Precomposition with an equivalence `E : S ≃ S'` is an equivalence
`(S' ⟶ T) ≌ (S ⟶ T)`. -/
noncomputable def precomposingEquivalence {S S' : QCat.{u}} (E : Bicategory.Equivalence S S')
    (T : QCat.{u}) : (S' ⟶ T) ≌ (S ⟶ T) :=
  CategoryTheory.Equivalence.mk ((Bicategory.precomposing S S' T).obj E.hom)
    ((Bicategory.precomposing S' S T).obj E.inv)
    ((Bicategory.leftUnitorNatIso S' T).symm ≪≫
      (Bicategory.precomposing S' S' T).mapIso E.counit.symm ≪≫
      Bicategory.associatorNatIsoRight E.inv E.hom T)
    ((Bicategory.associatorNatIsoRight E.hom E.inv T).symm ≪≫
      (Bicategory.precomposing S S T).mapIso E.unit.symm ≪≫ Bicategory.leftUnitorNatIso S T)

/-- A localisation followed by an equivalence is a localisation at the same edges. -/
theorem isLocalization_comp_equivalence {A S S' : QCat.{u}} {δ : A ⟶ S} {W : Set (A.obj _⦋1⦌)}
    (h : QCat.IsLocalization δ W) (E : Bicategory.Equivalence S S') :
    QCat.IsLocalization (δ ≫ E.hom) W := by
  intro T
  obtain ⟨hF, hFa, hE⟩ := h T
  have : ((Bicategory.precomposing S S' T).obj E.hom).IsEquivalence :=
    (precomposingEquivalence E T).isEquivalence_functor
  let e := Bicategory.associatorNatIsoRight δ E.hom T
  refine ⟨Functor.Full.of_iso e.symm, Functor.Faithful.of_iso e.symm, fun G => ?_⟩
  rw [← hE G]
  exact ⟨fun hG => (Functor.essImage_comp_apply_of_essSurj
      (F := (Bicategory.precomposing S S' T).obj E.hom)).1 (hG.ofNatIso e),
    fun hG => ((Functor.essImage_comp_apply_of_essSurj
      (F := (Bicategory.precomposing S S' T).obj E.hom)).2 hG).ofNatIso e.symm⟩

variable {X : C} {M : MappingSpace C X} {L S : QCat.{w + 1}}
  {γ : (⟨nerve C, inferInstance⟩ : QCat.{w + 1}) ⟶ L}
  {δ : (⟨nerve (ObjectProperty.FullSubcategory fun Y : SSet.{w} => KanComplex Y),
    inferInstance⟩ : QCat.{w + 1}) ⟶ S}

/-- Characterisation: being the derived mapping space is invariant under a 2-isomorphism
`R ≅ R'` in `h Fun(L, S)`. -/
theorem MappingSpace.IsDerived.of_iso {R R' : L ⟶ S} (h : M.IsDerived γ δ R) (e : R ≅ R') :
    M.IsDerived γ δ R' :=
  ⟨h.1, h.2.1, ⟨(Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso γ e)).symm ≪≫
    h.2.2.some⟩⟩

/-- Characterisation: being the derived mapping space is invariant under composing `δ` and `R`
with an equivalence `S ≃ S'` (so `S` matters only up to equivalence). -/
theorem MappingSpace.IsDerived.comp_equivalence {R : L ⟶ S} (h : M.IsDerived γ δ R)
    {S' : QCat.{w + 1}} (E : Bicategory.Equivalence S S') :
    M.IsDerived γ (δ ≫ E.hom) (R ≫ E.hom) :=
  ⟨h.1, isLocalization_comp_equivalence h.2.1 E,
    ⟨Bicategory.whiskerLeftIso _ (Bicategory.associator γ R E.hom).symm ≪≫
      (Bicategory.associator _ (γ ≫ R) E.hom).symm ≪≫
      Bicategory.whiskerRightIso h.2.2.some E.hom ≪≫ Bicategory.associator _ δ E.hom⟩⟩

/-- Characterisation (uniqueness): two derived mapping spaces `R`, `R'` for the same `γ`, `δ`
agree on fibrant objects: `R ∘ γ ∘ N(ι_f) ≅ R' ∘ γ ∘ N(ι_f)`. -/
theorem MappingSpace.IsDerived.iso_restrict {R R' : L ⟶ S} (h : M.IsDerived γ δ R)
    (h' : M.IsDerived γ δ R') :
    Nonempty (((ObjectProperty.homMk (nerveMap (FibrantObject.ι (C := C))) :
        (⟨nerve (FibrantObject C), inferInstance⟩ : QCat.{w + 1}) ⟶ _) ≫ γ ≫ R) ≅
      (ObjectProperty.homMk (nerveMap (FibrantObject.ι (C := C))) :
        (⟨nerve (FibrantObject C), inferInstance⟩ : QCat.{w + 1}) ⟶ _) ≫ γ ≫ R') :=
  ⟨h.2.2.some ≪≫ h'.2.2.some.symm⟩

end IsDerived

/-- Evaluating `uncurry g : A ⊗ Y ⟶ Z` along the constant family at a vertex `f`. -/
theorem lift_const_uncurry {A Y Z : SSet.{u}} (g : Y ⟶ (ihom A).obj Z) (f : Y _⦋0⦌) :
    lift (𝟙 A) (const f) ≫ uncurry g = lift (𝟙 A) (const (g.app _ f)) ≫ (ihom.ev A).app Z := by
  rw [uncurry_eq, lift_whiskerLeft_assoc, const_comp]

/-- The edge of `Z` at `f`, followed by `h`. -/
theorem lift_const_uncurry_comp {Y Z W : SSet.{u}} (g : Y ⟶ (ihom Δ[1]).obj Z) (h : Z ⟶ W)
    (f : Y _⦋0⦌) : yonedaEquiv (lift (𝟙 Δ[1]) (const f) ≫ uncurry g ≫ h) =
      h.app _ (yonedaEquiv (lift (𝟙 Δ[1]) (const (g.app _ f)) ≫ (ihom.ev Δ[1]).app Z)) := by
  rw [← Category.assoc, lift_const_uncurry]
  rfl

/-- The edge of `Z` at `m(f)`. -/
theorem lift_const_whisker_uncurry {Y Y' Z : SSet.{u}} (m : Y ⟶ Y')
    (g : Y' ⟶ (ihom Δ[1]).obj Z) (f : Y _⦋0⦌) :
    yonedaEquiv (lift (𝟙 Δ[1]) (const f) ≫ (Δ[1] ◁ m) ≫ uncurry g) =
      yonedaEquiv (lift (𝟙 Δ[1]) (const (g.app _ (m.app _ f))) ≫ (ihom.ev Δ[1]).app Z) := by
  rw [lift_whiskerLeft_assoc, const_comp, lift_const_uncurry]

/-- Characterisation (Yoneda formula): at each vertex `f ∈ Hom_L(x, y)` the comparison is a
composite of `u` and `R(f)`: some 2-simplex has faces `u`, `R(f)` and `map y f`. -/
theorem YonedaComparison.exists_simplex {L S : QCat.{u}} {R : L ⟶ S} {x : L.obj _⦋0⦌}
    {e : S.obj _⦋0⦌} {u : Edge e (R.hom.app _ x)} (c : QCat.YonedaComparison R u)
    (y : L.obj _⦋0⦌) (f : (L.obj.homSpace x y) _⦋0⦌) :
    ∃ σ : S.obj _⦋2⦌, S.obj.δ 2 σ = u.edge ∧ S.obj.δ 0 σ = R.hom.app _ (homSpace.edgeOf f) ∧
      S.obj.δ 1 σ = homSpace.edgeOf ((c.map y).app _ f) := by
  have face (i : Fin 3) : S.obj.δ i (yonedaEquiv (lift (𝟙 _) (const f) ≫ c.witness y)) =
      yonedaEquiv (lift (𝟙 Δ[1]) (const f) ≫ ((stdSimplex.δ i : Δ[1] ⟶ Δ[2]) ▷ _) ≫
        c.witness y) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc]
    congr 2
  refine ⟨yonedaEquiv (lift (𝟙 _) (const f) ≫ c.witness y), ?_, ?_, ?_⟩
  · rw [face, c.witness_δ₂, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · rw [face, c.witness_δ₀]
    exact lift_const_uncurry_comp _ _ f
  · rw [face, c.witness_δ₁]
    exact lift_const_whisker_uncurry _ _ f

/-- `δ₂ ≫ σ₀ : Δ[1] ⟶ Δ[2] ⟶ Δ[1]` is constant at `0`. -/
theorem δ₂_comp_σ₀ : (stdSimplex.δ (2 : Fin 3) : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.{u}.σ 0 =
    const (stdSimplex.obj₀Equiv.symm 0) := by
  have h := CosimplicialObject.δ_comp_σ_of_gt (X := stdSimplex.{u}) (n := 0) (i := 1) (j := 0)
    (by decide)
  refine h.trans ?_
  rw [stdSimplex.δ_one_eq_const, comp_const]

/-- Restricting `uncurry g : Δ[1] ⊗ H ⟶ X` along the constant map at `v` is evaluation
at `v`. -/
theorem const_whiskerRight_uncurry {H X : SSet.{u}} (v : (Δ[1] : SSet.{u}) _⦋0⦌)
    (g : H ⟶ (ihom Δ[1]).obj X) :
    ((const v : Δ[1] ⟶ Δ[1]) ▷ H) ≫ uncurry g =
      snd _ _ ≫ g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
  have e : (Δ[1] ◁ g) ≫ ((const v : Δ[1] ⟶ Δ[1]) ▷ _) = snd _ _ ≫ g ≫ lift (const v) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  rw [uncurry_eq, ← whisker_exchange_assoc, reassoc_of% e]

/-- The source of every path in `Hom_X(x, y)` is `x`. -/
theorem const_whiskerRight_uncurry_fst {X : SSet.{u}} (x y : X _⦋0⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[1]) ▷ X.homSpace x y) ≫
      uncurry (pullback.fst _ _ : X.homSpace x y ⟶ _) = const x := by
  have h := (pullback.condition (f := lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X) (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X)) (g := lift (const (X := Δ[0]) x) (const y))) =≫ fst _ _
  simp only [Category.assoc, lift_fst, comp_const] at h
  exact (const_whiskerRight_uncurry _ _).trans ((snd _ _ ≫= h).trans (comp_const _ _))

/-- `uncurry` turns a square `m ≫ g' = g ≫ F^{Δ¹}` into
`uncurry g ≫ F = (Δ[1] ◁ m) ≫ uncurry g'`. -/
theorem uncurry_comp_eq {A B X Y : SSet.{u}} {g : A ⟶ (ihom Δ[1]).obj X}
    {g' : B ⟶ (ihom Δ[1]).obj Y} {m : A ⟶ B} {F : X ⟶ Y}
    (hm : m ≫ g' = g ≫ (ihom Δ[1]).map F) : uncurry g ≫ F = (Δ[1] ◁ m) ≫ uncurry g' := by
  rw [← uncurry_natural_right, ← uncurry_natural_left, hm]

/-- The degenerate edge at `a`, as a map `Δ[1] ⟶ X`, is constant. -/
theorem yonedaEquiv_symm_σ_zero {X : SSet.{u}} (a : X _⦋0⦌) :
    yonedaEquiv.symm (X.σ 0 a) = (const a : Δ[1] ⟶ X) := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SimplicialObject.σ,
    SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)]
  rfl

/-- The Yoneda comparison of a functor `R` at the identity point `1_{R x}`: `R` on mapping
spaces, with the degenerate 2-simplices `s₀ (R f)`. -/
noncomputable def yonedaComparisonId {L S : QCat.{u}} (R : L ⟶ S) (x : L.obj _⦋0⦌) :
    QCat.YonedaComparison R (Edge.id (R.hom.app _ x)) where
  map y := homSpace.map R.hom x y
  witness y := (stdSimplex.{u}.σ 0 ▷ _) ≫ uncurry (pullback.fst _ _) ≫ R.hom
  witness_δ₂ y := by
    rw [← comp_whiskerRight_assoc, δ₂_comp_σ₀, reassoc_of% const_whiskerRight_uncurry_fst,
      const_comp, Edge.id_edge, yonedaEquiv_symm_σ_zero, comp_const]
  witness_δ₀ y := by
    rw [← comp_whiskerRight_assoc, show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl,
      CosimplicialObject.δ_comp_σ_self, id_whiskerRight, Category.id_comp]
    rfl
  witness_δ₁ y := by
    rw [← comp_whiskerRight_assoc, show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      CosimplicialObject.δ_comp_σ_succ, id_whiskerRight, Category.id_comp]
    exact uncurry_comp_eq (pullback.lift_fst _ _ _)

/-- The ∞-category `N(Fin n)`. -/
abbrev qFin (n : ℕ) : QCat.{0} := ⟨nerve (Fin n), inferInstance⟩

/-- The clamp `i ↦ min(i, 1)`, `N(Fin 3) ⟶ N(Fin 2)`, as a functor of ∞-categories. -/
abbrev clampQ : qFin 3 ⟶ qFin 2 := ObjectProperty.homMk clampNerve

/-- DEGENERATE witness (thin nerves, `u` an identity): the Yoneda comparison (7.10.12.2) of the
clamp `R : N(Fin 3) ⟶ N(Fin 2)` at `x = 2`, whose
image `R x = 1` is the final object of `N(Fin 2)`, and the point `u = 1_{R x}`: for each `y`,
`Hom(2, y) ⟶ Hom(R 2, R y)` is `R` on mapping spaces, and `R(f) ∘ u = R(f)` is witnessed by the
degenerate 2-simplices `s₀ (R f)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-canonical-comparison-map-hom-l-c-x-y-r-map-x-y. -/
noncomputable def yonedaComparisonClamp :
    QCat.YonedaComparison clampQ (Edge.id (clampQ.hom.app _ top3)) :=
  yonedaComparisonId clampQ top3

section Homotopy

/-- The 2-simplex `(0, 0) ⟶ (1, 0) ⟶ (1, 1)` of `Δ[1] ⊗ Δ[1]`. -/
noncomputable def stairs : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (stdSimplex.{u}.σ 1) (stdSimplex.{u}.σ 0)

theorem δ₂_comp_stairs : stdSimplex.{u}.δ (2 : Fin 3) ≫ stairs = lift (𝟙 _) (const (v 0)) := by
  rw [stairs, comp_lift, δ₂_comp_σ₀, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    CosimplicialObject.δ_comp_σ_succ]

theorem δ₀_comp_stairs : stdSimplex.{u}.δ (0 : Fin 3) ≫ stairs = lift (const (v 1)) (𝟙 _) := by
  have h := CosimplicialObject.δ_comp_σ_of_le (X := stdSimplex.{u}) (n := 0) (i := 0) (j := 0)
    (by decide)
  rw [stairs, comp_lift, show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl,
    CosimplicialObject.δ_comp_σ_self]
  congr 1
  refine h.trans ?_
  rw [stdSimplex.δ_zero_eq_const, comp_const]

theorem δ₁_comp_stairs : stdSimplex.{u}.δ (1 : Fin 3) ≫ stairs = lift (𝟙 _) (𝟙 _) := by
  rw [stairs, comp_lift, show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl,
    CosimplicialObject.δ_comp_σ_self, show Fin.castSucc (1 : Fin 2) = (0 : Fin 2).succ from rfl,
    CosimplicialObject.δ_comp_σ_succ]

/-- A whiskered `lift a b`, reassociated. -/
theorem lift_whiskerRight_assoc_whiskerLeft {H Z : SSet.{u}} (a b : Δ[1] ⟶ Δ[1])
    (P : Δ[1] ⊗ H ⟶ Z) :
    ((lift a b) ▷ H) ≫ (α_ _ _ _).hom ≫ (Δ[1] ◁ P) = lift (fst _ _ ≫ a) ((b ▷ H) ≫ P) := by
  have h : ((lift a b) ▷ H) ≫ (α_ _ _ _).hom ≫ snd _ _ = b ▷ H := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp
    exact (reassoc_of% h) P

/-- The target of every path in `Hom_X(x, y)` is `y`. -/
theorem const_whiskerRight_uncurry_snd {X : SSet.{u}} (x y : X _⦋0⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 1) : Δ[1] ⟶ Δ[1]) ▷ X.homSpace x y) ≫
      uncurry (pullback.fst _ _ : X.homSpace x y ⟶ _) = const y := by
  have h := (pullback.condition (f := lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X) (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X)) (g := lift (const (X := Δ[0]) x) (const y))) =≫ snd _ _
  simp only [Category.assoc, lift_snd, comp_const] at h
  exact (const_whiskerRight_uncurry _ _).trans ((snd _ _ ≫= h).trans (comp_const _ _))

/-- Evaluating `uncurry g` at the constant `v` is `g` followed by evaluation at `v`. -/
theorem lift_const_uncurry' {H X : SSet.{u}} (v : (Δ[1] : SSet.{u}) _⦋0⦌)
    (g : H ⟶ (ihom Δ[1]).obj X) :
    lift (const v) (𝟙 H) ≫ uncurry g = g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
  have h : lift (const v) (𝟙 H) = lift (const v) (𝟙 H) ≫ ((const v : Δ[1] ⟶ Δ[1]) ▷ H) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h, Category.assoc, const_whiskerRight_uncurry, lift_snd_assoc, Category.id_comp]

variable {L S : QCat.{u}}

/-- The paths of `Hom_L(x, y)`, as a map `Δ[1] ⊗ Hom_L(x, y) ⟶ L`. -/
noncomputable abbrev pathMap (x y : L.obj _⦋0⦌) : Δ[1] ⊗ L.obj.homSpace x y ⟶ L.obj :=
  uncurry (pullback.fst _ _ : L.obj.homSpace x y ⟶ _)

/-- The source vertex `η(0, x)` of a homotopy `η : Δ[1] ⊗ L ⟶ S` at `x`. -/
noncomputable def homotopySrc (η : Δ[1] ⊗ L.obj ⟶ S.obj) (x : L.obj _⦋0⦌) : S.obj _⦋0⦌ :=
  yonedaEquiv (const (v 0) ≫ lift (𝟙 Δ[1]) (const x) ≫ η)

/-- The edge `η(-, x) : η(0, x) ⟶ R x` of a homotopy `η : Δ[1] ⊗ L ⟶ S` ending at `R`. -/
noncomputable def homotopyEdge (R : L ⟶ S) (η : Δ[1] ⊗ L.obj ⟶ S.obj)
    (hη : lift (const (v 1)) (𝟙 _) ≫ η = R.hom) (x : L.obj _⦋0⦌) :
    Edge (homotopySrc η x) (R.hom.app _ x) :=
  Edge.mk (yonedaEquiv (lift (𝟙 Δ[1]) (const x) ≫ η))
    (by rw [homotopySrc, ← stdSimplex.δ_one_eq_const]; exact
      (stdSimplex.yonedaEquiv_δ_comp _ _).symm)
    (by
      have h : const (v 1) ≫ lift (𝟙 Δ[1]) (const x) =
          (const x : Δ[0] ⟶ _) ≫ lift (const (v 1)) (𝟙 _) := by simp [comp_lift]
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← Category.assoc, h,
        Category.assoc, hη, yonedaEquiv_comp, ← yonedaEquiv_symm_zero, Equiv.apply_symm_apply])

/-- The diagonal face `(t, f) ↦ η(t, f(t))` of the comparison of a homotopy. -/
noncomputable abbrev homotopyDiag (η : Δ[1] ⊗ L.obj ⟶ S.obj) (x y : L.obj _⦋0⦌) :
    Δ[1] ⊗ L.obj.homSpace x y ⟶ S.obj :=
  lift (fst _ _) (pathMap x y) ≫ η

/-- The constant map at the vertex `yonedaEquiv m`. -/
theorem const_yonedaEquiv {H Z : SSet.{u}} (m : Δ[0] ⟶ Z) :
    (const (yonedaEquiv m) : H ⟶ Z) = stdSimplex.isTerminalObj₀.from H ≫ m := by
  rw [← comp_const (stdSimplex.isTerminalObj₀.from H), ← yonedaEquiv_symm_zero,
    Equiv.symm_apply_apply]

/-- The diagonal face at the source `0` is constant at `η(0, x)`. -/
theorem lift_const_homotopyDiag_zero (η : Δ[1] ⊗ L.obj ⟶ S.obj) (x y : L.obj _⦋0⦌) :
    lift (const (v 0)) (𝟙 _) ≫ homotopyDiag η x y = const (homotopySrc η x) := by
  have h0 : lift (const (v 0)) (𝟙 (L.obj.homSpace x y)) =
      lift (const (v 0)) (𝟙 _) ≫ ((const (v 0) : Δ[1] ⟶ Δ[1]) ▷ _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h : lift (const (v 0)) (𝟙 (L.obj.homSpace x y)) ≫ pathMap x y = const x := by
    rw [h0, Category.assoc, const_whiskerRight_uncurry_fst, comp_const]
  rw [homotopyDiag, ← Category.assoc, comp_lift, lift_fst, h, homotopySrc, const_yonedaEquiv,
    ← Category.assoc, ← Category.assoc, comp_const, comp_lift, Category.comp_id, comp_const]

/-- The diagonal face at the target `1` is constant at `R y`. -/
theorem lift_const_homotopyDiag_one (R : L ⟶ S) (η : Δ[1] ⊗ L.obj ⟶ S.obj)
    (hη : lift (const (v 1)) (𝟙 _) ≫ η = R.hom) (x y : L.obj _⦋0⦌) :
    lift (const (v 1)) (𝟙 _) ≫ homotopyDiag η x y = const (R.hom.app _ y) := by
  have h0 : lift (const (v 1)) (𝟙 (L.obj.homSpace x y)) =
      lift (const (v 1)) (𝟙 _) ≫ ((const (v 1) : Δ[1] ⟶ Δ[1]) ▷ _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h : lift (const (v 1)) (𝟙 (L.obj.homSpace x y)) ≫ pathMap x y = const y := by
    rw [h0, Category.assoc, const_whiskerRight_uncurry_snd, comp_const]
  have h1 : lift (const (v 1)) (const y) =
      (const y : L.obj.homSpace x y ⟶ _) ≫ lift (const (v 1)) (𝟙 _) := by
    simp [comp_lift]
  rw [homotopyDiag, ← Category.assoc, comp_lift, lift_fst, h, h1, Category.assoc, hη, const_comp]

/-- The comparison map of a homotopy, `f ↦ (t ↦ η(t, f(t)))`. -/
noncomputable def homotopyMap (R : L ⟶ S) (η : Δ[1] ⊗ L.obj ⟶ S.obj)
    (hη : lift (const (v 1)) (𝟙 _) ≫ η = R.hom) (x y : L.obj _⦋0⦌) :
    L.obj.homSpace x y ⟶ S.obj.homSpace (homotopySrc η x) (R.hom.app _ y) :=
  pullback.lift (curry (homotopyDiag η x y)) (stdSimplex.isTerminalObj₀.from _) (by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, comp_const]
    rw [← lift_const_uncurry', uncurry_curry, lift_const_homotopyDiag_zero]
  · simp only [Category.assoc, lift_snd, comp_const]
    rw [← lift_const_uncurry', uncurry_curry, lift_const_homotopyDiag_one R η hη])

theorem homotopyMap_fst (R : L ⟶ S) (η : Δ[1] ⊗ L.obj ⟶ S.obj)
    (hη : lift (const (v 1)) (𝟙 _) ≫ η = R.hom) (x y : L.obj _⦋0⦌) :
    homotopyMap R η hη x y ≫
      (pullback.fst _ _ : S.obj.homSpace (homotopySrc η x) (R.hom.app _ y) ⟶ _) =
      curry (homotopyDiag η x y) :=
  pullback.lift_fst _ _ _

/-- The Yoneda comparison of a homotopy `η : Δ[1] ⊗ L ⟶ S` ending at `R`, at the point
`u = η(-, x)`: the map is `f ↦ η(t, f(t))` and the 2-simplices are `η` on the 2-simplex
`(0, 0) ⟶ (1, 0) ⟶ (1, 1)` of `Δ[1] ⊗ Δ[1]`, with faces `u`, `R(f)` and the diagonal. -/
noncomputable def yonedaComparisonOfHomotopy (R : L ⟶ S) (η : Δ[1] ⊗ L.obj ⟶ S.obj)
    (hη : lift (const (v 1)) (𝟙 _) ≫ η = R.hom) (x : L.obj _⦋0⦌) :
    QCat.YonedaComparison R (homotopyEdge R η hη x) where
  map y := homotopyMap R η hη x y
  witness y := (stairs ▷ _) ≫ (α_ _ _ _).hom ≫ (Δ[1] ◁ pathMap x y) ≫ η
  witness_δ₂ y := by
    rw [← comp_whiskerRight_assoc, δ₂_comp_stairs, reassoc_of% lift_whiskerRight_assoc_whiskerLeft,
      const_whiskerRight_uncurry_fst]
    change _ = fst _ _ ≫ yonedaEquiv.symm (yonedaEquiv (lift (𝟙 Δ[1]) (const x) ≫ η))
    rw [Equiv.symm_apply_apply, ← Category.assoc, comp_lift, Category.comp_id, comp_const]
  witness_δ₀ y := by
    rw [← comp_whiskerRight_assoc, δ₀_comp_stairs, reassoc_of% lift_whiskerRight_assoc_whiskerLeft,
      id_whiskerRight, Category.id_comp, ← hη]
    rw [comp_const, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
    rfl
  witness_δ₁ y := by
    rw [← comp_whiskerRight_assoc, δ₁_comp_stairs, reassoc_of% lift_whiskerRight_assoc_whiskerLeft,
      id_whiskerRight, Category.id_comp, Category.comp_id]
    refine Eq.trans ?_ (uncurry_natural_left _ _)
    erw [homotopyMap_fst]
    rw [uncurry_curry]

/-- Characterisation: the comparison of a homotopy `η` sends a vertex `f` of `Hom_L(x, y)` to the
diagonal `t ↦ η(t, f(t))`. -/
theorem edgeOf_map_yonedaComparisonOfHomotopy (R : L ⟶ S) (η : Δ[1] ⊗ L.obj ⟶ S.obj)
    (hη : lift (const (v 1)) (𝟙 _) ≫ η = R.hom) (x y : L.obj _⦋0⦌)
    (f : (L.obj.homSpace x y) _⦋0⦌) :
    homSpace.edgeOf (((yonedaComparisonOfHomotopy R η hη x).map y).app _ f) =
      yonedaEquiv (lift (𝟙 Δ[1]) (yonedaEquiv.symm (homSpace.edgeOf f)) ≫ η) := by
  have h1 : yonedaEquiv.symm (homSpace.edgeOf f) = lift (𝟙 Δ[1]) (const f) ≫ pathMap x y := by
    rw [homSpace.edgeOf, Equiv.symm_apply_apply]
    exact (lift_const_uncurry _ f).symm
  have h2 : (pullback.fst _ _ : S.obj.homSpace (homotopySrc η x) (R.hom.app _ y) ⟶ _).app _
      ((homotopyMap R η hη x y).app _ f) = (curry (homotopyDiag η x y)).app _ f := by
    rw [← homotopyMap_fst R η hη x y]
    rfl
  rw [h1, homSpace.edgeOf]
  congr 1
  erw [h2]
  refine (lift_const_uncurry (curry (homotopyDiag η x y)) f).symm.trans ?_
  rw [uncurry_curry, homotopyDiag, ← Category.assoc, comp_lift, lift_fst]

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- A morphism of `B(ℤ/2)` as an element of `ℤ/2`. -/
abbrev homZ2 {a b : SingleObj Z2} (m : a ⟶ b) : Z2 := m

/-- The functor `[1] × B(ℤ/2) ⥤ B(ℤ/2)` of the natural transformation `1 ⟹ 1` with component the
generator `τ` (central, as `ℤ/2` is abelian): `(i ≤ j, m) ↦ τ^{j - i} m`. -/
def twist : ULift.{0} (Fin 2) × SingleObj Z2 ⥤ SingleObj Z2 where
  obj _ := SingleObj.star Z2
  map {a b} φ := Multiplicative.ofAdd (((b.1.down : ℕ) - (a.1.down : ℕ) : ℕ) : ZMod 2) *
    homZ2 φ.2
  map_id a := by
    change Multiplicative.ofAdd (((a.1.down : ℕ) - (a.1.down : ℕ) : ℕ) : ZMod 2) * (1 : Z2) = 1
    simp
  map_comp {a b c} φ ψ := by
    have hab : (a.1.down : ℕ) ≤ b.1.down := φ.1.down.down
    have hbc : (b.1.down : ℕ) ≤ c.1.down := ψ.1.down.down
    change Multiplicative.ofAdd (((c.1.down : ℕ) - a.1.down : ℕ) : ZMod 2) * homZ2 (φ.2 ≫ ψ.2) =
      (Multiplicative.ofAdd (((c.1.down : ℕ) - b.1.down : ℕ) : ZMod 2) * homZ2 ψ.2) *
      (Multiplicative.ofAdd (((b.1.down : ℕ) - a.1.down : ℕ) : ZMod 2) * homZ2 φ.2)
    rw [← Nat.sub_add_sub_cancel hbc hab, Nat.cast_add, ofAdd_add]
    change _ * (homZ2 ψ.2 * homZ2 φ.2) = _
    ac_rfl

/-- `N(C) × N(D) ⟶ N(C × D)`. -/
def nerveProd (C D : Type) [Category.{0} C] [Category.{0} D] :
    nerve C ⊗ nerve D ⟶ nerve (C × D) where
  app _ := ↾fun p => p.1.prod' p.2
  naturality _ _ _ := rfl

/-- The homotopy `Δ[1] ⊗ N B(ℤ/2) ⟶ N B(ℤ/2)` of `twist`, from the identity to the identity. -/
noncomputable def twistNerve : (Δ[1] : SSet.{0}) ⊗ nerve (SingleObj Z2) ⟶ nerve (SingleObj Z2) :=
  ((stdSimplex.isoNerve.{0} 1).hom ▷ _) ≫ nerveProd _ _ ≫ nerveMap twist

/-- The ∞-category `N B(ℤ/2)`. -/
abbrev qZ2 : QCat.{0} := ⟨nerve (SingleObj Z2), inferInstance⟩

/-- The vertex of `N B(ℤ/2)`. -/
abbrev starZ2 : qZ2.obj _⦋0⦌ := nerveEquiv.symm (SingleObj.star Z2)

theorem twistNerve_one : lift (const (v 1)) (𝟙 _) ≫ twistNerve = (𝟙 qZ2 : qZ2 ⟶ qZ2).hom := by
  ext n σ
  obtain ⟨⟨k⟩⟩ := n
  refine ComposableArrows.ext (fun _ => rfl) (fun i hi => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact one_mul (homZ2 (σ.map' i (i + 1)))

/-- The Yoneda comparison (7.10.12.2) of the identity of the nerve of the group `ℤ/2` (a
one-object groupoid, not thin) at its vertex `∗` and the non-identity point `u = τ : ∗ ⟶ ∗`
(the generator): `Hom(∗, ∗) ⟶ Hom(∗, ∗)` is `f ↦ τ f`, with the nerve 2-simplices `(τ, f)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-canonical-comparison-map-hom-l-c-x-y-r-map-x-y. -/
noncomputable def yonedaComparisonZ2 :
    QCat.YonedaComparison (𝟙 qZ2) (homotopyEdge (𝟙 qZ2) twistNerve twistNerve_one starZ2) :=
  yonedaComparisonOfHomotopy _ _ _ _

/-- Characterisation (Yoneda formula, computed): for `R = 1` on the nerve of `ℤ/2` and
`u = τ`, the comparison sends `f ∈ Hom(∗, ∗)` to `τ f`. -/
theorem yonedaComparisonZ2_edgeOf_map (f : (qZ2.obj.homSpace starZ2 starZ2) _⦋0⦌) :
    homZ2 ((homSpace.edgeOf ((yonedaComparisonZ2.map starZ2).app _ f) :
      ComposableArrows (SingleObj Z2) 1).map' 0 1) =
      Multiplicative.ofAdd 1 *
        homZ2 ((homSpace.edgeOf f : ComposableArrows (SingleObj Z2) 1).map' 0 1) := by
  have h := edgeOf_map_yonedaComparisonOfHomotopy (𝟙 qZ2) twistNerve twistNerve_one starZ2 starZ2 f
  erw [yonedaComparisonZ2, h, yonedaEquiv_comp]
  rfl

/-- Non-instance (`u ≠ 1`): the comparison of `yonedaComparisonZ2` is not `R = 1` on mapping
spaces: it moves every vertex `f` of `Hom(∗, ∗)`. -/
theorem yonedaComparisonZ2_edgeOf_map_ne (f : (qZ2.obj.homSpace starZ2 starZ2) _⦋0⦌) :
    homSpace.edgeOf ((yonedaComparisonZ2.map starZ2).app _ f) ≠ homSpace.edgeOf f := by
  intro h
  have h' := yonedaComparisonZ2_edgeOf_map f
  rw [h] at h'
  exact absurd (mul_right_cancel (h'.symm.trans (one_mul _).symm)) (by decide)

end Homotopy

end SSet.MappingSpaceSanity
