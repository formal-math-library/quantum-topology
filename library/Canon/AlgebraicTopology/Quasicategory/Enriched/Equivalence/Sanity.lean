import Canon.AlgebraicTopology.Quasicategory.Enriched.Equivalence
import Canon.AlgebraicTopology.Quasicategory.Enriched.FunctorSpace.Sanity
import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.CorepresentedFunctor
import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.FunctorSpace
import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.SegalCondition
import Canon.Lemmas.FoundationalLemmas.PlanarModules.OrderedMonoidOperators

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.EquivalenceSanity

variable {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}

/-- Every edge is coCartesian for an identity map. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ
        fac_left := sq.w.symm.trans (Category.comp_id _)
        fac_right := Category.comp_id _ }⟩⟩

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
theorem toHom_comp_proj {A S C : SSet.{u}} {f : A ⟶ S} {p : C ⟶ S}
    (v : (relativeFunctorSpace f p) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ p = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map p) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- For `V = *` the functor of a V-∞-category is the structure map of `Δ_Sᵒᵖ`. -/
theorem toHom_terminal (C : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})) :
    C.toHom = operatorsOnSpace C.obj :=
  (Category.comp_id _).symm.trans (toHom_comp_proj C.alg.1)

/-- For `V = *` a V-functor is determined by its map of spaces of objects. -/
theorem hom_ext_terminal {C D : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})} {F G : C.Hom D}
    (h : F.map = G.map) : F = G := by
  obtain ⟨m, t, _, _, ht⟩ := F
  obtain ⟨m', t', _, _, ht'⟩ := G
  obtain rfl : m = m' := h
  obtain rfl : t = t' := (Category.comp_id t).symm.trans (ht.trans (ht'.symm.trans
    (Category.comp_id t')))
  rfl

/-- A map of discrete simplicial sets is the same map in every degree. -/
theorem const_hom_app {X Y : Type u}
    (g : ((Functor.const SimplexCategoryᵒᵖ).obj X : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Y)
    (n : SimplexCategoryᵒᵖ) (x : X) : g.app n x = g.app (op ⦋0⦌) x := by
  have h := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ n.unop 0).op x
  exact h.symm

/-- The identity of `N(Δᵒᵖ)` is a planar ∞-operad. -/
theorem isPlanarInfinityOperad_id : IsPlanarInfinityOperad (𝟙 deltaOpNerve.{u}) := by
  refine ⟨MorphismProperty.rlp_of_isIso _ _, ?_, ?_, ?_⟩
  · intro x g _ hg
    exact ⟨g, hg, rfl, isCocartesianEdge_id g⟩
  · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h0 hτ hδ
    exact ⟨τ₀, by simpa only [Category.comp_id] using h0, by simp only [Category.comp_id],
      fun i => ⟨τ i, by simpa only [Category.comp_id] using hτ i, by simp only [Category.comp_id],
        hδ i⟩⟩
  · intro n c hc
    refine ⟨deltaOpVertex n, deltaOpRho n, rfl, fun i => ⟨?_, ?_, rfl, isCocartesianEdge_id _⟩⟩
    · apply ULift.ext
      exact ComposableArrows.ext₀ rfl
    · refine Eq.trans ?_ (hc i).symm
      apply ULift.ext
      exact ComposableArrows.ext₀ rfl

/-- The unit section `𝟙 : Δᵒᵖ → Δᵒᵖ` of the terminal monoidal ∞-category `V = *`. Degenerate. -/
def idUnit : MonoidalUnitSection (𝟙 deltaOpNerve.{u}) :=
  ⟨𝟙 _, Category.comp_id _, fun _ => isCocartesianEdge_id _⟩

/-- The two-point discrete space `{a, b}`. -/
abbrev twoPoint : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The empty space. -/
abbrev emptySet : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}

/-- The one-point discrete space. -/
abbrev pointSet : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{u + 1}

/-- `E_{a,b}` for `V = *`. -/
def twoPointCat : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u}) := trivialCategory idUnit twoPoint

/-- `E_*` for `V = *`. -/
def pointCat : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u}) := trivialCategory idUnit pointSet

/-- `E_∅` for `V = *`. -/
def emptyCat : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u}) := trivialCategory idUnit emptySet

/-- The map of discrete spaces induced by a function. -/
def constMap {X Y : Type u} (g : X → Y) :
    ((Functor.const SimplexCategoryᵒᵖ).obj X : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Y :=
  (Functor.const SimplexCategoryᵒᵖ).map (↾g)

/-- For `V = *` every map of spaces of objects is a V-functor. -/
def terminalHomOf (C D : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})) (f : C.obj ⟶ D.obj) :
    C.Hom D where
  map := f
  trans := fst _ _ ≫ operatorsOnSpace C.obj
  trans_zero := by rw [ι₀_fst_assoc, toHom_terminal]
  trans_one := by rw [ι₁_fst_assoc, toHom_terminal D]; rfl
  trans_over := Category.comp_id _

/-- The V-functor `E_n → E_{a,b}` with object map `s`. -/
def homOfSeq {n : ℕ} (s : Fin (n + 1) → ULift.{u} Bool) :
    (finTrivialCategory idUnit n).Hom twoPointCat :=
  terminalHomOf _ _ (constMap fun i => s i.down)

/-- The point of `ι_nE_{a,b}` (`V = *`) with object map `s`, as a degenerate `k`-simplex. -/
def equivalenceOfSeq {n : ℕ} (k : ℕ) (s : Fin (n + 1) → ULift.{u} Bool) :
    ((EquivalenceSpaces idUnit twoPointCat.{u}).obj (op ⦋n⦌)) _⦋k⦌ :=
  ComplementaryLemmas.FunctorSpaceSanity.familyOf (finTrivialCategory idUnit n) twoPointCat
    (fst _ _ ≫ constMap fun i => s i.down)

/-- The V-functor `E_* → E_{a,b}` picking `a`. -/
def pointToTwoPoint : pointCat.{u}.Hom twoPointCat :=
  terminalHomOf _ _ (constMap fun _ => ULift.up false)

/-- The V-functor `E_∅ → E_{a,b}`. -/
def emptyToTwoPoint : emptyCat.{u}.Hom twoPointCat :=
  terminalHomOf _ _ (constMap fun x => PEmpty.elim x)

/-- The vertex named by a functor `F` names `F`. -/
theorem toHom_ofHom {A B C : SSet.{u}} {f : A ⟶ B} {p : C ⟶ B} (F : A ⟶ C) (hF : F ≫ p = f) :
    relativeFunctorSpace.toHom (relativeFunctorSpace.ofHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, relativeFunctorSpace.ofHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- The algebra named by `F` has functor `F`. -/
theorem enrichedCategoriesOn_ofHom_toHom (S : SSet.{u}) (F : operatorsOn S ⟶ V)
    (hF : F ≫ q = operatorsOnSpace S)
    (hI : ∀ e, IsPlanarInertEdge (operatorsOnSpace S) e → IsPlanarInertEdge q (F.app _ e)) :
    relativeFunctorSpace.toHom (enrichedCategoriesOn.ofHom S F hF hI).1 = F :=
  toHom_ofHom F hF

/-- `E_S` is the composite `Δ_Sᵒᵖ → Δᵒᵖ → V^⊗` through the unit; fails if `E_S` is not built on
`S` or not from the unit. -/
theorem trivialCategory_toHom (I : MonoidalUnitSection q) (S : SSet.{u}) [S.KanComplex] :
    (trivialCategory I S).toHom = operatorsOnSpace S ≫ I.sec :=
  toHom_ofHom (operatorsOnSpace S ≫ I.sec) (by rw [Category.assoc, I.sec_comp, Category.comp_id]; rfl)

/-- Every edge of `Δ_Sᵒᵖ`, active ones included, goes to a coCartesian edge in `E_S` (its
composition maps `I ⊗ I → I` are equivalences); fails if `I_V` is an arbitrary algebra. -/
theorem trivialCategory_isCocartesian (I : MonoidalUnitSection q) (S : SSet.{u}) [S.KanComplex]
    (e : (operatorsOn S) _⦋1⦌) : IsCocartesianEdge q ((trivialCategory I S).toHom.app _ e) := by
  rw [trivialCategory_toHom]
  exact I.isCocartesian _

/-- `E_∅` has no objects, for every `V`; fails if `E_S` has a fixed space of objects. -/
theorem isEmpty_trivialCategory_empty (I : MonoidalUnitSection q) :
    IsEmpty ((trivialCategory I emptySet.{u}).obj _⦋0⦌) :=
  ⟨fun x => PEmpty.elim x⟩

/-- `E_1` has exactly two objects. -/
theorem natCard_finTrivialCategory_one (I : MonoidalUnitSection q) :
    Nat.card ((finTrivialCategory I 1).obj _⦋0⦌) = 2 := by
  show Nat.card (ULift.{u} (Fin 2)) = 2
  simp

/-- Restricting the equivalence `a → b` of `E_{a,b}` along `d¹ : [0] → [1]` gives `a`. -/
theorem precompTrivial_twoPoint :
    (CategoricalAlgebraOnSpace.Hom.precompTrivial idUnit
      (constMap fun i : ULift.{u} (Fin 1) => ULift.up ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
        i.down)) (homOfSeq ![ULift.up false, ULift.up true])).map.app (op ⦋0⦌) (ULift.up 0) =
      ULift.up false :=
  rfl

/-- `E_∅` has no equivalences. -/
theorem isEmpty_equivalence_empty (I : MonoidalUnitSection q) :
    IsEmpty ((trivialCategory I emptySet.{u}).Equivalence I) :=
  ⟨fun G => PEmpty.elim (G.map.app (op ⦋0⦌) (ULift.up 0))⟩

/-- `E_{a,b}` (`V = *`) has an equivalence from `a` to `b`; fails if an equivalence is a
V-functor out of `E_0` (an object). -/
theorem equivalence_twoPoint_endpoints :
    ∃ G : twoPointCat.{u}.Equivalence idUnit, G.map.app (op ⦋0⦌) (ULift.up 0) = ULift.up false ∧
      G.map.app (op ⦋0⦌) (ULift.up 1) = ULift.up true :=
  ⟨homOfSeq ![ULift.up false, ULift.up true], rfl, rfl⟩

/-- The points of `ι_nC` are the V-functors `E_n → C`, and `φ : [m] → [n]` restricts them along
`E_φ`. Fails if level `n` is `Map(E_{n-1}, C)` or if `φ` acts through another map of the objects. -/
theorem pointEquiv_map (I : MonoidalUnitSection q) (C : CategoricalAlgebraOnSpace q) {m n : ℕ}
    (φ : ⦋m⦌ ⟶ ⦋n⦌) (x : ((EquivalenceSpaces I C).obj (op ⦋n⦌)) _⦋0⦌) :
    ComplementaryLemmas.functorSpace.pointEquiv (finTrivialCategory I m) C
        (((EquivalenceSpaces I C).map φ.op).app _ x) =
      CategoricalAlgebraOnSpace.Hom.precompTrivial I (ComplementaryLemmas.finMap φ)
        (ComplementaryLemmas.functorSpace.pointEquiv (finTrivialCategory I n) C x) :=
  ComplementaryLemmas.vFunctor_ext rfl rfl

/-- For `V = *` the space `ι_0E_S` is `S` itself, with its paths and higher cells. Fails if the
spaces of equivalences have the right points but are discrete or contractible. -/
theorem nonempty_zero_iso (I : MonoidalUnitSection (𝟙 deltaOpNerve.{u})) (S : SSet.{u})
    [S.KanComplex] : Nonempty ((EquivalenceSpaces I (trivialCategory I S)).obj (op ⦋0⦌) ≅ S) :=
  ComplementaryLemmas.FunctorSpaceSanity.nonempty_functorSpace_iso_obj
    (P := finTrivialCategory I 0) (IsTerminal.ofUniqueHom
      (fun _ => { app := fun _ => ↾fun _ => ULift.up 0 })
      fun _ _ => by ext; exact ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)) _

/-- If `V` is an ∞-category over `Δᵒᵖ`, then every `ι_nC` is a Kan complex. -/
theorem kanComplex_equivalenceSpaces [InnerFibration q] (I : MonoidalUnitSection q)
    (C : CategoricalAlgebraOnSpace q) (n : SimplexCategoryᵒᵖ) :
    ((EquivalenceSpaces I C).obj n).KanComplex :=
  ComplementaryLemmas.kanComplex_functorSpace _ C

/-- For `E_∅` no level of `ι_•` has a point. -/
theorem isEmpty_point_of_empty (I : MonoidalUnitSection q) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    IsEmpty (((EquivalenceSpaces I (trivialCategory I emptySet.{u})).obj (op ⦋n⦌)).obj k) :=
  ⟨fun x => PEmpty.elim ((ComplementaryLemmas.FunctorFamily.map x).app (op ⦋0⦌)
    (ULift.up 0, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ k.unop 0)))⟩

/-- `ιE_∅` is empty. -/
theorem isEmpty_classifyingSpace_of_empty (I : MonoidalUnitSection q) :
    IsEmpty ((EquivalenceSpaces.classifyingSpace I (trivialCategory I emptySet.{u})) _⦋0⦌) :=
  isEmpty_point_of_empty I 0 _

/-- `ιE_{a,b}` has the edge `(a, b)` from `a` to `b`; fails if `ιC` is `ι_0C` (discrete). -/
theorem classifyingSpace_twoPoint_edge :
    (EquivalenceSpaces.classifyingSpace idUnit twoPointCat.{u}).δ 1
        (equivalenceOfSeq 1 ![ULift.up false, ULift.up true]) =
      equivalenceOfSeq 0 (fun _ => ULift.up false) ∧
    (EquivalenceSpaces.classifyingSpace idUnit twoPointCat.{u}).δ 0
        (equivalenceOfSeq 1 ![ULift.up false, ULift.up true]) =
      equivalenceOfSeq 0 (fun _ => ULift.up true) := by
  refine ⟨ComplementaryLemmas.FunctorSpaceSanity.family_ext ?_,
    ComplementaryLemmas.FunctorSpaceSanity.family_ext ?_⟩ <;>
  · ext k ⟨⟨i⟩, t⟩
    fin_cases i
    rfl

section UnderlyingSpaces

open InfinityCat FoundationalLemmas.PlanarModules
open SSet.Truncated (HomotopyCategory)

/-- Every point of `U(x)` comes from a morphism from `∅` to `x`. Fails if `U` is any functor to
spaces, such as the constant one. -/
theorem nonempty_edge_of_point {W : SSet.{u + 1}} {r : W ⟶ deltaOpNerve.{u + 1}} [W.Quasicategory]
    (U : UnderlyingSpaceData r) (x : W _⦋0⦌)
    (p : Edge kanComplexNerve.point (U.right.app _ x)) : Nonempty (Edge U.empty.1 x) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨g, -⟩ := U.isUniversal.exists_compStruct p
  exact ⟨g⟩

variable {W : SSet.{u + 1}} {r : W ⟶ deltaOpNerve.{u + 1}}

/-- `U(x)` has a point exactly when there is a morphism from `∅` to `x`. -/
theorem nonempty_point_iff [W.Quasicategory] (U : UnderlyingSpaceData r) (x : W _⦋0⦌) :
    Nonempty (Edge kanComplexNerve.point (U.right.app _ x)) ↔ Nonempty (Edge U.empty.1 x) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  refine ⟨fun ⟨p⟩ => nonempty_edge_of_point U x p, fun ⟨g⟩ => ?_⟩
  obtain ⟨p, -⟩ := exists_compStruct U.point (g.map U.right)
  exact ⟨p⟩

/-- Up to homotopy the points of `U(X_1, …, X_n)` are the families of points of the `U(X_i)`. -/
theorem bijective_point_components [W.Quasicategory] (hr : IsPlanarInfinityOperad r)
    (U : UnderlyingSpaceData r) {n : ℕ} {x : W _⦋0⦌} (hx : r.app _ x = deltaOpVertex n)
    {y : Fin n → W _⦋0⦌} (e : ∀ i, Edge x (y i))
    (he : ∀ i, r.app _ (e i).edge = deltaOpRho n i ∧ IsCocartesianEdge r (e i).edge) :
    Function.Bijective fun (p : HomotopyCategory.mk
      (V := (truncation 2).obj infinityCategoryOfSpaces.{u}) kanComplexNerve.point ⟶
        HomotopyCategory.mk (U.right.app _ x)) (i : Fin n) =>
          p ≫ HomotopyCategory.homMk ((e i).map U.right).toTruncated :=
  have := quasicategory_infinityCategoryOfSpaces.{u}
  ComplementaryLemmas.bijective_components_of_isUniversalArrow hr U.empty.2 U.isUniversal hx e he

/-- A category over `Δᵒᵖ`, as a simplicial set over `Δᵒᵖ`. -/
def nerveOver {J : Type (u + 1)} [Category.{u} J] (π : J ⥤ SimplexCategoryᵒᵖ) :
    (nerve J : SSet.{u + 1}) ⟶ deltaOpNerve.{u + 1} where
  app _ := ↾fun F => ULift.up (F ⋙ π)

/-- For an ordinary category over `Δᵒᵖ` with an object `e` over `[0]`, the functor `U` has the sets
of morphisms from `e` as discrete values. -/
def underlyingOfCategory {J : Type (u + 1)} [Category.{u} J] (π : J ⥤ SimplexCategoryᵒᵖ) (e : J)
    (he : π.obj e = op ⦋0⦌) : UnderlyingSpaceData (nerveOver π) :=
  have h := ComplementaryLemmas.exists_isUniversalArrow_discrete (coyoneda.obj (op e)) e (𝟙 e)
    fun _ => ⟨fun f g h => (Category.id_comp f).symm.trans (h.trans (Category.id_comp g)),
      fun f => ⟨f, Category.id_comp f⟩⟩
  { empty := ⟨nerveEquiv.symm e, ULift.ext _ _ (ComposableArrows.ext₀ he)⟩
    right := nerveMap (coyoneda.obj (op e)) ≫ discreteMap
    point := h.choose
    isUniversal := h.choose_spec }

/-- The points of `U_*C(x_0, …, x_n)` come from the morphisms from `∅` to `C(x_0, …, x_n)`. Fails if
`U_*C` is not `U` after `C`. -/
theorem nonempty_point_underlying_iff [W.Quasicategory] (U : UnderlyingSpaceData r)
    (C : CategoricalAlgebraOnSpace r) (x : (operatorsOn C.obj) _⦋0⦌) :
    Nonempty (Edge kanComplexNerve.point ((C.underlying U).app _ x)) ↔
      Nonempty (Edge U.empty.1 (C.toHom.app _ x)) :=
  nonempty_point_iff U _

/-- The transformation of a V-functor `F : C → D` goes from `U_*C` to `f^*(U_*D)`. Fails if the
two are exchanged. -/
theorem hom_underlying_ends (U : UnderlyingSpaceData r) {C D : CategoricalAlgebraOnSpace r}
    (F : C.Hom D) : ι₀ ≫ F.underlying U = C.underlying U ∧
      ι₁ ≫ F.underlying U = operatorsOnSpaceMap F.map ≫ D.underlying U :=
  ⟨congrArg (· ≫ U.right) F.trans_zero, congrArg (· ≫ U.right) F.trans_one⟩

/-- `Δᵒᵖ` in the next universe. -/
abbrev LargeDeltaOp : Type 1 := InducedCategory SimplexCategoryᵒᵖ (ULift.down.{1})

/-- `N(Δᵒᵖ)` as the nerve of `Δᵒᵖ` in the next universe. -/
def deltaOpIso : deltaOpNerve.{1} ≅ nerve LargeDeltaOp where
  hom := { app := fun _ => ↾fun F => F.down ⋙
    { obj := ULift.up, map := fun f => ⟨f⟩ } }
  inv := { app := fun _ => ↾fun F => ULift.up (F ⋙ inducedFunctor _) }

/-- For `V = *` there is a functor `U`. Degenerate. -/
theorem nonempty_underlying_terminal : Nonempty (UnderlyingSpaceData (𝟙 deltaOpNerve.{1})) := by
  have := quasicategory_infinityCategoryOfSpaces.{0}
  have : deltaOpNerve.{1}.Quasicategory := quasicategory_of_iso deltaOpIso.symm
  let U := underlyingOfCategory (inducedFunctor _ : LargeDeltaOp ⥤ SimplexCategoryᵒᵖ)
    (ULift.up (op ⦋0⦌)) rfl
  have h := ComplementaryLemmas.isUniversalArrow_comp (e₁ := U.point) (e := U.point) U.isUniversal
    (RepresentableExamples.isUniversalArrow_iso deltaOpIso (deltaOpVertex 0))
  have s : Edge.CompStruct U.point ((Edge.id U.empty.1).map U.right) U.point := by
    rw [Edge.map_id]
    exact Edge.CompStruct.compId U.point
  exact ⟨⟨⟨deltaOpVertex 0, rfl⟩, deltaOpIso.hom ≫ U.right, U.point, h s⟩⟩

/-- For `V = *` all spaces `U_*C(x_0, …, x_n)` have a point. -/
theorem nonempty_point_underlying_terminal (U : UnderlyingSpaceData (𝟙 deltaOpNerve.{1}))
    (C : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{1})) (x : (operatorsOn C.obj) _⦋0⦌) :
    Nonempty (Edge kanComplexNerve.point ((C.underlying U).app _ x)) := by
  have : deltaOpNerve.{1}.Quasicategory := quasicategory_of_iso deltaOpIso.symm
  rw [nonempty_point_underlying_iff, show U.empty.1 = deltaOpVertex 0 from U.empty.2]
  let z := C.toHom.app (op ⦋0⦌) x
  exact ⟨Edge.mk (ULift.up (ComposableArrows.mk₁ (X₀ := op ⦋0⦌) (X₁ := z.down.obj 0)
    (SimplexCategory.const (z.down.obj 0).unop ⦋0⦌ 0).op))
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl)) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))⟩

variable (P : Type) [Monoid P] [PartialOrder P] [MulLeftMono P] [MulRightMono P]

/-- The category of operators `V^⊗` of an ordered monoid `V = P`. -/
abbrev OrderedOperators : Type 1 :=
  InducedCategory (OrderedElements (operatorsFunctor P)) (ULift.down.{1})

/-- Its projection to `Δᵒᵖ`. -/
abbrev orderedOver : OrderedOperators P ⥤ SimplexCategoryᵒᵖ :=
  inducedFunctor _ ⋙ OrderedElements.π _

/-- For `V` an ordered monoid, `U` sends `p` to the point or to the empty space. -/
def underlyingOfOrdered : UnderlyingSpaceData (nerveOver (orderedOver P)) :=
  underlyingOfCategory _ (ULift.up ⟨op ⦋0⦌, fun _ => 1⟩) rfl

/-- For `V` an ordered monoid, `U(p_1, …, p_n)` has a point exactly when `1 ≤ p_i` for all `i`: it is
the product of the `Map(I, p_i)`. -/
theorem nonempty_point_ordered_iff (U : UnderlyingSpaceData (nerveOver (orderedOver P))) {n : ℕ}
    (p : Fin n → P) : Nonempty (Edge kanComplexNerve.point (U.right.app _
      (nerveEquiv.symm (ULift.up ⟨op ⦋n⦌, p⟩)))) ↔ ∀ i, 1 ≤ p i := by
  refine (nonempty_point_iff U _).trans ?_
  have hU := congrArg (fun x => x.down.obj 0) U.empty.2
  obtain ⟨⟨⟨b, v⟩⟩, hz⟩ := nerveEquiv.symm.surjective U.empty.1
  rw [← hz] at hU ⊢
  obtain rfl : b = op ⦋0⦌ := hU
  obtain rfl : v = fun _ => 1 := funext fun i => i.elim0
  rw [nerve.homEquiv.nonempty_congr]
  exact ⟨fun ⟨f⟩ i => (congrFun (MonoidBar.barMap_one _) _).symm.le.trans (f.hom.2 i),
    fun hp => ⟨⟨⟨(SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op, fun j =>
      (congrFun (MonoidBar.barMap_one _) j).le.trans (hp j)⟩⟩⟩⟩

/-- For an ordered monoid with an element that is not above `1`, such as `ℤ`, the constant functor
at the point is not `U`. -/
theorem right_ne_const (U : UnderlyingSpaceData (nerveOver (orderedOver P))) {p : P}
    (hp : ¬ 1 ≤ p) : U.right ≠ SSet.const kanComplexNerve.point := fun h => by
  refine hp ((nonempty_point_ordered_iff P U fun _ : Fin 1 => p).1 ?_ 0)
  rw [h]
  exact ⟨(Edge.id _).ofEq rfl (const_app_vertex _ _).symm⟩

end UnderlyingSpaces

/-- The point `G(0 → 1)` of an equivalence `G` from `X` to `Y` lies in `Map(I_V, C(X, Y))^eq`;
fails if the component is taken of a V-functor `E_1 → C` at the identity pair `(0, 0)`. -/
theorem isEquivalenceComponent_edge (I : MonoidalUnitSection q) (C : CategoricalAlgebraOnSpace q)
    (G : C.Equivalence I) (y : (operatorsOn (finTrivialCategory I 1).obj) _⦋0⦌)
    (hy : IsObjectPair y (ULift.up 0) (ULift.up 1)) :
    C.IsEquivalenceComponent I ((operatorsOnSpaceMap G.map).app _ y)
      (G.trans.app (op ⦋1⦌) ⟨(operatorsOn _).σ 0 y, yonedaEquiv (𝟙 Δ[1])⟩) := by
  set e := G.trans.app (op ⦋1⦌) ⟨(operatorsOn _).σ 0 y, yonedaEquiv (𝟙 Δ[1])⟩
  have h1 : V.δ 1 (V.σ 0 e) = e := SSet.δ_comp_σ_succ_apply (i := 0) (x := e)
  have h2 : V.δ 2 (V.σ 0 e) = V.σ 0 (V.δ 1 e) :=
    SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e
  exact ⟨G, y, V.σ 0 e, rfl, hy, by rw [h2, h1], h1, SSet.δ_comp_σ_self_apply (i := 0) (x := e)⟩

/-- The inclusion of `a` into `E_{a,b}` (`V = *`) is essentially surjective though not
surjective on objects; fails for surjectivity on objects. -/
theorem isEssSurj_pointToTwoPoint :
    pointToTwoPoint.{u}.IsEssSurj idUnit ∧
      ¬ ∀ y, ∃ x, pointToTwoPoint.{u}.map.app (op ⦋0⦌) x = y := by
  refine ⟨fun y => ⟨homOfSeq ![y, ULift.up false], PUnit.unit, rfl, rfl⟩, fun h => ?_⟩
  obtain ⟨x, hx⟩ := h (ULift.up true)
  exact Bool.false_ne_true (congrArg ULift.down hx)

/-- `E_∅ → E_{a,b}` is not essentially surjective; fails if the image condition is dropped. -/
theorem not_isEssSurj_emptyToTwoPoint : ¬ emptyToTwoPoint.{u}.IsEssSurj idUnit := fun h =>
  let ⟨_, x, _, _⟩ := h (ULift.up false)
  PEmpty.elim x

/-- `E_f` for the swap `f` of `{a, b}` (`V = *`) sends `a` to `b`; fails if `E_f` is not built on
`f`. -/
theorem trivialCategoryMap_swap :
    (trivialCategoryMap idUnit (constMap fun x : ULift.{u} Bool => ULift.up (!x.down))).map.app
      (op ⦋0⦌) (ULift.up false) = ULift.up true :=
  rfl

/-- `E^•` sends the coface `δ⁰ : [0] → [1]` to the V-functor `E_0 → E_1` picking the object `1`,
for every `V`; fails if `E^•` ignores or reverses `φ`. -/
theorem cosimplicialTrivialCategory_map_δ_zero (I : MonoidalUnitSection q) :
    (CategoricalAlgebraOnSpace.Hom.map ((cosimplicialTrivialCategory I).map
      (SimplexCategory.δ (0 : Fin 2)))).app (op ⦋0⦌) (ULift.up 0) = ULift.up 1 :=
  rfl

/-- With no objects there are no equivalence components, for every `V`. -/
theorem not_isEquivalenceComponent_empty (I : MonoidalUnitSection q)
    (x : (operatorsOn (trivialCategory I emptySet.{u}).obj) _⦋0⦌) (e : V _⦋1⦌) :
    ¬ (trivialCategory I emptySet.{u}).IsEquivalenceComponent I x e :=
  fun ⟨G, _⟩ => PEmpty.elim (G.map.app (op ⦋0⦌) (ULift.up 0))

/-- The coarse category on `{0, 1}` has two distinct isomorphic objects (the discrete one does
not): Mathlib's `Codiscrete`. -/
theorem codiscrete_zero_iso_one :
    (⟨0⟩ : Codiscrete (Fin 2)) ≠ ⟨1⟩ ∧ Nonempty ((⟨0⟩ : Codiscrete (Fin 2)) ≅ ⟨1⟩) :=
  ⟨by decide, ⟨default⟩⟩

section ZModels

open EnrichedBasicZ

/-- Non-degenerate (`V` non-trivial). -/
def zUnit : MonoidalUnitSection EnrichedBasicZ.qZ :=
  ⟨unitSection, unitSection_qZ, fun _ => isCocartesianEdge_elemProj _⟩

/-- The map `{a, b} → {0, 1}` of objects, `a ↦ 0`, `b ↦ 1`. -/
def boolToFin : (twoPoint.{0} : SSet.{0}) ⟶ (finTrivialCategory zUnit 1).obj :=
  constMap fun x => ULift.up (bif x.down then 1 else 0)

/-- Relabelling a simplex of `Δ_Sᵒᵖ` along `h` relabels its labels. -/
theorem label_operatorsOnSpaceMap {S T : SSet.{0}} (h : S ⟶ T) {k : SimplexCategoryᵒᵖ}
    (x : (operatorsOn S).obj k) (m : SimplexCategoryᵒᵖ) (g : m.unop ⟶ k.unop) (v) :
    ((operatorsOnSpaceMap h).app k x).1.2 m g v = (x.1.2 m g v).map (h.app m) :=
  rfl

/-- The potential `φ` at the labels of the vertex `(0, 1)` of `Δ_{E_1}ᵒᵖ` relabelled
along `h`. -/
theorem twoLabel_relabel (h : (finTrivialCategory zUnit 1).obj ⟶ enrichedBasicTwoPoint.{0})
    (j : Fin 2) :
    twoLabel potential ((operatorsOnSpaceMap h).app _
      ((operatorsOnSpaceMap boolToFin).app _ pairVertex)) 0 j =
      potential (h.app (op ⦋0⦌) (ULift.up j)) := by
  unfold twoLabel
  rw [label_operatorsOnSpaceMap, label_operatorsOnSpaceMap,
    pairVertex_label (ULift.ext _ _ (ComposableArrows.ext₀ rfl))]
  fin_cases j <;> rfl

/-- Relabelling every object as `a` sends `C_φ` to the unit algebra of `(ℤ, +)`. -/
theorem operatorsOnSpaceMap_a_twoObjectFunctor :
    operatorsOnSpaceMap (constMap fun _ : PUnit.{1} => twoPointA) ≫ twoObjectFunctor potential =
      operatorsOnSpace pointSet.{0} ≫ unitSection := by
  have ha : ∀ {k : SimplexCategoryᵒᵖ} (x : (operatorsOn pointSet.{0}).obj k) j,
      twoLabel potential
        ((operatorsOnSpaceMap (constMap fun _ : PUnit.{1} => twoPointA)).app k x) 0 j = 0 := by
    intro k x j
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (isSome_label x 0 j)
    change (((x.1.2 (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ k.unop 0)
      (elemVertex (x.1.1.down.obj 0) j)).map _).map potential).getD 0 = 0
    rw [hs]
    rfl
  ext k x
  apply ULift.ext
  apply simplex_eq
  · exact (liftSimplex_π _ _ _).trans rfl
  · refine (liftSimplex_obj_zero _ _ _).trans ?_
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j => ?_)))
    exact (congrArg₂ (· - ·) (ha x j) (ha x 0)).trans (sub_self 0)

/-- `E_*` in `V = (ℤ, +)`. -/
abbrev zPointCat : CategoricalAlgebraOnSpace EnrichedBasicZ.qZ := trivialCategory zUnit pointSet

/-- The inclusion `E_* → C_φ` of the object `a` in `V = (ℤ, +)`, with the constant transformation
at the unit (`C_φ(a, a) = 0`). Non-degenerate (`V` non-trivial, `C_φ` has two objects). -/
def zPointToA : zPointCat.Hom zTwoObjectCategoricalAlgebra where
  map := constMap fun _ => twoPointA
  trans := fst _ _ ≫ zPointCat.toHom
  trans_zero := by rw [ι₀_fst_assoc]
  trans_one := by
    rw [ι₁_fst_assoc, zTwoObjectCategoricalAlgebra_toHom, trivialCategory_toHom]
    exact operatorsOnSpaceMap_a_twoObjectFunctor.symm
  trans_over := by rw [Category.assoc, trivialCategory_toHom]; rfl

/-- Every equivalence `G : E_1 → C_φ` in `V = (ℤ, +)` has equal endpoints: its transformation at
the pair `(0, 1)` is a morphism over an identity of `Δᵒᵖ` from the unit `0 = E_1(0, 1)` to
`C_φ(G 0, G 1) = φ(G 1) - φ(G 0)`, and the fibres of `(ℤ, +)^⊗` are discrete. Fails if an
equivalence is any map of objects `{0, 1} → Ob C` (as it is for `V = *`). -/
theorem equivalence_zTwoObject_endpoints (G : zTwoObjectCategoricalAlgebra.Equivalence zUnit) :
    G.map.app (op ⦋0⦌) (ULift.up 0) = G.map.app (op ⦋0⦌) (ULift.up 1) := by
  let X := operatorsOn (finTrivialCategory zUnit 1).obj
  let y : X _⦋0⦌ := (operatorsOnSpaceMap boolToFin).app _ pairVertex
  let e : (X ⊗ Δ[1] : SSet.{0}) _⦋1⦌ := (X.σ 0 y, stdSimplex.edge 1 0 1 (by decide))
  let E := (G.trans.app _ e).down
  have h0 : (X ⊗ Δ[1] : SSet.{0}).δ 1 e = ι₀.app _ y :=
    Prod.ext (X.δ_comp_σ_succ_apply 0 y) (stdSimplex.ext _ _ fun j => by
      fin_cases j; rfl)
  have h1 : (X ⊗ Δ[1] : SSet.{0}).δ 0 e = ι₁.app _ y :=
    Prod.ext (X.δ_comp_σ_self_apply 0 y) (stdSimplex.ext _ _ fun j => by
      fin_cases j; rfl)
  have hE0 : ∀ j, (E.obj 0).2.1 j = 0 := by
    have hn := NatTrans.naturality_apply G.trans (SimplexCategory.δ (1 : Fin 2)).op e
    have hz : G.trans.app _ (ι₀.app _ y) = (finTrivialCategory zUnit 1).toHom.app _ y :=
      congrArg (fun φ => φ.app _ y) G.trans_zero
    have hw : (G.trans.app _ ((X ⊗ Δ[1] : SSet.{0}).δ 1 e)).down.obj 0 = E.obj 0 := by
      erw [hn]; rfl
    have h2 := hw.symm.trans ((congrArg (fun y => (G.trans.app _ y).down.obj 0) h0).trans
      (congrArg (fun y => y.down.obj 0) hz))
    rw [h2, trivialCategory_toHom]
    exact fun _ => rfl
  have hE1 : E.obj 1 = twoElem potential ((operatorsOnSpaceMap G.map).app _ y) := by
    have hn := NatTrans.naturality_apply G.trans (SimplexCategory.δ (0 : Fin 2)).op e
    have hz : G.trans.app _ (ι₁.app _ y) =
        zTwoObjectCategoricalAlgebra.toHom.app _ ((operatorsOnSpaceMap G.map).app _ y) :=
      congrArg (fun φ => φ.app _ y) G.trans_one
    have hw : (G.trans.app _ ((X ⊗ Δ[1] : SSet.{0}).δ 0 e)).down.obj 0 = E.obj 1 := by
      erw [hn]; rfl
    refine hw.symm.trans ((congrArg (fun y => (G.trans.app _ y).down.obj 0) h1).trans
      ((congrArg (fun y => y.down.obj 0) hz).trans ?_))
    rw [zTwoObjectCategoricalAlgebra_toHom]
    exact liftSimplex_obj_zero _ _ _
  have hov := congrArg (fun φ => φ.app _ e) G.trans_over
  simp only [NatTrans.comp_app] at hov
  have hc := Functor.congr_hom (congrArg ULift.down hov) (homOfLE (Fin.zero_le (1 : Fin 2)))
  have heq : E.obj 0 = E.obj 1 := elem_eq (𝟙 (E.obj 0)) (E.map (homOfLE (Fin.zero_le 1)))
    (Functor.congr_obj (congrArg ULift.down hov) 0 |>.trans
      (Functor.congr_obj (congrArg ULift.down hov) 1).symm) (by
    have h3 : (E.map (homOfLE (Fin.zero_le 1))).1 = eqToHom _ :=
      hc.trans (eqToHom_id_sandwich _ _)
    refine Eq.trans ?_ h3.symm
    simp)
  have h4 := hE0 1
  rw [heq, hE1] at h4
  change twoLabel potential ((operatorsOnSpaceMap G.map).app _ y) 0 1 -
    twoLabel potential ((operatorsOnSpaceMap G.map).app _ y) 0 0 = 0 at h4
  have h6 : potential (G.map.app (op ⦋0⦌) (ULift.up 1)) -
      potential (G.map.app (op ⦋0⦌) (ULift.up 0)) = 0 :=
    (congrArg₂ (· - ·) (twoLabel_relabel G.map 1) (twoLabel_relabel G.map 0)).symm.trans h4
  revert h6
  generalize G.map.app (op ⦋0⦌) (ULift.up 0) = a
  generalize G.map.app (op ⦋0⦌) (ULift.up 1) = b
  obtain ⟨(_ | _)⟩ := a <;> obtain ⟨(_ | _)⟩ := b <;> intro h
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

/-- In `V = (ℤ, +)` there is no equivalence from `a` to `b` in `C_φ` (`C_φ(a, b) = 1` is not the
unit), although `E_{a,b}` has one for `V = *` (`equivalence_twoPoint_endpoints`); fails if an
equivalence is any V-functor out of a two-object V-∞-category other than `E_1`. -/
theorem not_exists_equivalence_zTwoObject :
    ¬ ∃ G : zTwoObjectCategoricalAlgebra.Equivalence zUnit,
      G.map.app (op ⦋0⦌) (ULift.up 0) = twoPointA ∧ G.map.app (op ⦋0⦌) (ULift.up 1) = twoPointB :=
  fun ⟨G, ha, hb⟩ => Bool.false_ne_true
    (congrArg ULift.down (ha.symm.trans ((equivalence_zTwoObject_endpoints G).trans hb)))

/-- In `V = (ℤ, +)` the inclusion of `a` into `C_φ` is not essentially surjective: `b` is joined
by no equivalence to `a`. Fails if the condition `G(1) = F(x)` is dropped (the constant
equivalence at `b` would then do). -/
theorem not_isEssSurj_zPointToA : ¬ zPointToA.IsEssSurj zUnit := fun h => by
  obtain ⟨G, _, hG0, hG1⟩ := h twoPointB
  have h5 := hG0.symm.trans ((equivalence_zTwoObject_endpoints G).trans hG1)
  exact Bool.false_ne_true (congrArg ULift.down h5).symm

end ZModels

end SSet.EquivalenceSanity
