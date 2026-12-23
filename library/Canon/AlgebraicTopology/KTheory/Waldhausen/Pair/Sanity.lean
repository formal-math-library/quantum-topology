import Canon.AlgebraicTopology.KTheory.Waldhausen.Pair
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

open CategoryTheory Simplicial MonoidalClosed Opposite MonoidalCategory CartesianMonoidalCategory
  SSet

noncomputable section

namespace PairSanity

/-- `Δ[1]` is a quasi-category (it is isomorphic to the nerve of `[1]`). -/
instance : (Δ[1] : SSet.{u}).Quasicategory where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (S := nerve (ULift.{u} (Fin 2)))
      (σ₀ ≫ (stdSimplex.isoNerve 1).hom) h0 hn
    exact ⟨σ ≫ (stdSimplex.isoNerve 1).inv, by rw [← Category.assoc, ← hσ]; simp⟩

/-- A degenerate edge `s₀x` is an equivalence. -/
theorem isEquivalenceEdge_σ {X : SSet.{u}} (x : X _⦋0⦌) : IsEquivalenceEdge (X.σ 0 x) := by
  unfold IsEquivalenceEdge
  have h := Truncated.HomotopyCategory.congr_arrowMk_homMk
    (Edge.mk' (X.σ 0 x)).toTruncated (Edge.id x).toTruncated rfl
  obtain ⟨_, _, h3⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [Edge.toTruncated_id] at h3
  rw [h3]
  erw [Truncated.HomotopyCategory.homMk_id]
  infer_instance

/-- The source of an edge of `Δ[1]` is at most its target. -/
theorem le_of_edge_stdSimplex_one (s : (Δ[1] : SSet.{u}) _⦋1⦌) :
    stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 1 s) ≤
      stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 0 s) := by
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  exact f.toOrderHom.monotone (by decide)

/-- The functor `ho(Δ[1]) ⥤ Fin 2`. -/
def hoStdSimplexOne : hoFunctor.obj (Δ[1] : SSet.{u}) ⥤ Fin 2 :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj Δ[1]) (fun x => stdSimplex.obj₀Equiv x)
    (fun {_ _} e => homOfLE (by obtain ⟨s, rfl, rfl⟩ := e; exact le_of_edge_stdSimplex_one s))
    (fun _ => rfl) (fun _ => rfl)

/-- An edge of `Δ[1]` from `0` to `1` is not an equivalence. -/
theorem not_isEquivalenceEdge_of (s : (Δ[1] : SSet.{u}) _⦋1⦌)
    (h₀ : stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 1 s) = 0)
    (h₁ : stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 0 s) = 1) : ¬ IsEquivalenceEdge s := by
  intro h
  unfold IsEquivalenceEdge at h
  have hle := leOfHom (hoStdSimplexOne.{u}.map
    (@inv _ _ _ _ (Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated) h))
  change stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 0 s) ≤
    stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 1 s) at hle
  rw [h₀, h₁] at hle
  exact absurd hle (by decide)

/-- The edge `0 ⟶ 1` of `Δ[1]`. -/
abbrev edge01 : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 1 0 1 (by decide)

/-- The edge `0 ⟶ 1` of `Δ[1]` is not an equivalence. -/
theorem not_isEquivalenceEdge_edge01 : ¬ IsEquivalenceEdge edge01.{u} :=
  not_isEquivalenceEdge_of _ rfl rfl

/-- `⊤ ⊆ A` is a subcategory. -/
theorem isSubcategory_top (A : SSet.{u}) : (⊤ : A.Subcomplex).IsSubcategory := by
  refine ⟨⟨Set.univ, ⊤, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
    fun _ _ ↦ MorphismProperty.top_apply _, fun _ _ _ _ _ _ _ ↦ MorphismProperty.top_apply _⟩, ?_⟩
  ext n σ
  exact ⟨fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ _ ↦ MorphismProperty.top_apply _⟩, fun _ ↦ trivial⟩

/-- `⊥ ⊆ A` is a subcategory. -/
theorem isSubcategory_bot (A : SSet.{u}) : (⊥ : A.Subcomplex).IsSubcategory := by
  refine ⟨⟨∅, fun _ _ _ ↦ False, fun _ _ _ h ↦ by simp only [] at h,
    fun _ _ _ h ↦ by simp only [] at h, fun _ h ↦ by simp only [Set.mem_empty_iff_false] at h,
    fun _ _ _ _ _ h _ ↦ by simp only [] at h⟩, ?_⟩
  ext n σ
  refine ⟨fun h ↦ by simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at h,
    fun h ↦ ?_⟩
  obtain ⟨ho, -⟩ := h
  exact absurd (ho 0) (Set.notMem_empty _)

/-- The subpair `(C, C)` of `C♯`. -/
def topSubpair (C : SSet.{u}) [C.Quasicategory] : Pair.Subpair (Pair.maximal C) where
  obj := ⊤
  isSubcategory := isSubcategory_top C
  ingressive := PairStructure.maximal _
  strict _ := Iff.rfl

/-- The empty subpair of `C♯`. -/
def botSubpair (C : SSet.{u}) [C.Quasicategory] : Pair.Subpair (Pair.maximal C) where
  obj := ⊥
  isSubcategory := isSubcategory_bot C
  ingressive := PairStructure.maximal _
  strict _ := Iff.rfl

/-- The vertex of `Fun(C, D)` named by a map `f : C ⟶ D`. -/
def vertexOf {C D : SSet.{u}} (f : C ⟶ D) : ((ihom C).obj D) _⦋0⦌ :=
  yonedaEquiv (curry (fst C Δ[0] ≫ f))

/-- `homOfVertex` inverts `vertexOf`. -/
theorem homOfVertex_vertexOf {C D : SSet.{u}} (f : C ⟶ D) : homOfVertex (vertexOf f) = f := by
  simp [homOfVertex, vertexOf]

/-- `IsEquivalenceEdge` of the underlying 1-simplex of an edge `x ⟶ y`. -/
theorem isEquivalenceEdge_iff {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    IsEquivalenceEdge e.edge ↔ IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (Truncated.HomotopyCategory.congr_arrowMk_homMk
    (Edge.mk' e.edge).toTruncated e.toTruncated rfl)
  rw [IsEquivalenceEdge, h, isIso_comp_left_iff, isIso_comp_right_iff]

/-- Maps of simplicial sets preserve equivalence edges. -/
theorem isEquivalenceEdge_app {X Y : SSet.{u}} (f : X ⟶ Y) {s : X _⦋1⦌}
    (h : IsEquivalenceEdge s) : IsEquivalenceEdge (f.app _ s) := by
  have : IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated) := h
  exact (isEquivalenceEdge_iff ((Edge.mk' s).map f)).2
    ((Truncated.mapHomotopyCategory ((truncation 2).map f)).map_isIso
      (Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated))

/-- The edge `y ⟶ x` of `Xᵒᵖ` opposite to an edge `x ⟶ y` of `X`. -/
def edgeOp {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    Edge (X := X.op) (opObjEquiv.symm y) (opObjEquiv.symm x) :=
  Edge.mk (opObjEquiv.symm e.edge) (by simp) (by simp)

/-- A 2-simplex of `X` read in `Xᵒᵖ`, with its outer faces swapped. -/
def compStructOp {X : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂}
    {e₀₂ : Edge x₀ x₂} (h : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    Edge.CompStruct (edgeOp e₁₂) (edgeOp e₀₁) (edgeOp e₀₂) :=
  Edge.CompStruct.mk (opObjEquiv.symm h.simplex)
    (by rw [op_δ]; exact congrArg opObjEquiv.symm h.d₀)
    (by rw [op_δ]; exact congrArg opObjEquiv.symm h.d₂)
    (by rw [op_δ]; exact congrArg opObjEquiv.symm h.d₁)

/-- The functor `hX ⥤ (h Xᵒᵖ)ᵒᵖ` reversing edges. -/
def hoOp (X : SSet.{u}) : ((truncation 2).obj X).HomotopyCategory ⥤
    (((truncation 2).obj X.op).HomotopyCategory)ᵒᵖ :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj X)
    (fun x => op (Truncated.HomotopyCategory.mk (V := (truncation 2).obj X.op)
      (opObjEquiv.symm x)))
    (fun e => (Truncated.HomotopyCategory.homMk (edgeOp (Edge.ofTruncated e)).toTruncated).op)
    (fun x => by
      rw [← op_id]
      congr 1
      have : edgeOp (Edge.ofTruncated (Truncated.Edge.id x)) = Edge.id _ :=
        Edge.ext (by simp; rfl)
      rw [this, Edge.toTruncated_id]
      exact Truncated.HomotopyCategory.homMk_id _)
    (fun h => congrArg Quiver.Hom.op (Truncated.HomotopyCategory.homMk_comp_homMk
        (compStructOp (Edge.CompStruct.ofTruncated h)).toTruncated))

/-- `hoOp` on the class of an edge. -/
theorem hoOp_map_homMk {X : SSet.{u}} (s : X _⦋1⦌) :
    (hoOp X).map (Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated) =
      (Truncated.HomotopyCategory.homMk (edgeOp (Edge.mk' s)).toTruncated).op :=
  Category.id_comp _

/-- An equivalence edge of `X` is an equivalence edge of `Xᵒᵖ`. -/
theorem isEquivalenceEdge_opObjEquiv_symm {X : SSet.{u}} {s : X _⦋1⦌}
    (h : IsEquivalenceEdge s) : IsEquivalenceEdge (X := X.op) (opObjEquiv.symm s) := by
  have : IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated) := h
  have h' := (hoOp X).map_isIso (Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated)
  rw [hoOp_map_homMk] at h'
  exact (isEquivalenceEdge_iff (edgeOp (Edge.mk' s))).2 (@isIso_of_op _ _ _ _ _ h')

/-- An equivalence edge of `Xᵒᵖ` is an equivalence edge of `X`. -/
theorem isEquivalenceEdge_of_opObjEquiv_symm {X : SSet.{u}} {s : X _⦋1⦌}
    (h : IsEquivalenceEdge (X := X.op) (opObjEquiv.symm s)) : IsEquivalenceEdge s :=
  isEquivalenceEdge_app (opFunctorCompOpFunctorIso.hom.app X) (isEquivalenceEdge_opObjEquiv_symm h)

/-- An edge `0 ⟶ 1` of `Δ[1]` is not egressive for `(Δ[1]ᵒᵖ)♭`. -/
theorem not_isEgressive_minimal_of (s : (Δ[1] : SSet.{u}) _⦋1⦌)
    (h₀ : stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 1 s) = 0)
    (h₁ : stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 0 s) = 1) :
    ¬ (PairStructure.minimal (Δ[1] : SSet.{u}).op).IsEgressive s := fun h =>
  not_isEquivalenceEdge_of s h₀ h₁ (isEquivalenceEdge_of_opObjEquiv_symm h)

/-- A degenerate edge is invertible. -/
theorem isInvertibleEdge_σ (X : SSet.{u}) (x : X _⦋0⦌) : X.IsInvertibleEdge (X.σ 0 x) :=
  ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩

/-- Every vertex lies in the core. -/
theorem vertex_mem_core (X : SSet.{u}) (x : X _⦋0⦌) : x ∈ X.isoCore.obj (op ⦋0⦌) := fun f => by
  rw [Subsingleton.elim f (SimplexCategory.σ 0)]
  exact ⟨trivial, isInvertibleEdge_σ X x⟩

/-- The pair structure on `X` pulled back along `f : X ⟶ Y`. -/
def comapPairStructure {X Y : SSet.{u}} (f : X ⟶ Y) (P : PairStructure Y) : PairStructure X where
  mem e := P.mem (f.app _ e)
  equivalence_mem _ h := P.equivalence_mem _ (isEquivalenceEdge_app f h)
  comp_mem σ h₂ h₀ := by
    rw [δ_naturality_apply] at h₂ h₀ ⊢
    exact P.comp_mem _ h₂ h₀

/-- `Δ[2]` is a quasi-category (it is isomorphic to the nerve of `[2]`). -/
instance : (Δ[2] : SSet.{u}).Quasicategory where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (S := nerve (ULift.{u} (Fin 3)))
      (σ₀ ≫ (stdSimplex.isoNerve 2).hom) h0 hn
    exact ⟨σ ≫ (stdSimplex.isoNerve 2).inv, by rw [← Category.assoc, ← hσ]; simp⟩

/-- The edge `0 ⟶ 1` of `Δ[2]`. -/
abbrev edge01Two : (Δ[2] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 2 0 1 (by decide)

/-- The pair `(Δ², ⟨0 ⟶ 1⟩)`: `Δ²` with the ingressives generated by the edge `0 ⟶ 1`, neither
minimal nor maximal (Barwick, On the algebraic K-theory of higher categories, Definition 1.11
(1.11.1)).
Catalogue: ht-def-pair-of-categories. -/
def deltaTwoPair : Pair.{u} := ⟨Δ[2], inferInstance, PairStructure.generatedBy (· = edge01Two)⟩

/-- The codegeneracy `s⁰ : Δ[2] ⟶ Δ[1]` (`0, 1 ↦ 0`, `2 ↦ 1`) sends `0 ⟶ 1` to `s₀0`. -/
theorem codegeneracy_edge01Two :
    (SSet.stdSimplex.map (SimplexCategory.σ 0)).app _ edge01Two.{u} =
      (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0) := by
  decide

/-- The edge `1 ⟶ 2` of `Δ[2]`. -/
abbrev edge12Two : (Δ[2] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 2 1 2 (by decide)

/-- The codegeneracy `s⁰ : Δ[2] ⟶ Δ[1]` sends `1 ⟶ 2` to `0 ⟶ 1`. -/
theorem codegeneracy_edge12Two :
    (SSet.stdSimplex.map (SimplexCategory.σ 0)).app _ edge12Two.{u} = edge01.{u} := by
  decide

/-- The codegeneracy `s¹ : Δ[2] ⟶ Δ[1]` (`0 ↦ 0`, `1, 2 ↦ 1`) sends `0 ⟶ 1` to `0 ⟶ 1`. -/
theorem codegeneracyOne_edge01Two :
    (SSet.stdSimplex.map (SimplexCategory.σ 1)).app _ edge01Two.{u} = edge01.{u} := by
  decide

/-- The edge `0 ⟶ 1` of `Δ[2]` is not an equivalence. -/
theorem not_isEquivalenceEdge_edge01Two : ¬ IsEquivalenceEdge edge01Two.{u} := fun h =>
  not_isEquivalenceEdge_edge01 (codegeneracyOne_edge01Two ▸ isEquivalenceEdge_app _ h)

/-- Every vertex of `C` lies in `C†`: `ιC ⊆ C†` contains all objects.
Catalogue: ht-def-pair-of-categories. -/
theorem vertex_mem_subcomplex {C : SSet.{u}} (P : PairStructure C) (x : C _⦋0⦌) :
    x ∈ P.subcomplex.obj (op ⦋0⦌) := by
  refine ⟨fun _ => trivial, fun f => ?_⟩
  rw [Subsingleton.elim f (SimplexCategory.σ 0)]
  exact P.equivalence_mem _ (isEquivalenceEdge_σ x)

/-- In `Δ[1]♭` the edge `0 ⟶ 1` does not lie in `C† = ιΔ[1]`.
Catalogue: ht-def-pair-of-categories. -/
theorem edge01_not_mem_subcomplex_minimal :
    edge01.{u} ∉ (PairStructure.minimal (Δ[1] : SSet.{u})).subcomplex.obj (op ⦋1⦌) := by
  intro h
  have := h.2 (𝟙 _)
  simp only [op_id, Functor.map_id_apply] at this
  exact not_isEquivalenceEdge_edge01 this

/-- In `C♯`, `C† = C`.
Catalogue: ht-def-pair-of-categories. -/
theorem subcomplex_maximal (C : SSet.{u}) : (PairStructure.maximal C).subcomplex = ⊤ := by
  ext n σ
  exact ⟨fun _ => trivial, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩

/-- In `(Δ², ⟨0 ⟶ 1⟩)` the edge `0 ⟶ 1` is ingressive.
Catalogue: ht-def-pair-of-categories. -/
theorem deltaTwoPair_ingressive_edge01Two : deltaTwoPair.{u}.ingressive.mem edge01Two :=
  fun _ hQ => hQ _ rfl

/-- In `(Δ², ⟨0 ⟶ 1⟩)` the edge `1 ⟶ 2` is not ingressive: the pullback of `Δ[1]♭` along `s⁰`
contains `0 ⟶ 1` and not `1 ⟶ 2`, which `s⁰` sends to `0 ⟶ 1`.
Catalogue: ht-def-pair-of-categories. -/
theorem deltaTwoPair_not_ingressive_edge12Two : ¬ deltaTwoPair.{u}.ingressive.mem edge12Two := by
  intro h
  have h' : IsEquivalenceEdge ((SSet.stdSimplex.map (SimplexCategory.σ 0)).app _ edge12Two.{u}) :=
    h (comapPairStructure (SSet.stdSimplex.map (SimplexCategory.σ 0)) (PairStructure.minimal _))
      (by
        rintro _ rfl
        change IsEquivalenceEdge _
        rw [codegeneracy_edge01Two]
        exact isEquivalenceEdge_σ _)
  rw [codegeneracy_edge12Two] at h'
  exact not_isEquivalenceEdge_edge01 h'

/-- `(Δ², ⟨0 ⟶ 1⟩)` is not the minimal pair `Δ[2]♭`.
Catalogue: ht-def-pair-of-categories. -/
theorem deltaTwoPair_ingressive_ne_minimal :
    deltaTwoPair.{u}.ingressive ≠ PairStructure.minimal Δ[2] := fun h => by
  have := deltaTwoPair_ingressive_edge01Two.{u}
  rw [h] at this
  exact not_isEquivalenceEdge_edge01Two this

/-- `(Δ², ⟨0 ⟶ 1⟩)` is not the maximal pair `Δ[2]♯`.
Catalogue: ht-def-pair-of-categories. -/
theorem deltaTwoPair_ingressive_ne_maximal :
    deltaTwoPair.{u}.ingressive ≠ PairStructure.maximal Δ[2] := fun h =>
  deltaTwoPair_not_ingressive_edge12Two (by rw [h]; trivial)

/-- `Δ[1]♭`: the edge `0 ⟶ 1` is not ingressive.
Catalogue: ht-def-minimal-and-maximal-pair-structures. -/
theorem not_minimal_ingressive_edge01 :
    ¬ (Pair.minimal (Δ[1] : SSet.{u})).ingressive.mem edge01 :=
  not_isEquivalenceEdge_edge01

/-- `C♭`: the identities `s₀x` are ingressive.
Catalogue: ht-def-minimal-and-maximal-pair-structures. -/
theorem minimal_mem_σ {C : SSet.{u}} (x : C _⦋0⦌) : (PairStructure.minimal C).mem (C.σ 0 x) :=
  isEquivalenceEdge_σ x

/-- `C♭` is minimal: its ingressives lie in every pair structure on `C`.
Catalogue: ht-def-minimal-and-maximal-pair-structures. -/
theorem minimal_le {C : SSet.{u}} (P : PairStructure C) (e : C _⦋1⦌)
    (he : (PairStructure.minimal C).mem e) : P.mem e :=
  P.equivalence_mem e he

/-- `Δ[1]♯`: the edge `0 ⟶ 1` is ingressive.
Catalogue: ht-def-minimal-and-maximal-pair-structures. -/
theorem maximal_ingressive_edge01 : (Pair.maximal (Δ[1] : SSet.{u})).ingressive.mem edge01 :=
  trivial

/-- Test (half not proved): `C♭` is a Waldhausen ∞-category iff `C` is a contractible Kan
complex (every vertex a zero object). Stated as a `Prop`.
Catalogue: ht-def-minimal-and-maximal-pair-structures. -/
def MinimalWaldhausenTest : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory],
    (∃ W : WaldhausenQCat.{u}, (⟨W.carrier, W.quasicategory, W.ingressive⟩ : Pair.{u}) =
        Pair.minimal C) ↔
      (C.KanComplex ∧ Nonempty (C _⦋0⦌) ∧ ∀ z : C _⦋0⦌, IsZeroVertex C z)

/-- Test, accessible part: if `C♭` is Waldhausen, `C` has a zero object `z` out of which every
morphism is an equivalence.
Catalogue: ht-def-minimal-and-maximal-pair-structures. -/
theorem waldhausen_minimal_exists_zero (C : SSet.{u}) [C.Quasicategory] (W : WaldhausenQCat.{u})
    (hW : (⟨W.carrier, W.quasicategory, W.ingressive⟩ : Pair.{u}) = Pair.minimal C) :
    ∃ z : C _⦋0⦌, IsZeroVertex C z ∧ ∀ (x : C _⦋0⦌) (e : Edge z x), IsEquivalenceEdge e.edge := by
  revert hW
  obtain ⟨carrier, q, ing, hz, hzi, -, -⟩ := W
  intro hW
  simp only [Pair.minimal, Pair.mk.injEq] at hW
  obtain ⟨rfl, hing⟩ := hW
  obtain rfl := eq_of_heq hing
  obtain ⟨z, hz⟩ := hz
  exact ⟨z, hz, fun _ e => hzi e hz⟩

/-- `C♯` is a Waldhausen ∞-category when `C` has a zero object and pushouts.
Catalogue: ht-def-minimal-and-maximal-pair-structures. -/
theorem exists_waldhausen_maximal (C : SSet.{u}) [C.Quasicategory]
    (hz : ∃ z, IsZeroVertex C z)
    (hpo : ∀ ⦃x'' x y'' : C _⦋0⦌⦄ (f'' : Edge x'' y'') (g'' : Edge x'' x),
      ∃ (y : C _⦋0⦌) (g : Edge y'' y) (f : Edge x y) (h : Edge x'' y)
        (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h), IsPushoutSquare τ₁ τ₂) :
    ∃ W : WaldhausenQCat.{u}, (⟨W.carrier, W.quasicategory, W.ingressive⟩ : Pair.{u}) =
      Pair.maximal C :=
  ⟨⟨C, inferInstance, PairStructure.maximal C, hz, fun _ _ _ _ => trivial,
    fun _ _ _ f'' g'' _ => hpo f'' g'', fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩, rfl⟩

/-- The identity of `Δ[1]` is a functor of pairs `Δ[1]♭ ⟶ Δ[1]♯`.
Catalogue: ht-def-functor-of-pairs. -/
theorem exists_hom_minimal_maximal :
    ∃ F : Pair.minimal (Δ[1] : SSet.{u}) ⟶ Pair.maximal Δ[1], F.hom = 𝟙 _ :=
  ⟨⟨𝟙 _, fun _ _ => trivial⟩, rfl⟩

/-- The identity of `Δ[1]` is not a functor of pairs `Δ[1]♯ ⟶ Δ[1]♭`.
Catalogue: ht-def-functor-of-pairs. -/
theorem not_exists_hom_maximal_minimal :
    ¬ ∃ F : Pair.maximal (Δ[1] : SSet.{u}) ⟶ Pair.minimal Δ[1], F.hom = 𝟙 _ := by
  rintro ⟨F, hF⟩
  have := F.map_ingressive edge01 trivial
  rw [hF] at this
  exact not_isEquivalenceEdge_edge01 this

/-- The identity functor of pairs is strict.
Catalogue: ht-def-strict-functor-of-pairs. -/
theorem isStrict_id (P : Pair.{u}) : Pair.Hom.IsStrict (𝟙 P) := fun _ => Iff.rfl

/-- The identity `Δ[1]♭ ⟶ Δ[1]♯` is a functor of pairs but not strict.
Catalogue: ht-def-strict-functor-of-pairs. -/
theorem not_isStrict_minimal_maximal :
    ¬ Pair.Hom.IsStrict (⟨𝟙 _, fun _ _ => trivial⟩ :
      Pair.minimal (Δ[1] : SSet.{u}) ⟶ Pair.maximal Δ[1]) :=
  fun h => not_isEquivalenceEdge_edge01 ((h edge01).2 trivial)

/-- Strictness forces `D† = D ∩ C†`: every subpair of a maximal pair is maximal.
Catalogue: ht-def-subpair-full-subpair. -/
theorem Subpair.ingressive_of_maximal {C : SSet.{u}} [C.Quasicategory]
    (S : Pair.Subpair (Pair.maximal C)) (e : S.obj.toSSet _⦋1⦌) : S.ingressive.mem e :=
  (S.strict e).2 trivial

/-- The whole pair `C♯` is a full subpair of itself.
Catalogue: ht-def-subpair-full-subpair. -/
theorem topSubpair_isFull (C : SSet.{u}) [C.Quasicategory] : (topSubpair C).IsFull := by
  unfold Pair.Subpair.IsFull
  ext n σ
  exact ⟨fun _ _ => trivial, fun _ => trivial⟩

/-- The empty subpair of `Δ[1]♯` is full, though it is not all of `Δ[1]`.
Catalogue: ht-def-subpair-full-subpair. -/
theorem botSubpair_isFull : (botSubpair (Δ[1] : SSet.{u})).IsFull := by
  unfold Pair.Subpair.IsFull
  ext n σ
  refine ⟨fun h => by simp [botSubpair] at h, fun h => ?_⟩
  have := h (SimplexCategory.const ⦋0⦌ n.unop 0)
  simp [botSubpair] at this

/-- The inclusion `C† ↪ C` of any pair structure exhibits a pair structure on `C`.
Catalogue: ht-def-exhibiting-a-pair-structure. -/
theorem exhibitsPairStructure_ι {C : SSet.{u}} (P : PairStructure C) :
    ExhibitsPairStructure P.subcomplex.ι := by
  refine ⟨P, 𝟙 _, fun A => ?_, Category.id_comp _⟩
  rw [show A.hoEHomMap (𝟙 _) = 𝟭 _ by
    simp only [hoEHomMap, eHomWhiskerLeft_id, CategoryTheory.Functor.map_id,
      Cat.Hom.id_toFunctor]]
  infer_instance

/-- `∅ ↪ Δ[0]` does not exhibit a pair structure: `∅` is not equivalent to a `C†` with a vertex.
Catalogue: ht-def-exhibiting-a-pair-structure. -/
theorem not_exhibitsPairStructure_bot :
    ¬ ExhibitsPairStructure (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := by
  rintro ⟨P, φ, hφ, -⟩
  have := hφ Δ[0]
  let v : P.subcomplex.toSSet _⦋0⦌ :=
    ⟨yonedaEquiv (𝟙 _), vertex_mem_subcomplex P _⟩
  let y : hoFunctor.obj (SimplicialCategory.sHom (Δ[0] : SSet.{u}) P.subcomplex.toSSet) :=
    (hoFunctor.obj.equiv _).symm (SimplicialCategory.homEquiv' _ _ (yonedaEquiv.symm v))
  obtain ⟨w, hw⟩ := ((SimplicialCategory.homEquiv' _ _).symm
    (hoFunctor.obj.equiv _ ((hoEHomMap Δ[0] φ).objPreimage y))).app _ (yonedaEquiv (𝟙 Δ[0]))
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hw

/-- The identity of `Δ[1]` is a vertex of `FunPair(Δ[1]♭, Δ[1]♯)`.
Catalogue: ht-not-category-of-pairs-of-categories. -/
theorem vertexOf_id_mem_funPair :
    vertexOf (𝟙 (Δ[1] : SSet.{u})) ∈
      (Pair.funPair (Pair.minimal Δ[1]) (Pair.maximal Δ[1])).obj (op ⦋0⦌) := by
  intro _ _ _
  exact trivial

/-- The identity of `Δ[1]` is not a vertex of `FunPair(Δ[1]♯, Δ[1]♭)`.
Catalogue: ht-not-category-of-pairs-of-categories. -/
theorem vertexOf_id_not_mem_funPair :
    vertexOf (𝟙 (Δ[1] : SSet.{u})) ∉
      (Pair.funPair (Pair.maximal Δ[1]) (Pair.minimal Δ[1])).obj (op ⦋0⦌) := by
  intro h
  have := h (𝟙 _) edge01 trivial
  simp only [op_id] at this
  exact not_isEquivalenceEdge_edge01 this

/-- The vertices of `FunPair∞(C, D)` are exactly the functors of pairs.
Catalogue: ht-not-category-of-pairs-of-categories. -/
theorem mem_funPair_iff (P Q : Pair.{u}) (F : ((ihom P.carrier).obj Q.carrier) _⦋0⦌) :
    F ∈ (Pair.funPair P Q).obj (op ⦋0⦌) ↔ ∃ G : P ⟶ Q, G.hom = homOfVertex F := by
  refine ⟨fun h => ⟨⟨homOfVertex F, fun e he => ?_⟩, rfl⟩, fun ⟨G, hG⟩ f => ?_⟩
  · have := h (𝟙 _) e he
    simpa only [op_id, Functor.map_id_apply] using this
  · rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]
    intro e he
    rw [← hG]
    exact G.map_ingressive e he

/-- Every vertex of the mapping space `Pair∞^Δ(C, D)` is a functor of pairs.
Catalogue: ht-not-category-of-pairs-of-categories. -/
theorem mapSpace_vertex_exists_hom {P Q : Pair.{u}} (v : (Pair.mapSpace P Q) _⦋0⦌) :
    ∃ G : P ⟶ Q, G.hom = homOfVertex v.1.1 :=
  (mem_funPair_iff P Q v.1.1).1 v.1.2

/-- The identity of `Δ[1]` is a vertex of `Pair∞^Δ(Δ[1]♭, Δ[1]♯)`.
Catalogue: ht-not-category-of-pairs-of-categories. -/
theorem exists_mapSpace_vertexOf_id :
    ∃ v : (Pair.mapSpace (Pair.minimal (Δ[1] : SSet.{u})) (Pair.maximal Δ[1])) _⦋0⦌,
      v.1.1 = vertexOf (𝟙 _) :=
  ⟨⟨⟨vertexOf (𝟙 _), vertexOf_id_mem_funPair⟩, vertex_mem_core _ _⟩, rfl⟩

/-- The identity of `Δ[1]` is not a vertex of `Pair∞^Δ(Δ[1]♯, Δ[1]♭)`.
Catalogue: ht-not-category-of-pairs-of-categories. -/
theorem not_exists_mapSpace_vertexOf_id :
    ¬ ∃ v : (Pair.mapSpace (Pair.maximal (Δ[1] : SSet.{u})) (Pair.minimal Δ[1])) _⦋0⦌,
      v.1.1 = vertexOf (𝟙 _) := fun ⟨v, hv⟩ =>
  vertexOf_id_not_mem_funPair (hv ▸ v.1.2)

/-- The source of `U′(C, C†)` is `C†`: its edges are sent to ingressive edges of `C`.
Catalogue: ht-con-the-forgetful-functor-from-pairs-to-arrows-of-categories. -/
theorem toArrow_obj_hom_ingressive (P : Pair.{u}) (s : (Pair.toArrow.obj P).left _⦋1⦌) :
    P.ingressive.mem ((Pair.toArrow.obj P).hom.app _ s) := by
  have := s.2.2 (𝟙 _)
  simp only [op_id, Functor.map_id_apply] at this
  exact this

/-- `U′(Δ[1]♭)`: the edge `0 ⟶ 1` is not in the image of the source `ιΔ[1] ↪ Δ[1]`.
Catalogue: ht-con-the-forgetful-functor-from-pairs-to-arrows-of-categories. -/
theorem toArrow_minimal_ne_edge01
    (s : (Pair.toArrow.obj (Pair.minimal (Δ[1] : SSet.{u}))).left _⦋1⦌) :
    (Pair.toArrow.obj (Pair.minimal (Δ[1] : SSet.{u}))).hom.app _ s ≠ edge01 := fun h =>
  not_isEquivalenceEdge_edge01 (by rw [← h]; exact toArrow_obj_hom_ingressive _ s)

/-- `U′` is faithful: a functor of pairs is determined by its square.
Catalogue: ht-con-the-forgetful-functor-from-pairs-to-arrows-of-categories. -/
theorem toArrow_map_injective {P Q : Pair.{u}} (F G : P ⟶ Q)
    (h : Pair.toArrow.map F = Pair.toArrow.map G) : F = G :=
  Pair.Hom.ext (congrArg (fun φ => φ.right) h)

/-- Egressive edges lie in the pair structure of the opposite pair.
Catalogue: ht-def-egressive-morphism-opposite-pair. -/
theorem isEgressive_unop_mem {C : SSet.{u}} (P : PairStructure C.op) (e : C _⦋1⦌)
    (he : P.IsEgressive e) : P.unop.mem e :=
  fun _ hQ => hQ e he

/-- For the maximal pair on `Δ[1]ᵒᵖ`, the edge `0 ⟶ 1` of `Δ[1]` is egressive.
Catalogue: ht-def-egressive-morphism-opposite-pair. -/
theorem edge01_egressive_maximal :
    (PairStructure.maximal (Δ[1] : SSet.{u}).op).IsEgressive edge01 :=
  trivial

/-- The opposite pair of `(Δ[1]ᵒᵖ)♯` has the edge `0 ⟶ 1` of `Δ[1]` as an ingressive.
Catalogue: ht-def-egressive-morphism-opposite-pair. -/
theorem ofOp_maximal_ingressive_edge01 :
    (Pair.ofOp (Δ[1] : SSet.{u}) (PairStructure.maximal _)).ingressive.mem edge01 :=
  isEgressive_unop_mem _ _ edge01_egressive_maximal

/-- The opposite pair structure consists exactly of the egressive edges.
Catalogue: ht-def-egressive-morphism-opposite-pair. -/
theorem unop_mem_iff {C : SSet.{u}} (P : PairStructure C.op) (e : C _⦋1⦌) :
    P.unop.mem e ↔ P.IsEgressive e := by
  refine ⟨fun h => h ⟨P.IsEgressive, fun e' he' => P.equivalence_mem _
    (isEquivalenceEdge_opObjEquiv_symm he'), fun σ h₂ h₀ => ?_⟩ fun _ h => h, fun h _ hQ => hQ e h⟩
  have := P.comp_mem (opObjEquiv.symm σ) (by rw [op_δ]; exact h₀) (by rw [op_δ]; exact h₂)
  rw [op_δ] at this
  exact this

/-- For `(Δ[1]ᵒᵖ)♭` the edge `0 ⟶ 1` of `Δ[1]` is not egressive.
Catalogue: ht-def-egressive-morphism-opposite-pair. -/
theorem not_isEgressive_minimal_edge01 :
    ¬ (PairStructure.minimal (Δ[1] : SSet.{u}).op).IsEgressive edge01 :=
  not_isEgressive_minimal_of _ rfl rfl

/-- The opposite pair of `(Δ[1]ᵒᵖ)♭` does not have `0 ⟶ 1` as an ingressive.
Catalogue: ht-def-egressive-morphism-opposite-pair. -/
theorem not_ofOp_minimal_ingressive_edge01 :
    ¬ (Pair.ofOp (Δ[1] : SSet.{u}) (PairStructure.minimal _)).ingressive.mem edge01 := fun h =>
  not_isEgressive_minimal_edge01 ((unop_mem_iff _ _).1 h)

open SSet.Pair in
/-- Every ingressive edge `x ⟶ y` is a tailed arrow `x ↪[P] y`.
Catalogue: ht-not-arrow-notation-for-ingressive-morphisms. -/
theorem nonempty_ingressive {P : Pair.{u}} {x y : P.carrier _⦋0⦌} (e : Edge x y)
    (he : P.ingressive.mem e.edge) : Nonempty (x ↪[P] y) :=
  ⟨⟨e, he⟩⟩

open SSet.Pair in
/-- In every pair, every identity `s₀x` is a tailed arrow `x ↪ x` (`ιC ⊆ C†`).
Catalogue: ht-not-arrow-notation-for-ingressive-morphisms. -/
theorem nonempty_ingressive_id (P : Pair.{u}) (x : P.carrier _⦋0⦌) : Nonempty (x ↪[P] x) :=
  ⟨⟨Edge.id x, P.ingressive.equivalence_mem _ (isEquivalenceEdge_σ x)⟩⟩

/-- There is no tailed arrow `0 ↪ 1` in `Δ[1]♭`.
Catalogue: ht-not-arrow-notation-for-ingressive-morphisms. -/
theorem isEmpty_ingressive_minimal :
    IsEmpty (Pair.Ingressive (Pair.minimal (Δ[1] : SSet.{u}))
      (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1)) := by
  constructor
  rintro ⟨e, he⟩
  refine not_isEquivalenceEdge_of e.edge ?_ ?_ he
  · exact (congrArg stdSimplex.obj₀Equiv e.src_eq).trans (Equiv.apply_symm_apply _ _)
  · exact (congrArg stdSimplex.obj₀Equiv e.tgt_eq).trans (Equiv.apply_symm_apply _ _)

open SSet.PairStructure in
/-- Every egressive edge `x ⟶ y` is a double-headed arrow `x ↠[P] y`.
Catalogue: ht-not-double-headed-arrow-notation-for-fibrations. -/
theorem nonempty_egressive {C : SSet.{u}} (P : PairStructure C.op) {x y : C _⦋0⦌}
    (e : Edge x y) (he : P.IsEgressive e.edge) : Nonempty (x ↠[P] y) :=
  ⟨⟨e, he⟩⟩

open SSet.PairStructure in
/-- For `(Δ[1]ᵒᵖ)♯` there is a double-headed arrow `0 ↠ 1` in `Δ[1]`.
Catalogue: ht-not-double-headed-arrow-notation-for-fibrations. -/
theorem nonempty_egressive_maximal :
    Nonempty (stdSimplex.obj₀Equiv.symm 0 ↠[PairStructure.maximal (Δ[1] : SSet.{u}).op]
      stdSimplex.obj₀Equiv.symm 1) :=
  ⟨⟨Edge.mk edge01 (by decide) (by decide), trivial⟩⟩

open SSet.PairStructure in
/-- For `Cᵒᵖ♭`, every identity `s₀x` is a double-headed arrow `x ↠ x`.
Catalogue: ht-not-double-headed-arrow-notation-for-fibrations. -/
theorem nonempty_egressive_minimal_id {C : SSet.{u}} (x : C _⦋0⦌) :
    Nonempty (x ↠[PairStructure.minimal C.op] x) :=
  ⟨⟨Edge.id x, isEquivalenceEdge_opObjEquiv_symm (isEquivalenceEdge_σ x)⟩⟩

open SSet.PairStructure in
/-- For `(Δ[1]ᵒᵖ)♭` there is no double-headed arrow `0 ↠ 1` in `Δ[1]`.
Catalogue: ht-not-double-headed-arrow-notation-for-fibrations. -/
theorem isEmpty_egressive_minimal :
    IsEmpty (stdSimplex.obj₀Equiv.symm 0 ↠[PairStructure.minimal (Δ[1] : SSet.{u}).op]
      stdSimplex.obj₀Equiv.symm 1) := by
  constructor
  rintro ⟨e, he⟩
  refine not_isEgressive_minimal_of e.edge ?_ ?_ he
  · exact (congrArg stdSimplex.obj₀Equiv e.src_eq).trans (Equiv.apply_symm_apply _ _)
  · exact (congrArg stdSimplex.obj₀Equiv e.tgt_eq).trans (Equiv.apply_symm_apply _ _)

/-- The maximal pair `Δ[1]♯ = (Δ¹, Δ¹)`: the arrow `0 ⟶ 1` is ingressive (Barwick,
On the algebraic K-theory of higher categories, Example 1.13).
Catalogue: ht-def-pair-of-categories. -/
def deltaOneMaximal : Pair.{u} := Pair.maximal Δ[1]

/-- The identity of `Δ¹` as a (non-strict) functor of pairs `Δ[1]♭ ⟶ Δ[1]♯` (Barwick,
On the algebraic K-theory of higher categories, Definition 1.11, Example 1.13).
Catalogue: ht-def-functor-of-pairs. -/
def deltaOneMinimalToMaximal : Pair.Hom (Pair.minimal (Δ[1] : SSet.{u})) (Pair.maximal Δ[1]) :=
  ⟨𝟙 _, fun _ _ => trivial⟩

/-- The full subcategory of `ho(Δ¹)` on the object `0`. -/
def hoVertexZero : Subcategory (hoFunctor.obj (Δ[1] : SSet.{u})) where
  obj := {x | hoStdSimplexOne.obj x = 0}
  hom {x y} _ := hoStdSimplexOne.obj x = 0 ∧ hoStdSimplexOne.obj y = 0
  src_mem _ _ _ h := h.1
  tgt_mem _ _ _ h := h.2
  id_mem _ h := ⟨h, h⟩
  comp_mem _ _ _ _ _ h h' := ⟨h.1, h'.2⟩

/-- The subcategory `{0} ⊆ Δ¹`, the pullback of `N({0}) ⊆ N(ho Δ¹)` along the unit. -/
def vertexZeroSubcomplex : (Δ[1] : SSet.{u}).Subcomplex :=
  hoVertexZero.nerveSubcomplex.preimage (nerveAdjunction.unit.app Δ[1])

/-- The full subpair of `Δ[1]♯` spanned by the vertex `0` (Barwick, On the algebraic K-theory
of higher categories, Definition 1.11 (1.11.5)).
Catalogue: ht-def-subpair-full-subpair. -/
def vertexZeroSubpair : Pair.Subpair (Pair.maximal (Δ[1] : SSet.{u})) where
  obj := vertexZeroSubcomplex
  isSubcategory := ⟨hoVertexZero, rfl⟩
  ingressive := PairStructure.maximal _
  strict _ := Iff.rfl

/-- The unit `K ⟶ N(hK)` sends a vertex `x` to the object of `hK` it represents. -/
theorem nerveAdjunction_unit_app_vertex (K : SSet.{u}) (x : K _⦋0⦌) :
    nerveEquiv ((nerveAdjunction.unit.app K).app (op ⦋0⦌) x) = (hoFunctor.obj.equiv K).symm x := by
  let v : Δ[0] _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have hx : (yonedaEquiv.symm x).app _ v = x :=
    (yonedaEquiv_symm_app_objEquiv_symm x (𝟙 _)).trans (by simp)
  have hv : nerveEquiv ((nerveAdjunction.unit.app Δ[0]).app _ v) = (hoFunctor.obj.equiv _).symm v :=
    Subsingleton.elim (α := ((truncation.{u} 2).obj Δ[0]).HomotopyCategory) _ _
  rw [← hx]
  exact (congrArg (fun φ ↦ nerveEquiv (φ.app (op ⦋0⦌) v))
    (nerveAdjunction.unit.naturality (yonedaEquiv.symm x))).trans
      (congrArg (hoFunctor.map (yonedaEquiv.symm x)).toFunctor.obj hv)

/-- A vertex `x` of `Δ¹` lies in `{0}` iff `x = 0`. -/
theorem mem_vertexZeroSubcomplex_iff (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    x ∈ (vertexZeroSubcomplex.{u}).obj (op ⦋0⦌) ↔ stdSimplex.obj₀Equiv x = 0 := by
  have h := nerveAdjunction_unit_app_vertex (Δ[1] : SSet.{u}) x
  have key : hoStdSimplexOne.obj
      (((nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋0⦌) x).obj 0) =
      stdSimplex.obj₀Equiv x := by
    change hoStdSimplexOne.obj (nerveEquiv _) = _
    rw [h]
    rfl
  constructor
  · exact fun hx => key ▸ hx.1 0
  · intro hx
    refine ⟨fun i => ?_, fun i j _ => ⟨?_, ?_⟩⟩
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact key.trans hx
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact key.trans hx
    · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      exact key.trans hx

/-- The vertex `0` lies in the subpair `{0}` of `Δ[1]♯`.
Catalogue: ht-def-subpair-full-subpair. -/
theorem vertexZero_mem_vertexZeroSubpair :
    stdSimplex.obj₀Equiv.symm 0 ∈ (vertexZeroSubpair.{u}).obj.obj (op ⦋0⦌) :=
  (mem_vertexZeroSubcomplex_iff _).2 (Equiv.apply_symm_apply _ _)

/-- The vertex `1` does not lie in the subpair `{0}` of `Δ[1]♯`: it is a proper subpair.
Catalogue: ht-def-subpair-full-subpair. -/
theorem vertexOne_not_mem_vertexZeroSubpair :
    stdSimplex.obj₀Equiv.symm 1 ∉ (vertexZeroSubpair.{u}).obj.obj (op ⦋0⦌) := fun h =>
  absurd (((mem_vertexZeroSubcomplex_iff _).1 h).symm.trans (Equiv.apply_symm_apply _ _))
    (by decide)

/-- The codegeneracy `s⁰ : Δ[2] ⟶ Δ[1]` (`0, 1 ↦ 0`, `2 ↦ 1`) as a functor of pairs
`(Δ[2], ⟨0 ⟶ 1⟩) ⟶ Δ[1]♭` (Barwick, On the algebraic K-theory of higher categories,
Definition 1.11, Example 1.13).
Catalogue: ht-def-functor-of-pairs. -/
def codegeneracyHom : Pair.Hom deltaTwoPair.{u} (Pair.minimal (Δ[1] : SSet.{u})) where
  hom := SSet.stdSimplex.map (SimplexCategory.σ 0)
  map_ingressive e he := he (comapPairStructure _ (PairStructure.minimal _)) (by
    rintro _ rfl
    change IsEquivalenceEdge _
    rw [codegeneracy_edge01Two]
    exact isEquivalenceEdge_σ _)

/-- The subpair `(Δ¹, ιΔ¹)` of `Δ[1]♭` on the whole of `Δ¹`, `D†` the edges whose image is an
equivalence (Barwick, On the algebraic K-theory of higher categories, Definition 1.11 (1.11.5)).
Catalogue: ht-def-subpair-full-subpair. -/
def topSubpairMinimal : Pair.Subpair (Pair.minimal (Δ[1] : SSet.{u})) where
  obj := ⊤
  isSubcategory := isSubcategory_top _
  ingressive := comapPairStructure (⊤ : (Δ[1] : SSet.{u}).Subcomplex).ι (PairStructure.minimal _)
  strict _ := Iff.rfl

/-- In the subpair `(Δ¹, ιΔ¹)` of `Δ[1]♭` the edge `0 ⟶ 1` is not in `D†`.
Catalogue: ht-def-subpair-full-subpair. -/
theorem topSubpairMinimal_not_mem_edge01 :
    ¬ (topSubpairMinimal.{u}).ingressive.mem ⟨edge01, trivial⟩ :=
  not_isEquivalenceEdge_edge01

/-- The unit `K ⟶ N(hK)` sends an `n`-simplex `σ` to the chain whose `i`-th object is the
`i`-th vertex of `σ`. -/
theorem nerveAdjunction_unit_app_obj (K : SSet.{u}) {n : ℕ} (σ : K _⦋n⦌) (i : Fin (n + 1)) :
    ((nerveAdjunction.unit.app K).app (op ⦋n⦌) σ).obj i =
      (hoFunctor.obj.equiv K).symm (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ) := by
  rw [← nerveAdjunction_unit_app_vertex]
  exact (congrArg nerveEquiv (NatTrans.naturality_apply (nerveAdjunction.unit.app K)
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ)).symm

/-- The position `0, 1, 2` of an object of `ho(Δ²)`. -/
def hoPosTwo (x : hoFunctor.obj (Δ[2] : SSet.{u})) : Fin 3 :=
  stdSimplex.obj₀Equiv (hoFunctor.obj.equiv _ x)

/-- The subcategory of `ho(Δ²)` with all objects, the identities and the class of
`0 ⟶ 1` (`ho(Δ²)` is the poset `[2]`, so a morphism is determined by its ends). -/
def hoEdge01Two : Subcategory (hoFunctor.obj (Δ[2] : SSet.{u})) where
  obj := Set.univ
  hom {x y} _ := hoPosTwo x = hoPosTwo y ∨ (hoPosTwo x = 0 ∧ hoPosTwo y = 1)
  src_mem _ _ _ _ := trivial
  tgt_mem _ _ _ _ := trivial
  id_mem _ _ := Or.inl rfl
  comp_mem _ _ _ _ _ h h' := by
    rcases h with h | ⟨h₁, h₂⟩ <;> rcases h' with h' | ⟨h₁', h₂'⟩
    · exact Or.inl (h.trans h')
    · exact Or.inr ⟨h.trans h₁', h₂'⟩
    · exact Or.inr ⟨h₁, h'.symm.trans h₂⟩
    · exact absurd (h₂.symm.trans h₁') (by decide)

/-- The subcategory `⟨0 ⟶ 1⟩ ⊆ Δ²` on all vertices, the pullback of `N(hoEdge01Two)`
along the unit. -/
def edge01TwoSubcomplex : (Δ[2] : SSet.{u}).Subcomplex :=
  hoEdge01Two.nerveSubcomplex.preimage (nerveAdjunction.unit.app Δ[2])

/-- The `i`-th vertex `0, 1, 2` of an `n`-simplex of `Δ²`. -/
def vertexTwo {n : ℕ} (σ : (Δ[2] : SSet.{u}) _⦋n⦌) (i : Fin (n + 1)) : Fin 3 :=
  stdSimplex.obj₀Equiv ((Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ)

/-- An `n`-simplex of `Δ²` lies in `⟨0 ⟶ 1⟩` iff each pair of its vertices `i ≤ j` is
equal or is `0, 1`. -/
theorem mem_edge01TwoSubcomplex_iff {n : ℕ} (σ : (Δ[2] : SSet.{u}) _⦋n⦌) :
    σ ∈ (edge01TwoSubcomplex.{u}).obj (op ⦋n⦌) ↔ ∀ ⦃i j : Fin (n + 1)⦄, i ≤ j →
      vertexTwo σ i = vertexTwo σ j ∨ (vertexTwo σ i = 0 ∧ vertexTwo σ j = 1) := by
  have key (i : Fin (n + 1)) :
      hoPosTwo (((nerveAdjunction.unit.app Δ[2]).app (op ⦋n⦌) σ).obj i) = vertexTwo σ i := by
    rw [nerveAdjunction_unit_app_obj, hoPosTwo, Equiv.apply_symm_apply, vertexTwo]
  constructor
  · intro h i j hij
    have := h.2 hij
    rw [← key i, ← key j]
    exact this
  · intro h
    refine ⟨fun _ => trivial, fun i j hij => ?_⟩
    have := h hij
    rw [← key i, ← key j] at this
    exact this

/-- Every vertex of `Δ²` lies in `⟨0 ⟶ 1⟩`. -/
theorem vertex_mem_edge01TwoSubcomplex (x : (Δ[2] : SSet.{u}) _⦋0⦌) :
    x ∈ (edge01TwoSubcomplex.{u}).obj (op ⦋0⦌) :=
  (mem_edge01TwoSubcomplex_iff x).2 fun i j _ => by
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    exact Or.inl rfl

/-- The proper, non-full subpair `(⟨0 ⟶ 1⟩, ι⟨0 ⟶ 1⟩)` of `Δ[2]♭`: `D ⊆ Δ²` has all three
vertices, the identities and the edge `0 ⟶ 1` (not `1 ⟶ 2`), and `D†` is its equivalences
(Barwick, On the algebraic K-theory of higher categories, Definition 1.11 (1.11.5)).
Catalogue: ht-def-subpair-full-subpair. -/
def edge01TwoSubpair : Pair.Subpair (Pair.minimal (Δ[2] : SSet.{u})) where
  obj := edge01TwoSubcomplex
  isSubcategory := ⟨hoEdge01Two, rfl⟩
  ingressive := comapPairStructure edge01TwoSubcomplex.ι (PairStructure.minimal _)
  strict _ := Iff.rfl

/-- The edge `0 ⟶ 1` lies in the subpair `⟨0 ⟶ 1⟩` of `Δ[2]♭`.
Catalogue: ht-def-subpair-full-subpair. -/
theorem edge01Two_mem_edge01TwoSubpair :
    edge01Two.{u} ∈ (edge01TwoSubpair.{u}).obj.obj (op ⦋1⦌) :=
  (mem_edge01TwoSubcomplex_iff _).2 (by decide)

/-- The edge `0 ⟶ 1` of the subpair `⟨0 ⟶ 1⟩` of `Δ[2]♭` is not in `D†`.
Catalogue: ht-def-subpair-full-subpair. -/
theorem edge01Two_not_mem_ingressive_edge01TwoSubpair :
    ¬ (edge01TwoSubpair.{u}).ingressive.mem ⟨edge01Two, edge01Two_mem_edge01TwoSubpair⟩ :=
  not_isEquivalenceEdge_edge01Two

/-- The edge `1 ⟶ 2` does not lie in the subpair `⟨0 ⟶ 1⟩` of `Δ[2]♭`.
Catalogue: ht-def-subpair-full-subpair. -/
theorem edge12Two_not_mem_edge01TwoSubpair :
    edge12Two.{u} ∉ (edge01TwoSubpair.{u}).obj.obj (op ⦋1⦌) := fun h => by
  have := (mem_edge01TwoSubcomplex_iff _).1 h (i := 0) (j := 1) (by decide)
  revert this
  decide

/-- The subpair `⟨0 ⟶ 1⟩` of `Δ[2]♭` is not full: `1` and `2` lie in it, `1 ⟶ 2` does not.
Catalogue: ht-def-subpair-full-subpair. -/
theorem not_isFull_edge01TwoSubpair : ¬ (edge01TwoSubpair.{u}).IsFull := fun h =>
  edge12Two_not_mem_edge01TwoSubpair
    ((congrArg (fun A : (Δ[2] : SSet.{u}).Subcomplex => edge12Two.{u} ∈ A.obj (op ⦋1⦌)) h).mpr
      fun _ => vertex_mem_edge01TwoSubcomplex _)

end PairSanity
