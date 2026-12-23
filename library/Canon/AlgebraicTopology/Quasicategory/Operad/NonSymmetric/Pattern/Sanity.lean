import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Pattern
import Canon.AlgebraicTopology.Quasicategory.CategoricalPattern
import Canon.AlgebraicTopology.SimplicialSet.Cone.Sanity

universe u

section

open CategoryTheory Limits Simplicial Opposite SimplexCategory

namespace SSet.PatternSanity

open CategoricalPattern

/-- The edge `op ⦋0⦌ → op ⦋1⦌` of `N(Δᵒᵖ)`: the degeneracy `σ 0 : ⦋1⦌ → ⦋0⦌`. -/
abbrev sEdge : deltaOpNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌).op)

/-- A degenerate edge has equal endpoints. -/
theorem δ_eq_of_mem_degenerate {Y : SSet.{u}} {e : Y _⦋1⦌} (h : e ∈ Y.degenerate 1) :
    Y.δ 0 e = Y.δ 1 e := by
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 (degenerate_eq_iUnion_range_σ
    (X := Y) (n := 0)) e).1 h)
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  exact (δ_comp_σ_self_apply (0 : Fin 1) y).trans (δ_comp_σ_succ_apply (0 : Fin 1) y).symm

/-- `s⁰` is not degenerate (its endpoints `[0]`, `[1]` differ). -/
theorem sEdge_not_degenerate : sEdge.{u} ∉ deltaOpNerve.{u}.degenerate 1 := fun h => by
  have h1 : (op ⦋1⦌ : SimplexCategoryᵒᵖ) = op ⦋0⦌ :=
    congrArg (fun x : deltaOpNerve.{u} _⦋0⦌ => x.down.obj 0) (δ_eq_of_mem_degenerate h)
  exact absurd (congrArg (fun x : SimplexCategoryᵒᵖ => x.unop.len) h1) (by decide)

/-- The object `[n] → [0]` (the inert `const 0 : ⦋0⦌ → ⦋n⦌`) of `G_{[n]/}`. -/
def toZero (n : ℕ) : ElementaryUnder n :=
  StructuredArrow.mk (Y := (⟨⟨op ⦋0⦌⟩, by simp only [zero_le]⟩ : ElementaryOp))
    (⟨(SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op, ⟨0, fun j => by fin_cases j; rfl⟩⟩ :
      (⟨op ⦋n⦌⟩ : InertOp) ⟶ ⟨op ⦋0⦌⟩)

/-- `K_{[0]}` is empty: there is no inert map `[0] → [1]` in `Δᵒᵖ`. -/
theorem segalUnder_zero_isEmpty : IsEmpty (SegalUnder 0) := ⟨fun y => by
  obtain ⟨c, hc⟩ := y.obj.hom.property
  have h1 : _ = c + 1 := hc ⟨1, Nat.lt_succ_of_le y.property.symm.le⟩
  have hlt := (y.obj.hom.hom.unop.toOrderHom ⟨1, Nat.lt_succ_of_le y.property.symm.le⟩).isLt
  change _ < 1 at hlt
  omega⟩

/-- The map out of a simplicial set with no vertices. -/
def ofIsEmpty {K : SSet.{u}} (hK : IsEmpty (K _⦋0⦌)) (Y : SSet.{u}) : K ⟶ Y where
  app n := ↾fun x => (hK.false (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim
  naturality _ _ _ := by
    ext x
    exact (hK.false (K.map (SimplexCategory.const ⦋0⦌ _ 0).op x)).elim

/-- Relative to the identity, every cone is a limit diagram. -/
theorem isJoinRelativeLimit_id {X K : SSet.{u}} (c : leftCone K ⟶ X) :
    IsJoinRelativeLimit (𝟙 X) c :=
  fun _ _ _ σ τ _ h => ⟨τ, h.trans (Category.comp_id σ), Category.comp_id τ⟩

/-- The marked edges of a `P`-fibered object lie over marked edges of `P`. -/
theorem IsFibered.mem_markedEdges {S : SSet.{u}} {P : CategoricalPattern S}
    {X : SSet.MarkedOver S Unit} (h : P.IsFibered X) {e : X.obj _⦋1⦌} (he : e ∈ X.marked ()) :
    X.hom.app _ e ∈ P.markedEdges :=
  ((h.marked_iff e).1 he).1

/-- A cone diagram of `P` on an empty `K_α` forces a `P`-fibered object to have a vertex (the
cone point of the extended section). -/
theorem IsFibered.nonempty_of_isEmpty {S : SSet.{u}} {P : CategoricalPattern S}
    {X : SSet.MarkedOver S Unit} (h : P.IsFibered X) (α : P.Index)
    (hK : IsEmpty ((P.diagramBase α) _⦋0⦌)) : Nonempty (X.obj _⦋0⦌) := by
  obtain ⟨s, -, -⟩ := h.extend_section α (ofIsEmpty hK _)
    ⟨by ext n x; exact (hK.false ((P.diagramBase α).map
        (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim,
      fun e => (hK.false ((P.diagramBase α).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e)).elim⟩
  exact ⟨(s ≫ pullback.fst _ _).app _ (yonedaEquiv (leftConePoint.app _))⟩

/-- The expected characterisation of `IsFibered` (HA Example B.0.21), stated and NOT proved: for the canonical
pattern `(S, all edges, all 2-simplices, ∅)` the fibered objects are the coCartesian fibrations
marked by their coCartesian edges. Unproved: it needs HTT 2.4.2.8 (locally coCartesian over every
edge and composable over every triangle implies coCartesian), absent from Canon. -/
def IsFiberedCanonicalTest : Prop :=
  ∀ (S : SSet.{u}) (X : MarkedOver S Unit),
    (canonical S).IsFibered X ↔
      IsCocartesianFibration X.hom ∧ X.marked () = cocartesianEdges X.hom

/-- The canonical pattern (`SSet.CategoricalPattern.canonical`) is the cone-free pattern with
every edge marked.
See more: Lurie, Higher Algebra, Example B.0.21.
Catalogue: ht-def-p-fibered-object. -/
theorem canonical_eq_ofMarkingNoCones (S : SSet.{u}) :
    canonical S = ofMarkingNoCones S Set.univ (Set.subset_univ _) :=
  rfl

/-- `IsCocartesianSection` on `π_α` agrees with `SSet.CategoricalPattern.CocartesianSection`.
See more: Lurie, Higher Algebra, Definition B.0.19 (part 3).
Catalogue: ht-def-p-fibered-object. -/
theorem exists_cocartesianSection_iff {C : SSet.{u}} (P : CategoricalPattern C)
    (K : MarkedOver C Unit) (α : P.Index)
    (s : leftCone (P.diagramBase α) ⟶ pullback K.hom (P.diagram α)) :
    (∃ t : P.CocartesianSection K α, t.1 = s) ↔
      IsCocartesianSection (pullback.snd K.hom (P.diagram α)) s :=
  ⟨fun ⟨t, ht⟩ => ht ▸ t.2, fun h => ⟨⟨s, h⟩, rfl⟩⟩

/-- The exclusion for `π`-limits: over `Δ[0]`, with `K = ∅`, a vertex of `Δ[0] ⨿ Δ[0]` (here
`K(Bool)`) is not a `π`-limit (the `m = 0` extension along `∂Δ[1] ⊆ Δ[1]` of the two distinct
vertices fails). Proved at universe `0` as `isJoinRelativeLimitExclusion` below. -/
def IsJoinRelativeLimitExclusion : Prop :=
  ¬ IsJoinRelativeLimit
    (stdSimplex.isTerminalObj₀.from ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)))
    (SSet.const (X := leftCone ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}))
      (⟨true⟩ : ULift.{u} Bool))

/-- `O_ns`: the cone diagrams over `[0]` are on the empty `K_{[0]}` (so `X_{[0]}` is a limit of
the empty diagram). -/
theorem nonSymmetricOperad_diagramBase_isEmpty (α : nonSymmetricOperad.{u}.Index)
    (h : α.1 = 0) : IsEmpty ((nonSymmetricOperad.diagramBase α) _⦋0⦌) := by
  obtain ⟨n, d⟩ := α
  obtain rfl : n = 0 := h
  exact ⟨fun x => segalUnder_zero_isEmpty.false (x.down.obj 0)⟩

/-- `O_ns`: the degeneracy `s⁰` is not marked. -/
theorem sEdge_not_mem_nonSymmetricOperad : sEdge.{u} ∉ nonSymmetricOperad.{u}.markedEdges := by
  rintro (⟨j, h, -⟩ | h)
  · change j + 1 ≤ 0 at h
    omega
  · exact sEdge_not_degenerate h

/-- `M`: the degeneracy `s⁰` is marked. -/
theorem sEdge_mem_monoidal : sEdge.{u} ∈ monoidal.{u}.markedEdges := Set.mem_univ _

/-- `M`: the cone diagrams over `[0]` are on the empty `K_{[0]}`. -/
theorem monoidal_diagramBase_isEmpty (α : monoidal.{u}.Index) (h : α.1 = 0) :
    IsEmpty ((monoidal.diagramBase α) _⦋0⦌) := by
  obtain ⟨n, d⟩ := α
  obtain rfl : n = 0 := h
  exact ⟨fun x => segalUnder_zero_isEmpty.false (x.down.obj 0)⟩

/-- `O_ns^gen`: every cone diagram is on a nonempty `G_{[n]/}`. -/
theorem generalizedOperad_diagramBase_nonempty (α : generalizedOperad.{u}.Index) :
    Nonempty ((generalizedOperad.diagramBase α) _⦋0⦌) :=
  ⟨ULift.up (ComposableArrows.mk₀ (toZero α.1))⟩

/-- `O_ns^gen`: the degeneracy `s⁰` is not marked. -/
theorem sEdge_not_mem_generalizedOperad : sEdge.{u} ∉ generalizedOperad.{u}.markedEdges := by
  rintro (⟨j, h, -⟩ | h)
  · change j + 1 ≤ 0 at h
    omega
  · exact sEdge_not_degenerate h

/-- `D`: the degeneracy `s⁰` is marked. -/
theorem sEdge_mem_double : sEdge.{u} ∈ double.{u}.markedEdges := Set.mem_univ _

/-- `D`: every cone diagram is on a nonempty `G_{[n]/}`. -/
theorem double_diagramBase_nonempty (α : double.{u}.Index) :
    Nonempty ((double.diagramBase α) _⦋0⦌) :=
  ⟨ULift.up (ComposableArrows.mk₀ (toZero α.1))⟩

/-- `O_ns^triv`: every edge of `N(Δᵒᵖ_int)` is marked. -/
theorem mem_trivialOperad (e : (uliftFunctor.obj (nerve InertOp) : SSet.{u}) _⦋1⦌) :
    e ∈ trivialOperad.{u}.markedEdges := Set.mem_univ _

/-- `O_ns^triv`: every cone diagram is on a nonempty `G_{[n]/}`. -/
theorem trivialOperad_diagramBase_nonempty (α : trivialOperad.{u}.Index) :
    Nonempty ((trivialOperad.diagramBase α) _⦋0⦌) :=
  ⟨ULift.up (ComposableArrows.mk₀ (toZero α.1))⟩

/-- `P^eq`: the invertible edge of the walking isomorphism `N(WalkingIso)` is marked. -/
theorem coherentIso_hom_mem_equivalences :
    coherentIso.hom.edge ∈ (equivalences coherentIso.{u}).markedEdges :=
  Or.inl ⟨coherentIso.invStructHom.ofEq rfl⟩

/-- `P^eq`: the inverse of a marked equivalence is marked. -/
theorem inv_mem_equivalences {C : SSet.{u}} (e : C _⦋1⦌) (I : Edge.InvStruct (Edge.mk' e)) :
    I.inv.edge ∈ (equivalences C).markedEdges :=
  Or.inl ⟨I.invStructInv.ofEq rfl⟩

/-- `P^coCart_{C,D}`: the edges of `D` are marked. -/
theorem mem_cocartesianOver {C : SSet.{u}} (D : C.Subcomplex) {e : C _⦋1⦌}
    (he : e ∈ D.obj (op ⦋1⦌)) : e ∈ (cocartesianOver C D).markedEdges :=
  Or.inl he

/-- `P^coCart_{C,∅}`: with `D` empty only the identities are marked. -/
theorem cocartesianOver_bot (C : SSet.{u}) :
    (cocartesianOver C ⊥).markedEdges = C.degenerate 1 :=
  Set.empty_union _

/-- Composable arrows all of whose objects are `c`, `c` having one endomorphism, are equal. -/
theorem composableArrows_eq {C : Type*} [Category C] {c : C} (hc : Subsingleton (c ⟶ c))
    {n : ℕ} {A B : ComposableArrows C n} (hA : ∀ i, A.obj i = c) (hB : ∀ i, B.obj i = c) :
    A = B := by
  have key : ∀ {a b : C}, a = c → b = c → Subsingleton (a ⟶ b) := by
    rintro _ _ rfl rfl; exact hc
  exact ComposableArrows.ext (fun i => (hA i).trans (hB i).symm)
    fun i hi => (key (hA _) (hA _)).elim _ _

/-- The nerve of a cone all of whose vertices are `F(∗)` is the constant map at `F(∗)`. -/
theorem isNerveCone_const {J C : Type} [SmallCategory J] [SmallCategory C]
    (F : WithInitial J ⥤ C) (hF : ∀ j, F.obj (.of j) = F.obj .star)
    (hC : Subsingleton (F.obj .star ⟶ F.obj .star)) :
    IsNerveCone.{u} F (SSet.const (ULift.up (ComposableArrows.mk₀ (F.obj .star)))) := by
  have hF' : ∀ j, F.obj j = F.obj .star := by
    rintro (j | _)
    exacts [hF j, rfl]
  refine ⟨?_, ?_, fun x ε _ _ => ?_⟩
  · ext n s
    exact ULift.ext _ _ (composableArrows_eq hC (fun _ => rfl) fun _ => hF' _)
  · exact ULift.ext _ _ (composableArrows_eq hC (fun _ => rfl) fun _ => rfl)
  · refine ULift.ext _ _ (composableArrows_eq hC (fun _ => rfl) fun i => ?_)
    fin_cases i
    exacts [rfl, hF x]

/-- `IsNerveCone` excludes a wrong cone point: the constant map at `[1]` is not the nerve of the
Segal cone over `[0]`, whose cone point is `[0]`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
theorem not_isNerveCone_const_one : ¬ IsNerveCone.{u} (SimplexCategory.segalCone 0)
    (SSet.const (ULift.up (ComposableArrows.mk₀ (op ⦋1⦌)))) :=
  fun h => absurd (congrArg (fun x : deltaOpNerve.{u} _⦋0⦌ => (x.down.obj 0).unop.len) h.2.1)
    (by decide)

/-- A pattern built from nerve cones has a cone diagram over `n` as soon as the cone `F n` has
all its vertices at `F n (∗)`, which has one endomorphism. -/
theorem ofNerveCones_index_exists {C : Type} [SmallCategory C]
    (M : Set ((uliftFunctor.obj (nerve C) : SSet.{u}) _⦋1⦌))
    (hM : (uliftFunctor.obj (nerve C) : SSet.{u}).degenerate 1 ⊆ M) (J : ℕ → Type)
    [∀ n, SmallCategory (J n)] (F : ∀ n, WithInitial (J n) ⥤ C) (n : ℕ)
    (hF : ∀ j, (F n).obj (.of j) = (F n).obj .star)
    (hC : Subsingleton ((F n).obj .star ⟶ (F n).obj .star)) :
    ∃ α : (ofNerveCones M hM J F).Index, α.1 = n :=
  ⟨⟨n, _, isNerveCone_const (F n) hF hC,
    fun _ => hM ⟨0, by omega, SimplexCategory.const _ _ 0, _, rfl⟩⟩, rfl⟩

/-- `[0]` has one endomorphism in `Δᵒᵖ`. -/
theorem subsingleton_op_zero : Subsingleton ((op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋0⦌) :=
  ⟨fun _ _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩

/-- `[0]` has one endomorphism in `Δᵒᵖ_int`. -/
theorem subsingleton_inertOp_zero : Subsingleton ((⟨op ⦋0⦌⟩ : InertOp) ⟶ ⟨op ⦋0⦌⟩) :=
  ⟨fun _ _ => WideSubcategory.hom_ext _ (subsingleton_op_zero.elim _ _)⟩

/-- The only object of `G_{[0]/}` is `[0] → [0]`: an inert `[k] → [0]` of `Δ` has `k = 0`. -/
theorem elementaryUnder_zero_right (j : ElementaryUnder 0) : j.right.obj.obj = op ⦋0⦌ := by
  have hk : j.right.obj.obj.unop.len = 0 := by
    have h1 := j.right.property
    have h2 : j.right.obj.obj.unop.len ≠ 1 := fun h => segalUnder_zero_isEmpty.false ⟨j, h⟩
    omega
  exact Opposite.unop_injective (SimplexCategory.ext hk)

/-- `O_ns`: the Segal cone over `[0]` is a cone diagram (the index is inhabited at `n = 0`). -/
theorem nonSymmetricOperad_index_zero : ∃ α : nonSymmetricOperad.{u}.Index, α.1 = 0 :=
  ofNerveCones_index_exists _ _ _ _ 0 (fun j => (segalUnder_zero_isEmpty.false j).elim)
    subsingleton_op_zero

/-- `M`: the Segal cone over `[0]` is a cone diagram. -/
theorem monoidal_index_zero : ∃ α : monoidal.{u}.Index, α.1 = 0 :=
  ofNerveCones_index_exists _ _ _ _ 0 (fun j => (segalUnder_zero_isEmpty.false j).elim)
    subsingleton_op_zero

/-- `O_ns^gen`: the cone on `G_{[0]/}` is a cone diagram. -/
theorem generalizedOperad_index_zero : ∃ α : generalizedOperad.{u}.Index, α.1 = 0 :=
  ofNerveCones_index_exists _ _ _ _ 0 elementaryUnder_zero_right subsingleton_op_zero

/-- `D`: the cone on `G_{[0]/}` is a cone diagram. -/
theorem double_index_zero : ∃ α : double.{u}.Index, α.1 = 0 :=
  ofNerveCones_index_exists _ _ _ _ 0 elementaryUnder_zero_right subsingleton_op_zero

/-- `O_ns^triv`: the cone on `G_{[0]/}` in `Δᵒᵖ_int` is a cone diagram. -/
theorem trivialOperad_index_zero : ∃ α : trivialOperad.{u}.Index, α.1 = 0 :=
  ofNerveCones_index_exists _ _ _ _ 0
    (fun j => congrArg (fun x => (⟨x⟩ : InertOp)) (elementaryUnder_zero_right j))
    subsingleton_inertOp_zero

/-- The empty simplicial set over `S`. -/
def emptyOver (S : SSet.{u}) : MarkedOver S Unit :=
  ⟨(⊥ : S.Subcomplex).toSSet, (⊥ : S.Subcomplex).ι, fun _ => ∅, fun _ x _ => by
    obtain ⟨y, hy⟩ := x
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hy⟩

/-- A pattern with a cone diagram on a `K_α` without vertices has no empty fibered object. -/
theorem not_isFibered_emptyOver {S : SSet.{u}} (P : CategoricalPattern S) (α : P.Index)
    (hK : IsEmpty ((P.diagramBase α) _⦋0⦌)) : ¬ P.IsFibered (emptyOver S) := fun h => by
  obtain ⟨⟨x, hx⟩⟩ := IsFibered.nonempty_of_isEmpty h α hK
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx

/-- `O_ns`: the empty object is not `O_ns`-fibered (`K_{[0]} = ∅` forces `X_{[0]} ≃ ∗`). -/
theorem not_isFibered_emptyOver_nonSymmetricOperad :
    ¬ nonSymmetricOperad.{u}.IsFibered (emptyOver _) := by
  obtain ⟨α, hα⟩ := nonSymmetricOperad_index_zero.{u}
  exact not_isFibered_emptyOver _ α (nonSymmetricOperad_diagramBase_isEmpty α hα)

/-- `M`: the empty object is not `M`-fibered. -/
theorem not_isFibered_emptyOver_monoidal : ¬ monoidal.{u}.IsFibered (emptyOver _) := by
  obtain ⟨α, hα⟩ := monoidal_index_zero.{u}
  exact not_isFibered_emptyOver _ α (monoidal_diagramBase_isEmpty α hα)

/-- `N(Δᵒᵖ)` over itself with every edge marked. -/
def allMarked : MarkedOver deltaOpNerve.{u} Unit :=
  ⟨deltaOpNerve, 𝟙 _, fun _ => Set.univ, fun _ => Set.subset_univ _⟩

/-- `O_ns`: `N(Δᵒᵖ)` over itself with every edge marked is not `O_ns`-fibered: the marking of a
fibered object lies over the inert edges, and `s⁰` is not inert. -/
theorem not_isFibered_allMarked_nonSymmetricOperad :
    ¬ nonSymmetricOperad.{u}.IsFibered allMarked := fun h =>
  sEdge_not_mem_nonSymmetricOperad ((h.marked_iff sEdge).1 trivial).1

/-- The cone point of `elementaryInertCone n` is `[n]`. -/
theorem elementaryInertCone_star (n : ℕ) :
    ((elementaryInertCone n).obj WithInitial.star).obj = op ⦋n⦌ := rfl

/-- The leg of `elementaryInertCone n` at `x : [n] → [k]` of `G_{[n]/}` is `x`. -/
theorem elementaryInertCone_leg (n : ℕ) (x : ElementaryUnder n) :
    (elementaryInertCone n).map (WithInitial.homTo x) = x.hom := rfl

/-- The legs of `elementaryInertCone n` are those of `elementaryCone n` (the inert maps). -/
theorem elementaryInertCone_leg_hom (n : ℕ) (x : ElementaryUnder n) :
    ((elementaryInertCone n).map (WithInitial.homTo x)).hom =
      (elementaryCone n).map (WithInitial.homTo x) := rfl

/-- The edge `0 → 1` of `Δ[1]`. -/
def edge01 : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.edge 1 0 1 (by decide)

/-- `P^eq`: the edge `0 → 1` of `Δ[1]` is not an equivalence, so it is not marked. -/
theorem edge01_not_mem_equivalences : edge01 ∉ (equivalences (Δ[1] : SSet.{0})).markedEdges := by
  rintro (h | h)
  · obtain ⟨I⟩ := h
    have e1 := congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom 0) I.inv.src_eq
    have e2 := congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom 0) I.inv.tgt_eq
    change (stdSimplex.objEquiv I.inv.edge).toOrderHom 0 = 1 at e1
    change (stdSimplex.objEquiv I.inv.edge).toOrderHom 1 = 0 at e2
    have hm := (stdSimplex.objEquiv I.inv.edge).toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
    rw [e1, e2] at hm
    exact absurd hm (by decide)
  · have : (Δ[1] : SSet.{0}).δ 0 edge01 ≠ Δ[1].δ 1 edge01 := by decide
    exact this (δ_eq_of_mem_degenerate h)

/-- `P^eq_{Δ⁰}`: the only edge of `Δ[0]` is degenerate, and it is the marking. -/
theorem equivalences_stdSimplex_zero :
    (equivalences (Δ[0] : SSet.{u})).markedEdges = (Δ[0] : SSet.{u}).degenerate 1 := by
  refine Set.union_eq_right.2 fun e _ => ?_
  refine ⟨0, by omega, SimplexCategory.const _ _ 0, (Δ[0] : SSet.{u}).δ 0 e, ?_⟩
  exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- Every edge is coCartesian for an isomorphism. -/
theorem mem_cocartesianEdges_of_isIso {E B : SSet.{u}} (p : E ⟶ B) [IsIso p] (e : E _⦋1⦌) :
    e ∈ cocartesianEdges p := fun _ σ τ _ sq =>
  ⟨⟨{ l := τ ≫ inv p
      fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
      fac_right := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }⟩⟩

/-- An isomorphism is a coCartesian fibration. -/
theorem isCocartesianFibration_of_isIso {E B : SSet.{u}} (p : E ⟶ B) [IsIso p] :
    IsCocartesianFibration p :=
  ⟨MorphismProperty.rlp_of_isIso _ _, fun x g hg => ⟨(inv p).app _ g, by
    have h := NatTrans.naturality_apply (inv p) (SimplexCategory.δ (1 : Fin 2)).op g
    simp only [SimplicialObject.δ] at hg ⊢
    rw [← h, hg, ← NatTrans.comp_app_apply, IsIso.hom_inv_id, NatTrans.id_app, types_id_apply],
    by rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id, NatTrans.id_app, types_id_apply],
    mem_cocartesianEdges_of_isIso p _⟩⟩

/-- Over the identity, every edge is locally coCartesian. -/
theorem isCocartesianOver_id {S : SSet.{u}} {n : ℕ} (σ : S _⦋n⦌) (ι : (Δ[n] : SSet.{u}) _⦋1⦌)
    (e : S _⦋1⦌) : IsCocartesianOver (𝟙 S) σ ι e :=
  fun _ _ _ => mem_cocartesianEdges_of_isIso _ _

/-- `S` over itself by the identity, marked by the marked edges of `P`. -/
def selfMarked {S : SSet.{u}} (P : CategoricalPattern S) : MarkedOver S Unit :=
  ⟨S, 𝟙 S, fun _ => P.markedEdges, fun _ => P.degenerate_subset_markedEdges⟩

instance {S : SSet.{u}} (P : CategoricalPattern S) : IsIso (selfMarked P).hom :=
  inferInstanceAs (IsIso (𝟙 S))

/-- `S` over itself, marked by `P`, is `P`-fibered (the terminal `P`-fibered object). -/
theorem isFibered_selfMarked {S : SSet.{u}} (P : CategoricalPattern S) :
    P.IsFibered (selfMarked P) where
  innerFibration := MorphismProperty.rlp_of_isIso _ _
  cocartesianFibration _ _ := isCocartesianFibration_of_isIso _
  marked_iff _ := ⟨fun h => ⟨h, isCocartesianOver_id _ _ _⟩, fun h => h.1⟩
  marked_triangle _ _ _ _ := isCocartesianOver_id _ _ _
  extend_section α s₀ hs₀ := by
    refine ⟨pullback.lift (P.diagram α : _ ⟶ (selfMarked P).obj) (𝟙 _)
      (Category.comp_id _), ⟨pullback.lift_snd _ _ _, fun _ =>
        mem_cocartesianEdges_of_isIso _ _⟩, ?_⟩
    erw [pullback.lift_fst]
    have h : pullback.fst (selfMarked P).hom (leftConeIncl.app _ ≫ P.diagram α) =
        pullback.snd _ _ ≫ leftConeIncl.app _ ≫ P.diagram α :=
      (Category.comp_id _).symm.trans pullback.condition
    have h' : leftConeIncl.app _ ≫ P.diagram α =
        s₀ ≫ pullback.snd _ _ ≫ leftConeIncl.app _ ≫ P.diagram α := by
      rw [← Category.assoc, hs₀.1, Category.id_comp]
    exact h'.trans (congrArg (s₀ ≫ ·) h).symm
  isLimit _ _ _ := isJoinRelativeLimit_id _

/-- The associative non-symmetric ∞-operad: `N(Δᵒᵖ)` over itself, the inert edges (and the
identities) marked. -/
def associativeOperad : MarkedOver deltaOpNerve.{0} Unit :=
  selfMarked nonSymmetricOperad.{0}

/-- The associative operad `N(Δᵒᵖ) → N(Δᵒᵖ)` is `O_ns`-fibered: a non-symmetric ∞-operad, the
terminal one (degenerate: its structure map is the identity).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.2.3,
Examples 3.2.4(i).
Catalogue: ht-def-p-fibered-object. -/
theorem associativeOperad_isFibered : nonSymmetricOperad.{0}.IsFibered associativeOperad :=
  isFibered_selfMarked _

open MonoidalCategory CartesianMonoidalCategory

/-- The constant simplicial set `K(B)`. -/
abbrev discrete (B : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj B

/-- A map from a standard simplex to `K(B)` is constant. -/
theorem discrete_app_eq {B : Type u} {m : ℕ} (g : Δ[m] ⟶ discrete B) (k : SimplexCategoryᵒᵖ)
    (y : Δ[m].obj k) : g.app k y = yonedaEquiv g := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply g]
  rfl

/-- `K(B)` is a Kan complex. -/
theorem kanComplex_discrete (B : Type u) : KanComplex (discrete B) := by
  rw [KanComplex.iff]
  intro n i f hf
  have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i),
      yonedaEquiv (f j hj) = yonedaEquiv (f k hk) := by
    obtain _ | n := n
    · intro j k hj hk
      obtain rfl : j = k := by omega
      rfl
    · have hlt : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i), j < k →
          yonedaEquiv (f j hj) = yonedaEquiv (f k hk) := fun j k hj hk hjk => by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (hf j k hj hk hjk) (op ⦋n⦌)) (yonedaEquiv (𝟙 _))
        simp only [NatTrans.comp_app_apply] at h
        rwa [discrete_app_eq, discrete_app_eq] at h
      intro j k hj hk
      rcases lt_trichotomy j k with h | rfl | h
      · exact hlt j k hj hk h
      · rfl
      · exact (hlt k j hk hj h).symm
  let j₀ : Fin (n + 2) := if i = 0 then 1 else 0
  have hj₀ : j₀ ≠ i := by
    simp only [j₀]; split_ifs with h
    · rw [h]; exact Fin.zero_ne_one.symm
    · exact Ne.symm h
  let x : B := yonedaEquiv (f j₀ hj₀)
  refine ⟨(yonedaEquiv (X := discrete B) (n := ⦋n + 1⦌)).symm x, fun j hj => ?_⟩
  apply yonedaEquiv.injective
  rw [← discrete_app_eq (stdSimplex.δ j ≫ _) (op ⦋n⦌) (yonedaEquiv (𝟙 _)),
    NatTrans.comp_app_apply, discrete_app_eq, Equiv.apply_symm_apply, key]

/-- `K(B) × S → S` lifts against every horn. -/
instance hasLiftingProperty_horn_snd (B : Type u) (S : SSet.{u}) (n : ℕ) (i : Fin (n + 2)) :
    HasLiftingProperty Λ[n + 1, i].ι (snd (discrete B) S) :=
  ⟨fun {σ τ} sq => by
    have := kanComplex_discrete B
    obtain ⟨ρ, hρ⟩ := KanComplex.hornFilling (σ ≫ fst _ _)
    exact ⟨⟨{ l := lift ρ τ
              fac_left := by
                apply CartesianMonoidalCategory.hom_ext
                · rw [Category.assoc, lift_fst, ← hρ]
                · rw [Category.assoc, lift_snd, sq.w]
              fac_right := lift_snd _ _ }⟩⟩⟩

/-- Lifting against `i` is inherited by pullbacks. -/
theorem hasLiftingProperty_pullback_snd {A B X Y T : SSet.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    (g : T ⟶ Y) [HasLiftingProperty i p] : HasLiftingProperty i (pullback.snd p g) :=
  ⟨fun {σ τ} sq => by
    have sq' : CommSq (σ ≫ pullback.fst p g) i p (τ ≫ g) :=
      ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, sq.w, Category.assoc]⟩
    exact ⟨⟨{ l := pullback.lift sq'.lift τ (by rw [sq'.fac_right])
              fac_left := pullback.hom_ext
                (by rw [Category.assoc, pullback.lift_fst, sq'.fac_left])
                (by rw [Category.assoc, pullback.lift_snd, sq.w])
              fac_right := pullback.lift_snd _ _ _ }⟩⟩⟩

/-- A map lifting against every horn is an inner fibration. -/
theorem innerFibrations_of_horn {X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ (n : ℕ) (i : Fin (n + 2)), HasLiftingProperty Λ[n + 1, i].ι p) : innerFibrations p :=
  fun _ _ _ hi => by
    obtain ⟨i, -, -⟩ := hi
    exact h _ i

/-- For a map lifting against every horn, every edge is coCartesian. -/
theorem mem_cocartesianEdges_of_horn {X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ (n : ℕ) (i : Fin (n + 2)), HasLiftingProperty Λ[n + 1, i].ι p) (e : X _⦋1⦌) :
    e ∈ cocartesianEdges p := fun n _ _ _ sq => by
  have := h (n + 1) 0
  exact HasLiftingProperty.sq_hasLift sq

/-- The pullbacks of `K(B) × S → S` lift against every horn. -/
theorem hasLiftingProperty_horn_pullback (B : Type u) {S T : SSet.{u}} (g : T ⟶ S) (n : ℕ)
    (i : Fin (n + 2)) : HasLiftingProperty Λ[n + 1, i].ι (pullback.snd (snd (discrete B) S) g) :=
  hasLiftingProperty_pullback_snd _ _ _

/-- The pullback of `K(B) × S → S` along an edge `Δ¹ → S` is a coCartesian fibration. -/
theorem isCocartesianFibration_pullback_snd (B : Type u) {S : SSet.{u}} (f : S _⦋1⦌) :
    IsCocartesianFibration (pullback.snd (snd (discrete B) S) (yonedaEquiv.symm f)) := by
  refine ⟨innerFibrations_of_horn _ (hasLiftingProperty_horn_pullback B _), fun x g hg => ?_⟩
  let b : B := (pullback.fst (snd (discrete B) S) (yonedaEquiv.symm f) ≫
    fst (discrete B) S).app (op ⦋0⦌) x
  let a : Δ[1] ⟶ discrete B ⊗ S := lift (SSet.const b) (yonedaEquiv.symm g ≫ yonedaEquiv.symm f)
  let ℓ : Δ[1] ⟶ pullback (snd (discrete B) S) (yonedaEquiv.symm f) :=
    pullback.lift a (yonedaEquiv.symm g) (lift_snd _ _)
  have hδ : stdSimplex.δ 1 ≫ yonedaEquiv.symm g = yonedaEquiv.symm x ≫ pullback.snd _ _ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_comp]
    exact congrArg _ hg
  refine ⟨yonedaEquiv ℓ, ?_, ?_, mem_cocartesianEdges_of_horn _
    (hasLiftingProperty_horn_pullback B _) _⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply]
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [ℓ, a, Category.assoc, pullback.lift_fst_assoc, lift_fst, comp_const]
        rw [yonedaEquiv_symm_comp]
        exact yonedaEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
      · simp only [ℓ, a, Category.assoc, pullback.lift_fst_assoc, lift_snd]
        rw [reassoc_of% hδ, pullback.condition]
    · simp only [ℓ, Category.assoc, pullback.lift_snd]
      exact hδ
  · rw [← yonedaEquiv_comp]
    simp only [ℓ, pullback.lift_snd, Equiv.apply_symm_apply]

/-- `K(B) × S → S` over `S`, marked by the edges over marked edges of `P`. -/
def foldOver (B : Type u) {S : SSet.{u}} (P : CategoricalPattern S) : MarkedOver S Unit :=
  ⟨discrete B ⊗ S, snd _ _, fun _ => {e | (snd (discrete B) S).app _ e ∈ P.markedEdges},
    fun _ e he => P.degenerate_subset_markedEdges (by
      obtain ⟨m, hm, f, hf, y, rfl⟩ := (mem_degenerate_iff _ _).1 he
      exact (mem_degenerate_iff _ _).2 ⟨m, hm, f, hf, _, (NatTrans.naturality_apply _ _ _).symm⟩)⟩

/-- Over `K(B) × S → S` every edge is coCartesian in every pullback `X ×_S Δⁿ`. -/
theorem isCocartesianOver_foldOver (B : Type u) {S : SSet.{u}} {n : ℕ} (σ : S _⦋n⦌)
    (ι : (Δ[n] : SSet.{u}) _⦋1⦌) (e : (discrete B ⊗ S) _⦋1⦌) :
    IsCocartesianOver (snd (discrete B) S) σ ι e := fun _ _ _ =>
  mem_cocartesianEdges_of_horn _ (hasLiftingProperty_horn_pullback B _) _

/-- ⸤Model: ht-def-p-fibered-object#1⸥. For a pattern `(S, M, all 2-simplices, ∅)` without cone
diagrams, the fold `K(B) × S → S` (`S ⨿ S → S` for `B = Bool`), marked by the edges over `M`, is
`P`-fibered: an inner fibration, every edge coCartesian in every pullback, (3) by the marking,
(5') and (6) vacuous. Its structure map is not an isomorphism (`not_isIso_fold`). For `M` all
edges this is an instance of HA Example B.0.21 (a coCartesian fibration, marked by its
coCartesian edges).
See more: Lurie, Higher Algebra, Definition B.0.19 (part 3), Example B.0.21.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.2.3.
Catalogue: ht-def-p-fibered-object. -/
theorem foldOver_isFibered (B : Type u) {S : SSet.{u}} (M : Set (S _⦋1⦌))
    (hM : S.degenerate 1 ⊆ M) :
    (ofMarkingNoCones S M hM).IsFibered (foldOver B (ofMarkingNoCones S M hM)) where
  innerFibration := innerFibrations_of_horn (snd (discrete B) S) fun _ _ => inferInstance
  cocartesianFibration f _ := isCocartesianFibration_pullback_snd B f
  marked_iff _ := ⟨fun h => ⟨h, isCocartesianOver_foldOver B _ _ _⟩, fun h => h.1⟩
  marked_triangle _ _ _ _ := isCocartesianOver_foldOver B _ _ _
  extend_section α := PEmpty.elim α
  isLimit α := PEmpty.elim α

/-- The fold `K(Bool) × S → S` is not an isomorphism when `S` has a vertex. -/
theorem not_isIso_fold {S : SSet.{u}} (s : S _⦋0⦌) : ¬ IsIso (snd (discrete (ULift Bool)) S) :=
  fun _ => by
  have h := ((isIso_iff_bijective ((snd (discrete (ULift Bool)) S).app (op ⦋0⦌))).1
    inferInstance).1
  have := @h ((⟨true⟩ : ULift Bool), s) ((⟨false⟩ : ULift Bool), s) rfl
  exact Bool.noConfusion (congrArg (fun p => ULift.down (Prod.fst p)) this)

open MonoidalCategory AugmentedSimplexCategory MonoidalCategory.ExternalProduct

/-- The inclusion `A ⟶ A ⋆ L` of the first join factor. -/
noncomputable def joinInl (A L : SSet.{0}) : A ⟶ join.obj (A, L) :=
  Functor.whiskerLeft inclusion.op
    (Augmented.presheafJoinInl (trivAugmentationPresheaf A) (trivAugmentationPresheaf L)
      (trivAugmentationPt L))

lemma presheafJoinInl_naturality {X X' Y Y' : AugmentedSimplexCategoryᵒᵖ ⥤ Type}
    (φ : X ⟶ X') (ψ : Y ⟶ Y')
    (y : Y.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) (y' : Y'.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ))
    (hy : ψ.app _ y = y') :
    φ ≫ Augmented.presheafJoinInl X' Y' y' =
      Augmented.presheafJoinInl X Y y ≫
        Augmented.presheafJoin.map ((φ, ψ) : (X, Y) ⟶ (X', Y')) := by
  subst hy
  ext a x
  have h := congrArg (fun t ↦ t (x, y)) (congrArg ConcreteCategory.hom (NatTrans.congr_app
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality
      ((externalProductBifunctor _ _ _).map ((φ, ψ) : (X, Y) ⟶ (X', Y')))) (a, 𝟙_ _)))
  dsimp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, tensor_obj, Functor.id_obj,
    externalProductBifunctor_obj_obj, Functor.id_map, NatTrans.comp_app, types_comp_apply,
    Functor.comp_map, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
    TypeCat.Fun.toFun_apply] at h ⊢
  erw [NatTrans.naturality_apply]
  exact congrArg _ h

/-- `joinInl` is natural in the first factor. -/
@[reassoc]
lemma joinInl_naturality {A A' : SSet.{0}} (L : SSet.{0}) (f : A ⟶ A') :
    joinInl A L ≫ join.map ((f, 𝟙 L) : (A, L) ⟶ (A', L)) = f ≫ joinInl A' L := by
  have h := presheafJoinInl_naturality (trivAugmentationPresheafMap f)
    (trivAugmentationPresheafMap (𝟙 L)) (trivAugmentationPt L) (trivAugmentationPt L)
    (Subsingleton.elim _ _)
  exact (congrArg (Functor.whiskerLeft inclusion.op) h).symm

/-- An empty simplicial set, trivially augmented, is corepresented by `⦋-1⦌`. -/
noncomputable def augEmpty' (K : SSet.{0}) (hK : ∀ n, IsEmpty (K.obj n)) :
    ConeSanity.aug K ≅ coyoneda.obj (op (𝟙_ AugmentedSimplexCategoryᵒᵖ)) :=
  ConeSanity.augEmpty K hK ≪≫
    NatIso.ofComponents (fun c ↦ (opEquiv (op WithInitial.star) c).symm.toIso) (fun _ ↦ rfl)

/-- The retraction `A ⋆ ∅ ⟶ A`. -/
noncomputable def joinEmptyRetraction (A E : SSet.{0}) (hE : ∀ n, IsEmpty (E.obj n)) :
    join.obj (A, E) ⟶ A :=
  Functor.whiskerLeft inclusion.op
    (Functor.descOfIsLeftKanExtension _ ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ Type).obj (ConeSanity.aug A, ConeSanity.aug E)))
      (ConeSanity.aug A)
      ((externalProductBifunctor _ _ Type).map
          ((𝟙 _, (augEmpty' E hE).hom) : (_, _) ⟶ (_, _)) ≫
        (ConeSanity.rightYonedaEquiv (𝟙_ _) (ConeSanity.aug A) (ConeSanity.aug A)).symm
          (Functor.whiskerRight (rightUnitorNatIso _).inv (ConeSanity.aug A))))

/-- The map out of a left Kan extension, on the unit. -/
lemma desc_unit_apply {X Y G : AugmentedSimplexCategoryᵒᵖ ⥤ Type}
    (β : (externalProductBifunctor _ _ Type).obj (X, Y) ⟶ tensor AugmentedSimplexCategoryᵒᵖ ⋙ G)
    (c : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ) (p : X.obj c.1 × Y.obj c.2) :
    (Functor.descOfIsLeftKanExtension _ ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ Type).obj (X, Y))) G β).app _
      (((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
        ((externalProductBifunctor _ _ Type).obj (X, Y))).app c p) = β.app c p :=
  by
  have := ConcreteCategory.congr_hom (Functor.descOfIsLeftKanExtension_fac_app _
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ Type).obj (X, Y))) G β c) p
  rwa [ConcreteCategory.comp_apply] at this

/-- Whiskering by the identity of the unit and the unitors cancel. -/
lemma unitor_cancel (W : AugmentedSimplexCategoryᵒᵖ ⥤ Type) (a : AugmentedSimplexCategoryᵒᵖ)
    (x : W.obj a) (p : 𝟙_ AugmentedSimplexCategoryᵒᵖ ⟶ 𝟙_ AugmentedSimplexCategoryᵒᵖ) :
    W.map (ρ_ a).hom (W.map (a ◁ p) (W.map ((rightUnitorNatIso _).inv.app a) x)) = x := by
  obtain rfl : p = 𝟙 _ := Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)
  rw [MonoidalCategory.whiskerLeft_id, Functor.map_id_apply, rightUnitorNatIso_inv_app,
    ← Functor.map_comp_apply, Iso.inv_hom_id, Functor.map_id_apply]

/-- The retraction of `A ⋆ ∅` to `A`, on presheaves. -/
lemma presheafJoinInl_retraction (A E : SSet.{0}) (hE : ∀ n, IsEmpty (E.obj n)) :
    Augmented.presheafJoinInl (trivAugmentationPresheaf A) (trivAugmentationPresheaf E)
      (trivAugmentationPt E) ≫
    Functor.descOfIsLeftKanExtension _ ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ Type).obj (ConeSanity.aug A, ConeSanity.aug E)))
      (ConeSanity.aug A)
      ((externalProductBifunctor _ _ Type).map
          ((𝟙 _, (augEmpty' E hE).hom) : (_, _) ⟶ (_, _)) ≫
        (ConeSanity.rightYonedaEquiv (𝟙_ _) (ConeSanity.aug A) (ConeSanity.aug A)).symm
          (Functor.whiskerRight (rightUnitorNatIso _).inv (ConeSanity.aug A))) = 𝟙 _ := by
  ext a x
  rw [TypeCat.Fun.toFun_apply, TypeCat.Fun.toFun_apply]
  erw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  dsimp only [Augmented.presheafJoinInl, TypeCat.Fun.toFun_apply, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk]
  erw [NatTrans.naturality_apply]
  refine (congrArg (ConcreteCategory.hom ((ConeSanity.aug A).map (ρ_ a).hom))
    (desc_unit_apply _ (a, 𝟙_ _) (x, trivAugmentationPt E))).trans ?_
  exact unitor_cancel _ _ _ _

@[reassoc]
lemma joinInl_retraction (A E : SSet.{0}) (hE : ∀ n, IsEmpty (E.obj n)) :
    joinInl A E ≫ joinEmptyRetraction A E hE = 𝟙 A :=
  congrArg (Functor.whiskerLeft inclusion.op) (presheafJoinInl_retraction A E hE)

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{1}

lemma emptySSet_isEmpty (n : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.obj n) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- Two maps into `∅^◁ ≅ Δ⁰` agree. -/
lemma leftCone_empty_hom_ext {Z : SSet.{0}} (f f' : Z ⟶ leftCone emptySSet) : f = f' := by
  obtain ⟨e⟩ := ConeSanity.leftCone_empty emptySSet emptySSet_isEmpty
  rw [← cancel_mono e.hom]
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Two maps out of `∅^◁` agreeing on the base vertex `Δ⁰ ⟶ Δ⁰ ⋆ ∅` agree. -/
lemma leftCone_empty_ext {Y : SSet.{0}} {f f' : leftCone emptySSet ⟶ Y}
    (h : joinInl Δ[0] emptySSet ≫ f = joinInl Δ[0] emptySSet ≫ f') : f = f' := by
  have hr : joinEmptyRetraction Δ[0] emptySSet emptySSet_isEmpty ≫ joinInl Δ[0] emptySSet =
      𝟙 (leftCone emptySSet) := leftCone_empty_hom_ext _ _
  rw [← Category.id_comp f, ← Category.id_comp f', ← hr]
  exact ((Category.assoc _ _ _).trans (congrArg _ h)).trans (Category.assoc _ _ _).symm

/-- The vertex `i` of `∂Δ[1]`. -/
def boundaryVertex (i : Fin 2) : (Δ[0] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) :=
  Subcomplex.lift (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) (by
    rintro m _ ⟨x, rfl⟩ hs
    obtain ⟨k, hk⟩ := hs i.rev
    change i = i.rev at hk
    fin_cases i <;> exact absurd hk (by decide))

/-- A map `Δ[1] ⟶ K(B)` takes one value on both vertices. -/
lemma stdSimplex_one_discrete {B : Type} (h : (Δ[1] : SSet.{0}) ⟶ discrete B) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ h =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ h := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_comp, discrete_app_eq,
    discrete_app_eq]

/-- A cone on `∅` is not a `π`-limit over `Δ⁰` when some `g : ∂Δ[1] ⟶ Y` sends `1` to its cone
point and the two vertices to different components (`q : Y ⟶ K(Bool)`). -/
theorem not_isJoinRelativeLimit {Y : SSet.{0}} (π : Y ⟶ Δ[0])
    (q : Y ⟶ discrete (ULift.{0} Bool)) (c : leftCone emptySSet ⟶ Y)
    (g : (∂Δ[1] : SSet.{0}) ⟶ Y) (hg : boundaryVertex 1 ≫ g = joinInl Δ[0] emptySSet ≫ c)
    (hq : boundaryVertex 0 ≫ g ≫ q ≠ boundaryVertex 1 ≫ g ≫ q) :
    ¬ IsJoinRelativeLimit π c := fun h => by
  let r := joinEmptyRetraction (∂Δ[1] : SSet.{0}) emptySSet emptySSet_isEmpty
  obtain ⟨ω, hω, -⟩ := h 0 (boundaryVertex 1) (Subcomplex.lift_ι _ _) (r ≫ g)
    (stdSimplex.isTerminalObj₀.from _)
    (leftCone_empty_ext (by
      change joinInl Δ[0] emptySSet ≫ join.map ((boundaryVertex 1, 𝟙 emptySSet) :
        (_, _) ⟶ (_, _)) ≫ r ≫ g = _
      rw [reassoc_of% joinInl_naturality, reassoc_of% joinInl_retraction, hg]))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have key (i : Fin 2) : boundaryVertex i ≫ g ≫ q =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ joinInl _ emptySSet ≫ ω ≫ q := by
    rw [show g ≫ q = joinInl _ emptySSet ≫ r ≫ g ≫ q from
      (joinInl_retraction_assoc _ _ _ _).symm, ← reassoc_of% hω]
    change boundaryVertex i ≫ joinInl _ emptySSet ≫ join.map (((∂Δ[1]).ι, 𝟙 emptySSet) :
      (_, _) ⟶ (_, _)) ≫ ω ≫ q = _
    rw [reassoc_of% joinInl_naturality, ← Category.assoc (boundaryVertex i)]
    rfl
  exact hq ((key 0).trans ((stdSimplex_one_discrete _).trans (key 1).symm))

/-- A simplex of `∂Δ[1]` is constant. -/
lemma boundary_one_const {m : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{0}).obj m)
    (hs : s ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj m) (j k : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom s j = stdSimplex.asOrderHom s k := by
  by_contra hne
  refine hs fun y => ?_
  by_cases hj : stdSimplex.asOrderHom s j = y
  · exact ⟨j, hj⟩
  · refine ⟨k, Fin.ext ?_⟩
    have h1 := Fin.val_ne_of_ne hne
    have h2 := Fin.val_ne_of_ne hj
    have := (stdSimplex.asOrderHom s j).isLt
    have := (stdSimplex.asOrderHom s k).isLt
    have := y.isLt
    omega

/-- `∂Δ[1] ⟶ K(Bool)`, separating the two vertices. -/
def boundaryBool : (∂Δ[1] : SSet.{0}) ⟶ discrete (ULift.{0} Bool) where
  app m := ↾fun s => ⟨decide (stdSimplex.asOrderHom s.1 0 = 1)⟩
  naturality m m' θ := by
    ext s
    change (⟨decide (stdSimplex.asOrderHom s.1 (θ.unop.toOrderHom 0) = 1)⟩ : ULift Bool) =
      ⟨decide (stdSimplex.asOrderHom s.1 0 = 1)⟩
    rw [boundary_one_const s.1 s.2 (θ.unop.toOrderHom 0) 0]

lemma boundaryVertex_boundaryBool (i : Fin 2) :
    boundaryVertex i ≫ boundaryBool =
      (SSet.const (⟨decide (i = 1)⟩ : ULift.{0} Bool) :
        (Δ[0] : SSet.{0}) ⟶ discrete (ULift.{0} Bool)) :=
  yonedaEquiv.injective rfl

/-- The exclusion for `π`-limits, proved at universe `0`. -/
theorem isJoinRelativeLimitExclusion : IsJoinRelativeLimitExclusion.{0} :=
  not_isJoinRelativeLimit _ (𝟙 _) _ boundaryBool
    (by rw [boundaryVertex_boundaryBool]; exact yonedaEquiv.injective rfl)
    (by
      show boundaryVertex 0 ≫ boundaryBool ≠ boundaryVertex 1 ≫ boundaryBool
      rw [boundaryVertex_boundaryBool, boundaryVertex_boundaryBool]
      exact fun h => Bool.noConfusion (congrArg ULift.down
        (congrArg (fun f => yonedaEquiv f) h)))

/-- The pattern on `Δ⁰` with one cone diagram, on `∅` (a terminal object is required). -/
noncomputable def pointPattern : CategoricalPattern (Δ[0] : SSet.{0}) where
  markedEdges := Set.univ
  markedTriangles := Set.univ
  degenerate_subset_markedEdges := Set.subset_univ _
  degenerate_subset_markedTriangles := Set.subset_univ _
  Index := PUnit
  diagramBase _ := emptySSet
  diagram _ := stdSimplex.isTerminalObj₀.from _
  diagram_edge_mem _ _ := trivial
  diagram_triangle_mem _ _ := trivial

/-- `K(Bool) × Δ⁰ → Δ⁰` is not fibered over `pointPattern`: the coCartesian section at
`(true, ∗)` is not a `π`-limit (the `isLimit` field). -/
theorem not_isFibered_foldOver_pointPattern :
    ¬ pointPattern.IsFibered (foldOver (ULift.{0} Bool) pointPattern) := fun h => by
  let c : leftCone emptySSet ⟶ discrete (ULift.{0} Bool) ⊗ Δ[0] :=
    lift (SSet.const ⟨true⟩) (stdSimplex.isTerminalObj₀.from _)
  let s : leftCone emptySSet ⟶ pullback (snd (discrete (ULift.{0} Bool)) Δ[0])
      (pointPattern.diagram PUnit.unit) :=
    pullback.lift c (𝟙 _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hl : IsJoinRelativeLimit (snd (discrete (ULift.{0} Bool)) Δ[0])
      (s ≫ pullback.fst (snd (discrete (ULift.{0} Bool)) Δ[0])
        (pointPattern.diagram PUnit.unit)) :=
    h.isLimit PUnit.unit s ⟨pullback.lift_snd _ _ _, fun _ =>
    mem_cocartesianEdges_of_horn _
      (hasLiftingProperty_horn_pullback _ _) _⟩
  simp only [s] at hl
  erw [pullback.lift_fst] at hl
  refine not_isJoinRelativeLimit _ (fst _ _) c
    (lift boundaryBool (stdSimplex.isTerminalObj₀.from _)) ?_ ?_ hl
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, lift_fst, boundaryVertex_boundaryBool]
    exact yonedaEquiv.injective rfl
  · rw [lift_fst, boundaryVertex_boundaryBool, boundaryVertex_boundaryBool]
    exact fun h => Bool.noConfusion (congrArg ULift.down
      (congrArg (fun f => yonedaEquiv f) h))

/-- The inert `[1] → [0]` of `Δᵒᵖ_int` (the vertex `0 : ⦋0⦌ ⟶ ⦋1⦌` of `Δ`), as an edge. -/
def inertEdge : (uliftFunctor.obj (nerve InertOp) : SSet.{u}) _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (⟨(SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op,
    ⟨0, fun j => by fin_cases j; rfl⟩⟩ : (⟨op ⦋1⦌⟩ : InertOp) ⟶ ⟨op ⦋0⦌⟩))

/-- `N(Δᵒᵖ_int)` over itself with only the degenerate edges marked. -/
def inertDegenerate : MarkedOver (uliftFunctor.obj (nerve InertOp) : SSet.{u}) Unit :=
  ⟨_, 𝟙 _, fun _ => (uliftFunctor.obj (nerve InertOp) : SSet.{u}).degenerate 1,
    fun _ => subset_rfl⟩

/-- `O_ns^triv`: `N(Δᵒᵖ_int)` over itself with only the degenerate edges marked is not
`O_ns^triv`-fibered: every edge is marked in `O_ns^triv` and coCartesian over the identity, so
(3) forces it marked, and the inert `[1] → [0]` is not degenerate. -/
theorem not_isFibered_inertDegenerate_trivialOperad :
    ¬ trivialOperad.{u}.IsFibered inertDegenerate := fun h => by
  have hm := (h.marked_iff inertEdge).2 ⟨Set.mem_univ _, isCocartesianOver_id _ _ _⟩
  have h1 : (⟨op ⦋0⦌⟩ : InertOp) = ⟨op ⦋1⦌⟩ := congrArg
    (fun x : (uliftFunctor.obj (nerve InertOp) : SSet.{u}) _⦋0⦌ => x.down.obj 0)
    (δ_eq_of_mem_degenerate hm)
  exact absurd (congrArg (fun x : InertOp => x.obj.unop.len) h1) (by decide)

/-- `P^coCart_{Δ[1], {0}}`: the edge `0 → 1` is not marked (it is neither in `D = {0}` nor
degenerate). -/
theorem edge01_not_mem_cocartesianOver :
    edge01 ∉ (cocartesianOver (Δ[1] : SSet.{0}) (stdSimplex.face {0})).markedEdges := by
  rintro (h | h)
  · rw [stdSimplex.mem_face_iff] at h
    exact absurd (h 1) (by decide)
  · have : (Δ[1] : SSet.{0}).δ 0 edge01 ≠ Δ[1].δ 1 edge01 := by decide
    exact this (δ_eq_of_mem_degenerate h)

/-- The vertex `j` of `Λ[2, 1]`. -/
def hornVertex (j : Fin 3) : (Δ[0] : SSet.{0}) ⟶ (Λ[2, 1] : SSet.{0}) :=
  Subcomplex.lift (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)) (by
    rintro m _ ⟨x, rfl⟩ hs
    have hk := Set.eq_univ_iff_forall.1 hs (if j = 0 then 2 else 0)
    rcases hk with ⟨k, hk⟩ | hk
    · change j = _ at hk
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.reduceEq, Fin.mk_one, one_ne_zero,
          Fin.reduceFinMk] at hk
    · fin_cases j <;>
        simp only [Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          ↓reduceIte, Set.mem_singleton_iff, Fin.reduceEq, one_ne_zero, zero_ne_one] at hk)

/-- `Λ[2, 1]` over `Δ⁰`, marked by its degenerate edges. -/
noncomputable def hornOver : MarkedOver (Δ[0] : SSet.{0}) Unit :=
  ⟨(Λ[2, 1] : SSet.{0}), stdSimplex.isTerminalObj₀.from _,
    fun _ => (Λ[2, 1] : SSet.{0}).degenerate 1, fun _ => subset_rfl⟩

/-- `Λ[2, 1] → Δ⁰` is not fibered over the canonical pattern on `Δ⁰` (the `innerFibration`
field): the identity of `Λ[2, 1]` has no filler, since a filler `Δ[2] ⟶ Λ[2, 1]` fixing the
vertices would put the top simplex of `Δ[2]` in the horn. -/
theorem not_isFibered_hornOver :
    ¬ (ofMarkingNoCones (Δ[0] : SSet.{0}) Set.univ (Set.subset_univ _)).IsFibered hornOver :=
  fun h => by
  have := h.innerFibration _
    (horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide) (by decide))
  have sq : CommSq (𝟙 (Λ[2, 1] : SSet.{0})) (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).ι
      hornOver.hom (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : sq.HasLift := this.sq_hasLift sq
  let l := sq.lift
  have hv (j : Fin 3) : stdSimplex.asOrderHom (yonedaEquiv (l ≫ Λ[2, 1].ι)) j = j := by
    have e : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j) ≫ l ≫ Λ[2, 1].ι =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j) := by
      show (hornVertex j ≫ Λ[2, 1].ι) ≫ l ≫ Λ[2, 1].ι = hornVertex j ≫ Λ[2, 1].ι
      rw [Category.assoc, sq.fac_left_assoc, Category.id_comp]
    have e2 := congrArg yonedaEquiv e
    rw [yonedaEquiv_comp] at e2
    have e3 : (l ≫ Λ[2, 1].ι).app _ ((Δ[2] : SSet.{0}).map
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op (yonedaEquiv (𝟙 _))) =
        (Δ[2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op (yonedaEquiv (𝟙 _)) := e2
    rw [NatTrans.naturality_apply] at e3
    exact congrArg (fun s => stdSimplex.asOrderHom s 0) e3
  exact (l.app _ (yonedaEquiv (𝟙 _))).2
    (Set.eq_univ_of_forall fun k => Or.inl ⟨k, hv k⟩)

/-- The map `Δ[1] ⟶ Δ[0]`. -/
abbrev intervalToPoint : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- `IsCocartesianOver` excludes: the edge `0 → 1` of `Δ[1]` is not coCartesian in
`Δ[1] ×_{Δ⁰} Δ[1] → Δ[1]` over the (degenerate) edge `σ` of `Δ⁰`.
See more: Lurie, Higher Algebra, Definition B.0.19 (part 3).
Catalogue: ht-def-p-fibered-object. -/
theorem not_isCocartesianOver_intervalToPoint (σ : (Δ[0] : SSet.{u}) _⦋1⦌) :
    ¬ IsCocartesianOver intervalToPoint.{u} σ (yonedaEquiv (𝟙 Δ[1])) (yonedaEquiv (𝟙 Δ[1])) := by
  intro h
  have hw : ∀ f g : (Δ[1] : SSet.{u}) ⟶ Δ[1], f ≫ intervalToPoint = g ≫ yonedaEquiv.symm σ :=
    fun _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _
  let v₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] := const (stdSimplex.obj₀Equiv.symm 0)
  let diag := pullback.lift (𝟙 Δ[1]) (𝟙 Δ[1]) (hw _ _)
  let vert := pullback.lift v₀ (𝟙 Δ[1]) (hw _ _)
  have hc : stdSimplex.δ (1 : Fin 2) ≫ diag = stdSimplex.δ 1 ≫ vert := by
    apply pullback.hom_ext
    · simp only [diag, vert, Category.assoc, pullback.lift_fst, Category.comp_id, v₀, comp_const]
      exact stdSimplex.δ_one_eq_const
    · simp only [diag, vert, Category.assoc, pullback.lift_snd]
  let τ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 1)
  have hsq : CommSq (horn₂₀.isPushout.desc _ _ hc) Λ[2, 0].ι (pullback.snd _ _) τ := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, pullback.lift_snd, ← Category.assoc, horn.ι_ι]
      exact ((SSet.stdSimplex.map_id _).symm.trans (congrArg SSet.stdSimplex.map
        (SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 2))).symm)).trans
          (SSet.stdSimplex.map_comp _ _)
    · rw [horn₂₀.isPushout.inr_desc_assoc, pullback.lift_snd, ← Category.assoc, horn.ι_ι]
      exact ((SSet.stdSimplex.map_id _).symm.trans (congrArg SSet.stdSimplex.map
        (SimplexCategory.δ_comp_σ_self (i := (1 : Fin 2))).symm)).trans
          (SSet.stdSimplex.map_comp _ _)⟩
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (stdSimplex.ext _ _ (by decide))
  obtain ⟨⟨l, hl, -⟩⟩ := h (yonedaEquiv diag)
    (by rw [← yonedaEquiv_comp, pullback.lift_fst]) (by rw [← yonedaEquiv_comp, pullback.lift_snd])
    0 _ τ (by rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc]) hsq
  have h₁ := horn₂₀.isPushout.inl_desc _ _ hc
  have h₂ := horn₂₀.isPushout.inr_desc _ _ hc
  rw [← hl, ← Category.assoc, horn.ι_ι] at h₁ h₂
  have a₁ := congrArg (fun t : Δ[1] _⦋1⦌ => t 1)
    (congrArg yonedaEquiv (congrArg (· ≫ pullback.fst _ _) h₁))
  have a₂ := congrArg (fun t : Δ[1] _⦋1⦌ => t 1)
    (congrArg yonedaEquiv (congrArg (· ≫ pullback.fst _ _) h₂))
  simp only [Category.assoc, diag, vert, pullback.lift_fst, stdSimplex.yonedaEquiv_δ_comp] at a₁ a₂
  change yonedaEquiv (l ≫ pullback.fst _ _) 1 = 1 at a₁
  change yonedaEquiv (l ≫ pullback.fst _ _) 2 = 0 at a₂
  have hm := (stdSimplex.asOrderHom (yonedaEquiv (l ≫ pullback.fst _ _))).monotone
    (show (1 : Fin 3) ≤ 2 by decide)
  change yonedaEquiv (l ≫ pullback.fst _ _) 1 ≤ yonedaEquiv (l ≫ pullback.fst _ _) 2 at hm
  rw [a₁, a₂] at hm
  exact absurd hm (by decide)

/-- `Δ[1] → Δ⁰` with every edge marked. -/
def intervalAllMarked : MarkedOver (Δ[0] : SSet.{u}) Unit :=
  ⟨Δ[1], intervalToPoint, fun _ => Set.univ, fun _ => Set.subset_univ _⟩

/-- `Δ[1] → Δ⁰` with every edge marked is not fibered over the canonical pattern on `Δ⁰`: the
marked edge `0 → 1` is not coCartesian in `Δ[1] ×_{Δ⁰} Δ[1]` (the second conjunct of
`marked_iff`).
See more: Lurie, Higher Algebra, Definition B.0.19 (part 3).
Catalogue: ht-def-p-fibered-object. -/
theorem not_isFibered_intervalAllMarked :
    ¬ (ofMarkingNoCones (Δ[0] : SSet.{u}) Set.univ (Set.subset_univ _)).IsFibered
      intervalAllMarked :=
  fun h => not_isCocartesianOver_intervalToPoint _
    ((h.marked_iff (yonedaEquiv (𝟙 Δ[1]))).1 (Set.mem_univ _)).2

/-- `Y → S` marked by `W` together with the degenerate edges. -/
def markedBy {S Y : SSet.{u}} (π : Y ⟶ S) (W : Set (Y _⦋1⦌)) : MarkedOver S Unit :=
  ⟨Y, π, fun _ => W ∪ Y.degenerate 1, fun _ => Set.subset_union_right⟩

/-- Test of `O_ns`: `π : Y → N(Δᵒᵖ)`, marked by its inert edges, is `O_ns`-fibered iff it is
a non-symmetric ∞-operad. Unproved: needs `N(J)^◁ ≅ N(J^◁)` and GH's proof.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
def NonSymmetricOperadTest : Prop :=
  ∀ {Y : SSet.{u}} (π : Y ⟶ deltaOpNerve.{u}),
    nonSymmetricOperad.IsFibered (markedBy π {e | IsPlanarInertEdge π e}) ↔
      IsPlanarInfinityOperad π

/-- Test of `M`: `π`, marked by its coCartesian edges, is `M`-fibered iff it is a coCartesian
fibration and a non-symmetric ∞-operad (a monoidal ∞-category). Unproved: as for `O_ns`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(ii).
Catalogue: ht-con-the-categorical-pattern-m-governing-monoidal-categories. -/
def MonoidalTestB : Prop :=
  ∀ {Y : SSet.{u}} (π : Y ⟶ deltaOpNerve.{u}),
    monoidal.IsFibered (markedBy π (cocartesianEdges π)) ↔
      IsCocartesianFibration π ∧ IsPlanarInfinityOperad π

/-- Test of `O_ns^gen`: `π`, marked by its inert edges, is `O_ns^gen`-fibered iff it is a
generalized non-symmetric ∞-operad. Unproved: needs `IsJoinRelativeLimit ↔ IsRelativeLimitCone`
along `N(J)^◁ ≅ N(J^◁)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(iii).
Catalogue: ht-con-the-categorical-pattern-o-ns-gen-governing-generalized-non-s. -/
def GeneralizedOperadTest : Prop :=
  ∀ {Y : SSet.{u}} (π : Y ⟶ deltaOpNerve.{u}),
    generalizedOperad.IsFibered (markedBy π {e | IsPlanarInertEdge π e}) ↔
      IsGeneralizedNonSymmetricOperad π

/-- Test of `D`: `π`, marked by its coCartesian edges, is `D`-fibered iff it is a double
∞-category. Unproved: as for `O_ns^gen`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(iv).
Catalogue: ht-con-the-categorical-pattern-d-governing-double-categories. -/
def DoubleTest : Prop :=
  ∀ {Y : SSet.{u}} (π : Y ⟶ deltaOpNerve.{u}),
    double.IsFibered (markedBy π (cocartesianEdges π)) ↔ IsDoubleInfinityCategory π

/-- Test of `O_ns^triv` (GH §3.4, p. 30, after Lemma 3.4.4): composing with
`Δᵒᵖ_int → Δᵒᵖ` takes `O_ns^triv`-fibered objects to generalized non-symmetric ∞-operads.
Unproved: as for `O_ns^gen`, and it needs the inert-edge lifts over `Δᵒᵖ` from those over
`Δᵒᵖ_int`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.4.2.
Catalogue: ht-con-the-categorical-pattern-o-ns-triv. -/
def TrivialOperadTest : Prop :=
  ∀ X : MarkedOver (uliftFunctor.obj (nerve InertOp) : SSet.{u}) Unit,
    trivialOperad.IsFibered X → IsGeneralizedNonSymmetricOperad (X.hom ≫ inertDeltaOpInclusion)

/-- Test of `P^eq_C`: for a quasicategory `C`, `X` is `P^eq_C`-fibered iff `X` is a
quasicategory, `X → C` a categorical fibration and the marking the equivalences. Unproved: needs
HTT 2.4.6.5 (categorical fibrations to a quasicategory), absent from Canon.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.11,
second bullet.
Catalogue: ht-con-the-categorical-pattern-p-eq-c-and-the-over-category-cat-c. -/
def EquivalencesTest : Prop :=
  ∀ {C : SSet.{u}} [C.Quasicategory] (X : MarkedOver C Unit),
    (equivalences C).IsFibered X ↔
      X.obj.Quasicategory ∧ joyalFibrations X.hom ∧
        X.marked () = {e | Nonempty (Edge.InvStruct (Edge.mk' e))} ∪ X.obj.degenerate 1

/-- Test of `P^coCart_{C,D}`: `X` is fibered iff `X → C` is an inner fibration with
coCartesian lifts of the edges of `D`, marked by the coCartesian edges over `D₁` and the
identities. Unproved: (2) and (4) need HTT 2.4.2.8 (composability of locally coCartesian edges).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.11,
third bullet.
Catalogue: ht-con-the-categorical-pattern-p-cocart-c-d-and-the-category-cocart. -/
def CocartesianOverTest : Prop :=
  ∀ {C : SSet.{u}} (D : C.Subcomplex) (X : MarkedOver C Unit),
    (cocartesianOver C D).IsFibered X ↔
      innerFibrations X.hom ∧
        (∀ (x : X.obj _⦋0⦌) (g : C _⦋1⦌), g ∈ D.obj (op ⦋1⦌) → C.δ 1 g = X.hom.app _ x →
          ∃ f, X.obj.δ 1 f = x ∧ X.hom.app _ f = g ∧ f ∈ cocartesianEdges X.hom) ∧
        X.marked () = {f | X.hom.app _ f ∈ D.obj (op ⦋1⦌) ∪ C.degenerate 1 ∧
          f ∈ cocartesianEdges X.hom}

/-- `[m]^◁ = WithInitial (Fin (m + 1))` is thin. -/
instance thin_withInitial_fin (m : ℕ) : Quiver.IsThin (WithInitial (Fin (m + 1))) := by
  rintro (a | _) (b | _)
  · exact inferInstanceAs (Subsingleton (a ⟶ b))
  · exact inferInstanceAs (Subsingleton PEmpty)
  · exact inferInstanceAs (Subsingleton PUnit)
  · exact inferInstanceAs (Subsingleton PUnit)

/-- The vertices of `[0] ⊕ [m]`: `0` is the cone point, `i + 1` is the vertex `i` of `[m]`. -/
def prependObj (m : ℕ) (i : Fin (0 + m + 1 + 1)) : WithInitial (Fin (m + 1)) :=
  if h : (i : ℕ) = 0 then .star else .of ⟨i - 1, by omega⟩

/-- `[0] ⊕ [m] ⥤ [m]^◁`. -/
def prepend (m : ℕ) : Fin (0 + m + 1 + 1) ⥤ WithInitial (Fin (m + 1)) where
  obj := prependObj m
  map {i j} f := by
    have hij : (i : ℕ) ≤ j := leOfHom f
    unfold prependObj
    split_ifs with hi hj hj
    · exact 𝟙 _
    · exact WithInitial.starInitial.to _
    · exfalso; omega
    · exact (homOfLE (by rw [Fin.le_def]; dsimp only; omega) :
        (⟨i - 1, by omega⟩ : Fin (m + 1)) ⟶ ⟨j - 1, by omega⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The map `[0] ⊕ g : [0] ⊕ [m'] → [0] ⊕ [m]` fixes `0` and sends `i + 1` to `g i + 1`. -/
lemma whisker_val {m m' : SimplexCategory}
    (g : (WithInitial.of m' : AugmentedSimplexCategory) ⟶ WithInitial.of m)
    (i : Fin (0 + m'.len + 1 + 1)) :
    ((WithInitial.down ((WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ g)).toOrderHom i : ℕ) =
      if h : (i : ℕ) = 0 then 0
      else ((WithInitial.down g).toOrderHom ⟨i - 1, by omega⟩ : ℕ) + 1 := by
  change ((tensorHomOf (𝟙 ⦋0⦌) (WithInitial.down g)).toOrderHom i : ℕ) = _
  simp only [tensorHomOf, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.add_eq, mkHom, id_toOrderHom,
    OrderHom.id_coe, id_eq, comp_toOrderHom, SimplexCategory.eqToHom_toOrderHom, Hom.toOrderHom_mk,
    OrderHom.comp_coe, OrderEmbedding.toOrderHom_coe, OrderIso.coe_toOrderEmbedding,
    OrderHom.coe_mk, Function.comp_apply, Fin.castOrderIso_apply, Fin.val_cast,
    Fin.val_eq_zero_iff, dite_eq_ite]
  obtain ⟨_ | k, hk⟩ := i
  · rw [show Fin.cast (by omega) (⟨0, hk⟩ : Fin (0 + m'.len + 1 + 1)) =
      Fin.castAdd (m'.len + 1) (0 : Fin 1) from Fin.ext rfl, Fin.addCases_left]
    simp only [Fin.isValue, Fin.val_castAdd, Fin.val_eq_zero, Fin.zero_eta, ↓reduceIte]
  · rw [show Fin.cast (by omega) (⟨k + 1, hk⟩ : Fin (0 + m'.len + 1 + 1)) =
      Fin.natAdd 1 (⟨k, by omega⟩ : Fin (m'.len + 1)) from
        Fin.ext (by simp only [Fin.cast_mk, Fin.natAdd_mk]; omega),
      Fin.addCases_right]
    simp only [Fin.val_natAdd, Fin.mk_eq_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, add_tsub_cancel_right]
    omega

/-- `WithInitial.map` preserves composition (on the nose). -/
lemma withInitial_map_comp {A B C : Type*} [Category A] [Category B] [Category C]
    (F : A ⥤ B) (G : B ⥤ C) :
    WithInitial.map (F ⋙ G) = WithInitial.map F ⋙ WithInitial.map G :=
  CategoryTheory.Functor.ext_of_iso (WithInitial.mapComp F G) (by rintro (_ | _) <;> rfl)
    (by rintro (_ | _) <;> rfl)

/-- `prepend` is natural in `[m]`. -/
lemma prepend_naturality {m m' : SimplexCategory}
    (g : (WithInitial.of m' : AugmentedSimplexCategory) ⟶ WithInitial.of m) :
    prepend m'.len ⋙ WithInitial.map (SimplexCategory.toCat.map (WithInitial.down g)).toFunctor =
      (SimplexCategory.toCat.map (WithInitial.down
        ((WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ g))).toFunctor ⋙ prepend m.len :=
  CategoryTheory.Functor.ext (fun i => by
    have hv := whisker_val g i
    change (WithInitial.map (SimplexCategory.toCat.map (WithInitial.down g)).toFunctor).obj
        (prependObj m'.len i) = prependObj m.len ((WithInitial.down
          ((WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ g)).toOrderHom i)
    unfold prependObj
    split_ifs at hv ⊢ with h1 h2 h2
    · rfl
    · exact absurd hv h2
    · omega
    · change WithInitial.of ((WithInitial.down g).toOrderHom _) = _
      congr 1
      ext
      simp only [hv]
      omega) (fun _ _ _ => (thin_withInitial_fin _ _ _).elim _ _)

variable (J : Type) [SmallCategory J]

/-- The nerve at universe `0`. -/
abbrev nerve0 (C : Type) [SmallCategory C] : SSet.{0} := uliftFunctor.obj (nerve C)

/-- Prepending the cone point. -/
def coneStep : (b : AugmentedSimplexCategory) → (ConeSanity.aug (nerve0 J)).obj (op b) →
    (tensorLeft (op (WithInitial.of ⦋0⦌)) ⋙ ConeSanity.aug (nerve0 (WithInitial J))).obj (op b) :=
  fun b y => match b, y with
  | WithInitial.star, _ => (ULift.up (ComposableArrows.mk₀ .star) : (nerve0 (WithInitial J)) _⦋0⦌)
  | WithInitial.of m, y =>
    (ULift.up (prepend m.len ⋙ WithInitial.map y.down) : (nerve0 (WithInitial J)) _⦋0 + m.len + 1⦌)

/-- Prepending the cone point, natural over `Δ₊`. -/
def coneNat : ConeSanity.aug (nerve0 J) ⟶
    tensorLeft (op (WithInitial.of ⦋0⦌)) ⋙ ConeSanity.aug (nerve0 (WithInitial J)) where
  app b := TypeCat.ofHom (coneStep J b.unop)
  naturality := by
    rintro ⟨b⟩ ⟨b'⟩ ⟨f⟩
    cases b <;> cases b'
    · rename_i m m'
      ext y
      change ULift.up (prepend m'.len ⋙ WithInitial.map
          ((SimplexCategory.toCat.map (WithInitial.down f)).toFunctor ⋙ y.down)) =
        ULift.up ((SimplexCategory.toCat.map (WithInitial.down
          ((WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ f))).toFunctor ⋙
          prepend m.len ⋙ WithInitial.map y.down)
      exact congrArg ULift.up ((congrArg (fun H => prepend m'.len ⋙ H)
        (withInitial_map_comp _ y.down)).trans (((CategoryTheory.Functor.assoc _ _ _).symm.trans
          (congrArg (· ⋙ WithInitial.map y.down) (prepend_naturality f))).trans
            (CategoryTheory.Functor.assoc _ _ _)))
    · rename_i m
      ext y
      change ULift.up (ComposableArrows.mk₀ WithInitial.star) =
        ULift.up ((SimplexCategory.toCat.map (WithInitial.down
          ((WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ f))).toFunctor ⋙
          prepend m.len ⋙ WithInitial.map y.down)
      have h0 : ((WithInitial.down ((WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ f)).toOrderHom
          0 : ℕ) = 0 := by
        have e : (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ f = inl _ _ := by
          obtain rfl : f = WithInitial.starInitial.to _ := WithInitial.starInitial.hom_ext _ _
          exact (Category.id_comp _).symm
        rw [e]
        exact congrArg Fin.val (inl'_eval ⦋0⦌ m 0)
      congr 1
      refine ComposableArrows.ext₀ ?_
      change WithInitial.star = (WithInitial.map y.down).obj (prependObj m.len _)
      unfold prependObj
      split_ifs with h
      · rfl
      · exact absurd h0 h
    · exact f.elim
    · ext y
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      rfl

open MonoidalCategory.ExternalProduct

/-- `aug Δ⁰ × aug N(J) ⟶ (− ⊕ −)^* aug N(J^◁)`: `(p, y) ↦ p^*(∗ ⋆ y)`. -/
noncomputable def coneExt : (externalProductBifunctor _ _ Type).obj
    (ConeSanity.aug Δ[0], ConeSanity.aug (nerve0 J)) ⟶
      tensor AugmentedSimplexCategoryᵒᵖ ⋙ ConeSanity.aug (nerve0 (WithInitial J)) :=
  (externalProductBifunctor _ _ Type).map
      ((ConeSanity.augStdSimplexZero'.hom, 𝟙 _) : (_, _) ⟶ (_, _)) ≫
    (ConeSanity.leftYonedaEquiv _ _ _).symm (coneNat J)

/-- `Δ⁰ ⋆ N(J) ⟶ N(J^◁)` on presheaves over `Δ₊`, out of the Kan extension. -/
noncomputable def coneDesc : Augmented.presheafJoin.obj
    (ConeSanity.aug Δ[0], ConeSanity.aug (nerve0 J)) ⟶ ConeSanity.aug (nerve0 (WithInitial J)) :=
  Functor.descOfIsLeftKanExtension _ ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
    ((externalProductBifunctor _ _ Type).obj (ConeSanity.aug Δ[0], ConeSanity.aug (nerve0 J))))
    (ConeSanity.aug (nerve0 (WithInitial J))) (coneExt J)

/-- The comparison `N(J)^◁ ⟶ N(J^◁)`, out of the join. -/
noncomputable def coneComparison : leftCone (nerve0 J) ⟶ nerve0 (WithInitial J) :=
  Functor.whiskerLeft inclusion.op (coneDesc J)

/-- `coneExt` on a pair `(p, y)`. -/
lemma coneExt_app (c : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ)
    (p : (ConeSanity.aug Δ[0]).obj c.1 × (ConeSanity.aug (nerve0 J)).obj c.2) :
    (coneExt J).app c p = (ConeSanity.aug (nerve0 (WithInitial J))).map
      ((ConeSanity.augStdSimplexZero'.hom.app c.1 p.1) ▷ c.2) ((coneNat J).app c.2 p.2) := rfl

/-- The base inclusion `[m] → [0] ⊕ [m]` followed by `prepend` is the inclusion into `[m]^◁`. -/
lemma inr_prepend (m : SimplexCategory) :
    (SimplexCategory.toCat.map (inr' ⦋0⦌ m)).toFunctor ⋙ prepend m.len =
      (WithInitial.incl : Fin (m.len + 1) ⥤ _) :=
  CategoryTheory.Functor.ext (fun (i : Fin (m.len + 1)) => by
    have hv : ((inr' ⦋0⦌ m).toOrderHom i : ℕ) = 1 + i := by
      rw [inr'_eval]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.val_cast, Fin.val_natAdd]
    change prependObj m.len ((inr' ⦋0⦌ m).toOrderHom i) = WithInitial.of i
    unfold prependObj
    split_ifs with h
    · omega
    · congr 1
      ext
      simp only [hv]
      omega) (fun _ _ _ => (thin_withInitial_fin _ _ _).elim _ _)

/-- `(∗ → [0]) ⊕ [b]`, composed with the unitor, is the right summand inclusion. -/
lemma whiskerRight_leftUnitor (q : op (WithInitial.of ⦋0⦌) ⟶ 𝟙_ AugmentedSimplexCategoryᵒᵖ)
    (b : AugmentedSimplexCategoryᵒᵖ) :
    q ▷ b ≫ (λ_ b).hom = (inr (WithInitial.of ⦋0⦌) b.unop).op := by
  apply Quiver.Hom.unop_inj
  rw [unop_comp, unop_hom_leftUnitor, unop_whiskerRight, inr]
  congr 2

/-- On the base, the comparison is `N(J) ⟶ N(J^◁)`. -/
lemma coneComparison_incl :
    leftConeIncl.app (nerve0 J) ≫ coneComparison J =
      uliftFunctor.map (nerveMap (WithInitial.incl : J ⥤ _)) := by
  ext ⟨n⟩ y
  refine (NatTrans.naturality_apply (coneDesc J)
    (λ_ (op (WithInitial.of n))).hom (((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ Type).obj (ConeSanity.aug Δ[0],
        ConeSanity.aug (nerve0 J)))).app (𝟙_ _, op (WithInitial.of n))
          ((trivAugmentationPt Δ[0], y) : _ × _))).trans ?_
  refine (congrArg (ConcreteCategory.hom ((ConeSanity.aug (nerve0 (WithInitial J))).map
    (λ_ (op (WithInitial.of n))).hom)) (desc_unit_apply (coneExt J) (𝟙_ _, op (WithInitial.of n))
      (trivAugmentationPt Δ[0], y))).trans ?_
  rw [coneExt_app, ← Functor.map_comp_apply]
  erw [whiskerRight_leftUnitor]
  change ULift.up ((SimplexCategory.toCat.map (inr' ⦋0⦌ n)).toFunctor ⋙ prepend n.len ⋙
    WithInitial.map y.down) = ULift.up (y.down ⋙ WithInitial.incl)
  exact congrArg ULift.up (((CategoryTheory.Functor.assoc _ _ _).symm.trans
    (congrArg (· ⋙ WithInitial.map y.down) (inr_prepend n))).trans rfl)

/-- `[0]` has one endomorphism in `Δ₊ᵒᵖ`. -/
lemma endo_zero_eq_id (h : (op (WithInitial.of ⦋0⦌) : AugmentedSimplexCategoryᵒᵖ) ⟶
    op (WithInitial.of ⦋0⦌)) : h = 𝟙 _ :=
  Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)

/-- The comparison sends the cone point to `∗`. -/
lemma coneComparison_point :
    (coneComparison J).app (op ⦋0⦌) (yonedaEquiv (leftConePoint.app (nerve0 J))) =
      ULift.up (ComposableArrows.mk₀ WithInitial.star) := by
  refine (NatTrans.naturality_apply (coneDesc J)
    (ρ_ (op (WithInitial.of ⦋0⦌))).hom (((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ Type).obj (ConeSanity.aug Δ[0],
        ConeSanity.aug (nerve0 J)))).app (op (WithInitial.of ⦋0⦌), 𝟙_ _)
          ((yonedaEquiv (𝟙 Δ[0]), trivAugmentationPt (nerve0 J)) : _ × _))).trans ?_
  refine (congrArg (ConcreteCategory.hom ((ConeSanity.aug (nerve0 (WithInitial J))).map
    (ρ_ (op (WithInitial.of ⦋0⦌))).hom)) (desc_unit_apply (coneExt J)
      (op (WithInitial.of ⦋0⦌), 𝟙_ _)
        (yonedaEquiv (𝟙 Δ[0]), trivAugmentationPt (nerve0 J)))).trans ?_
  rw [coneExt_app, ← Functor.map_comp_apply]
  erw [endo_zero_eq_id (_ ≫ _), Functor.map_id_apply]
  rfl

/-- `N(F)` on an edge `mk₁ f` is `mk₁ (F f)`. -/
lemma mk₁_comp {D E : Type*} [Category D] [Category E] {a b : D} (f : a ⟶ b) (F : D ⥤ E) :
    ComposableArrows.mk₁ f ⋙ F = ComposableArrows.mk₁ (F.map f) :=
  (ComposableArrows.mk₁_hom _).symm.trans (congrArg ComposableArrows.mk₁ (by
    simp only [Nat.reduceAdd, Functor.comp_obj, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      ComposableArrows.hom, ComposableArrows.map', homOfLE_leOfHom, Functor.comp_map,
      ComposableArrows.mk₁_map, ComposableArrows.Mk₁.map]
    rfl))

/-- Two maps out of an object equal to the cone point agree. -/
lemma hom_eq_of_eq_star {a b : WithInitial J} (ha : a = WithInitial.star) (f g : a ⟶ b) :
    f = g := by
  subst ha
  exact WithInitial.starInitial.hom_ext f g

/-- `N(F) ∘ c` is the nerve of the cone `F : J^◁ ⥤ C`. -/
theorem isNerveCone_comparison {C : Type} [SmallCategory C] (F : WithInitial J ⥤ C) :
    IsNerveCone.{0} F (coneComparison J ≫ uliftFunctor.map (nerveMap F)) := by
  refine ⟨?_, ?_, fun x ε h1 h0 => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ uliftFunctor.map (nerveMap F)) (coneComparison_incl J)).trans rfl)
  · change (uliftFunctor.map (nerveMap F)).app _ ((coneComparison J).app _ _) = _
    rw [coneComparison_point]
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  · have hs : (nerve0 (WithInitial J)).δ 1 ((coneComparison J).app _ ε) =
        ULift.up (ComposableArrows.mk₀ WithInitial.star) := by
      refine (NatTrans.naturality_apply (coneComparison J) _ ε).symm.trans ?_
      erw [h1]
      exact coneComparison_point J
    have ht : (nerve0 (WithInitial J)).δ 0 ((coneComparison J).app _ ε) =
        ULift.up (ComposableArrows.mk₀ (WithInitial.of x)) := by
      refine (NatTrans.naturality_apply (coneComparison J) _ ε).symm.trans ?_
      erw [h0]
      exact congrArg (fun g => g.app (op ⦋0⦌) (ULift.up (ComposableArrows.mk₀ x)))
        (coneComparison_incl J)
    have h0' : ((coneComparison J).app _ ε).down.left = WithInitial.star :=
      congrArg (fun z => z.down.obj 0) hs
    have h1' : ((coneComparison J).app _ ε).down.right = WithInitial.of x :=
      congrArg (fun z => z.down.obj 0) ht
    have he : (coneComparison J).app _ ε = ULift.up (ComposableArrows.mk₁ (WithInitial.homTo x)) :=
      ULift.ext _ _ (ComposableArrows.ext₁ h0' h1' (hom_eq_of_eq_star J h0' _ _))
    change (uliftFunctor.map (nerveMap F)).app _ ((coneComparison J).app _ ε) = _
    rw [he]
    exact ULift.ext _ _ (mk₁_comp _ F)

/-- A pattern built from nerve cones has a cone diagram over every `n` at which the cone `F n`
carries every morphism of `J_n^◁` to a marked edge. -/
theorem ofNerveCones_index_of_edges {C : Type} [SmallCategory C]
    (M : Set ((uliftFunctor.obj (nerve C) : SSet.{0}) _⦋1⦌))
    (hM : (uliftFunctor.obj (nerve C) : SSet.{0}).degenerate 1 ⊆ M) (J : ℕ → Type)
    [∀ n, SmallCategory (J n)] (F : ∀ n, WithInitial (J n) ⥤ C) (n : ℕ)
    (hF : ∀ {a b : WithInitial (J n)} (f : a ⟶ b),
      (ULift.up (ComposableArrows.mk₁ ((F n).map f)) : (uliftFunctor.obj (nerve C) : SSet.{0}) _⦋1⦌)
        ∈ M) :
    ∃ α : (ofNerveCones M hM J F).Index, α.1 = n :=
  ⟨⟨n, coneComparison (J n) ≫ uliftFunctor.map (nerveMap (F n)),
    isNerveCone_comparison (J n) (F n), fun e => by
      have key : (coneComparison (J n) ≫ uliftFunctor.map (nerveMap (F n))).app _ e =
          ULift.up (ComposableArrows.mk₁ ((F n).map ((coneComparison (J n)).app _ e).down.hom)) :=
        ULift.ext _ _ ((congrArg (· ⋙ F n) (ComposableArrows.mk₁_hom _).symm).trans
          (mk₁_comp _ _))
      rw [key]
      exact hF _⟩, rfl⟩

/-- An inert map of `Δ` (`j ↦ c + j`) is a subinterval inclusion. -/
lemma isInert_of_inert {a b : SimplexCategory} {f : a ⟶ b} (hf : SimplexCategory.inert f) :
    SimplexCategory.IsInert f := by
  obtain ⟨c, hc⟩ := hf
  have hl := (f.toOrderHom (Fin.last _)).isLt
  rw [hc] at hl
  refine ⟨c, by simp only [Fin.val_last] at hl; omega, ?_⟩
  ext j : 3
  rw [Fin.ext_iff, hc]
  change c + (j : ℕ) = j + c
  omega

/-- The cone `(G_{[n]/})^◁ → Δᵒᵖ` carries every morphism to an inert one. -/
lemma inert_elementaryCone_map (n : ℕ) {a b : WithInitial (ElementaryUnder n)} (f : a ⟶ b) :
    SimplexCategory.inert ((elementaryCone n).map f).unop := by
  rcases a with a | _ <;> rcases b with b | _
  · exact ((StructuredArrow.proj _ _ ⋙ ObjectProperty.ι _).map (WithInitial.down f)).2
  · exact f.elim
  · exact b.hom.2
  · exact MorphismProperty.id_mem _ _

/-- An edge of `N(Δᵒᵖ)` whose map is inert is marked in `O_ns`, `O_ns^gen`. -/
lemma mk₁_mem_inert {x y : SimplexCategoryᵒᵖ} (g : x ⟶ y) (hg : SimplexCategory.inert g.unop) :
    (ULift.up (ComposableArrows.mk₁ g) : deltaOpNerve.{0} _⦋1⦌) ∈
      {e | IsInertDeltaOpEdge e} ∪ deltaOpNerve.degenerate 1 :=
  Or.inl (isInert_of_inert hg)

/-- `O_ns`: the Segal cone over every `[n]` is a cone diagram. -/
theorem nonSymmetricOperad_index (n : ℕ) : ∃ α : nonSymmetricOperad.{0}.Index, α.1 = n :=
  ofNerveCones_index_of_edges _ _ _ _ n fun f =>
    mk₁_mem_inert _ (inert_elementaryCone_map n ((WithInitial.map _).map f))

/-- `M`: the Segal cone over every `[n]` is a cone diagram. -/
theorem monoidal_index (n : ℕ) : ∃ α : monoidal.{0}.Index, α.1 = n :=
  ofNerveCones_index_of_edges _ _ _ _ n fun _ => Set.mem_univ _

/-- `O_ns^gen`: the cone on `G_{[n]/}` over every `[n]` is a cone diagram. -/
theorem generalizedOperad_index (n : ℕ) : ∃ α : generalizedOperad.{0}.Index, α.1 = n :=
  ofNerveCones_index_of_edges _ _ _ _ n fun f => mk₁_mem_inert _ (inert_elementaryCone_map n f)

/-- `D`: the cone on `G_{[n]/}` over every `[n]` is a cone diagram. -/
theorem double_index (n : ℕ) : ∃ α : double.{0}.Index, α.1 = n :=
  ofNerveCones_index_of_edges _ _ _ _ n fun _ => Set.mem_univ _

/-- `O_ns^triv`: the cone on `G_{[n]/}` in `Δᵒᵖ_int` over every `[n]` is a cone diagram. -/
theorem trivialOperad_index (n : ℕ) : ∃ α : trivialOperad.{0}.Index, α.1 = n :=
  ofNerveCones_index_of_edges _ _ _ _ n fun _ => Set.mem_univ _

/-- `O_ns` (and `M`): the index is inhabited over every `[n]`, in particular at `n = 2`, where
`K_{[2]}` has two objects and the Segal cone is not constant. Proved as
`nonSymmetricOperadIndexNonempty`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
def NonSymmetricOperadIndexNonempty : Prop :=
  ∀ n : ℕ, ∃ α : nonSymmetricOperad.{0}.Index, α.1 = n

/-- `O_ns^gen` (and `D`, `O_ns^triv`): the index is inhabited over every `[n]`, in particular at
`n = 1`, where `G_{[1]/}` has three objects. Proved as `generalizedOperadIndexNonempty`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(iii).
Catalogue: ht-con-the-categorical-pattern-o-ns-gen-governing-generalized-non-s. -/
def GeneralizedOperadIndexNonempty : Prop :=
  ∀ n : ℕ, ∃ α : generalizedOperad.{0}.Index, α.1 = n

/-- `NonSymmetricOperadIndexNonempty`, proved.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
theorem nonSymmetricOperadIndexNonempty : NonSymmetricOperadIndexNonempty :=
  nonSymmetricOperad_index

/-- `GeneralizedOperadIndexNonempty`, proved.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(iii).
Catalogue: ht-con-the-categorical-pattern-o-ns-gen-governing-generalized-non-s. -/
theorem generalizedOperadIndexNonempty : GeneralizedOperadIndexNonempty :=
  generalizedOperad_index

/-- `O_ns` at `n = 2`: the first non-constant Segal cone (`K_{[2]}` has two objects). -/
theorem nonSymmetricOperad_index_two : ∃ α : nonSymmetricOperad.{0}.Index, α.1 = 2 :=
  nonSymmetricOperad_index 2

/-- `O_ns^gen` at `n = 1` (`G_{[1]/}` has three objects and two non-identity maps). -/
theorem generalizedOperad_index_one : ∃ α : generalizedOperad.{0}.Index, α.1 = 1 :=
  generalizedOperad_index 1

/-- `M`: the degeneracy `s⁰ : [0] → [1]` of `N(Δᵒᵖ)`, written out (it is `sEdge`), is marked.
Catches a marking by the inert edges only (the marking of `O_ns`), under which `s⁰`, neither
inert nor degenerate, is unmarked.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(ii).
Catalogue: ht-con-the-categorical-pattern-m-governing-monoidal-categories. -/
theorem mk₁_σ_zero_op_mem_monoidal :
    (ULift.up (ComposableArrows.mk₁ (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌).op) :
      deltaOpNerve.{u} _⦋1⦌) ∈ monoidal.{u}.markedEdges :=
  Set.mem_univ _

/-- `P^eq`: the edge `0 → 1` of `Δ[1]`, written out (it is `edge01`), is not marked. Catches a
marking by every edge in place of the equivalences.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.11,
second bullet.
Catalogue: ht-con-the-categorical-pattern-p-eq-c-and-the-over-category-cat-c. -/
theorem stdSimplex_edge_zero_one_not_mem_equivalences :
    (stdSimplex.edge 1 0 1 (by decide) : (Δ[1] : SSet.{0}) _⦋1⦌) ∉
      (equivalences (Δ[1] : SSet.{0})).markedEdges :=
  edge01_not_mem_equivalences

/-- `P^coCart_{Δ[1], {0}}`: the edge `0 → 1` of `Δ[1]`, written out (it is `edge01`), is not
marked. Catches a marking by every edge in place of `D₁` and the identities.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.11,
third bullet.
Catalogue: ht-con-the-categorical-pattern-p-cocart-c-d-and-the-category-cocart. -/
theorem stdSimplex_edge_zero_one_not_mem_cocartesianOver :
    (stdSimplex.edge 1 0 1 (by decide) : (Δ[1] : SSet.{0}) _⦋1⦌) ∉
      (cocartesianOver (Δ[1] : SSet.{0}) (stdSimplex.face {0})).markedEdges :=
  edge01_not_mem_cocartesianOver

/-- A subinterval inclusion (`SimplexCategory.IsInert`) is inert (`j ↦ c + j`). -/
lemma inert_of_isInert {a b : SimplexCategory} {f : a ⟶ b} (hf : SimplexCategory.IsInert f) :
    SimplexCategory.inert f := by
  obtain ⟨c, h, rfl⟩ := hf
  exact ⟨c, fun j => by
    change (j : ℕ) + c = c + j
    omega⟩

/-- `SimplexCategory.inert` and `SimplexCategory.IsInert` are the same maps of `Δ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
theorem simplexInert_iff_isInert {a b : SimplexCategory} (f : a ⟶ b) :
    SimplexCategory.inert f ↔ SimplexCategory.IsInert f :=
  ⟨isInert_of_inert, inert_of_isInert⟩

/-- The morphism property `SimplexCategory.inert` (that of `InertOp`) is `SimplexCategory.IsInert`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
theorem inert_eq_isInert :
    SimplexCategory.inert = fun _ _ f => SimplexCategory.IsInert f :=
  funext fun _ => funext fun _ => funext fun f => propext (simplexInert_iff_isInert f)

/-- The morphisms of `Δᵒᵖ_int` (`InertOp`) are opposites of subinterval inclusions. -/
theorem inertOp_hom_isInert {x y : InertOp} (f : x ⟶ y) : SimplexCategory.IsInert f.hom.unop :=
  isInert_of_inert f.property

/-- An inert map to an object no longer than its source fixes every vertex. -/
lemma inert_apply_of_len_le {a b : SimplexCategory} {f : a ⟶ b} (hf : SimplexCategory.inert f)
    (h : b.len ≤ a.len) (j : Fin (a.len + 1)) : (f.toOrderHom j : ℕ) = j := by
  obtain ⟨c, hc⟩ := hf
  have hl := (f.toOrderHom (Fin.last _)).isLt
  rw [hc] at hl
  rw [hc]
  simp only [Fin.val_last] at hl
  omega

/-- Every map of the Segal cone `p_{[n]} : K_{[n]}^◁ → Δᵒᵖ` is (the opposite of) a subinterval
inclusion: an inert edge, marked in `O_ns`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
theorem segalCone_map_isInert (n : ℕ) {a b : WithInitial (SegalUnder n)} (f : a ⟶ b) :
    SimplexCategory.IsInert ((segalCone n).map f).unop :=
  isInert_of_inert (inert_elementaryCone_map n ((WithInitial.map _).map f))

/-- The first vertex of the leg `[1] → [n]` of `x : K_{[n]}`. -/
abbrev segalLeg {n : ℕ} (x : SegalUnder n) : ℕ :=
  (x.obj.hom.hom.unop.toOrderHom ⟨0, by omega⟩ : ℕ)

/-- Two objects of `K_{[n]}` whose legs start at the same vertex are equal. -/
lemma segalUnder_ext {n : ℕ} {x y : SegalUnder n} (h : segalLeg x = segalLeg y) : x = y := by
  obtain ⟨⟨⟨⟩, ⟨⟨⟨⟨a⟩⟩⟩, ha⟩, f⟩, hx⟩ := x
  obtain ⟨⟨⟨⟩, ⟨⟨⟨⟨b⟩⟩⟩, hb⟩, g⟩, hy⟩ := y
  change a = 1 at hx
  change b = 1 at hy
  subst hx hy
  obtain ⟨c, hc⟩ := f.property
  obtain ⟨d, hd⟩ := g.property
  change (f.hom.unop.toOrderHom 0 : ℕ) = g.hom.unop.toOrderHom 0 at h
  rw [hc, hd] at h
  have hfg : f = g := WideSubcategory.hom_ext _ (Quiver.Hom.unop_inj (by
    ext j : 3
    rw [Fin.ext_iff, hc, hd]
    simp only [Fin.val_zero] at h
    omega))
  subst hfg
  rfl

/-- The leg of `x : K_{[n]}` starts below `n`. -/
lemma segalLeg_lt {n : ℕ} (x : SegalUnder n) : segalLeg x < n := by
  obtain ⟨c, hc⟩ := x.obj.hom.property
  have h0 : segalLeg x = c + 0 := hc ⟨0, by omega⟩
  have h1 : (x.obj.hom.hom.unop.toOrderHom ⟨1, Nat.lt_succ_of_le x.property.symm.le⟩ : ℕ) =
      c + 1 := hc ⟨1, Nat.lt_succ_of_le x.property.symm.le⟩
  have hlt : (x.obj.hom.hom.unop.toOrderHom ⟨1, Nat.lt_succ_of_le x.property.symm.le⟩ : ℕ) <
      n + 1 := (x.obj.hom.hom.unop.toOrderHom ⟨1, Nat.lt_succ_of_le x.property.symm.le⟩).isLt
  omega

/-- The object `ρⁱ : [n] → [1]` of `K_{[n]}`, the opposite of `{i, i + 1} ⊆ [n]`. -/
def segalUnderOf (n : ℕ) (i : Fin n) : SegalUnder n :=
  ⟨StructuredArrow.mk (Y := (⟨⟨op ⦋1⦌⟩, by simp⟩ : ElementaryOp))
    (⟨(SimplexCategory.subinterval (n := n) i 1 (by omega)).op,
      inert_of_isInert ⟨i, by simp, rfl⟩⟩ : (⟨op ⦋n⦌⟩ : InertOp) ⟶ ⟨op ⦋1⦌⟩), rfl⟩

/-- The leg of `ρⁱ` starts at `i`. -/
lemma segalLeg_segalUnderOf (n : ℕ) (i : Fin n) : segalLeg (segalUnderOf n i) = i := by
  change 0 + (i : ℕ) = i
  omega

/-- `K_{[n]} ≃ {0, …, n - 1}`: an object goes to the first vertex of its leg, `i` to `ρⁱ`. -/
def segalUnderEquiv (n : ℕ) : SegalUnder n ≃ Fin n where
  toFun x := ⟨segalLeg x, segalLeg_lt x⟩
  invFun := segalUnderOf n
  left_inv _ := segalUnder_ext (segalLeg_segalUnderOf n _)
  right_inv i := Fin.ext (segalLeg_segalUnderOf n i)

/-- `K_{[n]}` has exactly `n` objects, the inert `ρ⁰, …, ρⁿ⁻¹ : [n] → [1]` of `Δᵒᵖ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
theorem nat_card_segalUnder (n : ℕ) : Nat.card (SegalUnder n) = n := by
  rw [Nat.card_congr (segalUnderEquiv n), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `K_{[2]}` has exactly two objects, `ρ⁰` and `ρ¹` (not the five of `G_{[2]/}`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
theorem nat_card_segalUnder_two : Nat.card (SegalUnder 2) = 2 :=
  nat_card_segalUnder 2

/-- At the edge `n = 0`: `K_{[0]}` has no object.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
theorem nat_card_segalUnder_zero : Nat.card (SegalUnder 0) = 0 :=
  nat_card_segalUnder 0

/-- `K_{[n]}` is discrete: between any two objects of `SegalUnder n` there is at most one
morphism.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
theorem segalUnder_subsingleton_hom {n : ℕ} (x y : SegalUnder n) : Subsingleton (x ⟶ y) :=
  ⟨fun f g => by
    ext : 6
    apply Quiver.Hom.unop_inj
    ext j : 3
    rw [Fin.ext_iff, inert_apply_of_len_le f.hom.right.hom.property
      (x.property.trans y.property.symm).le j,
      inert_apply_of_len_le g.hom.right.hom.property (x.property.trans y.property.symm).le j]⟩

/-- `K_{[n]}` is discrete: a morphism `x ⟶ y` forces `x = y`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
theorem segalUnder_eq_of_hom {n : ℕ} {x y : SegalUnder n} (f : x ⟶ y) : x = y := by
  apply segalUnder_ext
  have h := congrArg (fun k : (⟨op ⦋n⦌⟩ : InertOp) ⟶ _ =>
    (k.hom.unop.toOrderHom ⟨0, by omega⟩ : ℕ)) (StructuredArrow.w f.hom)
  refine Eq.trans ?_ h
  have hr : f.hom.right.hom.hom.unop.toOrderHom ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (inert_apply_of_len_le f.hom.right.hom.property (x.property.trans y.property.symm).le _)
  change segalLeg x = (x.obj.hom.hom.unop.toOrderHom
    (f.hom.right.hom.hom.unop.toOrderHom ⟨0, by omega⟩) : ℕ)
  rw [hr]

end SSet.PatternSanity

end
