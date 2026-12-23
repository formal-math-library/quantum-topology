import Canon.AlgebraicTopology.Quasicategory.Operad.Preoperad

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace PreoperadSanity

/-- The point `(Δ⁰)♭` over the vertex `⟨n⟩` of `N(Fin∗)`. -/
def pt (n : ℕ) : Preoperad.{u} :=
  { Marked.flat Δ[0] with
    toFin := const (finStarVertex n)
    marked_inert := fun _ _ k => ⟨some k, rfl, fun _ h => h⟩ }

/-- The fold map `⟨2⟩ → ⟨1⟩`, both points to `1`. -/
def fold : FinPointed.of 2 ⟶ FinPointed.of 1 := FinPointed.ofPartial fun _ => some 0

/-- The vertex of `Δ⁰`. -/
def v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- `Δ⁰` has one `d`-simplex. -/
theorem pt_eq {d : ℕ} (t t' : (Δ[0] : SSet.{u}) _⦋d⦌) : t = t' :=
  SSet.stdSimplex.ext _ _ fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm

/-- No marked edge of an ∞-preoperad lies over the (non-inert) fold map `⟨2⟩ → ⟨1⟩`. -/
theorem marked_ne_fold (X : Preoperad.{u}) (e : X.toSSet _⦋1⦌) (he : e ∈ X.marked) :
    X.toFin.app _ e ≠ finStarEdge fold := by
  intro h
  have hi := X.marked_inert e he
  rw [h] at hi
  obtain ⟨i, -, hu⟩ := hi ⟨0, Nat.one_pos⟩
  exact absurd ((hu (some ⟨0, Nat.two_pos⟩) rfl).trans (hu (some ⟨1, Nat.one_lt_two⟩) rfl).symm)
    (by decide)

/-- There is no map of ∞-preoperads from the point over `⟨1⟩` to the point over `⟨2⟩`. -/
theorem isEmpty_hom_pt : IsEmpty (pt.{u} 1 ⟶ pt 2) :=
  ⟨fun f => absurd (show (2 : ℕ) = 1 from congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶
    finPointedNerve.{u} => (φ.app _ v0).down.obj 0) f.w) (by decide)⟩

/-- `N(Fin∗)♮`, the nerve of `Fin∗` over itself with the inert (and degenerate) edges
marked. -/
def finNat : Preoperad.{u} where
  toSSet := finPointedNerve
  marked := {e | FinPointed.inert e.down.hom} ∪ finPointedNerve.degenerate 1
  degenerate_subset := Set.subset_union_right
  toFin := 𝟙 _
  marked_inert e := by
    rintro (h | h)
    · exact h
    obtain ⟨m, hm, f, y, hy⟩ := degenerate_app_apply h (𝟙 finPointedNerve.{u})
    obtain rfl : m = 0 := by omega
    rw [← hy]
    have key (a : ComposableArrows FinPointed 0) (i j : Fin 1) (φ : i ⟶ j) :
        FinPointed.inert (a.map φ) := by
      obtain rfl : i = j := Subsingleton.elim _ _
      rw [show φ = 𝟙 i from rfl, a.map_id]
      exact fun k => ⟨some k, rfl, fun _ h => h⟩
    exact key y.down _ _ _

/-- `(Δ¹)♭` over the fold (multiplication) edge `⟨2⟩ → ⟨1⟩` of `N(Fin∗)`. -/
def foldEdge : Preoperad.{u} :=
  { Marked.flat Δ[1] with
    toFin := yonedaEquiv.symm (finStarEdge fold)
    marked_inert := fun e h => by
      have := degenerate_app_apply h (yonedaEquiv.symm (finStarEdge.{u} fold))
      exact finNat.marked_inert _ (Or.inr this) }

/-- The binary operation `(Δ¹)♭ → N(Fin∗)♮` over the fold map, a morphism of ∞-preoperads. -/
example : Preoperad.Hom foldEdge.{u} finNat :=
  ⟨⟨yonedaEquiv.symm (finStarEdge fold), fun _ h => Or.inr (degenerate_app_apply h _)⟩,
    Category.comp_id _⟩

/-- `(Set⁺_Δ)/N(Fin∗)♮` inside Canon's `MarkedOver N(Fin∗) Unit`, the objects whose marked
edges go to inert maps of `Fin∗`. -/
def preoperadProp : ObjectProperty (MarkedOver finPointedNerve.{u} Unit) :=
  fun M => ∀ e ∈ M.marked (), FinPointed.inert (M.hom.app _ e).down.hom

/-- The object of `MarkedOver N(Fin∗) Unit` underlying an ∞-preoperad. -/
def toMarkedOver (X : Preoperad.{u}) : MarkedOver finPointedNerve.{u} Unit :=
  ⟨X.toSSet, X.toFin, fun _ => X.marked, fun _ => X.degenerate_subset⟩

/-- `POp∞ ≌ (Set⁺_Δ)/N(Fin∗)♮` (HA Remark 2.1.4.3): `POp∞` is equivalent to the full subcategory
of Canon's `MarkedOver N(Fin∗) Unit` on the objects whose marked edges lie over inert maps, by
`X ↦ X` viewed as a marked simplicial set over `N(Fin∗)`. -/
theorem preoperad_equiv_markedOver :
    ∃ E : Preoperad.{u} ≌ (preoperadProp.{u}).FullSubcategory,
      ∀ X, (E.functor.obj X).obj = toMarkedOver X :=
  ⟨{ functor :=
      { obj X := ⟨toMarkedOver X, X.marked_inert⟩
        map f := ObjectProperty.homMk ⟨f.hom.hom, f.w, fun _ => f.hom.map_marked⟩ }
     inverse :=
      { obj M :=
          { toSSet := M.obj.obj
            marked := M.obj.marked ()
            degenerate_subset := M.obj.degenerate_subset ()
            toFin := M.obj.hom
            marked_inert := M.property }
        map f := ⟨⟨f.hom.hom, f.hom.map_mem ()⟩, f.hom.w⟩ }
     unitIso := Iso.refl _
     counitIso := Iso.refl _ }, fun _ => rfl⟩

/-- In `X ⊗ Δ¹`, `(s₀x, k)` is marked for every edge `k` of `Δ¹`, degenerate or not. -/
theorem degenerate_tensor_mem_marked (X : Preoperad.{u}) (x : X.toSSet _⦋0⦌) (k : Δ[1] _⦋1⦌) :
    ((X.toSSet.σ 0 x, k) : (X.toSSet ⊗ Δ[1]) _⦋1⦌) ∈ (X.tensor.obj Δ[1]).marked :=
  ⟨X.degenerate_subset (X.toSSet.σ_mem_degenerate 0 x), trivial⟩

/-- An edge of `X ⊗ K` is marked iff its `X`-component is. -/
theorem tensor_mem_marked_iff (X : Preoperad.{u}) (K : SSet.{u}) (e : (X.toSSet ⊗ K) _⦋1⦌) :
    e ∈ (X.tensor.obj K).marked ↔ e.1 ∈ X.marked :=
  ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- The vertices of `Map(X, Y)` are the maps `X ⟶ Y`, through `f ↦ f ∘ pr` with
`pr : X ⊗ Δ⁰ → X` (the `SimplicialCategory` identification). -/
theorem mapSpace_vertex_equiv (X Y : Preoperad.{u}) :
    ∃ e : (X ⟶ Y) ≃ (Preoperad.mapSpace X Y) _⦋0⦌,
      ∀ f, (e f : X.tensor.obj Δ[0] ⟶ Y).hom.hom = fst _ _ ≫ f.hom.hom :=
  ⟨SimplicialCategory.homEquiv' X Y, fun _ => rfl⟩

/-- The identity of `Map(X, X)` is the vertex of `𝟙 X`. -/
theorem eId_vertex (X : Preoperad.{u}) :
    (eId SSet.{u} X).app (op ⦋0⦌) PUnit.unit = SimplicialCategory.homEquiv' X X (𝟙 X) :=
  Preoperad.Hom.ext (Marked.Hom.ext (by ext; rfl))

/-- On vertices, composition in `Map` is composition in `POp∞`. -/
theorem eComp_vertex {X Y Z : Preoperad.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (eComp SSet.{u} X Y Z).app (op ⦋0⦌)
      (SimplicialCategory.homEquiv' X Y f, SimplicialCategory.homEquiv' Y Z g) =
      SimplicialCategory.homEquiv' X Z (f ≫ g) :=
  Preoperad.Hom.ext (Marked.Hom.ext (by ext; rfl))

/-- `Map(X, Y) ≅ MarkedOver.mapping` of the underlying objects of `MarkedOver N(Fin∗) Unit`: an
`n`-simplex `σ : X × Δⁿ → Y` goes to `σ ∘ swap : Δⁿ × X → Y` (Canon's `MarkedOver.tensor` puts `K`
first). -/
theorem mapSpace_iso_mapping (X Y : Preoperad.{u}) :
    ∃ e : Preoperad.mapSpace X Y ≅ MarkedOver.mapping (toMarkedOver X) (toMarkedOver Y),
      ∀ n (σ : (Preoperad.mapSpace X Y).obj n),
        ((e.hom.app n σ : MarkedOver.tensor _ (toMarkedOver X) ⟶ toMarkedOver Y)).hom =
          lift (snd _ _) (fst _ _) ≫ (σ : X.tensor.obj _ ⟶ Y).hom.hom :=
  ⟨NatIso.ofComponents (fun n => Equiv.toIso
    { toFun σ := (⟨lift (snd _ _) (fst _ _) ≫ (σ : X.tensor.obj _ ⟶ Y).hom.hom,
        (Category.assoc _ _ _).trans ((congrArg _ σ.w).trans (lift_fst_assoc _ _ _)),
        fun _ _ h => σ.hom.map_marked _ ⟨h, trivial⟩⟩ :
          MarkedOver.tensor _ (toMarkedOver X) ⟶ toMarkedOver Y)
      invFun τ := (⟨⟨lift (snd _ _) (fst _ _) ≫
          (τ : MarkedOver.tensor _ (toMarkedOver X) ⟶ toMarkedOver Y).hom,
          fun _ h => τ.map_mem () _ h.1⟩,
        (Category.assoc _ _ _).trans ((congrArg _ τ.w).trans (lift_snd_assoc _ _ _))⟩ :
          X.tensor.obj _ ⟶ Y)
      left_inv _ := Preoperad.Hom.ext (Marked.Hom.ext (by ext; rfl))
      right_inv _ := MarkedOver.Hom.ext (by ext; rfl) })
    (fun _ => by ext; exact MarkedOver.Hom.ext (by ext; rfl)), fun _ _ => rfl⟩

/-- `⟨2⟩ ⊙ ⟨3⟩ = ⟨6⟩`: the vertex of `pt 2 ⊙ pt 3` lies over `⟨6⟩`. -/
theorem smashProd_pt_vertex :
    ((Preoperad.smashProd (pt.{u} 2) (pt 3)).toFin.app (op ⦋0⦌) (v0, v0)).down.obj 0 =
      FinPointed.of 6 := rfl

/-- `⟨0⟩ ⊙ ⟨3⟩ = ⟨0⟩`: the vertex of `pt 0 ⊙ pt 3` lies over `⟨0⟩`. -/
theorem smashProd_zero_vertex :
    ((Preoperad.smashProd (pt.{u} 0) (pt 3)).toFin.app (op ⦋0⦌) (v0, v0)).down.obj 0 =
      FinPointed.of 0 := rfl

/-- An inert edge of an ∞-operad is marked in `O^{⊗,♮}`. -/
theorem inert_mem_toPreoperad (O : InfinityOperad.{u}) (e : O.toSSet _⦋1⦌)
    (he : IsInertOver O.proj e) : e ∈ O.toPreoperad.marked := Or.inl he

/-- A marked edge of `O^{⊗,♮}` is coCartesian or degenerate. -/
theorem toPreoperad_marked_cocartesian (O : InfinityOperad.{u}) (e : O.toSSet _⦋1⦌)
    (he : e ∈ O.toPreoperad.marked) : IsCocartesianEdge O.proj e ∨ e ∈ O.toSSet.degenerate 1 :=
  Or.imp And.right id he

/-- The marking of `O^{⊗,♮}` is exactly the inert edges iff every identity edge `s₀x` of `O^⊗`
is `p`-coCartesian (HTT 2.4.1.5; see the statements below). -/
theorem toPreoperad_marked_eq_iff (O : InfinityOperad.{u}) :
    O.toPreoperad.marked = {e | IsInertOver O.proj e} ↔
      ∀ x : O.toSSet _⦋0⦌, IsCocartesianEdge O.proj (O.toSSet.σ 0 x) := by
  constructor
  · intro h x
    have hx : O.toSSet.σ 0 x ∈ O.toPreoperad.marked :=
      O.toPreoperad.degenerate_subset (O.toSSet.σ_mem_degenerate 0 x)
    rw [h] at hx
    exact hx.2
  · intro h
    ext e
    refine ⟨?_, Or.inl⟩
    rintro (he | he)
    · exact he
    refine ⟨O.toPreoperad.marked_inert e (Or.inr he), ?_⟩
    have he' : e ∈ O.toSSet.degenerate (0 + 1) := he
    rw [degenerate_eq_iUnion_range_σ] at he'
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.1 he'
    obtain rfl : i = 0 := Fin.eq_zero i
    exact h x

/-- Every edge of `N(Fin∗)` is coCartesian for the identity (the base simplex fills). -/
theorem isCocartesianEdge_id (e : finPointedNerve.{u} _⦋1⦌) :
    IsCocartesianEdge (𝟙 finPointedNerve.{u}) e :=
  fun _ _ τ _ sq => ⟨⟨⟨τ, sq.w.symm.trans (Category.comp_id _), Category.comp_id _⟩⟩⟩

/-- `Comm^⊗ = N(Fin∗)`: the identity of `N(Fin∗)` is an ∞-operad (every edge is coCartesian, the
relative-limit clause is filled by the base simplices, and clause (3) takes `⟨n⟩` with the `ρⁱ`). -/
theorem isInfinityOperad_id : IsInfinityOperad (𝟙 finPointedNerve.{u}) := by
  refine ⟨fun _ _ _ _ => inferInstance, fun _ g _ hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩,
    fun _ _ _ _ _ _ _ _ τ₀ τ _ _ _ h₀ hτ hδ => ⟨τ₀, h₀.trans (Category.comp_id _),
      Category.comp_id _, fun i => ⟨τ i, (hτ i).trans (Category.comp_id _), Category.comp_id _,
        hδ i⟩⟩, fun n c hc => ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl,
      fun i => ⟨?_, ?_, rfl, isCocartesianEdge_id _⟩⟩⟩
  · exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  · refine Eq.trans ?_ (hc i).symm
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The ∞-operad `Comm^⊗ = N(Fin∗)` over itself. -/
def comm : InfinityOperad.{u} := ⟨finPointedNerve, 𝟙 _, isInfinityOperad_id⟩

/-- `(Comm^⊗)^♮` marks exactly the edges of `N(Fin∗)` over inert maps of `Fin∗`. -/
theorem comm_toPreoperad_marked :
    comm.{u}.toPreoperad.marked = {e | FinPointed.inert e.down.hom} := by
  ext e
  refine ⟨?_, fun h => Or.inl ⟨h, isCocartesianEdge_id e⟩⟩
  rintro (h | h)
  · exact h.1
  · exact comm.toPreoperad.marked_inert e (Or.inr h)

/-- A vertex of `Map(O, O')` carries every inert edge of `O^⊗` to a marked edge of `O'^{⊗,♮}`. -/
theorem vertex_map_inert (O O' : InfinityOperad.{u})
    (σ : O.toPreoperad.tensor.obj Δ[0] ⟶ O'.toPreoperad) (e : O.toSSet _⦋1⦌)
    (he : IsInertOver O.proj e) (t : (Δ[0] : SSet.{u}) _⦋1⦌) :
    σ.hom.hom.app _ (e, t) ∈ O'.toPreoperad.marked :=
  σ.hom.map_marked _ ⟨Or.inl he, trivial⟩

/-- The morphisms `O → O'` of `Op^Δ_∞` are the vertices of `Map(O, O')`, the maps
`O^{⊗,♮} ⊗ Δ⁰ → O'^{⊗,♮}` (Mathlib's `SimplicialCategory.homEquiv'`). -/
theorem hom_equiv_vertex (O O' : InfinityOperad.SimplicialCat.{u}) :
    Nonempty ((O ⟶ O') ≃ ((ForgetEnrichment.to SSet.{u} O).toPreoperad.tensor.obj Δ[0] ⟶
      (ForgetEnrichment.to SSet.{u} O').toPreoperad)) :=
  ⟨SimplicialCategory.homEquiv' O O'⟩

/-- Under `homEquiv'`, the identity of `O` in `Op^Δ_∞` is the projection
`O^{⊗,♮} ⊗ Δ⁰ → O^{⊗,♮}`. -/
theorem simplicialCat_id (O : InfinityOperad.SimplicialCat.{u}) :
    (SimplicialCategory.homEquiv' O O (𝟙 O) :
      (ForgetEnrichment.to SSet.{u} O).toPreoperad.tensor.obj Δ[0] ⟶ _).hom.hom = fst _ _ := by
  ext; rfl

/-- Under `homEquiv'`, composition in `Op^Δ_∞` is composition of the underlying maps
`O^⊗ → O'^⊗ → O''^⊗` (each through `O^⊗ ≅ O^⊗ × Δ⁰`). -/
theorem simplicialCat_comp {O O' O'' : InfinityOperad.SimplicialCat.{u}} (f : O ⟶ O')
    (g : O' ⟶ O'') :
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ (SimplicialCategory.homEquiv' O O'' (f ≫ g) :
      (ForgetEnrichment.to SSet.{u} O).toPreoperad.tensor.obj Δ[0] ⟶ _).hom.hom =
      (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ (SimplicialCategory.homEquiv' O O' f :
        (ForgetEnrichment.to SSet.{u} O).toPreoperad.tensor.obj Δ[0] ⟶ _).hom.hom) ≫
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ (SimplicialCategory.homEquiv' O' O'' g :
        (ForgetEnrichment.to SSet.{u} O').toPreoperad.tensor.obj Δ[0] ⟶ _).hom.hom := by
  ext n x
  induction n using Opposite.rec with | op n => ?_
  induction n using SimplexCategory.rec with | _ d => ?_
  exact congrArg ((SimplicialCategory.homEquiv' O' O'' g :
    (ForgetEnrichment.to SSet.{u} O').toPreoperad.tensor.obj Δ[0] ⟶ _).hom.hom.app _)
    (Prod.ext rfl (pt_eq _ _))

/-- The `n`-simplices of `Map(O, O')` are the maps `O^⊗ × Δⁿ → O'^⊗` over `N(Fin∗)` carrying every
edge `(e, k)` with `e` marked in `O^{⊗,♮}` (and `k` any edge of `Δⁿ`) to a marked edge of
`O'^{⊗,♮}`: `Map(O, O')` injects, degree by degree, into `Fun_{N(Fin∗)}(O^⊗, O'^⊗)`. -/
theorem mapSpace_simplices_equiv (O O' : InfinityOperad.{u}) (n : ℕ) :
    ∃ e : (Preoperad.mapSpace O.toPreoperad O'.toPreoperad) _⦋n⦌ ≃
      {f : O.toSSet ⊗ Δ[n] ⟶ O'.toSSet // f ≫ O'.proj = fst _ _ ≫ O.proj ∧
        ∀ (x : O.toSSet _⦋1⦌) (k : Δ[n] _⦋1⦌), x ∈ O.toPreoperad.marked →
          f.app _ (x, k) ∈ O'.toPreoperad.marked},
      ∀ σ, (e σ).1 = (σ : O.toPreoperad.tensor.obj Δ[n] ⟶ O'.toPreoperad).hom.hom :=
  ⟨{ toFun σ := ⟨(σ : O.toPreoperad.tensor.obj Δ[n] ⟶ O'.toPreoperad).hom.hom, σ.w,
        fun _ _ hx => σ.hom.map_marked _ ⟨hx, trivial⟩⟩
     invFun f := (⟨⟨f.1, fun x hx => f.2.2 x.1 x.2 hx.1⟩, f.2.1⟩ :
        O.toPreoperad.tensor.obj Δ[n] ⟶ O'.toPreoperad)
     left_inv _ := rfl
     right_inv _ := rfl }, fun _ => rfl⟩

/-- The vertices of `Map(O, O')` are the maps `O^⊗ → O'^⊗` over `N(Fin∗)` carrying every inert
edge to a marked edge of `O'^{⊗,♮}` (an inert or a degenerate one), through `f ↦ pr ≫ f` with
`pr : O^⊗ × Δ⁰ → O^⊗`. -/
theorem mapSpace_vertex_equiv_inert (O O' : InfinityOperad.{u}) :
    ∃ e : {f : O.toSSet ⟶ O'.toSSet // f ≫ O'.proj = O.proj ∧
        ∀ x : O.toSSet _⦋1⦌, IsInertOver O.proj x → f.app _ x ∈ O'.toPreoperad.marked} ≃
      (Preoperad.mapSpace O.toPreoperad O'.toPreoperad) _⦋0⦌,
      ∀ f, (e f : O.toPreoperad.tensor.obj Δ[0] ⟶ O'.toPreoperad).hom.hom = fst _ _ ≫ f.1 :=
  ⟨({ toFun f := (⟨⟨f.1, fun x hx => hx.elim (f.2.2 x) fun hd =>
          O'.toPreoperad.degenerate_subset (degenerate_app_apply hd f.1)⟩, f.2.1⟩ :
          O.toPreoperad ⟶ O'.toPreoperad)
      invFun g := ⟨g.hom.hom, g.w, fun x hx => g.hom.map_marked x (Or.inl hx)⟩
      left_inv _ := rfl
      right_inv _ := rfl } :
      {f : O.toSSet ⟶ O'.toSSet // f ≫ O'.proj = O.proj ∧
        ∀ x : O.toSSet _⦋1⦌, IsInertOver O.proj x → f.app _ x ∈ O'.toPreoperad.marked} ≃
        (O.toPreoperad ⟶ O'.toPreoperad)).trans
    (SimplicialCategory.homEquiv' O.toPreoperad O'.toPreoperad), fun _ => rfl⟩

/-- Every `n`-simplex `σ` of `Map(O, O')` carries each edge `(s₀x, k)` of `O^⊗ × Δⁿ` (`x` a vertex
of `O^⊗`, `k` any edge of `Δⁿ`) to a marked edge of `O'^{⊗,♮}` lying over the identity of `p(x)`
in `Fin∗`: the components of `σ` are marked edges over identities. -/
theorem mapSpace_component_marked (O O' : InfinityOperad.{u}) (n : ℕ)
    (σ : O.toPreoperad.tensor.obj Δ[n] ⟶ O'.toPreoperad) (x : O.toSSet _⦋0⦌) (k : Δ[n] _⦋1⦌) :
    σ.hom.hom.app _ (O.toSSet.σ 0 x, k) ∈ O'.toPreoperad.marked ∧
      O'.proj.app _ (σ.hom.hom.app _ (O.toSSet.σ 0 x, k)) =
        finPointedNerve.{u}.σ 0 (O.proj.app _ x) :=
  ⟨σ.hom.map_marked _ ⟨O.toPreoperad.degenerate_subset (O.toSSet.σ_mem_degenerate 0 x), trivial⟩,
    (congrArg (fun φ => φ.app (op ⦋1⦌) (O.toSSet.σ 0 x, k)) σ.w).trans
      (NatTrans.naturality_apply O.proj (SimplexCategory.σ 0).op x)⟩

/-- At `Comm^⊗ = N(Fin∗)` over itself (the terminal ∞-operad), every mapping space
`Map(O, Comm^⊗)` has exactly one simplex in each degree (`σ` must be `pr ≫ p`), so it is a Kan
complex. -/
theorem mapSpace_comm_kanComplex (O : InfinityOperad.{u}) :
    KanComplex (Preoperad.mapSpace O.toPreoperad
      (⟨finPointedNerve, 𝟙 _, isInfinityOperad_id⟩ : InfinityOperad.{u}).toPreoperad) := by
  have hpt (m : SimplexCategoryᵒᵖ) : Subsingleton ((Preoperad.mapSpace O.toPreoperad
      (⟨finPointedNerve, 𝟙 _, isInfinityOperad_id⟩ : InfinityOperad.{u}).toPreoperad).obj m) :=
    ⟨fun σ τ => Preoperad.Hom.ext (Marked.Hom.ext
      (((Category.comp_id _).symm.trans σ.w).trans ((Category.comp_id _).symm.trans τ.w).symm))⟩
  refine KanComplex.iff.2 fun n _ _ _ => ⟨yonedaEquiv.symm
    (⟨⟨(fst _ _ ≫ O.proj : O.toSSet ⊗ Δ[n + 1] ⟶ finPointedNerve.{u}), fun x hx =>
      Or.inl ⟨O.toPreoperad.marked_inert x.1 hx.1, isCocartesianEdge_id _⟩⟩, Category.comp_id _⟩ :
        O.toPreoperad.tensor.obj Δ[n + 1] ⟶
          (⟨finPointedNerve, 𝟙 _, isInfinityOperad_id⟩ : InfinityOperad.{u}).toPreoperad),
    fun _ _ => ?_⟩
  ext m s
  exact (hpt m).elim _ _

/-- A simplicial set without vertices (e.g. the empty one) over `N(Fin∗)` is not an ∞-operad:
clause (3) at `n = 0` asks for an object over `⟨0⟩`. So it is no vertex of `Op∞`. -/
theorem not_isInfinityOperad_of_isEmpty {O : SSet.{u}} [IsEmpty (O _⦋0⦌)]
    (p : O ⟶ finPointedNerve.{u}) : ¬ IsInfinityOperad p := fun h =>
  let ⟨x, _⟩ := h.2.2.2 0 Fin.elim0 (fun i => i.elim0)
  isEmptyElim x

/-- The vertex of `Op∞` at an ∞-operad `O`, the constant simplicial functor. -/
def opVertex (O : InfinityOperad.{u}) : InfinityOperad.infinityCategory.{u} _⦋0⦌ where
  obj _ := ForgetEnrichment.of SSet.{u} O
  map _ _ := toUnit _ ≫ eId SSet.{u} (ForgetEnrichment.of SSet.{u} O)
  map_id _ := by ext n x; exact Preoperad.Hom.ext (Marked.Hom.ext (by ext; rfl))
  map_comp _ _ _ := by ext n x; exact Preoperad.Hom.ext (Marked.Hom.ext (by ext; rfl))

/-- A vertex of `Op∞` is determined by its ∞-operad. -/
theorem vertex_ext (F G : InfinityOperad.infinityCategory.{u} _⦋0⦌)
    (h : F.obj ⟨⟨0⟩⟩ = G.obj ⟨⟨0⟩⟩) : F = G := by
  obtain ⟨Fo, Fm, Fid, Fcomp⟩ := F
  obtain ⟨Go, Gm, Gid, Gcomp⟩ := G
  have hJ : ∀ X : SimplicialThickening (ULift.{u} (Fin 1)), X = ⟨⟨0⟩⟩ := fun ⟨⟨i⟩⟩ => by
    rw [Fin.eq_zero i]
  obtain rfl : Fo = Go := funext fun X => by rw [hJ X]; exact h
  obtain rfl : Fm = Gm := by
    funext X Y
    obtain rfl := hJ X
    obtain rfl := hJ Y
    ext n s
    have hs : s = (eId SSet.{u} (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 1)))).app n
        PUnit.unit := by
      have hP : ∀ p q : SimplicialThickening.Path (⟨0⟩ : ULift.{u} (Fin 1)) ⟨0⟩, p = q :=
        fun p q => SimplicialThickening.Path.ext (Set.ext fun k => by
          rw [Subsingleton.elim k ⟨0⟩]; exact iff_of_true p.left q.left)
      exact CategoryTheory.Functor.ext (fun _ => hP _ _)
        (fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _))
    rw [hs]
    exact (congrArg (fun φ => φ.app n PUnit.unit) (Fid ⟨⟨0⟩⟩)).trans
      (congrArg (fun φ => φ.app n PUnit.unit) (Gid ⟨⟨0⟩⟩)).symm
  rfl

/-- The vertices of `Op∞` are the small ∞-operads: `F ↦ F(0)` is a bijection. -/
theorem infinityCategory_vertex_equiv :
    ∃ e : InfinityOperad.infinityCategory.{u} _⦋0⦌ ≃ InfinityOperad.{u},
      ∀ F, e F = ForgetEnrichment.to SSet.{u} (F.obj ⟨⟨0⟩⟩) :=
  ⟨{ toFun F := ForgetEnrichment.to SSet.{u} (F.obj ⟨⟨0⟩⟩)
     invFun := opVertex
     left_inv _ := vertex_ext _ _ rfl
     right_inv _ := rfl }, fun _ => rfl⟩

/-- The `n`-simplices of `Op∞` are the simplicial functors from the simplicial thickening of
`[n]` to `Op^Δ_∞` (Mathlib's homotopy coherent nerve), not strings of morphisms. -/
theorem infinityCategory_simplices (n : ℕ) :
    InfinityOperad.infinityCategory.{u} _⦋n⦌ = EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift (Fin (n + 1)))) InfinityOperad.SimplicialCat.{u} := rfl

/-- Every vertex of `F(M)` lies over `⟨1⟩`. -/
theorem ofMarked_vertex (M : Marked.{u}) (v : M.toSSet _⦋0⦌) :
    ((Preoperad.ofMarked.obj M).toFin.app _ v).down.obj 0 = FinPointed.of 1 := rfl

/-- `G(F(M))` recovers `M`: `G(F(M)) → M` has a section preserving and reflecting marked edges. -/
theorem underlying_ofMarked (M : Marked.{u}) :
    ∃ s : M.toSSet ⟶ (Preoperad.underlying.obj (Preoperad.ofMarked.obj M)).toSSet,
      s ≫ pullback.fst _ _ = 𝟙 _ ∧ ∀ e, s.app _ e ∈ (Preoperad.underlying.obj
        (Preoperad.ofMarked.obj M)).marked ↔ e ∈ M.marked := by
  refine ⟨pullback.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) rfl, pullback.lift_fst _ _ _,
    fun e => ?_⟩
  have := congrArg (fun φ => φ.app (op ⦋1⦌) e) (pullback.lift_fst (𝟙 M.toSSet)
    (stdSimplex.isTerminalObj₀.from M.toSSet) (f := (Preoperad.ofMarked.obj M).toFin)
    (g := const (X := Δ[0]) (finStarVertex 1)) rfl)
  exact Iff.of_eq (congrArg (· ∈ M.marked) this)

/-- `F ⊣ G`: a map `F(M) → X` over `N(Fin∗)` is a marked map `M → X` over `⟨1⟩`, i.e. a marked
map `M → G(X)`. -/
theorem ofMarked_adjunction : Nonempty (Preoperad.ofMarked.{u} ⊣ Preoperad.underlying) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv M X :=
        { toFun f := ⟨pullback.lift f.hom.hom (stdSimplex.isTerminalObj₀.from _) f.w, fun e h => by
            have := congrArg (fun φ => φ.app (op ⦋1⦌) e) (pullback.lift_fst (f := X.toFin)
              (g := const (X := Δ[0]) (finStarVertex 1)) f.hom.hom
              (stdSimplex.isTerminalObj₀.from M.toSSet) f.w)
            exact (congrArg (· ∈ X.marked) this).mpr (f.hom.map_marked _ h)⟩
          invFun g := ⟨⟨g.hom ≫ pullback.fst _ _, fun e h => g.map_marked e h⟩, by
            show (g.hom ≫ pullback.fst _ _) ≫ X.toFin = const (finStarVertex 1)
            erw [Category.assoc, pullback.condition]; rfl⟩
          left_inv f := Preoperad.Hom.ext (Marked.Hom.ext (pullback.lift_fst _ _ _))
          right_inv g := Marked.Hom.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
            (stdSimplex.isTerminalObj₀.hom_ext _ _)) }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := Marked.Hom.ext (pullback.hom_ext
        (by
          show pullback.lift _ _ _ ≫ _ = (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ _
          erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]; rfl)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)) }⟩

/-- `T` of `P(A^⊗)` consists of all 2-simplices. -/
theorem categoricalPattern_triangles (A : InfinityOperad.{u}) (t : A.toSSet _⦋2⦌) :
    t ∈ A.categoricalPattern.markedTriangles := trivial

/-- Every inert edge of `A^⊗` lies in `M` of `P(A^⊗)`. -/
theorem categoricalPattern_inert (A : InfinityOperad.{u}) (e : A.toSSet _⦋1⦌)
    (he : IsInertOver A.proj e) : e ∈ A.categoricalPattern.markedEdges := Or.inl he

/-- The constant horn `Λ²₀ → A^⊗` at a colour (over `⟨1⟩`) is not in `D`: `id, id : ⟨1⟩ → ⟨1⟩`
is no splitting. -/
theorem const_horn_not_mem (A : InfinityOperad.{u}) (x : A.toSSet _⦋0⦌)
    (hx : A.proj.app _ x = finStarVertex 1) (α : A.categoricalPattern.Index) :
    A.categoricalPattern.diagram α ≠ const x := by
  obtain ⟨σ, -, e₀, e₁, -, -, -, -, -, -, hs⟩ := α
  rintro (rfl : σ = const x)
  have hc : ∀ e, A.proj.app _
      ((const x : leftCone ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ A.toSSet).app (op ⦋1⦌) e) =
      finPointedNerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (finStarVertex 1) := fun _ =>
    (NatTrans.naturality_apply A.proj _ x).trans (congrArg (finPointedNerve.{u}.map _) hx)
  rw [hc, hc] at hs
  exact hs ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ rfl rfl

/-- No diagram of `D` has its cone point over `⟨n⟩`, `n ≥ 1`, and both base points over `⟨0⟩`:
`⟨n⟩ → ⟨0⟩, ⟨n⟩ → ⟨0⟩` is no splitting of `⟨n⟩°`. -/
theorem legs_zero_not_mem (A : InfinityOperad.{u}) (α : A.categoricalPattern.Index)
    (n : ℕ) (hn : 0 < n)
    (hc : A.proj.app _ ((A.categoricalPattern.diagram α).app _ (yonedaEquiv
      (leftConePoint.app ((Δ[0] : SSet.{u}) ⨿ Δ[0]) :
        (Δ[0] : SSet.{u}) ⟶ leftCone ((Δ[0] : SSet.{u}) ⨿ Δ[0])))) = finStarVertex n)
    (h₀ : A.proj.app _ ((A.categoricalPattern.diagram α).app _
      (yonedaEquiv (X := leftCone ((Δ[0] : SSet.{u}) ⨿ Δ[0]))
        ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]) ≫
          leftConeIncl.app ((Δ[0] : SSet.{u}) ⨿ Δ[0])))) =
      finStarVertex 0)
    (h₁ : A.proj.app _ ((A.categoricalPattern.diagram α).app _
      (yonedaEquiv (X := leftCone ((Δ[0] : SSet.{u}) ⨿ Δ[0]))
        ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]) ≫
          leftConeIncl.app ((Δ[0] : SSet.{u}) ⨿ Δ[0])))) =
      finStarVertex 0) : False := by
  obtain ⟨-, e₀, e₁, he₀, he₀', he₁, he₁', -, -, hs⟩ := α.2
  have src : ∀ e, (leftCone ((Δ[0] : SSet.{u}) ⨿ Δ[0])).δ 1 e = yonedaEquiv
      (leftConePoint.app ((Δ[0] : SSet.{u}) ⨿ Δ[0]) :
        (Δ[0] : SSet.{u}) ⟶ leftCone ((Δ[0] : SSet.{u}) ⨿ Δ[0])) →
      (A.proj.app _ (α.1.app _ e)).down.left = n := fun e he => by
    have H : finPointedNerve.δ 1 (A.proj.app _ (α.1.app _ e)) = finStarVertex n := by
      refine Eq.trans ?_ ((congrArg (fun v => A.proj.app _ (α.1.app _ v)) he).trans hc)
      rw [SimplicialObject.δ, SimplicialObject.δ, NatTrans.naturality_apply,
        NatTrans.naturality_apply]
    exact congrArg (fun v => (v.down.obj 0 : ℕ)) H
  have tgt : ∀ (e : (leftCone ((Δ[0] : SSet.{u}) ⨿ Δ[0])) _⦋1⦌) v,
      (leftCone ((Δ[0] : SSet.{u}) ⨿ Δ[0])).δ 0 e = v →
      A.proj.app _ (α.1.app _ v) = finStarVertex 0 →
      (A.proj.app _ (α.1.app _ e)).down.right = FinPointed.of 0 := fun e v he hv => by
    have H : finPointedNerve.δ 0 (A.proj.app _ (α.1.app _ e)) = finStarVertex 0 := by
      refine Eq.trans ?_ ((congrArg (fun v => A.proj.app _ (α.1.app _ v)) he).trans hv)
      rw [SimplicialObject.δ, SimplicialObject.δ, NatTrans.naturality_apply,
        NatTrans.naturality_apply]
    exact congrArg (fun v => (v.down.obj 0 : ℕ)) H
  have none : ∀ (m : ℕ), m = 0 → ∀ o : Option (Fin m), o.isSome = false := by
    rintro m rfl (_ | j)
    · rfl
    · exact j.elim0
  exact hs ⟨0, (src e₀ he₀).symm ▸ hn⟩ ⟨0, (src e₁ he₁).symm ▸ hn⟩ rfl
    ((none _ (tgt e₀ _ he₀' h₀) _).trans (none _ (tgt e₁ _ he₁' h₁) _).symm)

end PreoperadSanity

namespace PreoperadSanity

/-- `Triv^⊗ = N(Triv)`, the subcategory of `N(Fin∗)` on the inert morphisms (Canon's
`trivialSuboperad` of `Comm^⊗ = N(Fin∗)`; HA Example 2.1.1.20, p. 176). -/
abbrev trivSub : finPointedNerve.{u}.Subcomplex := trivialSuboperad (𝟙 finPointedNerve.{u})

/-- A simplex of `N(Fin∗)` all of whose edges are inert lies in `Triv^⊗`. -/
theorem mem_trivSub {n : ℕ} (x : finPointedNerve.{u} _⦋n⦌)
    (hx : ∀ s ∈ (Subcomplex.ofSimplex x).obj (op ⦋1⦌), FinPointed.inert s.down.hom) :
    x ∈ trivSub.{u}.obj (op ⦋n⦌) :=
  (le_sSup (s := Set.ofPred fun A : finPointedNerve.{u}.Subcomplex =>
      ∀ s ∈ A.obj (op ⦋1⦌), IsInertOver (𝟙 finPointedNerve.{u}) s)
    (fun s hs => ⟨hx s hs, isCocartesianEdge_id s⟩) :
      Subcomplex.ofSimplex x ≤ _) _ (Subcomplex.mem_ofSimplex_obj x)

/-- The vertex `⟨n⟩` of `Triv^⊗`, as a map `Δ⁰ → Triv^⊗`. -/
def trivVertex (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (trivSub.{u} : SSet.{u}) :=
  Subcomplex.lift (const (finStarVertex n)) (by
    have hv : finStarVertex.{u} n ∈ trivSub.{u}.obj (op ⦋0⦌) := by
      refine mem_trivSub _ fun s hs => ?_
      obtain ⟨g, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
      obtain rfl : g = SimplexCategory.σ 0 := Subsingleton.elim _ _
      exact finNat.marked_inert _ (Or.inr (finPointedNerve.σ_mem_degenerate 0 _))
    rintro m _ ⟨t, rfl⟩
    exact trivSub.map (m.unop.const _ 0).op hv)

/-- **`Triv^{⊗,♮}`**, the ∞-preoperad of HA Example 2.1.4.8: `N(Triv)` over `N(Fin∗)` through the
inclusion, with marked edges the inert edges of the ∞-operad `Triv^⊗` (Notation 2.1.4.5), together
with the degenerate ones (the module's convention for `O^{⊗,♮}`).

Clauses carrying content (Definition 2.1.4.2): the marked set `M` (here the `Triv^⊗`-inert edges,
not all or only the degenerate edges; `ρ¹ : ⟨2⟩ → ⟨1⟩` is marked, `trivNat_marked_rho`) and the
law `marked_inert` that every edge of `M` goes to an inert map of `Fin∗`; the structure map
`toFin` is the inclusion `N(Triv) ⊆ N(Fin∗)`, not the identity or a constant (its vertices lie
over every `⟨n⟩`, `trivVertex`).

See more: Lurie, Higher Algebra, Example 2.1.4.8, p. 190; Notation 2.1.4.5; Example 2.1.1.20,
p. 176. -/
def trivNat : Preoperad.{u} where
  toSSet := trivSub
  marked := {e | IsInertOver trivSub.{u}.ι e} ∪ (trivSub.{u} : SSet.{u}).degenerate 1
  degenerate_subset := Set.subset_union_right
  toFin := trivSub.ι
  marked_inert e := by
    rintro (⟨h, -⟩ | h)
    · exact h
    · exact finNat.marked_inert _ (Or.inr (degenerate_app_apply h trivSub.{u}.ι))

/-- HA Remark 2.1.4.3 (p. 189) at `Triv^{⊗,♮}`: its structure map is a map of marked simplicial
sets `Triv^{⊗,♮} → N(Fin∗)♮`, and under the equivalence `preoperad_equiv_markedOver` it is the
object `(N(Triv), M) → N(Fin∗)`. -/
theorem trivNat_overcategory :
    (∃ f : trivNat.{u}.toMarked ⟶ finNat.{u}.toMarked, f.hom = trivSub.{u}.ι) ∧
      ∃ E : Preoperad.{u} ≌ (preoperadProp.{u}).FullSubcategory,
        (E.functor.obj trivNat).obj = ⟨trivSub.{u}, trivSub.{u}.ι, fun _ => trivNat.{u}.marked,
          fun _ => trivNat.{u}.degenerate_subset⟩ :=
  ⟨⟨⟨trivSub.ι, fun e h => Or.inl (trivNat.marked_inert e h)⟩, rfl⟩,
    let ⟨E, hE⟩ := preoperad_equiv_markedOver.{u}
    ⟨E, hE trivNat⟩⟩

/-- An edge of `Triv^⊗` lies over an inert map of `Fin∗`. -/
theorem inert_of_mem_trivSub {s : finPointedNerve.{u} _⦋1⦌}
    (hs : s ∈ trivSub.{u}.obj (op ⦋1⦌)) : FinPointed.inert s.down.hom := by
  obtain ⟨_, ⟨A, hA, rfl⟩, hsA⟩ := hs
  exact (hA s hsA).1

/-- If `f` and `h ∘ f` are inert maps of `Fin∗`, so is `h`. -/
theorem inert_of_comp {a b c : FinPointed} (f : a ⟶ b) (h : b ⟶ c) (hf : FinPointed.inert f)
    (hfh : FinPointed.inert (f ≫ h)) : FinPointed.inert h := by
  intro j
  obtain ⟨k, hk, hku⟩ := hfh j
  refine ⟨f.hom.toFun k, hk, fun i hi => ?_⟩
  cases i with
  | none => exact absurd (hi.symm.trans h.hom.map_point) (Option.some_ne_none _)
  | some t =>
    obtain ⟨k', hk', -⟩ := hf t
    rw [← hk', hku k' (show h.hom.toFun (f.hom.toFun k') = some j by rw [hk']; exact hi)]

/-- The edge `g : ⦋1⦌ ⟶ ⦋n⦌` of an `n`-simplex of `N(Fin∗)` is the map `g 0 → g 1`. -/
theorem map_hom {n : ℕ} (x : finPointedNerve.{u} _⦋n⦌) (g : ⦋1⦌ ⟶ ⦋n⦌) :
    (finPointedNerve.{u}.map g.op x).down.hom =
      x.down.map (homOfLE (g.toOrderHom.monotone (Fin.zero_le 1))) := rfl

/-- Every edge of `Triv^⊗` is coCartesian over `N(Fin∗)` (an edge `1 → 2` of a
2-simplex of `N(Fin∗)` whose edges `0 → 1`, `0 → 2` are inert is inert), so every edge of `Triv^⊗`
is inert in the ∞-operad `Triv^⊗`. -/
theorem isCocartesianEdge_trivSub (e : (trivSub.{u} : SSet.{u}) _⦋1⦌) :
    IsCocartesianEdge trivSub.{u}.ι e := by
  intro k σ τ _ sq
  have hhorn : ∀ g : ⦋1⦌ ⟶ ⦋k + 2⦌,
      SSet.yonedaEquiv (SSet.stdSimplex.map g) ∈ (horn.{u} (k + 2) 0).obj (op ⦋1⦌) →
      FinPointed.inert (finPointedNerve.map g.op (SSet.yonedaEquiv τ)).down.hom := by
    intro g hg
    rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp]
    have h : (σ.app _ ⟨_, hg⟩).1 = τ.app _ (SSet.yonedaEquiv (SSet.stdSimplex.map g)) :=
      congrArg (fun φ => φ.app (op ⦋1⦌) ⟨_, hg⟩) sq.w
    rw [← h]
    exact inert_of_mem_trivSub (σ.app _ ⟨_, hg⟩).2
  have hτ : Subcomplex.range τ ≤ trivSub := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    refine mem_trivSub _ fun s hs => ?_
    obtain ⟨g, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
    by_cases hg : SSet.yonedaEquiv (SSet.stdSimplex.map g) ∈ (horn.{u} (k + 2) 0).obj (op ⦋1⦌)
    · exact hhorn g hg
    rw [mem_horn_iff_notMem_range] at hg
    push Not at hg
    have hv : ∀ i, SSet.yonedaEquiv (SSet.stdSimplex.map g) i = g.toOrderHom i := fun _ => rfl
    have hcase (a : Fin 2) :
        g.toOrderHom a = g.toOrderHom 0 ∨ g.toOrderHom a = g.toOrderHom 1 :=
      match a with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
    have hval : ∀ (m : ℕ) (hm : m < k + 3), m ≠ 0 →
        (g.toOrderHom 0 : ℕ) = m ∨ (g.toOrderHom 1 : ℕ) = m := fun m hm h0 => by
      obtain ⟨a, ha⟩ := hg ⟨m, hm⟩ (fun h => h0 (congrArg Fin.val h))
      rw [hv] at ha
      rcases hcase a with h | h <;> rw [h] at ha <;> simp [ha]
    have hmono : (g.toOrderHom 0 : ℕ) ≤ g.toOrderHom 1 := g.toOrderHom.monotone (Fin.zero_le 1)
    have h1 := hval 1 (by omega) (by omega)
    have h2 := hval 2 (by omega) (by omega)
    rcases k with _ | k
    swap
    · have h3 := hval 3 (by omega) (by omega)
      omega
    rw [map_hom]
    have hmem : ∀ (a b : Fin 3) (hab : a ≤ b) (c : Fin 3), c ≠ 0 → c ≠ a → c ≠ b →
        SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.mkOfLe a b hab)) ∈
          (horn.{u} 2 0).obj (op ⦋1⦌) := fun a b hab c hc ha hb => by
      rw [mem_horn_iff_notMem_range]
      refine ⟨c, hc, ?_⟩
      rintro ⟨i, hi⟩
      match i with
      | ⟨0, _⟩ => exact ha hi.symm
      | ⟨1, _⟩ => exact hb hi.symm
    have hi01 : FinPointed.inert ((SSet.yonedaEquiv τ).down.map
        (homOfLE (show (0 : Fin 3) ≤ 1 by decide))) :=
      hhorn (SimplexCategory.mkOfLe 0 1 (by decide))
        (hmem 0 1 _ 2 (by decide) (by decide) (by decide))
    have hi02 : FinPointed.inert ((SSet.yonedaEquiv τ).down.map
        (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) :=
      hhorn (SimplexCategory.mkOfLe 0 2 (by decide))
        (hmem 0 2 _ 1 (by decide) (by decide) (by decide))
    have key : ∀ (i j : Fin 3) (hij : i ≤ j), (i : ℕ) = 1 → (j : ℕ) = 2 →
        FinPointed.inert ((SSet.yonedaEquiv τ).down.map (homOfLE hij)) := by
      intro i j hij hi hj
      obtain rfl : i = 1 := Fin.ext hi
      obtain rfl : j = 2 := Fin.ext hj
      refine inert_of_comp _ _ hi01 ?_
      have e := (SSet.yonedaEquiv τ).down.map_comp
        (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) (homOfLE hij)
      have hi02' : FinPointed.inert ((SSet.yonedaEquiv τ).down.map
          (homOfLE (show (0 : Fin 3) ≤ 1 by decide) ≫ homOfLE hij)) := hi02
      exact e ▸ hi02'
    exact key _ _ _ (by omega) (by omega)
  exact ⟨⟨{ l := Subcomplex.lift τ hτ
            fac_left := (cancel_mono trivSub.ι).1 (by
              rw [Category.assoc, Subcomplex.lift_ι]; exact sq.w.symm)
            fac_right := Subcomplex.lift_ι _ _ }⟩⟩

/-- An edge of `N(Fin∗)` over an inert map lies in `Triv^⊗`. -/
theorem edge_mem_trivSub {a b : ℕ} (f : FinPointed.of a ⟶ FinPointed.of b)
    (hf : FinPointed.inert f) : finStarEdge.{u} f ∈ trivSub.{u}.obj (op ⦋1⦌) := by
  refine mem_trivSub _ fun s hs => ?_
  obtain ⟨g, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  rw [map_hom]
  have key (i j : Fin 2) (hij : i ≤ j) :
      FinPointed.inert ((ComposableArrows.mk₁ f).map (homOfLE hij)) :=
    match i, j, hij with
    | ⟨0, _⟩, ⟨0, _⟩, h => by
      have e : (ComposableArrows.mk₁ f).map (homOfLE h) = 𝟙 _ := (ComposableArrows.mk₁ f).map_id _
      rw [e]; exact fun k => ⟨some k, rfl, fun _ h => h⟩
    | ⟨0, _⟩, ⟨1, _⟩, _ => hf
    | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (by simp)
    | ⟨1, _⟩, ⟨1, _⟩, h => by
      have e : (ComposableArrows.mk₁ f).map (homOfLE h) = 𝟙 _ := (ComposableArrows.mk₁ f).map_id _
      rw [e]; exact fun k => ⟨some k, rfl, fun _ h => h⟩
  exact key _ _ _

/-- `ρ¹ : ⟨2⟩ → ⟨1⟩` is inert. -/
theorem proj_inert : FinPointed.inert (FinPointed.proj 2 0) := by
  intro j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine ⟨some 0, by decide, ?_⟩
  decide

/-- The marking of `Triv^{⊗,♮}` does work: the edge `ρ¹ : ⟨2⟩ → ⟨1⟩` of `N(Triv)` is inert in
`Triv^⊗` (coCartesian over `N(Fin∗)`), hence marked, and it is not degenerate. -/
theorem trivNat_marked_rho :
    ∃ e ∈ trivNat.{u}.marked, trivNat.{u}.toFin.app _ e = finStarEdge (FinPointed.proj 2 0) ∧
      e ∉ (trivSub.{u} : SSet.{u}).degenerate 1 := by
  refine ⟨⟨_, edge_mem_trivSub _ proj_inert⟩,
    Or.inl ⟨proj_inert, isCocartesianEdge_trivSub _⟩, rfl, fun h => ?_⟩
  have h' : finStarEdge.{u} (FinPointed.proj 2 0) ∈ finPointedNerve.{u}.degenerate (0 + 1) :=
    degenerate_app_apply h trivSub.{u}.ι
  rw [degenerate_eq_iUnion_range_σ] at h'
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 h'
  obtain rfl : i = 0 := Fin.eq_zero i
  have h0 : y.down.obj 0 = FinPointed.of 2 := congrArg (fun z => z.down.obj 0) hy
  have h1 : y.down.obj 0 = FinPointed.of 1 := congrArg (fun z => z.down.obj 1) hy
  exact absurd (show (2 : ℕ) = 1 from h0.symm.trans h1) (by decide)

/-- Separation: the nearest degenerate model, `N(Fin∗)♯` over the identity (the constant marking
⸤every edge⸥, which is what `Triv^{⊗,♮}` marks inside `N(Triv)`), is not an ∞-preoperad: the fold
edge `⟨2⟩ → ⟨1⟩` is marked and not inert. -/
theorem sharp_not_preoperad :
    ¬ ∀ e ∈ (Marked.sharp finPointedNerve.{u}).marked,
      FinPointed.inert (e : finPointedNerve.{u} _⦋1⦌).down.hom := fun h => by
  obtain ⟨i, -, hu⟩ := h (finStarEdge fold) trivial ⟨0, Nat.one_pos⟩
  exact absurd ((hu (some ⟨0, Nat.two_pos⟩) rfl).trans (hu (some ⟨1, Nat.one_lt_two⟩) rfl).symm)
    (by decide)

/-- **The inclusion `{⟨1⟩}♭ ⊆ Triv^{⊗,♮}`** of HA Example 2.1.4.8, a morphism of ∞-preoperads:
the vertex `⟨1⟩` of `N(Triv)`.

See more: Lurie, Higher Algebra, Example 2.1.4.8, p. 190. -/
def trivIncl : Preoperad.Hom (pt.{u} 1) trivNat :=
  ⟨⟨trivVertex 1, fun _ h => Or.inr (degenerate_app_apply h _)⟩, rfl⟩

/-- HA Proposition 2.1.4.6 (C), p. 189, at `{⟨1⟩}♭ ⊆ Triv^{⊗,♮}`: the underlying map of
simplicial sets is a monomorphism (so the inclusion is a cofibration of the ∞-operadic model
structure, which is not defined here). -/
theorem trivIncl_mono : Mono trivIncl.{u}.hom.hom := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  induction n using Opposite.rec with | op n => ?_
  induction n using SimplexCategory.rec with | _ d => ?_
  rw [mono_iff_injective]
  exact fun a b _ => pt_eq a b

/-- Separation: the nearest degenerate model, the constant map `{⟨1⟩}♭ → Triv^{⊗,♮}` at the
zero object `⟨0⟩` (a map of marked simplicial sets), is not a morphism of ∞-preoperads: no
morphism `{⟨1⟩}♭ → Triv^{⊗,♮}` has it as underlying map, the triangle over `N(Fin∗)` fails. -/
theorem trivIncl_separation (f : pt.{u} 1 ⟶ trivNat) : f.hom.hom ≠ trivVertex 0 := fun h => by
  have hw : f.hom.hom ≫ trivSub.{u}.ι = const (finStarVertex 1) := f.w
  rw [h] at hw
  exact absurd (show (0 : ℕ) = 1 from congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶
    finPointedNerve.{u} => (φ.app _ v0).down.obj 0) hw) (by decide)

/-- An isomorphism of `Fin∗` is inert. -/
theorem iso_inert {m n : ℕ} (α : FinPointed.of m ≅ FinPointed.of n) : FinPointed.inert α.hom := by
  have h₁ : ∀ x, α.hom.hom.toFun (α.inv.hom.toFun x) = x := fun x =>
    congrArg (fun φ : FinPointed.of n ⟶ FinPointed.of n => φ.hom.toFun x) α.inv_hom_id
  have h₂ : ∀ x, α.inv.hom.toFun (α.hom.hom.toFun x) = x := fun x =>
    congrArg (fun φ : FinPointed.of m ⟶ FinPointed.of m => φ.hom.toFun x) α.hom_inv_id
  intro j
  exact ⟨α.inv.hom.toFun (some j), h₁ _, fun i hi => by rw [← hi, h₂]⟩

/-- **The commutative ∞-operad `Comm^⊗ = N(Fin∗)`**, exhibited as an ∞-operad by the identity map
(as the example prescribes, HA Example 2.1.1.18).

Clauses carrying content (Definition 2.1.1.10, Canon's `IsInfinityOperad`): (1) coCartesian lifts
of inert maps `⟨m⟩ → ⟨n⟩`, (2) the lifts `x → xᵢ` of the `ρⁱ` form a relative limit, (3) every
`c₁, …, cₙ` over `⟨1⟩` has an `x` over `⟨n⟩` with coCartesian `x → cᵢ` over `ρⁱ`; all three
are exercised at every `n`, since `N(Fin∗)` has the vertex `⟨n⟩` for each `n` (unlike the point,
`commOperad_separation`).

See more: Lurie, Higher Algebra, Example 2.1.1.18, pdf p. 176, which takes `Comm^⊗` to be the nerve
`N(Fin∗)` itself, over `N(Fin∗)` by the identity map. -/
def commOperad : InfinityOperad.{u} := ⟨finPointedNerve, 𝟙 _, isInfinityOperad_id⟩

/-- HA Remark 2.1.1.13, p. 175, its lifting step at `Comm^⊗`: every isomorphism of `Fin∗` out of
`p(C)` is inert and lifts to a `p`-coCartesian edge out of `C`. (Canon has no categorical
fibrations; the inner-fibration half is clause (0) of the definition.) -/
theorem commOperad_iso_lift (x : commOperad.{u}.toSSet _⦋0⦌) {m n : ℕ}
    (α : FinPointed.of m ≅ FinPointed.of n) (hx : commOperad.{u}.proj.app _ x = finStarVertex m) :
    FinPointed.inert α.hom ∧ ∃ e : commOperad.{u}.toSSet _⦋1⦌, commOperad.{u}.toSSet.δ 1 e = x ∧
      commOperad.{u}.proj.app _ e = finStarEdge α.hom ∧ IsCocartesianEdge commOperad.{u}.proj e :=
  ⟨iso_inert α, commOperad.isInfinityOperad.2.1 x (finStarEdge α.hom) (iso_inert α)
    (hx ▸ ULift.ext _ _ (ComposableArrows.ext₀ rfl))⟩

/-- Separation: the nearest degenerate model, the point `Δ⁰` over `⟨1⟩` (the underlying
∞-category `Comm ≅ Δ⁰` of `Comm^⊗` without its tensor powers), is not an ∞-operad: clause (3) at
`n = 0` asks for an object over `⟨0⟩`. -/
theorem commOperad_separation :
    ¬ IsInfinityOperad (const (finStarVertex 1) : (Δ[0] : SSet.{u}) ⟶ finPointedNerve.{u}) :=
  fun h => by
    obtain ⟨x, -, hx, -⟩ := h.2.2.2 0 Fin.elim0 (fun i => i.elim0)
    exact absurd (show (1 : ℕ) = 0 from congrArg (fun v => (v.down.obj 0 : ℕ)) hx) (by decide)

end PreoperadSanity

namespace PreoperadSanity

/-- `f : ⟨m⟩ → ⟨n⟩` is a morphism of `Fin∗^inj`: `f⁻¹{i}` has at most one element for
`1 ≤ i ≤ n`. -/
def FinInj {a b : FinPointed} (f : a ⟶ b) : Prop :=
  ∀ (j : Fin b) (i i' : Option (Fin a)), f.hom.toFun i = some j → f.hom.toFun i' = some j → i = i'

/-- `E₀^⊗ = N(Fin∗^inj)`, the subcategory of `N(Fin∗)` on the morphisms of `Fin∗^inj`
(HA Example 2.1.1.19, p. 176). -/
abbrev e0Sub : finPointedNerve.{u}.Subcomplex :=
  Subcomplex.largestWith finPointedNerve.{u} 1 fun e => FinInj e.down.hom

/-- A simplex of `N(Fin∗)` all of whose edges are in `Fin∗^inj` lies in `E₀^⊗`. -/
theorem mem_e0Sub {n : ℕ} (x : finPointedNerve.{u} _⦋n⦌)
    (hx : ∀ s ∈ (Subcomplex.ofSimplex x).obj (op ⦋1⦌), FinInj s.down.hom) :
    x ∈ e0Sub.{u}.obj (op ⦋n⦌) :=
  (le_sSup (s := Set.ofPred fun A : finPointedNerve.{u}.Subcomplex =>
      ∀ s ∈ A.obj (op ⦋1⦌), FinInj (s : finPointedNerve.{u} _⦋1⦌).down.hom) hx :
      Subcomplex.ofSimplex x ≤ _) _ (Subcomplex.mem_ofSimplex_obj x)

/-- The map `⟨0⟩ → ⟨1⟩` of `Fin∗` (the unit of `E₀`). -/
def unitMap : FinPointed.of 0 ⟶ FinPointed.of 1 := FinPointed.ofPartial Fin.elim0

/-- `⟨0⟩ → ⟨1⟩` lies in `Fin∗^inj`. -/
theorem unitMap_finInj : FinInj unitMap := by
  rintro j (_ | i) (_ | i') h h'
  · rfl
  · exact i'.elim0
  · exact i.elim0
  · exact i.elim0

/-- The edge `⟨0⟩ → ⟨1⟩` of `N(Fin∗)` lies in `E₀^⊗`. -/
theorem unitEdge_mem : finStarEdge.{u} unitMap ∈ e0Sub.{u}.obj (op ⦋1⦌) := by
  refine mem_e0Sub _ fun s hs => ?_
  obtain ⟨g, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  rw [map_hom]
  have key (i j : Fin 2) (hij : i ≤ j) :
      FinInj ((ComposableArrows.mk₁ unitMap).map (homOfLE hij)) :=
    match i, j, hij with
    | ⟨0, _⟩, ⟨0, _⟩, h => by
      have e : (ComposableArrows.mk₁ unitMap).map (homOfLE h) = 𝟙 _ :=
        (ComposableArrows.mk₁ unitMap).map_id _
      rw [e]; exact fun _ _ _ h h' => h.trans h'.symm
    | ⟨0, _⟩, ⟨1, _⟩, _ => unitMap_finInj
    | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (by simp)
    | ⟨1, _⟩, ⟨1, _⟩, h => by
      have e : (ComposableArrows.mk₁ unitMap).map (homOfLE h) = 𝟙 _ :=
        (ComposableArrows.mk₁ unitMap).map_id _
      rw [e]; exact fun _ _ _ h h' => h.trans h'.symm
  exact key _ _ _

/-- **`E₀^{⊗,♮}`**, the ∞-preoperad of HA Example 2.1.4.9: `N(Fin∗^inj)` over `N(Fin∗)`
through the inclusion, marked by the inert edges of `E₀^⊗` (Notation 2.1.4.5) and the degenerate
ones (the module's convention for `O^{⊗,♮}`). See more: HA Example 2.1.1.19, p. 176, where `E₀^⊗`
is built from the subcategory `Fin∗^inj` of `Fin∗`. -/
def e0Nat : Preoperad.{u} where
  toSSet := e0Sub
  marked := {e | IsInertOver e0Sub.{u}.ι e} ∪ (e0Sub.{u} : SSet.{u}).degenerate 1
  degenerate_subset := Set.subset_union_right
  toFin := e0Sub.ι
  marked_inert e := by
    rintro (⟨h, -⟩ | h)
    · exact h
    · exact finNat.marked_inert _ (Or.inr (degenerate_app_apply h e0Sub.{u}.ι))

/-- `(Δ¹)♭` over the edge `⟨0⟩ → ⟨1⟩` of `N(Fin∗)`. -/
def unitEdge : Preoperad.{u} :=
  { Marked.flat Δ[1] with
    toFin := yonedaEquiv.symm (finStarEdge unitMap)
    marked_inert := fun e h => by
      have := degenerate_app_apply h (yonedaEquiv.symm (finStarEdge.{u} unitMap))
      exact finNat.marked_inert _ (Or.inr this) }

/-- The edge `⟨0⟩ → ⟨1⟩`, as a map `Δ¹ → N(Fin∗)`, lands in `E₀^⊗`. -/
theorem unitEdge_range :
    Subcomplex.range (SSet.yonedaEquiv.symm (finStarEdge.{u} unitMap)) ≤ e0Sub.{u} := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  simpa using unitEdge_mem

/-- **The inclusion `(Δ¹)♭ ⊆ E₀^{⊗,♮}`** of HA Example 2.1.4.9: the edge `⟨0⟩ → ⟨1⟩` of
`N(Fin∗^inj)`, a morphism of ∞-preoperads from `(Δ¹)♭` over that edge.

See more: Lurie, Higher Algebra, Example 2.1.4.9, pdf p. 190, which considers this inclusion
`(Δ¹)♭ ⊆ E₀^{⊗,♮}`. -/
def e0Incl : Preoperad.Hom unitEdge.{u} e0Nat :=
  ⟨⟨Subcomplex.lift (SSet.yonedaEquiv.symm (finStarEdge unitMap)) unitEdge_range,
    fun _ h => Or.inr (degenerate_app_apply h _)⟩, Subcomplex.lift_ι _ unitEdge_range⟩

/-- HA Proposition 2.1.4.6 (C), p. 189, at `(Δ¹)♭ ⊆ E₀^{⊗,♮}`: the underlying map
`Δ¹ → N(Fin∗^inj)` is a monomorphism (its simplices are told apart by the vertices `⟨0⟩ ≠ ⟨1⟩`
they lie over), so the inclusion is a cofibration. Canon has no ∞-operadic model structure, so
the weak-equivalence half (W) is not stated. -/
theorem e0Incl_mono : Mono e0Incl.{u}.hom.hom := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  induction n using Opposite.rec with | op n => ?_
  induction n using SimplexCategory.rec with | _ d => ?_
  rw [mono_iff_injective]
  intro a b hab
  have hobj : ∀ t : Fin 2, (finStarEdge.{u} unitMap).down.obj t = FinPointed.of t.val := by
    intro t
    match t with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  refine SSet.stdSimplex.ext _ _ fun k => Fin.ext ?_
  have h := congrArg (fun x : (e0Sub.{u} : SSet.{u}) _⦋d⦌ => x.1.down.obj k) hab
  exact (hobj _).symm.trans (h.trans (hobj _))

/-- The marked-map clause does work: the non-degenerate edge of `Δ¹` goes to an edge of
`E₀^{⊗,♮}` that is not marked (`⟨0⟩ → ⟨1⟩` is not inert), so `e0Incl` is no map out of `(Δ¹)♯`. -/
theorem e0Incl_edge_not_marked :
    e0Incl.{u}.hom.hom.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) ∉ e0Nat.{u}.marked := fun h => by
  have hin := e0Nat.marked_inert _ h
  change FinPointed.inert unitMap at hin
  obtain ⟨i, hi, -⟩ := hin 0
  rcases i with _ | i
  · exact Option.some_ne_none _ (hi.symm.trans (Pointed.Hom.map_point _))
  · exact Fin.elim0 i

/-- Separation: the nearest degenerate models, the constant maps `(Δ¹)♭ → E₀^{⊗,♮}` at a vertex
(the degenerate edges `s₀v`), are not the underlying map of any morphism of ∞-preoperads out of
`(Δ¹)♭` over `⟨0⟩ → ⟨1⟩`: the triangle over `N(Fin∗)` fails at the two vertices of `Δ¹`. -/
theorem e0Incl_separation (f : unitEdge.{u} ⟶ e0Nat) (v : (e0Sub.{u} : SSet.{u}) _⦋0⦌) :
    f.hom.hom ≠ const v := fun h => by
  have hw : f.hom.hom ≫ e0Sub.{u}.ι = SSet.yonedaEquiv.symm (finStarEdge unitMap) := f.w
  rw [h] at hw
  have h0 : v.1.down.obj 0 = FinPointed.of 0 :=
    congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ finPointedNerve.{u} =>
      (φ.app _ (stdSimplex.obj₀Equiv.symm 0)).down.obj 0) hw
  have h1 : v.1.down.obj 0 = FinPointed.of 1 :=
    congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ finPointedNerve.{u} =>
      (φ.app _ (stdSimplex.obj₀Equiv.symm 1)).down.obj 0) hw
  exact absurd (show (0 : ℕ) = 1 from h0.symm.trans h1) (by decide)

/-- Separation of the target: `E₀^⊗` is not `Comm^⊗ = N(Fin∗)`; the fold edge `⟨2⟩ → ⟨1⟩` has
two points over `1` and is not in `N(Fin∗^inj)`. -/
theorem fold_not_mem_e0Sub : finStarEdge.{u} fold ∉ e0Sub.{u}.obj (op ⦋1⦌) := fun hs => by
  obtain ⟨_, ⟨A, hA, rfl⟩, hsA⟩ := hs
  have hf : FinInj fold := hA _ hsA
  have h := hf 0 (some ⟨0, Nat.two_pos⟩) (some ⟨1, Nat.one_lt_two⟩) rfl rfl
  exact absurd h (by decide)

/-- HA Example 2.1.1.18, p. 176, the example's own statement at `commOperad`: the fibre of
`Comm^⊗` over every `⟨n⟩` is `Δ⁰`; at `n = 1` this is `Comm ≅ Δ⁰` (the fibre over `⟨1⟩` is
Canon's `underlyingCategory`). -/
theorem commOperad_fiber_iso (n : ℕ) :
    Nonempty (fiber commOperad.{u}.proj (finStarVertex n) ≅ Δ[0]) :=
  haveI : IsIso commOperad.{u}.proj := inferInstanceAs (IsIso (𝟙 _))
  ⟨asIso (pullback.snd _ _)⟩

end PreoperadSanity

open CategoryTheory Simplicial SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Preoperad

/-- The binary operation of `Comm^⊗`: the map of ∞-preoperads `(Δ¹)♭ → N(Fin∗)♮` classifying the
fold (multiplication) edge `⟨2⟩ → ⟨1⟩` of `N(Fin∗)`, over `N(Fin∗)` by construction
(Lurie, Higher Algebra, Definition 2.1.4.2). -/
def mul : Preoperad.Hom PreoperadSanity.foldEdge.{u} PreoperadSanity.finNat :=
  ⟨⟨yonedaEquiv.symm (finStarEdge PreoperadSanity.fold),
      fun _ h => Or.inr (degenerate_app_apply h _)⟩,
    Category.comp_id _⟩

end HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Preoperad

