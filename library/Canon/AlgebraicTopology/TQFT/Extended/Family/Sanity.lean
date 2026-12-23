import Canon.AlgebraicTopology.TQFT.Extended.Family
import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.CoCartesian.Sanity
import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration.Widening.CocartesianFibrationRegime
import Mathlib.CategoryTheory.Bicategory.Span.Basic

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Bundle
open scoped Manifold ContDiff

universe u

namespace TopCat.Correspondence.FamilySanity

/-- The correspondence `* ← * → Y` picking `y`. -/
def spanTo (Y : TopCat.{0}) (y : Y) : Correspondence (TopCat.of PUnit) Y :=
  ⟨TopCat.of PUnit, ⟨fun _ => (PUnit.unit, y), by fun_prop⟩⟩

/-- The correspondence `Y ← * → *` picking `y`. -/
def spanFrom (Y : TopCat.{0}) (y : Y) : Correspondence Y (TopCat.of PUnit) :=
  ⟨TopCat.of PUnit, ⟨fun _ => (y, PUnit.unit), by fun_prop⟩⟩

/-- Composition is the homotopy (not the strict) fibre product: the composite of the points `0`
and `1` of the interval is nonempty (a path joins them), although the strict pullback is empty. -/
theorem comp_apex_nonempty_interval :
    Nonempty
      ((spanTo (TopCat.of unitInterval) 0).comp (spanFrom (TopCat.of unitInterval) 1)).apex :=
  ⟨⟨(PUnit.unit, ContinuousMap.id _, PUnit.unit), rfl, rfl⟩⟩

/-- The composite of the two points of the discrete space `Bool` is empty: no path joins them. -/
theorem comp_apex_isEmpty_bool :
    IsEmpty ((spanTo (TopCat.of Bool) true).comp (spanFrom (TopCat.of Bool) false)).apex := by
  refine ⟨fun t => ?_⟩
  obtain ⟨⟨_, γ, _⟩, h0, h1⟩ := t
  change γ 0 = true at h0
  change γ 1 = false at h1
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (f := (γ : unitInterval → Bool)) γ.continuous (x := 0) (y := 1)
  rw [h0, h1] at this
  exact Bool.noConfusion this

/-- Agreement: a correspondence `X ← Z → Y` is the same as Mathlib's `Span ⊤ ⊤ X Y` in `TopCat` (a
map to `X × Y` is a pair of legs). Only the carrier agrees: Mathlib composes spans by strict
pullback, `Fam_1` by the homotopy fibre product. -/
theorem nonempty_equivSpan (X Y : TopCat.{u}) :
    Nonempty (Correspondence X Y ≃ Span (⊤ : MorphismProperty TopCat.{u}) ⊤ X Y) :=
  ⟨{ toFun Z := ⟨Z.apex, TopCat.ofHom (ContinuousMap.fst.comp Z.toProd),
      TopCat.ofHom (ContinuousMap.snd.comp Z.toProd), True.intro, True.intro⟩
     invFun S := ⟨S.apex, S.l.hom.prodMk S.r.hom⟩
     left_inv _ := rfl
     right_inv _ := rfl }⟩

/-- The leg of `ev_X : 1 → X × X` is the diagonal. -/
theorem ev_toProd_diag (X : TopCat.{u}) (x : X) :
    ((ev X).toProd x).2.1 = ((ev X).toProd x).2.2 := rfl

/-- The leg of `coev_X : X × X → 1` is the diagonal. -/
theorem coev_toProd_diag (X : TopCat.{u}) (x : X) :
    ((coev X).toProd x).1.1 = ((coev X).toProd x).1.2 := rfl

/-- `ev_X` joins only points of one path component: for discrete `Bool` nothing of `ev` lies
over the off-diagonal pair `(true, false)`, even up to homotopy. -/
theorem ev_comp_isEmpty_bool :
    IsEmpty ((ev (TopCat.of Bool)).comp
      (spanFrom (TopCat.of (TopCat.of Bool × TopCat.of Bool)) (true, false))).apex := by
  refine ⟨fun t => ?_⟩
  obtain ⟨⟨x, γ, _⟩, h0, h1⟩ := t
  change γ 0 = (x, x) at h0
  change γ 1 = (true, false) at h1
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (f := (γ : unitInterval → Bool × Bool)) γ.continuous (x := 0) (y := 1)
  rw [h0, h1] at this
  exact Bool.noConfusion ((Prod.ext_iff.1 this).1.symm.trans (Prod.ext_iff.1 this).2)

/-- `coev_X` joins only points of one path component: for discrete `Bool` nothing of `coev`
lies over the off-diagonal pair `(true, false)`, even up to homotopy. -/
theorem coev_comp_isEmpty_bool :
    IsEmpty ((spanTo (TopCat.of (TopCat.of Bool × TopCat.of Bool)) (true, false)).comp
      (coev (TopCat.of Bool))).apex := by
  refine ⟨fun t => ?_⟩
  obtain ⟨⟨_, γ, x⟩, h0, h1⟩ := t
  change γ 0 = (true, false) at h0
  change γ 1 = (x, x) at h1
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (f := (γ : unitInterval → Bool × Bool)) γ.continuous (x := 0) (y := 1)
  rw [h0, h1] at this
  exact Bool.noConfusion ((Prod.ext_iff.1 this).1.trans (Prod.ext_iff.1 this).2.symm)

/-- The correspondence `* ← Bool → *` with apex the discrete space `Bool`. -/
def boolSpan : Correspondence (TopCat.of PUnit) (TopCat.of PUnit) :=
  ⟨TopCat.of Bool, ⟨fun _ => (PUnit.unit, PUnit.unit), by fun_prop⟩⟩

/-- The tensor product of correspondences has apex the product of the apexes, not its image in
the product of the ends: `boolSpan ⊗ boolSpan` has four points (its image in `* × *` has one). -/
theorem card_apex_boolSpan_tensor : Nat.card (boolSpan.tensor boolSpan).apex = 4 := by
  change Nat.card (Bool × Bool) = 4
  simp

/-- A correspondence is a span, not a subspace of the product of its ends: the two points of
the apex of `boolSpan` lie over the same point, so the legs of a correspondence need not be
jointly injective. -/
theorem exists_toProd_not_injective :
    ∃ Z : Correspondence (TopCat.of PUnit.{1}) (TopCat.of PUnit.{1}),
      ¬ Function.Injective Z.toProd :=
  ⟨boolSpan, fun h => Bool.false_ne_true (h rfl)⟩

/-- Every space is the apex of a correspondence from the point to the point. -/
theorem exists_apex_eq (S : TopCat.{0}) :
    ∃ Z : Correspondence (TopCat.of PUnit.{1}) (TopCat.of PUnit.{1}), Z.apex = S :=
  ⟨⟨S, ⟨fun _ => (PUnit.unit, PUnit.unit), by fun_prop⟩⟩, rfl⟩

/-- Non-instance: the points `true` and `false` of discrete `Bool`, as correspondences
`* → Bool`, are not equivalent: their target legs are not homotopic (with compatibility asked
only of the source legs, the identity of `*` would be an equivalence). -/
theorem isEmpty_homotopyEquiv_spanTo :
    IsEmpty (HomotopyEquiv (spanTo (TopCat.of Bool) true) (spanTo (TopCat.of Bool) false)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨F⟩ := e.homotopic_toProd
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (f := fun t : unitInterval => ((F (t, PUnit.unit)).2 : Bool))
    (continuous_snd.comp (F.continuous.comp (continuous_id.prodMk continuous_const)))
    (x := 0) (y := 1)
  have h0 : (F (0, PUnit.unit)).2 = false := congrArg Prod.snd (F.apply_zero _)
  have h1 : (F (1, PUnit.unit)).2 = true := congrArg Prod.snd (F.apply_one _)
  exact Bool.false_ne_true (h0.symm.trans (this.trans h1))

/-- Equivalence of correspondences is reflexive: the identity of the apex. -/
theorem homotopyEquiv_refl {X Y : TopCat.{u}} (Z : Correspondence X Y) :
    Nonempty (HomotopyEquiv Z Z) :=
  ⟨⟨ContinuousMap.HomotopyEquiv.refl _, ContinuousMap.Homotopic.refl _⟩⟩

/-- Non-instance: a correspondence with nonempty apex is not equivalent to one with empty
apex. -/
theorem isEmpty_homotopyEquiv {X Y : TopCat.{u}} (Z Z' : Correspondence X Y)
    [Nonempty Z.apex] [IsEmpty Z'.apex] : IsEmpty (HomotopyEquiv Z Z') :=
  ⟨fun e => isEmptyElim (e.toHomotopyEquiv.toFun (Classical.arbitrary Z.apex))⟩

/-- `id_X ∘ id_X` for the discrete space `Bool` is the space of paths in `Bool`, which has two
points (for the full span `X ← X × X → X` it would have eight). -/
theorem card_apex_id_comp_id_bool :
    Nat.card ((id (TopCat.of Bool)).comp (id (TopCat.of Bool))).apex = 2 := by
  let e : Bool → ((id (TopCat.of Bool)).comp (id (TopCat.of Bool))).apex :=
    fun b => ⟨(b, ContinuousMap.const _ b, b), rfl, rfl⟩
  have he : Function.Bijective e := by
    refine ⟨fun a b h => congrArg (fun t => t.1.1) h, fun t => ?_⟩
    obtain ⟨⟨x, γ, y⟩, h0, h1⟩ := t
    change γ 0 = x at h0
    change γ 1 = y at h1
    have hc : ∀ s, γ s = γ 0 := fun s =>
      PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
        (f := (γ : unitInterval → Bool)) γ.continuous
    have hxy : x = y := by rw [← h0, ← h1, hc 1]
    subst hxy
    refine ⟨x, Subtype.ext (Prod.ext rfl (Prod.ext (ContinuousMap.ext fun s => ?_) rfl))⟩
    exact ((hc s).trans h0).symm
  rw [← Nat.card_congr (Equiv.ofBijective e he)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The tensor `(* → true) ⊗ id_Bool` has target leg `(true, b)`, in this order: nothing of it
lies over the pair `(false, true)`, even up to homotopy (with the factors of the target leg
swapped, `b = false` would). -/
theorem tensor_comp_isEmpty_bool :
    IsEmpty (((spanTo (TopCat.of Bool) true).tensor (id (TopCat.of Bool))).comp
      (spanFrom (TopCat.of (TopCat.of Bool × TopCat.of Bool)) (false, true))).apex := by
  refine ⟨fun t => ?_⟩
  obtain ⟨⟨⟨_, b⟩, γ, _⟩, h0, h1⟩ := t
  change γ 0 = (true, b) at h0
  change γ 1 = (false, true) at h1
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (f := (γ : unitInterval → Bool × Bool)) γ.continuous (x := 0) (y := 1)
  rw [h0, h1] at this
  exact Bool.noConfusion (Prod.ext_iff.1 this).1

/-- Reindexing moves the ends: `(* → true)` reindexed along negation of `Bool` picks `false`, so
nothing of it lies over `true`, even up to homotopy (without the reindexing it would). -/
theorem map_not_comp_isEmpty :
    IsEmpty (((spanTo (TopCat.of Bool) true).map (ContinuousMap.id _) ⟨not, by fun_prop⟩).comp
      (spanFrom (TopCat.of Bool) true)).apex := by
  refine ⟨fun t => ?_⟩
  obtain ⟨⟨_, γ, _⟩, h0, h1⟩ := t
  change γ 0 = false at h0
  change γ 1 = true at h1
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (f := (γ : unitInterval → Bool)) γ.continuous (x := 0) (y := 1)
  rw [h0, h1] at this
  exact Bool.noConfusion this

/-- Reindexing along the identities of both ends is the identity. -/
theorem map_id {X Y : TopCat.{u}} (Z : Correspondence X Y) :
    Z.map (ContinuousMap.id _) (ContinuousMap.id _) = Z := rfl

/-- The dimension `coev_X ∘ ev_X` of a discrete space is the free loop space `LX ≃ X`: for
`X = Bool` its apex has two points. -/
theorem card_apex_ev_comp_coev_bool :
    Nat.card ((ev (TopCat.of Bool)).comp (coev (TopCat.of Bool))).apex = 2 := by
  let e : Bool → ((ev (TopCat.of Bool)).comp (coev (TopCat.of Bool))).apex :=
    fun b => ⟨(b, ContinuousMap.const _ ((b, b) : Bool × Bool), b), rfl, rfl⟩
  have he : Function.Bijective e := by
    refine ⟨fun a b h => congrArg (fun t => t.1.1) h, fun t => ?_⟩
    obtain ⟨⟨x, γ, y⟩, h0, h1⟩ := t
    change γ 0 = (x, x) at h0
    change γ 1 = (y, y) at h1
    have hc : ∀ s, γ s = γ 0 := fun s =>
      PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
        (f := (γ : unitInterval → Bool × Bool)) γ.continuous
    have hxy : x = y := by
      have := hc 1
      rw [h0, h1] at this
      exact (Prod.ext_iff.1 this).1.symm
    subst hxy
    refine ⟨x, Subtype.ext (Prod.ext rfl (Prod.ext (ContinuousMap.ext fun s => ?_) rfl))⟩
    exact ((hc s).trans h0).symm
  rw [← Nat.card_congr (Equiv.ofBijective e he)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool]

end TopCat.Correspondence.FamilySanity

namespace SSet.FamilySanity

variable {C : QCat.{u}}

/-- A 1-morphism out of a family on the empty space has empty apex. -/
theorem Family.Hom.isEmpty_apex {A B : Family C} [IsEmpty A.space] (φ : A.Hom B) :
    IsEmpty φ.apex :=
  ⟨fun z => isEmptyElim (φ.toProd z).1⟩

/-- A 1-morphism `(X, f) → (Y, g)` runs from `f`: at `0` its transformation is `f ∘ p₁`. -/
theorem Family.Hom.source_eq {A B : Family C} (φ : A.Hom B) :
    ι₀ ≫ φ.transformation =
      TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.fst.comp φ.toProd)) ≫ A.localSystem :=
  φ.transformation_zero

/-- Every space carries exactly one `*`-valued local system. -/
theorem Fam.subsingleton_localSystem (X : TopCat.{u}) :
    Subsingleton (TopCat.toSSet.obj X ⟶ QCat.discretePoint.{u}.obj) := by
  refine ⟨fun f g => ?_⟩
  ext n σ
  exact ComposableArrows.ext (fun _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)

/-- Objects of `Fam_n` are exactly topological spaces. -/
theorem Fam.bijective_space : Function.Bijective (Family.space : Fam.{u} → TopCat.{u}) := by
  refine ⟨fun A B h => ?_, fun X =>
    ⟨⟨X, SSet.const (ComposableArrows.mk₀ (Discrete.mk default))⟩, rfl⟩⟩
  obtain ⟨X, f⟩ := A
  obtain ⟨Y, g⟩ := B
  dsimp only at h
  subst h
  have := Fam.subsingleton_localSystem X
  rw [Subsingleton.elim f g]

/-- The tensor product on vertices: `h(x, y) = f(x) ⊗ g(y)`, in this order. -/
theorem Family.tensor_app_vertex (μ : C.obj ⊗ C.obj ⟶ C.obj) (A B : Family C) (x : A.space)
    (y : B.space) :
    (Family.tensor μ A B).localSystem.app _
        (TopCat.toSSetObj₀Equiv.symm ((x, y) : A.space × B.space)) =
      μ.app _ (A.localSystem.app _ (TopCat.toSSetObj₀Equiv.symm x),
        B.localSystem.app _ (TopCat.toSSetObj₀Equiv.symm y)) := rfl

/-- The tensor product with a family on the empty space lies over the empty space. -/
theorem Family.tensor_isEmpty (μ : C.obj ⊗ C.obj ⟶ C.obj) (A B : Family C)
    [IsEmpty B.space] :
    IsEmpty (Family.tensor μ A B).space :=
  ⟨fun p => isEmptyElim (p : A.space × B.space).2⟩

/-- The tensor product of 1-morphisms at a product point `(z, w)`: its transformation edge is
`μ(η_φ(z), η_ψ(w))`, in this order. -/
theorem Family.Hom.tensor_edge (μ : C.obj ⊗ C.obj ⟶ C.obj) {A B A' B' : Family C}
    (φ : A.Hom B) (ψ : A'.Hom B') (z : φ.apex) (w : ψ.apex) :
    yonedaEquiv (lift (const (TopCat.toSSetObj₀Equiv.symm ((z, w) : φ.apex × ψ.apex)))
        (𝟙 Δ[1]) ≫ (φ.tensor μ ψ).transformation) =
      μ.app _ (yonedaEquiv (lift (const (TopCat.toSSetObj₀Equiv.symm z)) (𝟙 Δ[1]) ≫
        φ.transformation), yonedaEquiv (lift (const (TopCat.toSSetObj₀Equiv.symm w))
          (𝟙 Δ[1]) ≫ ψ.transformation)) := rfl

/-- `χ` is compatible with base change: `χ(X', f ∘ g, x') = χ(X, f, g x')`. -/
theorem PointedFamily.eval_pullback (A : Family C) {X' : TopCat.{u}} (g : X' ⟶ A.space)
    (x' : X') :
    PointedFamily.eval ⟨⟨X', TopCat.toSSet.map g ≫ A.localSystem⟩, x'⟩ =
      PointedFamily.eval ⟨A, g x'⟩ := rfl

/-- Every point of every family is an object of `Fam_n^*(C)`: objects are exactly the pairs of a
family `(X, f)` and a point `x ∈ X`, with no further condition. -/
theorem PointedFamily.surjective_sigma :
    Function.Surjective fun B : PointedFamily C => (⟨B.toFamily, B.basepoint⟩ : Σ A : Family C,
      A.space) :=
  fun ⟨A, x⟩ => ⟨⟨A, x⟩, rfl⟩

/-- An object of `Fam_n^*(C)` lies over a nonempty space. -/
theorem PointedFamily.nonempty_space (A : PointedFamily C) : Nonempty A.space :=
  ⟨A.basepoint⟩

/-- `χ` on a pointed 1-morphism `(Z, η, z) : (X, f, x) → (Y, g, y)` is an edge from
`χ(X, f, x)`: its source is `f(x)`. -/
theorem PointedFamily.evalHom_source {A B : PointedFamily C} (φ : A.Hom B) :
    C.obj.δ 1 (PointedFamily.evalHom φ) = A.eval := by
  simp only [PointedFamily.evalHom, ← stdSimplex.yonedaEquiv_δ_comp, comp_lift_assoc,
    stdSimplex.δ_one_eq_const, Category.comp_id]
  have h : lift ((const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫
      const (TopCat.toSSetObj₀Equiv.symm φ.basepoint))
        (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) =
      (const (TopCat.toSSetObj₀Equiv.symm φ.basepoint) : Δ[0] ⟶ _) ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [h, Category.assoc, φ.transformation_zero, yonedaEquiv_comp, yonedaEquiv_const]
  change A.localSystem.app _ ((TopCat.toSSet.map _).app _ _) =
    A.localSystem.app _ (TopCat.toSSetObj₀Equiv.symm A.basepoint)
  congr 1
  have hz : A.basepoint = (φ.toProd φ.basepoint).1 := by rw [φ.toProd_basepoint]
  rw [hz]
  rfl

/-- `χ` on a pointed 1-morphism `(Z, η, z) : (X, f, x) → (Y, g, y)` is an edge to
`χ(Y, g, y)`: its target is `g(y)`. -/
theorem PointedFamily.evalHom_target {A B : PointedFamily C} (φ : A.Hom B) :
    C.obj.δ 0 (PointedFamily.evalHom φ) = B.eval := by
  simp only [PointedFamily.evalHom, ← stdSimplex.yonedaEquiv_δ_comp, comp_lift_assoc,
    stdSimplex.δ_zero_eq_const, Category.comp_id]
  have h : lift ((const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫
      const (TopCat.toSSetObj₀Equiv.symm φ.basepoint))
        (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) =
      (const (TopCat.toSSetObj₀Equiv.symm φ.basepoint) : Δ[0] ⟶ _) ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [h, Category.assoc, φ.transformation_one, yonedaEquiv_comp, yonedaEquiv_const]
  change B.localSystem.app _ ((TopCat.toSSet.map _).app _ _) =
    B.localSystem.app _ (TopCat.toSSetObj₀Equiv.symm B.basepoint)
  congr 1
  have hz : B.basepoint = (φ.toProd φ.basepoint).2 := by rw [φ.toProd_basepoint]
  rw [hz]
  rfl

/-- The unit family `(*, 1)` lies over a point, where its local system takes the value `1`. -/
theorem Family.unit_eval (one : C.obj _⦋0⦌) :
    PointedFamily.eval ⟨Family.unit one, PUnit.unit⟩ = one := by
  simp only [PointedFamily.eval, Family.unit, const_app, SimplexCategory.const_eq_id, op_id,
    CategoryTheory.Functor.map_id, id_apply, TypeCat.hom_ofHom]
  rfl

/-- For the identity functor every edge is coCartesian. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨⟨τ, by simpa only [Category.comp_id] using sq.w.symm, Category.comp_id τ⟩⟩⟩

/-- The identity is a coCartesian fibration (the lifts start at the given vertex). -/
theorem isCocartesianFibration_id (X : SSet.{u}) : IsCocartesianFibration (𝟙 X) :=
  ⟨innerFibrations.id_mem X, fun _ g h => ⟨g, h, rfl, isCocartesianEdge_id g⟩⟩

/-- The horn `Λ[2, 0] ⟶ Δ[1]` with edge `{0, 1}` the edge `0 → 1` and edge `{0, 2}`
constant. -/
noncomputable def hornTwoZeroToOne : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  horn.IsCompatible.desc (X := Δ[1]) (i := 0)
    (f := fun j _ => if j = 2 then 𝟙 Δ[1] else const (stdSimplex.obj₀Equiv.symm 0)) (by
      simp only [horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, ne_eq, not_true_eq_false, Fin.mk_one,
          one_ne_zero, not_false_eq_true, lt_self_iff_false, Fin.reduceFinMk, Fin.reduceEq,
          Fin.reduceLT, Fin.reducePred, ↓reduceIte, stdSimplex.obj₀Equiv_symm_apply, comp_const,
          Fin.castPred_one, Category.comp_id, Fin.lt_one_iff] at hj hk hjk ⊢
      exact (stdSimplex.δ_one_eq_const).symm)

/-- Non-instance: the edge `0 → 1` of `Δ[1]` is not coCartesian over the point. The horn
`Λ[2, 0] ⟶ Δ[1]` with edge `{0, 1}` the edge `0 → 1` and edge `{0, 2}` constant at `0` has no
filler, since a `2`-simplex of `Δ[1]` is monotone. -/
theorem not_isCocartesianEdge_stdSimplex_one :
    ¬ IsCocartesianEdge (toUnit (Δ[1] : SSet.{u})) (yonedaEquiv (𝟙 Δ[1])) := by
  intro h
  have hι : ∀ (j : Fin 3) (hj : j ≠ 0), horn.ι 0 j hj ≫ hornTwoZeroToOne =
      if j = 2 then 𝟙 Δ[1] else const (stdSimplex.obj₀Equiv.symm 0) := fun j hj =>
    horn.IsCompatible.ι_desc _ j hj
  obtain ⟨⟨l, hl, -⟩⟩ := h 0 hornTwoZeroToOne (toUnit _) (by
    have he : horn.edge 2 0 0 1 (Fin.zero_le _) (by decide) =
        (horn.ι 0 2 (by decide)).app _ (yonedaEquiv (𝟙 Δ[1])) := by
      rw [horn.ι, yonedaEquiv_symm_app_id]
      apply Subtype.ext
      ext i
      fin_cases i <;> rfl
    rw [he, ← NatTrans.comp_app_apply, hι]
    rfl) ⟨toUnit_unique _ _⟩
  have hδ : ∀ (j : Fin 3) (hj : j ≠ 0), stdSimplex.δ j ≫ l =
      if j = 2 then 𝟙 Δ[1] else const (stdSimplex.obj₀Equiv.symm 0) := fun j hj => by
    rw [← horn.ι_ι 0 j hj, Category.assoc, hl, hι]
  have a1 := congrArg (fun t : Δ[1] _⦋1⦌ => t 1)
    (congrArg yonedaEquiv (hδ 2 (by decide)))
  have a2 := congrArg (fun t : Δ[1] _⦋1⦌ => t 1)
    (congrArg yonedaEquiv (hδ 1 (by decide)))
  simp only [stdSimplex.yonedaEquiv_δ_comp, if_pos, if_neg (show (1 : Fin 3) ≠ 2 by decide)]
    at a1 a2
  change yonedaEquiv l 1 = 1 at a1
  change yonedaEquiv l 2 = 0 at a2
  have hm := (stdSimplex.asOrderHom (yonedaEquiv l)).monotone (show (1 : Fin 3) ≤ 2 by decide)
  change yonedaEquiv l 1 ≤ yonedaEquiv l 2 at hm
  rw [a1, a2] at hm
  exact absurd hm (by decide)

/-- In a categorical chain complex `Z_0 ≃ *`: `Z_0 → *` lifts against `∂Δ¹ ⊂ Δ¹`, so any
two vertices of `Z_0` are joined by an edge. -/
theorem CategoricalChainComplex.hasLiftingProperty_boundary {n : ℕ}
    (c : CategoricalChainComplex.{u} n) (h : 0 < n) :
    HasLiftingProperty (∂Δ[1] : Subcomplex Δ[1]).ι (toUnit (c.base ⟨0, h⟩).obj) :=
  c.base_zero h _ (MorphismProperty.monomorphisms.infer_property _)

/-- `Z_1` lies over the unit of `Z_0` in `C_1`. -/
theorem CategoricalChainComplex.fiberInclusion_proj {n : ℕ} (c : CategoricalChainComplex.{u} n)
    (h : 1 < n) :
    c.fiberInclusion 0 h ≫ c.proj ⟨0, by omega⟩ =
      toUnit _ ≫ SSet.const (c.unit ⟨0, by omega⟩) :=
  (c.isFiber 0 h).w

end SSet.FamilySanity

namespace Manifold.FamilySanity

/-- A nonempty manifold of dimension `1 > n = 0` has no `(X, ζ)`-structure: `Z_(X,ζ)(M) = ∅`. -/
theorem xStructureFamily_isEmpty_of_lt :
    IsEmpty (xStructureFamily 0 (Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 0)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).space := by
  refine ⟨fun s => ?_⟩
  have e : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ
      (Fin (0 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))))) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin 0) :=
    (s : XStructure 0 (Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 0)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).fiberEquiv 0
  have := e.finrank_eq
  simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_unique, zero_tsub,
    Fintype.card_eq_zero, add_zero, one_ne_zero] at this

/-- A total space over a subsingleton base with subsingleton fibres is a subsingleton. -/
theorem subsingleton_totalSpace {B F : Type*} {Z : B → Type*} [Subsingleton B]
    (h : ∀ b, Subsingleton (Z b)) : Subsingleton (TotalSpace F Z) :=
  ⟨fun ⟨b, v⟩ ⟨b', v'⟩ => by
    obtain rfl := Subsingleton.elim b b'
    rw [(h b).elim v v']⟩

/-- `ℝ^{0-k}` is the zero space. -/
local instance (k : ℕ) : Subsingleton (EuclideanSpace ℝ (Fin (0 - k))) := by
  rw [Nat.zero_sub]
  infer_instance

/-- The `(I, ℝ⁰)`-structure on the point `ℝ⁰` with constant map at `x ∈ I` (for
`n = 0`, `ζ = 0`). -/
noncomputable def constXStructure (x : unitInterval) :
    XStructure 0 (Trivial unitInterval (EuclideanSpace ℝ (Fin 0)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) where
  toFun := ContinuousMap.const _ x
  fiberEquiv m :=
    letI : Subsingleton (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) m ×
        EuclideanSpace ℝ (Fin (0 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :=
      inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0) × _))
    LinearEquiv.ofSubsingleton _ _
  continuous_toFun_total := by
    have := subsingleton_totalSpace (B := EuclideanSpace ℝ (Fin 0))
      (F := EuclideanSpace ℝ (Fin 0))
      (Z := ⇑(ContinuousMap.const (EuclideanSpace ℝ (Fin 0)) x) *ᵖ
        (Trivial unitInterval (EuclideanSpace ℝ (Fin 0))))
      fun _ => inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    exact continuous_of_const fun _ _ => Subsingleton.elim _ _
  continuous_invFun_total := by
    have := subsingleton_totalSpace (B := EuclideanSpace ℝ (Fin 0))
      (F := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (0 - Module.finrank ℝ
        (EuclideanSpace ℝ (Fin 0)))))
      (Z := (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) :
        EuclideanSpace ℝ (Fin 0) → Type _) ×ᵇ
          Trivial (EuclideanSpace ℝ (Fin 0))
            (EuclideanSpace ℝ (Fin (0 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))))))
      fun _ => inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0) ×
        EuclideanSpace ℝ (Fin (0 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))))))
    exact continuous_of_const fun _ _ => Subsingleton.elim _ _

/-- The natural topology on `Z_(X,ζ)(M)` is not discrete: for `M` the point, `n = 0`, `ζ = 0`
over `X = I`, the constant structures `x ↦ (const x, 0)` form a continuous path in
`Z_(X,ζ)(M)`. It is injective, so for the discrete topology it would be constant. -/
theorem continuous_constXStructure : Continuous constXStructure := by
  refine continuous_induced_rng.2 (Continuous.prodMk ContinuousMap.continuous_const' ?_)
  convert ContinuousMap.continuous_const'.comp ((Trivial.homeomorphProd unitInterval
    (EuclideanSpace ℝ (Fin 0))).symm.continuous.comp (continuous_id.prodMk
      (continuous_const (y := (0 : EuclideanSpace ℝ (Fin 0))))))
    using 1
  funext x
  ext p
  · rfl
  · exact heq_of_eq (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

variable {X : Type*} [TopologicalSpace X] (n : ℕ) (V : X → Type*) [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) V)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Bundle.IsRankVectorBundle n V]

/-- The map `(f, α) ↦ f` is continuous for the natural topology on `Z_(X,ζ)(M)`. -/
theorem continuous_xStructure_toFun :
    Continuous fun s : XStructure n V I M => s.toFun :=
  continuous_def.2 fun U hU =>
    isOpen_induced_iff.2 ⟨Prod.fst ⁻¹' U, continuous_fst.isOpen_preimage U hU, rfl⟩

/-- `Z_(X,ζ)(∅)` is a point: an empty manifold (e.g. `ChartedSpace.empty`) carries exactly one
`(X, ζ)`-structure. -/
theorem nonempty_unique_xStructureFamily_of_isEmpty [IsEmpty M] :
    Nonempty (Unique (xStructureFamily n V I M).space) := by
  let f₀ : C(M, X) := ⟨fun m => isEmptyElim m, continuous_def.2 fun U _ => by
    convert isOpen_empty
    ext m
    exact isEmptyElim m⟩
  refine ⟨⟨⟨(⟨f₀, fun m => isEmptyElim m, ?_, ?_⟩ : XStructure n V I M)⟩, fun s => ?_⟩⟩
  rotate_left 2
  · obtain ⟨f, α, _, _⟩ := s
    obtain rfl : f = f₀ := ContinuousMap.ext fun m => isEmptyElim m
    obtain rfl : α = fun m => isEmptyElim m := funext fun m => isEmptyElim m
    rfl
  all_goals
    refine continuous_def.2 fun U _ => ?_
    convert isOpen_empty
    ext p
    exact isEmptyElim p.proj

end Manifold.FamilySanity

namespace TopCat.Correspondence.FamilySanity

/-- The identity correspondence `I ← I → I` of the unit interval: the diagonal span, the identity
of `I` in `Fam_1` (Remark 3.2.3 with `X = I`; Example 3.2.2 (b) with `C = X = Y = I`). -/
def intervalDiagonal : Correspondence (TopCat.of unitInterval) (TopCat.of unitInterval) :=
  Correspondence.id (TopCat.of unitInterval)

/-- The diagonal of `I` reparametrised by the reflection `σ` of the apex: `t ↦ (σ t, σ t)`. -/
def intervalSymmDiagonal : Correspondence (TopCat.of unitInterval) (TopCat.of unitInterval) :=
  ⟨TopCat.of unitInterval, ⟨fun t => (unitInterval.symm t, unitInterval.symm t), by fun_prop⟩⟩

/-- The graph of the reflection `σ : I → I`, `t ↦ (t, 1 - t)`: a correspondence `I → I` that is
not the identity (its target leg is not the source leg). -/
def intervalSymmGraph : Correspondence (TopCat.of unitInterval) (TopCat.of unitInterval) :=
  ⟨TopCat.of unitInterval, ⟨fun t => (t, unitInterval.symm t), by fun_prop⟩⟩

/-- The graph of `σ` is not the diagonal: at `0` its legs are `(0, 1)`. -/
theorem intervalSymmGraph_toProd_zero :
    intervalSymmGraph.toProd (0 : unitInterval) = ((0 : unitInterval), (1 : unitInterval)) := by
  change ((0 : unitInterval), unitInterval.symm 0) = (0, 1)
  rw [unitInterval.symm_zero]

/-- The composite `intervalSymmGraph ∘ intervalDiagonal` (Example 3.2.2 (c), the homotopy fibre
product) is nonempty: `(0, const 0, 0)` lies in it. -/
theorem comp_apex_nonempty_intervalDiagonal_intervalSymmGraph :
    Nonempty (intervalDiagonal.comp intervalSymmGraph).apex :=
  ⟨⟨((0 : unitInterval), ContinuousMap.const _ (0 : unitInterval), (0 : unitInterval)), rfl, rfl⟩⟩

/-- The reflection `σ` of the apex is an equivalence `intervalDiagonal ≃ intervalSymmDiagonal` of
correspondences `I → I` (Remark 3.2.3 / Variant 3.2.5, an `(n + 1)`-morphism of `Fam_n`): `σ` is a
homeomorphism, and the legs of `intervalSymmDiagonal` composed with `σ` are
`t ↦ (σ (σ t), σ (σ t)) = (t, t)`, the legs of `intervalDiagonal`. -/
def homotopyEquivIntervalDiagonal : HomotopyEquiv intervalDiagonal intervalSymmDiagonal where
  toHomotopyEquiv := unitInterval.symmHomeomorph.toHomotopyEquiv
  homotopic_toProd :=
    ⟨(ContinuousMap.Homotopy.refl intervalDiagonal.toProd).cast
      (ContinuousMap.ext fun t =>
        Prod.ext (unitInterval.symm_symm t).symm (unitInterval.symm_symm t).symm) rfl⟩

/-- The equivalence `homotopyEquivIntervalDiagonal` is the reflection, not the identity, of the
apex. -/
theorem homotopyEquivIntervalDiagonal_apply (t : unitInterval) :
    homotopyEquivIntervalDiagonal.toHomotopyEquiv t = unitInterval.symm t := rfl

end TopCat.Correspondence.FamilySanity

namespace SSet.FamilySanity

/-- The nerve of the arrow category `Bool` (`false ≤ true`): a quasicategory with two objects and
one non-identity morphism, the coefficient `C` of the families below. -/
def boolNerveQCat : QCat.{0} := ⟨nerve Bool, inferInstance⟩

/-- The object `(I, f)` of `Fam_1(nerve Bool)`: the unit interval with the local system constant
at the vertex `true`. -/
noncomputable def intervalBoolFamily : Family boolNerveQCat :=
  ⟨TopCat.of unitInterval, SSet.const (ComposableArrows.mk₀ true)⟩

/-- The unit interval as an object of `Fam_1 = Fam_1(*)` (Example 3.2.2 (a): objects of `Fam_1`
are topological spaces). -/
noncomputable def intervalFam : Fam.{0} :=
  ⟨TopCat.of unitInterval, SSet.const (ComposableArrows.mk₀ (Discrete.mk default))⟩

/-- The identity 1-morphism of `(I, f)` in `Fam_1(nerve Bool)`: the diagonal span `I ← I → I × I`
with the constant transformation at `true` (its restrictions to `0` and `1` are `f ∘ p₁` and
`f ∘ p₂`, both constant at `true`). -/
noncomputable def intervalBoolFamilyHom : intervalBoolFamily.Hom intervalBoolFamily where
  apex := TopCat.of unitInterval
  toProd := ⟨fun t => (t, t), by fun_prop⟩
  transformation := SSet.const (ComposableArrows.mk₀ true)
  transformation_zero := rfl
  transformation_one := rfl

/-- The 1-morphism `intervalBoolFamilyHom` lies over the diagonal of `I`. -/
theorem intervalBoolFamilyHom_toProd (t : unitInterval) :
    intervalBoolFamilyHom.toProd t = (t, t) := rfl

/-- The pointed family `(I, f, 0)`, an object of `Fam_1^*(nerve Bool)` (Variant 3.2.5). -/
noncomputable def intervalBoolPointedFamily : PointedFamily boolNerveQCat :=
  ⟨intervalBoolFamily, (0 : unitInterval)⟩

/-- The pointed 1-morphism `(I, f, 0) → (I, f, 0)`: the diagonal span pointed at `0`, which lies
over `(0, 0)` (Variant 3.2.5). -/
noncomputable def intervalBoolPointedFamilyHom :
    intervalBoolPointedFamily.Hom intervalBoolPointedFamily :=
  ⟨intervalBoolFamilyHom, (0 : unitInterval), rfl⟩

/-- `χ(I, f, 0) = f(0) = true`: the evaluation functor on the pointed family. -/
theorem intervalBoolPointedFamily_eval :
    intervalBoolPointedFamily.eval = ComposableArrows.mk₀ true := by
  simp only [PointedFamily.eval, intervalBoolPointedFamily, intervalBoolFamily, const_app,
    SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id, id_apply, TypeCat.hom_ofHom]
  rfl

/-- `Z_0 = *` (the nerve of the one-object discrete category) is trivially fibrant over
the point: the constant map is a lift against every monomorphism. -/
theorem trivialFibrations_toUnit_discretePoint :
    trivialFibrations (toUnit QCat.discretePoint.{0}.obj) := by
  intro A B i _
  refine ⟨fun sq => ⟨⟨⟨SSet.const (ComposableArrows.mk₀ (Discrete.mk PUnit.unit)), ?_,
    toUnit_unique _ _⟩⟩⟩⟩
  ext n σ
  exact ComposableArrows.ext (fun _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)

/-- Degenerate: the empty categorical chain complex, of length `0` (no fibrations at all). -/
def chainComplexZero : CategoricalChainComplex.{0} 0 where
  total := Fin.elim0
  base := Fin.elim0
  proj k := k.elim0
  isCocartesianFibration k := k.elim0
  base_zero h := absurd h (lt_irrefl 0)
  unit k := k.elim0
  fiberInclusion _ h := absurd h (Nat.not_lt_zero _)
  isFiber _ h := absurd h (Nat.not_lt_zero _)

/-- Degenerate: the one-point categorical chain complex of length `1`, `C_1 = Z_0 = *` with the
identity as coCartesian fibration (`isCocartesianFibration_id`) and `Z_0 → *` a trivial fibration.
Definition 3.3.6 at `n = 1` is a symmetric monoidal `(∞, 1)`-category with duals `C_1`; here it is
the trivial one. -/
noncomputable def pointChainComplexOne : CategoricalChainComplex.{0} 1 where
  total _ := QCat.discretePoint
  base _ := QCat.discretePoint
  proj _ := 𝟙 _
  isCocartesianFibration _ := isCocartesianFibration_id _
  base_zero _ := trivialFibrations_toUnit_discretePoint
  unit _ := ComposableArrows.mk₀ (Discrete.mk PUnit.unit)
  fiberInclusion _ h := absurd h (by omega)
  isFiber _ h := absurd h (by omega)

end SSet.FamilySanity

namespace SSet.FamilySanity.BGNerve

noncomputable section

section GroupNerve

variable {G : Type u} [Group G]

/-- The potential of a simplex of `BG`, the arrows out of the vertex `0`. -/
def pot {n : ℕ} (x : ComposableArrows (SingleObj G) n) (k : Fin (n + 1)) : G :=
  x.map (homOfLE (Fin.zero_le k))

/-- The arrow `k → l` of a simplex of `BG`, `p_l p_k⁻¹` (for any `k`, `l`). -/
def rel {n : ℕ} (x : ComposableArrows (SingleObj G) n) (k l : Fin (n + 1)) : G :=
  pot x l * (pot x k)⁻¹

theorem map_eq_pot {n : ℕ} (x : ComposableArrows (SingleObj G) n) {k l : Fin (n + 1)}
    (h : k ≤ l) : (x.map (homOfLE h) : G) = pot x l * (pot x k)⁻¹ := by
  have e : x.map (homOfLE (Fin.zero_le l)) =
      x.map (homOfLE (Fin.zero_le k)) ≫ x.map (homOfLE h) := by
    rw [← CategoryTheory.Functor.map_comp]; rfl
  change _ = x.map (homOfLE (Fin.zero_le l)) * _
  rw [e, SingleObj.comp_as_mul, pot, mul_inv_cancel_right]

theorem pot_zero {n : ℕ} (x : ComposableArrows (SingleObj G) n) : pot x 0 = 1 :=
  x.map_id 0

theorem ext_pot {n : ℕ} {x y : ComposableArrows (SingleObj G) n} (h : ∀ k, pot x k = pot y k) :
    x = y :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun k l f => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨⟨hkl⟩⟩ := f
    exact (map_eq_pot x hkl).trans ((congrArg₂ _ (h l) (congrArg _ (h k))).trans
      (map_eq_pot y hkl).symm)

theorem ext_rel {n : ℕ} {x y : ComposableArrows (SingleObj G) n}
    (h : ∀ k l, rel x k l = rel y k l) : x = y :=
  ext_pot fun k => by simpa [rel, pot_zero] using h 0 k

/-- The simplex of `BG` with vertex potentials `a`. -/
def mkPot {n : ℕ} (a : Fin (n + 1) → G) : ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {k l} _ := (a l * (a k)⁻¹ : G)
  map_id k := mul_inv_cancel (a k)
  map_comp {k l r} _ _ := by
    change a r * (a k)⁻¹ = a r * (a l)⁻¹ * (a l * (a k)⁻¹)
    rw [mul_assoc, inv_mul_cancel_left]

theorem rel_mkPot {n : ℕ} (a : Fin (n + 1) → G) (k l : Fin (n + 1)) :
    rel (mkPot a) k l = a l * (a k)⁻¹ := by
  change a l * (a 0)⁻¹ * (a k * (a 0)⁻¹)⁻¹ = _
  group

theorem rel_δ {n : ℕ} (x : (nerve (SingleObj G)) _⦋n + 1⦌) (j : Fin (n + 2))
    (k l : Fin (n + 1)) :
    rel ((nerve (SingleObj G)).δ j x) k l = rel x (j.succAbove k) (j.succAbove l) := by
  have hp (m : Fin (n + 1)) : pot ((nerve (SingleObj G)).δ j x) m =
      pot x (j.succAbove m) * (pot x (j.succAbove 0))⁻¹ :=
    map_eq_pot x ((Fin.strictMono_succAbove j).monotone (Fin.zero_le m))
  simp only [rel, hp]
  group

/-- Two faces `j < k` of a horn share the vertices outside `{j, k}`. -/
theorem exists_common {n : ℕ} {j k : Fin (n + 3)} (hjk : j < k) {u' u'' : Fin (n + 2)}
    (h : j.succAbove u' = k.succAbove u'') :
    ∃ a : Fin (n + 1), (k.pred (Fin.ne_zero_of_lt hjk)).succAbove a = u' ∧
      (j.castPred (Fin.ne_last_of_lt hjk)).succAbove a = u'' := by
  have hJK : j.castPred (Fin.ne_last_of_lt hjk) ≤ k.pred (Fin.ne_zero_of_lt hjk) := by
    rw [Fin.le_def]; simp only [Fin.coe_castPred, Fin.val_pred]
    have := Fin.lt_def.mp hjk; omega
  have key (a : Fin (n + 1)) := congrArg (fun f => f.toOrderHom a)
    (SimplexCategory.δ_comp_δ hJK)
  have hne : u' ≠ k.pred (Fin.ne_zero_of_lt hjk) := by
    rintro rfl
    rw [Fin.succAbove_pred_of_lt _ _ hjk] at h
    exact Fin.succAbove_ne k u'' h.symm
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
  refine ⟨a, ha, Fin.succAbove_right_injective (p := k) ?_⟩
  have := key a
  simp only [Fin.succ_pred, Fin.castSucc_castPred] at this
  change k.succAbove ((j.castPred _).succAbove a) = j.succAbove ((k.pred _).succAbove a)
    at this
  rw [this, ha, h]

variable {n : ℕ} {i : Fin (n + 3)} {x : ∀ j : Fin (n + 3), j ≠ i → (nerve (SingleObj G)) _⦋n + 1⦌}

/-- Compatible faces agree on the edges they share. -/
theorem rel_faces_eq
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve (SingleObj G)).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve (SingleObj G)).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk))
    {j k : Fin (n + 3)} (hj : j ≠ i) (hk : k ≠ i) {u' v' u'' v'' : Fin (n + 2)}
    (hu : j.succAbove u' = k.succAbove u'') (hv : j.succAbove v' = k.succAbove v'') :
    rel (x j hj) u' v' = rel (x k hk) u'' v'' := by
  have main : ∀ {j k : Fin (n + 3)} (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k)
      {u' v' u'' v'' : Fin (n + 2)}, j.succAbove u' = k.succAbove u'' →
      j.succAbove v' = k.succAbove v'' → rel (x j hj) u' v' = rel (x k hk) u'' v'' := by
    intro j k hj hk hjk u' v' u'' v'' hu hv
    obtain ⟨a, ha₁, ha₂⟩ := exists_common hjk hu
    obtain ⟨b, hb₁, hb₂⟩ := exists_common hjk hv
    have := congrArg (fun z => rel z a b) (hx j k hj hk hjk)
    simp only [rel_δ, ha₁, ha₂, hb₁, hb₂] at this
    exact this
  rcases lt_trichotomy j k with h | rfl | h
  · exact main hj hk h hu hv
  · rw [Fin.succAbove_right_injective hu, Fin.succAbove_right_injective hv]
  · exact (main hk hj h hu.symm hv.symm).symm

/-- In `Fin (n + 3)` any two elements miss a third. -/
theorem exists_ne_ne (a b : Fin (n + 3)) : ∃ j, j ≠ a ∧ j ≠ b := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

/-- The preimage of `u ≠ j` under `δ_j`. -/
def preIdx {j u : Fin (n + 3)} (h : u ≠ j) : Fin (n + 2) := (Fin.exists_succAbove_eq h).choose

theorem succAbove_pre {j u : Fin (n + 3)} (h : u ≠ j) : j.succAbove (preIdx h) = u :=
  (Fin.exists_succAbove_eq h).choose_spec

/-- A face `j ∉ {i, v}`. -/
def face (i v : Fin (n + 3)) : Fin (n + 3) := (exists_ne_ne i v).choose

theorem face_ne (i v : Fin (n + 3)) : face i v ≠ i ∧ face i v ≠ v :=
  (exists_ne_ne i v).choose_spec

/-- The potential of the filler, `v ↦ g_{i → v}`. -/
def fillPot (x : ∀ j : Fin (n + 3), j ≠ i → (nerve (SingleObj G)) _⦋n + 1⦌)
    (v : Fin (n + 3)) : G :=
  rel (x (face i v) (face_ne i v).1) (preIdx (face_ne i v).1.symm) (preIdx (face_ne i v).2.symm)

theorem horn_fill
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve (SingleObj G)).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve (SingleObj G)).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk))
    (j : Fin (n + 3)) (hj : j ≠ i) :
    (nerve (SingleObj G)).δ j (mkPot (fillPot x)) = x j hj := by
  apply ext_rel
  intro u' v'
  have e (w' : Fin (n + 2)) : fillPot x (j.succAbove w') = rel (x j hj) (preIdx hj.symm) w' :=
    rel_faces_eq hx _ hj ((succAbove_pre _).trans (succAbove_pre hj.symm).symm)
      ((succAbove_pre _).trans rfl)
  refine (rel_δ (n := n + 1) (mkPot (fillPot x)) j u' v').trans ?_
  rw [rel_mkPot, e, e]
  simp only [rel]
  group

/-- `BG = N(SingleObj G)` is a Kan complex for every group `G`. -/
theorem kanComplex_nerve_singleObj (G : Type u) [Group G] : KanComplex (nerve (SingleObj G)) := by
  rw [KanComplex.iff]
  intro n i f hf
  rcases n with _ | n
  · refine ⟨yonedaEquiv.symm (mkPot fun _ => (1 : G)), fun j hj => ?_⟩
    apply SSet.yonedaEquiv.injective
    apply ext_pot
    intro k
    have hk : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst hk
    exact (pot_zero _).trans (pot_zero _).symm
  · refine ⟨yonedaEquiv.symm (mkPot (fillPot (i := i) fun j hj => yonedaEquiv (f j hj))),
      fun j hj => ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp]
    erw [Equiv.apply_symm_apply]
    refine horn_fill (fun j k hj hk hjk => ?_) j hj
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg _ (hf j k hj hk hjk)

end GroupNerve

end

end SSet.FamilySanity.BGNerve

namespace SSet.FamilySanity

open BGNerve

/-- Any two simplices of `* = N(Discrete PUnit)` agree. -/
theorem discretePoint_simplex_eq {n : SimplexCategoryᵒᵖ} (a b : QCat.discretePoint.{u}.obj.obj n) :
    a = b :=
  ComposableArrows.ext (fun _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)

/-- Any two maps to `*` agree. -/
theorem hom_discretePoint_ext {X : SSet.{u}} (f g : X ⟶ QCat.discretePoint.{u}.obj) : f = g := by
  ext n σ
  exact discretePoint_simplex_eq _ _

/-- Over `*`, every horn of a Kan complex lying over a simplex of `*` has a lift. -/
theorem hasLift_horn_discretePoint {X : SSet.{u}} [KanComplex X]
    (p : X ⟶ QCat.discretePoint.{u}.obj) {n : ℕ} {i : Fin (n + 2)}
    {σ : (Λ[n + 1, i] : SSet.{u}) ⟶ X} {τ : Δ[n + 1] ⟶ QCat.discretePoint.{u}.obj}
    (sq : CommSq σ Λ[n + 1, i].ι p τ) : sq.HasLift := by
  obtain ⟨l, hl⟩ := KanComplex.hornFilling σ
  exact ⟨⟨⟨l, hl.symm, hom_discretePoint_ext _ _⟩⟩⟩

/-- Over `*`, every edge of a Kan complex is coCartesian (HTT 2.4.1.5: over the point the
coCartesian edges are the equivalences, and in an ∞-groupoid every edge is one).
Catalogue: qt-def-cocartesian-morphism. -/
theorem isCocartesianEdge_of_kanComplex {X : SSet.{u}} [KanComplex X]
    (p : X ⟶ QCat.discretePoint.{u}.obj) (e : X _⦋1⦌) : IsCocartesianEdge p e :=
  fun n _ _ _ sq => hasLift_horn_discretePoint (n := n + 1) p sq

/-- A Kan complex over `*` is a coCartesian fibration: an inner fibration (it fills every horn),
with the degenerate edge at `x` a coCartesian lift of the edge of `*` at its image.
Catalogue: qt-def-cocartesian-fibration. -/
theorem isCocartesianFibration_of_kanComplex {X : SSet.{u}} [KanComplex X]
    (p : X ⟶ QCat.discretePoint.{u}.obj) : IsCocartesianFibration p :=
  ⟨fun _ _ _ h => by
    obtain ⟨_, _, _⟩ := h
    exact ⟨fun sq => hasLift_horn_discretePoint p sq⟩,
    fun x _ _ => ⟨X.σ 0 x, SSet.δ_comp_σ_succ_apply 0 x, discretePoint_simplex_eq _ _,
      isCocartesianEdge_of_kanComplex p _⟩⟩

/-- `BC₂ = N(SingleObj C₂)`, the classifying ∞-groupoid of the cyclic group of order two, as a
quasicategory (it is a Kan complex). -/
noncomputable def bc2QCat : QCat.{0} :=
  ⟨nerve (SingleObj (Multiplicative (ZMod 2))),
    haveI := kanComplex_nerve_singleObj (Multiplicative (ZMod 2))
    inferInstance⟩

/-- A non-degenerate categorical chain complex of length `1`: the coCartesian fibration
`C_1 = BC₂ → Z_0 = *` (Definition 3.3.6 at `n = 1`). `C_1` has one object with a non-identity
automorphism (`π₁ = C₂`), so it is not equivalent to the point, and the fibration is not an
identity; `Z_0 = *` is trivially fibrant over the point.
Catalogue: qt-def-categorical-chain-complex. -/
noncomputable def bc2ChainComplexOne : CategoricalChainComplex.{0} 1 where
  total _ := bc2QCat
  base _ := QCat.discretePoint
  proj _ := SSet.const (ComposableArrows.mk₀ (Discrete.mk PUnit.unit))
  isCocartesianFibration _ :=
    haveI := kanComplex_nerve_singleObj (Multiplicative (ZMod 2))
    isCocartesianFibration_of_kanComplex (X := nerve (SingleObj (Multiplicative (ZMod 2)))) _
  base_zero _ := trivialFibrations_toUnit_discretePoint
  unit _ := ComposableArrows.mk₀ (Discrete.mk PUnit.unit)
  fiberInclusion _ h := absurd h (by omega)
  isFiber _ h := absurd h (by omega)

/-- The total space `C_1 = BC₂` of `bc2ChainComplexOne` has two different edges: the identity
and the generator of `C₂` (so it is not the point). -/
theorem bc2ChainComplexOne_exists_edge_ne :
    ∃ e e' : (bc2ChainComplexOne.total 0).obj _⦋1⦌, e ≠ e' := by
  refine ⟨mkPot (fun _ => (1 : Multiplicative (ZMod 2))),
    mkPot ![1, Multiplicative.ofAdd (1 : ZMod 2)], fun h => ?_⟩
  have h' := congrArg (fun x => rel x 0 1) h
  simp only [rel_mkPot, Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, mul_one] at h'
  exact absurd h' (by decide)

/-- Agreement of `SSet.IsCocartesianEdge` with the source definition (Lurie, Definition 3.3.3): over
the identity functor every morphism is coCartesian, i.e. the set of `𝟙 X`-coCartesian edges is
all of `X _⦋1⦌`. Catalogue: qt-def-cocartesian-morphism. -/
theorem isCocartesianEdge_agreement (X : SSet.{u}) :
    {e : X _⦋1⦌ | IsCocartesianEdge (𝟙 X) e} = Set.univ :=
  Set.eq_univ_of_forall isCocartesianEdge_id

/-- `χ` is constant on every object of `Fam_n = Fam_n(*)`: `*` has a single object, so the local
system of a space takes one value at all of its points (over a category with two objects, a
family on the discrete space `Bool` could take both).
Catalogue: qt-not-fam-n-fam-n. -/
theorem Fam.eval_eq (A : Fam.{u}) (x y : A.space) :
    PointedFamily.eval ⟨A, x⟩ = PointedFamily.eval ⟨A, y⟩ :=
  ComposableArrows.ext (fun _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)

end SSet.FamilySanity

namespace TopCat.Correspondence.FamilySanity

/-- The reflection `σ` of `I` as an equivalence `intervalDiagonal ≃ intervalSymmDiagonal` of
correspondences `I → I` (`homotopyEquivIntervalDiagonal` under a shorter name): it is not the
identity of the apex, and it relates two different correspondences (legs `t ↦ (t, t)` and
`t ↦ (σ t, σ t)`).
Catalogue: qt-con-symmetric-monoidal-structure-on-fam-n-c-and-self-duality-in. -/
def intervalSymmEquiv : HomotopyEquiv intervalDiagonal intervalSymmDiagonal :=
  homotopyEquivIntervalDiagonal

end TopCat.Correspondence.FamilySanity

namespace TopCat.Correspondence.FamilySanity

section CompositionLaws

open unitInterval

variable {X Y W V : TopCat.{u}}

/-- Reparametrisation of paths: for a continuous `φ : I × I → I`, the map
`(s, γ) ↦ γ ∘ φ(s, ·)` from `I × C(I, Y)` to `C(I, Y)` is continuous. -/
theorem continuous_reparam {Y : Type*} [TopologicalSpace Y]
    (φ : C(unitInterval × unitInterval, unitInterval)) :
    Continuous fun p : unitInterval × C(unitInterval, Y) =>
      (p.2.comp (φ.comp ((ContinuousMap.const _ p.1).prodMk (ContinuousMap.id _))) :
        C(unitInterval, Y)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : (unitInterval × C(unitInterval, Y)) × unitInterval =>
    q.1.2 (φ (q.1.1, q.2))
  fun_prop

/-- The product `(s, u) ↦ s u` on the unit interval. -/
def mulMap : C(unitInterval × unitInterval, unitInterval) :=
  ⟨fun p => p.1 * p.2, by fun_prop⟩

/-- The map `(s, u) ↦ 1 - s (1 - u)` on the unit interval. -/
def symmMulMap : C(unitInterval × unitInterval, unitInterval) :=
  ⟨fun p => σ (p.1 * σ p.2), by fun_prop⟩

/-- The path `u ↦ γ (s u)`: the part of `γ` from `γ 0` to `γ s`. -/
def initial (γ : C(unitInterval, Y)) (s : unitInterval) : C(unitInterval, Y) :=
  γ.comp (mulMap.comp ((ContinuousMap.const _ s).prodMk (ContinuousMap.id _)))

theorem initial_apply (γ : C(unitInterval, Y)) (s u : unitInterval) :
    initial γ s u = γ (s * u) := rfl

theorem continuous_initial :
    Continuous fun p : unitInterval × C(unitInterval, Y) => initial p.2 p.1 :=
  continuous_reparam mulMap

/-- The path `u ↦ γ (1 - s (1 - u))`: the part of `γ` from `γ (1 - s)` to `γ 1`. -/
def final (γ : C(unitInterval, Y)) (s : unitInterval) : C(unitInterval, Y) :=
  γ.comp (symmMulMap.comp ((ContinuousMap.const _ s).prodMk (ContinuousMap.id _)))

theorem final_apply (γ : C(unitInterval, Y)) (s u : unitInterval) :
    final γ s u = γ (σ (s * σ u)) := rfl

theorem continuous_final :
    Continuous fun p : unitInterval × C(unitInterval, Y) => final p.2 p.1 :=
  continuous_reparam symmMulMap

/-- The graph of a continuous map `f : X → Y` as a correspondence from `X` to `Y`: the span
`X ← X → Y` with legs the identity and `f`. -/
def graph (f : C(X, Y)) : Correspondence X Y :=
  ⟨X, ⟨fun x => (x, f x), by fun_prop⟩⟩

/-- Composing `Z : X → Y` with the graph of `g : Y → W` is, up to equivalence, pushing the
target leg of `Z` forward along `g`.  The apex of the composite is the space of triples
`(z, γ, y)` with `γ` a path in `Y` from the image of `z` to `y`; it contracts onto the triples
with constant path by shortening `γ`. -/
def compGraphEquiv (Z : Correspondence X Y) (g : C(Y, W)) :
    HomotopyEquiv (Z.comp (graph g)) (Z.map (ContinuousMap.id X) g) where
  toHomotopyEquiv :=
    { toFun := ⟨fun t => t.1.1, by fun_prop⟩
      invFun := (⟨fun z => ⟨(z, ContinuousMap.const _ (Z.toProd z).2, (Z.toProd z).2), rfl, rfl⟩,
        by
          refine Continuous.subtype_mk ?_ _
          have h : Continuous fun y : Y => ContinuousMap.const unitInterval y :=
            ContinuousMap.continuous_const'
          fun_prop⟩ : C(Z.apex, (Z.comp (graph g)).apex))
      left_inv := ⟨
        { toFun := fun p => ⟨(p.2.1.1, initial p.2.1.2.1 p.1, p.2.1.2.1 p.1), by
            refine ⟨?_, ?_⟩
            · change initial p.2.1.2.1 p.1 0 = _
              rw [initial_apply, mul_zero]
              exact p.2.2.1
            · change initial p.2.1.2.1 p.1 1 = p.2.1.2.1 p.1
              rw [initial_apply, mul_one]⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have hγ : Continuous fun p : unitInterval × (Z.comp (graph g)).apex =>
                p.2.1.2.1 := by fun_prop
            have hz : Continuous fun p : unitInterval × (Z.comp (graph g)).apex =>
                p.2.1.1 := by fun_prop
            exact hz.prodMk ((continuous_initial.comp (continuous_fst.prodMk hγ)).prodMk
              (continuous_eval.comp (hγ.prodMk continuous_fst)))
          map_zero_left := fun t => by
            refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
            · refine ContinuousMap.ext fun u => ?_
              change initial t.1.2.1 0 u = (Z.toProd t.1.1).2
              rw [initial_apply, zero_mul]
              exact t.2.1
            · exact t.2.1
          map_one_left := fun t => by
            refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
            · refine ContinuousMap.ext fun u => ?_
              change initial t.1.2.1 1 u = t.1.2.1 u
              rw [initial_apply, one_mul]
            · exact t.2.2 }⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }
  homotopic_toProd := ⟨
    { toFun := fun p => ((Z.toProd p.2.1.1).1, g (p.2.1.2.1 p.1))
      continuous_toFun := by
        have hγ : Continuous fun p : unitInterval × (Z.comp (graph g)).apex =>
            p.2.1.2.1 := by fun_prop
        exact Continuous.prodMk (by fun_prop)
          (g.continuous.comp (continuous_eval.comp (hγ.prodMk continuous_fst)))
      map_zero_left := fun t => Prod.ext rfl (congrArg g t.2.1)
      map_one_left := fun t => Prod.ext rfl (congrArg g t.2.2) }⟩

/-- The composite of the identity correspondence of `X` with `Z : X → Y` is equivalent to `Z`.
The apex of the composite is the space of triples `(x, γ, z)` with `γ` a path in `X` from `x`
to the image of `z`; it contracts onto the triples with constant path by shortening `γ` from
its starting point. -/
def idCompEquiv (Z : Correspondence X Y) : HomotopyEquiv ((Correspondence.id X).comp Z) Z where
  toHomotopyEquiv :=
    { toFun := ⟨fun t => t.1.2.2, by fun_prop⟩
      invFun := ⟨fun z => ⟨((Z.toProd z).1, ContinuousMap.const _ (Z.toProd z).1, z), rfl, rfl⟩,
        by
          refine Continuous.subtype_mk ?_ _
          have h : Continuous fun x : X => ContinuousMap.const unitInterval x :=
            ContinuousMap.continuous_const'
          fun_prop⟩
      left_inv := ⟨
        { toFun := fun p => ⟨(p.2.1.2.1 (σ p.1), final p.2.1.2.1 p.1, p.2.1.2.2), by
            refine ⟨?_, ?_⟩
            · change final p.2.1.2.1 p.1 0 = p.2.1.2.1 (σ p.1)
              rw [final_apply, symm_zero, mul_one]
            · change final p.2.1.2.1 p.1 1 = _
              rw [final_apply, symm_one, mul_zero, symm_zero]
              exact p.2.2.2⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have hγ : Continuous fun p : unitInterval × ((Correspondence.id X).comp Z).apex =>
                p.2.1.2.1 := by fun_prop
            have hz : Continuous fun p : unitInterval × ((Correspondence.id X).comp Z).apex =>
                p.2.1.2.2 := by fun_prop
            exact (continuous_eval.comp (hγ.prodMk (continuous_symm.comp continuous_fst))).prodMk
              ((continuous_final.comp (continuous_fst.prodMk hγ)).prodMk hz)
          map_zero_left := fun t => by
            refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
            · change t.1.2.1 (σ 0) = (Z.toProd t.1.2.2).1
              rw [symm_zero]
              exact t.2.2
            · refine ContinuousMap.ext fun u => ?_
              change final t.1.2.1 0 u = (Z.toProd t.1.2.2).1
              rw [final_apply, zero_mul, symm_zero]
              exact t.2.2
          map_one_left := fun t => by
            refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
            · change t.1.2.1 (σ 1) = t.1.1
              rw [symm_one]
              exact t.2.1
            · refine ContinuousMap.ext fun u => ?_
              change final t.1.2.1 1 u = t.1.2.1 u
              rw [final_apply, one_mul, symm_symm] }⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }
  homotopic_toProd := ⟨
    { toFun := fun p => (p.2.1.2.1 (σ p.1), (Z.toProd p.2.1.2.2).2)
      continuous_toFun := by
        have hγ : Continuous fun p : unitInterval × ((Correspondence.id X).comp Z).apex =>
            p.2.1.2.1 := by fun_prop
        exact (continuous_eval.comp (hγ.prodMk (continuous_symm.comp continuous_fst))).prodMk
          (by fun_prop)
      map_zero_left := fun t => by
        refine Prod.ext ?_ rfl
        change t.1.2.1 (σ 0) = (Z.toProd t.1.2.2).1
        rw [symm_zero]
        exact t.2.2
      map_one_left := fun t => by
        refine Prod.ext ?_ rfl
        change t.1.2.1 (σ 1) = t.1.1
        rw [symm_one]
        exact t.2.1 }⟩

/-- Both composites of `Z : X → Y`, `Z' : Y → W` and `Z'' : W → V` have as apex the space of
quintuples `(z, γ, z', γ', z'')` with `γ` a path in `Y` from the image of `z` to the image of
`z'` and `γ'` a path in `W` from the image of `z'` to the image of `z''`: rebracketing is a
homeomorphism of the two apexes. -/
def compAssocHomeomorph (Z : Correspondence X Y) (Z' : Correspondence Y W)
    (Z'' : Correspondence W V) :
    ((Z.comp Z').comp Z'').apex ≃ₜ (Z.comp (Z'.comp Z'')).apex where
  toFun t := ⟨(t.1.1.1.1, t.1.1.1.2.1, ⟨(t.1.1.1.2.2, t.1.2.1, t.1.2.2), t.2.1, t.2.2⟩),
    t.1.1.2.1, t.1.1.2.2⟩
  invFun t := ⟨(⟨(t.1.1, t.1.2.1, t.1.2.2.1.1), t.2.1, t.2.2⟩, t.1.2.2.1.2.1, t.1.2.2.1.2.2),
    t.1.2.2.2.1, t.1.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_)
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ (by fun_prop)
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The inverse of an equivalence of correspondences. -/
def symmEquiv {Z Z' : Correspondence X Y} (e : HomotopyEquiv Z Z') : HomotopyEquiv Z' Z where
  toHomotopyEquiv := e.toHomotopyEquiv.symm
  homotopic_toProd :=
    ((e.homotopic_toProd.symm.comp (.refl e.toHomotopyEquiv.invFun)).trans
      (ContinuousMap.Homotopic.comp (.refl Z'.toProd) e.toHomotopyEquiv.right_inv))

/-- The composite of two equivalences of correspondences. -/
def transEquiv {Z Z' Z'' : Correspondence X Y} (e : HomotopyEquiv Z Z')
    (e' : HomotopyEquiv Z' Z'') : HomotopyEquiv Z Z'' where
  toHomotopyEquiv := e.toHomotopyEquiv.trans e'.toHomotopyEquiv
  homotopic_toProd :=
    (e'.homotopic_toProd.comp (.refl e.toHomotopyEquiv.toFun)).trans e.homotopic_toProd

/-- Equivalence of correspondences is symmetric. -/
theorem homotopyEquiv_symm {Z Z' : Correspondence X Y} (h : Nonempty (HomotopyEquiv Z Z')) :
    Nonempty (HomotopyEquiv Z' Z) :=
  h.map symmEquiv

/-- Equivalence of correspondences is transitive. -/
theorem homotopyEquiv_trans {Z Z' Z'' : Correspondence X Y} (h : Nonempty (HomotopyEquiv Z Z'))
    (h' : Nonempty (HomotopyEquiv Z' Z'')) : Nonempty (HomotopyEquiv Z Z'') :=
  h.elim fun e => h'.map (transEquiv e)

/-- Right unit law: the composite of `Z : X → Y` with the identity correspondence of `Y` is
equivalent to `Z`, by the projection `(z, γ, y) ↦ z` of the apex. -/
theorem comp_id_equiv (Z : Correspondence X Y) :
    ∃ e : HomotopyEquiv (Z.comp (Correspondence.id Y)) Z, ∀ t, e.toHomotopyEquiv t = t.1.1 :=
  ⟨compGraphEquiv Z (ContinuousMap.id Y), fun _ => rfl⟩

/-- Left unit law: the composite of the identity correspondence of `X` with `Z : X → Y` is
equivalent to `Z`, by the projection `(x, γ, z) ↦ z` of the apex. -/
theorem id_comp_equiv (Z : Correspondence X Y) :
    ∃ e : HomotopyEquiv ((Correspondence.id X).comp Z) Z, ∀ t, e.toHomotopyEquiv t = t.1.2.2 :=
  ⟨idCompEquiv Z, fun _ => rfl⟩

/-- Associativity: the two composites of three correspondences are equivalent, by the
rebracketing `((z, γ, z'), γ', z'') ↦ (z, γ, (z', γ', z''))` of the apexes, which is a
homeomorphism and commutes with the maps to `X × V`. -/
theorem comp_assoc_equiv (Z : Correspondence X Y) (Z' : Correspondence Y W)
    (Z'' : Correspondence W V) :
    ∃ e : HomotopyEquiv ((Z.comp Z').comp Z'') (Z.comp (Z'.comp Z'')),
      (∀ t, (e.toHomotopyEquiv t).1.1 = t.1.1.1.1 ∧ (e.toHomotopyEquiv t).1.2.2.1.2.2 = t.1.2.2) ∧
      ∀ t, (Z.comp (Z'.comp Z'')).toProd (e.toHomotopyEquiv t) = ((Z.comp Z').comp Z'').toProd t :=
  ⟨⟨(compAssocHomeomorph Z Z' Z'').toHomotopyEquiv, ⟨ContinuousMap.Homotopy.refl _⟩⟩,
    fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

/-- Composition with a graph is a pushforward: `Z.comp (graph g)` is equivalent to `Z` with its
target leg composed with `g`. -/
theorem comp_graph (Z : Correspondence X Y) (g : C(Y, W)) :
    Nonempty (HomotopyEquiv (Z.comp (graph g)) (Z.map (ContinuousMap.id X) g)) :=
  ⟨compGraphEquiv Z g⟩

/-- Graphs compose as maps do: the composite of the graphs of `f : X → Y` and `g : Y → W` is
equivalent to the graph of `g ∘ f`.  So `f ↦ graph f` carries the composition of continuous
maps to the composition of correspondences, up to equivalence. -/
theorem graph_comp_graph (f : C(X, Y)) (g : C(Y, W)) :
    Nonempty (HomotopyEquiv ((graph f).comp (graph g)) (graph (g.comp f))) :=
  ⟨compGraphEquiv (graph f) g⟩

/-- The identity correspondence is the graph of the identity map. -/
theorem graph_id (X : TopCat.{u}) : graph (ContinuousMap.id X) = Correspondence.id X := rfl

/-- The source's example, the identity correspondence `I ← I → I` of the unit interval: composed
with itself it is equivalent to itself. -/
theorem intervalDiagonal_comp_self :
    Nonempty (HomotopyEquiv (intervalDiagonal.comp intervalDiagonal) intervalDiagonal) :=
  ⟨compGraphEquiv intervalDiagonal (ContinuousMap.id _)⟩

/-- The graph of the reflection `σ` of the interval composed with itself is equivalent to the
identity correspondence of the interval, as `σ ∘ σ` is the identity. -/
theorem intervalSymmGraph_comp_self :
    Nonempty (HomotopyEquiv (intervalSymmGraph.comp intervalSymmGraph) intervalDiagonal) := by
  have h := graph_comp_graph (X := TopCat.of unitInterval) (Y := TopCat.of unitInterval)
    (W := TopCat.of unitInterval) ⟨unitInterval.symm, unitInterval.continuous_symm⟩
    ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  have e : graph (X := TopCat.of unitInterval) (Y := TopCat.of unitInterval)
      ((⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(unitInterval, unitInterval)).comp
        ⟨unitInterval.symm, unitInterval.continuous_symm⟩) = intervalDiagonal := by
    change (⟨_, _⟩ : Correspondence _ _) = ⟨_, _⟩
    congr 1
    ext t
    · rfl
    · exact congrArg Subtype.val (unitInterval.symm_symm t)
  rw [e] at h
  exact h

end CompositionLaws

end TopCat.Correspondence.FamilySanity

namespace SSet.FamilySanity

/-- The coCartesian fibrations of this file are those of `InfinityCat.IsCoCartesianFibration`. -/
theorem isCocartesianFibration_iff_isCoCartesianFibration {C D : SSet.{u}} (p : C ⟶ D) :
    IsCocartesianFibration p ↔ InfinityCat.IsCoCartesianFibration p := by
  have key : ∀ e, IsCocartesianEdge p e ↔ InfinityCat.IsCoCartesianEdge p e := fun e =>
    ⟨fun h n σ τ hw he => by
      obtain ⟨l⟩ := (h n σ τ he ⟨hw⟩).exists_lift
      exact ⟨l.l, l.fac_left, l.fac_right⟩,
    fun h n σ τ he sq => by
      obtain ⟨l, hl, hr⟩ := h n σ τ sq.w he
      exact ⟨⟨⟨l, hl, hr⟩⟩⟩⟩
  refine and_congr (innerFibration_iff p).symm ?_
  simp only [key]

/-- The vertex `0` of `Δ[1]` is no coCartesian fibration `Δ[0] ⟶ Δ[1]`: the edge `0 → 1` has no
lift, as the only edge of `Δ[0]` is degenerate. -/
theorem not_isCocartesianFibration_vertexZero :
    ¬ IsCocartesianFibration (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rintro ⟨-, h⟩
  obtain ⟨f, -, hf, -⟩ := h (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) (by decide)
  rw [show f = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) from
    stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _] at hf
  exact absurd (congrArg (fun (k : (Δ[1] : SSet.{u}) _⦋1⦌) => k 1) hf) (by decide)

/-- The nerve of the ordered set `ℕ` over the point is a coCartesian fibration, although its edge
`0 → 1` is no coCartesian edge: it is no left fibration. -/
theorem isCocartesianFibration_natToPoint (hf : Monotone fun _ : ℕ => PUnit.unit.{1}) :
    IsCocartesianFibration (nerveMap hf.functor) ∧
      ¬ InfinityCat.IsCoCartesianEdge (nerveMap hf.functor)
        (ComposableArrows.mk₁ (homOfLE (Nat.zero_le 1))) := by
  refine ⟨(isCocartesianFibration_iff_isCoCartesianFibration _).2
    ⟨InfinityCat.innerFibration_nerveMap _, fun x g _ => ?_⟩, ?_⟩
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    refine ⟨ComposableArrows.mk₁ (homOfLE (le_refl a)), ComposableArrows.ext₀ rfl,
      ComposableArrows.ext₁ (Subsingleton.elim (α := PUnit) _ _)
        (Subsingleton.elim (α := PUnit) _ _) (Subsingleton.elim _ _), ?_⟩
    rw [InfinityCat.isCoCartesianEdge_nerveMap_mk₁_iff]
    exact fun {_} g' _ _ => ⟨g', ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  · rw [InfinityCat.isCoCartesianEdge_nerveMap_mk₁_iff]
    intro H
    obtain ⟨h, -, -⟩ := H (homOfLE (le_refl 0)) (𝟙 _) (Subsingleton.elim _ _)
    exact absurd (leOfHom h) (by decide)

/-- The composite of two coCartesian fibrations is one. -/
theorem isCocartesianFibration_comp {A B C : SSet.{u}} {p : A ⟶ B} {q : B ⟶ C}
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q) :
    IsCocartesianFibration (p ≫ q) :=
  (isCocartesianFibration_iff_isCoCartesianFibration _).2
    (InfinityCat.CoCartesianSanity.isCoCartesianFibration_comp
      ((isCocartesianFibration_iff_isCoCartesianFibration _).1 hp)
      ((isCocartesianFibration_iff_isCoCartesianFibration _).1 hq))

/-- A base change of a coCartesian fibration is one. -/
theorem isCocartesianFibration_of_isPullback {A A' B B' : SSet.{u}} {g' : A' ⟶ A} {q : A' ⟶ B'}
    {p : A ⟶ B} {g : B' ⟶ B} (sq : IsPullback g' q p g) (hp : IsCocartesianFibration p) :
    IsCocartesianFibration q :=
  (isCocartesianFibration_iff_isCoCartesianFibration _).2
    (InfinityCat.CoCartesianSanity.isCoCartesianFibration_of_isPullback sq
      ((isCocartesianFibration_iff_isCoCartesianFibration _).1 hp))

/-- The nerve of a category of elements over the nerve of any category is a coCartesian
fibration. -/
theorem isCocartesianFibration_elements {B : Type u} [Category.{u} B] (F : B ⥤ Type u) :
    IsCocartesianFibration (nerveMap (CategoryOfElements.π F)) :=
  (isCocartesianFibration_iff_isCoCartesianFibration _).2
    (InfinityCat.CoCartesianSanity.isCoCartesianFibration_nerveMap_elements F)

/-- For a monotone map of ordered sets, `IsCocartesianFibration` of the nerves says that every `b`
above `f x` has a least element above `x` among those lying over something above `b`, lying over
`b` itself. -/
theorem isCocartesianFibration_monotone_iff {P Q : Type} [Preorder P] [Preorder Q] (f : Q → P)
    (hf : Monotone f) :
    IsCocartesianFibration (nerveMap hf.functor) ↔
      ∀ x b, f x ≤ b → ∃ y, x ≤ y ∧ f y = b ∧ ∀ z, x ≤ z → b ≤ f z → y ≤ z := by
  rw [isCocartesianFibration_iff_isCoCartesianFibration]
  exact InfinityCat.CoCartesianSanity.isCoCartesianFibration_nerveMap_monotone_iff f hf

/-- The square of subsets of a two-element set over `Fin 3`, sending `∅`, `{0}`, `{1}` and
`{0, 1}` to `0`, `1`, `2`, `2`. -/
def squareDegree (p : Finset (Fin 2)) : Fin 3 :=
  if 1 ∈ p then 2 else if 0 ∈ p then 1 else 0

/-- Lifts that are least within their fibre only do not make a coCartesian fibration: over each
`b` above the degree of a corner `x` some corner above `x` is least among those of degree `b`,
yet the map of nerves is no coCartesian fibration. -/
theorem not_isCocartesianFibration_squareDegree (hf : Monotone squareDegree) :
    (∀ x b, squareDegree x ≤ b → ∃ y, x ≤ y ∧ squareDegree y = b ∧
        ∀ z, x ≤ z → squareDegree z = b → y ≤ z) ∧
      ¬ IsCocartesianFibration (nerveMap hf.functor) := by
  refine ⟨by decide, fun h => ?_⟩
  have h' := (isCocartesianFibration_monotone_iff _ hf).1 h
  obtain ⟨y, -, hy, hle⟩ := h' ∅ 1 (by decide)
  obtain rfl : y = {0} := by clear hle; revert hy; revert y; decide
  exact absurd (hle {1} (by decide) (by decide)) (by decide)

/-- A map of a simplicial set that is no quasicategory to the point is no coCartesian fibration,
although every edge of the point lifts to a degenerate edge: inner horns must be filled. -/
theorem not_isCocartesianFibration_hornToPoint
    (p : (Λ[2, 1] : SSet.{u}) ⟶ QCat.discretePoint.{u}.obj) : ¬ IsCocartesianFibration p := by
  rintro ⟨hp, -⟩
  have hT : Limits.IsTerminal QCat.discretePoint.{u}.obj :=
    .ofUniqueHom (fun Z => SSet.const (ComposableArrows.mk₀ (Discrete.mk PUnit.unit)))
      fun Z f => hom_discretePoint_ext f _
  exact CocartesianFibrationRegime.not_quasicategory_horn
    ((quasicategory_iff_of_isTerminal p hT).2 ⟨hp⟩)

end SSet.FamilySanity
