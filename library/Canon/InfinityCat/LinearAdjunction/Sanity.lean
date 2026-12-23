import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.LinearAdjunction
import Canon.InfinityCat.RelativeLeftAdjoint
import Canon.Lemmas.InfinityCat.CochainTwist
import Canon.Lemmas.InfinityCat.DoubledPoint
import Canon.Lemmas.InfinityCat.LinearAdjoint.ColimitMate
import Canon.Lemmas.InfinityCat.LinearAdjoint.ComparisonExistence
import Canon.Lemmas.InfinityCat.LinearAdjoint.RelativeOfMates
import Canon.Lemmas.InfinityCat.LinearFunctorEdges
import Canon.Lemmas.InfinityCat.LinearPrecomposition
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.OrderedActionAdjunction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.UnitOverBase
import Canon.Lemmas.InfinityCat.SelfActionNat
import Canon.Lemmas.InfinityCat.SignAutomorphism
import Canon.Lemmas.InfinityCat.OrderedAction

/-!
# Tests for adjoints of linear functors

An adjunction of linear functors is one relative to the monoidal infinity-category between functors
that are both linear, and its unit and counit are edges of the infinity-categories of linear
functors.  The adjoint of a linear functor underlies one of these if its comparison maps are
invertible.

An ordered monoid acting monotonically on partial orders gives tensored infinity-categories;
linear functors come from equivariant monotone maps and adjoints are Galois connections.  The
action spans compute the action, the comparison maps are the inequalities `a • h n ≤ h (a • n)`
and `l (a • n) ≤ a • l n`, and a Galois connection of equivariant maps is a linear adjunction.
The natural numbers acting on themselves by multiplication, with doubling and halving, give
comparison maps that are not invertible, and an adjunction relative to the monoid whose right
adjoint is not linear.

Two isomorphic objects with the trivial action show that the witnesses of the triangle
equalities compose the unit with the counit: there the functors of an adjunction are not equal
to their triple composites.

One object with the natural numbers as endomorphisms, acting on itself, shows that the
comparison maps are determined by the unit and the counit and not only by their ends: of the
parallel arrows, the comparison map of the identity adjunction is the identity alone, and so it is
for every transformation of the identity functor in place of its unit or counit.  As the object
that acts has endomorphisms, the map that the unit or counit induces between the sources of the
action spans must lie over its identity.

The monoidal infinity-category acting on itself, with the sign as an automorphism of its
identity, shows that the unit must lie over the monoidal infinity-category.  One-cochains over
two-cocycles show that the triangle equalities must be witnessed over the base, too.  Only the
counit is at stake there: between linear functors, a unit over the base always belongs to an
adjunction of linear functors.
-/

namespace InfinityCat.LinearAdjunctionSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite MonoidBar
  ActionBar

universe u

/-! ### Adjunctions relative to the monoidal infinity-category -/

section Relative

open SSet.Truncated (HomotopyCategory)
open HomotopyAction SegalAction

variable {A : SSet.{u}} {M N : SSet.QCat.{u}} {p : A ⟶ NDelta.{u} 1} {r : M.obj ⟶ A}
  {r' : N.obj ⟶ A} {F : M ⟶ N} {G : N ⟶ M}

/-- If both functors are linear and the unit of an adjunction lies over the acting
infinity-category, then it is the unit of an adjunction of linear functors. -/
theorem exists_isLinearAdjunction_unit_eq [Quasicategory A] [InnerFibration r] [InnerFibration r']
    (hF : IsLinearFunctor p r r' F.hom) (hG : IsLinearFunctor p r' r G.hom) (adj : Adjunction F G)
    (hη : adj.unit ≫ r = fst M.obj Δ[1] ≫ r) :
    ∃ adj' : Adjunction F G, adj'.unit = adj.unit ∧ IsLinearAdjunction p r r' adj' := by
  obtain rfl := hG.1
  obtain ⟨adj', h, h', -⟩ := exists_adjunction_isOver_of_unit hF.1 adj hη
  exact ⟨adj', h, hF, hG, h'.2.2⟩

/-- Two functors are adjoint as linear functors exactly when both are linear and the one is left
adjoint to the other relative to the acting infinity-category. -/
theorem exists_isLinearAdjunction_iff_isRelativeLeftAdjoint [Quasicategory A] [InnerFibration r]
    [InnerFibration r'] :
    (∃ adj : Adjunction F G, IsLinearAdjunction p r r' adj) ↔
      IsRelativeLeftAdjoint r r' G F ∧ IsLinearFunctor p r r' F.hom ∧
        IsLinearFunctor p r' r G.hom := by
  constructor
  · rintro ⟨adj, hF, hG, hη, -⟩
    exact ⟨⟨hG.1, hF.1, adj, hη⟩, hF, hG⟩
  · rintro ⟨⟨-, -, adj, hη⟩, hF, hG⟩
    obtain ⟨adj', -, h⟩ := exists_isLinearAdjunction_unit_eq hF hG adj hη
    exact ⟨adj', h⟩

/-- The unit and the counit are edges of the infinity-categories of linear functors. -/
theorem mem_linearFunctors_of_isLinearAdjunction {adj : Adjunction F G}
    (h : IsLinearAdjunction p r r' adj) :
    SSet.yonedaEquiv (MonoidalClosed.curry adj.unit) ∈ (linearFunctors p r r).obj (op ⦋1⦌) ∧
      SSet.yonedaEquiv (MonoidalClosed.curry adj.counit) ∈
        (linearFunctors p r' r').obj (op ⦋1⦌) :=
  ⟨((isLinearFunctor_id p r).homotopy_mem_iff (h.1.comp h.2.1) adj.ι₀_unit adj.ι₁_unit).2
      h.2.2.1,
    ((h.2.1.comp h.1).homotopy_mem_iff (isLinearFunctor_id p r') adj.ι₀_counit adj.ι₁_counit).2
      h.2.2.2.1⟩

/-- If the comparison maps `a ⊗ G n ⟶ G (a ⊗ n)` of the right adjoint `G` of a linear functor are
invertible, then `G` underlies a right adjoint among linear functors. -/
theorem exists_isLinearAdjunction_of_comparisons (hM : IsLeftTensored p r)
    (hN : IsLeftTensored p r') (hF : IsLinearFunctor p r r' F.hom)
    [hM₀ : Quasicategory (tensoredUnderlying p r : SSet.{u})]
    [hN₀ : Quasicategory (tensoredUnderlying p r' : SSet.{u})]
    {G : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : Adjunction (ObjectProperty.homMk hF.underlying) G)
    (h : ∀ a n ψ, IsRightAdjointComparison hF G.hom adj.counit a n ψ → SSet.IsInvertibleEdge _ ψ) :
    ∃ (G' : N ⟶ M) (adj' : Adjunction F G'), IsLinearAdjunction p r r' adj' ∧
      ∃ hG' : IsLinearFunctor p r' r G'.hom, AreEquivalentFunctors hG'.underlying G.hom := by
  refine hF.exists_linear_rightAdjoint_of_mates hM hN adj fun a G₀ adj₀ k => ?_
  have := hN.isCoCartesianFibration.quasicategory_nDelta
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  let E' := fibreHo p r' 0
  obtain ⟨n, hn⟩ := HomotopyCategory.mk_surjective (E'.objPreimage k)
  obtain ⟨ψ, hψ⟩ := hF.exists_isRightAdjointComparison hM hN adj a n
  have := (hF.isInvertibleEdge_rightComparison_iff hM hN adj a adj₀ n ψ hψ).1 (h a n ψ hψ)
  exact adj₀.isIso_homEquiv_of_iso _ (eqToIso (congrArg E'.obj hn) ≪≫ E'.objObjPreimageIso k)

end Relative

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]
  {P : Type u} [PartialOrder P] [MulAction M P] [MonotoneAction M P]
  {Q : Type u} [PartialOrder Q] [MulAction M Q] [MonotoneAction M Q]

/-- An action span computes the action. -/
theorem value_of_isActionSpan {a : M}
    {m y : (tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}) _⦋0⦌}
    {x : (nerve (OrderedElements (functor M P))) _⦋0⦌} {π : Edge x m.1} {c : Edge x y.1}
    (h : IsActionSpan (orderedBarProj M) (toMonoid M P) (monoidObject a) m y π c) :
    x = vertex one (fun _ => a) (value m) ∧ value y = a • value m :=
  value_of_legs h.1 h.2.1.1 h.2.1.2 h.2.2.1 h.2.2.2

/-- The two edges exhibit `a • x` as `a ⊗ x`. -/
theorem isActionSpan_point (a : M) (x : P) :
    IsActionSpan (orderedBarProj M) (toMonoid M P) (monoidObject a) (point x) (point (a • x))
      (keepEdge a x) (actEdge a x) := by
  refine ⟨ComposableArrows.ext₀ rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact nerveMap_app_mk₁ (OrderedElements.π (functor M P)) (keepHom a x)
  · exact (OrderedElements.isCoCartesianEdge_iff (functor M P) (keepHom a x)).2
      (Prod.ext (funext fun i => Fin.elim0 i)
        ((congrArg (· • x) (segProd_self (fun _ : Fin 1 => a) 1)).trans (one_smul M x)))
  · exact nerveMap_app_mk₁ (OrderedElements.π (functor M P)) (actHom a x)
  · exact (OrderedElements.isCoCartesianEdge_iff (functor M P) (actHom a x)).2
      (Prod.ext (funext fun i => Fin.elim0 i)
        (congrArg (· • x) (segProd_succ (fun _ : Fin 1 => a) 0 Nat.one_pos)))

/-- An action span with its vertices renamed. -/
theorem isActionSpan_ofEq {a : M}
    {m m' y : (tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}) _⦋0⦌}
    {x : (nerve (OrderedElements (functor M P))) _⦋0⦌} {π : Edge x m.1} {c : Edge x y.1}
    (hs : IsActionSpan (orderedBarProj M) (toMonoid M P) (monoidObject a) m y π c) (hm : m = m')
    {π' : Edge x m'.1} (hπ : π'.edge = π.edge) :
    IsActionSpan (orderedBarProj M) (toMonoid M P) (monoidObject a) m' y π' c := by
  subst hm
  obtain rfl : π' = π := Edge.ext hπ
  exact hs

/-! ### Linear functors and their comparison maps -/

section Galois

variable (g : P →o Q) (hg : ∀ (a : M) (x : P), g (a • x) = a • g x) (h : Q →o P)

variable {g h} (gc : GaloisConnection g h)

/-- The comparison map at `a` and `n` exists: it is `a • h n ≤ h (a • n)`. -/
theorem isRightAdjointComparison_point (a : M) (n : Q) :
    IsRightAdjointComparison (isLinearFunctor_linearMap g hg) (rightUnderlying hg gc)
      (counitUnderlying hg gc) (monoidObject a) (point n)
      (fibreEdge (M := M) (smul_right_le hg gc a n)).edge := by
  let v : (⟨one, (fun _ => a, g (h n))⟩ : OrderedElements (functor M Q)) ⟶
      ⟨one, (fun _ => a, n)⟩ :=
    ⟨𝟙 _, le_of_eq_of_le
      (DFunLike.congr_fun (congrArg PartOrd.Hom.hom ((functor M Q).map_id one)) _)
      (show ((fun _ => a, g (h n)) : (Fin 1 → M) × Q) ≤ (fun _ => a, n) from
        ⟨le_rfl, gc.l_u_le n⟩)⟩
  let G := OrderedElements.mapFunctor (ActionBar.map g hg)
  have e₀ : vertex one (fun _ => a) (g (h n)) =
      (linearMap g hg).app _ (vertex one (fun _ => a) (h n)) := ComposableArrows.ext₀ rfl
  refine ⟨vertex one (fun _ => a) (h n), vertex one (fun _ => a) n, point (a • h n),
    point (a • n), (keepEdge a (h n)).ofEq rfl (congrArg Subtype.val
      (rightUnderlying_point hg gc n).symm), actEdge a (h n), keepEdge a n, actEdge a n,
    (nerve.edgeMk v).ofEq e₀ rfl, counitEdge hg gc n, counitEdge hg gc (a • n),
    (fibreEdge (M := M) (show g (a • h n) ≤ a • n by
      rw [hg]; exact MonotoneAction.smul_le_smul le_rfl (gc.l_u_le n))).ofEq
        (underlying_point hg (a • h n)).symm rfl,
    (fibreEdge (M := M) (smul_right_le hg gc a n)).ofEq rfl
      (rightUnderlying_point hg gc (a • n)).symm,
    (nerve.edgeMk (v ≫ keepHom a n)).ofEq e₀ (point_val n).symm,
    (nerve.edgeMk (v ≫ actHom a n)).ofEq e₀ (point_val (a • n)).symm,
    rfl, counitEdge_edge hg gc n, counitEdge_edge hg gc (a • n), ?_, isActionSpan_point a n,
    ?_, ?_, nonempty_triangle v (keepHom a n) rfl rfl rfl, ?_,
    nonempty_triangle v (actHom a n) rfl rfl rfl, nonempty_fibreTriangle _ _ _⟩
  · exact isActionSpan_ofEq (isActionSpan_point a (h n)) (rightUnderlying_point hg gc n).symm rfl
  · exact ComposableArrows.ext₁ rfl rfl (Subtype.ext rfl)
  · refine nonempty_triangle (G.map (keepHom a (h n)))
      (⟨𝟙 zero, ?_⟩ : (⟨zero, (fun i => Fin.elim0 i, g (h n))⟩ : OrderedElements (functor M Q)) ⟶
        ⟨zero, (fun i => Fin.elim0 i, n)⟩) (nerveMap_app_mk₁ G _) ?_ ?_
    · exact le_of_eq_of_le
        (DFunLike.congr_fun (congrArg PartOrd.Hom.hom ((functor M Q).map_id zero)) _)
        ⟨le_rfl, gc.l_u_le n⟩
    · exact ComposableArrows.ext₁ rfl rfl (Subtype.ext rfl)
    · exact congrArg ComposableArrows.mk₁
        (Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm))
  · refine nonempty_triangle (G.map (actHom a (h n)))
      (⟨𝟙 zero, ?_⟩ : (⟨zero, (fun i => Fin.elim0 i, g (a • h n))⟩ :
        OrderedElements (functor M Q)) ⟶ ⟨zero, (fun i => Fin.elim0 i, a • n)⟩)
      (nerveMap_app_mk₁ G _) ?_ ?_
    · exact le_of_eq_of_le
        (DFunLike.congr_fun (congrArg PartOrd.Hom.hom ((functor M Q).map_id zero)) _)
        ⟨le_rfl, by rw [hg]; exact MonotoneAction.smul_le_smul le_rfl (gc.l_u_le n)⟩
    · exact ComposableArrows.ext₁ rfl rfl (Subtype.ext rfl)
    · exact congrArg ComposableArrows.mk₁
        (Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- A comparison map goes from `a • h n` to `h (a • n)`. -/
theorem value_of_isRightAdjointComparison {a : M} {n : Q}
    {ψ : (tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}) _⦋1⦌}
    (hψ : IsRightAdjointComparison (isLinearFunctor_linearMap g hg) (rightUnderlying hg gc)
      (counitUnderlying hg gc) (monoidObject a) (point n) ψ) :
    value ((tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}).δ 1 ψ) = a • h n ∧
      value ((tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}).δ 0 ψ) =
        h (a • n) := by
  obtain ⟨x, x', y, z, π, c, π', c', v, εn, εz, θ, e, d, d', rfl, -, -, hy, hz, -⟩ := hψ
  rw [e.src_eq, e.tgt_eq, value_rightUnderlying hg gc, (value_of_isActionSpan hy).2,
    (value_of_isActionSpan hz).2, value_rightUnderlying hg gc]
  exact ⟨rfl, rfl⟩

end Galois

/-! ### Comparison maps of left adjoints -/

section LeftAdjoint

variable {g : P →o Q} (hg : ∀ (a : M) (x : P), g (a • x) = a • g x) {h : Q →o P}
  (gc : GaloisConnection h g)

/-- The comparison map at `a` and `n` exists: it is `h (a • n) ≤ a • h n`. -/
theorem isLeftAdjointComparison_point (a : M) (n : Q) :
    IsLeftAdjointComparison (isLinearFunctor_linearMap g hg) (monotoneUnderlying h)
      (unitUnderlying gc) (monoidObject a) (point n)
      (fibreEdge (M := M) (left_smul_le hg gc a n)).edge := by
  let v : (⟨one, (fun _ => a, n)⟩ : OrderedElements (functor M Q)) ⟶
      ⟨one, (fun _ => a, g (h n))⟩ :=
    ⟨𝟙 _, le_of_eq_of_le
      (DFunLike.congr_fun (congrArg PartOrd.Hom.hom ((functor M Q).map_id one)) _)
      (show ((fun _ => a, n) : (Fin 1 → M) × Q) ≤ (fun _ => a, g (h n)) from
        ⟨le_rfl, gc.le_u_l n⟩)⟩
  let G := OrderedElements.mapFunctor (ActionBar.map g hg)
  have hθ : a • n ≤ g (a • h n) := by
    rw [hg]
    exact MonotoneAction.smul_le_smul le_rfl (gc.le_u_l n)
  have e₀ : vertex one (fun _ => a) (g (h n)) =
      (linearMap g hg).app _ (vertex one (fun _ => a) (h n)) := ComposableArrows.ext₀ rfl
  refine ⟨vertex one (fun _ => a) (h n), vertex one (fun _ => a) n, point (a • h n),
    point (a • n), (keepEdge a (h n)).ofEq rfl
      (congrArg Subtype.val (monotoneUnderlying_point h n).symm), actEdge a (h n),
    keepEdge a n, actEdge a n, (nerve.edgeMk v).ofEq rfl e₀, unitEdge hg gc n,
    unitEdge hg gc (a • n),
    (fibreEdge (M := M) hθ).ofEq rfl (underlying_point hg (a • h n)).symm,
    (fibreEdge (M := M) (left_smul_le hg gc a n)).ofEq (monotoneUnderlying_point h (a • n)).symm
      rfl,
    (nerve.edgeMk (v ≫ G.map (keepHom a (h n)))).ofEq rfl ?_,
    (nerve.edgeMk (v ≫ G.map (actHom a (h n)))).ofEq rfl ?_,
    rfl, unitEdge_edge hg gc n, unitEdge_edge hg gc (a • n),
    isActionSpan_ofEq (isActionSpan_point a (h n)) (monotoneUnderlying_point h n).symm rfl,
    isActionSpan_point a n, ComposableArrows.ext₁ rfl rfl (Subtype.ext rfl),
    ?_, nonempty_triangle v (G.map (keepHom a (h n))) rfl (nerveMap_app_mk₁ G _) rfl,
    ?_, nonempty_triangle v (G.map (actHom a (h n))) rfl (nerveMap_app_mk₁ G _) rfl,
    nonempty_fibreTriangle _ _ _⟩
  · rw [monotoneUnderlying_point, underlying_point, point_val]
    rfl
  · rw [underlying_point, point_val]
    rfl
  · refine nonempty_triangle (keepHom a n)
      (⟨𝟙 zero, ?_⟩ : (⟨zero, (fun i => Fin.elim0 i, n)⟩ : OrderedElements (functor M Q)) ⟶
        ⟨zero, (fun i => Fin.elim0 i, g (h n))⟩) rfl ?_ ?_
    · exact le_of_eq_of_le
        (DFunLike.congr_fun (congrArg PartOrd.Hom.hom ((functor M Q).map_id zero)) _)
        ⟨le_rfl, gc.le_u_l n⟩
    · exact ComposableArrows.ext₁ rfl rfl (Subtype.ext rfl)
    · exact congrArg ComposableArrows.mk₁
        (Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm))
  · refine nonempty_triangle (actHom a n)
      (⟨𝟙 zero, ?_⟩ : (⟨zero, (fun i => Fin.elim0 i, a • n)⟩ : OrderedElements (functor M Q)) ⟶
        ⟨zero, (fun i => Fin.elim0 i, g (a • h n))⟩) rfl ?_ ?_
    · exact le_of_eq_of_le
        (DFunLike.congr_fun (congrArg PartOrd.Hom.hom ((functor M Q).map_id zero)) _)
        ⟨le_rfl, hθ⟩
    · exact ComposableArrows.ext₁ rfl rfl (Subtype.ext rfl)
    · exact congrArg ComposableArrows.mk₁
        (Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- A comparison map goes from `h (a • n)` to `a • h n`. -/
theorem value_of_isLeftAdjointComparison {a : M} {n : Q}
    {ψ : (tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}) _⦋1⦌}
    (hψ : IsLeftAdjointComparison (isLinearFunctor_linearMap g hg) (monotoneUnderlying h)
      (unitUnderlying gc) (monoidObject a) (point n) ψ) :
    value ((tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}).δ 1 ψ) = h (a • n) ∧
      value ((tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}).δ 0 ψ) =
        a • h n := by
  obtain ⟨x, x', y, z, π, c, π', c', v, ηn, ηz, θ, e, d, d', rfl, -, -, hy, hz, -⟩ := hψ
  have hk : ∀ t : (tensoredUnderlying (orderedBarProj M) (toMonoid M Q) : SSet.{u}) _⦋0⦌,
      value ((monotoneUnderlying (M := M) h).app _ t) = h (value t) := fun t => by
    obtain ⟨k, rfl⟩ : ∃ k, t = point k := ⟨_, eq_point t⟩
    rw [monotoneUnderlying_point]
    rfl
  rw [e.src_eq, e.tgt_eq, hk, (value_of_isActionSpan hy).2, (value_of_isActionSpan hz).2, hk]
  exact ⟨rfl, rfl⟩

end LeftAdjoint

/-! ### Adjunctions over the monoid -/

section Over

variable {g : P →o Q} (hg : ∀ (a : M) (x : P), g (a • x) = a • g x) {h : Q →o P}
  (gc : GaloisConnection g h)

/-- The adjunction of an equivariant map and an equivariant adjoint is one of linear functors. -/
theorem isLinearAdjunction_of_equivariant (hh : ∀ (a : M) (y : Q), h (a • y) = a • h y) :
    IsLinearAdjunction (M := nerveQCat (OrderedElements (functor M P)))
      (N := nerveQCat (OrderedElements (functor M Q))) (orderedBarProj M) (toMonoid M P)
      (toMonoid M Q) (nerveAdjunctionOver hg gc) :=
  ⟨isLinearFunctor_linearMap g hg, isLinearFunctor_linearMap h hh,
    nerveAdjunctionOver_over hg gc⟩

/-- If the adjoint over the monoid is linear, the adjoint map is equivariant. -/
theorem smul_eq_of_isLinearFunctor
    (hl : IsLinearFunctor (orderedBarProj M) (toMonoid M Q) (toMonoid M P)
      (nerveMap (rightFunctor hg gc))) (a : M) (y : Q) : h (a • y) = a • h y := by
  have he : IsCoCartesianEdge (toMonoid M Q ≫ orderedBarProj M)
      (ComposableArrows.mk₁ (actHom a y)) := (isActionSpan_point a y).2.2.2
  have := hl.2 _ he
  rw [nerveMap_app_mk₁] at this
  have := (OrderedElements.isCoCartesianEdge_iff (functor M P) _).1 this
  exact (congrArg Prod.snd this).symm.trans
    (congrArg (· • h y) (segProd_succ (fun _ : Fin 1 => a) 0 Nat.one_pos))

end Over

/-! ### The natural numbers under multiplication -/

section Nat

/-- For doubling, the comparison `2 ⊗ h 1 ⟶ h (2 ⊗ 1)` exists and is never invertible: it is
`0 ≤ 1`. -/
theorem rightAdjointComparison_not_invertible :
    (∃ ψ, IsRightAdjointComparison (isLinearFunctor_linearMap double double_smul)
      (rightUnderlying double_smul double_halfDown) (counitUnderlying double_smul double_halfDown)
      (monoidObject (2 : ℕ)) (point (1 : ℕ)) ψ) ∧
    ∀ ψ, IsRightAdjointComparison (isLinearFunctor_linearMap double double_smul)
      (rightUnderlying double_smul double_halfDown) (counitUnderlying double_smul double_halfDown)
      (monoidObject (2 : ℕ)) (point (1 : ℕ)) ψ → ¬ IsInvertibleEdge (Edge.mk' ψ) := by
  refine ⟨⟨_, isRightAdjointComparison_point double_smul double_halfDown 2 1⟩, fun ψ hψ he => ?_⟩
  obtain ⟨h₁, h₀⟩ := value_of_isRightAdjointComparison double_smul double_halfDown hψ
  exact absurd ((h₁.symm.trans (value_eq_of_isInvertibleEdge he)).trans h₀) (by decide)

/-- For doubling, the comparison `l (2 ⊗ 1) ⟶ 2 ⊗ l 1` exists and is never invertible: it is
`1 ≤ 2`. -/
theorem leftAdjointComparison_not_invertible :
    (∃ ψ, IsLeftAdjointComparison (isLinearFunctor_linearMap double double_smul)
      (monotoneUnderlying halfUp) (unitUnderlying halfUp_double)
      (monoidObject (2 : ℕ)) (point (1 : ℕ)) ψ) ∧
    ∀ ψ, IsLeftAdjointComparison (isLinearFunctor_linearMap double double_smul)
      (monotoneUnderlying halfUp) (unitUnderlying halfUp_double)
      (monoidObject (2 : ℕ)) (point (1 : ℕ)) ψ → ¬ IsInvertibleEdge (Edge.mk' ψ) := by
  refine ⟨⟨_, isLeftAdjointComparison_point double_smul halfUp_double 2 1⟩, fun ψ hψ he => ?_⟩
  obtain ⟨h₁, h₀⟩ := value_of_isLeftAdjointComparison double_smul halfUp_double hψ
  exact absurd ((h₁.symm.trans (value_eq_of_isInvertibleEdge he)).trans h₀) (by decide)

/-- Halving is right adjoint to doubling relative to the monoid, although it is not linear. -/
theorem isRelativeLeftAdjoint_double :
    IsRelativeLeftAdjoint (C := nerveQCat (OrderedElements (functor ℕ ℕ)))
      (D := nerveQCat (OrderedElements (functor ℕ ℕ))) (toMonoid ℕ ℕ) (toMonoid ℕ ℕ)
      (nerveQCatMap (rightFunctor double_smul double_halfDown))
      (nerveQCatMap (OrderedElements.mapFunctor (ActionBar.map double double_smul))) ∧
    ¬ IsLinearFunctor (orderedBarProj ℕ) (toMonoid ℕ ℕ) (toMonoid ℕ ℕ)
      (nerveMap (rightFunctor double_smul double_halfDown)) :=
  ⟨⟨rfl, rfl, nerveAdjunctionOver double_smul double_halfDown,
      (nerveAdjunctionOver_over double_smul double_halfDown).1⟩,
    fun h => absurd (smul_eq_of_isLinearFunctor double_smul double_halfDown h 2 1) (by decide)⟩

/-- Halving is adjoint to doubling over the monoid, but not as linear functors. -/
theorem not_isLinearAdjunction_double :
    ¬ IsLinearAdjunction (M := nerveQCat (OrderedElements (functor ℕ ℕ)))
      (N := nerveQCat (OrderedElements (functor ℕ ℕ))) (orderedBarProj ℕ) (toMonoid ℕ ℕ)
      (toMonoid ℕ ℕ) (nerveAdjunctionOver double_smul double_halfDown) := fun h =>
  absurd (smul_eq_of_isLinearFunctor double_smul double_halfDown h.2.1 2 1) (by decide)

/-- No action span exhibits `1` as `2 ⊗ 1`: the marked entry is acted on. -/
theorem not_isActionSpan_one {x : (nerve (OrderedElements (functor ℕ ℕ))) _⦋0⦌}
    {π c : Edge x (point (M := ℕ) (1 : ℕ)).1} :
    ¬ IsActionSpan (orderedBarProj ℕ) (toMonoid ℕ ℕ) (monoidObject (2 : ℕ)) (point 1) (point 1)
      π c := fun h => absurd (value_of_isActionSpan h).2 (by decide)

/-- The diagonal. -/
def diagonal : ℕ →o ℕ × ℕ := ⟨fun x => (x, x), fun _ _ h => ⟨h, h⟩⟩

theorem diagonal_smul (a x : ℕ) : diagonal (a • x) = a • diagonal x := rfl

/-- The minimum of two numbers. -/
def minimum : ℕ × ℕ →o ℕ := ⟨fun x => min x.1 x.2, fun _ _ h => min_le_min h.1 h.2⟩

theorem diagonal_minimum : GaloisConnection diagonal minimum := fun _ _ =>
  ⟨fun h => le_min h.1 h.2,
    fun h => ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩⟩

/-- The diagonal and the minimum form an adjunction of linear functors that is no equivalence. -/
theorem isLinearAdjunction_diagonal :
    IsLinearAdjunction (M := nerveQCat (OrderedElements (functor ℕ ℕ)))
      (N := nerveQCat (OrderedElements (functor ℕ (ℕ × ℕ)))) (orderedBarProj ℕ) (toMonoid ℕ ℕ)
      (toMonoid ℕ (ℕ × ℕ)) (nerveAdjunctionOver diagonal_smul diagonal_minimum) ∧
    ¬ (nerveAdjunctionOver diagonal_smul diagonal_minimum).IsAdjointEquivalence := by
  refine ⟨isLinearAdjunction_of_equivariant diagonal_smul diagonal_minimum
    fun a x => Nat.mul_min_mul_left a x.1 x.2, fun h => ?_⟩
  obtain ⟨g, -, -⟩ := h.2 (vertex (M := ℕ) zero (fun i => Fin.elim0 i) ((0, 1) : ℕ × ℕ))
  obtain ⟨g', -⟩ := nerve.edgeMk_surjective (x := (⟨zero, (fun i => Fin.elim0 i, (0, 1))⟩ :
    OrderedElements (functor ℕ (ℕ × ℕ)))) (y := ⟨zero, (fun i => Fin.elim0 i, (0, 0))⟩)
    (g.ofEq ((δ_zero_component _ _).trans ((congrArg (fun φ => φ.app (op ⦋0⦌) (vertex (M := ℕ) zero (fun i => Fin.elim0 i) ((0, 1) : ℕ × ℕ))) (ι₁_nerveHomotopy (adjunctionOver diagonal_smul diagonal_minimum).counit)).trans (ComposableArrows.ext₀ rfl)))
      ((δ_one_component _ _).trans ((congrArg (fun φ => φ.app (op ⦋0⦌) (vertex (M := ℕ) zero (fun i => Fin.elim0 i) ((0, 1) : ℕ × ℕ))) (ι₀_nerveHomotopy (adjunctionOver diagonal_smul diagonal_minimum).counit)).trans (ComposableArrows.ext₀ rfl))))
  have hle := g'.2
  rw [show g'.1 = 𝟙 zero from Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)] at hle
  have : (1 : ℕ) ≤ 0 := (le_of_eq_of_le (DFunLike.congr_fun (congrArg PartOrd.Hom.hom
    ((functor ℕ (ℕ × ℕ)).map_id zero)) _).symm hle).2.2
  omega

end Nat

/-! ### Two isomorphic objects with the trivial action -/

section Isomorphic

/-- Every edge is coCartesian over the base. -/
theorem isCoCartesianEdge_two {x y : DoubledPoint.Obj} (φ : x ⟶ y) :
    IsCoCartesianEdge (nerveMap DoubledPoint.proj) (ComposableArrows.mk₁ φ) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff _ φ).2 fun _ _ w hw =>
    ⟨(⟨⟩, w), ⟨rfl, Prod.ext rfl hw⟩, fun _ h => Prod.ext rfl h.1⟩

/-- Every functor over the base is linear. -/
theorem isLinearFunctor_two (f : Bool → Bool) :
    IsLinearFunctor (𝟙 (NDelta.{0} 1)) (nerveMap DoubledPoint.proj) (nerveMap DoubledPoint.proj)
      (nerveMap (DoubledPoint.functor f)) := by
  refine ⟨rfl, fun e _ => ?_⟩
  obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h := isCoCartesianEdge_two ((DoubledPoint.functor f).map φ)
  rw [← nerveMap_app_mk₁] at h
  exact h

/-- The adjunction of infinity-categories of two maps. -/
noncomputable def qcatAdjunctionDoubled (f g : Bool → Bool) :
    Adjunction (nerveQCatMap (DoubledPoint.functor f)) (nerveQCatMap (DoubledPoint.functor g)) where
  unit := nerveHomotopy (DoubledPoint.adjunction f g).unit
  counit := nerveHomotopy (DoubledPoint.adjunction f g).counit
  ι₀_unit := ι₀_nerveHomotopy _
  ι₁_unit := ι₁_nerveHomotopy _
  ι₀_counit := ι₀_nerveHomotopy _
  ι₁_counit := ι₁_nerveHomotopy _
  left_triangle := (exists_prisms_of_adjunction (DoubledPoint.adjunction f g)).1
  right_triangle := (exists_prisms_of_adjunction (DoubledPoint.adjunction f g)).2

/-- The adjunction of any two maps is one of linear functors. -/
theorem isLinearAdjunction_two_aux (f g : Bool → Bool) :
    IsLinearAdjunction (M := nerveQCat DoubledPoint.Obj) (N := nerveQCat DoubledPoint.Obj) (𝟙 (NDelta.{0} 1))
      (nerveMap DoubledPoint.proj) (nerveMap DoubledPoint.proj) (qcatAdjunctionDoubled f g) := by
  have hu : nerveHomotopy (DoubledPoint.adjunction f g).unit ≫ nerveMap DoubledPoint.proj =
      fst _ _ ≫ nerveMap DoubledPoint.proj := by
    rw [nerveHomotopy_comp_nerveMap_eq_whiskerRight]
    have e : Functor.whiskerRight (DoubledPoint.adjunction f g).unit DoubledPoint.proj = 𝟙 DoubledPoint.proj := by
      ext x
      rfl
    exact (congrArg nerveHomotopy e).trans (nerveHomotopy_id _)
  have hc : nerveHomotopy (DoubledPoint.adjunction f g).counit ≫ nerveMap DoubledPoint.proj =
      fst _ _ ≫ nerveMap DoubledPoint.proj := by
    rw [nerveHomotopy_comp_nerveMap_eq_whiskerRight]
    have e : Functor.whiskerRight (DoubledPoint.adjunction f g).counit DoubledPoint.proj = 𝟙 DoubledPoint.proj := by
      ext x
      rfl
    exact (congrArg nerveHomotopy e).trans (nerveHomotopy_id _)
  refine ⟨isLinearFunctor_two f, isLinearFunctor_two g, hu, hc, ?_, ?_⟩
  · refine ⟨nervePrism (Functor.whiskerRight (DoubledPoint.adjunction f g).unit (DoubledPoint.functor f))
      (Functor.whiskerLeft (DoubledPoint.functor f) (DoubledPoint.adjunction f g).counit), ?_, ?_, ?_, ?_⟩
    · exact nervePrism_comp_eq _ _ DoubledPoint.proj DoubledPoint.proj rfl rfl rfl (by ext x; rfl)
        (by ext x; rfl)
    · exact (δ_two_nervePrism _ _).trans (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).symm
    · exact (δ_zero_nervePrism _ _).trans (whiskerRight_nerveMap_comp_nerveHomotopy _ _).symm
    · refine (δ_one_nervePrism _ _).trans ?_
      refine (congrArg nerveHomotopy ?_).trans (nerveHomotopy_id (DoubledPoint.functor f))
      exact NatTrans.ext (funext fun x => Prod.ext rfl (Category.id_comp (𝟙 x.2)))
  · refine ⟨nervePrism (Functor.whiskerLeft (DoubledPoint.functor g) (DoubledPoint.adjunction f g).unit)
      (Functor.whiskerRight (DoubledPoint.adjunction f g).counit (DoubledPoint.functor g)), ?_, ?_, ?_, ?_⟩
    · exact nervePrism_comp_eq _ _ DoubledPoint.proj DoubledPoint.proj rfl rfl rfl (by ext x; rfl)
        (by ext x; rfl)
    · exact (δ_two_nervePrism _ _).trans (whiskerRight_nerveMap_comp_nerveHomotopy _ _).symm
    · exact (δ_zero_nervePrism _ _).trans (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).symm
    · refine (δ_one_nervePrism _ _).trans ?_
      refine (congrArg nerveHomotopy ?_).trans (nerveHomotopy_id (DoubledPoint.functor g))
      exact NatTrans.ext (funext fun x => Prod.ext rfl (Category.id_comp (𝟙 x.2)))

/-- Any two maps of two isomorphic objects give adjoint linear functors. -/
theorem exists_isLinearAdjunction_two : ∀ f g : Bool → Bool,
    ∃ adj : Adjunction (nerveQCatMap (DoubledPoint.functor f))
      (nerveQCatMap (DoubledPoint.functor g)),
      IsLinearAdjunction (M := nerveQCat DoubledPoint.Obj) (N := nerveQCat DoubledPoint.Obj)
        (𝟙 (NDelta.{0} 1)) (nerveMap DoubledPoint.proj) (nerveMap DoubledPoint.proj) adj :=
  fun f g => ⟨qcatAdjunctionDoubled f g, isLinearAdjunction_two_aux f g⟩

end Isomorphic

/-! ### One object with parallel arrows -/

section Parallel

open SelfActionNat

/-- One object with the natural numbers as endomorphisms is left tensored over itself. -/
theorem isLeftTensored_nat : IsLeftTensored proj toActing :=
  SelfAction.isLeftTensored_toActing _

/-- For the natural numbers as endomorphisms and any of them in place of the counit, exactly the
identity is the comparison map `a ⊗ G n ⟶ G (a ⊗ n)`. -/
theorem isRightAdjointComparison_shift_iff (m k : Multiplicative ℕ) :
    IsRightAdjointComparison (p := proj) (r := toActing) (r' := toActing) (F := 𝟙 _)
      ⟨Category.id_comp _, fun _ h => h⟩ (𝟙 _) (shift m) unit object (arrow k).edge ↔ k = 1 := by
  constructor
  · rintro ⟨x, x', y, z, π, c, π', c', v, εn, εz, θ, e, d, d', he, hεn, hεz, hy, hz, hv, h₁, h₂,
      h₃, h₄, h₅⟩
    have hn : label εn.edge.1 0 = m := by rw [hεn]; exact label_shift m _
    have hz' : label εz.edge.1 0 = m := by rw [hεz]; exact label_shift m _
    have hπ := label_eq_one_of_isCoCartesianEdge hy.2.1.2 0
    have hc := label_eq_one_of_isCoCartesianEdge hy.2.2.2 0
    have d₁ : label d.edge 0 = label εn.edge.1 0 * label π.edge 0 := label_comp_underlying h₁
    have d₂ : label d.edge 0 = label v.edge 1 := label_comp_leg h₂ hz.2.1
    have d₃ : label d'.edge 0 = label θ.edge.1 0 * label c.edge 0 := label_comp_underlying h₃
    have d₄ : label d'.edge 0 = label v.edge 0 := label_comp_leg h₄ hz.2.2
    obtain ⟨h₅⟩ := h₅
    have d₅ := label_comp_underlying (g := εz) ⟨h₅.map (tensoredUnderlying proj toActing).ι⟩
    rw [hn, hπ, mul_one] at d₁
    rw [hc, mul_one] at d₃
    have d₆ : label θ.edge.1 0 = m :=
      d₃.symm.trans (d₄.trans ((label_zero_eq_one hv).trans (d₂.symm.trans d₁)))
    have d₇ : label e.edge.1 0 = k := by rw [he]; exact label_arrow k
    rw [hz'] at d₅
    exact d₇.symm.trans (mul_eq_left.1 (d₅.symm.trans d₆))
  · rintro rfl
    exact ⟨top, top, object, object, leg 0 1, leg 1 1, leg 0 1, leg 1 1, topArrow 1 m, arrow m,
      arrow m, arrow m, arrow 1, leg 0 m, leg 1 m, rfl, arrow_edge m, arrow_edge m,
      ⟨top_over, leg_spec 0, leg_spec 1⟩, ⟨top_over, leg_spec 0, leg_spec 1⟩, topArrow_over m,
      nonempty_leg_arrow 0 m, nonempty_topArrow_leg_zero 1 m, nonempty_leg_arrow 1 m,
      nonempty_topArrow_leg_one (one_mul m), by rw [arrow_one]; exact ⟨.idComp _⟩⟩

/-- For the identity adjunction of the natural numbers as endomorphisms, exactly the identity is
the comparison map `a ⊗ G n ⟶ G (a ⊗ n)`. -/
theorem isRightAdjointComparison_arrow_iff (k : Multiplicative ℕ) :
    IsRightAdjointComparison (p := proj) (r := toActing) (r' := toActing) (F := 𝟙 _)
      ⟨Category.id_comp _, fun _ h => h⟩ (𝟙 _) (fst _ _) unit object (arrow k).edge ↔ k = 1 :=
  shift_one ▸ isRightAdjointComparison_shift_iff 1 k

/-- For the natural numbers as endomorphisms and any of them in place of the unit, exactly the
identity is the comparison map `L (a ⊗ n) ⟶ a ⊗ L n`. -/
theorem isLeftAdjointComparison_shift_iff (m k : Multiplicative ℕ) :
    IsLeftAdjointComparison (p := proj) (r := toActing) (r' := toActing) (F := 𝟙 _)
      ⟨Category.id_comp _, fun _ h => h⟩ (𝟙 _) (shift m) unit object (arrow k).edge ↔ k = 1 := by
  constructor
  · rintro ⟨x, x', y, z, π, c, π', c', v, ηn, ηz, θ, e, d, d', he, hηn, hηz, hy, hz, hv, h₁, h₂,
      h₃, h₄, ⟨h₅⟩⟩
    have hn : label ηn.edge.1 0 = m := by rw [hηn]; exact label_shift m _
    have hz' : label ηz.edge.1 0 = m := by rw [hηz]; exact label_shift m _
    have hπ' := label_eq_one_of_isCoCartesianEdge hz.2.1.2 0
    have hc' := label_eq_one_of_isCoCartesianEdge hz.2.2.2 0
    have d₁ : label d.edge 0 = label ηn.edge.1 0 * label π'.edge 0 := label_comp_underlying h₁
    have d₂ : label d.edge 0 = label v.edge 1 := label_comp_leg h₂ hy.2.1
    have d₃ : label d'.edge 0 = label θ.edge.1 0 * label c'.edge 0 := label_comp_underlying h₃
    have d₄ : label d'.edge 0 = label v.edge 0 := label_comp_leg h₄ hy.2.2
    have d₅ := label_comp_underlying (f := ηz.map (tensoredUnderlying proj toActing).ι)
      ⟨h₅.map (tensoredUnderlying proj toActing).ι⟩
    rw [hn, hπ', mul_one] at d₁
    rw [hc', mul_one] at d₃
    have d₆ : label θ.edge.1 0 = m :=
      d₃.symm.trans (d₄.trans ((label_zero_eq_one hv).trans (d₂.symm.trans d₁)))
    have d₇ : label e.edge.1 0 = k := by rw [he]; exact label_arrow k
    exact d₇.symm.trans (mul_eq_right.1
      ((congrArg (label e.edge.1 0 * ·) hz').symm.trans (d₅.symm.trans d₆)))
  · rintro rfl
    exact ⟨top, top, object, object, leg 0 1, leg 1 1, leg 0 1, leg 1 1, topArrow 1 m, arrow m,
      arrow m, arrow m, arrow 1, leg 0 m, leg 1 m, rfl, arrow_edge m, arrow_edge m,
      ⟨top_over, leg_spec 0, leg_spec 1⟩, ⟨top_over, leg_spec 0, leg_spec 1⟩, topArrow_over m,
      nonempty_leg_arrow 0 m, nonempty_topArrow_leg_zero 1 m, nonempty_leg_arrow 1 m,
      nonempty_topArrow_leg_one (one_mul m), by rw [arrow_one]; exact ⟨.compId _⟩⟩

/-- For the identity adjunction of the natural numbers as endomorphisms, exactly the identity is
the comparison map `L (a ⊗ n) ⟶ a ⊗ L n`. -/
theorem isLeftAdjointComparison_arrow_iff (k : Multiplicative ℕ) :
    IsLeftAdjointComparison (p := proj) (r := toActing) (r' := toActing) (F := 𝟙 _)
      ⟨Category.id_comp _, fun _ h => h⟩ (𝟙 _) (fst _ _) unit object (arrow k).edge ↔ k = 1 :=
  shift_one ▸ isLeftAdjointComparison_shift_iff 1 k

end Parallel

/-! ### The unit lies over the monoidal infinity-category -/

/-- The identity is linear, and adjoint to itself by the sign, but this is no adjunction of
linear functors: the unit does not lie over the acting infinity-category. -/
theorem not_isLinearAdjunction_sign :
    IsLinearFunctor SignAutomorphism.proj (𝟙 _) (𝟙 _)
        (nerveQCatMap (𝟭 SignAutomorphism.Obj)).hom ∧
      ¬ IsLinearAdjunction (M := nerveQCat SignAutomorphism.Obj)
        (N := nerveQCat SignAutomorphism.Obj) SignAutomorphism.proj (𝟙 _) (𝟙 _)
        SignAutomorphism.nerveAdjunction :=
  ⟨⟨rfl, fun _ h => h⟩, fun h => SignAutomorphism.unit_comp_ne h.2.2.1⟩

/-! ### The witnesses lie over the base -/

section Twist

open CochainTwist

/-- An adjunction between linear functors is no linear adjunction if its triangle equalities are not
witnessed over the base, even when its unit and its counit lie over it. -/
theorem not_isLinearAdjunction_twist (p : cocycleSpace ⟶ NDelta.{0} 1) :
    IsLinearFunctor p coboundary coboundary (𝟙 cochainSpace :).hom ∧
      twist.unit ≫ coboundary = fst _ _ ≫ coboundary ∧
      twist.counit ≫ coboundary = fst _ _ ≫ coboundary ∧
      ¬ IsLinearAdjunction p coboundary coboundary twist :=
  ⟨isLinearFunctor_id p _, twist_over.1, twist_over.2, fun ⟨_, _, _, _, ⟨_, hσ, h₂, h₀, h₁⟩, _⟩ =>
    not_witness hσ h₂ h₀ h₁⟩

end Twist

end InfinityCat.LinearAdjunctionSanity
