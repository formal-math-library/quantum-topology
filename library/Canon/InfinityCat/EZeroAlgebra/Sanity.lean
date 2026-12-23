import Canon.InfinityCat.EZeroAlgebra
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.FoundationalLemmas.EZeroAlgebra.Examples
import Canon.Lemmas.InfinityCat.JoinFamiliesUnit
import Canon.Lemmas.InfinityCat.MeetFamiliesMonoidal
import Canon.Lemmas.InfinityCat.Operators.IndExtension

/-!
# Tests for E₀-algebras in a symmetric monoidal infinity-category

* General properties. An `E₀`-algebra lives in a symmetric monoidal infinity-category; its
  unit map is an edge of the underlying infinity-category with target the object of the
  algebra, which is an object of the underlying infinity-category.  Every unit object is an
  `E₀`-algebra with its degenerate edge as unit map, so every symmetric monoidal
  infinity-category has an `E₀`-algebra.
* Join-semilattices. A partial order `L` with finite joins is a symmetric monoidal
  infinity-category with the join as tensor product and the least element as unit.  Its
  `E₀`-algebras are exactly the elements `b` of `L` with the inequality `⊥ ≤ b` as unit map:
  every object carries exactly one structure of `E₀`-algebra.
* The instance of the source. In the ordered set `{0 < 1}` with the maximum as tensor product
  and `0` as unit, the object `1` with the edge from `0` to `1` is an `E₀`-algebra.
* Pointed types. In types with the cartesian product, where the unit is the one-point type
  and not the initial one, every element of a type is the unit map of an `E₀`-algebra, different
  elements giving different structures, and the empty type carries none.
* Meets. In the ordered set `{0 < 1}` with the minimum the unit is `1`, so the identity of the
  least element `0` is not a unit map.
* Endomorphisms of a unit. In the one-object category of a commutative monoid the structures of
  `E₀`-algebra are the elements of the monoid: a unit map is chosen data, and it need not be
  coCartesian.
* Setting. Over the constant functor with two values, a coCartesian fibration that is not
  symmetric monoidal, nothing is an `E₀`-algebra, nor over the pointed maps out of `{*, 1}`, which
  have one value at `{*}`.
* Non-examples. There the identity of `1` is not a unit map, as `1` is not a unit object; the
  edge from `0` to `1` over the pointed map that sends `1` to the base point is not a unit
  map, as it is not an edge of the underlying infinity-category; and the edge from `0` to `1`
  does not make `0` an `E₀`-algebra, as `0` is its source and not its target.
-/

namespace InfinityCat.EZeroAlgebraSanity

universe w u

open CategoryTheory SSet Simplicial Opposite JoinFam

variable {V : SSet.{u}}

/-! ### General properties -/

/-- An `E₀`-algebra lives in a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_of_isEZeroAlgebra {q : V ⟶ NFin.{u}} {A : V _⦋0⦌}
    {η : V _⦋1⦌} (h : IsEZeroAlgebra q A η) : IsSymmetricMonoidal q :=
  h.1

/-- The unit map of an `E₀`-algebra is an edge of the underlying infinity-category. -/
theorem unitMap_mem_underlying {q : V ⟶ NFin.{u}} {A : V _⦋0⦌} {η : V _⦋1⦌}
    (h : IsEZeroAlgebra q A η) : η ∈ (underlying q).obj (op ⦋1⦌) :=
  h.2.1

/-- The unit map of an `E₀`-algebra lies over the identity of `{*, 1}`. -/
theorem app_unitMap {q : V ⟶ NFin.{u}} {A : V _⦋0⦌} {η : V _⦋1⦌}
    (h : IsEZeroAlgebra q A η) : q.app _ η = NFin.{u}.σ 0 (NFin.pt 1) := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h.2.1
  obtain rfl := Subsingleton.elim f (SimplexCategory.σ 0)
  exact hf.symm

/-- The target of the unit map of an `E₀`-algebra is the object of the algebra. -/
theorem δ_zero_unitMap {q : V ⟶ NFin.{u}} {A : V _⦋0⦌} {η : V _⦋1⦌}
    (h : IsEZeroAlgebra q A η) : V.δ 0 η = A :=
  h.2.2.1

/-- The object of an `E₀`-algebra is an object of the underlying infinity-category. -/
theorem obj_mem_underlying {q : V ⟶ NFin.{u}} {A : V _⦋0⦌} {η : V _⦋1⦌}
    (h : IsEZeroAlgebra q A η) : A ∈ (underlying q).obj (op ⦋0⦌) :=
  h.2.2.1 ▸ (underlying q).map (SimplexCategory.δ 0).op h.2.1

/-- The source of the unit map of an `E₀`-algebra is a unit object: the target of a
coCartesian edge over the map from `{*}` to `{*, 1}`, whose source lies over `{*}`. -/
theorem exists_unit_edge {q : V ⟶ NFin.{u}} {A : V _⦋0⦌} {η : V _⦋1⦌}
    (h : IsEZeroAlgebra q A η) :
    ∃ e : V _⦋1⦌, IsCoCartesianEdge q e ∧ q.app _ (V.δ 1 e) = NFin.pt 0 ∧
      V.δ 0 e = V.δ 1 η := by
  obtain ⟨-, -, -, e, he, hc, h0⟩ := h
  exact ⟨e, hc, by rw [δ_naturality_apply, he, (NFin.fold 0).src_eq], h0⟩

/-- A unit object of a symmetric monoidal infinity-category, with its degenerate edge as unit
map, is an `E₀`-algebra. -/
theorem isEZeroAlgebra_unit (q : V ⟶ NFin.{u}) [hq : IsSymmetricMonoidal q] (e : V _⦋1⦌)
    (he : q.app _ e = (NFin.fold 0).edge) (hc : IsCoCartesianEdge q e) :
    IsEZeroAlgebra q (V.δ 0 e) (V.σ 0 (V.δ 0 e)) := by
  have h0 : V.δ 0 e ∈ (underlying q).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff q _ _).2 (by rw [δ_naturality_apply, he, (NFin.fold 0).tgt_eq])
  refine ⟨hq, (underlying q).map (SimplexCategory.σ 0).op h0, ?_, e, he, hc, ?_⟩
  · exact SSet.δ_comp_σ_self_apply (n := 0) (i := 0) _
  · exact (SSet.δ_comp_σ_succ_apply (n := 0) (i := 0) _).symm

/-- Every symmetric monoidal infinity-category has an `E₀`-algebra. -/
theorem exists_isEZeroAlgebra (q : V ⟶ NFin.{u}) [hq : IsSymmetricMonoidal q] :
    ∃ (A : V _⦋0⦌) (η : V _⦋1⦌), IsEZeroAlgebra q A η := by
  obtain ⟨x, hx⟩ := SymmetricMonoidalSanity.exists_vertex_over_pt q 0
  obtain ⟨e, -, he, hc⟩ := hq.isCoCartesianFibration.2 x (NFin.fold 0).edge
    ((NFin.fold 0).src_eq.trans hx.symm)
  exact ⟨_, _, isEZeroAlgebra_unit q e he hc⟩

/-- The unit is independent of the choices: the sources of the unit maps of any two `E₀`-algebras
in one symmetric monoidal infinity-category are isomorphic in the homotopy category. -/
theorem nonempty_iso_sources {q : V ⟶ NFin.{u}} {A A' : V _⦋0⦌} {η η' : V _⦋1⦌}
    (h : IsEZeroAlgebra q A η) (h' : IsEZeroAlgebra q A' η') :
    ∃ x y : (underlying q : SSet.{u}) _⦋0⦌, x.1 = V.δ 1 η ∧ y.1 = V.δ 1 η' ∧
      Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlying q : SSet.{u}))
        x ≅ Truncated.HomotopyCategory.mk y) := by
  obtain ⟨hq, hη, -, e, he, hc, h0⟩ := h
  obtain ⟨-, hη', -, e', he', hc', h0'⟩ := h'
  have hz : ∀ e : V _⦋1⦌, q.app _ e = (NFin.fold 0).edge →
      V.δ 1 e ∈ (fibre q (NFin.pt 0)).obj (op ⦋0⦌) := fun e he =>
    (vertex_mem_fibre_iff q _ _).2 (by rw [δ_naturality_apply, he, (NFin.fold 0).src_eq])
  refine ⟨⟨_, (underlying q).map (SimplexCategory.δ 1).op hη⟩,
    ⟨_, (underlying q).map (SimplexCategory.δ 1).op hη'⟩, rfl, rfl, ?_⟩
  exact Operators.nonempty_iso_of_isCoCartesianEdge_pt_zero (C := ⟨V, q, hq⟩) (hz e he)
    (hz e' he') (Edge.mk e rfl h0) (Edge.mk e' rfl h0') hc hc'

/-! ### Join-semilattices -/

section JoinSemilattice

variable {L : Type w} [SemilatticeSup L] [OrderBot L]

/-- In a partial order with finite joins, an element `b` with the inequality `⊥ ≤ b` is an
`E₀`-algebra. -/
theorem isEZeroAlgebra_pointHom_bot (b : L) :
    IsEZeroAlgebra (proj L) (ComposableArrows.mk₀ (point b))
      (ComposableArrows.mk₁ (pointHom (bot_le : (⊥ : L) ≤ b))) :=
  ⟨inferInstance, mk₁_pointHom_mem_fibre _, δ_zero_mk₁ _,
    ComposableArrows.mk₁ (emptyHom (point ⊥)), proj_app_mk₁_emptyHom _,
    isCoCartesianEdge_emptyHom_point_bot, (δ_zero_mk₁ _).trans (δ_one_mk₁ _).symm⟩

/-- In a partial order with finite joins, the `E₀`-algebras are exactly the elements `b` with
the inequality `⊥ ≤ b` as unit map. -/
theorem isEZeroAlgebra_proj_iff (A : (nerve (JoinFam L)) _⦋0⦌)
    (η : (nerve (JoinFam L)) _⦋1⦌) :
    IsEZeroAlgebra (proj L) A η ↔ ∃ b : L, A = ComposableArrows.mk₀ (point b) ∧
      η = ComposableArrows.mk₁ (pointHom (bot_le : (⊥ : L) ≤ b)) := by
  constructor
  · rintro ⟨-, hη, rfl, e, he, hc, h0⟩
    obtain ⟨a, b, h, rfl⟩ := exists_pointHom_of_mem_fibre_one η hη
    obtain rfl := mk₀_point_eq_iff.1
      ((δ_zero_eq_point_bot_of_isCoCartesianEdge e he hc).symm.trans (h0.trans (δ_one_mk₁ _)))
    exact ⟨b, δ_zero_mk₁ _, rfl⟩
  · rintro ⟨b, rfl, rfl⟩
    exact isEZeroAlgebra_pointHom_bot b

/-- In a partial order with finite joins, every element carries exactly one structure of
`E₀`-algebra. -/
theorem existsUnique_isEZeroAlgebra_point (b : L) :
    ∃! η : (nerve (JoinFam L)) _⦋1⦌,
      IsEZeroAlgebra (proj L) (ComposableArrows.mk₀ (point b)) η := by
  refine ⟨_, isEZeroAlgebra_pointHom_bot b, fun η hη => ?_⟩
  obtain ⟨c, hc, rfl⟩ := (isEZeroAlgebra_proj_iff _ _).1 hη
  obtain rfl := mk₀_point_eq_iff.1 hc
  rfl

/-- In a partial order with finite joins, the edge of an inequality `a ≤ b` is the unit map of
an `E₀`-algebra exactly when `a` is the least element. -/
theorem isEZeroAlgebra_pointHom_iff {a b : L} (h : a ≤ b) :
    IsEZeroAlgebra (proj L) (ComposableArrows.mk₀ (point b))
      (ComposableArrows.mk₁ (pointHom h)) ↔ a = ⊥ := by
  constructor
  · rintro ⟨-, -, -, e, he, hc, h0⟩
    exact (mk₀_point_eq_iff.1
      ((δ_zero_eq_point_bot_of_isCoCartesianEdge e he hc).symm.trans
        (h0.trans (δ_one_mk₁ _)))).symm
  · rintro rfl
    exact isEZeroAlgebra_pointHom_bot b

end JoinSemilattice

/-! ### The ordered set `{0 < 1}` with the maximum -/

/-- The instance of the source: in the ordered set `{0 < 1}`, with the maximum as tensor
product and `0` as unit, the object `1` with the edge from `0` to `1` is an `E₀`-algebra. -/
theorem isEZeroAlgebra_fin_two :
    IsEZeroAlgebra (proj (Fin 2)) (ComposableArrows.mk₀ (point 1))
      (ComposableArrows.mk₁ (pointHom (Fin.zero_le (1 : Fin 2)))) :=
  isEZeroAlgebra_pointHom_bot (1 : Fin 2)

/-- The identity of the object `1` of `{0 < 1}` is not the unit map of an `E₀`-algebra: the
object `1` is not a unit object. -/
theorem not_isEZeroAlgebra_fin_two_id :
    ¬ IsEZeroAlgebra (proj (Fin 2)) (ComposableArrows.mk₀ (point 1))
      (ComposableArrows.mk₁ (pointHom (le_refl (1 : Fin 2)))) :=
  fun h => absurd ((isEZeroAlgebra_pointHom_iff _).1 h) (by decide)

/-- The edge from `0` to `1` over the pointed map that sends `1` to the base point is not
the unit map of an `E₀`-algebra: it is not an edge of the underlying infinity-category. -/
theorem not_isEZeroAlgebra_fin_two_zeroHom :
    ¬ IsEZeroAlgebra (proj (Fin 2)) (ComposableArrows.mk₀ (point 1))
      (ComposableArrows.mk₁ (zeroHom (0 : Fin 2) 1)) :=
  fun h => mk₁_zeroHom_notMem_fibre _ _ h.2.1

/-- The edge from `0` to `1` does not make the object `0` of `{0 < 1}` an `E₀`-algebra: the
object of an `E₀`-algebra is the target of its unit map. -/
theorem not_isEZeroAlgebra_fin_two_source :
    ¬ IsEZeroAlgebra (proj (Fin 2)) (ComposableArrows.mk₀ (point 0))
      (ComposableArrows.mk₁ (pointHom (Fin.zero_le (1 : Fin 2)))) :=
  fun h => absurd (mk₀_point_eq_iff.1 ((δ_zero_mk₁ _).symm.trans h.2.2.1)) (by decide)

/-! ### Outside symmetric monoidal infinity-categories -/

/-- Over the constant functor with two values, a coCartesian fibration that is not symmetric
monoidal, the identity of an object over `{*, 1}` is not a unit map, although it starts at the
target of a coCartesian edge over the map from `{*}`. -/
theorem not_isEZeroAlgebra_const :
    ¬ IsEZeroAlgebra (V := nerve ((Functor.const FinPtd.{0}).obj (ULift.{0} Bool)).Elements)
      (nerveMap (CategoryOfElements.π _))
      (ComposableArrows.mk₀ ⟨FinPtd.of 1, ⟨true⟩⟩)
      ((nerve ((Functor.const FinPtd.{0}).obj (ULift.{0} Bool)).Elements).σ 0
        (ComposableArrows.mk₀ ⟨FinPtd.of 1, ⟨true⟩⟩)) :=
  fun h =>
    SymmetricMonoidalSanity.isCoCartesianFibration_and_not_isSymmetricMonoidal_const.{0}.2 h.1

/-- Symmetric monoidality is more than one object over the base point: over the pointed maps out
of `{*, 1}`, which have one value at `{*}` and three at `{*, 1, 2}`, the identity of the zero map is
not a unit map. -/
theorem not_isEZeroAlgebra_points :
    ¬ IsEZeroAlgebra
      (V := nerve (coyoneda.obj (op (FinPtd.of.{0} 1)) ⋙ uliftFunctor.{0, 0}).Elements)
      (nerveMap (CategoryOfElements.π _))
      (ComposableArrows.mk₀ ⟨FinPtd.of 1, ⟨fun _ => none⟩⟩)
      ((nerve (coyoneda.obj (op (FinPtd.of.{0} 1)) ⋙ uliftFunctor.{0, 0}).Elements).σ 0
        (ComposableArrows.mk₀ ⟨FinPtd.of 1, ⟨fun _ => none⟩⟩)) :=
  fun h =>
    SymmetricMonoidalSanity.isCoCartesianFibration_and_not_isSymmetricMonoidal_points.{0}.2 h.1

/-! ### Endomorphisms of a unit -/

/-- In the one-object category of a commutative monoid the `E₀`-algebras are the elements of
the monoid, each being a different unit map. -/
theorem isEZeroAlgebra_endomorphisms_iff {M : Type} [AddCommMonoid M]
    (P : (nerve (EndFam M)) _⦋0⦌) (η : (nerve (EndFam M)) _⦋1⦌) :
    (IsEZeroAlgebra (EndFam.proj M) P η ↔
      ∃ a : M, P = ComposableArrows.mk₀ ⟨1⟩ ∧ η = FoundationalLemmas.EZeroAlgebra.endEdge a) ∧
      Function.Injective (FoundationalLemmas.EZeroAlgebra.endEdge (A := M)) :=
  ⟨FoundationalLemmas.EZeroAlgebra.isEZeroAlgebra_iff_exists_endEdge P η,
    FoundationalLemmas.EZeroAlgebra.endEdge_injective⟩

/-- In the natural numbers under addition, as endomorphisms of the unit, `1` is a unit map that
is not coCartesian: a unit map need not be an equivalence. -/
theorem exists_unitMap_not_isCoCartesianEdge :
    ∃ η : (nerve (EndFam ℕ)) _⦋1⦌,
      IsEZeroAlgebra (EndFam.proj ℕ) (ComposableArrows.mk₀ ⟨1⟩) η ∧
        ¬ IsCoCartesianEdge (EndFam.proj ℕ) η :=
  FoundationalLemmas.EZeroAlgebra.exists_unitMap_not_isCoCartesianEdge

/-! ### The ordered set `{0 < 1}` with the minimum -/

/-- With the minimum as tensor product the unit is `1`: the identity of the least element `0` is
not the unit map of an `E₀`-algebra. -/
theorem not_isEZeroAlgebra_meet_bot :
    ¬ IsEZeroAlgebra (MeetFam.proj (Fin 2))
      (ComposableArrows.mk₀ ((MeetFam.fibreIncl 1).obj (⟨fun _ => 0⟩ : JoinFam.Fibre (Fin 2) 1)))
      (ComposableArrows.mk₁ ((MeetFam.fibreIncl 1).map
        (𝟙 (⟨fun _ => 0⟩ : JoinFam.Fibre (Fin 2) 1)))) := by
  rintro ⟨-, -, -, e, he, -, h0⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : Y = (MeetFam.fibreIncl 1).obj (⟨fun _ => 0⟩ : JoinFam.Fibre (Fin 2) 1) :=
    congrArg (fun t : ComposableArrows (MeetFam (Fin 2)) 0 => t.obj 0) h0
  have hX : X.card = 0 := congrArg ULift.down
    ((mk₁_eq_mk₁_iff _ _).1 ((nerveMap_app_mk₁ (MeetFam.index (Fin 2)) f).symm.trans he)).1
  have h1 : (⊤ : Fin 2) ≤ 0 := (MeetFam.le_push f.1 X.mem (fun a _ => by
    have := a.isLt
    omega)).trans (f.2 (0 : Fin 1))
  exact absurd h1 (by decide)

/-! ### Types with the cartesian product: pointed types -/

/-- The edge of types that picks out the element `a`. -/
noncomputable def pointEdge {A : Type} (a : A) : (nerve TypeProd) _⦋1⦌ :=
  (nerveMap TypeProd.single).app _
    (ComposableArrows.mk₁ (↾fun _ : PUnit => a) : (nerve Type) _⦋1⦌)

/-- A type with a chosen element is an `E₀`-algebra in types with the cartesian product. -/
theorem isEZeroAlgebra_pointEdge {A : Type} (a : A) :
    IsEZeroAlgebra TypeProd.proj (nerveEquiv.symm (TypeProd.single.obj A)) (pointEdge a) := by
  refine ⟨inferInstance, (TypeProd.underlyingIso.hom.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (↾fun _ : PUnit => a) : (nerve Type) _⦋1⦌)).2, ?_,
    ComposableArrows.mk₁ TypeProd.unitHom, ?_, TypeProd.isCoCartesianEdge_unitHom, ?_⟩
  · exact ComposableArrows.ext₀ rfl
  · exact (nerveMap_app_mk₁ TypeProd.index TypeProd.unitHom).trans
      (congrArg ComposableArrows.mk₁ (funext fun i => i.elim0))
  · exact ComposableArrows.ext₀ rfl

/-- Different elements are different structures of `E₀`-algebra. -/
theorem pointEdge_injective {A : Type} :
    Function.Injective (pointEdge : A → (nerve TypeProd) _⦋1⦌) := fun a b h => by
  have h' := mk₁_injective (((nerveMap_app_mk₁ TypeProd.single _).symm.trans h).trans
    (nerveMap_app_mk₁ TypeProd.single _))
  exact congrFun (congrFun (eq_of_heq (TypeProd.Hom.mk.inj h').2) (0 : Fin 1))
    fun _ _ => PUnit.unit

/-- A type underlies an `E₀`-algebra in types with the cartesian product exactly when it has
an element: the unit is not initial, and the empty type has no unit map. -/
theorem exists_isEZeroAlgebra_single_iff (A : Type) :
    (∃ η, IsEZeroAlgebra TypeProd.proj (nerveEquiv.symm (TypeProd.single.obj A)) η) ↔
      Nonempty A := by
  refine ⟨?_, fun ⟨a⟩ => ⟨_, isEZeroAlgebra_pointEdge a⟩⟩
  rintro ⟨η, -, hη, h0, e, hp, hc, hs⟩
  obtain ⟨X, Y, φ, rfl⟩ := TypeProd.exists_of_mem_fibre_one η hη
  obtain ⟨c⟩ := TypeProd.nonempty_equiv_punit_of_isCoCartesianEdge (Z := X 0) e hc
    (hs.trans (ComposableArrows.ext₀ (congrArg (TypeProd.mk 1)
      (funext fun i : Fin 1 => congrArg X (Subsingleton.elim i 0)))))
    (by rw [δ_naturality_apply, hp, (NFin.fold 0).src_eq])
  have hY : Y 0 = A := congrArg (fun Z : Fin 1 → Type => Z 0) (eq_of_heq
    (TypeProd.mk.inj (congrArg (fun t : ComposableArrows TypeProd 0 => t.obj 0) h0)).2)
  exact ⟨hY ▸ φ 0 (c.symm PUnit.unit)⟩

end InfinityCat.EZeroAlgebraSanity
