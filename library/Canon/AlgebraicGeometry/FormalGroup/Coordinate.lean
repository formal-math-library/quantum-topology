import Canon.AlgebraicGeometry.FormalGroup.Basic
import Canon.AlgebraicGeometry.Stack.Fpqc
import Canon.RingTheory.FormalGroup.Groupoid
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

universe u

open CategoryTheory Limits Opposite Bicategory

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- The presheaf `𝒪 : (T → S) ↦ Γ(T, O_T)` of functions on schemes over `S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.13.
Catalogue: ht-def-coordinate-on-a-formal-group. -/
noncomputable abbrev overFunctions (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ Type u where
  obj T := Γ(T.unop.left, ⊤)
  map f := TypeCat.ofHom fun a => f.unop.left.appTop a
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

namespace FormalGroup

variable (G : S.FormalGroup)

/-- The `n`-th infinitesimal neighbourhood `Gₙ = Inf^n_S(G)` of the zero section of `G`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.13.
Catalogue: ht-def-coordinate-on-a-formal-group. -/
noncomputable abbrev nbhd (n : ℕ) :
    Subfunctor (G.sheaf.obj ⋙ CategoryTheory.forget AddCommGrpCat) :=
  (Subfunctor.range (zeroSection G.sheaf.obj)).infinitesimalNeighborhood n

/-- A function on `Ĝ ×_S U`, `Ĝ = ⋃ₙ Gₙ`: an element of `lim_n H⁰(U, O_{Gₙ ×_S U})`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.13.
Catalogue: ht-def-coordinate-on-a-formal-group. -/
abbrev FunctionOver (U : Over S) : Type (u + 1) :=
  FunctorToTypes.prod (⨆ n, G.nbhd n).toFunctor (yoneda.obj U) ⟶ overFunctions S

/-- The restriction `x|_V` of a function on `Ĝ ×_S U` along `w : V → U`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.13.
Catalogue: ht-def-coordinate-on-a-formal-group. -/
noncomputable def restrictFunction {U V : Over S} (x : G.FunctionOver U) (w : V ⟶ U) :
    G.FunctionOver V :=
  FunctorToTypes.prod.lift FunctorToTypes.prod.fst (FunctorToTypes.prod.snd ≫ yoneda.map w) ≫ x

/-- `x` is a coordinate for `G` over `U`: it vanishes on the zero section, and for every affine
`w : V → U` the restriction `x|_V` generates `Γ(V, ω|_V)`, the functions on `G₁ ×_S V` vanishing on
the zero section.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.13.
Catalogue: ht-def-coordinate-on-a-formal-group. -/
structure IsCoordinate {U : Over S} (x : G.FunctionOver U) : Prop where
  map_zero : ∀ (T : (Over S)ᵒᵖ) (p : (⨆ n, G.nbhd n).toFunctor.obj T) (v : T.unop ⟶ U),
    p.1 = (0 : G.sheaf.obj.obj T) → x.app T (p, v) = 0
  generates : ∀ (V : Over S), IsAffine V.left → ∀ (w : V ⟶ U)
    (g : FunctorToTypes.prod (G.nbhd 1).toFunctor (yoneda.obj V) ⟶ overFunctions S),
    (∀ (T : (Over S)ᵒᵖ) (p : (G.nbhd 1).toFunctor.obj T) (v : T.unop ⟶ V),
      p.1 = (0 : G.sheaf.obj.obj T) → g.app T (p, v) = 0) →
    ∃ a : Γ(V.left, ⊤), ∀ (T : (Over S)ᵒᵖ) (p : (G.nbhd 1).toFunctor.obj T) (v : T.unop ⟶ V),
      g.app T (p, v) = v.left.appTop a *
        x.app T ((Subfunctor.homOfLe (le_iSup G.nbhd 1)).app T p, v ≫ w)

/-- The presheaf `Coord_G : (i : U → S) ↦ {coordinates of i^*G}` of coordinates of `G`, with
restriction `x ↦ x|_V`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.22, part 2.
Catalogue: ht-con-coordg-the-scheme-of-objects-of-coord-g-s. -/
noncomputable def coordPresheaf : (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj U := {x : G.FunctionOver U.unop // G.IsCoordinate x}
  map w := TypeCat.ofHom fun x => ⟨G.restrictFunction x.1 w.unop,
    { map_zero := fun T p v hp => x.2.map_zero T p (v ≫ w.unop) hp
      generates := fun V hV w' g hg => by
        obtain ⟨a, ha⟩ := x.2.generates V hV (w' ≫ w.unop) g hg
        refine ⟨a, fun T p v => (ha T p v).trans ?_⟩
        show _ = _ * x.1.app T (_, (v ≫ w') ≫ w.unop)
        rw [Category.assoc]
        rfl }⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| NatTrans.ext' <| funext fun T =>
    ConcreteCategory.hom_ext _ _ fun q => by
      show x.1.app T (q.1, q.2 ≫ 𝟙 _) = x.1.app T q
      rw [Category.comp_id]
      rfl
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| NatTrans.ext' <|
    funext fun T => ConcreteCategory.hom_ext _ _ fun q => by
      show x.1.app T (q.1, q.2 ≫ g.unop ≫ f.unop) = x.1.app T (q.1, (q.2 ≫ g.unop) ≫ f.unop)
      rw [Category.assoc]

/-- `f` is a change of coordinates from `x` to `y` (over `U`): `y = f(x)`, i.e.
`y = Σ_{k ≤ N} f_k x^k` at every point of `Ĝ ×_S U` at which `x^{N+1} = 0`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.22, part 3.
Catalogue: ht-not-change-of-coordinates-for-a-formal-group. -/
def IsCoordinateChange {U : Over S} (x y : G.FunctionOver U) (f : PowerSeries Γ(U.left, ⊤)) :
    Prop :=
  ∀ (T : (Over S)ᵒᵖ) (q : (FunctorToTypes.prod (⨆ n, G.nbhd n).toFunctor (yoneda.obj U)).obj T)
    (N : ℕ), x.app T q ^ (N + 1) = 0 →
      y.app T q =
        ∑ k ∈ Finset.range (N + 1), q.2.left.appTop (PowerSeries.coeff k f) * x.app T q ^ k

end FormalGroup

end AlgebraicGeometry.Scheme

namespace FormalGroup

/-- The strict functor `R ↦ fgl(R)` from commutative rings to groupoids, by base change.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.9.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-moduli-prestack-of-formal-group-laws. -/
noncomputable def fglFunctor : CommRingCat.{u} ⥤ Cat.{u, u} where
  obj R := Cat.of (FGL R)
  map φ := (FGL.baseChange φ.hom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `M_fgl`: the category fibred in groupoids over `Aff` with fibre `fgl(A)` over `Spec A`; a
morphism `(Spec A, F) → (Spec B, F')` is `f : B → A` with an isomorphism `F ≅ f_* F'`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.9.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-moduli-prestack-of-formal-group-laws. -/
noncomputable def moduliPrestack :
    LocallyDiscrete AlgebraicGeometry.AffineScheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  (AlgebraicGeometry.AffineScheme.Γ ⋙ fglFunctor).toPseudofunctor'

end FormalGroup

namespace PowerSeries

section Evaluation

open Finset

variable {R A : Type*} [CommRing R] [CommRing A]

/-- The linear coefficient of `a(b(x))` is the product of those of `a` and `b`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §3.2, prose.
Catalogue: ht-def-action-of-the-coordinate-change-group-scheme-on-formal-group. -/
theorem coeff_one_subst_eq_mul (a b : PowerSeries R) (hb : b.constantCoeff = 0) :
    coeff 1 (a.subst b) = coeff 1 a * coeff 1 b := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hb), finsum_eq_single _ 1, pow_one,
    smul_eq_mul]
  intro d hd
  obtain ⟨c, rfl⟩ := X_dvd_iff.mpr hb
  rw [mul_pow, coeff_X_pow_mul']
  rcases d with _ | _ | d
  · simp only [zero_le, ↓reduceIte, pow_zero, tsub_zero, coeff_one, one_ne_zero, smul_zero]
  · exact absurd rfl hd
  · simp only [Nat.reduceLeDiff, ↓reduceIte, smul_zero]

/-- At a point `a` with `a^n = 0`, a polynomial and its truncation below degree `n` agree.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.22, part 1.
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
theorem eval₂_trunc_coe_of_pow_eq_zero (φ : R →+* A) {a : A} {n : ℕ} (ha : a ^ n = 0)
    (p : Polynomial R) : (trunc n (p : PowerSeries R)).eval₂ φ a = p.eval₂ φ a := by
  rw [eval₂_trunc_eq_sum_range,
    Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le (Nat.le_add_left p.natDegree n)),
    ← sum_range_add_sum_Ico _ (Nat.le_succ_of_le (Nat.le_add_right n p.natDegree))]
  simp only [Polynomial.coeff_coe]
  rw [left_eq_add]
  refine sum_eq_zero fun i hi => ?_
  rw [← Nat.sub_add_cancel (mem_Ico.mp hi).1, pow_add, ha, mul_zero, mul_zero]

/-- Evaluation `f ↦ Σ_{k < n} φ(f_k) a^k` at a point with `a^n = 0` is multiplicative.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.22, part 1.
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
theorem sum_range_coeff_mul (φ : R →+* A) {a : A} {n : ℕ} (ha : a ^ n = 0)
    (f g : PowerSeries R) :
    ∑ k ∈ range n, φ (coeff k (f * g)) * a ^ k =
      (∑ k ∈ range n, φ (coeff k f) * a ^ k) * ∑ k ∈ range n, φ (coeff k g) * a ^ k := by
  simp only [← eval₂_trunc_eq_sum_range]
  rw [← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, eval₂_trunc_coe_of_pow_eq_zero φ ha,
    Polynomial.eval₂_mul]

/-- Evaluation at a point with `a^(N+1) = 0` takes `f^d` to the `d`-th power of the value of `f`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.22, part 1.
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
theorem sum_range_coeff_pow (φ : R →+* A) {a : A} {N : ℕ} (ha : a ^ (N + 1) = 0)
    (f : PowerSeries R) (d : ℕ) :
    ∑ k ∈ range (N + 1), φ (coeff k (f ^ d)) * a ^ k =
      (∑ k ∈ range (N + 1), φ (coeff k f) * a ^ k) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, ← eval₂_trunc_eq_sum_range, trunc_one, Polynomial.eval₂_one]
  | succ d ih => rw [pow_succ, sum_range_coeff_mul φ ha, ih, pow_succ]

/-- Evaluation at a point with `a^(N+1) = 0` takes `g(f(x))` (`f(0) = 0`) to `g`, truncated at
order `N`, evaluated at the value of `f`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.22, part 1.
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
theorem sum_range_coeff_subst (φ : R →+* A) {a : A} {N : ℕ} (ha : a ^ (N + 1) = 0)
    {f : PowerSeries R} (hf : f.constantCoeff = 0) (g : PowerSeries R) :
    ∑ k ∈ range (N + 1), φ (coeff k (g.subst f)) * a ^ k =
      ∑ j ∈ range (N + 1), φ (coeff j g) *
        (∑ k ∈ range (N + 1), φ (coeff k f) * a ^ k) ^ j := by
  have hc : ∀ k ∈ range (N + 1), coeff k (g.subst f) =
      ∑ j ∈ range (N + 1), coeff j g * coeff k (f ^ j) := fun k hk => by
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
    refine (finsum_eq_sum_of_support_subset _ fun j hj => ?_).trans
      (sum_congr rfl fun _ _ => smul_eq_mul _ _)
    rw [coe_range, Set.mem_Iio]
    by_contra hj'
    refine hj ?_
    show coeff j g • coeff k (f ^ j) = 0
    rw [coeff_of_lt_order k (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr
      (by rw [mem_range] at hk; omega)) (le_order_pow_of_constantCoeff_eq_zero j hf)),
      smul_zero]
  rw [sum_congr rfl fun k hk => by rw [hc k hk]]
  simp_rw [map_sum, map_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_range_coeff_pow φ ha f j, mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- At a point with `a^(N+1) = 0` the value of a series without constant term is nilpotent too.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.22, part 1.
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
theorem sum_range_coeff_pow_self (φ : R →+* A) {a : A} {N : ℕ} (ha : a ^ (N + 1) = 0)
    {f : PowerSeries R} (hf : f.constantCoeff = 0) :
    (∑ k ∈ range (N + 1), φ (coeff k f) * a ^ k) ^ (N + 1) = 0 := by
  rw [← sum_range_coeff_pow φ ha]
  exact sum_eq_zero fun k hk => by
    rw [coeff_of_lt_order k (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (mem_range.mp hk))
      (le_order_pow_of_constantCoeff_eq_zero (N + 1) hf)), map_zero, zero_mul]

end Evaluation

variable (R : Type*) [CommRing R]

/-- The monoid of power series `f` with `f(0) = 0` under composition, `f * g = f(g(x))`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §3.2, prose.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §3.2, prose.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-action-of-the-coordinate-change-group-scheme-on-formal-group. -/
@[ext]
structure CoordSubstMonoid where
  /-- The series `f(x)`. -/
  toPowerSeries : PowerSeries R
  constantCoeff_eq_zero : toPowerSeries.constantCoeff = 0

/-- Composition of series, `f * g = f(g(x))`, with unit `x`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §3.2, prose.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §3.2, prose.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-action-of-the-coordinate-change-group-scheme-on-formal-group. -/
noncomputable instance : Monoid (CoordSubstMonoid R) where
  mul f g := ⟨f.1.subst g.1, constantCoeff_subst_eq_zero g.2 _ f.2⟩
  one := ⟨X, constantCoeff_X⟩
  mul_assoc f g h := CoordSubstMonoid.ext (subst_comp_subst_apply
    (HasSubst.of_constantCoeff_zero' g.2) (HasSubst.of_constantCoeff_zero' h.2) f.1)
  one_mul f := CoordSubstMonoid.ext (subst_X (HasSubst.of_constantCoeff_zero' f.2))
  mul_one f := CoordSubstMonoid.ext (X_subst f.1)

/-- The group scheme `Λ = Spec ℤ[a₀^{±1}, a₁, …]` of coordinate changes, by its functor of points:
`Λ(R)` is the group of series `f(x)` invertible under composition, `a₀ x + a₁ x² + ⋯`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §3.2, prose.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §3.2, prose.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-action-of-the-coordinate-change-group-scheme-on-formal-group. -/
noncomputable def coordChangeGroup : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (CoordSubstMonoid R)ˣ
  map φ := GrpCat.ofHom <| Units.map
    { toFun := fun f => ⟨map φ.hom f.1, by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
          f.2, _root_.map_zero]⟩
      map_one' := CoordSubstMonoid.ext (map_X φ.hom)
      map_mul' := fun f g =>
        CoordSubstMonoid.ext (map_subst (HasSubst.of_constantCoeff_zero' g.2) f.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

end PowerSeries

namespace AlgebraicGeometry.Scheme.FormalGroup

variable {S : Scheme.{u}} (G : S.FormalGroup)

/-- The fibre `Coord(G/S)(U)`: the coordinates `x` of `i^*G` for `i : U → S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.22, part 1.
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
def CoordFiber (U : Over S) : Type (u + 1) :=
  G.coordPresheaf.obj (op U)

/-- A morphism `(i^*G, x) → (i^*G, y)` of `Coord(G/S)(U)` over `f₀ = 1` is its power series: a
series `f ∈ Λ(Γ(U))` with `y = f(x)`. Composition is `g(f(x))`, the identity is `x`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.22, part 1.
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
noncomputable instance (U : Over S) : Category.{u} (G.CoordFiber U) where
  Hom x y := {f : (PowerSeries.CoordSubstMonoid Γ(U.left, ⊤))ˣ //
    G.IsCoordinateChange x.1 y.1 f.val.toPowerSeries}
  id x := ⟨1, by
    show G.IsCoordinateChange x.1 x.1 PowerSeries.X
    intro T q N hN
    rcases N with _ | N
    · rw [zero_add, pow_one] at hN
      rw [Finset.sum_range_one, pow_zero, mul_one, PowerSeries.coeff_zero_X, map_zero, hN]
    · rw [Finset.sum_eq_single 1 (fun k _ hk => by
          rw [PowerSeries.coeff_X, if_neg hk, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
        PowerSeries.coeff_one_X, map_one, one_mul, pow_one]⟩
  comp {x y z} f g := ⟨g.1 * f.1, by
    show G.IsCoordinateChange x.1 z.1 (g.1.val.toPowerSeries.subst f.1.val.toPowerSeries)
    intro T q N hN
    have hf0 := f.1.val.constantCoeff_eq_zero
    have hy := f.2 T q N hN
    have hyN : y.1.app T q ^ (N + 1) = 0 := by
      rw [hy]
      exact PowerSeries.sum_range_coeff_pow_self q.2.left.appTop.hom hN hf0
    rw [g.2 T q N hyN, hy]
    exact (PowerSeries.sum_range_coeff_subst q.2.left.appTop.hom hN hf0 _).symm⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f g h := Subtype.ext (mul_assoc h.1 g.1 f.1).symm

/-- The transition functor `Coord(G/S)(U) ⥤ Coord(G/S)(V)` along `w : V → U`: `x ↦ x|_V`, and the
series of a morphism has its coefficients restricted to `Γ(V)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.22, part 1.
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
noncomputable def CoordFiber.restrict {U V : Over S} (w : V ⟶ U) :
    G.CoordFiber U ⥤ G.CoordFiber V where
  obj x := G.coordPresheaf.map w.op x
  map {x y} f := ⟨(PowerSeries.coordChangeGroup.map w.left.appTop).hom f.1, by
    show G.IsCoordinateChange (G.restrictFunction x.1 w) (G.restrictFunction y.1 w)
      (PowerSeries.map w.left.appTop.hom f.1.val.toPowerSeries)
    intro T q N hN
    simp_rw [PowerSeries.coeff_map]
    exact f.2 T (q.1, q.2 ≫ w) N hN⟩
  map_id _ := Subtype.ext (map_one _)
  map_comp _ _ := Subtype.ext (map_mul _ _ _)

/-- `Coord(G/S)`: the functor from affine schemes `i : U → S` to groupoids whose objects are the
coordinates `x` of `i^*G` and whose morphisms `(i^*G, x) → (i^*G, y)` over `f₀ = 1` are the
changes of coordinates `f ∈ Λ(Γ(U))`, `y = f(x)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups,
Definition 2.22, part 1.
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
noncomputable def coordFunctor :
    (ObjectProperty.FullSubcategory fun U : Over S => IsAffine U.left)ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj U := Cat.of (G.CoordFiber U.unop.obj)
  map w := (CoordFiber.restrict G w.unop.hom).toCatHom
  map_id _ := Cat.Hom.ext <| CategoryTheory.Functor.ext (fun x => G.coordPresheaf.map_id_apply _ x)
    fun _ _ _ => by
      have key : ∀ {V : Over S} {x x' y y' : G.CoordFiber V} (h : x = x') (h' : y' = y)
          {f : x ⟶ y} {g : x' ⟶ y'}, f.1 = g.1 → f = eqToHom h ≫ g ≫ eqToHom h' := by
        intro V x x' y y' h h' f g hfg
        subst h h'
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact Subtype.ext hfg
      exact key _ _ rfl
  map_comp w w' := Cat.Hom.ext <| CategoryTheory.Functor.ext
    (fun x => G.coordPresheaf.map_comp_apply w.unop.hom.op w'.unop.hom.op x)
    fun _ _ _ => by
      have key : ∀ {V : Over S} {x x' y y' : G.CoordFiber V} (h : x = x') (h' : y' = y)
          {f : x ⟶ y} {g : x' ⟶ y'}, f.1 = g.1 → f = eqToHom h ≫ g ≫ eqToHom h' := by
        intro V x x' y y' h h' f g hfg
        subst h h'
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact Subtype.ext hfg
      exact key _ _ rfl

end AlgebraicGeometry.Scheme.FormalGroup

namespace FormalGroup

/-- The action of `f ∈ Λ(R)` on `fgl(R)`: `F ↦ f(F(f⁻¹(x), f⁻¹(y)))`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §3.2, prose.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §3.2, prose.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-action-of-the-coordinate-change-group-scheme-on-formal-group. -/
noncomputable def FGL.coordChange {R : Type*} [CommRing R] (f : (PowerSeries.CoordSubstMonoid R)ˣ)
    (F : FGL R) : FGL R :=
  F.transport f.val.1 f.val.2 <| by
    refine IsUnit.of_mul_eq_one (PowerSeries.coeff 1 f.inv.1) ?_
    rw [← PowerSeries.coeff_one_subst_eq_mul _ _ f.inv.2]
    exact (congrArg (fun g : PowerSeries.CoordSubstMonoid R => PowerSeries.coeff 1 g.1)
      f.val_inv).trans PowerSeries.coeff_one_X

end FormalGroup
