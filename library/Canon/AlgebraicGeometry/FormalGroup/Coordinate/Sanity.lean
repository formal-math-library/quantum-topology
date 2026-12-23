import Canon.AlgebraicGeometry.FormalGroup.Coordinate
import Mathlib.AlgebraicGeometry.Limits

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-- Sanity check: a section `e` lies in the vanishing locus of its ideal sheaf `O_Y(e) = e.ker`;
it factors through the closed subscheme `e.ker` cuts out. Catches an incorrect ideal sheaf
(e.g. the whole structure sheaf) through whose subscheme `e` would not factor.
Catalogue: ht-def-ideal-sheaf-of-a-section. -/
theorem Hom.exists_factor_ker_subscheme {S Y : Scheme.{u}} (e : S ⟶ Y) :
    ∃ t : S ⟶ e.ker.subscheme, t ≫ e.ker.subschemeι = e :=
  ⟨e.toImage, e.toImage_imageι⟩

/-- Degenerate: a section that is an isomorphism (e.g. the identity section of `Y = S`) cuts out
nothing, `O_Y(e) = ⊥`. Catches an ideal sheaf that is the whole structure sheaf, or any nonzero
ideal sheaf where `e^#` is injective.
Catalogue: ht-def-ideal-sheaf-of-a-section. -/
theorem Hom.ker_section_eq_bot_of_isIso {S Y : Scheme.{u}} (e : S ⟶ Y) [IsIso e] : e.ker = ⊥ :=
  e.ker_eq_bot_of_isIso

namespace FormalGroup

variable {S : Scheme.{u}} (G : S.FormalGroup)

/-- `0 ∈ Ĝ(T)`. -/
theorem zero_mem_iSup_nbhd (T : (Over S)ᵒᵖ) :
    (0 : G.sheaf.obj.obj T) ∈ (⨆ n, G.nbhd n).obj T := by
  have h0 : (0 : G.sheaf.obj.obj T) ∈ (Subfunctor.range (zeroSection G.sheaf.obj)).obj T :=
    ⟨Over.homMk T.unop.hom (Category.comp_id _), rfl⟩
  have hle : Subfunctor.range (zeroSection G.sheaf.obj) ≤ G.nbhd 0 := by
    intro V a ha
    refine (le_iSup₂_of_le V a (le_iSup_of_le (f := fun _ => Subfunctor.ofSection a) ?_
      le_rfl) : Subfunctor.ofSection a ≤ _) V (Subfunctor.mem_ofSection_obj a)
    refine GrothendieckTopology.superset_covering _ ?_ (GrothendieckTopology.top_mem _ V.unop)
    rw [top_le_iff, ← Sieve.id_mem_iff_eq_top]
    refine ⟨_, 𝟙 _, 𝟙 _, ⟨⊥, ?_, (Subfunctor.range (zeroSection G.sheaf.obj)).map _ ha⟩,
      Category.id_comp _⟩
    refine le_bot_iff.mp (IdealSheafData.le_def.mpr fun W => ?_)
    simp only [IdealSheafData.ideal_pow, Pi.pow_apply]
    exact Ideal.pow_le_self (Nat.succ_ne_zero 0)
  exact (le_iSup G.nbhd 0 : G.nbhd 0 ≤ ⨆ n, G.nbhd n) T (hle T h0)

/-- The constant function `1` on `Ĝ ×_S U`. -/
noncomputable def oneFunction (U : Over S) : G.FunctionOver U where
  app T := TypeCat.ofHom fun _ => (1 : Γ(T.unop.left, ⊤))
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ => (map_one f.unop.left.appTop.hom).symm

/-- The constant function `0` on `Ĝ ×_S U`. -/
noncomputable def zeroFunction (U : Over S) : G.FunctionOver U where
  app T := TypeCat.ofHom fun _ => (0 : Γ(T.unop.left, ⊤))
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ => (map_zero f.unop.left.appTop.hom).symm

/-- Non-instance: over `U` with `Γ(U, O_U) ≠ 0` the constant function `1` is not a coordinate.
Catches a definition that drops the condition that a coordinate vanish on the zero section.
Catalogue: ht-def-coordinate-on-a-formal-group. -/
theorem not_isCoordinate_oneFunction (U : Over S) [Nontrivial Γ(U.left, ⊤)] :
    ¬ G.IsCoordinate (G.oneFunction U) := by
  intro h
  have h1 := h.map_zero (op U) ⟨0, G.zero_mem_iSup_nbhd (op U)⟩ (𝟙 U) rfl
  exact (one_ne_zero : (1 : Γ(U.left, ⊤)) ≠ 0) h1

/-- Characterisation, easiest instance (`V = U`, affine): a coordinate `x` generates `Γ(U, ω|_U)`;
every function on `G₁ ×_S U` vanishing on the zero section is `a · x`. Catches a generation clause
that restricts along the wrong map, or that is not asked over `U` itself.
Catalogue: ht-def-coordinate-on-a-formal-group. -/
theorem IsCoordinate.exists_eq_mul {U : Over S} {x : G.FunctionOver U} (hx : G.IsCoordinate x)
    (hU : IsAffine U.left)
    (g : FunctorToTypes.prod (G.nbhd 1).toFunctor (yoneda.obj U) ⟶ overFunctions S)
    (hg : ∀ (T : (Over S)ᵒᵖ) (p : (G.nbhd 1).toFunctor.obj T) (v : T.unop ⟶ U),
      p.1 = (0 : G.sheaf.obj.obj T) → g.app T (p, v) = 0) :
    ∃ a : Γ(U.left, ⊤), ∀ (T : (Over S)ᵒᵖ) (p : (G.nbhd 1).toFunctor.obj T) (v : T.unop ⟶ U),
      g.app T (p, v) = v.left.appTop a *
        x.app T ((Subfunctor.homOfLe (le_iSup G.nbhd 1)).app T p, v) := by
  obtain ⟨a, ha⟩ := hx.generates U hU (𝟙 U) g hg
  exact ⟨a, fun T p v => by rw [ha T p v, Category.comp_id]⟩

/-- Degenerate: over the empty scheme every `Γ(T, O_T)` is zero, so every function on `Ĝ ×_S U`
is a coordinate. Catches a definition asking for a condition (e.g. `x ≠ 0`) that fails on the zero
ring. Catalogue: ht-def-coordinate-on-a-formal-group. -/
theorem isCoordinate_of_isEmpty [IsEmpty S] {U : Over S} (x : G.FunctionOver U) :
    G.IsCoordinate x := by
  have hT : ∀ T : Over S, Subsingleton Γ(T.left, ⊤) := fun T =>
    haveI : IsEmpty T.left := ⟨fun t => @IsEmpty.false _ ‹IsEmpty S› (T.hom.base t)⟩
    inferInstance
  exact ⟨fun T _ _ _ => @Subsingleton.elim _ (hT T.unop) _ _,
    fun V _ _ _ _ => ⟨0, fun T _ _ => @Subsingleton.elim _ (hT T.unop) _ _⟩⟩

/-- Non-instance: no section of `Coord_G` over `U` with `Γ(U, O_U) ≠ 0` is the constant function
`1`. Catches a presheaf whose sections are all functions, not the coordinates.
Catalogue: ht-con-coordg-the-scheme-of-objects-of-coord-g-s. -/
theorem coordPresheaf_ne_oneFunction (U : Over S) [Nontrivial Γ(U.left, ⊤)]
    (x : G.coordPresheaf.obj (op U)) : x.1 ≠ G.oneFunction U := fun h =>
  G.not_isCoordinate_oneFunction U (h ▸ x.2)

/-- Degenerate: over the empty scheme `Coord_G(U)` is a single point. Catches an empty presheaf or
one recording more than the function `x`.
Catalogue: ht-con-coordg-the-scheme-of-objects-of-coord-g-s. -/
theorem coordPresheaf_nonempty_subsingleton_of_isEmpty [IsEmpty S] (U : Over S) :
    Nonempty (G.coordPresheaf.obj (op U)) ∧ Subsingleton (G.coordPresheaf.obj (op U)) := by
  have hT : ∀ T : Over S, Subsingleton Γ(T.left, ⊤) := fun T =>
    haveI : IsEmpty T.left := ⟨fun t => @IsEmpty.false _ ‹IsEmpty S› (T.hom.base t)⟩
    inferInstance
  exact ⟨⟨⟨G.zeroFunction U, G.isCoordinate_of_isEmpty _⟩⟩, ⟨fun x y => Subtype.ext <|
    NatTrans.ext' <| funext fun T => ConcreteCategory.hom_ext _ _ fun _ =>
      @Subsingleton.elim _ (hT T.unop) _ _⟩⟩

/-- The identity of a coordinate `x` in `Coord(G/S)(U)` has series `x`, the trivial change of
coordinates. Catches an identity carried by another series.
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
theorem coordFunctor_id_toPowerSeries
    (U : (ObjectProperty.FullSubcategory fun U : Over S => IsAffine U.left)ᵒᵖ)
    (x : G.coordFunctor.obj U) : (𝟙 x : x ⟶ x).1.val.toPowerSeries = PowerSeries.X :=
  rfl

/-- The series of a composite `x ⟶ y ⟶ z` in `Coord(G/S)(U)` is the composite `g(f(x))` of the
series of `f : x ⟶ y` and `g : y ⟶ z`. Catches the opposite order `f(g(x))`, i.e. morphisms read
as `x = f(y)`.
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
theorem coordFunctor_comp_toPowerSeries
    (U : (ObjectProperty.FullSubcategory fun U : Over S => IsAffine U.left)ᵒᵖ)
    {x y z : G.coordFunctor.obj U} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).1.val.toPowerSeries = g.1.val.toPowerSeries.subst f.1.val.toPowerSeries :=
  rfl

/-- Degenerate: over the empty scheme every hom-set of `Coord(G/S)(U)` is a point (`Λ(0)` is
trivial and every series changes any function into any other). Catches empty hom-sets, e.g. a
discrete fibre or a condition that fails over the zero ring.
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
theorem coordFunctor_hom_nonempty_subsingleton_of_isEmpty [IsEmpty S]
    (U : (ObjectProperty.FullSubcategory fun U : Over S => IsAffine U.left)ᵒᵖ)
    (x y : G.coordFunctor.obj U) : Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y) := by
  have hT : ∀ T : Over S, Subsingleton Γ(T.left, ⊤) := fun T =>
    haveI : IsEmpty T.left := ⟨fun t => @IsEmpty.false _ ‹IsEmpty S› (T.hom.base t)⟩
    inferInstance
  have hU := hT U.unop.obj
  exact ⟨⟨⟨1, fun T _ _ _ => @Subsingleton.elim _ (hT T.unop) _ _⟩⟩,
    ⟨fun f g => Subtype.ext <| Units.ext <| PowerSeries.CoordSubstMonoid.ext <|
      PowerSeries.ext fun _ => Subsingleton.elim _ _⟩⟩

variable {G} in
/-- Changes of coordinates compose: if `y = f(x)` with `f(0) = 0` and `z = g(y)`, then
`z = g(f(x))`, the composite in `Coord(G/S)(U)`. Catches a change of coordinates whose truncation
does not respect substitution (e.g. reading `y = f(x)` as `x = f(y)`).
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
theorem IsCoordinateChange.comp {U : Over S} {x y z : G.FunctionOver U}
    {f g : PowerSeries Γ(U.left, ⊤)} (hf : G.IsCoordinateChange x y f)
    (hf0 : f.constantCoeff = 0) (hg : G.IsCoordinateChange y z g) :
    G.IsCoordinateChange x z (g.subst f) := by
  intro T q N hN
  have hy := hf T q N hN
  have hyN : y.app T q ^ (N + 1) = 0 := by
    rw [hy]
    exact PowerSeries.sum_range_coeff_pow_self q.2.left.appTop.hom hN hf0
  rw [hg T q N hyN, hy]
  exact (PowerSeries.sum_range_coeff_subst q.2.left.appTop.hom hN hf0 g).symm

variable {G} in
/-- A change of coordinates restricts along `w : V → U`, its coefficients restricted to `Γ(V)`:
the transition functors of `Coord(G/S)`. Catches a condition not stable under base change (e.g.
coefficients read in `Γ(U)` at points over `V`).
Catalogue: ht-def-functor-of-coordinates-of-a-formal-group. -/
theorem IsCoordinateChange.restrict {U V : Over S} {x y : G.FunctionOver U}
    {f : PowerSeries Γ(U.left, ⊤)} (h : G.IsCoordinateChange x y f) (w : V ⟶ U) :
    G.IsCoordinateChange (G.restrictFunction x w) (G.restrictFunction y w)
      (PowerSeries.map w.left.appTop.hom f) := by
  intro T q N hN
  simp_rw [PowerSeries.coeff_map]
  exact h T (q.1, q.2 ≫ w) N hN

/-- The series `x` is a change of coordinates from any function to itself, `x = x(x)`: the identity
of `Coord(G/S)`. Catches a truncation that drops the top term (`k < N`).
Catalogue: ht-not-change-of-coordinates-for-a-formal-group. -/
theorem isCoordinateChange_X {U : Over S} (x : G.FunctionOver U) :
    G.IsCoordinateChange x x PowerSeries.X := by
  intro T q N hN
  rcases N with _ | N
  · rw [zero_add, pow_one] at hN
    rw [Finset.sum_range_one, pow_zero, mul_one, PowerSeries.coeff_zero_X, map_zero, hN]
  · rw [Finset.sum_eq_single 1 (fun k _ hk => by
        rw [PowerSeries.coeff_X, if_neg hk, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      PowerSeries.coeff_one_X, map_one, one_mul, pow_one]

/-- The series `x` changes `x` into nothing but `x`: wherever `x² = 0`, `y = x`. Catches a
condition that reads only the constant term of `f` (imposed only where `x` vanishes).
Catalogue: ht-not-change-of-coordinates-for-a-formal-group. -/
theorem IsCoordinateChange.app_eq_of_X {U : Over S} {x y : G.FunctionOver U}
    (h : G.IsCoordinateChange x y PowerSeries.X) (T : (Over S)ᵒᵖ)
    (q : (FunctorToTypes.prod (⨆ n, G.nbhd n).toFunctor (yoneda.obj U)).obj T)
    (hq : x.app T q ^ 2 = 0) : y.app T q = x.app T q := by
  rw [h T q 1 hq, Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.coeff_zero_X,
    PowerSeries.coeff_one_X, map_zero, map_one, zero_mul, one_mul, zero_add, pow_one]

/-- The series `x²` changes `x` into `x²` wherever `x³ = 0`. Catches a truncation capped at order
one (the condition imposed only where `x² = 0`).
Catalogue: ht-not-change-of-coordinates-for-a-formal-group. -/
theorem IsCoordinateChange.app_eq_sq_of_X_sq {U : Over S} {x y : G.FunctionOver U}
    (h : G.IsCoordinateChange x y (PowerSeries.X ^ 2)) (T : (Over S)ᵒᵖ)
    (q : (FunctorToTypes.prod (⨆ n, G.nbhd n).toFunctor (yoneda.obj U)).obj T)
    (hq : x.app T q ^ 3 = 0) : y.app T q = x.app T q ^ 2 := by
  rw [h T q 2 hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, PowerSeries.coeff_X_pow]
  norm_num

/-- The series `0` is a change of coordinates from any function `x` to the zero function
(`y = 0(x)`). Catches the reversed direction `x = f(y)`, which fails for `x = 1`.
Catalogue: ht-not-change-of-coordinates-for-a-formal-group. -/
theorem isCoordinateChange_zero {U : Over S} (x : G.FunctionOver U) :
    G.IsCoordinateChange x (G.zeroFunction U) 0 := by
  intro T q N _
  symm
  simp [zeroFunction]

end FormalGroup

end AlgebraicGeometry.Scheme

namespace FormalGroup

/-- The automorphism `[-1](x) = -x` of the additive formal group law `x + y`. -/
noncomputable def negIso (R : Type*) [CommRing R] :
    FormalGroup.Iso (FormalGroup.𝔾ₐ (R := R)) (FormalGroup.𝔾ₐ (R := R)) :=
  have hs {σ : Type} (a : MvPowerSeries σ R) (ha : MvPowerSeries.constantCoeff a = 0) :
      (-PowerSeries.X : PowerSeries R).subst a = -a := by
    have h := PowerSeries.HasSubst.of_constantCoeff_zero ha
    rw [← PowerSeries.coe_substAlgHom h, map_neg, PowerSeries.coe_substAlgHom h,
      PowerSeries.subst_X h]
  have hc : (-PowerSeries.X : PowerSeries R).constantCoeff = 0 := by simp
  have hX : MvPowerSeries.HasSubst fun i : Fin 2 =>
      (-PowerSeries.X : PowerSeries R).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      rw [hs _ (MvPowerSeries.constantCoeff_X i), map_neg, MvPowerSeries.constantCoeff_X,
        neg_zero]
  have hm : (-PowerSeries.X : PowerSeries R).subst (FormalGroup.𝔾ₐ (R := R)).toPowerSeries =
      (FormalGroup.𝔾ₐ (R := R)).toPowerSeries.subst fun i : Fin 2 =>
        (-PowerSeries.X : PowerSeries R).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) := by
    rw [hs _ FormalGroup.𝔾ₐ.zero_constantCoeff, FormalGroup.𝔾ₐ_toPowerSeries,
      MvPowerSeries.subst_add hX]
    simp only [MvPowerSeries.subst_X hX]
    rw [hs _ (MvPowerSeries.constantCoeff_X 0), hs _ (MvPowerSeries.constantCoeff_X 1), neg_add]
  ⟨-PowerSeries.X, -PowerSeries.X, hc, hc, by rw [hs _ hc, neg_neg], by rw [hs _ hc, neg_neg],
    hm, hm⟩

/-- Non-instance: `M_fgl` is not a sheaf of sets. Over an affine `X` with `2 ≠ 0` in `Γ(X)`, the
additive law `x + y` has the automorphism `[-1](x) = -x ≠ x` in the fibre `fgl(Γ(X))`. Catches
discrete fibres (the isomorphisms of formal group laws forgotten).
Catalogue: ht-def-moduli-prestack-of-formal-group-laws. -/
theorem moduliPrestack_exists_ne_id (X : AffineScheme.{u})
    (h2 : (2 : AffineScheme.Γ.obj (op X)) ≠ 0) :
    ∃ (x : FormalGroup.moduliPrestack.obj (.mk (op X))) (e : x ⟶ x), e ≠ 𝟙 x := by
  refine ⟨(⟨FormalGroup.𝔾ₐ⟩ : FGL (AffineScheme.Γ.obj (op X))), negIso _, fun h => h2 ?_⟩
  have h1 : PowerSeries.coeff 1 (-PowerSeries.X : PowerSeries (AffineScheme.Γ.obj (op X))) =
      PowerSeries.coeff 1 PowerSeries.X :=
    congrArg (fun e : FormalGroup.Iso _ _ => PowerSeries.coeff 1 e.hom) h
  rw [map_neg, PowerSeries.coeff_one_X] at h1
  rw [← one_add_one_eq_two, ← sub_neg_eq_add, h1, sub_self]

/-- Each fibre `M_fgl(Spec A) = fgl(A)` is a groupoid. Catches fibres of all (not necessarily
invertible) homomorphisms of formal group laws.
Catalogue: ht-def-moduli-prestack-of-formal-group-laws. -/
theorem moduliPrestack_isGroupoid (X : AffineScheme.{u}) :
    IsGroupoid (FormalGroup.moduliPrestack.obj (.mk (op X))) :=
  show IsGroupoid (FGL (AffineScheme.Γ.obj (op X))) from inferInstance

/-- Characterisation: `Λ(R)` is the set of series `a₀ x + a₁ x² + ⋯` with `a₀` a unit. Catches a
group of strict coordinate changes only (`a₀ = 1`), or one allowing a constant term.
Catalogue: ht-def-action-of-the-coordinate-change-group-scheme-on-formal-group. -/
theorem exists_coordChangeGroup_iff {R : Type u} [CommRing R] (f : PowerSeries R) :
    (∃ g : PowerSeries.coordChangeGroup.obj (CommRingCat.of R), g.val.toPowerSeries = f) ↔
      f.constantCoeff = 0 ∧ IsUnit (PowerSeries.coeff 1 f) := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g.val.constantCoeff_eq_zero,
      IsUnit.of_mul_eq_one (PowerSeries.coeff 1 g.inv.toPowerSeries) ?_⟩
    rw [← PowerSeries.coeff_one_subst_eq_mul _ _ g.inv.constantCoeff_eq_zero]
    exact (congrArg (fun h : PowerSeries.CoordSubstMonoid R =>
      PowerSeries.coeff 1 h.toPowerSeries) g.val_inv).trans PowerSeries.coeff_one_X
  · rintro ⟨hf, hu⟩
    exact ⟨⟨⟨f, hf⟩, ⟨_, PowerSeries.constantCoeff_substInvOfIsUnit f hu⟩,
      PowerSeries.CoordSubstMonoid.ext (PowerSeries.subst_substInvOfIsUnit_right f hf hu),
      PowerSeries.CoordSubstMonoid.ext (PowerSeries.subst_substInvOfIsUnit_left f hf hu)⟩, rfl⟩

/-- `2x` is not invertible under composition over `ℤ`, i.e. not in `Λ(ℤ)`. Catches a
group containing every series without constant term, not only those with `a₀` a unit.
Catalogue: ht-def-action-of-the-coordinate-change-group-scheme-on-formal-group. -/
theorem not_exists_coordChangeGroup_two_smul_X :
    ¬ ∃ g : PowerSeries.coordChangeGroup.obj (CommRingCat.of ℤ),
      g.val.toPowerSeries = (2 : ℤ) • PowerSeries.X := by
  intro h
  obtain ⟨-, hu⟩ := (exists_coordChangeGroup_iff _).mp h
  rw [map_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one, Int.isUnit_iff] at hu
  omega

/-- `f ∈ Λ(R)` carries `F` to an isomorphic formal group law, `f` itself being an isomorphism
`F ⟶ f · F` in `fgl(R)`. Catches a trivial action `F ↦ F` (then `f` would have to be an
endomorphism of every `F`) and the inverse action `F ↦ f⁻¹(F(f x, f y))`.
Catalogue: ht-def-action-of-the-coordinate-change-group-scheme-on-formal-group. -/
theorem FGL.exists_iso_coordChange {R : Type*} [CommRing R]
    (f : (PowerSeries.CoordSubstMonoid R)ˣ) (F : FGL R) :
    ∃ e : F ⟶ F.coordChange f, FormalGroup.Iso.hom e = f.val.toPowerSeries :=
  ⟨F.transportIso _ _ _, rfl⟩

end FormalGroup

namespace PowerSeries.CoordSubstMonoid

/-- `x²`, a series without constant term over `ℤ`. -/
noncomputable def xSq : CoordSubstMonoid ℤ := ⟨X ^ 2, by simp⟩

/-- `2x`, a series without constant term over `ℤ`. -/
noncomputable def twoX : CoordSubstMonoid ℤ := ⟨C 2 * X, by simp⟩

/-- The product is composition `f * g = f(g(x))`, so `x² * 2x = (2x)² = 4x²`. Catches the
opposite order `f * g = g(f(x))`, which gives `2x²`.
Catalogue: ht-def-action-of-the-coordinate-change-group-scheme-on-formal-group. -/
theorem xSq_mul_twoX : (xSq * twoX).toPowerSeries = C 4 * X ^ 2 := by
  show (X ^ 2 : PowerSeries ℤ).subst (C 2 * X) = _
  have h : HasSubst (C 2 * X : PowerSeries ℤ) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [← coe_substAlgHom h, map_pow, coe_substAlgHom h, subst_X h, mul_pow, ← map_pow]
  norm_num

end PowerSeries.CoordSubstMonoid
