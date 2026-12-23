import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.LevelStructure
import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.Presentation.Sanity
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.TwoGonGeneralized
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart
import Canon.Lemmas.FurtherNotions.AbelianVariety.Connected
import Canon.Lemmas.FurtherNotions.EllipticCurve.Proper
import Canon.Lemmas.FurtherNotions.EllipticCurve.ProjectiveLine
import Canon.Lemmas.FurtherNotions.EllipticCurve.Universal
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.Data.ZMod.QuotientGroup

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

open scoped MonObj

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}}

/-- A field point of a nonzero base: `Spec (R/𝔪) → Spec R` for a maximal ideal `𝔪`. -/
theorem exists_fieldPoint [Nontrivial R] :
    ∃ (K : Type u) (_ : Field K), Nonempty (Spec (.of K) ⟶ Spec R) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  exact ⟨R ⧸ m, inferInstance, ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))⟩⟩

/-- Over a nonzero base, two distinct elements of `A` give distinct points of `G(R)`. -/
theorem LevelHom.toHom_injective {A : Type} [AddCommGroup A] {G : Over (Spec R)} [GrpObj G]
    [Nontrivial R] (l : LevelHom A G) : Function.Injective l.toHom := by
  obtain ⟨K, _, ⟨s⟩⟩ := exists_fieldPoint (R := R)
  intro a b h
  exact l.injective K s (by simp only [h])

/-- A `Γ₁(N)`-structure over a nonzero base with `N ≠ 1` is not the zero section: its point has
exact order `N`, not order `1`. -/
theorem LevelHom.gamma1_ne_one {N : ℕ} (hN : N ≠ 1) {G : Over (Spec R)} [GrpObj G]
    [Nontrivial R] (l : LevelHom (ZMod N) G) : l.toHom (Multiplicative.ofAdd 1) ≠ 1 := by
  intro h
  rw [← map_one l.toHom] at h
  have h1 : (1 : ZMod N) = 0 := ofAdd_eq_one.1 (l.toHom_injective h)
  rw [← Nat.cast_one, ZMod.natCast_eq_zero_iff, Nat.dvd_one] at h1
  exact hN h1

/-- A `Γ(N)`-structure over a nonzero base with `N ≠ 1` has two distinct basis points
`P = η(1, 0)` and `Q = η(0, 1)`. -/
theorem LevelHom.gamma_basis_ne {N : ℕ} (hN : N ≠ 1) {G : Over (Spec R)} [GrpObj G]
    [Nontrivial R] (l : LevelHom (ZMod N × ZMod N) G) :
    l.toHom (Multiplicative.ofAdd (1, 0)) ≠ l.toHom (Multiplicative.ofAdd (0, 1)) := by
  intro h
  have h1 := congrArg (fun x => (Multiplicative.toAdd x).1) (l.toHom_injective h)
  simp only [toAdd_ofAdd] at h1
  rw [← Nat.cast_one, ZMod.natCast_eq_zero_iff, Nat.dvd_one] at h1
  exact hN h1

/-- At every geometric point, a `Γ₀(N)`-structure has exactly `N` points. -/
theorem CyclicSubgroupScheme.card_points {N : ℕ} {G : Over (Spec R)} [GrpObj G]
    (C : CyclicSubgroupScheme N G) (K : Type u) [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Spec R) :
    Nat.card {x : Over.mk s ⟶ G // ∃ y, y ≫ C.incl = x.left} = N := by
  obtain ⟨g, hg, hx⟩ := C.cyclic K s
  rw [Nat.card_congr (Equiv.subtypeEquivRight hx), ← hg]
  exact Nat.card_zpowers g

/-- `M_ell(Γ)` lives over `ℤ[1/N]`: an object whose base has `N = 0` lies over the zero ring. -/
theorem EllipticCurve.WithLevel.subsingleton {Γ : ℕ → LevelType.{u}} {N : ℕ}
    (X : EllipticCurve.WithLevel Γ N) (h : (N : X.toTotal.R) = 0) : Subsingleton X.toTotal.R := by
  have hu := X.isUnit
  rw [h, isUnit_zero_iff] at hu
  exact subsingleton_of_zero_eq_one hu

/-- `M̄_ell(Γ)` lives over `ℤ[1/N]`: an object whose base has `N = 0` lies over the zero ring. -/
theorem DeligneRapoport.subsingleton {Γ : ℕ → LevelType.{u}} {N : ℕ}
    (X : DeligneRapoport Γ N) (h : (N : X.R) = 0) : Subsingleton X.R := by
  have hu := X.isUnit
  rw [h, isUnit_zero_iff] at hu
  exact subsingleton_of_zero_eq_one hu

/-- In `M̄_ell = M̄_ell(Γ₁(1))` every singular geometric fibre is a Néron `1`-gon: if
`C^sm(K̄) ≅ K̄ˣ × ℤ/n`, then `n = 1`. -/
theorem DeligneRapoport.gamma1_one_neron (X : DeligneRapoport LevelType.gamma1.{u} 1)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec X.R) {n : ℕ} (hn : 0 < n)
    (e : (Over.mk s ⟶ X.C.smoothLocus) ≃* Kˣ × Multiplicative (ZMod n)) : n = 1 := by
  let H : Subgroup (Over.mk s ⟶ X.C.smoothLocus) :=
    ((MonoidHom.snd _ _).comp e.toMonoidHom).ker
  have hpow : ∀ z : Multiplicative (ZMod n), z ^ n = 1 := fun z => by
    rw [← ofAdd_toAdd z, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  have hle : Subgroup.closure ((LevelType.gamma1 1).pts X.level (Over.mk s) ∪
      {x | ∀ m : ℕ, 0 < m → ∃ y, y ^ m = x}) ≤ H := by
    rw [Subgroup.closure_le]
    rintro x (⟨a, rfl⟩ | hx)
    · have ha : a = 1 := Subsingleton.elim _ _
      subst ha
      change (e (toUnit _ ≫ (show LevelHom (ZMod 1) _ from X.level).toHom 1)).2 = 1
      rw [map_one, MonObj.comp_one, map_one, Prod.snd_one]
    · obtain ⟨y, rfl⟩ := hx n hn
      change (e (y ^ n)).2 = 1
      rw [map_pow, Prod.pow_snd, hpow]
  rw [X.meets K s, top_le_iff] at hle
  have hmem : e.symm (1, Multiplicative.ofAdd 1) ∈ H := hle ▸ Subgroup.mem_top _
  change (e (e.symm _)).2 = 1 at hmem
  rw [MulEquiv.apply_symm_apply] at hmem
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by simpa using hmem
  rwa [ZMod.natCast_eq_zero_iff, Nat.dvd_one] at h1

/-- In `M̄_ell(Γ(N))` a singular geometric fibre with `C^sm(K̄) ≅ K̄ˣ × ℤ/n` has `n ∣ N`: the level
points are `N`-torsion and must surject onto the component group `ℤ/n`. -/
theorem DeligneRapoport.gamma_dvd {N : ℕ} (X : DeligneRapoport LevelType.gamma.{u} N)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec X.R) {n : ℕ} (hn : 0 < n)
    (e : (Over.mk s ⟶ X.C.smoothLocus) ≃* Kˣ × Multiplicative (ZMod n)) : n ∣ N := by
  let H : Subgroup (Over.mk s ⟶ X.C.smoothLocus) :=
    ((powMonoidHom N).comp ((MonoidHom.snd _ _).comp e.toMonoidHom)).ker
  have hpow : ∀ z : Multiplicative (ZMod n), z ^ n = 1 := fun z => by
    rw [← ofAdd_toAdd z, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  have hN : ∀ a : Multiplicative (ZMod N × ZMod N), a ^ N = 1 := fun a => by
    rw [← ofAdd_toAdd a, ← ofAdd_nsmul, ofAdd_eq_one]
    ext <;> simp only [nsmul_eq_mul, Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast,
      Prod.snd_natCast, ZMod.natCast_self, zero_mul, Prod.fst_zero, Prod.snd_zero]
  have hle : Subgroup.closure ((LevelType.gamma N).pts X.level (Over.mk s) ∪
      {x | ∀ m : ℕ, 0 < m → ∃ y, y ^ m = x}) ≤ H := by
    rw [Subgroup.closure_le]
    rintro x (⟨a, rfl⟩ | hx)
    · change (e (toUnit _ ≫ (show LevelHom (ZMod N × ZMod N) _ from X.level).toHom a)).2 ^ N = 1
      rw [← Prod.pow_snd, ← map_pow, ← MonObj.comp_pow, ← map_pow, hN, map_one, MonObj.comp_one,
        map_one, Prod.snd_one]
    · obtain ⟨y, rfl⟩ := hx n hn
      change (e (y ^ n)).2 ^ N = 1
      rw [map_pow, Prod.pow_snd, hpow, one_pow]
  rw [X.meets K s, top_le_iff] at hle
  have hmem : e.symm (1, Multiplicative.ofAdd 1) ∈ H := hle ▸ Subgroup.mem_top _
  change (e (e.symm _)).2 ^ N = 1 at hmem
  rw [MulEquiv.apply_symm_apply, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul, mul_one] at hmem
  exact (ZMod.natCast_eq_zero_iff N n).1 hmem

namespace EllipticCurve

/-- A supersingular curve (every coordinate reduces to a law of height `2`) over a base
with `R/p ≠ 0` is not ordinary. -/
theorem not_isOrdinary_of_height_two (p : ℕ) [hp : Fact p.Prime] (E : EllipticCurve R)
    [CharP (R ⧸ Ideal.span {(p : R)}) p]
    (h : ∀ c : E.Coordinate,
      (c.law.map (Ideal.Quotient.mk (Ideal.span {(p : R)}))).HasHeight p 2) :
    ¬ E.IsOrdinary p := by
  rintro ⟨c, hc⟩
  have := CharP.nontrivial_of_char_ne_one (R := R ⧸ Ideal.span {(p : R)}) hp.out.ne_one
  have h1 := (hc).2
  have h2 := (h c).1 (p ^ 1) (Nat.pow_lt_pow_right hp.out.one_lt one_lt_two)
  rw [h2] at h1
  exact not_isUnit_zero h1

/-- Degenerate case: if `p` is invertible in `R` (so `R/p = 0`), every curve with a coordinate
is ordinary. -/
theorem isOrdinary_of_isUnit (p : ℕ) [hp : Fact p.Prime] (E : EllipticCurve R)
    (hu : IsUnit (p : R)) (c : E.Coordinate) : E.IsOrdinary p := by
  refine ⟨c, fun {_} => ?_⟩
  exfalso
  have := CharP.nontrivial_of_char_ne_one (R := R ⧸ Ideal.span {(p : R)}) hp.out.ne_one
  have htop : Ideal.span {(p : R)} = ⊤ := Ideal.span_singleton_eq_top.2 hu
  exact not_subsingleton (R ⧸ Ideal.span {(p : R)}) (Ideal.Quotient.subsingleton_iff.2 htop)

/-- The ordinary locus lies over `ℤ_(p)`: no ordinary curve lives in characteristic `ℓ ≠ p`. -/
theorem Ordinary.not_charP (p : ℕ) [Fact p.Prime] (X : Ordinary.{u} p) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hne : ℓ ≠ p) : ¬ CharP X.obj.obj.R ℓ := by
  intro _
  have := CharP.nontrivial_of_char_ne_one (R := X.obj.obj.R) hℓ.ne_one
  have hu := X.obj.property ℓ hℓ hne
  rw [CharP.cast_eq_zero] at hu
  exact not_isUnit_zero hu

/-- Degenerate case: over a base in which `p` is a unit (e.g. a `ℚ`-algebra) every curve lies in
the ordinary locus, since no field of characteristic `p` maps to the base. -/
theorem LocalizedAt.ordinary_of_isUnit (p : ℕ) [hp : Fact p.Prime] (X : LocalizedAt.{u} p)
    (hu : IsUnit (p : X.obj.R)) : LocalizedAt.ordinary p X := by
  intro Y f _ _
  exfalso
  have := CharP.nontrivial_of_char_ne_one (R := Y.R) hp.out.ne_one
  have h := hu.map f.ring.hom
  rw [map_natCast, CharP.cast_eq_zero] at h
  exact not_isUnit_zero h

/-- Exclusion: a curve over a field of characteristic `p` all of whose coordinates reduce to
height `2` (a supersingular fibre) that maps to `X` excludes `X` from the ordinary locus. -/
theorem LocalizedAt.not_ordinary_of_height_two (p : ℕ) [Fact p.Prime] (X : LocalizedAt.{u} p)
    (Y : Total.{u}) (f : Y ⟶ X.obj) (hY : IsField Y.R) [CharP Y.R p]
    [CharP (Y.R ⧸ Ideal.span {(p : Y.R)}) p]
    (h : ∀ c : Y.E.Coordinate,
      (c.law.map (Ideal.Quotient.mk (Ideal.span {(p : Y.R)}))).HasHeight p 2) :
    ¬ LocalizedAt.ordinary p X :=
  fun hX => not_isOrdinary_of_height_two p Y.E h (hX Y f hY inferInstance)

end EllipticCurve

/-- The ordinary locus of `M̄_ell` contains the image of `Ordinary p`: a generalized elliptic curve
that restricts, over an isomorphism of bases and zero to zero, to an ordinary elliptic curve over a
`ℤ_(p)`-algebra lies in the ordinary locus. -/
theorem DeligneRapoport.ordinaryLocus_of_ordinary (p : ℕ) [Fact p.Prime]
    (Z : EllipticCurve.Ordinary.{u} p) (X : DeligneRapoport LevelType.gamma1.{u} 1)
    (e : X.R ≅ Z.obj.obj.R) (g : Z.obj.obj.E.obj.right.left ⟶ X.C.curve.left)
    (hg : IsPullback g Z.obj.obj.E.obj.right.hom X.C.curve.hom (Spec.map e.hom))
    (hg0 : Z.obj.obj.E.obj.hom.left ≫ g =
      Spec.map e.hom ≫ (η : 𝟙_ _ ⟶ X.C.smoothLocus).left ≫ X.C.incl.left) :
    DeligneRapoport.ordinaryLocus p X := by
  refine ⟨fun ℓ hℓ hne => by simpa only [map_natCast] using (Z.obj.property ℓ hℓ hne).map e.inv.hom,
    ?_⟩
  intro Y ψ f hf hf0 hY hp _
  have hψ : Spec.map (e.inv ≫ ψ) ≫ Spec.map e.hom = Spec.map ψ := by
    rw [← Spec.map_comp, Iso.hom_inv_id_assoc]
  have hs : IsPullback f Y.E.obj.right.hom X.C.curve.hom
      (Spec.map (e.inv ≫ ψ) ≫ Spec.map e.hom) := hψ ▸ hf
  have hY0 (W : EllipticCurve.Total.{u}) : W.E.obj.hom.left ≫ W.E.obj.right.hom = 𝟙 _ :=
    Over.w W.E.obj.hom
  refine Z.property Y ⟨e.inv ≫ ψ, _, hs.of_right' hg, ?_⟩ hY hp
  apply hg.hom_ext
  · rw [Category.assoc, IsPullback.lift_fst, hf0, Category.assoc, hg0, ← hψ, Category.assoc]
  · rw [Category.assoc, IsPullback.lift_snd, reassoc_of% hY0, Category.assoc, hY0]
    exact (Category.comp_id _).symm

/-- The ordinary locus of `M̄_ell` admits nodal fibres: a generalized elliptic curve over a
`ℤ_(p)`-algebra all of whose geometric fibres in characteristic `p` are singular (have a point
outside `C^sm`) lies in it. -/
theorem DeligneRapoport.ordinaryLocus_of_nodal (p : ℕ) [Fact p.Prime]
    (X : DeligneRapoport LevelType.gamma1.{u} 1)
    (hX : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → IsUnit (ℓ : X.R))
    (hnod : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharP K p] (s : Spec (.of K) ⟶ Spec X.R),
      ∃ x : Over.mk s ⟶ X.C.curve, ∀ y, y ≫ X.C.incl ≠ x) :
    DeligneRapoport.ordinaryLocus p X := by
  refine ⟨hX, fun Y ψ f _ _ hY hp hsm => ?_⟩
  let := hY.toField
  have : CharP (AlgebraicClosure Y.R) p :=
    charP_of_injective_algebraMap (algebraMap Y.R _).injective p
  obtain ⟨x, hx⟩ := hnod (AlgebraicClosure Y.R)
    (Spec.map (CommRingCat.ofHom (algebraMap Y.R (AlgebraicClosure Y.R))) ≫ Spec.map ψ)
  obtain ⟨y, hy⟩ := hsm (AlgebraicClosure Y.R) _ x
  exact absurd hy (hx y)

end AlgebraicGeometry

/-! ### Generalized elliptic curves -/

namespace ComplementaryLemmas.GeneralizedEllipticCurve

open AlgebraicGeometry

/-- **Elliptic curves over a field are generalized elliptic curves**, with smooth locus the whole
curve: their group law is commutative. -/
theorem exists_of_ellipticCurve {K : Type u} [Field K] (E : EllipticCurve (.of K)) :
    ∃ C : GeneralizedEllipticCurve (.of K),
      C.curve = E.obj.right ∧ C.smoothLocus = E.obj.right := by
  obtain ⟨C, hC, hC'⟩ := EllipticCurve.exists_generalized E
  have : IsProper C.smoothLocus.hom := hC' ▸ E.property.1
  have : GeometricallyConnected C.smoothLocus.hom := hC' ▸ E.property.2.2.1
  have := C.smooth
  have : Smooth C.smoothLocus.hom := SmoothOfRelativeDimension.smooth 1 _
  have := GeometricallyReduced.of_smooth C.smoothLocus.hom
  have := GeometricallyConnected.connectedSpace_of_subsingleton C.smoothLocus.hom
  have : GrpObj (Over.mk C.smoothLocus.hom) := C.grpObj
  have := FurtherNotions.AbelianVariety.geometricallyIntegral C.smoothLocus.hom
  exact ⟨{ C with isCommMonObj := isCommMonObj_of_isProper_of_geometricallyIntegral _ }, hC, hC'⟩

open FurtherNotions.WeierstrassScheme in
/-- **Example:** the plane cubic of a Weierstrass equation with nonzero discriminant, such as
`y² = x³ - x` over the rational numbers. -/
theorem exists_curve_eq {K : Type u} [Field K] (W : WeierstrassCurve.Projective K) [W.IsElliptic] :
    ∃ C : GeneralizedEllipticCurve (.of K), C.curve = curve W :=
  have ⟨C, hC, _⟩ := exists_of_ellipticCurve ⟨Under.mk (zeroSection W), isProper_structureMap W,
    smoothOfRelativeDimension_structureMap W, geometricallyConnected_structureMap W,
    exists_grpObj W⟩
  ⟨C, hC⟩

/-- **Example of a degenerate curve:** two projective lines that meet in two points, the Néron
polygon with two sides. -/
theorem exists_neronPolygon (K : Type u) [Field K] :
    ∃ C : GeneralizedEllipticCurve (.of K),
      Nat.card {x : Over.mk (𝟙 (Spec (.of K))) ⟶ C.curve // ¬∃ y, y ≫ C.incl = x} = 2 :=
  ⟨{ TwoGon.generalized K with }, TwoGon.card_singular⟩

/-- **The projective line is no generalized elliptic curve**: it is smooth, so it would be a group,
which the number of its points over a finite field excludes. -/
theorem curve_ne_projectiveLine (F : Type u) [Field F] [Finite F]
    (C : GeneralizedEllipticCurve (.of F)) : C.curve ≠ projectiveLine F := by
  intro h
  have hs : Smooth C.curve.hom := h ▸ projectiveLine.smooth_hom F
  have hr : ⊤ ≤ C.incl.left.opensRange :=
    (Scheme.Hom.opensRange_of_isIso (𝟙 C.curve.left)).ge.trans
      (C.le_opensRange (𝟙 _) (by rwa [Category.id_comp]))
  have : IsIso ((Over.forget _).map C.incl) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top C.incl.left (top_le_iff.1 hr)
  have := isIso_of_reflects_iso C.incl (Over.forget _)
  exact (FurtherNotions.ProjectiveLine.isEmpty_grpObj F).false
    (h ▸ GrpObj.ofIso (asIso C.incl))

/-- **No singular point is a cusp**: the completed local ring of a geometric fibre at a singular
point has zero divisors, while that of a cusp `y² = x³` is a domain. -/
theorem not_isDomain_completion {R : CommRingCat.{u}} (C : GeneralizedEllipticCurve R)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec R)
    (x : Over.mk s ⟶ C.curve) (hx : ¬∃ y, y ≫ C.incl = x) :
    let S := (pullback C.curve.hom s).presheaf.stalk (pullback.lift x.left (𝟙 _)
      (by simp only [Over.mk_left, Over.w, Over.mk_hom, Category.id_comp])
      (IsLocalRing.closedPoint K))
    ¬IsDomain (AdicCompletion (IsLocalRing.maximalIdeal S) S) := by
  intro S hS
  obtain h | ⟨n, -, -, -, -, h⟩ := C.fibre K s
  · exact hx (h x)
  obtain ⟨e⟩ := h x hx
  have := e.symm.toMulEquiv.isDomain _
  have hX (i j : Fin 2) (hij : i ≠ j) : (Ideal.Quotient.mk (Ideal.span {(MvPowerSeries.X 0 *
      MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)})) (MvPowerSeries.X i) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    intro hd
    have hj : MvPowerSeries.X j ∣ (MvPowerSeries.X 0 * MvPowerSeries.X 1 :
        MvPowerSeries (Fin 2) K) := by
      fin_cases j
      exacts [dvd_mul_right _ _, dvd_mul_left _ _]
    have := MvPowerSeries.X_dvd_iff.1 (hj.trans hd) (Finsupp.single i 1)
      (Finsupp.single_eq_of_ne hij.symm)
    rw [MvPowerSeries.coeff_index_single_self_X] at this
    exact one_ne_zero this
  refine mul_ne_zero (hX 0 1 zero_ne_one) (hX 1 0 one_ne_zero) ?_
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

end ComplementaryLemmas.GeneralizedEllipticCurve
