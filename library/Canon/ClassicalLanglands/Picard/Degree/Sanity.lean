import Canon.ClassicalLanglands.Curve.RationalSection.Sanity
import Canon.ClassicalLanglands.Picard.Degree
import Canon.ClassicalLanglands.Picard.IdealModule.Sanity
import Canon.ClassicalLanglands.Picard.LineBundle.Sanity
import Canon.ClassicalLanglands.Picard.Rigidified.Sanity
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.PointTranslate
import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalDuality
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Order
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DegreeZeroPicard
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.DegreeAdd
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Translation
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Coproduct
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.FurtherTheory.ProjectiveLine.Cohomology
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CurveDivisorClasses
import Canon.Lemmas.FurtherNotions.EllipticCurve.FibreDegree
import Canon.Lemmas.FurtherNotions.EllipticCurve.Singular
import Canon.Lemmas.FurtherNotions.IntegralCurve.Powers
import Canon.Lemmas.FurtherNotions.LineRiemannRoch
import Canon.Lemmas.FurtherNotions.SectionDegree
import Canon.Lemmas.StatementNotions.AmpleGenerator.ProjectiveLine

/-!
# Degrees of line bundles and families of given degree: tests

On a smooth projective curve over an algebraically closed field the modules of degree `d` are those
isomorphic to the sheaf `L(D)` of a divisor `D` of degree `d`, and the line bundles `L` with
`dim H⁰(L) - dim H¹(L) = d + 1 - g`. The structure sheaf has degree `0` and no other, the ideal of
a closed point degree `-1` and no other, and the canonical bundle degree `2g - 2`; degrees add
under tensor products. On the projective line the degree determines a line bundle. The formal disc,
which is not complete, attributes no degree.

On a proper integral curve, singular or not, the degree is the leading coefficient of `χ(Lⁿ)`. On
nodal and cuspidal cubics the ideal of the zeros of `x` has degree `-2`.

Families over the ground field with fibre degree `d` have degree `d`; for a point over the base
every family has fibre degree `0` and no other, so `Pic^d` is empty for `d ≠ 0` and `Pic^0` is
inhabited. For a pointed curve the ideal of the point has fibre degree `-1` over every parameter
scheme, and the pieces `Pic^d` are inhabited, disjoint and isomorphic.
-/

section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace AlgebraicSet Opposite

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}}

/-- A non-zero section lives on a non-empty open set. -/
theorem nonempty_of_section_ne_zero {L : Y.Modules} {U : Y.Opens} {s : Γ(L, U)} (hs : s ≠ 0) :
    Nonempty U := by
  by_contra h
  exact hs (TopCat.Presheaf.section_ext ⟨L.presheaf, L.isSheaf⟩ U s 0
    fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim)

/-- A line bundle with a non-zero section has at most one degree. -/
theorem HasLineDegree.unique {K : Type u} [Field K] {f : Y ⟶ Spec (.of K)} {L : Y.Modules} {d d' : ℤ}
    (h : L.HasLineDegree f d) (h' : L.HasLineDegree f d') {U : Y.Opens} {s : Γ(L, U)} (hs : s ≠ 0) :
    d = d' := by
  obtain ⟨_, _, _, hd⟩ := h
  obtain ⟨_, _, _, hd'⟩ := h'
  exact (hd U s hs).symm.trans (hd' U s hs)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.PowerSeriesSpec

open Scheme.Modules

variable (k : Type u) [Field k]

local instance : Nonempty (⊤ : (disc k).Opens) := ⟨⟨IsLocalRing.closedPoint (PowerSeries k), trivial⟩⟩

/-- On the formal disc the sections `1` and `T` have degrees `0` and `1`, so the structure sheaf
has no degree. -/
theorem not_hasDegree_unit_disc (d : ℤ) :
    ¬ Scheme.Modules.HasLineDegree (discToBase k k) (unitModule (disc k)) d := by
  rintro ⟨_, _, _, hd⟩
  have h0 : sectionDegree (unitModule (disc k)) (discToBase k k) (toUnitSection (1 : Γ(disc k, ⊤)))
      = d := hd ⊤ _ fun h ↦ one_ne_zero (α := Γ(disc k, ⊤)) h
  have h1 : sectionDegree (unitModule (disc k)) (discToBase k k) (toUnitSection (coord k)) = d :=
    hd ⊤ _ fun h ↦ coord_ne_zero k h
  rw [sectionDegree_one] at h0
  rw [sectionDegree_coord, Module.finrank_self] at h1
  omega

end AlgebraicGeometry.PowerSeriesSpec

namespace ClassicalLanglands.CurveBridge

open AlgebraicGeometry Scheme.Modules

/-- A module has at most one degree. -/
theorem hasDegree_unique {K : Type u} [Field K] {Y : Scheme.{u}} {f : Y ⟶ Spec (.of K)}
    {L : Y.Modules} {d d' : ℤ} (h : HasLineDegree f L d) (h' : HasLineDegree f L d') : d = d' := by
  obtain ⟨_, _, hL, -⟩ := id h
  have := Module.nontrivial_of_finrank_pos (R := Y.functionField) (M := GenericFibre L) (by
    rw [(LanglandsSpectral.RankOne.hasLineFrames_of_isInvertible hL).finrank_eq_one]
    exact one_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : GenericFibre L)
  obtain ⟨U, _, s, rfl⟩ := exists_toFibre_eq_of_fibre v
  exact h.unique h' (s := s) fun h0 ↦ hv (by rw [h0, map_zero])

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsIntegral X] [IsSmoothProjectiveCurve f] [IsLocallyNoetherian X]

/-- The structure sheaf of a curve has degree zero. -/
theorem hasDegree_unit : HasLineDegree f (unitModule X) 0 := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  refine ⟨‹_›, ‹_›, isInvertible_unit X, fun U s hs ↦ ?_⟩
  have := nonempty_of_section_ne_zero hs
  rw [sectionDegree_eq_finsum_place f]
  rw [← CurveField.finsum_ord_eq_zero k (X.germToFunctionField U s)]
  refine finsum_congr fun P ↦ ?_
  obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
  rw [Equiv.symm_apply_apply]
  exact (orderAt_unit (g := s) hs (x : X)).trans (ord_toPlace f x _)

/-- The structure sheaf of a curve has no other degree. -/
theorem not_hasDegree_unit {d : ℤ} (hd : d ≠ 0) : ¬ HasLineDegree f (unitModule X) d := fun h ↦ by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  exact hd (h.unique (hasDegree_unit f) (s := toUnitSection (1 : Γ(X, ⊤)))
    fun h0 ↦ one_ne_zero (α := Γ(X, ⊤)) h0)

/-- The ideal of a closed point of a curve, the line bundle `O(-y)`, has degree `-1`. -/
theorem hasDegree_idealModule_closedPoint (y : closedPoints X) :
    HasLineDegree f (idealModule (X.fromSpecResidueField (y : X))) (-1) := by
  classical
  let _ := functionFieldAlgebra f
  have := isCurveField f
  let i := X.fromSpecResidueField (y : X)
  obtain ⟨⟨V, _, t, g, hyV, ht, htg, hord⟩, ⟨V₀, t₀, hV₀, ht₀, ht₀1⟩⟩ :=
    exists_frames_idealModule_closedPoint f y
  refine ⟨‹_›, ‹_›, isInvertible_idealModule_closedPoint f y, fun U s hs ↦ ?_⟩
  have := nonempty_of_section_ne_zero hs
  let φ := idealModuleι i
  let a : Γ(X, U) := φ.app U s
  have ha : a ≠ 0 := fun h ↦ hs (idealModuleι_app_injective i U (h.trans (map_zero _).symm))
  let z := X.germToFunctionField U a
  have hz : z ≠ 0 := (map_ne_zero_iff _ (Scheme.germToFunctionField_injective X U)).2 ha
  -- the order of `s` in a frame
  have key : ∀ (W : X.Opens) [Nonempty W] (e : Γ(idealModule i, W)) (b : Γ(X, W)),
      (idealModule i).IsTrivializingSection e → φ.app W e = b → b ≠ 0 → ∀ x ∈ W,
        (idealModule i).orderAt s x = Scheme.ord z x - Scheme.ord (X.germToFunctionField W b) x := by
    intro W _ e b he heb hb x hx
    have := nonempty_inf (U := U) (V := W)
    obtain ⟨c, hc⟩ := (he (U ⊓ W) inf_le_right).2
      ((idealModule i).presheaf.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op s)
    dsimp only at hc
    have hnat : ∀ {A B : X.Opens} (h : B ≤ A) (q : Γ(idealModule i, A)),
        φ.app B ((idealModule i).presheaf.map (homOfLE h).op q) =
          X.presheaf.map (homOfLE h).op (φ.app A q) := fun h q ↦
      ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) q
    have hmul : c * X.presheaf.map (homOfLE (inf_le_right : U ⊓ W ≤ W)).op b =
        X.presheaf.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op a := by
      have h1 := ((φ.app_smul c _).symm.trans (congrArg (φ.app (U ⊓ W)) hc)).trans
        (hnat (inf_le_left : U ⊓ W ≤ U) s)
      refine Eq.trans ?_ h1
      exact congrArg (fun q ↦ c * q) ((congrArg _ heb.symm).trans (hnat inf_le_right e).symm)
    have hzc : X.germToFunctionField (U ⊓ W) c * X.germToFunctionField W b = z := by
      have h2 := congrArg (X.germToFunctionField (U ⊓ W)) hmul
      rwa [map_mul, germToFunctionField_map, germToFunctionField_map] at h2
    have hc' : X.germToFunctionField (U ⊓ W) c ≠ 0 := fun h ↦ hz (by rw [← hzc, h, zero_mul])
    have hb' : X.germToFunctionField W b ≠ 0 :=
      (map_ne_zero_iff _ (Scheme.germToFunctionField_injective X W)).2 hb
    rw [orderAt_eq _ ⟨W, e, hx, he, U ⊓ W, inf_le_left, inf_le_right, ‹_›, c,
      fun h ↦ hc' (by rw [h, map_zero]), hc.symm, rfl⟩, ← hzc, Scheme.ord_mul hc' hb',
      add_sub_cancel_right]
  have hg : g ≠ 0 := fun h ↦ by
    rw [h, map_zero, Scheme.ord_zero] at hord
    exact one_ne_zero hord.symm
  rw [sectionDegree_eq_finsum_place f]
  have hterm : ∀ P, (idealModule i).orderAt s ((placeEquiv f).symm P : X) =
      CurveField.ord P z + (if P = toPlace f y then -1 else 0) := by
    intro P
    obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
    rw [Equiv.symm_apply_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos (show placeEquiv f x = toPlace f x from rfl), key V t g ht htg hg _ hyV, hord,
        ord_toPlace f, sub_eq_add_neg]
      rfl
    · rw [if_neg (show ¬ placeEquiv f x = toPlace f y from
        fun h ↦ hxy ((placeEquiv f).injective h)), add_zero]
      have hx₀ : (x : X) ∈ V₀ := hV₀ _ fun h ↦ hxy (Subtype.ext h)
      have : Nonempty V₀ := ⟨⟨_, hx₀⟩⟩
      rw [key V₀ t₀ 1 ht₀ ht₀1 one_ne_zero _ hx₀, Scheme.ord_of_isUnit isUnit_one hx₀, sub_zero]
      exact ord_toPlace f x z
  rw [finsum_congr hterm, finsum_add_distrib (CurveField.finite_setOf_ord_ne_zero z)
    ((Set.finite_singleton (toPlace f y)).subset fun P hP ↦ by
      by_contra h
      exact hP (if_neg h)), CurveField.finsum_ord_eq_zero k z, zero_add,
    finsum_eq_single _ (toPlace f y) fun P hP ↦ if_neg hP, if_pos rfl]

/-- **The degree by divisors.** A module on a curve has degree `d` if and only if it is isomorphic
to the sheaf `L(D)` of a divisor `D` of degree `d`. -/
theorem hasDegree_iff_exists_divisor {L : X.Modules} {d : ℤ} :
    letI := functionFieldAlgebra f
    HasLineDegree f L d ↔ ∃ D : Place k X.functionField →₀ ℤ,
      Nonempty (L ≅ (divisorFamily f D).sheaf) ∧ CurveField.degree D = d := by
  let _ := functionFieldAlgebra f
  constructor
  · intro h
    obtain ⟨_, _, hL, hd⟩ := id h
    have hF := LanglandsSpectral.RankOne.hasLineFrames_of_isInvertible hL
    obtain ⟨v, hv⟩ : ∃ v : GenericFibre L, v ≠ 0 := by
      have := Module.nontrivial_of_finrank_pos (R := X.functionField) (M := GenericFibre L)
        (by rw [hF.finrank_eq_one]; exact one_pos)
      exact exists_ne 0
    obtain ⟨D, hD⟩ := exists_isDivisorOf (f := f) hF hv
    obtain ⟨hG, w, hw, hE⟩ := exists_isDivisorOf_divisorFamily f D
    refine ⟨D, nonempty_iso_of_isDivisorOf hF hG hv hw hD hE, ?_⟩
    obtain ⟨U, hU, s, hs⟩ := exists_toFibre_eq_of_fibre v
    have hs0 : s ≠ 0 := fun h0 ↦ hv (by rw [← hs, h0, map_zero])
    exact (FurtherNotions.sectionDegree_eq_degree f hF hv hD hs0).symm.trans (hd U s hs0)
  · rintro ⟨D, ⟨e⟩, rfl⟩
    obtain ⟨hG, w, hw, hE⟩ := exists_isDivisorOf_divisorFamily f D
    exact HasLineDegree.of_iso ⟨‹_›, ‹_›, hG.isLocallyFreeOfRank.isInvertible,
      fun _ _ hs ↦ FurtherNotions.sectionDegree_eq_degree f hG hw hE hs⟩ e.symm

/-- **Riemann–Roch.** On a curve of genus `g` the modules of degree `d` are the line bundles `L`
with `dim H⁰(L) - dim H¹(L) = d + 1 - g`. -/
theorem hasDegree_iff_eulerCharacteristic [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] {L : X.Modules} {d : ℤ} :
    HasLineDegree f L d ↔ L.IsInvertible ∧
      (Module.finrank k (cohomologyModule f L 0) : ℤ) - Module.finrank k (cohomologyModule f L 1) =
        d + 1 - Module.finrank k (cohomologyModule f (structureModule X) 1) := by
  constructor
  · rintro ⟨_, _, hL, hd⟩
    have hF := LanglandsSpectral.RankOne.hasLineFrames_of_isInvertible hL
    have := Module.nontrivial_of_finrank_pos (R := X.functionField) (M := GenericFibre L)
      (by rw [hF.finrank_eq_one]; exact one_pos)
    obtain ⟨v, hv⟩ := exists_ne (0 : GenericFibre L)
    obtain ⟨U, _, s, rfl⟩ := exists_toFibre_eq_of_fibre v
    have hs : s ≠ 0 := fun h0 ↦ hv (by rw [h0, map_zero])
    exact ⟨hL, by rw [FurtherNotions.finrank_sub_finrank_eq_sectionDegree_add f hF hs, hd U s hs]⟩
  · rintro ⟨hL, h⟩
    refine ⟨‹_›, ‹_›, hL, fun U s hs ↦ ?_⟩
    have := FurtherNotions.finrank_sub_finrank_eq_sectionDegree_add f
      (LanglandsSpectral.RankOne.hasLineFrames_of_isInvertible hL) hs
    linarith

/-- Degrees add under tensor products. -/
theorem hasDegree_tensorObj {L M : X.Modules} {d e : ℤ} (hL : HasLineDegree f L d)
    (hM : HasLineDegree f M e) : HasLineDegree f (tensorObj L M) (d + e) := by
  let _ := functionFieldAlgebra f
  have key : ∀ {N : X.Modules} {n : ℤ}, HasLineDegree f N n → N.IsInvertible ∧ HasLineFrames N ∧
      ∃ v : GenericFibre N, v ≠ 0 ∧ ∃ D, IsDivisorOf f N v D ∧ CurveField.degree D = n :=
    fun {N n} h ↦ by
      obtain ⟨_, _, hN, -⟩ := id h
      have hF := LanglandsSpectral.RankOne.hasLineFrames_of_isInvertible hN
      obtain ⟨D, ⟨i⟩, rfl⟩ := (hasDegree_iff_exists_divisor f).1 h
      obtain ⟨-, w, hw, hE⟩ := exists_isDivisorOf_divisorFamily f D
      exact ⟨hN, hF, _, (fibreEquiv i.symm).map_ne_zero_iff.2 hw, D, hE.map i.symm, rfl⟩
  obtain ⟨hL', hF, v, hv, D, hD, rfl⟩ := key hL
  obtain ⟨hM', hG, w, hw, E, hE, rfl⟩ := key hM
  obtain ⟨x, hx, hDE⟩ := exists_isDivisorOf_tensorObj hF hG hv hw hD hE
  refine ⟨‹_›, ‹_›, hL'.tensorObj hM', fun _ _ hs ↦ ?_⟩
  rw [FurtherNotions.sectionDegree_eq_degree f (hF.tensorObj hG) hx hDE hs, CurveField.degree,
    Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl]
  rfl

/-- The canonical bundle of a curve of genus `g` has degree `2g - 2`. -/
theorem hasDegree_canonicalBundle [CharZero k] [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] :
    HasLineDegree f (Scheme.canonicalBundle f)
      (2 * Module.finrank k (cohomologyModule f (structureModule X) 1) - 2) := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  obtain ⟨η, hη, v, hv, hD⟩ := exists_isDivisorOf_canonicalBundle f
  refine ⟨‹_›, ‹_›, (hasLineFrames_canonicalBundle f).isLocallyFreeOfRank.isInvertible,
    fun _ _ hs ↦ ?_⟩
  rw [FurtherNotions.sectionDegree_eq_degree f (hasLineFrames_canonicalBundle f) hv hD hs,
    CurveField.degree_formDivisor hη, ← finrank_cohomology_unit_one f]

/-- The ideal of a closed point has no degree other than `-1`. -/
theorem not_hasDegree_idealModule_closedPoint (y : closedPoints X) {d : ℤ} (hd : d ≠ -1) :
    ¬ HasLineDegree f (idealModule (X.fromSpecResidueField (y : X))) d := fun h ↦
  hd (hasDegree_unique h (hasDegree_idealModule_closedPoint f y))

/-- On the projective line the canonical bundle has degree `-2`. -/
theorem hasDegree_canonicalBundle_projectiveLine (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] :
    HasLineDegree (projectiveLine k).hom (Scheme.canonicalBundle (projectiveLine k).hom) (-2) := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  have := this.connectedSpace
  have := isIntegral_of_connected (projectiveLine k).hom
  have : IsLocallyNoetherian (projectiveLine k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
  let _ := HasDerivedCategory.standard (projectiveLine k).left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have : Subsingleton (cohomologyModule (projectiveLine k).hom
      (structureModule (projectiveLine k).left) 1) :=
    projectiveLine.subsingleton_cohomology_one_unit k
  have h := hasDegree_canonicalBundle (projectiveLine k).hom
  rwa [Module.finrank_zero_of_subsingleton] at h

/-- **The projective line.** The modules of degree `d` on the projective line form exactly one
isomorphism class. -/
theorem exists_hasDegree_iff_projectiveLine (k : Type u) [Field k] [IsAlgClosed k] (d : ℤ) :
    ∃ L : (projectiveLine k).left.Modules,
      ∀ M, HasLineDegree (projectiveLine k).hom M d ↔ Nonempty (M ≅ L) := by
  let f := (projectiveLine k).hom
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  have := this.connectedSpace
  have := isIntegral_of_connected f
  have : IsLocallyNoetherian (projectiveLine k).left := LocallyOfFiniteType.isLocallyNoetherian f
  let _ := HasDerivedCategory.standard (projectiveLine k).left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have aux (a b : ℤ) : ∃ d : ℤ, a = d + 1 - b := ⟨a + b - 1, by ring⟩
  have hex (c : Scheme.LineClass (projectiveLine k).left) : ∃ d : ℤ, ∀ M hM,
      Scheme.LineClass.mk M hM = c → HasLineDegree f M d := by
    obtain ⟨M, hM, rfl⟩ := Scheme.LineClass.mk_surjective c
    obtain ⟨d, hd⟩ := aux _ _
    exact ⟨d, fun N hN h ↦ ((hasDegree_iff_eulerCharacteristic f).2 ⟨hM, hd⟩).of_iso
      (Scheme.LineClass.mk_eq_mk_iff.1 h.symm).some⟩
  choose φ hφ using hex
  let ψ : Scheme.LineClass (projectiveLine k).left →* Multiplicative ℤ :=
    MonoidHom.mk' (fun c ↦ .ofAdd (φ c)) fun c c' ↦ by
      obtain ⟨M, hM, rfl⟩ := Scheme.LineClass.mk_surjective c
      obtain ⟨N, hN, rfl⟩ := Scheme.LineClass.mk_surjective c'
      exact congrArg _ (hasDegree_unique (hφ _ _ (hM.tensorObj hN) rfl)
        (hasDegree_tensorObj f (hφ _ M hM rfl) (hφ _ N hN rfl)))
  obtain ⟨T, hT⟩ : ∃ T : Scheme.LineClass (projectiveLine k).left, Subgroup.zpowers T = ⊤ :=
    ⟨_, StatementNotions.zpowers_twist_one k⟩
  have hpow (n : ℤ) : φ (T ^ n) = n * φ T := congrArg Multiplicative.toAdd (map_zpow ψ T n)
  have key {M : (projectiveLine k).left.Modules} {e : ℤ} (hM : HasLineDegree f M e) :
      ∃ (h : M.IsInvertible) (n : ℤ), T ^ n = Scheme.LineClass.mk M h ∧ n * φ T = e := by
    obtain ⟨_, _, h, -⟩ := id hM
    obtain ⟨n, hn⟩ :=
      Subgroup.mem_zpowers_iff.1 (hT.ge (Subgroup.mem_top (Scheme.LineClass.mk M h)))
    exact ⟨h, n, hn, by rw [← hpow, hasDegree_unique (hφ _ M h hn.symm) hM]⟩
  obtain ⟨y⟩ := projectiveLine.nonempty_closedPoints k
  obtain ⟨-, m, -, hm⟩ := key (hasDegree_idealModule_closedPoint f y)
  obtain ⟨L, hL, hc⟩ := Scheme.LineClass.mk_surjective (T ^ (-(d * m)))
  have hd : HasLineDegree f L d := by
    convert hφ _ L hL hc using 1
    rw [hpow]
    linear_combination d * hm
  refine ⟨L, fun M ↦ ⟨fun hM ↦ ?_, fun ⟨e⟩ ↦ hd.of_iso e.symm⟩⟩
  obtain ⟨h, n, hn, hn'⟩ := key hM
  refine Scheme.LineClass.mk_eq_mk_iff.1 (hn.symm.trans ((congrArg (T ^ ·) ?_).trans hc.symm))
  linear_combination n * hm - m * hn'

/-- On the projective line only the trivial line bundle has degree zero. -/
theorem hasDegree_zero_iff_projectiveLine {k : Type u} [Field k] [IsAlgClosed k]
    {L : (projectiveLine k).left.Modules} :
    HasLineDegree (projectiveLine k).hom L 0 ↔ Nonempty (L ≅ unitModule _) := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  have := this.connectedSpace
  have := isIntegral_of_connected (projectiveLine k).hom
  have : IsLocallyNoetherian (projectiveLine k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
  obtain ⟨M, hM⟩ := exists_hasDegree_iff_projectiveLine k 0
  obtain ⟨e⟩ := (hM _).1 (hasDegree_unit (projectiveLine k).hom)
  exact (hM L).trans ⟨fun ⟨i⟩ ↦ ⟨i ≪≫ e.symm⟩, fun ⟨i⟩ ↦ ⟨i ≪≫ e⟩⟩

end ClassicalLanglands.CurveBridge

namespace AlgebraicGeometry

open Scheme.Modules (unitModule)

section Singular

open Scheme.Modules FurtherNotions FurtherNotions.WeierstrassScheme

variable {K : Type u} [Field K] {Y : Scheme.{u}} {q : Y ⟶ Spec (.of K)}

/-- **The degree as a leading coefficient.** On a proper integral curve over a field, singular or
not, that two affine open sets cover, a line bundle `L` has degree `d` exactly when the Euler
characteristics of its powers are `χ(Lⁿ) = n d + c` for some `c`. -/
theorem hasLineDegree_iff_leadingCoefficient [IsIntegral Y] [IsProper q] {U₀ U₁ : Y.Opens}
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤)
    [Nonempty (U₀ ⊓ U₁ : Y.Opens)] (hdim : ∀ y : Y, Order.coheight y ≤ 1)
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of K))]
    {L : Y.Modules} {d : ℤ} :
    HasLineDegree q L d ↔ L.IsInvertible ∧ ∃ c : ℤ, ∀ n : ℕ,
      (Module.finrank K (cohomologyModule q (tensorPower L n) 0) : ℤ) -
        Module.finrank K (cohomologyModule q (tensorPower L n) 1) = n * d + c :=
  (IntegralCurve.hasLineDegree_iff_tensorPower h₀ h₁ hcov hdim).trans
    (and_congr_right fun _ ↦ ⟨fun h ↦ ⟨_, h⟩, fun ⟨c, h⟩ n ↦ (h n).trans
      (congrArg _ ((zero_add c).symm.trans ((congrArg (· + c) (zero_mul d).symm).trans
        (h 0).symm)))⟩)

/-- On such a curve the ideal of a finite subscheme `Spec B` that is locally given by one equation
has degree `-dim B`, also if it passes through singular points. -/
theorem hasLineDegree_idealModule_spec [IsIntegral Y] [IsProper q] {U₀ U₁ : Y.Opens}
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤)
    [Nonempty (U₀ ⊓ U₁ : Y.Opens)] (hdim : ∀ y : Y, Order.coheight y ≤ 1)
    {B : Type u} [CommRing B] [Algebra K B] {i : Spec (.of B) ⟶ Y} [IsClosedImmersion i]
    (hi : i ≫ q = Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (hI : (idealModule i).IsInvertible) :
    HasLineDegree q (idealModule i) (-Module.finrank K B) :=
  IntegralCurve.hasLineDegree_idealModule hi h₀ h₁ hcov hdim hI

/-- **Nodal and cuspidal cubics.** The cubic `y² = x³ + a x²` is not smooth at the origin, which is
the only zero of `x`, and the ideal of the zeros of `x` has degree `-2`. -/
theorem hasLineDegree_singularCubic (a : K) :
    let W : WeierstrassCurve.Projective K := ⟨0, a, 0, 0, 0⟩
    ¬ Smooth (structureMap W) ∧
      HasLineDegree (structureMap W) (idealModule (verticalDivisor W)) (-2) := by
  intro W
  refine ⟨not_smooth_structureMap W (x := 0) (y := 0) ?_ ?_, ?_⟩
  · simp [W, WeierstrassCurve.Affine.equation_iff]
  · simp [W, WeierstrassCurve.Affine.nonsingular_iff]
  · have h := hasLineDegree_verticalDivisor W (𝟙 _) (Category.id_comp _)
    rwa [Category.comp_id] at h

/-- On a family of cubics over a domain, whose fibres may be smooth, nodal or cuspidal, the ideal of
the zeros of `x` has degree `-2` on every fibre. -/
theorem hasFibreDegree_cubics {R : Type u} [CommRing R] [IsDomain R]
    (W : WeierstrassCurve.Projective R) (S : Over (Spec (.of R))) :
    HasFibreDegree (X := curve W) (S := S) ((Scheme.Modules.pullback (fst (curve W) S).left).obj
      (idealModule (verticalDivisor W))) (-2) :=
  hasFibreDegree_verticalDivisor W S

end Singular

/-- On a scheme with one point every line bundle has degree zero. -/
theorem hasDegree_zero_of_subsingleton {K : Type u} [Field K] {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [Subsingleton Y] (f : Y ⟶ Spec (.of K)) {L : Y.Modules}
    (hL : L.IsInvertible) : L.HasLineDegree f 0 := by
  refine ⟨‹_›, ‹_›, hL, fun U s _ ↦ finsum_eq_zero_of_forall_eq_zero fun x ↦ ?_⟩
  have hx : Order.coheight x ≠ 1 := by
    rw [Order.coheight_eq_zero.2 fun y _ ↦ le_of_eq (Subsingleton.elim y x)]
    exact zero_ne_one
  rw [Scheme.Modules.orderAt]
  split_ifs with hn
  · obtain ⟨V, t, -, -, W, hU, hV, _, a, -, -, hord⟩ := hn.choose_spec
    rw [← hord, Scheme.ord_eq_zero_of_coheight_neq_one hx, zero_mul]
  · exact zero_mul _

/-- A module which is not a line bundle, such as the zero module, has no degree. -/
theorem not_hasDegree_of_isZero {K : Type u} [Field K] {Y : Scheme.{u}} [Nonempty Y]
    (f : Y ⟶ Spec (.of K)) {L : Y.Modules} (hL : Limits.IsZero L) (d : ℤ) :
    ¬ L.HasLineDegree f d := fun ⟨_, _, h, _⟩ ↦
  Scheme.Modules.not_isInvertible_initial Y
    (h.of_iso (hL.isInitial.uniqueUpToIso Limits.initialIsInitial))

/-- Fibre degrees depend only on the isomorphism class. -/
theorem HasFibreDegree.iso_congr {B : Scheme.{u}} {X S : Over B} {L L' : (X ⊗ S).left.Modules}
    {d : ℤ} (h : HasFibreDegree L d) (e : L ≅ L') : HasFibreDegree L' d := fun K _ b s ↦
  (h K b s).of_iso ((Scheme.Modules.pullback (X ◁ s).left).mapIso e)

variable {B : Scheme.{u}}

/-- Over an empty parameter scheme every family has every fibre degree. -/
theorem hasFibreDegree_of_isEmpty {X S : Over B} [IsEmpty S.left] (L : (X ⊗ S).left.Modules)
    (d : ℤ) : HasFibreDegree L d := fun K _ _ s ↦
  have ⟨x⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
  isEmptyElim (s.left x)

/-- For a point over the base every line bundle has degree zero on the fibres. -/
theorem hasFibreDegree_point {S : Over B} (L : (𝟙_ (Over B) ⊗ S).left.LineBundle) :
    HasFibreDegree L.1 0 := fun K _ b s ↦ by
  let φ : (𝟙_ (Over B) ⊗ Over.mk b).left ⟶ Spec (CommRingCat.of K) :=
    (snd (𝟙_ (Over B)) (Over.mk b)).left
  have : IsIso φ := inferInstanceAs (IsIso ((Over.forget B).map (λ_ (Over.mk b)).hom))
  have : IsIntegral (𝟙_ (Over B) ⊗ Over.mk b).left :=
    have : Nonempty (𝟙_ (Over B) ⊗ Over.mk b).left :=
      Nonempty.map (fun x ↦ (inv φ) x) (inferInstanceAs (Nonempty (Spec (CommRingCat.of K))))
    isIntegral_of_isOpenImmersion φ
  have : IsLocallyNoetherian (𝟙_ (Over B) ⊗ Over.mk b).left :=
    isLocallyNoetherian_of_isOpenImmersion φ
  have : Subsingleton (𝟙_ (Over B) ⊗ Over.mk b).left :=
    (show Function.Injective φ from φ.homeomorph.injective).subsingleton
  exact hasDegree_zero_of_subsingleton φ (L.2.pullback _)

/-- Over a field point the trivial family has no fibre degree other than zero. -/
theorem not_hasFibreDegree_point {K : Type u} [Field K] (b : Spec (CommRingCat.of K) ⟶ B) {d : ℤ}
    (hd : d ≠ 0) : ¬ HasFibreDegree (S := Over.mk b)
      (unitModule (𝟙_ (Over B) ⊗ Over.mk b).left) d := fun h ↦ by
  have h' := (h K b (𝟙 _)).of_iso (Scheme.Modules.pullbackUnitIso _)
  have h0 := (hasFibreDegree_point (Scheme.LineBundle.trivial (𝟙_ (Over B) ⊗ Over.mk b).left) K b (𝟙 _)).of_iso
    (Scheme.Modules.pullbackUnitIso _)
  obtain ⟨hi, -⟩ := id h'
  have : Nonempty (⊤ : (𝟙_ (Over B) ⊗ Over.mk b).left.Opens) :=
    ⟨⟨genericPoint _, trivial⟩⟩
  exact hd (h'.unique h0
    (s := Scheme.Modules.toUnitSection (1 : Γ((𝟙_ (Over B) ⊗ Over.mk b).left, ⊤)))
    fun he ↦ one_ne_zero (α := Γ((𝟙_ (Over B) ⊗ Over.mk b).left, ⊤)) he)

/-- Every class in `Pic^d` has fibre degree `d`, whichever line bundle represents it. -/
theorem hasFibreDegree_of_mem_picardDegreeFunctor {X : Over B} (x : 𝟙_ (Over B) ⟶ X) (d : ℤ)
    {S : Over B} (q : (picardDegreeFunctor x d).obj (op S)) (L : RigidifiedLineBundle x S)
    (hL : q.1 = Quotient.mk'' L) : HasFibreDegree L.bundle.1 d := by
  obtain ⟨L', h, hd⟩ := q.2
  obtain ⟨e, -⟩ : L'.Isomorphic L := Quotient.exact (h.symm.trans hL)
  exact hd.iso_congr e

/-- For a point over the base `Pic^d` has no elements over a field point when `d ≠ 0`. -/
theorem isEmpty_picardDegreeFunctor_point {K : Type u} [Field K]
    (b : Spec (CommRingCat.of K) ⟶ B) {d : ℤ} (hd : d ≠ 0) :
    IsEmpty ((picardDegreeFunctor (𝟙 (𝟙_ (Over B))) d).obj (op (Over.mk b))) := by
  refine ⟨fun q ↦ not_hasFibreDegree_point b hd ?_⟩
  obtain ⟨L, hL, hLd⟩ := q.2
  refine hLd.iso_congr ?_
  let φ := (snd (𝟙_ (Over B)) (Over.mk b)).left
  let s := (sectionAlong (𝟙 (𝟙_ (Over B))) (Over.mk b)).left
  have hs : φ ≫ s = 𝟙 _ := by
    rw [← Over.comp_left, ← Over.id_left]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · exact toUnit_unique _ _
    · simp [sectionAlong]
  exact ((Scheme.Modules.pullbackComp φ s).app _ ≪≫ (Scheme.Modules.pullbackCongr hs).app _ ≪≫
    (Scheme.Modules.pullbackId _).app _).symm ≪≫
      (Scheme.Modules.pullback φ).mapIso L.rigidification ≪≫ Scheme.Modules.pullbackUnitIso φ

/-- For a point over the base the trivial bundle is a class in `Pic^0`. -/
theorem nonempty_picardDegreeFunctor_point (S : Over B) :
    Nonempty ((picardDegreeFunctor (𝟙 (𝟙_ (Over B))) 0).obj (op S)) :=
  ⟨⟨Quotient.mk'' ⟨Scheme.LineBundle.trivial _, Scheme.Modules.pullbackUnitIso _⟩, _, rfl,
    hasFibreDegree_point _⟩⟩

/-- A family over the ground field of a curve whose bundle is trivial has degree zero and no
other, and one whose bundle is the ideal of a rational point degree minus one and no other. -/
theorem eq_of_hasFibreDegree_curve {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} {d : ℤ}
    [IsSmoothProjectiveCurve (snd X (Over.mk (𝟙 (Spec (CommRingCat.of k))))).left]
    [IsIntegral (X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left]
    [IsLocallyNoetherian (X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left] :
    (HasFibreDegree (S := Over.mk (𝟙 _))
        (unitModule (X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left) d → d = 0) ∧
    ∀ y : closedPoints (X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left,
      HasFibreDegree (S := Over.mk (𝟙 _))
        (Scheme.Modules.idealModule ((X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left
          |>.fromSpecResidueField y.1)) d → d = -1 := by
  let f := (snd X (Over.mk (𝟙 (Spec (CommRingCat.of k))))).left
  have hw : (X ◁ 𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of k))))).left = 𝟙 _ := by
    rw [MonoidalCategory.whiskerLeft_id]
    exact Over.id_left _
  have key : ∀ {L : (X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left.Modules},
      HasFibreDegree (S := Over.mk (𝟙 _)) L d → L.HasLineDegree f d := fun h ↦
    (h k (𝟙 _) (𝟙 _)).of_iso
      ((Scheme.Modules.pullbackCongr hw).app _ ≪≫ (Scheme.Modules.pullbackId _).app _)
  have : Nonempty (⊤ : (X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left.Opens) :=
    ⟨⟨genericPoint _, trivial⟩⟩
  refine ⟨fun h ↦ (key h).unique (ClassicalLanglands.CurveBridge.hasDegree_unit f)
    (s := Scheme.Modules.toUnitSection
      (1 : Γ((X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left, ⊤)))
    fun he ↦ one_ne_zero (α := Γ((X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left, ⊤)) he,
    fun y h ↦ ?_⟩
  obtain ⟨⟨V, _, t, g, -, -, -, hord⟩, V₀, t₀, hV₀, -, h₀⟩ :=
    ClassicalLanglands.CurveBridge.exists_frames_idealModule_closedPoint f y
  have : Nonempty V₀ := ⟨⟨genericPoint _, hV₀ _ fun hη ↦ ?_⟩⟩
  · refine (key h).unique (ClassicalLanglands.CurveBridge.hasDegree_idealModule_closedPoint f y)
      (s := t₀) fun h0 ↦ ?_
    rw [h0, map_zero] at h₀
    exact one_ne_zero (α := Γ((X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left, V₀)) h₀.symm
  · rw [← hη, ClassicalLanglands.CurveBridge.ord_genericPoint] at hord
    exact zero_ne_one hord

/-- Degrees add in tensor products on the fibres of a family of curves, so that an `n`th power has
`n` times the degree. -/
theorem hasFibreDegree_tensorObj {k : Type u} [Field k] [IsAlgClosed k]
    {X S : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L L' : (X ⊗ S).left.LineBundle} {d e : ℤ} (h : HasFibreDegree L.1 d)
    (h' : HasFibreDegree L'.1 e) :
    HasFibreDegree (Scheme.Modules.tensorObj L.1 L'.1) (d + e) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  exact HasFibreDegree.tensorObj C h h' L.2 L'.2

/-- The structure sheaf of a family of curves has degree zero on every fibre. -/
theorem hasFibreDegree_unit_curve {k : Type u} [Field k] [IsAlgClosed k]
    {X S : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] :
    HasFibreDegree (Scheme.LineBundle.trivial (X ⊗ S).left).1 0 := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  exact hasFibreDegree_unit C

section Pointed

open ClassicalLanglands.Picard

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

/-- The ideal of a rational point, spread over any parameter scheme, is a line bundle of degree
minus one on every fibre, and over a non-empty scheme of no other. -/
theorem hasFibreDegree_idealModule_point (S : Over (Spec (CommRingCat.of k))) :
    HasFibreDegree ((Scheme.Modules.pullback (fst X S).left).obj
        (Scheme.Modules.idealModule x.left)) (-1) ∧
      ∀ d : ℤ, Nonempty S.left → HasFibreDegree ((Scheme.Modules.pullback (fst X S).left).obj
        (Scheme.Modules.idealModule x.left)) d → d = -1 := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let y' : Spec (CommRingCat.of k) ⟶ X.left := x.left
  have hI : (Scheme.Modules.idealModule x.left).IsInvertible :=
    DetCohomology.isInvertible_idealModule_point (y := y') (Over.w x)
  have key : HasFibreDegree ((Scheme.Modules.pullback (fst X S).left).obj
      (Scheme.Modules.idealModule x.left)) (-1) := fun K _ b s => by
    obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = b := ⟨_, Spec.map_preimage b⟩
    let := ψ.hom.toAlgebra
    let T : Over (Spec (CommRingCat.of k)) := specOver k K
    let M := (Scheme.Modules.pullback (X ◁ s).left).obj
      ((Scheme.Modules.pullback (fst X S).left).obj (Scheme.Modules.idealModule x.left))
    have hM : M.IsInvertible := (hI.pullback _).pullback _
    have hc : Scheme.LineClass.mk M hM =
        Scheme.LineClass.along (fst X T) (Scheme.LineClass.mk _ hI) := by
      refine ((Scheme.LineClass.pullback_mk _ (hI.pullback _)).symm.trans
        (congrArg (Scheme.LineClass.pullback (X ◁ s).left)
          (Scheme.LineClass.pullback_mk (fst X S).left hI).symm)).trans ?_
      change Scheme.LineClass.along (X ◁ s) (Scheme.LineClass.along (fst X S)
        (Scheme.LineClass.mk _ hI)) = _
      rw [Scheme.LineClass.along_along, whiskerLeft_fst]
      rfl
    change Scheme.Modules.HasLineDegree (snd X T).left M (-1)
    rw [C.hasLineDegree_iff ⟨M, hM⟩]
    have h := Autoduality.degreeHom_idealModule C hI K
    rw [← hc, Autoduality.degreeHom_mk] at h
    have := Multiplicative.ofAdd.injective h
    omega
  exact ⟨key, fun d ⟨q⟩ h => h.eq (hI.pullback _) q key⟩

/-- For a pointed curve every `Pic^d` has points over every scheme: the trivial class lies in
`Pic^0`, and some class in each degree. -/
theorem nonempty_picardDegreeFunctor_curve (d : ℤ) (S : Over (Spec (CommRingCat.of k))) :
    Nonempty ((picardDegreeFunctor x d).obj (op S)) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨L, -, hL, -⟩ := C.exists_hasFibreDegree (X := X) d
  have h := (exists_hasFibreDegree_classOf_iff x (surjective_app_snd_left x)
    ((Scheme.LineBundle.pullback (X ◁ toUnit S).left).obj L) d).2 (hL.pullback _)
  exact ⟨⟨_, h⟩⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Different degree pieces of a pointed curve are disjoint over a non-empty scheme. -/
theorem picardDegreeFunctor_disjoint {S : Over (Spec (CommRingCat.of k))} [Nonempty S.left]
    {d e : ℤ} (h : d ≠ e) (q : (picardDegreeFunctor x d).obj (op S))
    (q' : (picardDegreeFunctor x e).obj (op S)) : q.1 ≠ q'.1 := fun hq => by
  obtain ⟨L, hL, hd⟩ := q.2
  obtain ⟨L', hL', he⟩ := q'.2
  obtain ⟨θ⟩ := RigidifiedSanity.nonempty_iso_of_isomorphic
    (Quotient.exact' (hL.symm.trans (hq.trans hL')))
  exact h (HasFibreDegree.eq L'.bundle.2 (Classical.arbitrary _) (hd.iso_congr θ) he)

/-- The degree pieces of a pointed curve are isomorphic to one another. -/
theorem nonempty_picardDegreeFunctor_iso_curve (d : ℤ) :
    Nonempty (picardDegreeFunctor x d ≅ picardDegreeFunctor x 0) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  exact C.nonempty_picardDegreeFunctor_iso x d 0

/-- Rigidified classes are classes up to bundles from the parameter scheme: every line bundle of
fibre degree `d`, not only the constant families, is locally on `S` isomorphic to the bundle of
exactly one member of `Pic^d(S)`. -/
theorem existsUnique_mem_picardDegreeFunctor {S : Over (Spec (CommRingCat.of k))} {d : ℤ}
    (L : (X ⊗ S).left.LineBundle) (hL : HasFibreDegree L.1 d) :
    ∃! q : (picardDegreeFunctor x d).obj (op S), ∃ M : RigidifiedLineBundle x S,
      q.1 = Quotient.mk'' M ∧ IsLocallyIsoOverBase M.bundle.1 L.1 := by
  have hS := surjective_app_snd_left x
  refine ⟨⟨_, (exists_hasFibreDegree_classOf_iff x hS L d).2 hL⟩, ?_, fun q ⟨M, hM, he⟩ =>
    Subtype.ext (hM.trans ((classOf_bundle x hS M).symm.trans
      ((classOf_eq_classOf_iff x hS M.bundle L).2 he)))⟩
  obtain ⟨M, hM⟩ := Quotient.exists_rep (classOf x hS L)
  exact ⟨M, hM.symm, (classOf_eq_classOf_iff x hS M.bundle L).1 ((classOf_bundle x hS M).trans hM)⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Conversely every rigidified bundle of fibre degree `d` gives a member of `Pic^d`. -/
theorem exists_mem_picardDegreeFunctor {S : Over (Spec (CommRingCat.of k))} {d : ℤ}
    (M : RigidifiedLineBundle x S) (hM : HasFibreDegree M.bundle.1 d) :
    ∃ q : (picardDegreeFunctor x d).obj (op S), q.1 = Quotient.mk'' M :=
  ⟨⟨_, M, rfl, hM⟩, rfl⟩

end Pointed

end AlgebraicGeometry

end
