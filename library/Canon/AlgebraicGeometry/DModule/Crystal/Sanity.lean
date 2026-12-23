import Canon.AlgebraicGeometry.DModule.Crystal
import Canon.Lemmas.ComplementaryLemmas.Crystal.Formal
import Canon.Lemmas.ComplementaryLemmas.Crystal.Refinement
import Canon.Lemmas.ComplementaryLemmas.Crystal.Topology
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.FormalUnion
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Independence
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Line
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.NonNoetherian
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.TopForms
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

/-- The pair `(Spec R/I ⊂ Spec R)` over `X = Spec R/I` and `k = R`, with `j = 𝟙` (auxiliary). -/
def ThickeningPair.tautological (R : CommRingCat.{u}) (I : Ideal R) (hI : I.FG) :
    (Spec (CommRingCat.of (R ⧸ I))).ThickeningPair
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  ⟨R, 𝟙 R, I, 𝟙 _, inferInstance, inferInstance, hI,
    (Category.id_comp _).trans (congrArg Spec.map (Category.id_comp _).symm)⟩

/-- The dual numbers: `(ε) ⊂ ℚ[ε]` has `(ε)² = 0`, so `(Spec ℚ ⊂ Spec ℚ[ε])` is in `X_cr`.
Catalogue: rt-con-crystalline-site. -/
theorem ThickeningPair.isNilpotent_dualNumber :
    ThickeningPair.isNilpotent _ _ (ThickeningPair.tautological
      (CommRingCat.of (DualNumber ℚ)) (Ideal.span {DualNumber.eps})
      (Submodule.fg_span_singleton _)) :=
  ⟨2, ((Ideal.span_singleton_pow (DualNumber.eps : DualNumber ℚ) 2).trans (by
    rw [pow_two, DualNumber.eps_mul_eps, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]) :
      Ideal.span {(DualNumber.eps : DualNumber ℚ)} ^ 2 = 0)⟩

/-- `(2) ⊂ ℤ` is not nilpotent: `(Spec 𝔽₂ ⊂ Spec ℤ)` is not in `X_cr`.
Catalogue: rt-con-crystalline-site. -/
theorem ThickeningPair.not_isNilpotent_int_two :
    ¬ ThickeningPair.isNilpotent _ _
      (ThickeningPair.tautological (CommRingCat.of ℤ) (Ideal.span {2})
        (Submodule.fg_span_singleton _)) := by
  rintro ⟨n, hn⟩
  have h : (2 : ℤ) ^ n ∈ Ideal.span {(2 : ℤ)} ^ n :=
    Ideal.pow_mem_pow (Ideal.mem_span_singleton_self 2) n
  rw [show Ideal.span {(2 : ℤ)} ^ n = 0 from hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h
  exact pow_ne_zero n two_ne_zero h

/-- `O_cr(S, Ŝ) = O(Ŝ)`, not `O(S)`: at `(Spec ℚ ⊂ Spec ℚ[ε])` it has the nonzero `ε` with
`ε² = 0`.
Catalogue: rt-con-crystalline-site. -/
theorem crystallineStructurePresheaf_dualNumber :
    ∃ x : (crystallineStructurePresheaf _ _).obj (op (⟨ThickeningPair.tautological
      (CommRingCat.of (DualNumber ℚ)) (Ideal.span {DualNumber.eps}) (Submodule.fg_span_singleton _),
        ThickeningPair.isNilpotent_dualNumber⟩ : Crystalline _ _)), x ≠ 0 ∧ x * x = 0 :=
  ⟨(DualNumber.eps : DualNumber ℚ), fun h => by
    have h' := congrArg TrivSqZeroExt.snd h
    exact one_ne_zero (h' : (1 : ℚ) = 0), DualNumber.eps_mul_eps⟩

/-- The point `(Spec k, Spec k)` over `X = Spec k` (auxiliary). -/
def ThickeningPair.point (k : CommRingCat.{u}) : (Spec k).ThickeningPair (𝟙 _) :=
  ⟨k, 𝟙 k, ⊥, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ⊥)),
    HasRingHomProperty.Spec_iff.2
      (RingHom.QuasiFinite.of_finite (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)),
    HasRingHomProperty.Spec_iff.2 (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective),
    Submodule.fg_bot, by rw [Category.comp_id, Category.id_comp]⟩

/-- The point `(Spec k, Spec k)` of `X_cr` over `X = Spec k` (auxiliary). -/
def Crystalline.point (k : CommRingCat.{u}) : (Spec k).Crystalline (𝟙 _) :=
  ⟨ThickeningPair.point k, ⟨1, by rw [pow_one, Ideal.zero_eq_bot]; rfl⟩⟩

/-- Over `X = Spec k`, a morphism `T ⟶ (Spec k, Spec k)` of `X_cr` is unique when it exists: it
is a `k`-algebra map `k → O(Ŝ)`, i.e. the structure map. (On the absolute site, for `k` with a
nonzero derivation `δ`, `a ↦ a + δ(a) ε` would be a second map from the dual numbers.)
Catalogue: rt-con-crystalline-site. -/
theorem Crystalline.subsingleton_hom_point {k : CommRingCat.{u}} (T : (Spec k).Crystalline (𝟙 _)) :
    Subsingleton (T ⟶ Crystalline.point k) :=
  ⟨fun φ ψ => ObjectProperty.hom_ext _ (ThickeningPair.Hom.ext
    (((Category.id_comp _).symm.trans φ.hom.structureMap_comp).trans
      (ψ.hom.structureMap_comp.symm.trans (Category.id_comp _))))⟩

/-- Over `X = Spec k` with `k` a field, every object of `X_cr` maps to `(Spec k, Spec k)` (BD's
⸢automatically quasi-finite⸣: `O(S)` is finite over `k`, hence so is `O(Ŝ)`, `I` being finitely
generated and nilpotent); with `subsingleton_hom_point`, the point is terminal.
Catalogue: rt-con-crystalline-site. -/
theorem Crystalline.nonempty_hom_point (k : Type u) [Field k]
    (T : (Spec (CommRingCat.of k)).Crystalline (𝟙 _)) :
    Nonempty (T ⟶ Crystalline.point (CommRingCat.of k)) := by
  obtain ⟨⟨R, s, I, j, hq, ht, hfg, hj⟩, hI⟩ := T
  change IsNilpotent I at hI
  rw [Category.comp_id] at hj
  subst hj
  have hqf : (s ≫ CommRingCat.ofHom (Ideal.Quotient.mk I)).hom.QuasiFinite :=
    HasRingHomProperty.Spec_iff.1 hq
  let _ : Algebra k R := s.hom.toAlgebra
  have : Algebra.QuasiFinite k (R ⧸ I) := RingHom.quasiFinite_algebraMap.1 hqf
  have : Module.Finite k (R ⧸ I) := Module.Finite.of_quasiFinite
  have hk : RingHom.ker (Ideal.Quotient.mkₐ k I) = I := Ideal.ext fun x => by
    rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hker : RingHom.ker (Ideal.Quotient.mkₐ k I) ≤ _root_.nilradical R := by
    rw [hk]
    obtain ⟨N, hN⟩ := hI
    intro x hx
    refine mem_nilradical.2 ⟨N, ?_⟩
    have h := Ideal.pow_mem_pow hx N
    rwa [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at h
  have hfin : Module.Finite k R := Module.finite_of_surjective_of_ker_le_nilradical
    (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I) hker
    (hk.symm ▸ hfg)
  have hs : s.hom.Finite := hfin
  refine ⟨⟨s, Category.id_comp _, fun x hx => ?_, .of_finite hs, .of_finite hs, ?_⟩⟩
  · rw [Ideal.mem_bot.1 hx]
    exact Ideal.zero_mem _
  · exact (Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl)))

/-- Over `Spec ℚ`, `Spec ℚ[ε]` has exactly one morphism to the point: the unique `ℚ`-algebra map.
Catalogue: rt-con-crystalline-site. -/
theorem Crystalline.point_isTerminal_rat (T : (Spec (CommRingCat.of ℚ)).Crystalline (𝟙 _)) :
    Nonempty (Unique (T ⟶ Crystalline.point (CommRingCat.of ℚ))) :=
  let φ := Classical.choice (Crystalline.nonempty_hom_point ℚ T)
  ⟨⟨⟨φ⟩, fun ψ => (Crystalline.subsingleton_hom_point T).elim ψ φ⟩⟩

/-- `(x) ⊂ ℚ[[x]]` is `x`-adically complete: `(Spec ℚ ⊂ Spf ℚ[[x]])` is in `X̂_cr`.
Catalogue: rt-def-enlarged-category-x-cr-permitting-formal. -/
theorem ThickeningPair.isAdicComplete_powerSeries :
    ThickeningPair.isAdicComplete _ _ (ThickeningPair.tautological
      (CommRingCat.of (PowerSeries ℚ)) (Ideal.span {PowerSeries.X})
      (Submodule.fg_span_singleton _)) :=
  inferInstanceAs (IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) (PowerSeries ℚ))

/-- `(x) ⊂ ℚ[[x]]` is not nilpotent: `Spf ℚ[[x]]` is in `X̂_cr` but not in `X_cr`.
Catalogue: rt-def-enlarged-category-x-cr-permitting-formal. -/
theorem ThickeningPair.not_isNilpotent_powerSeries :
    ¬ ThickeningPair.isNilpotent _ _ (ThickeningPair.tautological
      (CommRingCat.of (PowerSeries ℚ)) (Ideal.span {PowerSeries.X})
      (Submodule.fg_span_singleton _)) := by
  rintro ⟨n, hn⟩
  have h : (PowerSeries.X : PowerSeries ℚ) ^ n ∈ Ideal.span {PowerSeries.X} ^ n :=
    Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n
  rw [show Ideal.span {(PowerSeries.X : PowerSeries ℚ)} ^ n = 0 from hn, Ideal.zero_eq_bot,
    Ideal.mem_bot] at h
  exact pow_ne_zero n PowerSeries.X_ne_zero h

/-- A nilpotent ideal is adically complete: every object of `X_cr` is an object of `X̂_cr` (the
object part of `Crystalline.toFormal`).
Catalogue: rt-def-enlarged-category-x-cr-permitting-formal. -/
theorem ThickeningPair.isAdicComplete_of_isNilpotent {k : CommRingCat.{u}} {X : Scheme.{u}}
    {π : X ⟶ Spec k} (T : X.ThickeningPair π) (h : ThickeningPair.isNilpotent X π T) :
    ThickeningPair.isAdicComplete X π T :=
  ((Crystalline.toFormal X π).obj ⟨T, h⟩).isAdicComplete

/-- The inclusion `X_cr → X̂_cr` is faithful: a morphism of `X_cr` is determined by its ring map.
Catalogue: rt-def-enlarged-category-x-cr-permitting-formal. -/
theorem Crystalline.toFormal_faithful {k : CommRingCat.{u}} (X : Scheme.{u}) (π : X ⟶ Spec k) :
    (Crystalline.toFormal X π).Faithful :=
  ⟨fun h => ObjectProperty.hom_ext _
    (ThickeningPair.Hom.ext (congrArg ThickeningPair.FormalHom.ringHom h))⟩

/-- `(∅ ⊂ Spec ℤ)` with `I = ⊤` is not `⊤`-adically Hausdorff (`1 ≡ 0` modulo every power), so it
is not an object of `X̂_cr`.
Catalogue: rt-def-enlarged-category-x-cr-permitting-formal. -/
theorem ThickeningPair.not_isAdicComplete_int_top :
    ¬ ThickeningPair.isAdicComplete _ _
      (ThickeningPair.tautological (CommRingCat.of ℤ) ⊤
        ⟨{1}, by rw [Finset.coe_singleton]; exact Ideal.span_singleton_one⟩) := by
  intro h
  have h1 := h.toIsHausdorff.haus (1 : ℤ) fun n => by
    show (1 : ℤ) ≡ 0 [SMOD ((⊤ : Ideal ℤ) ^ n • ⊤ : Submodule ℤ ℤ)]
    rw [Ideal.top_pow, Submodule.top_smul]
    exact SModEq.top
  exact (one_ne_zero : (1 : ℤ) ≠ 0) h1

/-- The pair `(Spec R/ker g ⊂ Spec R)` over `Spec k`, `R` a `k`-algebra by `s` with `s ≫ g = 𝟙`,
`j` the isomorphism `R/ker g ≅ k` (auxiliary). -/
def ThickeningPair.ofSurjective {k R : CommRingCat.{0}} (s : k ⟶ R) (g : R ⟶ k)
    (hsg : s ≫ g = 𝟙 k) (hI : (RingHom.ker g.hom).FG) : (Spec k).ThickeningPair (𝟙 _) :=
  have hg : Function.Surjective g.hom := fun x =>
    ⟨s.hom x, congrArg (fun f : k ⟶ k => f.hom x) hsg⟩
  ⟨R, s, RingHom.ker g.hom,
    Spec.map (RingHom.quotientKerEquivOfSurjective hg).symm.toCommRingCatIso.hom,
    inferInstance, inferInstance, hI, by
    rw [Category.comp_id]
    congr 1
    ext a
    change (RingHom.quotientKerEquivOfSurjective hg).symm a = Ideal.Quotient.mk _ (s.hom a)
    rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk]
    exact (congrArg (fun f : k ⟶ k => f.hom a) hsg).symm⟩

/-- `ker (ℚ[[x]] → ℚ) = (x)` (auxiliary). -/
theorem ker_constantCoeff_rat :
    RingHom.ker (PowerSeries.constantCoeff (R := ℚ)) = Ideal.span {PowerSeries.X} :=
  Ideal.ext fun f => by rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

/-- The point `(Spec ℚ, Spec ℚ)` of `X̂_cr` over `X = Spec ℚ` (auxiliary). -/
def FormalCrystalline.ratPoint : (Spec (CommRingCat.of ℚ)).FormalCrystalline (𝟙 _) :=
  ⟨ThickeningPair.ofSurjective (𝟙 (CommRingCat.of ℚ)) (𝟙 (CommRingCat.of ℚ))
    (Category.comp_id _) (IsNoetherian.noetherian _),
    ThickeningPair.isAdicComplete_of_isNilpotent _ ⟨1, by
      rw [pow_one, Ideal.zero_eq_bot]
      exact (RingHom.injective_iff_ker_eq_bot _).1 fun _ _ h => h⟩⟩

/-- BD's formal pair `(Spec ℚ ⊂ Spf ℚ[[x]])` of `X̂_cr` over `X = Spec ℚ`: ideal `(x)`, complete,
not nilpotent. -/
def FormalCrystalline.powerSeries : (Spec (CommRingCat.of ℚ)).FormalCrystalline (𝟙 _) :=
  ⟨ThickeningPair.ofSurjective (R := CommRingCat.of (PowerSeries ℚ))
    (CommRingCat.ofHom PowerSeries.C) (CommRingCat.ofHom PowerSeries.constantCoeff)
    (CommRingCat.hom_ext (RingHom.ext_rat _ _)) (IsNoetherian.noetherian _),
    show IsAdicComplete (RingHom.ker (PowerSeries.constantCoeff (R := ℚ))) (PowerSeries ℚ) by
      rw [ker_constantCoeff_rat]
      infer_instance⟩

/-- BD's formal morphism `(Spec ℚ ⊂ Spf ℚ[[x]]) → (Spec ℚ, Spec ℚ)` of `X̂_cr`, the ring map the
constants `ℚ → ℚ[[x]]`: on the reductions it is `ℚ ≅ ℚ` (quasi-finite of finite type), although
`ℚ[[x]]` is not of finite type over `ℚ`. -/
def powerSeriesToRatPoint : ThickeningPair.FormalHom FormalCrystalline.powerSeries.obj
    FormalCrystalline.ratPoint.obj := by
  have hle : RingHom.ker (CommRingCat.Hom.hom (𝟙 (CommRingCat.of ℚ))) ≤
      (RingHom.ker (PowerSeries.constantCoeff (R := ℚ))).comap (PowerSeries.C (R := ℚ)) :=
    fun x hx => by
      rw [RingHom.mem_ker] at hx
      rw [Ideal.mem_comap, RingHom.mem_ker, PowerSeries.constantCoeff_C]
      exact hx
  have hs : Function.Surjective (Ideal.quotientMap _ (PowerSeries.C (R := ℚ)) hle) := fun y => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (PowerSeries.constantCoeff f), ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, RingHom.mem_ker, map_sub,
      PowerSeries.constantCoeff_C, sub_self]
  exact ⟨CommRingCat.ofHom PowerSeries.C, Category.id_comp _, hle, .of_finite (.of_surjective _ hs),
    .of_surjective _ hs, (Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_rat _ _)))⟩

/-- `ℚ → ℚ[[x]]` is a morphism `(Spec ℚ ⊂ Spf ℚ[[x]]) → (Spec ℚ, Spec ℚ)` of `X̂_cr`: on the
reductions it is `ℚ ≅ ℚ`, although `ℚ[[x]]` is not of finite type over `ℚ`.
Catalogue: rt-def-enlarged-category-x-cr-permitting-formal. -/
theorem FormalCrystalline.nonempty_hom_powerSeries_ratPoint :
    Nonempty (FormalCrystalline.powerSeries ⟶ FormalCrystalline.ratPoint) :=
  ⟨powerSeriesToRatPoint⟩

section Infinitesimal

variable {X S : Scheme.{u}}

/-- The trivial thickening `(X ⊂ X)` over `S` (auxiliary). -/
def InfinitesimalThickening.refl (p : X ⟶ S) : InfinitesimalThickening p :=
  ⟨X, X, 𝟙 X, p, 𝟙 X, inferInstance, rfl, ⟨1, by rw [pow_one, Hom.ker_eq_bot_of_isIso]; rfl⟩⟩

/-- The restriction `U → U'` of a morphism of `Inf(X/S)` is unique (`U' ↪ V'` is a closed
immersion, hence a monomorphism): it is a property of `V → V'`, not extra data.
Catalogue: rt-def-infinitesimal-site-category-infinitesimal-thickenings. -/
theorem InfinitesimalThickening.restrict_unique {p : X ⟶ S} {T T' : InfinitesimalThickening p}
    (f : T ⟶ T') (g g' : T.sub ⟶ T'.sub) (hg : T.ι ≫ f.hom = g ≫ T'.ι)
    (hg' : T.ι ≫ f.hom = g' ≫ T'.ι) : g = g' := by
  have := T'.isClosedImmersion
  exact (cancel_mono T'.ι).1 (hg.symm.trans hg')

/-- The trivial thickening `(X ⊂ X)` is an object of `Inf(X/S)` (the category is nonempty).
Catalogue: rt-def-infinitesimal-site-category-infinitesimal-thickenings. -/
theorem InfinitesimalThickening.nonempty (p : X ⟶ S) : Nonempty (InfinitesimalThickening p) :=
  ⟨InfinitesimalThickening.refl p⟩

/-- The trivial thickening `(X ⊂ X)` lies in `Inf_X(X/S)`, via `V = X → X` the identity.
Catalogue: rt-def-subcategory-inf-x-thickenings-admitting-retraction-x. -/
theorem InfinitesimalThickening.refl_admitsRetraction (p : X ⟶ S) :
    InfinitesimalThickening.admitsRetraction p (InfinitesimalThickening.refl p) :=
  ⟨𝟙 X, Category.id_comp _, Category.id_comp _⟩

/-- Over `S = X` every thickening retracts to `X` (by `V → S = X`): `Inf_X(X/X) = Inf(X/X)`.
Catalogue: rt-def-subcategory-inf-x-thickenings-admitting-retraction-x. -/
theorem InfinitesimalThickening.admitsRetraction_of_base (T : InfinitesimalThickening (𝟙 X)) :
    InfinitesimalThickening.admitsRetraction (𝟙 X) T :=
  ⟨T.toS, by rw [T.comm, Category.comp_id], Category.comp_id _⟩

/-- `U ↪ V` is surjective: a closed immersion with nilpotent ideal is a homeomorphism.
Catalogue: rt-def-infinitesimal-site-category-infinitesimal-thickenings. -/
theorem InfinitesimalThickening.surjective {p : X ⟶ S} (T : InfinitesimalThickening p) :
    Function.Surjective T.ι := by
  have := T.isClosedImmersion
  have : IsDominant T.ι := by
    obtain ⟨n, hn⟩ := T.nilpotent
    rw [isDominant_iff, denseRange_iff_closure_range, ← T.ι.support_ker,
      ← T.ι.ker.support_pow (n + 1) n.succ_ne_zero, pow_succ, hn, zero_mul]
    show ((⊥ : IdealSheafData T.ambient).support : Set T.ambient) = _
    rw [IdealSheafData.support_bot]
    rfl
  exact T.ι.surjective

/-- `Spec 𝔽₂ ↪ Spec ℤ` (ideal `(2)`, not nilpotent) is no object of `Inf(X/X)`, `X = Spec ℤ`:
the generic point of `Spec ℤ` is not in its image.
Catalogue: rt-def-infinitesimal-site-category-infinitesimal-thickenings. -/
theorem InfinitesimalThickening.not_exists_zmodTwo :
    ¬ ∃ T : InfinitesimalThickening (𝟙 (Spec (CommRingCat.of ℤ))),
      ∃ (e : T.sub = Spec (CommRingCat.of (ZMod 2))) (e' : T.ambient = Spec (CommRingCat.of ℤ)),
        T.ι = eqToHom e ≫ Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))) ≫
          eqToHom e'.symm := by
  rintro ⟨⟨sub, ambient, toX, toS, ι, hc, comm, hn⟩, e, e', h⟩
  dsimp only at e e' h
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h
  obtain ⟨y, hy⟩ := InfinitesimalThickening.surjective ⟨_, _, toX, toS, _, hc, comm, hn⟩
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ)
  have h2 : (2 : ℤ) ∈ (PrimeSpectrum.comap (Int.castRingHom (ZMod 2)) y).asIdeal := by
    show ((2 : ℤ) : ZMod 2) ∈ y.asIdeal
    exact (show ((2 : ℤ) : ZMod 2) = 0 from rfl) ▸ y.asIdeal.zero_mem
  have hy' : PrimeSpectrum.comap (Int.castRingHom (ZMod 2)) y = ⟨⊥, Ideal.isPrime_bot⟩ := hy
  rw [hy'] at h2
  exact two_ne_zero ((Ideal.mem_bot).1 h2)

end Infinitesimal

section DCrystal

variable {k : CommRingCat.{u}} {X : Scheme.{u}} [IsLocallyNoetherian X] {π : X ⟶ Spec k}
  {sh : CommRingCat.UpperShriek.{u}}

/-- For `φ` with finite ring map (e.g. a closed embedding `Ŝ ↪ Ŝ'` cut out by `I`),
`M_Ŝ ≅ Hom_{O(Ŝ')}(O(Ŝ), M_Ŝ')`, the sections of `M_Ŝ'` killed by `I`.
Catalogue: rt-def-d-crystal-x. -/
theorem DCrystal.nonempty_iso_coextendScalars (M : DCrystal sh X π) {T T' : X.Crystalline π}
    (φ : T ⟶ T') (hφ : φ.hom.ringHom.hom.Finite) :
    Nonempty (M.obj T ≅ (ModuleCat.coextendScalars φ.hom.ringHom.hom).obj (M.obj T')) :=
  ⟨M.iso φ ≪≫ (sh.finiteIso _ _ _ hφ).app _⟩

/-- For `φ` with étale ring map, `M_Ŝ ≅ O(Ŝ) ⊗_{O(Ŝ')} M_Ŝ'`.
Catalogue: rt-def-d-crystal-x. -/
theorem DCrystal.nonempty_iso_extendScalars (M : DCrystal sh X π) {T T' : X.Crystalline π}
    (φ : T ⟶ T') (hφ : φ.hom.ringHom.hom.Etale) :
    Nonempty (M.obj T ≅ (ModuleCat.extendScalars φ.hom.ringHom.hom).obj (M.obj T')) :=
  ⟨M.iso φ ≪≫ (sh.etaleIso _ _ _ hφ).app _⟩

/-- The cocycle condition: `α_{ψφ}` is `φ^!(α_ψ) ∘ α_φ` up to `(ψφ)^! ≅ φ^! ψ^!`.
Catalogue: rt-def-d-crystal-x. -/
theorem DCrystal.iso_comp_hom (M : DCrystal sh X π) {T T' T'' : X.Crystalline π} (φ : T ⟶ T')
    (ψ : T' ⟶ T'') :
    (M.iso (φ ≫ ψ)).hom ≫ (sh.compIso ψ.hom.ringHom φ.hom.ringHom ψ.hom.quasiFinite
      ψ.hom.finiteType φ.hom.quasiFinite φ.hom.finiteType).hom.app (M.obj T'') =
      (M.iso φ).hom ≫ (sh.functor φ.hom.ringHom φ.hom.quasiFinite φ.hom.finiteType).map
        (M.iso ψ).hom :=
  congrArg Iso.hom (M.iso_comp φ ψ)

omit [IsLocallyNoetherian X] in
/-- Restriction composes on objects: `(f ≫ g)` sends `(S, Ŝ, j)` to `(S, Ŝ, g ∘ f ∘ j)`.
Catalogue: rt-def-fibered-category-m-d-small-tale-site. -/
theorem Crystalline.map_obj_comp {Y Z : Scheme.{u}} {πY : Y ⟶ Spec k} {πZ : Z ⟶ Spec k}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f ≫ πY = π) (hg : g ≫ πZ = πY)
    [LocallyQuasiFinite f] [LocallyOfFiniteType f] [LocallyQuasiFinite g] [LocallyOfFiniteType g]
    [LocallyQuasiFinite (f ≫ g)] [LocallyOfFiniteType (f ≫ g)] (T : X.Crystalline π) :
    (Crystalline.map g hg).obj ((Crystalline.map f hf).obj T) =
      (Crystalline.map (f ≫ g) (by rw [Category.assoc, hg, hf])).obj T := by
  simp only [Crystalline.map, Crystalline.mapOf, Category.assoc]

/-- A morphism of D-crystals that is invertible at every `(S, Ŝ)` is invertible in `M_D(X)`: the
inverses commute with the `α_φ`.
Catalogue: rt-def-d-crystal-x. -/
theorem DCrystal.isIso_of_isIso_app {M N : DCrystal sh X π} (f : M ⟶ N)
    [∀ T, IsIso (DCrystal.Hom.app f T)] : IsIso f := by
  refine ⟨⟨⟨fun T => inv (DCrystal.Hom.app f T), fun φ => ?_⟩, ?_, ?_⟩⟩
  · rw [← cancel_epi (DCrystal.Hom.app f _), IsIso.hom_inv_id_assoc,
      reassoc_of% (DCrystal.Hom.naturality f φ), ← Functor.map_comp, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  · exact DCrystal.Hom.ext (funext fun T => IsIso.hom_inv_id (DCrystal.Hom.app f T))
  · exact DCrystal.Hom.ext (funext fun T => IsIso.inv_hom_id (DCrystal.Hom.app f T))

/-- Over the empty scheme every pair has `O(Ŝ) = 0` (auxiliary). -/
theorem Crystalline.subsingleton_ring_of_empty (π : (∅ : Scheme.{u}) ⟶ Spec k)
    (T : (∅ : Scheme.{u}).Crystalline π) : Subsingleton T.obj.ring := by
  have hq : Subsingleton (T.obj.ring ⧸ T.obj.ideal) := by
    by_contra h
    rw [not_subsingleton_iff_nontrivial] at h
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (T.obj.ring ⧸ T.obj.ideal)
    exact IsEmpty.false (T.obj.toX.base (⟨m, hm.isPrime⟩ : PrimeSpectrum _))
  rw [Ideal.Quotient.subsingleton_iff] at hq
  obtain ⟨N, hN⟩ := (T.property : IsNilpotent T.obj.ideal)
  rw [hq, Ideal.top_pow, Ideal.zero_eq_bot] at hN
  exact subsingleton_of_zero_eq_one
    ((Ideal.mem_bot.1 (hN ▸ Submodule.mem_top : (1 : T.obj.ring) ∈ (⊥ : Ideal _))).symm)

/-- Degenerate case: any two D-crystals on the empty scheme are isomorphic (every `O(Ŝ)` is `0`).
Catalogue: rt-def-d-crystal-x. -/
theorem DCrystal.nonempty_iso_of_empty (π : (∅ : Scheme.{u}) ⟶ Spec k)
    (M N : DCrystal sh ∅ π) : Nonempty (M ≅ N) := by
  have hs : ∀ (T : (∅ : Scheme.{u}).Crystalline π) (A B : ModuleCat.{u} T.obj.ring),
      Subsingleton (A ⟶ B) := fun T A B => by
    have := Crystalline.subsingleton_ring_of_empty π T
    have := Module.subsingleton T.obj.ring B
    exact ⟨fun f g => ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
  let e : ∀ (P Q : DCrystal sh ∅ π), P ⟶ Q := fun P Q =>
    ⟨fun T => 0, fun φ => (hs _ _ _).elim _ _⟩
  exact ⟨⟨e M N, e N M, DCrystal.Hom.ext (funext fun T => (hs T _ _).elim _ _),
    DCrystal.Hom.ext (funext fun T => (hs T _ _).elim _ _)⟩⟩

/-- Over `X = Spec k` (`k` a field) evaluation at the point `(Spec k, Spec k)` is faithful: every
`(S, Ŝ)` maps to the point, and `α_φ` is invertible.
Catalogue: rt-def-d-crystal-x. -/
theorem DCrystal.hom_ext_point (k : Type u) [Field k]
    {M N : DCrystal sh (Spec (CommRingCat.of k)) (𝟙 _)} (f g : M ⟶ N)
    (h : DCrystal.Hom.app f (Crystalline.point _) = DCrystal.Hom.app g (Crystalline.point _)) :
    f = g := by
  refine DCrystal.Hom.ext (funext fun T => ?_)
  obtain ⟨φ⟩ := Crystalline.nonempty_hom_point k T
  rw [← cancel_mono (N.iso φ).hom, DCrystal.Hom.naturality f φ, DCrystal.Hom.naturality g φ, h]

/-- `restrictOf` depends on the rule `e` only (auxiliary). -/
theorem DCrystal.restrictOf_congr {Y : Scheme.{u}} [IsLocallyNoetherian Y] {πY : Y ⟶ Spec k}
    (e e' : ∀ Z : Scheme.{u}, (Z ⟶ X) → (Z ⟶ Y)) (h : e = e')
    (he : ∀ (Z Z' : Scheme.{u}) (a : Z ⟶ Z') (b : Z' ⟶ X), e Z (a ≫ b) = a ≫ e Z' b)
    (hπ : ∀ (Z : Scheme.{u}) (j : Z ⟶ X), e Z j ≫ πY = j ≫ π)
    (hq : ∀ (Z : Scheme.{u}) (j : Z ⟶ X), LocallyQuasiFinite j → LocallyQuasiFinite (e Z j))
    (ht : ∀ (Z : Scheme.{u}) (j : Z ⟶ X), LocallyOfFiniteType j → LocallyOfFiniteType (e Z j))
    (he' : ∀ (Z Z' : Scheme.{u}) (a : Z ⟶ Z') (b : Z' ⟶ X), e' Z (a ≫ b) = a ≫ e' Z' b)
    (hπ' : ∀ (Z : Scheme.{u}) (j : Z ⟶ X), e' Z j ≫ πY = j ≫ π)
    (hq' : ∀ (Z : Scheme.{u}) (j : Z ⟶ X), LocallyQuasiFinite j → LocallyQuasiFinite (e' Z j))
    (ht' : ∀ (Z : Scheme.{u}) (j : Z ⟶ X), LocallyOfFiniteType j → LocallyOfFiniteType (e' Z j)) :
    DCrystal.restrictOf (sh := sh) e he hπ hq ht = DCrystal.restrictOf e' he' hπ' hq' ht' := by
  subst h; rfl

/-- `restrict (𝟙 X) = 𝟭`.
Catalogue: rt-def-fibered-category-m-d-small-tale-site. -/
theorem DCrystal.restrict_id [LocallyQuasiFinite (𝟙 X)] [LocallyOfFiniteType (𝟙 X)] :
    DCrystal.restrict (sh := sh) (𝟙 X) (Category.id_comp π) = 𝟭 _ :=
  DCrystal.restrictOf_congr _ (fun _ j => j) (funext fun _ => funext fun j => Category.comp_id j)
    _ _ _ _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ hj => hj) (fun _ _ hj => hj)

/-- `restrict (f ≫ g) = restrict g ⋙ restrict f`.
Catalogue: rt-def-fibered-category-m-d-small-tale-site. -/
theorem DCrystal.restrict_comp {Y Z : Scheme.{u}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    {πY : Y ⟶ Spec k} {πZ : Z ⟶ Spec k}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f ≫ πY = π) (hg : g ≫ πZ = πY) [LocallyQuasiFinite f]
    [LocallyOfFiniteType f] [LocallyQuasiFinite g] [LocallyOfFiniteType g]
    [LocallyQuasiFinite (f ≫ g)] [LocallyOfFiniteType (f ≫ g)] :
    DCrystal.restrict (sh := sh) (f ≫ g) (by rw [Category.assoc, hg, hf]) =
      DCrystal.restrict g hg ⋙ DCrystal.restrict f hf :=
  DCrystal.restrictOf_congr _ (fun _ j => (j ≫ f) ≫ g)
    (funext fun _ => funext fun j => (Category.assoc j f g).symm) _ _ _ _
    (fun _ _ a b => by simp only [Category.assoc])
    (fun _ j => by rw [Category.assoc, Category.assoc, hg, hf])
    (fun _ _ hj => MorphismProperty.comp_mem _ _ _ (MorphismProperty.comp_mem _ _ _ hj ‹_›) ‹_›)
    (fun _ _ hj => MorphismProperty.comp_mem _ _ _ (MorphismProperty.comp_mem _ _ _ hj ‹_›) ‹_›)

/-- `M_D(X_ét)` sends an étale `U → X` to `M_D(U)`.
Catalogue: rt-def-fibered-category-m-d-small-tale-site. -/
theorem DCrystal.etalePseudofunctor_obj (U : X.Etale) :
    (DCrystal.etalePseudofunctor X π sh).obj ⟨Opposite.op U⟩ =
      Cat.of (DCrystal sh U.left (U.hom ≫ π)) :=
  rfl

/-- The transition functor of `M_D(X_ét)` along `f : U → V` over `X` is `restrict f`, and along
the identity it is the identity.
Catalogue: rt-def-fibered-category-m-d-small-tale-site. -/
theorem DCrystal.etalePseudofunctor_map {U V : X.Etale} (f : U ⟶ V) :
    ((DCrystal.etalePseudofunctor X π sh).map f.op.toLoc).toFunctor =
        DCrystal.restrict f.left (by rw [← Category.assoc, MorphismProperty.Over.w f]) ∧
      ((DCrystal.etalePseudofunctor X π sh).map (𝟙 (Opposite.op U)).toLoc).toFunctor = 𝟭 _ :=
  ⟨rfl, DCrystal.restrict_id⟩

end DCrystal

/-- `Hom_K(K, -) ≅ 𝟭` (auxiliary). -/
def coextendScalarsIdIso (K : CommRingCat.{u}) :
    ModuleCat.coextendScalars.{u} (CommRingCat.Hom.hom (𝟙 K)) ≅ 𝟭 _ :=
  conjugateIsoEquiv (ModuleCat.restrictCoextendScalarsAdj.{u} (CommRingCat.Hom.hom (𝟙 K)))
    Adjunction.id
    (ModuleCat.restrictScalarsId' (CommRingCat.Hom.hom (𝟙 K)) rfl).symm

/-- `f^! ≅ g^!` for `f = g` (auxiliary). -/
def shriekCongr (sh : CommRingCat.UpperShriek.{u}) {A B : CommRingCat.{u}} [IsNoetherianRing A]
    {f g : A ⟶ B}
    (h : f = g) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite)
    (ht' : g.hom.FiniteType) : sh.functor f hq ht ≅ sh.functor g hq' ht' :=
  eqToIso (by subst h; rfl)

/-- `𝟙^! ≅ 𝟭`, from `finiteIso` (auxiliary). -/
def shriekIdIso (sh : CommRingCat.UpperShriek.{u}) (K : CommRingCat.{u}) [IsNoetherianRing K]
    (hq : (CommRingCat.Hom.hom (𝟙 K)).QuasiFinite)
    (ht : (CommRingCat.Hom.hom (𝟙 K)).FiniteType) :
    sh.functor (𝟙 K) hq ht ≅ 𝟭 _ :=
  sh.finiteIso (𝟙 K) hq ht (RingHom.Finite.id K) ≪≫ coextendScalarsIdIso K

/-- The cocycle of `T ↦ p_T^! V`, in rings (auxiliary). -/
theorem shriek_cocycle (sh : CommRingCat.UpperShriek.{u}) {A R'' R' R : CommRingCat.{u}}
    [IsNoetherianRing A] [IsNoetherianRing R''] [IsNoetherianRing R']
    (a : A ⟶ R'') (b : R'' ⟶ R') (c : R' ⟶ R) (p' : A ⟶ R') (p : A ⟶ R)
    (h1 : a ≫ b = p') (h2 : p' ≫ c = p) (h3 : a ≫ (b ≫ c) = p)
    (ha : a.hom.QuasiFinite) (ha' : a.hom.FiniteType) (hb : b.hom.QuasiFinite)
    (hb' : b.hom.FiniteType) (hc : c.hom.QuasiFinite) (hc' : c.hom.FiniteType)
    (hp : p'.hom.QuasiFinite) (hp' : p'.hom.FiniteType) (hpp : p.hom.QuasiFinite)
    (hpp' : p.hom.FiniteType) (V : ModuleCat.{u} A) :
    ((shriekCongr sh h3.symm hpp hpp' ((hc.comp hb).comp ha)
      ((hc'.comp hb').comp ha')).app V ≪≫
      (sh.compIso a (b ≫ c) ha ha' (hc.comp hb) (hc'.comp hb')).app V) ≪≫
        (sh.compIso b c hb hb' hc hc').app ((sh.functor a ha ha').obj V) =
      ((shriekCongr sh h2.symm hpp hpp' (hc.comp hp) (hc'.comp hp')).app V ≪≫
        (sh.compIso p' c hp hp' hc hc').app V) ≪≫
        (sh.functor c hc hc').mapIso
          ((shriekCongr sh h1.symm hp hp' (hb.comp ha) (hb'.comp ha')).app V ≪≫
            (sh.compIso a b ha ha' hb hb').app V) := by
  subst h1 h3
  have e := congrArg (fun i => i.hom.app V) (sh.compIso_assoc a b c ha ha' hb hb' hc hc')
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app] at e
  ext1
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, shriekCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact e.symm

section Oracle

variable (sh : CommRingCat.UpperShriek.{u}) (k : Type u) [Field k]

/-- The map `p_T : T ⟶ (Spec k, Spec k)`, unique by `Crystalline.subsingleton_hom_point`
(auxiliary). -/
def Crystalline.toPoint (T : (Spec (CommRingCat.of k)).Crystalline (𝟙 _)) :
    T ⟶ Crystalline.point (CommRingCat.of k) :=
  Classical.choice (Crystalline.nonempty_hom_point k T)

/-- `p_T^!` (auxiliary). -/
abbrev pointShriek {T : (Spec (CommRingCat.of k)).Crystalline (𝟙 _)}
    (q : T ⟶ Crystalline.point (CommRingCat.of k)) :=
  sh.functor q.hom.ringHom q.hom.quasiFinite q.hom.finiteType

/-- `α_φ : p_T^! V ≅ φ^! p_T'^! V`, from `p_T = φ ≫ p_T'` and `compIso` (auxiliary). -/
def pointCrystalIso (V : ModuleCat.{u} (Crystalline.point (CommRingCat.of k)).obj.ring)
    {T T' : (Spec (CommRingCat.of k)).Crystalline (𝟙 _)} (φ : T ⟶ T') :
    (pointShriek sh k (Crystalline.toPoint k T)).obj V ≅
      (sh.functor φ.hom.ringHom φ.hom.quasiFinite φ.hom.finiteType).obj
        ((pointShriek sh k (Crystalline.toPoint k T')).obj V) :=
  (shriekCongr sh (congrArg (fun q => q.hom.ringHom)
    ((Crystalline.subsingleton_hom_point T).elim (Crystalline.toPoint k T)
      (φ ≫ Crystalline.toPoint k T'))) _ _ _ _).app V ≪≫
    (sh.compIso (Crystalline.toPoint k T').hom.ringHom φ.hom.ringHom _ _ _ _).app V

/-- The D-crystal `T ↦ p_T^! V` on `Spec k`, built from `sh` alone (auxiliary). -/
def pointCrystal (V : ModuleCat.{u} (Crystalline.point (CommRingCat.of k)).obj.ring) :
    DCrystal sh (Spec (CommRingCat.of k)) (𝟙 _) where
  obj T := (pointShriek sh k (Crystalline.toPoint k T)).obj V
  iso φ := pointCrystalIso sh k V φ
  iso_comp {T T' T''} φ ψ := shriek_cocycle sh (Crystalline.toPoint k T'').hom.ringHom
    ψ.hom.ringHom φ.hom.ringHom (Crystalline.toPoint k T').hom.ringHom
    (Crystalline.toPoint k T).hom.ringHom
    (congrArg (fun q => q.hom.ringHom) ((Crystalline.subsingleton_hom_point T').elim
      (ψ ≫ Crystalline.toPoint k T'') (Crystalline.toPoint k T')))
    (congrArg (fun q => q.hom.ringHom) ((Crystalline.subsingleton_hom_point T).elim
      (φ ≫ Crystalline.toPoint k T') (Crystalline.toPoint k T)))
    (congrArg (fun q => q.hom.ringHom) ((Crystalline.subsingleton_hom_point T).elim
      ((φ ≫ ψ) ≫ Crystalline.toPoint k T'') (Crystalline.toPoint k T)))
    _ _ _ _ _ _ _ _ _ _ V

/-- Evaluation `M ↦ M_{(Spec k, Spec k)}` (auxiliary). -/
def DCrystal.evalPoint :
    DCrystal sh (Spec (CommRingCat.of k)) (𝟙 _) ⥤
      ModuleCat.{u} (Crystalline.point (CommRingCat.of k)).obj.ring where
  obj M := M.obj (Crystalline.point _)
  map f := DCrystal.Hom.app f _
  map_id _ := rfl
  map_comp _ _ := rfl

variable {sh k}

/-- `α_𝟙` is natural in the module at the point: `𝟙^!` is faithful (`finiteIso`) and
`α_𝟙 = compIso 𝟙 𝟙` by the cocycle at `(𝟙, 𝟙)` (auxiliary). -/
theorem DCrystal.iso_id_point_natural {M N : DCrystal sh (Spec (CommRingCat.of k)) (𝟙 _)}
    (g : M.obj (Crystalline.point _) ⟶ N.obj (Crystalline.point _)) :
    (M.iso (𝟙 _)).hom ≫ (pointShriek sh k (𝟙 (Crystalline.point _))).map g =
      g ≫ (N.iso (𝟙 _)).hom := by
  let F := pointShriek sh k (𝟙 (Crystalline.point (CommRingCat.of k)))
  have : F.Faithful := @Functor.Faithful.of_iso _ _ _ _ (𝟭 (ModuleCat.{u} (CommRingCat.of k))) F
    Functor.Faithful.id (shriekIdIso sh (CommRingCat.of k) _ _).symm
  let i : Crystalline.point (CommRingCat.of k) ⟶ Crystalline.point (CommRingCat.of k) := 𝟙 _
  let c := sh.compIso i.hom.ringHom i.hom.ringHom i.hom.quasiFinite i.hom.finiteType
    i.hom.quasiFinite i.hom.finiteType
  have hM : c.hom.app (M.obj _) = F.map (M.iso (𝟙 _)).hom := by
    have h : (M.iso (𝟙 _)).hom ≫ c.hom.app (M.obj _) =
        (M.iso (𝟙 _)).hom ≫ F.map (M.iso (𝟙 _)).hom :=
      DCrystal.iso_comp_hom M (𝟙 _) (𝟙 _)
    exact (cancel_epi _).1 h
  have hN : c.hom.app (N.obj _) = F.map (N.iso (𝟙 _)).hom := by
    have h : (N.iso (𝟙 _)).hom ≫ c.hom.app (N.obj _) =
        (N.iso (𝟙 _)).hom ≫ F.map (N.iso (𝟙 _)).hom :=
      DCrystal.iso_comp_hom N (𝟙 _) (𝟙 _)
    exact (cancel_epi _).1 h
  apply F.map_injective
  have hc : F.map g ≫ c.hom.app (N.obj _) = c.hom.app (M.obj _) ≫ F.map (F.map g) :=
    c.hom.naturality g
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← hM, ← hN, hc]

/-- The component `p_T^!(g)` of the preimage of `g` under evaluation, along any `q : T ⟶ pt`
(auxiliary). -/
def DCrystal.pointPreimageApp (M N : DCrystal sh (Spec (CommRingCat.of k)) (𝟙 _))
    (g : M.obj (Crystalline.point _) ⟶ N.obj (Crystalline.point _))
    {T : (Spec (CommRingCat.of k)).Crystalline (𝟙 _)}
    (q : T ⟶ Crystalline.point (CommRingCat.of k)) : M.obj T ⟶ N.obj T :=
  (M.iso q).hom ≫ (pointShriek sh k q).map g ≫ (N.iso q).inv

/-- `pointPreimageApp` does not depend on the map to the point (auxiliary). -/
theorem DCrystal.pointPreimageApp_eq (M N : DCrystal sh (Spec (CommRingCat.of k)) (𝟙 _))
    (g : M.obj (Crystalline.point _) ⟶ N.obj (Crystalline.point _))
    {T : (Spec (CommRingCat.of k)).Crystalline (𝟙 _)}
    (q q' : T ⟶ Crystalline.point (CommRingCat.of k)) :
    DCrystal.pointPreimageApp M N g q = DCrystal.pointPreimageApp M N g q' := by
  obtain rfl := (Crystalline.subsingleton_hom_point T).elim q q'
  rfl

/-- The preimage of `g` under evaluation at the point (auxiliary). -/
def DCrystal.pointPreimage {M N : DCrystal sh (Spec (CommRingCat.of k)) (𝟙 _)}
    (g : M.obj (Crystalline.point _) ⟶ N.obj (Crystalline.point _)) : M ⟶ N where
  app T := DCrystal.pointPreimageApp M N g (Crystalline.toPoint k T)
  naturality {T T'} φ := by
    rw [DCrystal.pointPreimageApp_eq M N g _ (φ ≫ Crystalline.toPoint k T')]
    let p' := Crystalline.toPoint k T'
    let c := sh.compIso p'.hom.ringHom φ.hom.ringHom p'.hom.quasiFinite p'.hom.finiteType
      φ.hom.quasiFinite φ.hom.finiteType
    let Fφ := sh.functor φ.hom.ringHom φ.hom.quasiFinite φ.hom.finiteType
    have hM : (M.iso (φ ≫ p')).hom ≫ c.hom.app (M.obj _) =
        (M.iso φ).hom ≫ Fφ.map (M.iso p').hom := DCrystal.iso_comp_hom M φ p'
    have hN : (N.iso (φ ≫ p')).hom ≫ c.hom.app (N.obj _) =
        (N.iso φ).hom ≫ Fφ.map (N.iso p').hom := DCrystal.iso_comp_hom N φ p'
    have hN' : (N.iso φ).hom =
        (N.iso (φ ≫ p')).hom ≫ c.hom.app (N.obj _) ≫ Fφ.map (N.iso p').inv := by
      rw [reassoc_of% hN, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    have hc : (pointShriek sh k (φ ≫ p')).map g ≫ c.hom.app (N.obj _) =
        c.hom.app (M.obj _) ≫ Fφ.map ((pointShriek sh k p').map g) :=
      c.hom.naturality g
    rw [hN']
    simp only [DCrystal.pointPreimageApp, Category.assoc]
    rw [Iso.inv_hom_id_assoc, reassoc_of% hc, reassoc_of% hM, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]

/-- Over `X = Spec k` (`k` a field), evaluation at `(Spec k, Spec k)` is an equivalence
`M_D(Spec k) ≌ Mod_k`: faithful by `hom_ext_point`; full by the cocycle at `(φ, p_T')`,
naturality of `compIso` and `finiteIso` at `𝟙`; essentially surjective by `T ↦ p_T^! V`, whose
cocycle is `compIso_assoc`. No term of `UpperShriek` is used.
Catalogue: rt-def-d-crystal-x. -/
theorem DCrystal.evalPoint_isEquivalence : (DCrystal.evalPoint sh k).IsEquivalence where
  faithful := ⟨fun h => DCrystal.hom_ext_point k _ _ h⟩
  full := ⟨fun {M N} (g : M.obj _ ⟶ N.obj _) => ⟨DCrystal.pointPreimage g, by
    change DCrystal.pointPreimageApp M N g _ = g
    rw [DCrystal.pointPreimageApp_eq M N g _ (𝟙 _)]
    unfold DCrystal.pointPreimageApp
    rw [reassoc_of% (DCrystal.iso_id_point_natural g)]
    simp only [Iso.hom_inv_id, Category.comp_id]⟩⟩
  essSurj := ⟨fun V => by
    let p := Crystalline.toPoint k (Crystalline.point (CommRingCat.of k))
    let i : Crystalline.point (CommRingCat.of k) ⟶ Crystalline.point (CommRingCat.of k) := 𝟙 _
    have h : p.hom.ringHom = i.hom.ringHom :=
      congrArg (fun q => q.hom.ringHom) ((Crystalline.subsingleton_hom_point _).elim p i)
    let e₁ : (DCrystal.evalPoint sh k).obj (pointCrystal sh k V) ≅
        (sh.functor i.hom.ringHom i.hom.quasiFinite i.hom.finiteType).obj V :=
      (shriekCongr sh h p.hom.quasiFinite p.hom.finiteType i.hom.quasiFinite
        i.hom.finiteType).app V
    exact ⟨pointCrystal sh k V, ⟨e₁ ≪≫ (shriekIdIso sh _ _ _).app V⟩⟩⟩

/-- For `X = Spec k` (`k` a field, over itself), D-crystals are `k`-modules.
Catalogue: rt-def-d-crystal-x. -/
theorem DCrystal.nonempty_equivalence_point :
    Nonempty (DCrystal sh (Spec (CommRingCat.of k)) (𝟙 _) ≌ ModuleCat.{u} k) :=
  have := DCrystal.evalPoint_isEquivalence (sh := sh) (k := k)
  ⟨(DCrystal.evalPoint sh k).asEquivalence⟩

end Oracle

/-- `Hom_ℤ(ℤ/2, ℤ) = 0`: a `ℤ`-linear `g : ℤ/2 → ℤ` has `g(x) + g(x) = g(x + x) = 0`
(auxiliary). -/
theorem coextendScalars_intZModTwo_subsingleton :
    Subsingleton ((ModuleCat.coextendScalars (Int.castRingHom (ZMod 2))).obj
      (ModuleCat.of ℤ ℤ)) := by
  have key : ∀ g : (ModuleCat.coextendScalars (Int.castRingHom (ZMod 2))).obj
      (ModuleCat.of ℤ ℤ), g = 0 := by
    intro g
    ext x
    have hx : x + x = 0 := CharTwo.add_self_eq_zero (show ZMod 2 from x)
    have h := (ModuleCat.CoextendScalars.equiv _ _ g).map_add x x
    rw [hx, map_zero] at h
    rw [map_zero, LinearMap.zero_apply]
    change (0 : ℤ) = _ + _ at h
    change _ = (0 : ℤ)
    omega
  exact ⟨fun g h => (key g).trans (key h).symm⟩

open ChangeOfRings in
/-- `1 ⊗ 1 ≠ 0` in `ℤ/2 ⊗_ℤ ℤ`: it maps to `1` under `s ⊗ n ↦ n • s` (auxiliary). -/
theorem extendScalars_intZModTwo_one_tmul_ne_zero :
    ((1 : ZMod 2) ⊗ₜ[ℤ, Int.castRingHom (ZMod 2)] (1 : ℤ) :
      (ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).obj (ModuleCat.of ℤ ℤ)) ≠ 0 := by
  intro h
  let P := (ModuleCat.restrictScalars (Int.castRingHom (ZMod 2))).obj (ModuleCat.of _ (ZMod 2))
  let b : P →+ ℤ →+ ZMod 2 := (smulAddHom ℤ (ZMod 2)).flip
  have h' := congrArg (TensorProduct.liftAddHom b fun r m n => by
    revert m
    change ∀ m : ZMod 2, n • (Int.castRingHom (ZMod 2) r * m) = (r • n) • m
    intro m
    simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, eq_intCast]
    ring) h
  erw [TensorProduct.liftAddHom_tmul, map_zero] at h'
  exact one_ne_zero h'

/-- There is no isomorphism `B ⊗_A - ≅ Hom_A(B, -)` for the finite map `ℤ → ℤ/2`: extension of
scalars along every quasi-finite map is not an `UpperShriek` (its `finiteIso` fails).
Catalogue: rt-def-d-crystal-x. -/
theorem not_nonempty_extendScalars_iso_coextendScalars :
    ¬ Nonempty (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom (ZMod 2)) ≅
      ModuleCat.coextendScalars (Int.castRingHom (ZMod 2))) := by
  rintro ⟨e⟩
  have := coextendScalars_intZModTwo_subsingleton
  apply extendScalars_intZModTwo_one_tmul_ne_zero
  let i := e.app (ModuleCat.of ℤ ℤ)
  have : Subsingleton ((ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).obj
      (ModuleCat.of ℤ ℤ)) := ⟨fun a b => by
    rw [← i.hom_inv_id_apply a, ← i.hom_inv_id_apply b, Subsingleton.elim (i.hom a) (i.hom b)]⟩
  exact Subsingleton.elim (α := (ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).obj
    (ModuleCat.of ℤ ℤ)) _ _

/-- For `φ : R ⟶ R'` with `(ker φ)^n = 0`, the ideal sheaf of `Spec φ` is nilpotent
(auxiliary). -/
theorem isNilpotent_ker_spec_map {R R' : CommRingCat.{u}} (φ : R ⟶ R') {n : ℕ}
    (hn : RingHom.ker φ.hom ^ n = ⊥) : IsNilpotent (Spec.map φ).ker := by
  refine ⟨n, IdealSheafData.ext (funext fun W => ?_)⟩
  show (Spec.map φ).ker.ideal W ^ n = ⊥
  let e := (Scheme.ΓSpecIso R).hom.hom
  have he : Function.Injective e :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1
  have hle : RingHom.ker (Spec.map φ).appTop.hom ≤ (RingHom.ker φ.hom).comap e := fun x hx => by
    have h := congrArg (Scheme.ΓSpecIso R').hom.hom (RingHom.mem_ker.1 hx)
    rw [map_zero, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality] at h
    exact RingHom.mem_ker.2 h
  have hJ : RingHom.ker (Spec.map φ).appTop.hom ^ n = ⊥ := eq_bot_iff.2 <|
    (Ideal.pow_right_mono hle n).trans ((Ideal.le_comap_pow _ n).trans
      (by rw [hn, Ideal.comap_bot_of_injective _ he]))
  rw [Scheme.ker_of_isAffine, IdealSheafData.ofIdealTop_ideal, ← Ideal.map_pow, hJ,
    Ideal.map_bot]

/-- `ε ↦ 0`, the ring map `ℚ[ε] → ℚ` (auxiliary). -/
def dualFst : DualNumber ℚ →+* ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom

theorem dualFst_surjective : Function.Surjective dualFst :=
  fun q => ⟨TrivSqZeroExt.inl q, rfl⟩

/-- `ker (ε ↦ 0) = (ε)` (auxiliary). -/
theorem ker_dualFst : RingHom.ker dualFst = Ideal.span {DualNumber.eps} :=
  Ideal.ext fun x => by
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    constructor
    · intro hx
      change x.fst = 0 at hx
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      ext
      · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, DualNumber.fst_eps, mul_zero, hx]
      · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          DualNumber.snd_eps, DualNumber.fst_eps, smul_zero, add_zero, smul_eq_mul, mul_one]
    · rintro ⟨a, rfl⟩
      rw [map_mul, show dualFst DualNumber.eps = 0 from rfl, mul_zero]

/-- `(ε)² = 0` (auxiliary). -/
theorem ker_dualFst_sq : RingHom.ker dualFst ^ 2 = ⊥ := by
  rw [ker_dualFst, Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps,
    Ideal.span_singleton_eq_bot]

/-- The trivial pair `(Spec ℚ, Spec ℚ)` over `Spec ℚ` (auxiliary). -/
def ratPair : (Spec (CommRingCat.of ℚ)).ThickeningPair (𝟙 _) :=
  ThickeningPair.ofSurjective (𝟙 (CommRingCat.of ℚ)) (𝟙 (CommRingCat.of ℚ)) (Category.comp_id _)
    (IsNoetherian.noetherian _)

/-- BD's first-order thickening `(Spec ℚ ⊂ Spec ℚ[ε])` over `X = Spec ℚ`: ideal `(ε)`, `ε² = 0`,
`j` the isomorphism `ℚ[ε]/(ε) ≅ ℚ`, `ℚ[ε]` a `ℚ`-algebra. -/
def dualNumberPair : (Spec (CommRingCat.of ℚ)).ThickeningPair (𝟙 _) :=
  ThickeningPair.ofSurjective (R := CommRingCat.of (DualNumber ℚ))
    (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ))) (CommRingCat.ofHom dualFst)
    (CommRingCat.hom_ext (RingHom.ext_rat _ _))
    (show (RingHom.ker dualFst).FG by rw [ker_dualFst]; exact Submodule.fg_span_singleton _)

/-- The dual-number pair lies in `X_cr`: `(ε)² = 0`.
Catalogue: rt-con-crystalline-site. -/
theorem dualNumberPair_isNilpotent : ThickeningPair.isNilpotent _ _ dualNumberPair :=
  ⟨2, ker_dualFst_sq.trans Ideal.zero_eq_bot.symm⟩

/-- The morphism of pairs `(Spec ℚ, Spec ℚ) → (Spec ℚ, Spec ℚ[ε])`: the closed embedding
`Spec ℚ ↪ Spec ℚ[ε]` (`ε ↦ 0`, a `ℚ`-algebra map), the identity on `S = Spec ℚ` over `X`. -/
def ratToDualNumberPair : ThickeningPair.Hom ratPair dualNumberPair where
  ringHom := CommRingCat.ofHom dualFst
  structureMap_comp := CommRingCat.hom_ext (RingHom.ext_rat _ _)
  le_comap := fun _ hx => RingHom.mem_ker.2 (RingHom.mem_ker.1 hx)
  quasiFinite := .of_finite (.of_surjective _ dualFst_surjective)
  finiteType := .of_surjective _ dualFst_surjective
  toX_comp := (Spec.map_comp _ _).symm.trans
    (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_rat _ _)))

/-- `Spec ℚ ↪ Spec ℚ[ε]` (auxiliary). -/
def dualι : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of (DualNumber ℚ)) :=
  Spec.map (CommRingCat.ofHom dualFst)

/-- `Spec ℚ[ε] → Spec ℚ` (auxiliary). -/
def dualToS : Spec (CommRingCat.of (DualNumber ℚ)) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ)))

theorem dualι_comp_dualToS : dualι ≫ dualToS = 𝟙 _ := by
  rw [dualι, dualToS, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_rat _ _))

/-- Simpson's thickening `(Spec ℚ ⊂ Spec ℚ[ε])` in `Inf(X/X)`, `X = Spec ℚ`: `ι` the closed
immersion `ε ↦ 0`, ideal `(ε)` with `(ε)² = 0`. -/
def dualNumberThickening : InfinitesimalThickening (𝟙 (Spec (CommRingCat.of ℚ))) where
  sub := Spec (CommRingCat.of ℚ)
  ambient := Spec (CommRingCat.of (DualNumber ℚ))
  toX := 𝟙 _
  toS := dualToS
  ι := dualι
  isClosedImmersion := IsClosedImmersion.spec_of_surjective _ dualFst_surjective
  comm := by rw [dualι_comp_dualToS, Category.id_comp]
  nilpotent := isNilpotent_ker_spec_map _ ker_dualFst_sq

/-- Simpson's morphism `(X ⊂ X) → (Spec ℚ ⊂ Spec ℚ[ε])` of `Inf(X/X)`, `X = Spec ℚ`, as a term of
`InfinitesimalThickening.Hom`: `V → V'` is the closed embedding `Spec ℚ ↪ Spec ℚ[ε]` (`ε ↦ 0`) over
`S`, restricting to the identity `U → U'`. -/
def ratToDualNumberThickeningHom :
    InfinitesimalThickening.Hom (InfinitesimalThickening.refl (𝟙 (Spec (CommRingCat.of ℚ))))
      dualNumberThickening :=
  ⟨dualι, dualι_comp_dualToS, ⟨𝟙 _, rfl, Category.id_comp _⟩⟩

/-- `ratToDualNumberThickeningHom` as a morphism of the category `Inf(X/X)` (auxiliary). -/
def ratToDualNumberThickening :
    InfinitesimalThickening.refl (𝟙 (Spec (CommRingCat.of ℚ))) ⟶ dualNumberThickening :=
  ratToDualNumberThickeningHom

/-- `ℚ[x]/(x^n)` (auxiliary). -/
abbrev truncPoly (n : ℕ) : CommRingCat.{0} :=
  CommRingCat.of (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ n})

theorem span_X_pow_three_le :
    Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3} ≤ Ideal.span {Polynomial.X ^ 2} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (by norm_num))

/-- `ℚ[x]/(x³) → ℚ[x]/(x²)` (auxiliary). -/
def truncι : truncPoly 3 ⟶ truncPoly 2 :=
  CommRingCat.ofHom (Ideal.Quotient.factor span_X_pow_three_le)

theorem ker_truncι_sq : RingHom.ker truncι.hom ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff]
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [RingHom.mem_ker] at ha hb
  change Ideal.Quotient.factor span_X_pow_three_le (Ideal.Quotient.mk _ f) = 0 at ha
  change Ideal.Quotient.factor span_X_pow_three_le (Ideal.Quotient.mk _ g) = 0 at hb
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at ha hb
  obtain ⟨f', rfl⟩ := ha
  obtain ⟨g', rfl⟩ := hb
  rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  exact ⟨f' * g' * Polynomial.X, by ring⟩

/-- `(Spec ℚ[x]/(x²) ⊂ Spec ℚ[x]/(x³))` in `Inf(X/S)`, `X = U = Spec ℚ[x]/(x²)`, `S = Spec ℚ`
(auxiliary). -/
def truncThickening :
    InfinitesimalThickening (Spec.map (CommRingCat.ofHom (algebraMap ℚ (truncPoly 2)))) where
  sub := Spec (truncPoly 2)
  ambient := Spec (truncPoly 3)
  toX := 𝟙 _
  toS := Spec.map (CommRingCat.ofHom (algebraMap ℚ (truncPoly 3)))
  ι := Spec.map truncι
  isClosedImmersion := IsClosedImmersion.spec_of_surjective _
    (Ideal.Quotient.factor_surjective span_X_pow_three_le)
  comm := by
    rw [← Spec.map_comp, Category.id_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_rat _ _))
  nilpotent := isNilpotent_ker_spec_map _ ker_truncι_sq

/-- `Spec ℚ[x]/(x²) ↪ Spec ℚ[x]/(x³)` over `Spec ℚ` admits no retraction to `X = Spec ℚ[x]/(x²)`:
a section `ρ` of `ℚ[x]/(x³) → ℚ[x]/(x²)` has `ρ(x) = x + a x²`, whose square `x²` is not `0`,
although `x² = 0` in the source. So it is in `Inf(X/S)` but not in `Inf_X(X/S)`.
Catalogue: rt-def-subcategory-inf-x-thickenings-admitting-retraction-x. -/
theorem InfinitesimalThickening.not_admitsRetraction_truncThickening :
    ¬ InfinitesimalThickening.admitsRetraction _ truncThickening := by
  rintro ⟨r, h1, -⟩
  change Spec (truncPoly 3) ⟶ Spec (truncPoly 2) at r
  change Spec.map truncι ≫ r = 𝟙 _ at h1
  have hid : Spec.preimage r ≫ truncι = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    exact h1)
  have ht := congrArg (fun q : truncPoly 2 ⟶ truncPoly 2 =>
    q.hom (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ 2}) Polynomial.X)) hid
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective
    ((Spec.preimage r).hom (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ 2}) Polynomial.X))
  change truncι.hom ((Spec.preimage r).hom _) = Ideal.Quotient.mk _ Polynomial.X at ht
  rw [← hg] at ht
  change Ideal.Quotient.factor span_X_pow_three_le (Ideal.Quotient.mk _ g) = _ at ht
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at ht
  obtain ⟨h, hh⟩ := ht
  have hsq : (Spec.preimage r).hom
      (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ 2}) Polynomial.X) ^ 2 = 0 := by
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
      map_zero]
  rw [← hg, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hsq
  have hg' : g = Polynomial.X + h * Polynomial.X ^ 2 := by rw [hh]; ring
  have hdvd : (Polynomial.X : Polynomial ℚ) ^ 3 ∣ Polynomial.X ^ 2 := by
    have e : (Polynomial.X : Polynomial ℚ) ^ 2 =
        g ^ 2 - Polynomial.X ^ 3 * (2 * h + h ^ 2 * Polynomial.X) := by
      rw [hg']; ring
    rw [e]
    exact dvd_sub hsq (dvd_mul_right _ _)
  have h2 := Polynomial.X_pow_dvd_iff.1 hdvd 2 (by norm_num)
  rw [Polynomial.coeff_X_pow_self] at h2
  exact one_ne_zero h2

end AlgebraicGeometry.Scheme

namespace ComplementaryLemmas.Crystal

open AlgebraicGeometry Scheme

section UpperShriek

/-- The pullbacks `f^!` exist.
Catalogue: rt-def-d-crystal-x. -/
theorem nonempty_upperShriek : Nonempty CommRingCat.UpperShriek.{u} :=
  ⟨upperShriek⟩

variable {A B : CommRingCat.{u}} [IsNoetherianRing A]

/-- The laws determine each `f^!`.
Catalogue: rt-def-d-crystal-x. -/
theorem nonempty_functor_iso (sh sh' : CommRingCat.UpperShriek.{u}) (f : A ⟶ B)
    (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) :
    Nonempty (sh.functor f hq ht ≅ sh'.functor f hq ht) :=
  UpperShriek.nonempty_functor_iso sh sh' f hq ht

open UpperShriek in
/-- The laws determine the system up to a unique isomorphism.
Catalogue: rt-def-d-crystal-x. -/
theorem existsUnique_iso (sh sh' : CommRingCat.UpperShriek.{u}) :
    ∃! α : ∀ (A B : CommRingCat.{u}) (_ : IsNoetherianRing A) (f : A ⟶ B) (_ : IsQuasiFinite f),
        Comparison sh sh' f,
      (∀ (A B C : CommRingCat.{u}) (_ : IsNoetherianRing A) (_ : IsNoetherianRing B) (f : A ⟶ B)
        (g : B ⟶ C) (_ : IsQuasiFinite f) (_ : IsQuasiFinite g),
          α A C _ (f ≫ g) _ = (α A B _ f _).comp (α B C _ g _)) ∧
      (∀ (A B : CommRingCat.{u}) (_ : IsNoetherianRing A) (f : A ⟶ B) (_ : IsQuasiFinite f)
        (hf : f.hom.Finite), α A B _ f _ = .ofFinite sh sh' f hf) ∧
      (∀ (A B : CommRingCat.{u}) (_ : IsNoetherianRing A) (f : A ⟶ B) (_ : IsQuasiFinite f)
        (hf : f.hom.Etale), α A B _ f _ = .ofEtale sh sh' f hf) :=
  existsUnique_comparison sh sh'

/-- Over all commutative rings there is no such system: for some finite `f` and étale `g` with étale
`f ≫ g`, the functors `C ⊗_A -` and `C ⊗_B Hom_A(B, -)` differ.
Catalogue: rt-def-d-crystal-x. -/
theorem exists_isEmpty_iso : ∃ (A B C : CommRingCat.{0}) (f : A ⟶ B) (g : B ⟶ C),
    f.hom.Finite ∧ g.hom.Etale ∧ (f ≫ g).hom.Etale ∧
      IsEmpty (ModuleCat.extendScalars.{0, 0, 0} (f ≫ g).hom ≅
        ModuleCat.coextendScalars f.hom ⋙ ModuleCat.extendScalars g.hom) :=
  ⟨.of NonNoetherian.ring, .of ℤ, .of (Localization.Away (2 : ℤ)),
    CommRingCat.ofHom NonNoetherian.toInt, CommRingCat.ofHom NonNoetherian.invTwo,
    NonNoetherian.finite_toInt, NonNoetherian.etale_invTwo, NonNoetherian.etale_comp,
    NonNoetherian.isEmpty_iso⟩

end UpperShriek

section FormalExtension

/-- The pullbacks extend to formal schemes.
Catalogue: rt-con-extension-f-quasi-finite-morphisms-formal-algebraic-spaces. -/
theorem exists_formalExtension : ∃ sh : CommRingCat.UpperShriek.{u}, Nonempty sh.FormalExtension :=
  ⟨upperShriek, ⟨⟨fun _ _ _ _ _ _ _ _ => Limits.getColimitCocone _⟩⟩⟩

variable {sh : CommRingCat.UpperShriek.{u}} (E : sh.FormalExtension) {A B : CommRingCat.{u}}
  [IsNoetherianRing A] [IsNoetherianRing B] (I : Ideal A) (J : Ideal B) [IsAdicComplete I A]
  [IsAdicComplete J B] (f : A ⟶ B) (hIJ : I ≤ J.comap f.hom)
  (hq : (Ideal.quotientMap J f.hom hIJ).QuasiFinite)
  (ht : (Ideal.quotientMap J f.hom hIJ).FiniteType)

/-- On schemes, which are the formal schemes with a nilpotent ideal of definition, `f̂^! = f^!`.
Catalogue: rt-con-extension-f-quasi-finite-morphisms-formal-algebraic-spaces. -/
theorem formalExtension_iso_of_isNilpotent (hJ : IsNilpotent J) (hq' : f.hom.QuasiFinite)
    (ht' : f.hom.FiniteType) :
    Nonempty ((E.union I J f hIJ hq ht).cocone.pt ≅ sh.functor f hq' ht') :=
  have ⟨_, hn⟩ := hJ
  UpperShriek.nonempty_iso_of_pow_eq_bot sh _ hn hq' ht'

/-- `f̂^! M` is a discrete module: its elements are killed by powers of `J`.
Catalogue: rt-con-extension-f-quasi-finite-morphisms-formal-algebraic-spaces. -/
theorem formalExtension_isDiscrete (M : ModuleCat.{u} A)
    (x : (E.union I J f hIJ hq ht).cocone.pt.obj M) : ∃ n, ∀ b ∈ J ^ n, b • x = 0 :=
  UpperShriek.exists_pow_smul_eq_zero sh _ M x

/-- If `B/Jⁿ` is finite over `A`, the elements of `f̂^! M` killed by `Jⁿ` are the `A`-linear maps
`B/Jⁿ → M`.
Catalogue: rt-con-extension-f-quasi-finite-morphisms-formal-algebraic-spaces. -/
theorem formalExtension_dual (n : ℕ)
    (hf : (f ≫ CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))).hom.Finite) (M : ModuleCat.{u} A) :
    ∃ i : (ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ n))).obj
        ((ModuleCat.coextendScalars.{u} (f ≫ CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))).hom).obj
          M) ⟶ (E.union I J f hIJ hq ht).cocone.pt.obj M,
      Function.Injective i ∧ ∀ x, x ∈ Set.range i ↔ ∀ b ∈ J ^ n, b • x = 0 := by
  let e := (ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ n))).mapIso
    ((sh.finiteIso _ (.of_finite hf) (.of_finite hf) hf).symm.app M)
  have he : Function.Bijective e.hom := ConcreteCategory.bijective_of_isIso e.hom
  let c := E.union I J f hIJ hq ht
  refine ⟨e.hom ≫ (c.cocone.ι.app n).app M, ?_, fun x => ?_⟩
  · exact (UpperShriek.union_injective sh J f _ _ M c.isColimit n).comp he.1
  · refine Iff.trans ?_ (UpperShriek.mem_range_union sh J f _ _ M c.isColimit n x)
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := he.2 y
      exact ⟨z, rfl⟩

end FormalExtension

section PowerSeries

variable {sh : CommRingCat.UpperShriek.{0}}

open PowerSeries in
/-- `ℚ → ℚ[[x]]/(x)` is surjective. -/
theorem surjective_mk_comp_C : Function.Surjective
    ((Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ)})).comp (C (R := ℚ))) := fun y => by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨constantCoeff p, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff]
  simp

open PowerSeries in
/-- `Spf ℚ[[x]] → Spec ℚ` is finite on the reductions. -/
theorem finite_quotientMap_C : (Ideal.quotientMap (Ideal.span {(X : PowerSeries ℚ)})
    (CommRingCat.ofHom (C (R := ℚ))).hom (bot_le (a := (Ideal.span {X}).comap _))).Finite :=
  .of_surjective _ fun y => (surjective_mk_comp_C y).imp' (Ideal.Quotient.mk ⊥) fun _ h => h

open PowerSeries in
/-- `ℚ[[x]]/(x²)` is finite over `ℚ`. -/
theorem finite_mk_comp_C : ((Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ)} ^ 2)).comp
    (C (R := ℚ))).Finite := by
  have h : ((Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ)})).comp (C (R := ℚ))).Finite :=
    .of_surjective _ surjective_mk_comp_C
  have h2 := ComplementaryLemmas.Thickening.quasiFinite_mk_pow_comp (Submodule.fg_span_singleton _)
    (.of_finite h) (.of_finite h) 2
  have key {R : Type} [CommRing R] {f : ℚ →+* R} (h : f.QuasiFinite) : f.Finite := by
    algebraize [f]
    exact Module.Finite.of_quasiFinite
  exact key h2

open PowerSeries in
/-- The coefficient of `x` on `ℚ[[x]]/(x²)`. -/
def linearCoeff : PowerSeries ℚ ⧸ Ideal.span {(X : PowerSeries ℚ)} ^ 2 →+ ℚ :=
  QuotientAddGroup.lift (Ideal.span {(X : PowerSeries ℚ)} ^ 2).toAddSubgroup
    (coeff (R := ℚ) 1).toAddMonoidHom fun p hp => by
      replace hp : p ∈ Ideal.span {(X : PowerSeries ℚ)} ^ 2 := hp
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff] at hp
      exact hp 1 one_lt_two

open PowerSeries in
/-- For `f̂ : Spf ℚ[[x]] → Spec ℚ`, some elements of `f̂^! ℚ` are killed by `x²` and not by `x`: the
coefficient of `x`.
Catalogue: rt-con-extension-f-quasi-finite-morphisms-formal-algebraic-spaces. -/
theorem exists_smul_ne_zero (E : sh.FormalExtension) :
    ∃ y : (E.union (A := .of ℚ) (B := .of (PowerSeries ℚ)) ⊥ (Ideal.span {X}) (CommRingCat.ofHom C)
        bot_le (.of_finite finite_quotientMap_C) (.of_finite finite_quotientMap_C)).cocone.pt.obj
          (ModuleCat.of ℚ ℚ), (X : PowerSeries ℚ) ^ 2 • y = 0 ∧ (X : PowerSeries ℚ) • y ≠ 0 := by
  let g := CommRingCat.ofHom (C (R := ℚ)) ≫
    CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ)} ^ 2))
  obtain ⟨i, hi, hi'⟩ := formalExtension_dual E (A := .of ℚ) (B := .of (PowerSeries ℚ)) ⊥
    (Ideal.span {X}) (CommRingCat.ofHom C) bot_le (.of_finite finite_quotientMap_C)
    (.of_finite finite_quotientMap_C) 2 finite_mk_comp_C (ModuleCat.of ℚ ℚ)
  let φ : (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ)} ^ 2))).obj
      ((ModuleCat.coextendScalars.{0} g.hom).obj (ModuleCat.of ℚ ℚ)) :=
    (ModuleCat.CoextendScalars.equiv _ _).symm (AddMonoidHom.toRatLinearMap
      (M := (ModuleCat.restrictScalars g.hom).obj (ModuleCat.of _ _)) (M₂ := ModuleCat.of ℚ ℚ)
      linearCoeff)
  refine ⟨i φ, ((hi' _).1 ⟨φ, rfl⟩) _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) 2),
    fun h => ?_⟩
  have h1 : (X : PowerSeries ℚ) • φ = 0 :=
    hi ((map_smul i.hom (X : PowerSeries ℚ) φ).trans (h.trans (map_zero i.hom).symm))
  have h2 : linearCoeff (1 * Ideal.Quotient.mk _ X) = 0 :=
    congrArg (fun ψ => ModuleCat.CoextendScalars.equiv g.hom (ModuleCat.of ℚ ℚ) ψ
      (1 : PowerSeries ℚ ⧸ Ideal.span {(X : PowerSeries ℚ)} ^ 2)) h1
  rw [one_mul] at h2
  exact one_ne_zero ((coeff_one_X (R := ℚ)).symm.trans h2)

end PowerSeries

section Covering

variable {k : CommRingCat.{u}} {X : Scheme.{u}} {π : X ⟶ Spec k} (T : X.Crystalline π)

/-- The preimages of `(S, Ŝ)` in an étale covering of `Ŝ` cover `(S, Ŝ)`.
Catalogue: rt-con-crystalline-site. -/
theorem ofArrows_mem_crystallineTopology {ι : Type*} {R : ι → CommRingCat.{u}}
    (f : ∀ i, T.obj.ring ⟶ R i) (hf : ∀ i, (f i).hom.Etale)
    (h : ∀ p, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (f i).hom)) :
    Sieve.ofArrows _ (fun i => preimageHom T (f i) (hf i)) ∈ crystallineTopology X π T := by
  refine Precoverage.generate_mem_toGrothendieck ⟨?_, ?_⟩
  · rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    exact (ofArrows_mem_precoverage_iff @Etale).2 ⟨h, fun i => HasRingHomProperty.Spec_iff.2 (hf i)⟩
  · rintro _ _ ⟨i⟩
    rfl

end Covering

section Topology

variable {k : CommRingCat.{u}} (X : Scheme.{u}) (π : X ⟶ Spec k)

/-- The functions on `Ŝ` form a sheaf.
Catalogue: rt-con-crystalline-site. -/
theorem crystallineTopology_isSheaf : Presieve.IsSheaf (crystallineTopology X π)
    (crystallineStructurePresheaf X π ⋙ forget CommRingCat) :=
  isSheaf_structurePresheaf

/-- The invertible functions on `Ŝ` form a sheaf.
Catalogue: rt-con-crystalline-site. -/
theorem crystallineTopology_isSheaf_units : Presieve.IsSheaf (crystallineTopology X π)
    (crystallineUnits X π ⋙ forget CommGrpCat) :=
  isSheaf_units X π

/-- The functions on `Ŝ` that vanish on `S` form a sheaf.
Catalogue: rt-con-crystalline-site. -/
theorem crystallineTopology_isSheaf_ideal :
    Presieve.IsSheaf (crystallineTopology X π) (idealSubfunctor X π).toFunctor :=
  isSheaf_ideal X π

variable {X π}

/-- A function on `Ŝ` vanishes on `S` if it does so on a covering.
Catalogue: rt-con-crystalline-site. -/
theorem mem_ideal_of_mem_crystallineTopology {T : X.Crystalline π} {S : Sieve T}
    (hS : S ∈ crystallineTopology X π T) {x : T.obj.ring}
    (hx : ∀ ⦃T'⦄ (φ : T' ⟶ T), S φ → φ.hom.ringHom.hom x ∈ T'.obj.ideal) : x ∈ T.obj.ideal := by
  obtain ⟨R, hR, hle⟩ := (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition
    (J := covering X π)).1 hS
  exact mem_ideal_of_covering hR fun T' φ hφ => hx φ (hle _ _ hφ)

end Topology

section DCrystal

variable {sh : CommRingCat.UpperShriek.{0}}

/-- There are D-crystals.
Catalogue: rt-def-d-crystal-x. -/
theorem exists_dCrystal : ∃ sh : CommRingCat.UpperShriek.{0},
    Nonempty (DCrystal sh (Spec (CommRingCat.of ℚ)) (𝟙 _)) :=
  ⟨upperShriek, ⟨pointCrystal _ ℚ (ModuleCat.of ℚ ℚ)⟩⟩

/-- All systems of pullbacks have the same D-crystals.
Catalogue: rt-def-d-crystal-x. -/
theorem exists_dCrystal_equivalence (sh sh' : CommRingCat.UpperShriek.{u}) {k : CommRingCat.{u}}
    {X : Scheme.{u}} [IsLocallyNoetherian X] (π : X ⟶ Spec k) :
    ∃ e : DCrystal sh X π ≌ DCrystal sh' X π, ∀ M T, (e.functor.obj M).obj T = M.obj T :=
  ⟨UpperShriek.crystalEquivalence sh sh', fun _ _ => rfl⟩

/-- A `ℚ`-algebra of dimension three. -/
abbrev threeDim : CommRingCat.{0} := CommRingCat.of (TrivSqZeroExt ℚ (ℚ × ℚ))

/-- The pair `(S, S)` with `S = Spec R` finite over `ℚ`. -/
def finitePair (R : CommRingCat.{0}) (s : CommRingCat.of ℚ ⟶ R) (hs : s.hom.Finite) :
    (Spec (CommRingCat.of ℚ)).Crystalline (𝟙 _) :=
  have h : (s ≫ CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal R))).hom.Finite :=
    .comp (.of_surjective _ Ideal.Quotient.mk_surjective) hs
  ⟨⟨R, s, ⊥, Spec.map (s ≫ CommRingCat.ofHom (Ideal.Quotient.mk ⊥)),
    HasRingHomProperty.Spec_iff.2 (.of_finite h), HasRingHomProperty.Spec_iff.2 (.of_finite h),
    Submodule.fg_bot, Category.comp_id _⟩, 1, pow_one _⟩

/-- The module of functions of `threeDim` is not the dual vector space. -/
theorem isEmpty_iso_dual (g : CommRingCat.of ℚ ⟶ threeDim) :
    IsEmpty (ModuleCat.of threeDim threeDim ≅
      (ModuleCat.coextendScalars.{0, 0, 0} g.hom).obj (ModuleCat.of ℚ ℚ)) := by
  refine ⟨fun e => ?_⟩
  let φ : TrivSqZeroExt ℚ (ℚ × ℚ) →+ ℚ :=
    (ModuleCat.CoextendScalars.equiv g.hom _ (e.hom (1 : threeDim))).toAddMonoidHom
  obtain ⟨n, hn, hφ⟩ : ∃ n : ℚ × ℚ, n ≠ 0 ∧ φ (TrivSqZeroExt.inr n) = 0 := by
    have key (a b : ℚ) : φ (TrivSqZeroExt.inr (a, b)) =
        a * φ (TrivSqZeroExt.inr (1, 0)) + b * φ (TrivSqZeroExt.inr (0, 1)) := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_rat_smul, ← map_rat_smul, ← map_add,
        ← TrivSqZeroExt.inr_smul, ← TrivSqZeroExt.inr_smul, ← TrivSqZeroExt.inr_add]
      simp
    by_cases h0 : φ (TrivSqZeroExt.inr (0, 1)) = 0
    · exact ⟨(0, 1), by simp, h0⟩
    · refine ⟨(φ (TrivSqZeroExt.inr (0, 1)), -φ (TrivSqZeroExt.inr (1, 0))), fun h => h0 ?_, ?_⟩
      · exact congrArg Prod.fst h
      · rw [key]
        ring
  have h (x : threeDim) : ModuleCat.CoextendScalars.equiv g.hom _
      (e.hom (TrivSqZeroExt.inr n : threeDim)) x = 0 := by
    have h1 : e.hom (TrivSqZeroExt.inr n : threeDim) =
        (TrivSqZeroExt.inr n : threeDim) • e.hom (1 : threeDim) := by
      rw [← map_smul]
      exact congrArg _ (mul_one (TrivSqZeroExt.inr n : TrivSqZeroExt ℚ (ℚ × ℚ))).symm
    rw [h1, ModuleCat.CoextendScalars.smul_apply]
    have h2 : (x * TrivSqZeroExt.inr n : TrivSqZeroExt ℚ (ℚ × ℚ)) =
        TrivSqZeroExt.fst x • TrivSqZeroExt.inr n := by
      ext <;> simp
    change φ (x * TrivSqZeroExt.inr n) = 0
    rw [h2, map_rat_smul, hφ, smul_zero]
  have h2 : e.hom (TrivSqZeroExt.inr n : threeDim) = 0 :=
    (ModuleCat.CoextendScalars.equiv g.hom _).injective (LinearMap.ext h)
  have h3 := (ConcreteCategory.bijective_of_isIso e.hom).1 (h2.trans (map_zero e.hom.hom).symm)
  exact hn (congrArg TrivSqZeroExt.snd h3)

/-- The modules `O(Ŝ)` do not form a D-crystal: for `S` finite over `ℚ` the pullback of `ℚ` to
`S` is the dual of `O(S)`.
Catalogue: rt-def-d-crystal-x. -/
theorem not_dCrystal_structure (M : DCrystal sh (Spec (CommRingCat.of ℚ)) (𝟙 _)) :
    ¬ ∀ T : (Spec (CommRingCat.of ℚ)).Crystalline (𝟙 _),
      Nonempty (M.obj T ≅ ModuleCat.of T.obj.ring T.obj.ring) := by
  intro h
  have hs : (algebraMap ℚ threeDim).Finite :=
    RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite ℚ (ℚ × ℚ × ℚ)))
  let T := finitePair threeDim (CommRingCat.ofHom (algebraMap ℚ threeDim)) hs
  obtain ⟨φ⟩ := Crystalline.nonempty_hom_point ℚ T
  obtain ⟨e⟩ := h T
  obtain ⟨e'⟩ := h (Crystalline.point (CommRingCat.of ℚ))
  have hφ : φ.hom.ringHom.hom.Finite := by
    rwa [show φ.hom.ringHom.hom = algebraMap ℚ threeDim from RingHom.ext_rat _ _]
  obtain ⟨e''⟩ := M.nonempty_iso_coextendScalars φ hφ
  exact (isEmpty_iso_dual φ.hom.ringHom).false
    (e.symm ≪≫ e'' ≪≫ (ModuleCat.coextendScalars φ.hom.ringHom.hom).mapIso e')

end DCrystal

section Line

open Polynomial

/-- The top forms on the affine line are a D-crystal.
Catalogue: rt-def-d-crystal-x. -/
theorem exists_dCrystal_line (k : CommRingCat.{u}) [IsNoetherianRing k] :
    ∃ M : DCrystal upperShriek (Spec (.of k[X])) (UpperShriek.lineMap k),
      Nonempty (M.obj (UpperShriek.lineSelf k) ≅ ModuleCat.of (CommRingCat.of k[X]) k[X]) :=
  ⟨_, UpperShriek.nonempty_lineCrystal_obj_iso (UpperShriek.topForms k)⟩

/-- `ℚ[x] → ℚ[ε]`, `x ↦ cε`. -/
def toDual (c : ℚ) : ℚ[X] →+* DualNumber ℚ := eval₂RingHom (algebraMap ℚ _) (c • DualNumber.eps)

/-- `Spec ℚ[ε]` is finite over the line. -/
theorem finite_toDual (c : ℚ) : (toDual c).Finite := by
  have h : (algebraMap ℚ (DualNumber ℚ)).Finite :=
    RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite ℚ (ℚ × ℚ)))
  refine .of_comp_finite (f := C) ?_
  rwa [show (toDual c).comp C = algebraMap ℚ _ from RingHom.ext_rat _ _]

/-- All `toDual c` agree modulo `ε`. -/
theorem mk_comp_toDual (c : ℚ) : (Ideal.Quotient.mk (RingHom.ker dualFst)).comp (toDual c) =
    (Ideal.Quotient.mk (RingHom.ker dualFst)).comp (toDual 0) := by
  refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, RingHom.mem_ker]
  simp [toDual, dualFst]

/-- `Spec ℚ` is finite over the line. -/
theorem finite_mk_comp_toDual : RingHom.Finite (B := DualNumber ℚ ⧸ RingHom.ker dualFst)
    ((Ideal.Quotient.mk (RingHom.ker dualFst)).comp (toDual 0)) :=
  .comp (.of_surjective _ Ideal.Quotient.mk_surjective) (finite_toDual 0)

/-- The thickening `Spec ℚ[ε]` of the origin of the affine line. -/
def originPair : (Spec (.of ℚ[X])).Crystalline (UpperShriek.lineMap (.of ℚ)) where
  obj :=
    { ring := .of (DualNumber ℚ)
      structureMap := CommRingCat.ofHom (algebraMap ℚ _)
      ideal := RingHom.ker dualFst
      toX := Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mk (RingHom.ker dualFst)).comp (toDual 0)))
      quasiFinite := HasRingHomProperty.Spec_iff.2 (.of_finite finite_mk_comp_toDual)
      finiteType := HasRingHomProperty.Spec_iff.2 (.of_finite finite_mk_comp_toDual)
      ideal_fg := show (RingHom.ker dualFst).FG by
        rw [ker_dualFst]; exact Submodule.fg_span_singleton _
      toX_comp_π := by
        rw [UpperShriek.lineMap, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_rat _ _)) }
  property := ⟨2, ker_dualFst_sq.trans Ideal.zero_eq_bot.symm⟩

/-- The tangent vectors at the origin extend its inclusion into the line. -/
def originHom (c : ℚ) : originPair ⟶ UpperShriek.lineSelf (.of ℚ) :=
  ⟨⟨(CommRingCat.ofHom (toDual c) : CommRingCat.of ℚ[X] ⟶ CommRingCat.of (DualNumber ℚ)),
    CommRingCat.hom_ext (RingHom.ext_rat _ _), bot_le,
    .of_finite (finite_toDual c), .of_finite (finite_toDual c),
    (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (mk_comp_toDual c)))⟩⟩

variable {N : ModuleCat.{0} (CommRingCat.of ℚ[X])} (h : ∀ m : N, (X : ℚ[X]) • m = 0)

include h

/-- If `x` kills `N`, then `ε` kills `Hom(ℚ[ε], N)` along `x ↦ ε`. -/
theorem eps_smul_eq_zero
    (ψ : (ModuleCat.coextendScalars.{0} (CommRingCat.ofHom (toDual 1)).hom).obj N) :
    (DualNumber.eps : DualNumber ℚ) • ψ = 0 := by
  refine (ModuleCat.CoextendScalars.equiv _ _).injective
    (LinearMap.ext fun (b : DualNumber ℚ) => ?_)
  refine Eq.trans ?_ (((ModuleCat.CoextendScalars.equiv _ _ ψ).map_smul (X : ℚ[X]) b).trans (h _))
  refine congrArg (ModuleCat.CoextendScalars.equiv _ _ ψ) (?_ : b * DualNumber.eps = toDual 1 X * b)
  simp [toDual, mul_comm]

/-- If `x` kills `N` and `N` is not zero, then `ε` does not kill `Hom(ℚ[ε], N)` along `x ↦ 0`. -/
theorem exists_eps_smul_apply (m : N) :
    ∃ φ : (ModuleCat.coextendScalars.{0} (CommRingCat.ofHom (toDual 0)).hom).obj N,
      ModuleCat.CoextendScalars.equiv _ _ ((DualNumber.eps : DualNumber ℚ) • φ)
        (1 : DualNumber ℚ) = m := by
  have hp (p : ℚ[X]) (n : N) : p • n = (C (p.coeff 0) : ℚ[X]) • n := by
    conv_lhs => rw [← p.divX_mul_X_add]
    rw [add_smul, mul_smul, h, smul_zero, zero_add]
  have h0 (p : ℚ[X]) (b : DualNumber ℚ) :
      TrivSqZeroExt.snd (toDual 0 p * b) = p.coeff 0 * TrivSqZeroExt.snd b := by
    have : toDual 0 p = algebraMap ℚ _ (p.coeff 0) := by simp [toDual]
    simp [this, TrivSqZeroExt.algebraMap_eq_inl]
  refine ⟨(ModuleCat.CoextendScalars.equiv _ _).symm
    ⟨⟨fun b => (C (TrivSqZeroExt.snd (b : DualNumber ℚ)) : ℚ[X]) • m, fun b c => ?_⟩,
      fun p b => ?_⟩, ?_⟩
  · exact (congrArg (fun q : ℚ[X] => q • m) (C_add (R := ℚ))).trans (add_smul _ _ _)
  · refine (congrArg (fun q : ℚ => (C q : ℚ[X]) • m) (h0 p b)).trans ?_
    rw [C_mul, mul_smul, ← hp]
    rfl
  · refine (congrArg (fun q : ℚ => (C q : ℚ[X]) • m) (?_ : TrivSqZeroExt.snd
      (1 * DualNumber.eps : DualNumber ℚ) = 1)).trans (one_smul _ m)
    simp

/-- A nonzero module killed by `x` is not the value of a D-crystal on the line.
Catalogue: rt-def-d-crystal-x. -/
theorem isEmpty_iso_of_X_smul {sh : CommRingCat.UpperShriek.{0}} [Nontrivial N]
    (M : DCrystal sh (Spec (.of ℚ[X])) (UpperShriek.lineMap (.of ℚ))) :
    IsEmpty (M.obj (UpperShriek.lineSelf (.of ℚ)) ≅ N) := by
  refine ⟨fun e₀ => ?_⟩
  obtain ⟨e⟩ := M.nonempty_iso_coextendScalars (originHom 0) (finite_toDual 0)
  obtain ⟨e'⟩ := M.nonempty_iso_coextendScalars (originHom 1) (finite_toDual 1)
  obtain ⟨m, hm⟩ := exists_ne (0 : N)
  obtain ⟨φ, hφ⟩ := exists_eps_smul_apply h m
  let i : (ModuleCat.coextendScalars.{0} (CommRingCat.ofHom (toDual 0)).hom).obj N ≅
      (ModuleCat.coextendScalars.{0} (CommRingCat.ofHom (toDual 1)).hom).obj N :=
    (ModuleCat.coextendScalars (toDual 0)).mapIso e₀.symm ≪≫ e.symm ≪≫ e' ≪≫
      (ModuleCat.coextendScalars (toDual 1)).mapIso e₀
  have h1 : (DualNumber.eps : DualNumber ℚ) • φ = 0 :=
    (ConcreteCategory.bijective_of_isIso i.hom).1 ((map_smul i.hom.hom _ φ).trans
      ((eps_smul_eq_zero h _).trans (map_zero i.hom.hom).symm))
  rw [h1, map_zero] at hφ
  exact hm hφ.symm

end Line

end ComplementaryLemmas.Crystal

end
