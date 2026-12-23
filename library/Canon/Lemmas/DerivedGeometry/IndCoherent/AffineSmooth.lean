import Canon.Lemmas.DerivedGeometry.IndCoherent.AffineSmoothRegular
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport
import Canon.Lemmas.RingTheory.RegularLocal.GlobalDimension
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Canon.Lemmas.RingTheory.SyzygyFactor
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Coherent modules are perfect exactly over classical smooth algebras

Let `R` be a connective algebra over a field of characteristic zero with `H₀` of finite type and
finitely generated homology.  If `R` is discrete and `H₀` smooth, every coherent semifree module
is a retract of a finite one.  Conversely, if that is so and `R` itself is coherent, `R` is
discrete and `H₀` is smooth.  Without the last assumption this fails: over a polynomial algebra
on one generator of degree two every coherent module is perfect.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.3.

## Main results

* `DerivedGeometry.isRetractOfFinite_of_isCoherent_of_smooth`.
* `DerivedGeometry.homologyVanishes_and_smooth_of_forall_isRetractOfFinite`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

open CommDGAlgCat SemifreeModule

section Regular

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
  {F : SemifreeModule R.obj}

/-- Over a discrete algebra with `H₀` of finite global dimension for finite modules, the cocycles
of a module with finitely many generators in each degree lift well above its homology. -/
theorem liftsCocycles_of_globalDimension (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0)
    {d : ℕ} (hd : ∀ (M : ModuleCat.{u} R.zeroHomology), Module.Finite R.zeroHomology M →
      HasProjectiveDimensionLE M d)
    (hfin : ∀ q, {i | F.degree i = q}.Finite) {a b : ℤ} (ha : ∀ i, a ≤ F.degree i)
    (hdisc : ∀ t : ℤ, 1 ≤ t → (DGModule.self R.obj).HomologyVanishes t)
    (hb : ∀ q, b < q → F.toDGModule.HomologyVanishes q) {W : DGModule R.obj} {n q : ℤ}
    (hq : b + d + 1 < q) : F.LiftsCocycles W n q := by
  classical
  let A := R.zeroHomology
  have hfree : ∀ q, Module.Projective A (F.classPiece q) := fun q =>
    Module.Projective.of_equiv (Finsupp.supportedEquivFinsupp {i | F.degree i = q}).symm
  have : Module.Finite A (F.classPiece b) :=
    have := (hfin b).to_subtype
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp {i | F.degree i = b}).symm
  have hP : ∀ q, (F.classPiece (q + 1)).map (F.classD hR) ≤ F.classPiece q := fun q =>
    Submodule.map_le_iff_le_comap.2 fun x hx => by simpa using F.classD_mem hR hx
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 + 1 := ⟨q - 2, by ring⟩
  refine liftsCocycles_of_factor hR fun N _ _ Φ hΦ => ?_
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_factor_of_exact (F.classD hR) F.classPiece
    (F.classD_classD hR) hP (b := b) 
    (fun q hq x hx hdx => exists_classD_eq ha hdisc (hb q hq) hx hdx)
    hd (q := p) (by omega) Φ fun x hx => by
      refine LinearMap.mem_ker.1 ((Finsupp.supported_eq_span_single A _).le.trans
        (Submodule.span_le.2 ?_) hx : x ∈ LinearMap.ker (Φ ∘ₗ F.classD hR))
      rintro _ ⟨j, hj, rfl⟩
      change Φ (F.classD hR (Finsupp.single j 1)) = 0
      rw [F.classD_single hR]
      exact hΦ j hj
  refine ⟨Ψ ∘ₗ Finsupp.restrictDom A A {i | F.degree i = p + 1}, fun i hi => ?_⟩
  rw [hΨ _ (Finsupp.single_mem_supported A _ hi)]
  refine congrArg Ψ (Subtype.ext ?_)
  rw [Finsupp.restrictDom_apply, ← F.classD_single hR]
  exact ((Finsupp.filter_eq_self_iff _ _).2 fun j hj => (Finsupp.mem_supported _ _).1
    (hP (p + 1) ⟨_, Finsupp.single_mem_supported A _ hi, rfl⟩)
    (Finsupp.mem_support_iff.2 hj)).symm

end Regular

variable {k : Type u} [Field k] [CharZero k] {R : CommDGAlgCat.{u} k}
  (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0)
  (hfinH : ∀ n, (DGModule.self R.obj).HasFiniteHomology n)
  [Algebra.FiniteType k R.zeroHomology]

include hR hfinH in
/-- **Coherent modules over a classical smooth algebra are perfect.** -/
theorem isRetractOfFinite_of_isCoherent_of_smooth
    (hdisc : ∀ n : ℤ, n ≠ 0 → (DGModule.self R.obj).HomologyVanishes n)
    (hsmooth : Algebra.Smooth k R.zeroHomology) {F : SemifreeModule R.obj}
    (hF : F.toDGModule.IsCoherent) : F.IsRetractOfFinite := by
  have hA : ∀ e < 0, R.obj.deg e = ⊥ := fun e he => eq_bot_iff.2 fun x hx => hR e he x hx
  have := Algebra.FiniteType.isNoetherianRing k R.zeroHomology
  have := (Algebra.smooth_iff_isRegularRing k R.zeroHomology).1 hsmooth
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    ‹Algebra.FiniteType k R.zeroHomology›
  have hdim : ringKrullDim R.zeroHomology ≤ m := by
    refine (ringKrullDim_le_of_surjective f.toRingHom hf).trans (le_of_eq ?_)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_fin, zero_add]
  obtain ⟨F', hcells, ⟨a, ha⟩, ⟨b, hb⟩, f', g, hfg, -⟩ :=
    DG.exists_finiteCells_equiv hA hfinH hF
  refine IsRetractOfFinite.of_retract ?_ g f' hfg
  refine isRetractOfFinite_of_liftsCocycles hA (b + m + 1)
    (((Set.finite_Icc a (b + m + 1)).biUnion fun q _ => hcells q).subset fun i hi =>
      Set.mem_biUnion (x := F'.degree i) ⟨ha i, hi⟩ rfl) fun W q hq => ?_
  exact liftsCocycles_of_globalDimension hR
    (fun M _ => IsRegularRing.hasProjectiveDimensionLE_of_ringKrullDim_le hdim M) hcells ha
    (fun t ht => hdisc t (by omega)) hb hq

include hR hfinH in
/-- **Perfection of the coherent modules with cyclic homology in degree zero alone, over a
coherent algebra, forces classical smooth.** -/
theorem homologyVanishes_and_smooth_of_forall_isRetractOfFinite
    (hbdd : (DGModule.self R.obj).IsCoherent)
    (hperf : ∀ F : SemifreeModule R.obj, F.toDGModule.IsCoherent →
      (∀ n : ℤ, n ≠ 0 → F.toDGModule.HomologyVanishes n) →
      (∃ x₀ ∈ F.toDGModule.cycles 0,
        F.toDGModule.cycles 0 ≤ F.toDGModule.zeroSpan {x₀} ⊔ F.toDGModule.boundaries 0) →
      F.IsRetractOfFinite) :
    (∀ n : ℤ, n ≠ 0 → (DGModule.self R.obj).HomologyVanishes n) ∧
      Algebra.Smooth k R.zeroHomology := by
  have := Algebra.FiniteType.isNoetherianRing k R.zeroHomology
  obtain ⟨⟨a, b, hab⟩, -⟩ := hbdd
  have hdisc := homologyVanishes_self_of_forall_isRetractOfFinite hR hfinH hperf (b := b.toNat)
    fun n hn => hab n (Or.inr (by omega))
  exact ⟨hdisc, (Algebra.smooth_iff_isRegularRing k R.zeroHomology).2
    (isRegularRing_of_forall_isRetractOfFinite hR hfinH hperf fun t ht => hdisc t (by omega))⟩

end DerivedGeometry
