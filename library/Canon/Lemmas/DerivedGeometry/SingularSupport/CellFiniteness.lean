import Canon.Lemmas.DerivedGeometry.DGHom.FiniteMaps
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeStep
import Canon.Lemmas.DerivedGeometry.SingularSupport.FiniteResolution
import Canon.Lemmas.DerivedGeometry.SingularSupport.NilpotentClasses
import Canon.Lemmas.DerivedGeometry.SingularSupport.NilpotentPerfect
import Canon.Lemmas.DerivedGeometry.SingularSupport.TotalHomFinite
import Canon.Lemmas.DerivedGeometry.SingularSupport.Thick
import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroSection

/-!
# Finiteness and perfectness for modules with finitely many cells in each degree

Let `F` be semifree with finitely many generators in each degree, none below some degree, and
homology bounded above, over an algebra with finitely generated `H₀` and perfect differentials of
amplitude `[0, 1]`.  Coning off the classes of degree two one at a time ends at a retract of a
finite module, so maps from `F` into a coherent module form a finite module over the ring of
functions on the singularities, and `F` is a retract of a finite module as soon as the classes are
nilpotent on its identity.

* `DerivedGeometry.DG.finite_totalHom_of_cells`: finiteness;
* `DerivedGeometry.DG.isRetractOfFinite_of_support_subset`: perfectness from the support;
* `DerivedGeometry.DG.support_subset_of_isRetractOfFinite`: the converse.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule CommDGAlgCat

namespace DerivedGeometry.DG

variable {k : Type u} [Field k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (G : FreeGenerators R)
  [Algebra.FiniteType k R.zeroHomology] (hA : (differentials R).IsPerfectOfTorAmplitude 0 1)

include G hA

variable [Fact (IsSemifree R)]

/-- Classes nilpotent on the identity make a module of cells a retract of a finite one. -/
theorem isRetractOfFinite_of_pow_smul_id {F : SemifreeModule R.obj}
    (hfin : ∀ q, {i | F.degree i = q}.Finite) {a : ℤ} (hbelow : ∀ i, a ≤ F.degree i) {c : ℤ}
    (hF : ∀ n, c < n → F.toDGModule.HomologyVanishes n) [Module.Finite R.zeroHomology (DegreeTwoClass R)]
    (hnil : ∀ x : DegreeTwoClass R, ∃ q : ℕ,
      SymmetricAlgebra.ι R.zeroHomology (DegreeTwoClass R) x ^ q •
        DirectSum.of (fun n => homHomology F.toDGModule F.toDGModule n) 0 (homId F.toDGModule) = 0) :
    F.IsRetractOfFinite := by
  obtain ⟨s, v, hv⟩ := Module.Finite.exists_fin (R := R.zeroHomology) (M := DegreeTwoClass R)
  choose ξ hξ using fun t => QuotientAddGroup.mk_surjective (v t)
  have hspan : ∀ x, x ∈ Submodule.span R.zeroHomology (Set.range fun t => homClass (ξ t)) := by
    intro x
    rw [show (fun t => homClass (ξ t)) = v from funext hξ, hv]
    trivial
  obtain ⟨p, hp⟩ := exists_pow_ι_smul_id (Set.finite_range v) hv fun x _ => hnil x
  obtain ⟨Q, hQ, hQfin, -, hQvan⟩ := FreeGenerators.exists_finite_resolution_residue G
    (fun _ he _ ha => G.eq_zero_of_neg he ha) hA
  exact SemifreeModule.isRetractOfFinite_of_nilpotent G hA hQ hQfin
    (fun m hm q hq => hQvan m hm q fun h => absurd h.2 (by omega)) ξ hspan hfin hbelow hF
    fun η => (pow_ι_smul_id_eq_zero_iff η p).1 (hp _)

/-- **Finiteness.** -/
theorem finite_totalHom_of_cells [Module.Finite R.zeroHomology (DegreeTwoClass R)]
    {F : SemifreeModule R.obj} (hfin : ∀ q, {i | F.degree i = q}.Finite) {a : ℤ}
    (hbelow : ∀ i, a ≤ F.degree i) {c : ℤ} (hF : ∀ n, c < n → F.toDGModule.HomologyVanishes n)
    {W : SemifreeModule R.obj} (hW : W.toDGModule.IsCoherent) :
    Module.Finite (SingularityRing R) (TotalHom F W) := by
  classical
  have : IsNoetherianRing R.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing (SingularityRing R) := SymmetricAlgebra.isNoetherianRing_of_finite
  have hneg : ∀ e < 0, R.obj.deg e = ⊥ := fun e he =>
    eq_bot_iff.2 fun x hx => G.eq_zero_of_neg he hx
  obtain ⟨⟨lo, hi, hvan⟩, hWfin⟩ := hW
  obtain ⟨s, v, hv⟩ := Module.Finite.exists_fin (R := R.zeroHomology) (M := DegreeTwoClass R)
  let idT := fun F : SemifreeModule R.obj =>
    DirectSum.of (fun n => homHomology F.toDGModule F.toDGModule n) 0 (homId F.toDGModule)
  suffices h : ∀ (j : ℕ) (F : SemifreeModule R.obj) (a c : ℤ),
      (∀ q, {i | F.degree i = q}.Finite) → (∀ i, a ≤ F.degree i) →
      (∀ n, c < n → F.toDGModule.HomologyVanishes n) →
      (∀ t : Fin s, j ≤ t.val → ∃ q : ℕ,
        SymmetricAlgebra.ι R.zeroHomology (DegreeTwoClass R) (v t) ^ q • idT F = 0) →
      Module.Finite (SingularityRing R) (TotalHom F W) from
    h s F a c hfin hbelow hF fun t ht => absurd t.isLt ht.not_gt
  intro j
  induction j with
  | zero =>
    intro F a c hfin hbelow hF hnil
    obtain ⟨p, hp⟩ := exists_pow_ι_smul_id (F := F) (Set.finite_range v) hv fun x hx => by
      obtain ⟨t, rfl⟩ := hx
      exact hnil t (Nat.zero_le _)
    have hret := isRetractOfFinite_of_pow_smul_id G hA hfin hbelow hF fun x => ⟨p, hp x⟩
    obtain ⟨N, hN⟩ := hret.exists_homHomology_eq_zero hneg (W := W.toDGModule) (a := lo) (b := hi)
      hvan
    exact TotalHom.finite_of_bounded hN fun n => hret.finite_homHomology hWfin n
  | succ j ih =>
    intro F a c hfin hbelow hF hnil
    by_cases hj : j < s
    swap
    · exact ih F a c hfin hbelow hF fun t ht => absurd t.isLt (by omega)
    obtain ⟨η, hη⟩ := QuotientAddGroup.mk_surjective (v ⟨j, hj⟩)
    have hχ : homClass (⟨F.chiMap (derivationOfCycle η), F.chiMap_mem _⟩ :
        homCycles F.toDGModule F.toDGModule (-2)) = contractAtiyah F (v ⟨j, hj⟩) := by
      rw [← hη]
      exact (contractAtiyah_homClass F η).symm
    obtain ⟨K, i, p, hKfin, hKlow, hKbdd, hif, hfp, hfac₁, hfac₂, -⟩ :=
      SemifreeModule.exists_coneStep (⟨F.chiMap (derivationOfCycle η), F.chiMap_mem _⟩ :
        homCycles F.toDGModule F.toDGModule (-2))
    have : Module.Finite (SingularityRing R) (TotalHom K W) := by
      refine ih K _ _ (hKfin hfin) (hKlow a hbelow) (hKbdd c hF) fun t ht => ?_
      rcases ht.eq_or_lt with h | h
      · obtain rfl : t = ⟨j, hj⟩ := Fin.ext h.symm
        exact ⟨2, sq_ι_smul_id_eq_zero (ξ := v ⟨j, hj⟩) hfac₁ rfl (hχ ▸ hif) (hχ ▸ hfp rfl)⟩
      · obtain ⟨q, hq⟩ := hnil t h
        exact ⟨2 * q, pow_two_mul_ι_smul_id_eq_zero hfac₁ hq⟩
    refine TotalHom.finite_of_precomp (K := K) (homClass p) (v ⟨j, hj⟩) (fun {n m} hm y hy => ?_)
      (b := hi - a) fun n hn x =>
        SemifreeModule.homHomology_eq_zero_of_sub_lt hneg hbelow (fun m h => hvan m (Or.inr h)) hn x
    obtain ⟨z, hz⟩ := hfac₂ W.toDGModule (j := m + 2) hm (by ring) y hy
    exact ⟨z, by rw [← hχ]; exact hz⟩

omit [Algebra ℚ k] [Algebra.FiniteType k R.zeroHomology] hA in
/-- A retract of a finite module with bounded homology has singular support in the zero
section. -/
theorem support_subset_of_isRetractOfFinite {F : SemifreeModule R.obj} (hF : F.IsRetractOfFinite)
    {lo hi : ℤ} (hvan : ∀ n, n < lo ∨ hi < n → F.toDGModule.HomologyVanishes n) :
    mapSupport F ⊆ zeroSectionLocus R := by
  obtain ⟨N, hN⟩ := hF.exists_homHomology_eq_zero
    (fun e he => eq_bot_iff.2 fun x hx => G.eq_zero_of_neg he hx) hvan
  refine mapSupport_subset_support.trans ((Module.support_subset_zeroLocus_iff_of_forall_smul
    (DirectSum.of (fun n => homHomology F.toDGModule F.toDGModule n) 0 (homId F.toDGModule))
    fun t ht m => smul_eq_zero_of_smul_id_eq_zero ht m).2 ?_)
  rintro _ ⟨ξ, rfl⟩
  refine ⟨N.natAbs + 1, ?_⟩
  have hpow : ∀ q : ℕ, ∃ y, SymmetricAlgebra.ι R.zeroHomology (DegreeTwoClass R) ξ ^ q •
      DirectSum.of (fun n => homHomology F.toDGModule F.toDGModule n) 0 (homId F.toDGModule) =
        DirectSum.of _ (-2 * (q : ℤ)) y := by
    intro q
    induction q with
    | zero => exact ⟨homId F.toDGModule, by rw [pow_zero, one_smul]; rfl⟩
    | succ q ih =>
      obtain ⟨y, hy⟩ := ih
      rw [pow_succ', mul_smul, hy, ι_smul_of]
      have e : ∀ (j : ℤ) (z : homHomology F.toDGModule F.toDGModule j),
          j = -2 * ((q + 1 : ℕ) : ℤ) → ∃ w, DirectSum.of
            (fun n => homHomology F.toDGModule F.toDGModule n) j z =
              DirectSum.of _ (-2 * ((q + 1 : ℕ) : ℤ)) w := by
        rintro j z rfl
        exact ⟨z, rfl⟩
      exact e _ _ (by push_cast; ring)
  obtain ⟨y, hy⟩ := hpow (N.natAbs + 1)
  rw [hy, hN _ (by rw [abs_of_neg (by omega)]; omega) y, map_zero]

/-- A module of cells with support in the zero section is a retract of a finite one. -/
theorem isRetractOfFinite_of_support_subset [Module.Finite R.zeroHomology (DegreeTwoClass R)]
    {F : SemifreeModule R.obj} (hfin : ∀ q, {i | F.degree i = q}.Finite) {a : ℤ}
    (hbelow : ∀ i, a ≤ F.degree i) {c : ℤ} (hF : ∀ n, c < n → F.toDGModule.HomologyVanishes n)
    (hsupp : Module.support _ (TotalHom F F) ⊆ zeroSectionLocus R) : F.IsRetractOfFinite :=
  isRetractOfFinite_of_pow_smul_id G hA hfin hbelow hF fun x =>
    Module.support_subset_zeroLocus_iff.1 hsupp _ ⟨x, rfl⟩ _

end DerivedGeometry.DG
