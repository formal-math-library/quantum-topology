import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareSemifree
import Canon.Lemmas.DerivedGeometry.EtaleLift.StandardModel
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.RingHom.Etale

/-!
# Homology and localisation at elements of `H₀`

Every element of `H₀(R)` of a semifree algebra is inverted by a flat map to a semifree algebra
with homology in degree zero the localisation.  A module over `H₀(R)` all of whose localisations
at generators of the unit ideal vanish, or are finitely generated, has the same property.

## Main results

* `DerivedGeometry.exists_localisation_model`: the models of the basic opens.
* `DerivedGeometry.DGModule.homologyVanishes_iff_subsingleton`,
  `DerivedGeometry.DGModule.hasFiniteHomology_iff_finite`: the conditions on homology as modules.
* `LinearMap.IsSemilinearBaseChange.subsingleton_of_localisation`,
  `LinearMap.IsSemilinearBaseChange.finite_of_localisation`: locality.
-/

universe u

open CategoryTheory

noncomputable section

namespace LinearMap.IsSemilinearBaseChange

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

/-- An element with zero image in the base change to a localisation at `a` is killed by a power
of `a`. -/
theorem exists_pow_smul_eq_zero {S N : Type u} [CommRing S] [AddCommGroup N] [Module S N]
    {φ : R →+* S} {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange) {a : R}
    (ha : letI := φ.toAlgebra; IsLocalization.Away a S) {m : M} (hm : g m = 0) :
    ∃ n : ℕ, a ^ n • m = 0 := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g' : M →ₗ[R] N :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  have : IsLocalizedModule (Submonoid.powers a) g' :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers a) S g').2 hg
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers a) g').1
    (show g' m = g' 0 from hm.trans (map_zero g).symm)
  exact ⟨n, by simpa [Submonoid.smul_def] using hn⟩

/-- The image of the base change to a localisation at `a` generates up to powers of `a`. -/
theorem exists_pow_smul_mem_span {S N : Type u} [CommRing S] [AddCommGroup N] [Module S N]
    {φ : R →+* S} {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange) {a : R}
    (ha : letI := φ.toAlgebra; IsLocalization.Away a S) [Module.Finite S N] :
    ∃ s : Set M, s.Finite ∧ ∀ m, ∃ n : ℕ, a ^ n • m ∈ Submodule.span R s := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g' : M →ₗ[R] N :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  have : IsLocalizedModule (Submonoid.powers a) g' :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers a) S g').2 hg
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := S) (M := N)
  classical
  let s := IsLocalizedModule.finsetIntegerMultiple (Submonoid.powers a) g' T
  refine ⟨s, s.finite_toSet, fun m => ?_⟩
  obtain ⟨⟨_, n₁, rfl⟩, hn₁⟩ := multiple_mem_span_of_mem_localization_span (Submonoid.powers a) S
    (T : Set N) (g' m) (hT ▸ Submodule.mem_top)
  rw [Submonoid.smul_def, ← map_smul g'] at hn₁
  obtain ⟨⟨_, n₂, rfl⟩, hn₂⟩ := IsLocalizedModule.smul_mem_finsetIntegerMultiple_span
    (Submonoid.powers a) g' _ T hn₁
  refine ⟨n₂ + n₁, ?_⟩
  rwa [Submonoid.smul_def, ← mul_smul, ← pow_add] at hn₂

variable {ι : Type*} (a : ι → R) {S N : ι → Type u}
  [∀ i, CommRing (S i)] [∀ i, AddCommGroup (N i)] [∀ i, Module (S i) (N i)]
  {φ : ∀ i, R →+* S i} {g : ∀ i, M →ₛₗ[φ i] N i}

/-- A module whose localisations at generators of the unit ideal vanish vanishes. -/
theorem subsingleton_of_localisation (ha : Ideal.span (Set.range a) = ⊤)
    (hg : ∀ i, (g i).IsSemilinearBaseChange)
    (hloc : ∀ i, letI := (φ i).toAlgebra; IsLocalization.Away (a i) (S i))
    (h : ∀ i, Subsingleton (N i)) : Subsingleton M := by
  refine subsingleton_of_forall_eq 0 fun m => Submodule.mem_bot R |>.1 ?_
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem ⊥ _ ha m ?_
  rintro ⟨_, i, rfl⟩
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero (hg i) (hloc i) (m := m) (@Subsingleton.elim _ (h i) _ _)
  exact ⟨n, (Submodule.mem_bot R).2 hn⟩

/-- A module whose localisations at generators of the unit ideal are finite is finite. -/
theorem finite_of_localisation [Finite ι] (ha : Ideal.span (Set.range a) = ⊤)
    (hg : ∀ i, (g i).IsSemilinearBaseChange)
    (hloc : ∀ i, letI := (φ i).toAlgebra; IsLocalization.Away (a i) (S i))
    (h : ∀ i, Module.Finite (S i) (N i)) : Module.Finite R M := by
  choose s hs hs' using fun i => exists_pow_smul_mem_span (hg i) (hloc i)
  refine ⟨Submodule.fg_def.2 ⟨⋃ i, s i, Set.finite_iUnion hs, top_le_iff.1 fun m _ => ?_⟩⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ ha m ?_
  rintro ⟨_, i, rfl⟩
  obtain ⟨n, hn⟩ := hs' i m
  exact ⟨n, Submodule.span_mono (Set.subset_iUnion s i) hn⟩

end LinearMap.IsSemilinearBaseChange

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- An element of `H₀` of a semifree algebra is inverted by a flat map of semifree algebras that
is a localisation on `H₀`. -/
theorem exists_localisation_model (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (a : R.1.zeroHomology) :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1), CommDGAlgCat.IsFlatMap φ ∧
      letI := (CommDGAlgCat.zeroHomologyMap φ).toRingHom.toAlgebra
      IsLocalization.Away a S.1.zeroHomology := by
  let c := CommDGAlgCat.zeroClassEquiv R.1
  let L := Localization.Away (c a)
  have hL : (algebraMap R.1.homologyZero L).Etale :=
    RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (c a))
  obtain ⟨n, f, E, F, e, he, hF, P, -⟩ := CommDGAlgCat.exists_standard_model _ hL
  refine ⟨⟨E, P.isSemifree R.2⟩, F, hF, ?_⟩
  let := (CommDGAlgCat.zeroHomologyMap F).toRingHom.toAlgebra
  let := ((algebraMap R.1.homologyZero L).comp c.toRingHom).toAlgebra
  have : IsLocalization.Away a L := by
    have h := IsLocalization.isLocalization_of_base_ringEquiv (M := Submonoid.powers (c a)) L
      c.symm
    rw [Submonoid.map_powers] at h
    convert! h using 2
    exact (c.symm_apply_apply a).symm
  let e' : L ≃ₐ[R.1.zeroHomology] E.zeroHomology :=
    AlgEquiv.ofRingEquiv (f := e.trans (CommDGAlgCat.zeroClassEquiv E).symm) fun r =>
      ((CommDGAlgCat.zeroClassEquiv E).symm_apply_eq).2 ((he (c r)).trans
        (CommDGAlgCat.zeroClassEquiv_zeroHomologyMap F r).symm)
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers a) e'

namespace DGModule

variable {A : CommDGAlgCat.{u} k} {M : DGModule A.obj}

omit [Algebra ℚ k] in
/-- Homology vanishes when the homology module is trivial. -/
theorem homologyVanishes_iff_subsingleton (n : ℤ) :
    M.HomologyVanishes n ↔ Subsingleton (M.homology n) := by
  rw [QuotientAddGroup.subsingleton_iff, AddSubgroup.addSubgroupOf_eq_top]
  rfl

omit [Algebra ℚ k] in
/-- Combinations of cycles with cycles of degree zero as coefficients are cycles. -/
theorem closure_smul_le_cycles {n : ℤ} {s : Set M.carrier} (hs : s ⊆ M.cycles n) :
    AddSubgroup.closure {y | ∃ a ∈ A.obj.deg 0, A.obj.d a = 0 ∧ ∃ x ∈ s, a • x = y} ≤
      M.cycles n := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨a, ha, hda, x, hx, rfl⟩
  refine ⟨by simpa using M.smul_mem ha (hs hx).1, ?_⟩
  show M.d (a • x) = 0
  simp [M.d_smul x ha, hda, show M.d x = 0 from (hs hx).2]

omit [Algebra ℚ k] in
/-- Homology is finitely generated when the homology module is finite over `H₀`. -/
theorem hasFiniteHomology_iff_finite (n : ℤ) :
    M.HasFiniteHomology n ↔ Module.Finite (CommDGAlgCat.zeroHomology A) (M.homology n) := by
  classical
  refine ⟨fun ⟨s, hs, hgen⟩ => ?_, fun h => ?_⟩
  · let f : s → M.homology n := fun x => QuotientAddGroup.mk ⟨x.1, hs x.2⟩
    refine ⟨Submodule.fg_def.2 ⟨_, Set.finite_range f, top_le_iff.1 fun c _ => ?_⟩⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨y, hy, b, hb, e⟩ := AddSubgroup.mem_sup.1 (hgen z.2)
    have key : ∀ hy' : y ∈ M.cycles n, (QuotientAddGroup.mk ⟨y, hy'⟩ : M.homology n) ∈
        Submodule.span (CommDGAlgCat.zeroHomology A) (Set.range f) := by
      clear e
      induction hy using AddSubgroup.closure_induction with
      | mem y h =>
        obtain ⟨a, ha, hda, x, hx, rfl⟩ := h
        intro _
        exact Submodule.smul_mem _ (CommDGAlgCat.toZeroHomology A ⟨a, ha, hda⟩)
          (Submodule.subset_span (Set.mem_range_self (f := f) ⟨x, hx⟩))
      | zero => intro _; exact zero_mem _
      | add y y' hy hy' ih ih' =>
        intro _
        exact add_mem (ih (closure_smul_le_cycles hs hy)) (ih' (closure_smul_le_cycles hs hy'))
      | neg y hy ih => intro _; exact neg_mem (ih (closure_smul_le_cycles hs hy))
    have hy' : y ∈ M.cycles n := closure_smul_le_cycles hs hy
    convert key hy' using 1
    exact (QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2
      (show z.1 - y ∈ M.boundaries n by rwa [← e, add_sub_cancel_left])))
  · obtain ⟨T, hT⟩ := h.fg_top
    choose l hl using fun c : M.homology n => QuotientAddGroup.mk_surjective c
    refine ⟨T.image fun c => (l c).1, fun x hx => ?_, fun z hz => ?_⟩
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
      exact (l c).2
    · suffices ∀ c : M.homology n, c ∈ Submodule.span (CommDGAlgCat.zeroHomology A)
          (T : Set (M.homology n)) → ∀ w : M.cycles n, QuotientAddGroup.mk w = c →
            w.1 ∈ AddSubgroup.closure {y | ∃ a ∈ A.obj.deg 0, A.obj.d a = 0 ∧
              ∃ x ∈ T.image fun c => (l c).1, a • x = y} ⊔ M.boundaries n from
        this _ (hT ▸ Submodule.mem_top) ⟨z, hz⟩ rfl
      intro c hc
      induction hc using Submodule.closure_induction with
      | zero =>
        intro w hw
        exact AddSubgroup.mem_sup_right ((QuotientAddGroup.eq_zero_iff w).1 hw)
      | add c c' hc hc' ih ih' =>
        intro w hw
        have := add_mem (ih (w - l c') (by rw [QuotientAddGroup.mk_sub, hw, hl, add_sub_cancel_right]))
          (ih' (l c') (hl c'))
        simpa using this
      | smul_mem r c hc =>
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        intro w hw
        refine AddSubgroup.mem_sup.2 ⟨a.1 • (l c).1, AddSubgroup.subset_closure
          ⟨a.1, a.2.1, a.2.2, _, Finset.mem_image_of_mem _ hc, rfl⟩, w.1 - a.1 • (l c).1, ?_,
          add_sub_cancel _ _⟩
        have hmem := (QuotientAddGroup.eq_iff_sub_mem (N := (M.boundaries n).addSubgroupOf
          (M.cycles n))).1 (hw.trans (congrArg (CommDGAlgCat.toZeroHomology A a • ·) (hl c).symm))
        exact hmem

end DGModule

end DerivedGeometry

end
