import Canon.FieldTheory.Galois.CohomologicalDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.SetTheory.Cardinal.Finite

open CategoryTheory Limits

namespace CohomologicalDimensionSanity

/-- For a discretely topologised group every cochain is continuous, so continuous cohomology is
abstract group cohomology in every degree. (Helper.) -/
theorem nonempty_inhomogeneousCohomology_iso_of_discreteTopology {k G : Type} [CommRing k]
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] (A : Rep.{0} k G)
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
    (hA : Continuous fun p : G × A => A.ρ p.1 p.2) (n : ℕ) :
    Nonempty (ContinuousCohomology.inhomogeneousCohomology A hA n ≅ groupCohomology A n) := by
  let e : ContinuousCohomology.inhomogeneousCochains A hA ≅
      groupCohomology.inhomogeneousCochains A :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => LinearEquiv.toModuleIso
        { toFun := fun f : C(Fin n → G, A) => (f : (Fin n → G) → A)
          invFun := fun f => ⟨f, continuous_of_discreteTopology⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      (by
        rintro i _ rfl
        ext f : 2
        simp only [ContinuousCohomology.inhomogeneousCochains, CochainComplex.of_d]
        rfl)
  exact ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso e⟩

/-- For `G` discrete, `Hⁿ(G, M)` of a discrete `G`-module is Mathlib's `groupCohomology`.
(Helper.) -/
theorem cohomology_iso_groupCohomology {G : Type} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalGroup G] (M : DiscreteRep ℤ G) (n : ℕ) :
    Nonempty (DiscreteRep.cohomology M n ≅ groupCohomology M.obj n) := by
  let _ : TopologicalSpace M.obj := ⊥
  have _ : DiscreteTopology M.obj := ⟨rfl⟩
  have _ : ∀ [SMul ℤ M.obj], ContinuousConstSMul ℤ M.obj :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  exact nonempty_inhomogeneousCohomology_iso_of_discreteTopology _ _ n

/-- Continuous cohomology of a trivial group in degree `0` is `M`, non-zero for `M ≠ 0`.
(Helper.) -/
theorem nontrivial_inhomogeneousCohomology_zero {k G : Type} [CommRing k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton G] (A : Rep.{0} k G)
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A] [Nontrivial A]
    (hA : Continuous fun p : G × A => A.ρ p.1 p.2) :
    Nontrivial (ContinuousCohomology.inhomogeneousCohomology A hA 0) := by
  have hρ : ∀ (g : G) (x : A), A.ρ g x = x := fun g x => by
    rw [Subsingleton.elim g 1, map_one, Module.End.one_apply]
  let K := ContinuousCohomology.inhomogeneousCochains A hA
  have hd : K.d 0 1 = 0 := by
    ext f : 2
    change C(Fin 0 → G, A) at f
    refine ContinuousMap.ext fun g => ?_
    change (_root_.inhomogeneousCochains.d A 0).hom (⇑f) g = 0
    rw [_root_.inhomogeneousCochains.d_hom_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hρ, add_zero]
    rw [Subsingleton.elim (Fin.contractNth _ _ g) (fun i => g i.succ)]
    simp
  have e : K.homology 0 ≅ K.X 0 :=
    (asIso (K.homologyπ 0)).symm ≪≫ K.iCyclesIso 0 1 (by simp) hd
  exact e.toLinearEquiv.toEquiv.nontrivial (β := C(Fin 0 → G, A))

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The cohomology of a trivial group vanishes in positive degrees. (Helper.) -/
theorem isZero_cohomology_succ_of_subsingleton [Subsingleton G] (M : DiscreteRep ℤ G) (q : ℕ) :
    IsZero (M.cohomology (q + 1)) := by
  obtain ⟨e⟩ := cohomology_iso_groupCohomology M (q + 1)
  exact (isZero_groupCohomology_succ_of_subsingleton M.obj q).of_iso e

/-- `H⁰` of a trivial group with coefficients in `M ≠ 0` is non-zero. (Helper.) -/
theorem nontrivial_cohomology_zero_of_subsingleton [Subsingleton G] (M : DiscreteRep ℤ G)
    [Nontrivial M.obj] : Nontrivial (M.cohomology 0) := by
  let _ : TopologicalSpace M.obj := ⊥
  have _ : DiscreteTopology M.obj := ⟨rfl⟩
  have _ : ∀ [SMul ℤ M.obj], ContinuousConstSMul ℤ M.obj :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  exact nontrivial_inhomogeneousCohomology_zero _ _

/-- For the trivial group, `H^q(G, A)[p^∞] = 0` for every discrete module `A` and `q > 0`.
(Helper.) -/
theorem primaryComponent_eq_bot_of_subsingleton [Subsingleton G] (p : ℕ) (A : DiscreteRep ℤ G)
    (q : ℕ) (hq : (0 : ℕ∞) < q) : AddCommGroup.primaryComponent (A.cohomology q) p = ⊥ := by
  obtain ⟨q, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by
    have : q ≠ 0 := by rintro rfl; simp at hq
    omega⟩
  have := ModuleCat.isZero_iff_subsingleton.1 (isZero_cohomology_succ_of_subsingleton A q)
  exact (AddSubgroup.eq_bot_iff_forall _).2 fun x _ => Subsingleton.elim x 0

end Group

/-- A module with trivial action is discrete. (Helper.) -/
theorem isDiscrete_trivial {G : Type} [Group G] [TopologicalSpace G] (V : Type)
    [AddCommGroup V] : (Rep.trivial ℤ G V).IsDiscrete := by
  let _ : TopologicalSpace V := ⊥
  exact continuous_snd

/-- The trivial discrete `G`-module `ℤ/p`. (Helper term.) -/
abbrev trivialZMod (G : Type) [Group G] [TopologicalSpace G] (p : ℕ) : DiscreteRep ℤ G :=
  ⟨Rep.trivial ℤ G (ZMod p), isDiscrete_trivial _⟩

/-- For a discrete group `G` of prime order `p`, `H¹(G, ℤ/p)[p^∞] ≠ 0`: it is
`Hom(G, ℤ/p) ≅ ℤ/p`, killed by `p`. (Helper.) -/
theorem primaryComponent_cohomology_one_ne_bot (p : ℕ) [Fact p.Prime] {G : Type} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] (hG : Nat.card G = p) :
    AddCommGroup.primaryComponent (DiscreteRep.cohomology (trivialZMod G p) 1) p ≠ ⊥ := by
  obtain ⟨e⟩ := cohomology_iso_groupCohomology (trivialZMod G p) 1
  let L := (e ≪≫ groupCohomology.H1IsoOfIsTrivial (Rep.trivial ℤ G (ZMod p))).toLinearEquiv
  let φ : Additive G ≃+ ZMod p := addEquivOfPrimeCardEq (G := Additive G) hG (Nat.card_zmod p)
  let φ' : Additive G →+ Rep.trivial ℤ G (ZMod p) := φ.toAddMonoidHom
  have hp : p • φ' = 0 := AddMonoidHom.ext fun x => by
    rw [AddMonoidHom.nsmul_apply, AddMonoidHom.zero_apply]
    change p • (φ x : ZMod p) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  intro h
  have hmem : L.symm φ' ∈
      AddCommGroup.primaryComponent (DiscreteRep.cohomology (trivialZMod G p) 1) p := by
    refine AddCommGroup.mem_primaryComponent.2 ⟨1, ?_⟩
    rw [pow_one]
    exact (map_nsmul L.symm p φ').symm.trans ((congrArg L.symm hp).trans (map_zero L.symm))
  rw [h, AddSubgroup.mem_bot, LinearEquiv.map_eq_zero_iff] at hmem
  have h0 : φ' = 0 := hmem
  obtain ⟨x, hx⟩ := φ.surjective 1
  have h1 : φ x = 0 := DFunLike.congr_fun h0 x
  exact one_ne_zero (hx.symm.trans h1)

/-- A `p`-primary component that does not vanish is carried along an isomorphism. (Helper.) -/
theorem primaryComponent_ne_bot_of_iso {M N : ModuleCat ℤ} (e : M ≅ N) (p : ℕ)
    (h : AddCommGroup.primaryComponent N p ≠ ⊥) : AddCommGroup.primaryComponent M p ≠ ⊥ := by
  intro hM
  apply h
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.1 hx
  let L := e.toLinearEquiv
  have hmem : L.symm x ∈ AddCommGroup.primaryComponent M p :=
    AddCommGroup.mem_primaryComponent.2 ⟨n, by rw [← map_nsmul, hn, map_zero]⟩
  rw [hM, AddSubgroup.mem_bot, LinearEquiv.map_eq_zero_iff] at hmem
  exact hmem

/-- For a group `H` of prime order `p` and odd `i`, `Hⁱ(H, ℤ/p)[p^∞] ≠ 0`: by the periodic
resolution of a finite cyclic group, `Hⁱ(H, ℤ/p) = ker N / im(ρ(g) - 1)`, and on the trivial
module `ℤ/p` both maps vanish, so the class of `1` is non-zero and killed by `p`. (Helper.) -/
theorem primaryComponent_groupCohomology_odd_ne_bot (p : ℕ) [hp : Fact p.Prime] {H : Type}
    [Group H] (hH : Nat.card H = p) (i : ℕ) (hi : Odd i) :
    AddCommGroup.primaryComponent (groupCohomology (Rep.trivial ℤ H (ZMod p)) i) p ≠ ⊥ := by
  have : Finite H := Nat.finite_of_card_ne_zero (hH ▸ hp.out.ne_zero)
  have : IsCyclic H := isCyclic_of_prime_card hH
  let _ : CommGroup H := IsCyclic.commGroup
  let _ : Fintype H := Fintype.ofFinite H
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  let A := Rep.trivial ℤ H (ZMod p)
  have hN : (1 : ZMod p) ∈ LinearMap.ker A.norm.hom.toLinearMap := by
    rw [LinearMap.mem_ker]
    change A.ρ.norm 1 = 0
    simp [Representation.norm, A, ← Nat.card_eq_fintype_card, hH]
  let π := Rep.FiniteCyclicGroup.groupCohomologyπOdd A g hg i hi
  intro h
  have hmem : π ⟨1, hN⟩ ∈ AddCommGroup.primaryComponent (groupCohomology A i) p := by
    refine AddCommGroup.mem_primaryComponent.2 ⟨1, ?_⟩
    rw [pow_one, ← map_nsmul]
    convert map_zero π.hom
    ext
    simp
  rw [h, AddSubgroup.mem_bot, Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff] at hmem
  obtain ⟨y, hy⟩ := hmem
  have hy' : (y : ZMod p) - y = 1 := hy
  simp at hy'

/-- The discrete `G`-module `Coind_S^G(ℤ/p)` coinduced from the trivial `S`-module `ℤ/p`, for a
subgroup `S` of a discrete group `G`. (Helper term.) -/
noncomputable abbrev coindZMod (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (p : ℕ) (S : Subgroup G) : DiscreteRep ℤ G :=
  ⟨Rep.coind S.subtype (Rep.trivial ℤ S (ZMod p)), by
    let _ : TopologicalSpace (Rep.coind S.subtype (Rep.trivial ℤ S (ZMod p))) := ⊥
    have : DiscreteTopology (Rep.coind S.subtype (Rep.trivial ℤ S (ZMod p))) := ⟨rfl⟩
    exact continuous_of_discreteTopology⟩

/-- A separably closed field has trivial absolute Galois group. (Helper.) -/
theorem subsingleton_absoluteGaloisGroupOf (k Ks : Type) [Field k] [Field Ks] [Algebra k Ks]
    [IsSepClosure k Ks] [IsSepClosed k] : Subsingleton (Field.absoluteGaloisGroupOf k Ks) :=
  ⟨fun σ τ => AlgEquiv.ext fun x => by
    obtain ⟨a, rfl⟩ := IsSepClosed.algebraMap_surjective k Ks x
    rw [σ.commutes, τ.commutes]⟩

/-- `ℂ` is a separable closure of `ℝ`. (Helper instance.) -/
instance isSepClosure_real_complex : IsSepClosure ℝ ℂ :=
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  inferInstance

/-- `G_ℝ = Gal(ℂ/ℝ)` has order `2`. (Helper.) -/
theorem card_absoluteGaloisGroupOf_real : Nat.card (Field.absoluteGaloisGroupOf ℝ ℂ) = 2 :=
  (IsGalois.card_aut_eq_finrank (F := ℝ) (E := ℂ)).trans Complex.finrank_real_complex

section Group

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Degenerate case: the trivial group has `cd_p = 0` for every `p`.
Catalogue: nt-def-p-cohomological-dimension. -/
theorem pCohomologicalDimension_of_subsingleton [Subsingleton G] (p : ℕ) :
    ContinuousCohomology.pCohomologicalDimension p G = 0 :=
  nonpos_iff_eq_zero.1 (sInf_le (by
    simp only [Set.mem_ofPred_eq]
    exact fun A _ q hq => primaryComponent_eq_bot_of_subsingleton p A q hq))

/-- Non-instance: a discrete group of prime order `p` does not have `cd_p = 0`; `cd_p(G) ≥ 1`
(it is `∞`), witnessed by `H¹(G, ℤ/p) ≠ 0`.
Catalogue: nt-def-p-cohomological-dimension. -/
theorem one_le_pCohomologicalDimension_of_card [DiscreteTopology G] (p : ℕ) [Fact p.Prime]
    (hG : Nat.card G = p) : 1 ≤ ContinuousCohomology.pCohomologicalDimension p G := by
  refine le_sInf fun n hn => ?_
  rw [Set.mem_ofPred_eq] at hn
  by_contra h
  rw [not_le, Order.lt_one_iff] at h
  subst h
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact primaryComponent_cohomology_one_ne_bot p hG
    (hn (trivialZMod G p) (fun x => isOfFinAddOrder_of_finite x) 1 (by simp))

/-- If a torsion discrete module `A` has `Hⁱ(G, A)[p^∞] ≠ 0` in every odd degree `i`, then
`cd_p(G) = ∞`. (Helper.) -/
theorem pCohomologicalDimension_eq_top_of_odd (p : ℕ) (A : DiscreteRep ℤ G)
    (hA : IsAddTorsion A.obj)
    (h : ∀ i : ℕ, Odd i → AddCommGroup.primaryComponent (A.cohomology i) p ≠ ⊥) :
    ContinuousCohomology.pCohomologicalDimension p G = ⊤ := by
  refine sInf_eq_top.2 fun n hn => ?_
  rw [Set.mem_ofPred_eq] at hn
  by_contra hne
  obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.1 hne
  exact h (2 * m + 1) (odd_two_mul_add_one m)
    (hn A hA _ (ENat.natCast_lt_natCast.2 (by omega)))

/-- A discrete group of prime order `p` has `cd_p(G) = ∞`: `H^{2k+1}(G, ℤ/p) = ℤ/p` for every `k`.
Catalogue: nt-def-cohomological-dimension. -/
theorem pCohomologicalDimension_eq_top_of_card [DiscreteTopology G] (p : ℕ) [Fact p.Prime]
    (hG : Nat.card G = p) : ContinuousCohomology.pCohomologicalDimension p G = ⊤ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine pCohomologicalDimension_eq_top_of_odd G p (trivialZMod G p)
    (fun x => isOfFinAddOrder_of_finite x) fun i hi => ?_
  obtain ⟨e⟩ := cohomology_iso_groupCohomology (trivialZMod G p) i
  exact primaryComponent_ne_bot_of_iso e p (primaryComponent_groupCohomology_odd_ne_bot p hG i hi)

/-- Degenerate case: the trivial group has `scd_p = 0` for every `p`.
Catalogue: nt-def-p-cohomological-dimension. -/
theorem strictPCohomologicalDimension_of_subsingleton [Subsingleton G] (p : ℕ) :
    ContinuousCohomology.strictPCohomologicalDimension p G = 0 :=
  nonpos_iff_eq_zero.1 (sInf_le (by
    simp only [Set.mem_ofPred_eq]
    exact fun A q hq => primaryComponent_eq_bot_of_subsingleton p A q hq))

/-- Characterisation (easiest item): `cd_p(G) ≤ scd_p(G)`, the strict dimension bounding
cohomology of all discrete modules, not only the torsion ones.
Catalogue: nt-def-p-cohomological-dimension. -/
theorem pCohomologicalDimension_le_strict (p : ℕ) :
    ContinuousCohomology.pCohomologicalDimension p G ≤
      ContinuousCohomology.strictPCohomologicalDimension p G := by
  refine sInf_le_sInf fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢
  exact fun A _ q hq => hn A q hq

/-- Degenerate case: the trivial group has `cd = 0`.
Catalogue: nt-def-cohomological-dimension. -/
theorem cohomologicalDimension_of_subsingleton [Subsingleton G] :
    ContinuousCohomology.cohomologicalDimension G = 0 :=
  nonpos_iff_eq_zero.1 (iSup₂_le fun p _ => (pCohomologicalDimension_of_subsingleton G p).le)

/-- Non-instance: a discrete group of prime order does not have `cd = 0`.
Catalogue: nt-def-cohomological-dimension. -/
theorem cohomologicalDimension_ne_zero_of_card [DiscreteTopology G] (p : ℕ) [hp : Fact p.Prime]
    (hG : Nat.card G = p) : ContinuousCohomology.cohomologicalDimension G ≠ 0 := by
  have h : ContinuousCohomology.pCohomologicalDimension p G ≤
      ContinuousCohomology.cohomologicalDimension G :=
    le_iSup₂ (f := fun (q : ℕ) (_ : q.Prime) => ContinuousCohomology.pCohomologicalDimension q G)
      p hp.out
  exact Order.one_le_iff_ne_zero.1 ((one_le_pCohomologicalDimension_of_card G p hG).trans h)

/-- `cd_p(G) = ∞` for one prime `p` forces `cd(G) = ∞`. (Helper.) -/
theorem cohomologicalDimension_eq_top_of_pCohomologicalDimension (p : ℕ) (hp : p.Prime)
    (h : ContinuousCohomology.pCohomologicalDimension p G = ⊤) :
    ContinuousCohomology.cohomologicalDimension G = ⊤ :=
  top_le_iff.1 (h ▸ le_iSup₂ (f := fun (q : ℕ) (_ : q.Prime) =>
    ContinuousCohomology.pCohomologicalDimension q G) p hp)

/-- Test, prime order: a discrete group of prime order has `cd(G) = ∞` (Milne LEC §15, p. 105).
Catalogue: nt-def-cohomological-dimension. -/
theorem cohomologicalDimension_eq_top_of_card [DiscreteTopology G] (p : ℕ) [hp : Fact p.Prime]
    (hG : Nat.card G = p) : ContinuousCohomology.cohomologicalDimension G = ⊤ :=
  cohomologicalDimension_eq_top_of_pCohomologicalDimension G p hp.out
    (pCohomologicalDimension_eq_top_of_card G p hG)

/-- A non-trivial finite discrete group has `cd(G) = ∞` (Milne LEC §15, p. 105). A
subgroup `S` of prime order `p` (Cauchy) and Shapiro's lemma
`H^q(G, Coind_S^G(ℤ/p)) ≅ H^q(S, ℤ/p)` give `cd_p(G) = ∞`.
Catalogue: nt-def-cohomological-dimension. -/
theorem cohomologicalDimension_eq_top_of_finite [DiscreteTopology G] [Finite G]
    [Nontrivial G] : ContinuousCohomology.cohomologicalDimension G = ⊤ := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := G)).ne'
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hS : Nat.card (Subgroup.zpowers g) = p := (Nat.card_zpowers g).trans hg
  refine cohomologicalDimension_eq_top_of_pCohomologicalDimension G p hp
    (pCohomologicalDimension_eq_top_of_odd G p (coindZMod G p (Subgroup.zpowers g))
      (fun x => isOfFinAddOrder_of_finite x) fun i hi => ?_)
  obtain ⟨e⟩ := cohomology_iso_groupCohomology (coindZMod G p (Subgroup.zpowers g)) i
  exact primaryComponent_ne_bot_of_iso (e ≪≫ groupCohomology.coindIso _ i) p
    (primaryComponent_groupCohomology_odd_ne_bot p hS i hi)

/-- Degenerate case: the trivial group has `scd = 0`.
Catalogue: nt-def-cohomological-dimension. -/
theorem strictCohomologicalDimension_of_subsingleton [Subsingleton G] :
    ContinuousCohomology.strictCohomologicalDimension G = 0 :=
  nonpos_iff_eq_zero.1
    (iSup₂_le fun p _ => (strictPCohomologicalDimension_of_subsingleton G p).le)

/-- Non-instance: a discrete group of prime order does not have `scd = 0`.
Catalogue: nt-def-cohomological-dimension. -/
theorem strictCohomologicalDimension_ne_zero_of_card [DiscreteTopology G] (p : ℕ)
    [hp : Fact p.Prime] (hG : Nat.card G = p) :
    ContinuousCohomology.strictCohomologicalDimension G ≠ 0 := by
  have h : ContinuousCohomology.strictPCohomologicalDimension p G ≤
      ContinuousCohomology.strictCohomologicalDimension G :=
    le_iSup₂ (f := fun (q : ℕ) (_ : q.Prime) =>
      ContinuousCohomology.strictPCohomologicalDimension q G) p hp.out
  exact Order.one_le_iff_ne_zero.1 (((one_le_pCohomologicalDimension_of_card G p hG).trans
    (pCohomologicalDimension_le_strict G p)).trans h)

end Group

section SepClosed

variable (k Ks : Type) [Field k] [Field Ks] [Algebra k Ks] [IsSepClosure k Ks] [IsSepClosed k]

/-- A separably closed field has `cd(k) = 0`.
Catalogue: nt-not-cohomological-dimension-of-a-field. -/
theorem field_cohomologicalDimension_eq_zero_of_isSepClosed :
    Field.cohomologicalDimension k Ks = 0 :=
  have := subsingleton_absoluteGaloisGroupOf k Ks
  cohomologicalDimension_of_subsingleton _

/-- A separably closed field has `cd_p(k) = 0` for every `p`.
Catalogue: nt-not-cohomological-dimension-of-a-field. -/
theorem field_pCohomologicalDimension_eq_zero_of_isSepClosed (p : ℕ) :
    Field.pCohomologicalDimension p k Ks = 0 :=
  have := subsingleton_absoluteGaloisGroupOf k Ks
  pCohomologicalDimension_of_subsingleton _ p

/-- A separably closed field has `scd_p(k) = 0` for every `p`.
Catalogue: nt-not-cohomological-dimension-of-a-field. -/
theorem field_strictPCohomologicalDimension_eq_zero_of_isSepClosed (p : ℕ) :
    Field.strictPCohomologicalDimension p k Ks = 0 :=
  have := subsingleton_absoluteGaloisGroupOf k Ks
  strictPCohomologicalDimension_of_subsingleton _ p

/-- A separably closed field has `scd(k) = 0`.
Catalogue: nt-not-cohomological-dimension-of-a-field. -/
theorem field_strictCohomologicalDimension_eq_zero_of_isSepClosed :
    Field.strictCohomologicalDimension k Ks = 0 :=
  have := subsingleton_absoluteGaloisGroupOf k Ks
  strictCohomologicalDimension_of_subsingleton _

/-- Galois cohomology of a separably closed field vanishes in positive degrees.
Catalogue: nt-def-galois-cohomology. -/
theorem galoisCohomology_isZero_of_isSepClosed
    (A : DiscreteRep ℤ (Field.absoluteGaloisGroupOf k Ks)) (q : ℕ) :
    IsZero (Field.galoisCohomology k Ks A (q + 1)) :=
  have := subsingleton_absoluteGaloisGroupOf k Ks
  isZero_cohomology_succ_of_subsingleton A _

/-- Degree `0`: for a separably closed field, `H⁰(k, A) = A ≠ 0` when `A ≠ 0`.
Catalogue: nt-def-galois-cohomology. -/
theorem galoisCohomology_zero_nontrivial_of_isSepClosed
    (A : DiscreteRep ℤ (Field.absoluteGaloisGroupOf k Ks)) [Nontrivial A.obj] :
    Nontrivial (Field.galoisCohomology k Ks A 0) :=
  have := subsingleton_absoluteGaloisGroupOf k Ks
  nontrivial_cohomology_zero_of_subsingleton A

end SepClosed

section Real

/-- Non-instance: `H¹(ℝ, ℤ/2) ≠ 0`; Galois cohomology sees the non-trivial `G_ℝ`.
Catalogue: nt-def-galois-cohomology. -/
theorem galoisCohomology_real_one_nontrivial :
    Nontrivial
      (Field.galoisCohomology ℝ ℂ (trivialZMod (Field.absoluteGaloisGroupOf ℝ ℂ) 2) 1) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact primaryComponent_cohomology_one_ne_bot 2 card_absoluteGaloisGroupOf_real
    ((AddSubgroup.eq_bot_iff_forall _).2 fun x _ => @Subsingleton.elim _ h x 0)

/-- Non-instance: `ℝ` does not have `cd₂ = 0` (`cd₂(ℝ) = ∞`).
Catalogue: nt-not-cohomological-dimension-of-a-field. -/
theorem real_pCohomologicalDimension_two_ne_zero : Field.pCohomologicalDimension 2 ℝ ℂ ≠ 0 :=
  Order.one_le_iff_ne_zero.1
    (one_le_pCohomologicalDimension_of_card _ 2 card_absoluteGaloisGroupOf_real)

/-- Non-instance: `ℝ` does not have `scd₂ = 0`.
Catalogue: nt-not-cohomological-dimension-of-a-field. -/
theorem real_strictPCohomologicalDimension_two_ne_zero :
    Field.strictPCohomologicalDimension 2 ℝ ℂ ≠ 0 :=
  Order.one_le_iff_ne_zero.1
    ((one_le_pCohomologicalDimension_of_card _ 2 card_absoluteGaloisGroupOf_real).trans
      (pCohomologicalDimension_le_strict _ 2))

/-- Non-instance: `ℝ` does not have `cd = 0` (`cd(ℝ) = ∞`, Poonen's remark after 1.4.3).
Catalogue: nt-not-cohomological-dimension-of-a-field. -/
theorem real_cohomologicalDimension_ne_zero : Field.cohomologicalDimension ℝ ℂ ≠ 0 :=
  cohomologicalDimension_ne_zero_of_card _ 2 card_absoluteGaloisGroupOf_real

/-- Test, Milne's instance: `cd(ℝ) = cd(Gal(ℂ/ℝ)) = ∞` (Milne LEC §15, p. 105).
Catalogue: nt-def-cohomological-dimension. -/
theorem real_cohomologicalDimension_eq_top : Field.cohomologicalDimension ℝ ℂ = ⊤ :=
  cohomologicalDimension_eq_top_of_card _ 2 card_absoluteGaloisGroupOf_real

/-- Non-instance: `ℝ` does not have `scd = 0`.
Catalogue: nt-not-cohomological-dimension-of-a-field. -/
theorem real_strictCohomologicalDimension_ne_zero : Field.strictCohomologicalDimension ℝ ℂ ≠ 0 :=
  strictCohomologicalDimension_ne_zero_of_card _ 2 card_absoluteGaloisGroupOf_real

end Real

end CohomologicalDimensionSanity
