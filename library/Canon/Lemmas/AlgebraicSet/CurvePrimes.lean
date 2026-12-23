/-
The prime ideals above the ideal of an irreducible curve, and the lifting of a curve along a
surjective regular map to an algebraic set that need not be affine.
-/
import Canon.Lemmas.AlgebraicSet.CurveLift

/-!
# Prime ideals above the ideal of a curve

An irreducible curve `C` in an algebraic set `V` with algebra `A` of regular functions is an
affine variety by itself: its coordinate ring `A ⧸ I(C)` is finitely generated and its points
are the `k`-points of that ring.  So the ideals of `A` that contain `I(C)` and the closed subsets
of `C` correspond as usual, whether or not `V` is affine.  The statements of
`Canon.Lemmas.AlgebraicSet.Nullstellensatz` are proved here for these ideals, without a
hypothesis on `A`:

* `AlgebraicSet.Curve.exists_vanishingIdeal_singleton_eq_of_le`: a maximal ideal above `I(C)` is
  the vanishing ideal of a point of `C`.
* `AlgebraicSet.Curve.vanishingIdeal_zeroLocus_of_le`: a radical ideal above `I(C)` is the
  vanishing ideal of its zero locus.
* `AlgebraicSet.Curve.isMaximal_of_lt`, `AlgebraicSet.Curve.krullDimLE_one_quotient`: the
  coordinate ring of `C` has Krull dimension at most one.
* `AlgebraicSet.exists_curve_closure_image_eq_of_separates`: along a surjective regular map from
  an affine algebraic set to an algebraic set whose regular functions separate the points, every
  irreducible curve of the target is the closure of the image of an irreducible curve of the
  source.
-/

open Topology

section Dimension

open Ideal Cardinal

universe u v

/-- Let `f : R →ₐ[k] S` be a homomorphism of algebras over a field, `S` of finite type, and `Q` a
prime ideal of `S` with contraction `P`, such that `R ⧸ P` is of finite type and the residue
field of `Q` is finite over that of `P`. If every nonzero prime ideal of `R ⧸ P` is maximal,
the same holds for `S ⧸ Q`. -/
theorem Ideal.krullDimLE_one_quotient_of_finiteType_quotient {k : Type*} {R : Type u}
    {S : Type v} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [Algebra.FiniteType k S] (f : R →ₐ[k] S) (P : Ideal R) [P.IsPrime]
    [Algebra.FiniteType k (R ⧸ P)] (Q : Ideal S) [Q.IsPrime] (h : P = Q.comap f.toRingHom)
    (hfin : (Ideal.ResidueField.map P Q f.toRingHom h).Finite) [Ring.KrullDimLE 1 (R ⧸ P)] :
    Ring.KrullDimLE 1 (S ⧸ Q) := by
  let _ : Algebra P.ResidueField Q.ResidueField :=
    (Ideal.ResidueField.map P Q f.toRingHom h).toAlgebra
  have hmod : Module.Finite P.ResidueField Q.ResidueField := hfin
  have htower : IsScalarTower k P.ResidueField Q.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun c => ((Ideal.ResidueField.mapₐ P Q f h).commutes c).symm
  have hftQ : Algebra.FiniteType k (S ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Q) (Ideal.Quotient.mkₐ_surjective k Q)
  have h1 : Algebra.trdeg k (R ⧸ P) ≤ 1 := Algebra.FiniteType.trdeg_le_one_of_krullDimLE_one k _
  have h2 := trdeg_add_eq k (R ⧸ P) (A := P.ResidueField)
  have h3 := lift_trdeg_add_eq k P.ResidueField Q.ResidueField
  have halg1 : Algebra.IsAlgebraic (R ⧸ P) P.ResidueField :=
    IsLocalization.isAlgebraic P.ResidueField (nonZeroDivisors (R ⧸ P))
  have halg2 : Algebra.IsAlgebraic P.ResidueField Q.ResidueField := inferInstance
  rw [trdeg_eq_zero (R := R ⧸ P) (A := P.ResidueField), add_zero] at h2
  rw [trdeg_eq_zero (R := P.ResidueField) (A := Q.ResidueField), lift_zero, add_zero] at h3
  have h4 : Algebra.trdeg k (S ⧸ Q) ≤ Algebra.trdeg k Q.ResidueField :=
    trdeg_le_of_injective (IsScalarTower.toAlgHom k (S ⧸ Q) Q.ResidueField)
      Q.injective_algebraMap_quotient_residueField
  have h5 : Cardinal.lift.{u} (Algebra.trdeg k Q.ResidueField) ≤
      Cardinal.lift.{u} (1 : Cardinal.{v}) := by
    rw [← h3, ← h2, Cardinal.lift_one]
    have h6 := Cardinal.lift_le.{v, u}.2 h1
    rwa [Cardinal.lift_one] at h6
  exact Algebra.FiniteType.krullDimLE_one_of_trdeg_le_one k _ (h4.trans (Cardinal.lift_le.1 h5))

end Dimension

namespace AlgebraicSet

variable {k : Type*} [Field k] [IsAlgClosed k] {V : Type*} (A : Subalgebra k (V → k))

namespace Curve

/-- An ideal that contains the ideal of a curve is the contraction of its extension to the
coordinate ring of the curve. -/
theorem comap_map_mk_of_le (C : Curve A) {J : Ideal A} (hle : vanishingIdeal A C.carrier ≤ J) :
    (J.map (Ideal.Quotient.mk (vanishingIdeal A C.carrier))).comap
      (Ideal.Quotient.mk (vanishingIdeal A C.carrier)) = J := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.2 hle]

/-- A maximal ideal that contains the ideal of a curve `C` is the vanishing ideal of a point
of `C`. -/
theorem exists_vanishingIdeal_singleton_eq_of_le (C : Curve A) (𝔪 : Ideal A) [h𝔪 : 𝔪.IsMaximal]
    (hle : vanishingIdeal A C.carrier ≤ 𝔪) : ∃ x ∈ C.carrier, vanishingIdeal A {x} = 𝔪 := by
  have hft : Algebra.FiniteType k (A ⧸ vanishingIdeal A C.carrier) := C.finiteType
  have hcm := C.comap_map_mk_of_le A hle
  have hmap : (𝔪.map (Ideal.Quotient.mk (vanishingIdeal A C.carrier))).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      h𝔪).resolve_left fun htop => h𝔪.ne_top ?_
    rw [← hcm, htop, Ideal.comap_top]
  obtain ⟨φ', hφ'⟩ := Unicity.exists_algHom_ker_eq (k := k)
    (𝔪.map (Ideal.Quotient.mk (vanishingIdeal A C.carrier)))
  obtain ⟨x, ⟨hx, hφx⟩, -⟩ := C.existsUnique_eval
    (φ'.comp (Ideal.Quotient.mkₐ k (vanishingIdeal A C.carrier))) fun f hf => by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hf,
        map_zero]
  refine ⟨x, hx, ?_⟩
  ext f
  rw [mem_vanishingIdeal_singleton, ← hφx f, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    ← RingHom.mem_ker, hφ', ← Ideal.mem_comap, hcm]

/-- **Nullstellensatz on a curve.** A radical ideal that contains the ideal of a curve `C` is the
vanishing ideal of its zero locus. -/
theorem vanishingIdeal_zeroLocus_of_le (C : Curve A) {J : Ideal A} (hJ : J.IsRadical)
    (hle : vanishingIdeal A C.carrier ≤ J) :
    vanishingIdeal A (zeroLocus A (J : Set A)) = J := by
  refine le_antisymm (fun f hf => ?_) (fun f hf x hx => hx f hf)
  have hft : Algebra.FiniteType k (A ⧸ vanishingIdeal A C.carrier) := C.finiteType
  have hJac : IsJacobsonRing (A ⧸ vanishingIdeal A C.carrier) :=
    isJacobsonRing_of_finiteType (A := k)
  have hcm := C.comap_map_mk_of_le A hle
  have hrad : (J.map (Ideal.Quotient.mk (vanishingIdeal A C.carrier))).IsRadical := by
    intro y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨n, hn⟩ := hy
    have ha : a ^ n ∈ J := by
      rw [← hcm, Ideal.mem_comap, map_pow]
      exact hn
    exact Ideal.mem_map_of_mem _ (hJ ⟨n, ha⟩)
  rw [← hcm, Ideal.mem_comap, ← hJac.out hrad, Ideal.jacobson, Submodule.mem_sInf]
  rintro 𝔫 ⟨hle𝔫, h𝔫⟩
  have h𝔫' : Ideal.IsMaximal 𝔫 := h𝔫
  have h𝔪 : (Ideal.comap (Ideal.Quotient.mk (vanishingIdeal A C.carrier)) 𝔫).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hI𝔪 : vanishingIdeal A C.carrier ≤
      Ideal.comap (Ideal.Quotient.mk (vanishingIdeal A C.carrier)) 𝔫 := fun g hg => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hg]
    exact zero_mem _
  obtain ⟨x, -, hx⟩ := C.exists_vanishingIdeal_singleton_eq_of_le A _ hI𝔪
  have hxZ : x ∈ zeroLocus A (J : Set A) := fun g hg => by
    have hg' : g ∈ Ideal.comap (Ideal.Quotient.mk (vanishingIdeal A C.carrier)) 𝔫 :=
      Ideal.mem_comap.2 (hle𝔫 (Ideal.mem_map_of_mem _ hg))
    rw [← hx] at hg'
    exact (mem_vanishingIdeal_singleton A).1 hg'
  have hfx : f ∈ vanishingIdeal A {x} := (mem_vanishingIdeal_singleton A).2 (hf x hxZ)
  rw [hx] at hfx
  exact hfx

/-- The zero locus of a prime ideal that contains the ideal of a curve is irreducible. -/
theorem isIrreducible_zeroLocus_of_le (C : Curve A) (Q : Ideal A) [hQ : Q.IsPrime]
    (hle : vanishingIdeal A C.carrier ≤ Q) :
    @IsIrreducible V (zariskiTopology A) (zeroLocus A (Q : Set A)) := by
  let _ := zariskiTopology A
  refine ⟨?_, ?_⟩
  · obtain ⟨𝔪, h𝔪, hQ𝔪⟩ := Ideal.exists_le_maximal Q hQ.ne_top
    obtain ⟨x, -, hx⟩ := C.exists_vanishingIdeal_singleton_eq_of_le A 𝔪 (hle.trans hQ𝔪)
    exact ⟨x, fun g hg => (mem_vanishingIdeal_singleton A).1 (hx ▸ hQ𝔪 hg)⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro Z₁ Z₂ h₁ h₂ hsub
  by_contra hcon
  push Not at hcon
  obtain ⟨hc₁, hc₂⟩ := hcon
  have key : ∀ Z : Set V, IsClosed Z → ¬ zeroLocus A (Q : Set A) ⊆ Z →
      ∃ f ∈ vanishingIdeal A Z, f ∉ Q := by
    intro Z hZ hnot
    by_contra hall
    push Not at hall
    apply hnot
    rw [← zeroLocus_vanishingIdeal_of_isClosed A hZ]
    exact zeroLocus_anti A hall
  obtain ⟨f₁, hf₁, hf₁Q⟩ := key Z₁ h₁ hc₁
  obtain ⟨f₂, hf₂, hf₂Q⟩ := key Z₂ h₂ hc₂
  have hprod : f₁ * f₂ ∈ Q := by
    rw [← C.vanishingIdeal_zeroLocus_of_le A hQ.isRadical hle]
    intro x hx
    rcases hsub hx with h | h
    · simp [hf₁ x h]
    · simp [hf₂ x h]
  rcases hQ.mem_or_mem hprod with h | h
  · exact hf₁Q h
  · exact hf₂Q h

variable (hsep : ∀ x y : V, (∀ f : A, (f : V → k) x = (f : V → k) y) → x = y)
include hsep

/-- On an irreducible curve in an algebraic set whose regular functions separate the points,
every prime ideal that strictly contains the ideal of the curve is maximal. -/
theorem isMaximal_of_lt (C : Curve A) {𝔮 : Ideal A} [h𝔮 : 𝔮.IsPrime]
    (hlt : vanishingIdeal A C.carrier < 𝔮) : 𝔮.IsMaximal := by
  have hZi := C.isIrreducible_zeroLocus_of_le A 𝔮 hlt.le
  have hI := C.vanishingIdeal_zeroLocus_of_le A h𝔮.isRadical hlt.le
  have hZC : zeroLocus A (𝔮 : Set A) ⊆ C.carrier := by
    rw [← zeroLocus_vanishingIdeal_of_isClosed A C.isClosed]
    exact zeroLocus_anti A hlt.le
  have hne : zeroLocus A (𝔮 : Set A) ≠ C.carrier := by
    intro heq
    rw [heq] at hI
    exact hlt.ne hI
  obtain ⟨p, hp⟩ := hZi.1
  have hsing : zeroLocus A (𝔮 : Set A) = {p} := by
    refine Set.Subset.antisymm (fun q hq => ?_) (Set.singleton_subset_iff.2 hp)
    by_contra hqp
    exact hne (C.eq_carrier_of_isIrreducible_of_ne (isClosed_singleton_of_separates A hsep) hZi
      (isClosed_zeroLocus A _) hZC hq hp hqp)
  rw [hsing] at hI
  rw [← hI]
  exact vanishingIdeal_singleton_isMaximal A p

/-- The coordinate ring of an irreducible curve, in an algebraic set whose regular functions
separate the points, has Krull dimension at most one. -/
theorem krullDimLE_one_quotient (C : Curve A) :
    Ring.KrullDimLE 1 (A ⧸ vanishingIdeal A C.carrier) := by
  refine Ring.KrullDimLE.mk₁' fun 𝔭 h𝔭 h𝔭' => ?_
  have hprime : (𝔭.comap (Ideal.Quotient.mk (vanishingIdeal A C.carrier))).IsPrime :=
    Ideal.comap_isPrime _ _
  have hmc : (𝔭.comap (Ideal.Quotient.mk (vanishingIdeal A C.carrier))).map
      (Ideal.Quotient.mk (vanishingIdeal A C.carrier)) = 𝔭 :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective 𝔭
  have hlt : vanishingIdeal A C.carrier <
      𝔭.comap (Ideal.Quotient.mk (vanishingIdeal A C.carrier)) := by
    refine lt_of_le_of_ne (fun f hf => ?_) fun heq => h𝔭 ?_
    · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hf]
      exact zero_mem _
    · rw [← hmc, ← heq, Ideal.map_quotient_self]
  have hmax := C.isMaximal_of_lt A hsep hlt
  rw [← hmc]
  refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    hmax).resolve_left ?_
  rw [hmc]
  exact h𝔭'.ne_top

end Curve

variable {W : Type*} (B : Subalgebra k (W → k)) (φ : B →ₐ[k] A) [Algebra.FiniteType k A]
  (hsepA : ∀ x y : V, (∀ f : A, (f : V → k) x = (f : V → k) y) → x = y)
  (hsurjA : ∀ ψ : A →ₐ[k] k, ∃ x : V, ∀ f : A, ψ f = (f : V → k) x)
  (hsepB : ∀ x y : W, (∀ f : B, (f : W → k) x = (f : W → k) y) → x = y)
include hsepA hsurjA hsepB

/-- Along a surjective regular map from an affine algebraic set `V` to an algebraic set `W`
whose regular functions separate the points, every irreducible curve `C` of `W` is the closure
of the image of an irreducible curve `D` of `V`.  The algebra of regular functions of `W` need
not be finitely generated: the curve `C` is an affine variety by itself. -/
theorem exists_curve_closure_image_eq_of_separates (t : V → W)
    (hφ : ∀ (f : B) (v : V), (φ f : V → k) v = (f : W → k) (t v))
    (ht : Function.Surjective t) (C : Curve B) :
    ∃ D : Curve A,
      vanishingIdeal B C.carrier = (vanishingIdeal A D.carrier).comap φ.toRingHom ∧
        @closure W (zariskiTopology B) (t '' D.carrier) = C.carrier := by
  have hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hft : φ.toRingHom.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap k B) ?_
    have h : φ.toRingHom.comp (algebraMap k B) = algebraMap k A := φ.comp_algebraMap
    rw [h]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  obtain ⟨Q, hQ, hQC, hQmax⟩ :=
    Ideal.exists_isPrime_comap_eq_and_maximal φ.toRingHom (vanishingIdeal B C.carrier)
      (comap_map_vanishingIdeal_le A B φ t hφ ht C.carrier)
  have hfin :
      (Ideal.ResidueField.map (vanishingIdeal B C.carrier) Q φ.toRingHom hQC.symm).Finite :=
    Ideal.ResidueField.finite_map_of_maximal _ hft (vanishingIdeal B C.carrier) Q hQC.symm hQmax
  have hdimC : Ring.KrullDimLE 1 (B ⧸ vanishingIdeal B C.carrier) :=
    C.krullDimLE_one_quotient B hsepB
  have hftC : Algebra.FiniteType k (B ⧸ vanishingIdeal B C.carrier) := C.finiteType
  have hdimQ : Ring.KrullDimLE 1 (A ⧸ Q) :=
    Ideal.krullDimLE_one_quotient_of_finiteType_quotient φ (vanishingIdeal B C.carrier) Q
      hQC.symm hfin
  have hQnot : ¬ Q.IsMaximal := by
    intro hmax
    obtain ⟨v, hv⟩ := exists_vanishingIdeal_singleton_eq A hsurjA Q
    have h1 : vanishingIdeal B C.carrier = vanishingIdeal B {t v} := by
      rw [← hQC, ← hv, ← Set.image_singleton, vanishingIdeal_image_eq_comap A B φ t hφ]
    exact Curve.not_isMaximal_ideal B hsepB C (h1 ▸ vanishingIdeal_singleton_isMaximal B (t v))
  obtain ⟨D, hDcar, hDid⟩ := exists_curve_of_isPrime A hsurjA hsepA Q hQnot
    fun Q' hQ' hlt => Ideal.isMaximal_of_lt_of_krullDimLE_one_quotient Q hlt
  have hid : vanishingIdeal B C.carrier = (vanishingIdeal A D.carrier).comap φ.toRingHom := by
    rw [hDid, hQC]
  refine ⟨D, hid, ?_⟩
  rw [closure_eq_zeroLocus_vanishingIdeal, vanishingIdeal_image_eq_comap A B φ t hφ]
  rw [← hid]
  exact zeroLocus_vanishingIdeal_of_isClosed B C.isClosed

end AlgebraicSet
