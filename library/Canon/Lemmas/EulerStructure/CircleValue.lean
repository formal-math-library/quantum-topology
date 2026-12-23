/-
The torsion of the Euler structures of the circle.
-/
import Canon.EulerStructure.Torsion
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.CWComplex.CircleTorsion
import Canon.Lemmas.CWComplex.CircleReal

/-!
# The torsion of the circle

The circle `ℝ / ℤ`, with the CW structure of one vertex and one edge, has the line as maximal
abelian covering, the first homology group acting by translations by integers.

## Main results

* `UnitAddCircle.isMaximalAbelianCovering_coeMap`: the projection of the line is a maximal
  abelian covering, for the action `UnitAddCircle.homologyAddAction`.
* `UnitAddCircle.exists_isPositive`: the homology orientation of the circle given by the class
  of a point and the fundamental class.
* `UnitAddCircle.isEulerTorsion`: for this homology orientation and the Euler structure of the
  family of the vertex `a` and the edge `[b, b + 1]` of the line, `- t ^ (a - b) (t - 1)⁻¹` is a
  value of the torsion, where `t` is the image of the generator of the first homology group.
* `UnitAddCircle.exists_eq_of_isEulerTorsion`: every value of the torsion of the circle, for any
  Euler structure and homology orientation and any maximal abelian covering, is `± g (t - 1)⁻¹`
  for the image `g` of a group element.
* `UnitAddCircle.exists_eq_neg_of_isEulerTorsion`: for the homology orientation given by the
  class of a point and the fundamental class, every value of the torsion is `- g (t - 1)⁻¹`.
* `IsMaximalAbelianCovering.exists_d_eq_map`: a maximal abelian covering sends the singular
  1-cycles of its total space to boundaries of the base.
* `UnitAddCircle.exists_eulerClass`, `UnitAddCircle.homologyπ_eq_of_spider`,
  `UnitAddCircle.eq_of_isFamilyOf`: the Euler structure of a fundamental family of cells, in any
  maximal abelian covering of the circle, determines the position of the lifted edge relative to
  the lifted vertex.
* `UnitAddCircle.isEulerTorsion_iff`: for the Euler structure of the family of the vertex `a`
  and the edge `[b, b + 1]` and the homology orientation above, the torsion is exactly
  `- t ^ (a - b) (t - 1)⁻¹`: no other element is a value.
* `UnitAddCircle.exists_eq_of_isReidemeisterTorsion`: the same for every Reidemeister torsion of
  the circle with respect to a maximal abelian covering.
* `UnitAddCircle.isDomain_monoidAlgebra_homology`, `UnitAddCircle.injective_mk_comp_algebraMap`:
  the ring of fractions of the group ring of `H₁(S¹)` is a field.
-/

/-- If `q (T - 1) = -1` in a ring `Q` receiving a ring `A`, and if in a field `F` receiving `Q`
the inverse of the image of `q` is `s u (T - 1)⁻¹`, for an integer `s` and an element `u` of
`A`, then `-(T - 1)² = s u` in `A`, provided that the map from `A` to `F` is injective. -/
theorem RingHom.neg_sq_eq_of_inv_eq {A Q F : Type*} [CommRing A] [CommRing Q] [Field F]
    (ψ : A →+* Q) (π : Q →+* F) (hinj : Function.Injective (π.comp ψ)) {T u : A} {q : Q} (s : ℤ)
    (hq : q * ψ (T - 1) = -1)
    (h : (π q)⁻¹ = (s : F) * π.comp ψ u * (π.comp ψ T - 1)⁻¹) : -(T - 1) ^ 2 = (s : A) * u := by
  have h1 : π q * (π.comp ψ T - 1) = -1 := by
    have h0 := congrArg π hq
    rw [map_mul, map_neg, map_one, map_sub, map_sub, map_one, map_one] at h0
    exact h0
  have hb : π.comp ψ T - 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact neg_ne_zero.2 one_ne_zero h1.symm
  have h2 : (π q)⁻¹ = -(π.comp ψ T - 1) :=
    inv_eq_of_mul_eq_one_right (by rw [mul_neg, h1, neg_neg])
  apply hinj
  rw [map_neg, map_pow, map_sub, map_one, map_mul, map_intCast, pow_two, ← neg_mul, ← h2, h,
    mul_assoc, inv_mul_cancel₀ hb, mul_one]

/-- A vector of the basis of a direct sum formed by bases of the summands is a basis vector of
one summand, placed in that summand. -/
theorem DFinsupp.basis_mk_apply {R ι : Type*} [Semiring R] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {η : ι → Type*}
    (b : ∀ i, Module.Basis (η i) R (M i)) (i : ι) (j : η i) :
    DFinsupp.basis b ⟨i, j⟩ = DFinsupp.single i (b i j) := by
  classical
  apply (DFinsupp.basis b).repr.injective
  refine Eq.trans (Module.Basis.repr_self _ _) ?_
  refine Finsupp.ext ?_
  rintro ⟨i', x⟩
  symm
  show ((b i').repr ((DFinsupp.single i (b i j) : Π₀ i, M i) i')) x = _
  by_cases hij : i = i'
  · subst hij
    by_cases hx : j = x
    · subst hx
      simp
    · have : (⟨i, j⟩ : Σ i, η i) ≠ ⟨i, x⟩ := fun e => hx (by cases e; rfl)
      simp [hx, this]
  · have : (⟨i, j⟩ : Σ i, η i) ≠ ⟨i', x⟩ := fun e => hij (by cases e; rfl)
    simp [hij, this]

universe u

open CategoryTheory AlgebraicTopology in
/-- A maximal abelian covering sends every singular 1-chain of its total space with vanishing
boundary to a boundary of the base: the closed singular 1-simplices go to cycles of class `0`,
and they carry the homology of the path-connected total space. -/
theorem IsMaximalAbelianCovering.exists_d_eq_map {E X : Type u} [TopologicalSpace E]
    [TopologicalSpace X]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}
    (hp : IsMaximalAbelianCovering p)
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).X 1)
    (hc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).d 1 0).hom c = 0) :
    ∃ w, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 1).hom c := by
  have := hp.2.1
  refine AlgebraicTopology.exists_d_eq_map_of_forall_loop p (fun σ hσ => ?_) c hc
  obtain ⟨z, hz, hz0⟩ := hp.2.2 σ 0 (by rw [zero_vadd]; exact hσ)
  obtain ⟨w, hw⟩ := (Torsion.homologyπ_eq_zero_iff _ 1 z).1 hz0
  exact ⟨w, hw.trans hz⟩

open CategoryTheory AlgebraicTopology Topology.RelCWComplex Topology.CWComplex Set

namespace UnitAddCircle

attribute [local instance] cwComplex uniqueCellZero uniqueCellOne finite_cwComplex
  homologyAddAction

/-- The action `homologyAddAction` of a homology class of the circle on the line is the
translation by its winding number. -/
theorem homology_vadd (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) (x : ℝ) :
    c +ᵥ x = x + (homologyOneEquiv c : ℤ) := rfl

/-- The projection of the line onto the circle `ℝ / ℤ` is a maximal abelian covering of the
circle, for the action of the first homology group of the circle on the line in which the class
of winding number `k` is the translation by `k`. -/
theorem isMaximalAbelianCovering_coeMap : IsMaximalAbelianCovering coeMap := by
  refine ⟨{ toIsQuotientMap := (AddCircle.isAddQuotientCoveringMap_coe 1).toIsQuotientMap
            continuous_const_vadd := ?_
            apply_eq_iff_mem_orbit := ?_
            disjoint := ?_ }, inferInstance, ?_⟩
  · intro c
    simp_rw [homology_vadd]
    fun_prop
  · intro e₁ e₂
    rw [AddAction.mem_orbit_iff]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := exists_eq_add_intCast h
      refine ⟨homologyOneEquiv.symm k, ?_⟩
      rw [homology_vadd, LinearEquiv.apply_symm_apply, hk]
    · rintro ⟨c, hc⟩
      rw [homology_vadd] at hc
      rw [← hc]
      exact coeMap_add_intCast e₂ _
  · intro e
    refine ⟨Metric.ball e 2⁻¹, Metric.ball_mem_nhds e (by norm_num), ?_⟩
    rintro c ⟨_, ⟨y, hy, rfl⟩, hy'⟩
    simp only [homology_vadd] at hy'
    rw [Metric.mem_ball, Real.dist_eq] at hy hy'
    have h1 : |((homologyOneEquiv c : ℤ) : ℝ)| < 1 := by
      have h2 : ((homologyOneEquiv c : ℤ) : ℝ) =
          (y + (homologyOneEquiv c : ℤ) - e) - (y - e) := by ring
      rw [h2]
      calc |(y + ((homologyOneEquiv c : ℤ) : ℝ) - e) - (y - e)|
          ≤ |y + ((homologyOneEquiv c : ℤ) : ℝ) - e| + |y - e| := abs_sub _ _
        _ < 2⁻¹ + 2⁻¹ := add_lt_add hy' hy
        _ = 1 := by norm_num
    have h3 : |homologyOneEquiv c| < 1 := by exact_mod_cast h1
    have h4 : homologyOneEquiv c = 0 := Int.abs_lt_one_iff.1 h3
    exact homologyOneEquiv.injective (h4.trans (map_zero _).symm)
  · intro σ c hc
    rw [homology_vadd] at hc
    obtain ⟨z, hz, hk⟩ := exists_cycles_coeMap_comp σ _ hc
    exact ⟨z, hz, homologyOneEquiv.injective hk⟩

/-- The total number of basis vectors of a graded basis of the homology of the circle indexed by
`cellCount` is finite. -/
theorem finite_sigma_fin_cellCount : Finite (Σ i : ℕ, Fin (cellCount i)) := by
  refine Finite.of_injective
    (fun x : Σ i : ℕ, Fin (cellCount i) => (⟨x.1, ?_⟩ : Fin 2)) ?_
  · match x with
    | ⟨0, _⟩ => exact Nat.zero_lt_two
    | ⟨1, _⟩ => exact Nat.one_lt_two
    | ⟨n + 2, j⟩ => exact Fin.elim0 j
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := congrArg Fin.val h
    subst hi
    match i, j, j' with
    | 0, j, j' => exact congrArg _ (Subsingleton.elim (α := Fin 1) j j')
    | 1, j, j' => exact congrArg _ (Subsingleton.elim (α := Fin 1) j j')
    | n + 2, j, _ => exact Fin.elim0 j

/-- The circle has a homology orientation determined by the graded basis of its real homology
formed by the class of a point in degree `0` and the fundamental class in degree `1`. -/
theorem exists_isPositive :
    ∃ (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
        (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
          (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
      (ω : HomologyOrientation UnitAddCircle),
      (∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle)) ∧
      (∀ j, hS 1 j = fundamentalClass ℝ) ∧ ω.IsPositive hS := by
  obtain ⟨S, hS0, hS1⟩ := exists_singularBasis ℝ
  let hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)) :=
    fun n => (S n).reindex (cellOrder n).symm
  have hk : ∀ i, cellCount i = Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set UnitAddCircle) ∅ (Set.subset_univ ∅) i) := fun i => by
    have h := Module.finrank_eq_card_basis
      ((hS i).map (HomologyOrientation.absoluteEquiv UnitAddCircle i))
    rw [Fintype.card_fin] at h
    exact h.symm
  have := finite_sigma_fin_cellCount
  have hfin : Finite (Σ i : ℕ, Fin (Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set UnitAddCircle) ∅ (Set.subset_univ ∅) i))) :=
    Finite.of_equiv _ (Equiv.sigmaCongrRight fun i => finCongr (hk i))
  let inst : Fintype (Σ i : ℕ, Fin (Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set UnitAddCircle) ∅ (Set.subset_univ ∅) i))) :=
    Fintype.ofFinite _
  exact ⟨hS, _, fun j => (Module.Basis.reindex_apply (S 0) (cellOrder 0).symm j).trans (hS0 _),
    fun j => (Module.Basis.reindex_apply (S 1) (cellOrder 1).symm j).trans (hS1 _), hk, inst, rfl⟩

/-- **Graded bases of the real homology of the circle with the same orientation.** If a
homology orientation of the circle is determined by the class of a point and the fundamental
class, then every graded basis determining it consists of a multiple `l₀` of the class of a
point and a multiple `l₁` of the fundamental class, with `l₁ / l₀` positive. -/
theorem exists_pos_of_isPositive {ω : HomologyOrientation UnitAddCircle} {k₀ k : ℕ → ℕ}
    {hS₀ : ∀ n, Module.Basis (Fin (k₀ n)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle))}
    (h0 : ∀ j, hS₀ 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS₀ 1 j = fundamentalClass ℝ) (hω₀ : ω.IsPositive hS₀)
    {hS : ∀ n, Module.Basis (Fin (k n)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle))}
    (hω : ω.IsPositive hS) :
    ∃ l₀ l₁ : ℝ, (∀ j, hS 0 j = l₀ • pointClass ℝ (0 : UnitAddCircle)) ∧
      (∀ j, hS 1 j = l₁ • fundamentalClass ℝ) ∧ 0 < l₁ * l₀⁻¹ := by
  classical
  obtain ⟨hk₀, ft₀, hω₀⟩ := hω₀
  obtain ⟨hk, ft, hω⟩ := hω
  obtain rfl : ft₀ = ft := Subsingleton.elim _ _
  obtain rfl : k₀ = k := funext fun i => (hk₀ i).trans (hk i).symm
  obtain ⟨S, -, -⟩ := exists_singularBasis ℝ
  have : Unique (Fin (k₀ 0)) := ((hS 0).indexEquiv (S 0)).unique
  have : Unique (Fin (k₀ 1)) := ((hS 1).indexEquiv (S 1)).unique
  have hk2 : ∀ n, IsEmpty (Fin (k₀ (n + 2))) := fun n =>
    have := isEmpty_cell_add_two n
    ((hS (n + 2)).indexEquiv (S (n + 2))).isEmpty
  -- the coordinates
  let l₀ : ℝ := (hS₀ 0).repr (hS 0 default) default
  let l₁ : ℝ := (hS₀ 1).repr (hS 1 default) default
  have hl₀ : ∀ j, hS 0 j = l₀ • hS₀ 0 j := by
    intro j
    have h := (hS₀ 0).sum_repr (hS 0 default)
    rw [Fintype.sum_unique] at h
    rw [Subsingleton.elim j default]
    exact h.symm
  have hl₁ : ∀ j, hS 1 j = l₁ • hS₀ 1 j := by
    intro j
    have h := (hS₀ 1).sum_repr (hS 1 default)
    rw [Fintype.sum_unique] at h
    rw [Subsingleton.elim j default]
    exact h.symm
  refine ⟨l₀, l₁, fun j => (hl₀ j).trans (congrArg _ (h0 j)),
    fun j => (hl₁ j).trans (congrArg _ (h1 j)), ?_⟩
  -- the two bases of the total homology, carried to the homology of the pair `(S¹, ∅)`
  let B₀ : ∀ i, Module.Basis (Fin (k₀ i)) ℝ
      (relativeHomology ℝ (Set.univ : Set UnitAddCircle) ∅ (Set.subset_univ ∅) i) :=
    fun i => (hS₀ i).map (HomologyOrientation.absoluteEquiv UnitAddCircle i)
  let B : ∀ i, Module.Basis (Fin (k₀ i)) ℝ
      (relativeHomology ℝ (Set.univ : Set UnitAddCircle) ∅ (Set.subset_univ ∅) i) :=
    fun i => (hS i).map (HomologyOrientation.absoluteEquiv UnitAddCircle i)
  have hdet : 0 < ((DFinsupp.basis B₀).reindex
      (Equiv.sigmaCongrRight fun i => finCongr (hk i))).det
        ((DFinsupp.basis B).reindex (Equiv.sigmaCongrRight fun i => finCongr (hk i))) :=
    (Module.Basis.orientation_eq_iff_det_pos _ _).1 (hω₀.trans hω.symm)
  let c : (Σ i : ℕ, Fin (Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set UnitAddCircle) ∅ (Set.subset_univ ∅) i))) → ℝ :=
    fun x => if x.1 = 0 then l₀ else l₁
  have hB : ∀ x, ((DFinsupp.basis B).reindex
      (Equiv.sigmaCongrRight fun i => finCongr (hk i))) x = c x • ((DFinsupp.basis B₀).reindex
        (Equiv.sigmaCongrRight fun i => finCongr (hk i))) x := by
    rintro ⟨i, j⟩
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    show DFinsupp.basis B ⟨i, (finCongr (hk i)).symm j⟩ =
      c ⟨i, j⟩ • DFinsupp.basis B₀ ⟨i, (finCongr (hk i)).symm j⟩
    rw [DFinsupp.basis_mk_apply, DFinsupp.basis_mk_apply]
    match i, j with
    | 0, j =>
      have e : B 0 ((finCongr (hk 0)).symm j) = l₀ • B₀ 0 ((finCongr (hk 0)).symm j) := by
        simp only [B, B₀, Module.Basis.map_apply, hl₀, map_smul]
      rw [e, DFinsupp.single_smul]; rfl
    | 1, j =>
      have e : B 1 ((finCongr (hk 1)).symm j) = l₁ • B₀ 1 ((finCongr (hk 1)).symm j) := by
        simp only [B, B₀, Module.Basis.map_apply, hl₁, map_smul]
      rw [e, DFinsupp.single_smul]; rfl
    | n + 2, j => exact (hk2 n).elim ((finCongr (hk (n + 2))).symm j)
  rw [show (⇑((DFinsupp.basis B).reindex (Equiv.sigmaCongrRight fun i => finCongr (hk i))) :
      _ → _) = fun x => c x • ((DFinsupp.basis B₀).reindex
        (Equiv.sigmaCongrRight fun i => finCongr (hk i))) x from funext hB,
    AlternatingMap.map_smul_univ, Module.Basis.det_self, smul_eq_mul, mul_one] at hdet
  have hprod : ∏ x, c x = c ⟨0, finCongr (hk 0) default⟩ * c ⟨1, finCongr (hk 1) default⟩ := by
    refine Fintype.prod_eq_mul _ _ (fun h => absurd (congrArg Sigma.fst h) Nat.zero_ne_one) ?_
    rintro ⟨i, j⟩ ⟨h1, h2⟩
    match i, j with
    | 0, j =>
      exact absurd (congrArg (Sigma.mk 0) ((finCongr (hk 0)).symm.injective
        (Subsingleton.elim _ _))) h1
    | 1, j =>
      exact absurd (congrArg (Sigma.mk 1) ((finCongr (hk 1)).symm.injective
        (Subsingleton.elim _ _))) h2
    | n + 2, j => exact (hk2 n).elim ((finCongr (hk (n + 2))).symm j)
  have hc0 : c ⟨0, finCongr (hk 0) default⟩ = l₀ := if_pos rfl
  have hc1 : c ⟨1, finCongr (hk 1) default⟩ = l₁ := if_neg one_ne_zero
  rw [hc0, hc1] at hprod
  rw [hprod] at hdet
  rcases mul_pos_iff.1 hdet with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact mul_pos h₁ (inv_pos.2 h₀)
  · exact mul_pos_of_neg_of_neg h₁ (inv_lt_zero.2 h₀)

universe v

/-- **The torsion of the circle.** For the Euler structure `e` of the fundamental family of
cells formed by the vertex `a` and the edge `[b, b + 1]` of the line, and the homology
orientation `ω` determined by the class of a point and the fundamental class, the element
`- t ^ (a - b) (t - 1)⁻¹` is a value of the torsion `τ^φ(S¹, e, ω)`, where `t` is the image
under `φ` of the generator of `H₁(S¹)` of winding number `1`. For `t = 1` this value is `0`. -/
theorem isEulerTorsion {F : Type v} [Field F]
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* F)
    (a b : ℤ) {e : EulerStructure UnitAddCircle}
    (he : IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily a b) e)
    {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ)
    (hω : ω.IsPositive hS) :
    IsEulerTorsion φ e ω
      (-(φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) ^ (a - b) *
        (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) - 1)⁻¹)) := by
  have hp := isMaximalAbelianCovering_coeMap
  refine ⟨ℝ, inferInstance, homologyAddAction, coeMap, hp, ?_⟩
  have hcc := hp.1.toMultiplicative.toContinuousConstSMul
  have h₁ : ∀ x : ℝ, Multiplicative.ofAdd (homologyOneEquiv.symm 1) • x = x + 1 := by
    intro x
    show x + ((homologyOneEquiv (homologyOneEquiv.symm 1) : ℤ) : ℝ) = x + 1
    rw [LinearEquiv.apply_symm_apply, Int.cast_one]
  obtain ⟨cR, hR, hS', hcR, hrep, hS0, hS1, hsign⟩ := exists_realBases cellOrder (fun _ _ => 1)
    (fun n i => coeMap.comp ((fundamentalFamily a b).lift n i))
    (fun n i v => (fundamentalFamily a b).apply_lift n i v) (fun _ => 1)
  have hSS : hS' = hS := by
    funext n
    refine Module.Basis.eq_of_apply_eq fun j => ?_
    match n, j with
    | 0, j => rw [hS0, h0, Units.val_one, Int.cast_one, one_smul]
    | 1, j => rw [hS1, h1, Units.val_one, Int.cast_one, one_smul]
    | n + 2, j => exact Fin.elim0 j
  subst hSS
  obtain ⟨c, hc⟩ := Topology.RelCWComplex.exists_basis_extendScalars hp.1.toMultiplicative φ
    (fundamentalFamily a b) (fun _ _ => 1) cellOrder
  refine ⟨fundamentalFamily a b, cellCount, cellOrder, fun _ _ => 1, cR, cellCount, hR, hS', 1, _,
    he, ⟨c, hc, rfl⟩, hcR, hrep, hω, ?_, ?_⟩
  · intro n hn
    match n, hn with
    | 0, _ => simp
    | 1, _ => simp
    | n + 2, hn => exact absurd rfl hn
  · have ht : Torsion.acyclicTorsion (twistedCellularChainComplex hp.1.toMultiplicative φ) c = _ :=
      acyclicTorsion_extendScalars_of_smul (fun g _ => hp.1.toMultiplicative.map_smul g) _ h₁
        φ a b (fun _ _ => 1) cellOrder c hc
    rw [ht, hsign 1 le_rfl]
    simp

section Shape

variable {E : Type} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) E]
  {p : C(E, UnitAddCircle)}

/-- In a maximal abelian covering of the circle, the end points of a lift of the edge are
translates `g + x₀` and `(c₁ + g) + x₀` of any point `x₀` over the vertex, where `c₁` is the
homology class of winding number `1`: the end point is the translate of the starting point by
the class of the loop traced by the edge. -/
theorem exists_vadd_eq_of_lift_edge (hp : IsMaximalAbelianCovering p)
    (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, E))
    (hf : ∀ v, p (f v) = map (C := (univ : Set UnitAddCircle)) 1 edge v) {x₀ : E}
    (hx : p x₀ = 0) :
    ∃ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle),
      f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) = g +ᵥ x₀ ∧
      f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1)) =
        (homologyOneEquiv.symm 1 + g) +ᵥ x₀ := by
  have h0 : p (f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0))) = p x₀ := by
    rw [hf, hx, map_edge, stdSimplex.coe_toClosedBall_one_vertex_zero]
    norm_num
  have h1 : p (f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1))) = p x₀ := by
    rw [hf, hx, map_edge, stdSimplex.coe_toClosedBall_one_vertex_one, coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  obtain ⟨g₀, hg₀⟩ := AddAction.mem_orbit_iff.1 (hp.1.apply_eq_iff_mem_orbit.1 h0)
  obtain ⟨g₁, hg₁⟩ := AddAction.mem_orbit_iff.1 (hp.1.apply_eq_iff_mem_orbit.1 h1)
  have hσ : (f.comp (stdSimplex.toClosedBall 1)) (stdSimplex.vertex 1) =
      (g₁ - g₀) +ᵥ (f.comp (stdSimplex.toClosedBall 1)) (stdSimplex.vertex 0) := by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ← hg₁, ← hg₀, ← add_vadd,
      sub_add_cancel]
  obtain ⟨z, hz, hzc⟩ := hp.2.2 _ _ hσ
  have hcomp : p.comp (f.comp (stdSimplex.toClosedBall 1)) = coeMap.comp edgeSimplex := by
    ext x
    exact hf _
  rw [hcomp] at hz
  have hk := homologyOneEquiv_homologyπ edgeSimplex 1
    (by rw [edgeSimplex_vertex_one, edgeSimplex_vertex_zero]; norm_num) z hz
  rw [hzc] at hk
  have hg : g₁ = homologyOneEquiv.symm 1 + g₀ := by
    rw [← hk, LinearEquiv.symm_apply_apply, sub_add_cancel]
  exact ⟨g₀, hg₀.symm, by rw [← hg, hg₁]⟩

/-- In a maximal abelian covering of the circle, if a lift of the edge starts at the translate
`g + x₀` of a point `x₀` over the vertex, then it ends at the translate `(c₁ + g) + x₀`, where
`c₁` is the homology class of winding number `1`. -/
theorem vadd_eq_of_lift_edge (hp : IsMaximalAbelianCovering p)
    (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, E))
    (hf : ∀ v, p (f v) = map (C := (univ : Set UnitAddCircle)) 1 edge v) {x₀ : E}
    {g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)}
    (hg : f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) = g +ᵥ x₀) :
    f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1)) =
      (homologyOneEquiv.symm 1 + g) +ᵥ x₀ := by
  have hx : p x₀ = 0 := by
    have h := hf (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0))
    rw [hg, hp.1.map_vadd, map_edge, stdSimplex.coe_toClosedBall_one_vertex_zero] at h
    rw [h]
    norm_num
  obtain ⟨g', hg0, hg1⟩ := exists_vadd_eq_of_lift_edge hp f hf hx
  have hgg : g' = g := by
    have h2 : (g' - g) +ᵥ (g +ᵥ x₀) = g +ᵥ x₀ := by
      rw [← add_vadd, sub_add_cancel, ← hg0, hg]
    obtain ⟨U, hU, hUg⟩ := hp.1.disjoint (g +ᵥ x₀)
    exact sub_eq_zero.1 (hUg (g' - g) ⟨g +ᵥ x₀, ⟨g +ᵥ x₀, mem_of_mem_nhds hU, h2⟩,
      mem_of_mem_nhds hU⟩)
  rw [hg1, hgg]

/-- The differential of the class of a lift of the edge of the circle to a maximal abelian
covering, over the group ring of `H₁(S¹)`: if the lift starts at the translate `g + x₀` of a
point `x₀` over the vertex, it is `(t - 1) g` times the class of `x₀`, where `t` is the class
of winding number `1`. -/
theorem d_equivariantCellClass_eq (hp : IsMaximalAbelianCovering p)
    (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, E))
    (hf : ∀ v, p (f v) = map (C := (univ : Set UnitAddCircle)) 1 edge v) {x₀ : E}
    {g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)}
    (hg0 : f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) = g +ᵥ x₀) :
    haveI := hp.1.toMultiplicative.toContinuousConstSMul
    ((equivariantCellularComplex ℤ (univ : Set UnitAddCircle) (Multiplicative
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)))
        (fun g _ => hp.1.toMultiplicative.map_smul g)).d 1 0).hom
      (equivariantCellClass ℤ (univ : Set UnitAddCircle) _
        (fun g _ => hp.1.toMultiplicative.map_smul g) 1 f) =
    ((MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1)) - 1) *
        MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) •
      equivariantCellClass ℤ (univ : Set UnitAddCircle) _
        (fun g _ => hp.1.toMultiplicative.map_smul g) 0 (ContinuousMap.const _ x₀) := by
  have hcc := hp.1.toMultiplicative.toContinuousConstSMul
  have hg1 := vadd_eq_of_lift_edge hp f hf hg0
  have hx : p x₀ = 0 := by
    have h := hf (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0))
    rw [hg0, hp.1.map_vadd, map_edge, stdSimplex.coe_toClosedBall_one_vertex_zero] at h
    rw [h]
    norm_num
  have hconst : ∀ (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) (y : E),
      (smulMap (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)))
        (Multiplicative.ofAdd c)).comp
        (ContinuousMap.const (Metric.closedBall (0 : Fin 0 → ℝ) 1) y) =
      ContinuousMap.const _ (c +ᵥ y) := fun c y => by
    ext v
    rfl
  have hmem : ∀ y : E, p y = 0 → y ∈ liftedSkeletonLT p (univ : Set UnitAddCircle) 1 := by
    intro y hy
    unfold liftedSkeletonLT
    rw [Nat.cast_one, skeletonLT_one, mem_preimage, hy]
    rfl
  have hx0 : ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle), p (c +ᵥ x₀) = 0 :=
    fun c => (hp.1.map_vadd c).trans hx
  rw [mul_smul, of_smul_equivariantCellClass, hconst, sub_smul, one_smul,
    of_smul_equivariantCellClass, hconst, ← add_vadd]
  refine (equivariantCellularComplex_d_hom_apply ℤ (univ : Set UnitAddCircle) _ _ 0
    _).trans ?_
  have h2 := congrArg (fun d => d.hom (cellClass ℤ p (univ : Set UnitAddCircle) 1 f))
    (cellularChainComplex_dB ℤ p (univ : Set UnitAddCircle) 0)
  have h3 := cellularChainComplex_d_cellClass_one ℤ p (univ : Set UnitAddCircle) f
    (fun v => by
      unfold liftedSkeletonLT
      rw [skeletonLT_of_two_le (by norm_num), preimage_univ]
      trivial)
    (by rw [hg0]; exact hmem _ (hx0 g)) (by rw [hg1]; exact hmem _ (hx0 _))
  rw [hg0, hg1] at h3
  exact h2.symm.trans h3

/-- The differential of the class of a lift of the edge of the circle to a maximal abelian
covering, over the group ring of `H₁(S¹)`: it is `(t - 1) g` times the class of any point `x₀`
over the vertex, for some `g` in `H₁(S¹)`, where `t` is the class of winding number `1`. -/
theorem exists_d_equivariantCellClass_eq (hp : IsMaximalAbelianCovering p)
    (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, E))
    (hf : ∀ v, p (f v) = map (C := (univ : Set UnitAddCircle)) 1 edge v) {x₀ : E}
    (hx : p x₀ = 0) :
    haveI := hp.1.toMultiplicative.toContinuousConstSMul
    ∃ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle),
      ((equivariantCellularComplex ℤ (univ : Set UnitAddCircle) (Multiplicative
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)))
          (fun g _ => hp.1.toMultiplicative.map_smul g)).d 1 0).hom
        (equivariantCellClass ℤ (univ : Set UnitAddCircle) _
          (fun g _ => hp.1.toMultiplicative.map_smul g) 1 f) =
      ((MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1)) - 1) *
          MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) •
        equivariantCellClass ℤ (univ : Set UnitAddCircle) _
          (fun g _ => hp.1.toMultiplicative.map_smul g) 0 (ContinuousMap.const _ x₀) := by
  obtain ⟨g, hg0, -⟩ := exists_vadd_eq_of_lift_edge hp f hf hx
  exact ⟨g, d_equivariantCellClass_eq hp f hf hg0⟩

/-- **Every value of the torsion of the circle has the form `± g (t - 1)⁻¹`**: for every ring
homomorphism `φ` of the group ring of `H₁(S¹)` to a field, every Euler structure and every
homology orientation of the circle, a value of the torsion is the image under `φ` of a group
element `g`, up to sign, divided by `φ(t) - 1`, where `t` is the class of winding number `1`.
This holds for every maximal abelian covering and every choice made in it. -/
theorem exists_eq_of_isEulerTorsion {F : Type v} [Field F]
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* F}
    {e : EulerStructure UnitAddCircle} {ω : HomologyOrientation UnitAddCircle} {t : F}
    (h : IsEulerTorsion φ e ω t) :
    ∃ (s : ℤˣ) (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)),
      t = ((s : ℤ) : F) * φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) *
        (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) - 1)⁻¹ := by
  obtain ⟨E, _, _, p, hp, f, N, ord, ε, cR, k, hR, hS, m, t₀, -, ⟨c, hc, rfl⟩, -, -, -, hm,
    rfl⟩ := h
  have hcc := hp.1.toMultiplicative.toContinuousConstSMul
  obtain ⟨hN0, hN1, hN2⟩ := card_of_equiv_cell ord
  have hm' : ∀ i, m < i → N i = 0 := fun i hi => by
    by_contra hne
    exact absurd (Finset.mem_Iic.1 (hm i hne)) (not_le.2 hi)
  have hne : Torsion.signRefinedTorsion m _ cR hR ≠ 0 := by
    unfold Torsion.signRefinedTorsion
    rw [if_pos hm']
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Torsion.torsion_ne_zero _ cR hR m hm')
  have hsign : ∃ s : ℤˣ,
      (SignType.sign (Torsion.signRefinedTorsion m _ cR hR) : F) = ((s : ℤ) : F) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨-1, by rw [sign_neg hlt]; simp⟩
    · exact ⟨1, by rw [sign_pos hgt]; simp⟩
  have hx : p (f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = 0 :=
    (f.apply_lift 0 vertex _).trans (map_vertex _ _)
  have hf0 : f.lift 0 vertex = ContinuousMap.const _
      (f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩) := by
    ext v
    exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨g, hg⟩ := exists_d_equivariantCellClass_eq hp (f.lift 1 edge)
    (fun v => f.apply_lift 1 edge v) hx
  rw [← hf0] at hg
  have hginv : φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-g))) =
      (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, map_one]
  have ht : Torsion.acyclicTorsion (twistedCellularChainComplex hp.1.toMultiplicative φ) c = _ :=
    acyclicTorsion_extendScalars_of_d_eq (fun g _ => hp.1.toMultiplicative.map_smul g) φ
      (f.lift 0 vertex) (f.lift 1 edge) _ hg ε ord c (fun j => hc 0 j) (fun j => hc 1 j)
  obtain ⟨s, hs⟩ := hsign
  refine ⟨s * ε 0 vertex * ε 1 edge, -g, ?_⟩
  rw [ht, hs, map_mul φ, map_sub φ, map_one φ, mul_inv, hginv]
  push_cast
  ring

/-- **The torsion of the circle in a maximal abelian covering.** For the homology orientation
`ω` determined by the class of a point and the fundamental class, every value of the torsion
computed in a maximal abelian covering of the circle comes from a fundamental family `f` with
Euler structure `e` and is `- φ(g)⁻¹ (t - 1)⁻¹`, where the lift of the edge in `f` starts at the
translate by `g` of the lift of the vertex and `t` is the image under `φ` of the class of
winding number `1`. -/
theorem exists_eq_neg_of_ofCovering (hp : IsMaximalAbelianCovering p) {F : Type v} [Field F]
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* F}
    {e : EulerStructure UnitAddCircle} {ω : HomologyOrientation UnitAddCircle} {t : F}
    {k₀ : ℕ → ℕ}
    {hS₀ : ∀ n, Module.Basis (Fin (k₀ n)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle))}
    (h0 : ∀ j, hS₀ 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS₀ 1 j = fundamentalClass ℝ) (hω₀ : ω.IsPositive hS₀)
    (h : IsEulerTorsion.OfCovering p hp.1 φ e ω t) :
    ∃ (f : FundamentalFamily p) (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)),
      IsEulerTorsion.IsFamilyOf f e ∧
      f.lift 1 edge (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) =
        g +ᵥ f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩ ∧
      t = -(φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-g))) *
        (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) - 1)⁻¹) := by
  obtain ⟨f, N, ord, ε, cR, k, hR, hS, m, t₀, hfam, ⟨c, hc, rfl⟩, hcR, hRS, hω, hm, rfl⟩ := h
  have hcc := hp.1.toMultiplicative.toContinuousConstSMul
  obtain ⟨l₀, l₁, hl₀, hl₁, hpos⟩ := exists_pos_of_isPositive h0 h1 hω₀ hω
  have hm1 : 1 ≤ m :=
    Finset.mem_Iic.1 (hm 1 (by rw [(card_of_equiv_cell ord).2.1]; exact one_ne_zero))
  have hsr := signRefinedTorsion_eq ord ε (fun n i => p.comp (f.lift n i))
    (fun n i v => f.apply_lift n i v) cR hcR hR hS hRS l₀ l₁ hl₀ hl₁ m hm1
  have hsign : (SignType.sign (Torsion.signRefinedTorsion m _ cR hR) : F) =
      -(((ε 0 vertex * ε 1 edge : ℤˣ) : ℤ) : F) := by
    rw [hsr]
    rcases Int.units_eq_one_or (ε 0 vertex * ε 1 edge) with h₁ | h₁
    · rw [h₁, sign_neg (by simpa using hpos)]
      simp
    · rw [h₁, sign_pos (by simpa using hpos)]
      simp
  have hx : p (f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = 0 :=
    (f.apply_lift 0 vertex _).trans (map_vertex _ _)
  have hf0 : f.lift 0 vertex = ContinuousMap.const _
      (f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩) := by
    ext v
    exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨g, hg0, -⟩ := exists_vadd_eq_of_lift_edge hp (f.lift 1 edge)
    (fun v => f.apply_lift 1 edge v) hx
  have hg := d_equivariantCellClass_eq hp (f.lift 1 edge) (fun v => f.apply_lift 1 edge v) hg0
  rw [← hf0] at hg
  have hginv : φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-g))) =
      (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, map_one]
  have ht : Torsion.acyclicTorsion (twistedCellularChainComplex hp.1.toMultiplicative φ) c = _ :=
    acyclicTorsion_extendScalars_of_d_eq (fun g _ => hp.1.toMultiplicative.map_smul g) φ
      (f.lift 0 vertex) (f.lift 1 edge) _ hg ε ord c (fun j => hc 0 j) (fun j => hc 1 j)
  refine ⟨f, g, hfam, hg0, ?_⟩
  rw [ht, hsign, map_mul φ, map_sub φ, map_one φ, mul_inv, hginv]
  have hε : ∀ s : ℤˣ, (((s : ℤˣ) : ℤ) : F) * (((s : ℤˣ) : ℤ) : F) = 1 := fun s => by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  push_cast
  linear_combination (-(φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)))⁻¹ *
    (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) - 1)⁻¹ *
    (((ε 1 edge : ℤˣ) : ℤ) : F) * (((ε 1 edge : ℤˣ) : ℤ) : F)) * hε (ε 0 vertex) +
    (-(φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)))⁻¹ *
    (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) - 1)⁻¹) *
    hε (ε 1 edge)

/-- **The sign of the torsion of the circle.** For the homology orientation `ω` determined by
the class of a point and the fundamental class, every value of the torsion `τ^φ(S¹, e, ω)` is
`- φ(g) (t - 1)⁻¹` for a class `g` of `H₁(S¹)`, where `t` is the image under `φ` of the
generator of winding number `1`: whatever the maximal abelian covering, the fundamental family,
the order and the orientations of the cells and the graded basis determining `ω`, the sign of
the sign-refined torsion of the real cellular chain complex cancels the orientations of the
cells and leaves the sign `-1`. -/
theorem exists_eq_neg_of_isEulerTorsion {F : Type v} [Field F]
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* F}
    {e : EulerStructure UnitAddCircle} {ω : HomologyOrientation UnitAddCircle} {t : F}
    {k₀ : ℕ → ℕ}
    {hS₀ : ∀ n, Module.Basis (Fin (k₀ n)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle))}
    (h0 : ∀ j, hS₀ 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS₀ 1 j = fundamentalClass ℝ) (hω₀ : ω.IsPositive hS₀)
    (h : IsEulerTorsion φ e ω t) :
    ∃ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle),
      t = -(φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) *
        (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) - 1)⁻¹) := by
  obtain ⟨E, _, _, p, hp, h⟩ := h
  obtain ⟨f, g, -, -, ht⟩ := exists_eq_neg_of_ofCovering hp h0 h1 hω₀ h
  exact ⟨-g, ht⟩

/-- **Every Reidemeister torsion of the circle has the form `± g (t - 1)⁻¹`**, for every maximal
abelian covering of the circle and every ring homomorphism `φ` of the group ring of `H₁(S¹)` to
a field: it is the image under `φ` of a group element `g`, up to sign, divided by `φ(t) - 1`,
where `t` is the class of winding number `1`. -/
theorem exists_eq_of_isReidemeisterTorsion (hp : IsMaximalAbelianCovering p) {F : Type v}
    [Field F]
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* F) {τ : F}
    (h : IsReidemeisterTorsion hp.1.toMultiplicative φ τ) :
    ∃ (s : ℤˣ) (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)),
      τ = ((s : ℤ) : F) * φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) *
        (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) - 1)⁻¹ := by
  obtain ⟨f, o, k, ord, c, hc, rfl⟩ := h
  have hcc := hp.1.toMultiplicative.toContinuousConstSMul
  have hx : p (f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = 0 :=
    (f.apply_lift 0 vertex _).trans (map_vertex _ _)
  have hf0 : f.lift 0 vertex = ContinuousMap.const _
      (f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩) := by
    ext v
    exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨g, hg⟩ := exists_d_equivariantCellClass_eq hp (f.lift 1 edge)
    (fun v => f.apply_lift 1 edge v) hx
  rw [← hf0] at hg
  have hginv : φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-g))) =
      (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, map_one]
  have ht : Torsion.acyclicTorsion (twistedCellularChainComplex hp.1.toMultiplicative φ) c = _ :=
    acyclicTorsion_extendScalars_of_d_eq (fun g _ => hp.1.toMultiplicative.map_smul g) φ
      (f.lift 0 vertex) (f.lift 1 edge) _ hg o ord c (fun j => hc 0 j) (fun j => hc 1 j)
  refine ⟨o 0 vertex * o 1 edge, -g, ?_⟩
  rw [ht, map_mul φ, map_sub φ, map_one φ, mul_inv, hginv]
  push_cast
  ring

end Shape

section EulerClass

/-- The alternating sum over the cells of the circle is the term of the vertex minus the term
of the edge. -/
theorem signedCellSum_eq {M : Type*} [AddCommGroup M]
    (f : (Σ n, cell (univ : Set UnitAddCircle) n) → M) :
    signedCellSum f = f ⟨0, vertex⟩ - f ⟨1, edge⟩ := by
  unfold signedCellSum
  rw [finsum_cell]
  simp [sub_eq_add_neg]

/-- The point of the vertex of an Euler chain of the circle is the point `0`. -/
theorem eulerChain_point_vertex (ξ : EulerChain UnitAddCircle) : ξ.point ⟨0, vertex⟩ = 0 := by
  have h := ξ.point_mem ⟨0, vertex⟩
  rw [openCell_vertex] at h
  exact h

/-- The point of the edge of an Euler chain of the circle is not the point `0`. -/
theorem eulerChain_point_edge_ne (ξ : EulerChain UnitAddCircle) : ξ.point ⟨1, edge⟩ ≠ 0 := by
  have h := ξ.point_mem ⟨1, edge⟩
  rw [openCell_edge] at h
  exact h

/-- The real number in `[0, 1)` over a point of the circle lies in `(0, 1)` when the point is
not `0`. -/
theorem equivIco_mem_Ioo {y : UnitAddCircle} (hy : y ≠ 0) :
    ((AddCircle.equivIco 1 0 y : Ico (0 : ℝ) (0 + 1)) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h := (AddCircle.equivIco 1 0 y).2
  refine ⟨lt_of_le_of_ne h.1 fun h0 => hy ?_, by simpa using h.2⟩
  have h1 : ((AddCircle.equivIco 1 0 y : Ico (0 : ℝ) (0 + 1)) : UnitAddCircle) = y :=
    AddCircle.coe_equivIco
  rw [← h1, ← h0]
  rfl

/-- The projection of a segment of the open interval `(0, 1)` lies in the open edge of the
circle. -/
theorem range_coeMap_comp_segment_subset {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    range (coeMap.comp (segment a b)) ⊆ openCell 1 edge := by
  rintro _ ⟨s, rfl⟩
  rw [openCell_edge]
  intro h0
  obtain ⟨k, hk⟩ := (coe_eq_zero_iff _).1 h0
  have ht := (stdSimplexHomeomorphUnitInterval s).2
  have hval : segment a b s = a + (stdSimplexHomeomorphUnitInterval s : ℝ) * (b - a) := rfl
  have hmul : (stdSimplexHomeomorphUnitInterval s : ℝ) * (b - a) =
      (stdSimplexHomeomorphUnitInterval s : ℝ) * b - (stdSimplexHomeomorphUnitInterval s : ℝ) * a :=
    mul_sub _ _ _
  have e1 := mul_nonneg ht.1 hb.1.le
  have e2 := mul_nonneg (sub_nonneg.2 ht.2) ha.1.le
  have e3 := mul_nonneg ht.1 (sub_nonneg.2 hb.2.le)
  have e4 := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ha.2.le)
  have h1 : (0 : ℝ) < segment a b s := by
    rw [hval]
    rcases le_or_gt (stdSimplexHomeomorphUnitInterval s : ℝ) 2⁻¹ with h | h
    · nlinarith [ha.1]
    · nlinarith [hb.1]
  have h2 : segment a b s < 1 := by
    rw [hval]
    rcases le_or_gt (stdSimplexHomeomorphUnitInterval s : ℝ) 2⁻¹ with h | h
    · nlinarith [ha.2]
    · nlinarith [hb.2]
  rw [← hk] at h1 h2
  have h3 : (0 : ℤ) < k := by exact_mod_cast h1
  have h4 : k < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- The arc of an Euler chain `ξ` of the circle: the singular 1-simplex running along the edge
from the point of `ξ` in the edge back to the vertex, in the negative direction. -/
noncomputable def eulerArc (ξ : EulerChain UnitAddCircle) :
    C(stdSimplex ℝ (Fin 2), UnitAddCircle) :=
  coeMap.comp (segment (AddCircle.equivIco 1 0 (ξ.point ⟨1, edge⟩) : Ico (0 : ℝ) (0 + 1)) 0)

/-- The arc of an Euler chain starts at its point in the edge. -/
theorem eulerArc_vertex_zero (ξ : EulerChain UnitAddCircle) :
    eulerArc ξ (stdSimplex.vertex 0) = ξ.point ⟨1, edge⟩ := by
  show coeMap (segment _ 0 (stdSimplex.vertex 0)) = _
  rw [segment_vertex_zero]
  exact AddCircle.coe_equivIco

/-- The arc of an Euler chain ends at the vertex. -/
theorem eulerArc_vertex_one (ξ : EulerChain UnitAddCircle) :
    eulerArc ξ (stdSimplex.vertex 1) = 0 := by
  show coeMap (segment _ 0 (stdSimplex.vertex 1)) = _
  rw [segment_vertex_one]
  rfl

/-- An Euler chain of the circle, reversed and closed by its arc, has vanishing boundary. -/
theorem d_neg_chain_add_eulerArc (ξ : EulerChain UnitAddCircle) :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 1 0).hom
        (-ξ.chain + simplexChain (eulerArc ξ)) = 0 := by
  rw [map_add, map_neg, ξ.d_chain, signedCellSum_eq, d_simplexChain_one, eulerArc_vertex_zero,
    eulerArc_vertex_one, eulerChain_point_vertex]
  abel

/-- Two Euler chains of the circle with trivial quotient, reversed and closed by their arcs,
differ by a boundary. -/
theorem exists_d_eq_of_isQuotient_zero {ξ η : EulerChain UnitAddCircle}
    (h : ξ.IsQuotient η 0) :
    ∃ w, ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 2 1).hom w =
        (-ξ.chain + simplexChain (eulerArc ξ)) - (-η.chain + simplexChain (eulerArc η)) := by
  obtain ⟨γ, hγr, hγ0, hγ1, y, hy, hy0⟩ := h
  rw [signedCellSum_eq] at hy
  obtain ⟨wy, hwy⟩ := (Torsion.homologyπ_eq_zero_iff _ 1 y).1 hy0
  -- the path in the vertex is a loop in a point
  have := contractibleSpace_openCell (C := (univ : Set UnitAddCircle)) 0 vertex
  have := contractibleSpace_openCell (C := (univ : Set UnitAddCircle)) 1 edge
  obtain ⟨wv, hwv⟩ := exists_d_eq_simplexChain_of_loop (openCell 0 vertex) (γ ⟨0, vertex⟩)
    (hγr ⟨0, vertex⟩) (by
      rw [hγ0, hγ1, eulerChain_point_vertex, eulerChain_point_vertex])
  -- the path in the edge is homologous to the projection of a segment
  have ha := equivIco_mem_Ioo (eulerChain_point_edge_ne ξ)
  have hb := equivIco_mem_Ioo (eulerChain_point_edge_ne η)
  obtain ⟨we, hwe⟩ := exists_d_eq_simplexChain_sub (openCell 1 edge) (γ ⟨1, edge⟩)
    (coeMap.comp (segment (AddCircle.equivIco 1 0 (ξ.point ⟨1, edge⟩) : Ico (0 : ℝ) (0 + 1))
      (AddCircle.equivIco 1 0 (η.point ⟨1, edge⟩) : Ico (0 : ℝ) (0 + 1))))
    (hγr ⟨1, edge⟩) (range_coeMap_comp_segment_subset ha hb)
    (by
      rw [hγ0]
      show _ = coeMap (segment _ _ (stdSimplex.vertex 0))
      rw [segment_vertex_zero]
      exact AddCircle.coe_equivIco.symm)
    (by
      rw [hγ1]
      show _ = coeMap (segment _ _ (stdSimplex.vertex 1))
      rw [segment_vertex_one]
      exact AddCircle.coe_equivIco.symm)
  obtain ⟨wt, hwt⟩ := exists_d_eq_coeMap_triangle
    (AddCircle.equivIco 1 0 (ξ.point ⟨1, edge⟩) : Ico (0 : ℝ) (0 + 1))
    (AddCircle.equivIco 1 0 (η.point ⟨1, edge⟩) : Ico (0 : ℝ) (0 + 1)) 0
  refine ⟨wt - we + wv - wy, ?_⟩
  rw [map_sub, map_add, map_sub, hwt, hwe, hwv, hwy, hy]
  unfold eulerArc
  abel

/-- **The class of an Euler structure of the circle.** There is a map from the Euler structures
of the circle to its first homology group that sends the Euler structure of an Euler chain `ξ`
to the homology class of the cycle obtained by reversing `ξ` and closing it by the arc that
runs along the edge from the point of `ξ` in the edge back to the vertex. -/
theorem exists_eulerClass :
    ∃ n : EulerStructure UnitAddCircle → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle),
      ∀ (ξ : EulerChain UnitAddCircle)
        (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).cycles 1),
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom z =
            -ξ.chain + simplexChain (eulerArc ξ) →
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom z =
            n (EulerStructure.mk ξ) := by
  have hcyc := fun ξ : EulerChain UnitAddCircle =>
    Torsion.exists_cycle_of_d_eq_zero _ 0 _ (d_neg_chain_add_eulerArc ξ)
  have key : ∀ (ξ η : EulerChain UnitAddCircle), ξ.IsQuotient η 0 →
      ∀ z z' : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).cycles 1,
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom z =
            -ξ.chain + simplexChain (eulerArc ξ) →
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom z' =
            -η.chain + simplexChain (eulerArc η) →
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom z =
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom z' := by
    intro ξ η h z z' hz hz'
    obtain ⟨w, hw⟩ := exists_d_eq_of_isQuotient_zero h
    have h0 : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom
          (z - z') = 0 := by
      rw [Torsion.homologyπ_eq_zero_iff]
      exact ⟨w, by rw [hw, map_sub, hz, hz']⟩
    rw [map_sub] at h0
    exact sub_eq_zero.1 h0
  refine ⟨Quot.lift (fun ξ => ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom
        (hcyc ξ).choose) (fun ξ η h => key ξ η h _ _ (hcyc ξ).choose_spec (hcyc η).choose_spec),
    fun ξ z hz => ?_⟩
  exact key ξ ξ (EulerChain.isQuotient_zero_of_sub_mem_range rfl (by
    rw [sub_self]
    exact zero_mem _)) _ _ hz (hcyc ξ).choose_spec

end EulerClass


section Exact

variable {E : Type} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) E]
  {p : C(E, UnitAddCircle)}

/-- **The class of the Euler structure of a fundamental family.** In a maximal abelian covering
of the circle, let a spider with legs `σ` represent the Euler chain `ξ` for the fundamental
family `f`, and let the lift of the edge start at the translate by `g` of the lift of the
vertex. Then the cycle obtained by reversing `ξ` and closing it by its arc has the homology
class `g`. -/
theorem homologyπ_eq_of_spider (hp : IsMaximalAbelianCovering p) (f : FundamentalFamily p)
    {x : E} {σ : (Σ n, cell (univ : Set UnitAddCircle) n) → C(stdSimplex ℝ (Fin 2), E)}
    {ξ : EulerChain UnitAddCircle} (hx : ∀ c, σ c (stdSimplex.vertex 0) = x)
    (hσ : ∀ c, σ c (stdSimplex.vertex 1) ∈
      f.lift c.1 c.2 '' {v | (v : Fin c.1 → ℝ) ∈ Metric.ball 0 1})
    (hξ : ξ.chain = ∑ᶠ c : Σ n, cell (univ : Set UnitAddCircle) n,
      ((-1) ^ c.1 : ℤ) • simplexChain (p.comp (σ c)))
    {g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)}
    (hg : f.lift 1 edge (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) =
      g +ᵥ f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
    (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom z =
        -ξ.chain + simplexChain (eulerArc ξ)) :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom z = g := by
  have hpc := hp.2.1
  have hpx₀ : p (f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = 0 :=
    (f.apply_lift 0 vertex _).trans (map_vertex _ _)
  -- the legs of the spider
  have hσv : σ ⟨0, vertex⟩ (stdSimplex.vertex 1) =
      f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
    obtain ⟨v, -, hv⟩ := hσ ⟨0, vertex⟩
    rw [← hv]
    exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨v₁, hv₁, hσe⟩ := hσ ⟨1, edge⟩
  have hξc : ξ.chain = simplexChain (p.comp (σ ⟨0, vertex⟩)) -
      simplexChain (p.comp (σ ⟨1, edge⟩)) := by
    rw [hξ, finsum_cell]
    simp [sub_eq_add_neg]
  -- the point of the Euler chain in the edge
  have hpt : ξ.point ⟨1, edge⟩ = p (f.lift 1 edge v₁) := by
    have h1 := ξ.d_chain
    rw [signedCellSum_eq, hξc, map_sub, d_simplexChain_one, d_simplexChain_one] at h1
    simp only [ContinuousMap.comp_apply] at h1
    rw [hx, hx, hσv, hpx₀, ← hσe, eulerChain_point_vertex, sub_sub_sub_cancel_right] at h1
    have h3 := simplexChain_injective (sub_right_injective h1)
    exact (congrArg (fun m => m (stdSimplex.vertex 0)) h3).symm
  have hw : |(v₁ : Fin 1 → ℝ) 0| < 1 := (mem_ball_iff _).1 hv₁
  have ha01 : ((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹ ∈ Ioo (0 : ℝ) 1 := by
    rw [abs_lt] at hw
    constructor <;> linarith [hw.1, hw.2]
  have hpa : p (f.lift 1 edge v₁) = ((((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle) :=
    (f.apply_lift 1 edge v₁).trans (map_edge _ _)
  have harc : eulerArc ξ = coeMap.comp (segment (((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹) 0) := by
    unfold eulerArc
    rw [hpt, hpa, AddCircle.equivIco_coe_of_mem
      (show ((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹ ∈ Ico (0 : ℝ) (0 + 1) from
        ⟨ha01.1.le, by rw [zero_add]; exact ha01.2⟩)]
  -- the arc lifted along the edge
  have hseg : ∀ s, segment (((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹) 0 s ∈ Icc (0 : ℝ) 1 := by
    intro s
    have ht := (stdSimplexHomeomorphUnitInterval s).2
    have hval : segment (((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹) 0 s = ((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹ +
      (stdSimplexHomeomorphUnitInterval s : ℝ) * (0 - ((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹) := rfl
    have e1 := mul_nonneg (sub_nonneg.2 ht.2) ha01.1.le
    have e2 := mul_nonneg ht.1 ha01.1.le
    rw [hval]
    constructor <;> nlinarith [ha01.2]
  let κ : C(stdSimplex ℝ (Fin 2), Metric.closedBall (0 : Fin 1 → ℝ) 1) :=
    ⟨fun s => ⟨fun _ => 2 * segment (((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹) 0 s - 1,
      (mem_closedBall_iff _).2 (by
        rw [abs_le]
        constructor <;> linarith [(hseg s).1, (hseg s).2])⟩,
      Continuous.subtype_mk (continuous_pi fun _ =>
        (continuous_const.mul (segment _ 0).continuous).sub continuous_const) _⟩
  have hκ0 : κ (stdSimplex.vertex 0) = v₁ := by
    refine Subtype.ext (funext fun i => ?_)
    show 2 * segment (((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹) 0 (stdSimplex.vertex 0) - 1 = _
    rw [segment_vertex_zero, Subsingleton.elim i 0]
    ring
  have hκ1 : κ (stdSimplex.vertex 1) = stdSimplex.toClosedBall 1 (stdSimplex.vertex 0) := by
    refine Subtype.ext (funext fun i => ?_)
    show 2 * segment (((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹) 0 (stdSimplex.vertex 1) - 1 = _
    rw [segment_vertex_one, stdSimplex.coe_toClosedBall_one_vertex_zero]
    norm_num
  have hpδ : p.comp ((f.lift 1 edge).comp κ) =
      coeMap.comp (segment (((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹) 0) := by
    ext s
    show p (f.lift 1 edge (κ s)) = _
    rw [f.apply_lift, map_edge]
    show (((2 * segment (((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹) 0 s - 1 + 1) * 2⁻¹ : ℝ) :
      UnitAddCircle) = ((segment (((v₁ : Fin 1 → ℝ) 0 + 1) * 2⁻¹) 0 s : ℝ) : UnitAddCircle)
    congr 1
    ring
  -- a simplex from the lift of the vertex to its translate
  have hU : PathConnectedSpace (univ : Set E) :=
    isPathConnected_iff_pathConnectedSpace.1 (pathConnectedSpace_iff_univ.1 inferInstance)
  obtain ⟨τ, -, hτ0, hτ1⟩ := exists_simplex_joining (univ : Set E)
    (mem_univ (f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩))
    (mem_univ (g +ᵥ f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩))
  obtain ⟨zτ, hzτ, hzτg⟩ := hp.2.2 τ g (by rw [hτ0, hτ1])
  -- the closed chain of the total space
  obtain ⟨w, hw⟩ := hp.exists_d_eq_map
    (simplexChain τ + simplexChain (σ ⟨0, vertex⟩) - simplexChain (σ ⟨1, edge⟩) -
      simplexChain ((f.lift 1 edge).comp κ)) (by
    rw [map_sub, map_sub, map_add, d_simplexChain_one, d_simplexChain_one, d_simplexChain_one,
      d_simplexChain_one, hτ0, hτ1, hx, hx, hσv, ← hσe]
    simp only [ContinuousMap.comp_apply]
    rw [hκ0, hκ1, hg]
    abel)
  rw [map_sub, map_sub, map_add, map_simplexChain, map_simplexChain, map_simplexChain,
    map_simplexChain, hpδ, ← harc] at hw
  have h0 : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom
        (zτ - z) = 0 := by
    rw [Torsion.homologyπ_eq_zero_iff]
    refine ⟨w, ?_⟩
    rw [hw, map_sub, hzτ, hz, hξc]
    abel
  rw [map_sub, hzτg] at h0
  exact (sub_eq_zero.1 h0).symm

/-- **The Euler structure of a fundamental family of the circle determines the position of the
lifted edge.** If fundamental families of cells in two maximal abelian coverings of the circle
give rise to the same Euler structure, and the lifts of the edge start at the translates by `g`
and by `g'` of the lifts of the vertex, then `g = g'`. -/
theorem eq_of_isFamilyOf {E' : Type} [TopologicalSpace E']
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) E']
    {p' : C(E', UnitAddCircle)} (hp : IsMaximalAbelianCovering p)
    (hp' : IsMaximalAbelianCovering p') {f : FundamentalFamily p} {f' : FundamentalFamily p'}
    {e : EulerStructure UnitAddCircle} (he : IsEulerTorsion.IsFamilyOf f e)
    (he' : IsEulerTorsion.IsFamilyOf f' e)
    {g g' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)}
    (hg : f.lift 1 edge (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) =
      g +ᵥ f.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
    (hg' : f'.lift 1 edge (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) =
      g' +ᵥ f'.lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩) : g = g' := by
  obtain ⟨n, hn⟩ := exists_eulerClass
  obtain ⟨x, σ, ξ, hx, hσ, hξ, rfl⟩ := he
  obtain ⟨x', σ', ξ', hx', hσ', hξ', hee⟩ := he'
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _ (d_neg_chain_add_eulerArc ξ)
  obtain ⟨z', hz'⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _ (d_neg_chain_add_eulerArc ξ')
  rw [← homologyπ_eq_of_spider hp f hx hσ hξ hg z hz,
    ← homologyπ_eq_of_spider hp' f' hx' hσ' hξ' hg' z' hz', hn ξ z hz, hn ξ' z' hz', hee]

/-- **The torsion of the circle is exactly `- t ^ (a - b) (t - 1)⁻¹`.** Let `e` be the Euler
structure of the fundamental family of cells of the line formed by the vertex `a` and the edge
`[b, b + 1]`, and `ω` the homology orientation determined by the class of a point and the
fundamental class. An element of `F` is a value of the torsion `τ^φ(S¹, e, ω)` if and only if
it is `- t ^ (a - b) (t - 1)⁻¹`, where `t` is the image under `φ` of the generator of `H₁(S¹)`
of winding number `1`: the value does not depend on the maximal abelian covering, the
fundamental family, the order and the orientations of the cells, or the basis of the real
homology. -/
theorem isEulerTorsion_iff {F : Type v} [Field F]
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* F)
    (a b : ℤ) {e : EulerStructure UnitAddCircle}
    (he : IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily a b) e)
    {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ)
    (hω : ω.IsPositive hS) (x : F) :
    IsEulerTorsion φ e ω x ↔
      x = -(φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) ^ (a - b) *
        (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) - 1)⁻¹) := by
  constructor
  · rintro ⟨E, _, _, p, hp, h⟩
    obtain ⟨f, g, hfam, hg, rfl⟩ := exists_eq_neg_of_ofCovering hp h0 h1 hω h
    have hgℝ : (fundamentalFamily a b).lift 1 edge
        (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) =
        homologyOneEquiv.symm (b - a) +ᵥ
          (fundamentalFamily a b).lift 0 vertex ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
      rw [fundamentalFamily_lift_one, fundamentalFamily_lift_zero, edgeLift_apply,
        vertexLift_apply, stdSimplex.coe_toClosedBall_one_vertex_zero]
      show _ = (a : ℝ) + ((homologyOneEquiv (homologyOneEquiv.symm (b - a)) : ℤ) : ℝ)
      rw [LinearEquiv.apply_symm_apply]
      push_cast
      ring
    have hgg := eq_of_isFamilyOf hp isMaximalAbelianCovering_coeMap hfam he hg hgℝ
    have e3 : (Multiplicative.ofAdd (-g) : Multiplicative
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) =
        Multiplicative.ofAdd (homologyOneEquiv.symm 1) ^ (a - b) := by
      rw [hgg, ← ofAdd_zsmul, ← map_zsmul, ← map_neg, smul_eq_mul, mul_one, neg_sub]
    rw [e3, map_of_zpow]
  · rintro rfl
    exact isEulerTorsion φ a b he hS h0 h1 hω

end Exact

section Domain

/-- The group ring of the first homology group of the circle is an integral domain: the group
is infinite cyclic. -/
theorem isDomain_monoidAlgebra_homology :
    IsDomain (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)))) :=
  MulEquiv.isDomain (MonoidAlgebra ℤ (Multiplicative ℤ))
    (MonoidAlgebra.mapDomainRingEquiv ℤ
      (AddEquiv.toMultiplicative homologyOneEquiv.toAddEquiv)).toMulEquiv

/-- The projections of the group ring of `H₁(S¹)` to the residue fields of its ring of fractions
are injective: the ring of fractions is a field. -/
theorem injective_mk_comp_algebraMap
    (𝔪 : MaximalSpectrum (FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)))))) :
    Function.Injective (Ideal.Quotient.mk 𝔪.asIdeal) ∧
    Function.Injective ((Ideal.Quotient.mk 𝔪.asIdeal).comp
      (algebraMap (MonoidAlgebra ℤ (Multiplicative
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))))
        (FractionRing (MonoidAlgebra ℤ (Multiplicative
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))))))) := by
  have := isDomain_monoidAlgebra_homology
  have hbot : 𝔪.asIdeal = ⊥ :=
    (Ideal.eq_bot_or_top 𝔪.asIdeal).resolve_right 𝔪.isMaximal.ne_top
  have h1 : Function.Injective (Ideal.Quotient.mk 𝔪.asIdeal) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [Ideal.Quotient.eq_zero_iff_mem, hbot] at hx
    exact hx
  exact ⟨h1, h1.comp (IsFractionRing.injective _ _)⟩

end Domain

/-- A generator of the first homology group of the circle is not a torsion class. -/
theorem notMem_torsion_of_forall_exists_zsmul
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)}
    (hc : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle), ∃ n : ℤ, x = n • c) :
    c ∉ AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) := by
  intro h
  obtain ⟨k, hk, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
  obtain ⟨n, hn⟩ := hc (homologyOneEquiv.symm 1)
  have h1 : k • homologyOneEquiv.symm 1 = 0 := by
    rw [hn, smul_comm, hk0, zsmul_zero]
  have h4 := congrArg homologyOneEquiv h1
  rw [map_nsmul, LinearEquiv.apply_symm_apply, map_zero] at h4
  simp at h4
  omega

end UnitAddCircle
