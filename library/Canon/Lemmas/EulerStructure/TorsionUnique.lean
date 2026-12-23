/-
The torsion of an Euler structure does not depend on the choices.
-/
import Canon.Lemmas.EulerStructure.TorsionAction
import Canon.Lemmas.CWComplex.CoveringIso
import Canon.Lemmas.CWComplex.LocallyPathConnected
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.Covering.MaximalAbelianUnique
import Canon.Lemmas.EulerStructure.ChoiceChange
import Canon.Lemmas.EulerStructure.FamilyChange
import Canon.Lemmas.Torsion.Unique

/-!
# The torsion of an Euler structure is well defined

* The torsion does not depend on the fundamental family: in a maximal abelian covering, two
  fundamental families of cells with the same Euler structure differ cell by cell by classes of
  `H₁(X)` whose alternating sum vanishes, so they give the same torsion.
* The torsion does not depend on the maximal abelian covering: two maximal abelian coverings
  are isomorphic over `X`, compatibly with the translations by `H₁(X)`, and the isomorphism
  carries a family of cells, its Euler structure and its torsion along.
* The torsion has at most one value, whatever the maximal abelian covering, the family of the
  Euler structure, the order and the orientations of the cells, and the basis of the real
  homology determining the homology orientation; the signs of the two factors cancel, and the
  number of cells is even.  A finite connected CW complex has a maximal abelian covering, so
  its torsion has exactly one value.

## Main results

* `Topology.CWComplex.IsEulerTorsion.iff_of_isFamilyOf`: the values of the torsion are those
  computed in any maximal abelian covering from any family of the Euler structure.
* `Topology.CWComplex.IsEulerTorsion.unique`: the torsion has at most one value.
* `Topology.CWComplex.IsEulerTorsion.existsUnique`: the torsion has exactly one value.
-/

namespace Topology.CWComplex.IsEulerTorsion

universe u v

open CategoryTheory AlgebraicTopology

section FamilyChange

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]
  {E : Type u} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

omit [T2Space X] in
/-- **Translating lifted cells moves the Euler structure.** In a maximal abelian covering,
translating the lifts of the cells `c` of a finite set `S` by classes `g c` of `H₁(X)` moves the
Euler structure of the family by the alternating sum `∑ c ∈ S, (-1) ^ dim c • g c`. -/
theorem IsFamilyOf.translate (hp : IsMaximalAbelianCovering p)
    {f : FundamentalFamily p} {e : EulerStructure X} (hf : IsEulerTorsion.IsFamilyOf f e)
    (g : (Σ n, cell (Set.univ : Set X) n) →
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (S : Finset (Σ n, cell (Set.univ : Set X) n)) :
    IsEulerTorsion.IsFamilyOf
      (f.translate hp.1.toMultiplicative (fun c => Multiplicative.ofAdd (g c)) S)
      ((∑ c ∈ S, (-1 : ℤ) ^ c.1 • g c) +ᵥ e) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, zero_vadd, f.translate_empty]
    exact hf
  | insert c S hc ih =>
    rw [Finset.sum_insert hc, add_vadd]
    refine ih.vadd_cell hp c.1 c.2 (g c) (fun v => ?_)
      (fun n i hne => f.translate_insert_lift_of_ne _ _ S n i hne)
    rw [f.translate_insert_lift _ _ hc]
    rfl

/-- In a maximal abelian covering of a finite CW complex, the torsion of `F ⊗_φ C_*(E)` based
by a fundamental family `f` of cells with Euler structure `e` is also the torsion for every
other family `f'` with Euler structure `e`, for the same orientations and order of the cells:
the lifts of the cells in `f'` are the translates of their lifts in `f` by classes `g c` of
`H₁(X)`, the alternating sum of the `g c` vanishes because `H₁(X)` acts freely on the Euler
structures, and so the factors `φ(g c) ^ ((-1) ^ dim c)` of the torsion cancel. -/
theorem IsFamilyOf.isTorsion_of_isFamilyOf (hp : IsMaximalAbelianCovering p)
    {f f' : FundamentalFamily p} {e : EulerStructure X}
    (hf : IsEulerTorsion.IsFamilyOf f e) (hf' : IsEulerTorsion.IsFamilyOf f' e)
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
    {o : ∀ n, cell (Set.univ : Set X) n → ℤˣ} {k : ℕ → ℕ}
    {ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n} {t : F}
    (h : f.IsTorsion hp.1.toMultiplicative φ o ord t) :
    f'.IsTorsion hp.1.toMultiplicative φ o ord t := by
  classical
  have := hp.1.toMultiplicative.toContinuousConstSMul
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, m < i → k i = 0 := by
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
      (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
    refine ⟨m, fun i hi => ?_⟩
    have hempty := hm i hi.le
    by_contra hne
    exact hempty.elim (ord i ⟨0, Nat.pos_of_ne_zero hne⟩)
  have hfin : _root_.Finite (Σ n, cell (Set.univ : Set X) n) :=
    RelCWComplex.finite_cells_of_finite
  let _ := Fintype.ofFinite (Σ n, cell (Set.univ : Set X) n)
  choose g hg using fun c : Σ n, cell (Set.univ : Set X) n =>
    RelCWComplex.exists_lift_eq_smulMap_comp hp.1.toMultiplicative f f' c.1 c.2
  have hf'eq : f.translate hp.1.toMultiplicative
      (fun c => Multiplicative.ofAdd (Multiplicative.toAdd (g c))) Finset.univ = f' :=
    FundamentalFamily.ext (funext fun n => funext fun i =>
      (f.translate_lift_of_mem _ _ (c := ⟨n, i⟩) (Finset.mem_univ _)).trans
        (hg ⟨n, i⟩).symm)
  have hE := IsFamilyOf.translate hp hf (fun c => Multiplicative.toAdd (g c)) Finset.univ
  rw [hf'eq] at hE
  have h0 : ∑ c, (-1 : ℤ) ^ c.1 • Multiplicative.toAdd (g c) = 0 :=
    EulerStructure.eq_zero_of_vadd_eq (IsFamilyOf.unique_of_isMaximalAbelianCovering hp hE hf')
  have hT := h.translate m hm (fun c => Multiplicative.ofAdd (Multiplicative.toAdd (g c)))
    Finset.univ
  rw [hf'eq] at hT
  let ψ : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →* F :=
    φ.toMonoidHom.comp (MonoidAlgebra.of ℤ _)
  have hprod : ∏ c, φ (MonoidAlgebra.of ℤ _
      (Multiplicative.ofAdd (Multiplicative.toAdd (g c)))) ^ ((-1 : ℤ) ^ c.1) = 1 := by
    have h1 : ∀ c : Σ n, cell (Set.univ : Set X) n,
        φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (Multiplicative.toAdd (g c)))) ^
          ((-1 : ℤ) ^ c.1) =
        ψ (Multiplicative.ofAdd ((-1 : ℤ) ^ c.1 • Multiplicative.toAdd (g c))) := fun c => by
      rw [ofAdd_zsmul, map_zpow]
      rfl
    rw [Finset.prod_congr rfl fun c _ => h1 c, ← map_prod, ← ofAdd_sum, h0, ofAdd_zero, map_one]
  rwa [hprod, one_mul] at hT

/-- **The torsion does not depend on the fundamental family of an Euler structure.** In a
maximal abelian covering of a finite CW complex, two fundamental families of cells with the
same Euler structure give the same torsion of `F ⊗_φ C_*(E)`, for the same orientations and
order of the cells. -/
theorem IsFamilyOf.isTorsion_iff (hp : IsMaximalAbelianCovering p)
    {f f' : FundamentalFamily p} {e : EulerStructure X}
    (hf : IsEulerTorsion.IsFamilyOf f e) (hf' : IsEulerTorsion.IsFamilyOf f' e)
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) (t : F) :
    f.IsTorsion hp.1.toMultiplicative φ o ord t ↔
      f'.IsTorsion hp.1.toMultiplicative φ o ord t :=
  ⟨IsFamilyOf.isTorsion_of_isFamilyOf hp hf hf', IsFamilyOf.isTorsion_of_isFamilyOf hp hf' hf⟩

/-- **Every fundamental family of the Euler structure computes the torsion.** Let `f'` be a
fundamental family of cells of a maximal abelian covering whose Euler structure is `e`. Then `t`
is a value of the torsion of `e` and `ω` computed in this covering if and only if it is obtained
from the family `f'`: for some order and orientations of the cells and some basis of the real
homology determining `ω`, it is the sign of the sign-refined torsion of the real cellular chain
complex times the torsion of `F ⊗_φ C_*(E)` based by `f'`. -/
theorem OfCovering.iff_of_isFamilyOf (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    {e : EulerStructure X} (ω : HomologyOrientation X) {f' : FundamentalFamily p}
    (hf' : IsEulerTorsion.IsFamilyOf f' e) (t : F) :
    IsEulerTorsion.OfCovering p hp.1 φ e ω t ↔
    ∃ (N : ℕ → ℕ) (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n)
      (ε : ∀ n, cell (Set.univ : Set X) n → ℤˣ)
      (cR : ∀ n, Module.Basis (Fin (N n)) ℝ
        ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).X n))
      (k : ℕ → ℕ)
      (hR : ∀ n, Module.Basis (Fin (k n)) ℝ
        ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).homology n))
      (hS : ∀ n, Module.Basis (Fin (k n)) ℝ
        (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
          (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)))
      (m : ℕ) (t₀ : F),
      f'.IsTorsion hp.1.toMultiplicative φ ε ord t₀ ∧
      (∀ n j, cR n j = (((ε n (ord n j) : ℤˣ) : ℤ) : ℝ) •
        RelCWComplex.cellClass ℝ (id : X → X) (Set.univ : Set X) n
          (p.comp (f'.lift n (ord n j)))) ∧
      (∀ n j, RelCWComplex.IsCellularRepresentative ℝ (id : X → X) n (hR n j) (hS n j)) ∧
      ω.IsPositive hS ∧
      (∀ n, N n ≠ 0 → n ∈ Finset.Iic m) ∧
      t = (SignType.sign (Torsion.signRefinedTorsion m _ cR hR) : F) * t₀ := by
  constructor
  · rintro ⟨f, N, ord, ε, cR, k, hR, hS, m, t₀, hfam, htor, hcR, hrep, hω, hm, rfl⟩
    refine ⟨N, ord, ε, cR, k, hR, hS, m, t₀,
      IsFamilyOf.isTorsion_of_isFamilyOf hp hfam hf' htor, ?_, hrep, hω, hm, rfl⟩
    intro n j
    have hcomp : p.comp (f'.lift n (ord n j)) = p.comp (f.lift n (ord n j)) :=
      ContinuousMap.ext fun v => (f'.apply_lift n _ v).trans (f.apply_lift n _ v).symm
    rw [hcR, hcomp]
  · rintro ⟨N, ord, ε, cR, k, hR, hS, m, t₀, htor, hcR, hrep, hω, hm, rfl⟩
    exact ⟨f', N, ord, ε, cR, k, hR, hS, m, t₀, hf', htor, hcR, hrep, hω, hm, rfl⟩

end FamilyChange

section CoveringChange

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]
  {E E' : Type u} [TopologicalSpace E] [TopologicalSpace E']
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E']
  {p : C(E, X)} {p' : C(E', X)}

/-- **The torsion does not depend on the maximal abelian covering.** A value of the torsion of
`e` and `ω` computed in one maximal abelian covering of the finite CW complex `X` is a value
computed in every other one: the two coverings are isomorphic over `X`, compatibly with the
translations by `H₁(X)`, and the isomorphism carries the fundamental family of cells, its
Euler structure and the torsion of `F ⊗_φ C_*(E)` along. -/
theorem OfCovering.of_isMaximalAbelianCovering (hp : IsMaximalAbelianCovering p)
    (hp' : IsMaximalAbelianCovering p')
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsEulerTorsion.OfCovering p hp.1 φ e ω t) :
    IsEulerTorsion.OfCovering p' hp'.1 φ e ω t := by
  have hlpc : LocallyPathConnectedSpace X := Topology.CWComplex.locallyPathConnectedSpace X
  have := hp.2.1
  obtain ⟨a⟩ := (inferInstance : Nonempty E)
  obtain ⟨a', ha'⟩ := hp'.1.surjective (p a)
  obtain ⟨Φ, hΦ, hΦG, -⟩ := hp.exists_homeomorph hp' ha'.symm
  obtain ⟨f, N, ord, ε, cR, k, hR, hS, m, t₀, hfam, htor, hcR, hrep, hω, hm, rfl⟩ := h
  let Φc : C(E, E') := ⟨Φ, Φ.continuous⟩
  let f' : FundamentalFamily p' := FundamentalFamily.mk hp'.1.isCoveringMap
    (fun n i => Φc.comp (f.lift n i)) (fun n i v => (hΦ _).trans (f.apply_lift n i v))
  have hm' : ∀ i, m < i → N i = 0 := fun i hi => by
    by_contra hne
    exact absurd (Finset.mem_Iic.1 (hm i hne)) (not_le.2 hi)
  refine ⟨f', N, ord, ε, cR, k, hR, hS, m, t₀, ?_,
    htor.of_homeomorph m hm' Φ hΦ (fun g y => hΦG (Multiplicative.toAdd g) y)
      (fun n i v => rfl), ?_, hrep, hω, hm, rfl⟩
  · obtain ⟨x, σ, ξ, hx, hσ, hξ, rfl⟩ := hfam
    refine ⟨Φ x, fun c => Φc.comp (σ c), ξ, fun c => congrArg Φ (hx c), fun c => ?_, ?_,
      rfl⟩
    · obtain ⟨v, hv, hv'⟩ := hσ c
      exact ⟨v, hv, congrArg Φ hv'⟩
    · have hcomp : ∀ c, p'.comp (Φc.comp (σ c)) = p.comp (σ c) := fun c =>
        ContinuousMap.ext fun s => hΦ _
      simp only [hcomp]
      exact hξ
  · intro n j
    have hcomp : p'.comp (f'.lift n (ord n j)) = p.comp (f.lift n (ord n j)) :=
      ContinuousMap.ext fun v => hΦ _
    rw [hcR, hcomp]

/-- **The torsion may be computed in any maximal abelian covering.** For a maximal abelian
covering `p` of the finite CW complex `X`, the values of the torsion of `e` and `ω` are the
values computed in `p`. -/
theorem iff_ofCovering (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) (t : F) :
    IsEulerTorsion φ e ω t ↔ IsEulerTorsion.OfCovering p hp.1 φ e ω t :=
  ⟨fun ⟨_, _, _, _, hq, h⟩ => OfCovering.of_isMaximalAbelianCovering hq hp h,
    fun h => ⟨E, _, _, p, hp, h⟩⟩

/-- **The torsion may be computed in any maximal abelian covering from any fundamental family
of the Euler structure.** Let `p` be a maximal abelian covering of the finite CW complex `X`
and `f'` a fundamental family of cells whose Euler structure is `e`. Then `t` is a value of the
torsion of `e` and `ω` if and only if, for some order and orientations of the cells and some
basis of the real homology determining `ω`, it is the sign of the sign-refined torsion of the
real cellular chain complex times the torsion of `F ⊗_φ C_*(E)` based by `f'`. -/
theorem iff_of_isFamilyOf (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    {e : EulerStructure X} (ω : HomologyOrientation X) {f' : FundamentalFamily p}
    (hf' : IsEulerTorsion.IsFamilyOf f' e) (t : F) :
    IsEulerTorsion φ e ω t ↔
    ∃ (N : ℕ → ℕ) (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n)
      (ε : ∀ n, cell (Set.univ : Set X) n → ℤˣ)
      (cR : ∀ n, Module.Basis (Fin (N n)) ℝ
        ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).X n))
      (k : ℕ → ℕ)
      (hR : ∀ n, Module.Basis (Fin (k n)) ℝ
        ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).homology n))
      (hS : ∀ n, Module.Basis (Fin (k n)) ℝ
        (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
          (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)))
      (m : ℕ) (t₀ : F),
      f'.IsTorsion hp.1.toMultiplicative φ ε ord t₀ ∧
      (∀ n j, cR n j = (((ε n (ord n j) : ℤˣ) : ℤ) : ℝ) •
        RelCWComplex.cellClass ℝ (id : X → X) (Set.univ : Set X) n
          (p.comp (f'.lift n (ord n j)))) ∧
      (∀ n j, RelCWComplex.IsCellularRepresentative ℝ (id : X → X) n (hR n j) (hS n j)) ∧
      ω.IsPositive hS ∧
      (∀ n, N n ≠ 0 → n ∈ Finset.Iic m) ∧
      t = (SignType.sign (Torsion.signRefinedTorsion m _ cR hR) : F) * t₀ :=
  (iff_ofCovering hp φ e ω t).trans (OfCovering.iff_of_isFamilyOf hp φ ω hf' t)

end CoveringChange

section Choices

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]
  {E : Type u} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

omit [T2Space X] in
/-- A finite CW complex that carries an Euler structure has an even number of cells. -/
theorem even_sum_card_cell (e : EulerStructure X) {N : ℕ → ℕ}
    (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n) (m : ℕ) (hm : ∀ i, m < i → N i = 0) :
    Even (∑ i ∈ Finset.range (m + 1), N i) := by
  classical
  obtain ⟨ξ, -⟩ := e.exists_mk_eq
  have h := ξ.signedCellSum_one
  have : _root_.Finite (Σ n, cell (Set.univ : Set X) n) := RelCWComplex.finite_cells_of_finite
  let _ : Fintype (Σ n, cell (Set.univ : Set X) n) := Fintype.ofFinite _
  rw [signedCellSum_eq_finsum, finsum_eq_sum_of_fintype] at h
  let E : (Σ i : Fin (m + 1), Fin (N i)) ≃ Σ n, cell (Set.univ : Set X) n :=
    { toFun := fun x => ⟨x.1, ord x.1 x.2⟩
      invFun := fun c => ⟨⟨c.1, by
        by_contra hlt
        exact ((hm c.1 (by omega)) ▸ (ord c.1).symm c.2).elim0⟩, (ord c.1).symm c.2⟩
      left_inv := fun x => by simp
      right_inv := fun c => by simp }
  have hcard : Fintype.card (Σ n, cell (Set.univ : Set X) n) =
      ∑ i ∈ Finset.range (m + 1), N i := by
    rw [← Fintype.card_congr E, Fintype.card_sigma,
      ← Fin.sum_univ_eq_sum_range (fun i => N i) (m + 1)]
    simp
  rw [← hcard, ← ZMod.natCast_eq_zero_iff_even]
  have hneg : (-1 : ZMod 2) = 1 := by decide
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) h
  simpa [hneg] using h2

/-- **The torsion computed in a maximal abelian covering is well defined.** In a maximal
abelian covering of a finite CW complex, the torsion of an Euler structure and a homology
orientation has at most one value: it does not depend on the fundamental family of cells of the
Euler structure, on the order and the orientations of the cells, on the basis of the real
homology determining the homology orientation, or on the bound for the dimensions of the
cells. -/
theorem OfCovering.unique (hp : IsMaximalAbelianCovering p)
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t t' : F}
    (h : IsEulerTorsion.OfCovering p hp.1 φ e ω t)
    (h' : IsEulerTorsion.OfCovering p hp.1 φ e ω t') : t = t' := by
  obtain ⟨f, N, ord, ε, cR, k, hR, hS, m, t₀, hfam, htor, hcR, hrep, hω, hm, rfl⟩ := h
  obtain ⟨N', ord', ε', cR', k', hR', hS', m', t₀', htor', hcR', hrep', hω', hm', rfl⟩ :=
    (OfCovering.iff_of_isFamilyOf hp φ ω hfam t').1 h'
  obtain rfl : N' = N := funext fun n => Fin.equiv_iff_eq.1 ⟨(ord' n).trans (ord n).symm⟩
  obtain rfl : k' = k := funext fun n => by
    have h1 := Module.finrank_eq_card_basis (hR n)
    have h2 := Module.finrank_eq_card_basis (hR' n)
    rw [Fintype.card_fin] at h1 h2
    exact h2.symm.trans h1
  have hb : ∀ i, m < i → N' i = 0 := fun i hi => by
    by_contra hne
    have := Finset.mem_Iic.1 (hm i hne)
    omega
  have hb' : ∀ i, m' < i → N' i = 0 := fun i hi => by
    by_contra hne
    have := Finset.mem_Iic.1 (hm' i hne)
    omega
  have hk : ∀ i, m < i → k' i = 0 := fun i hi => Torsion.card_homology_eq_zero cR hR (hb i hi)
  have hpos : 0 < ∏ i ∈ Finset.range (m + 1), (hR i).det (hR' i) := by
    have hfin := finite_sigma_fin_of_bound m hk
    let _ : Fintype (Σ i, Fin (k' i)) := Fintype.ofFinite _
    have h1 := hω.iff_det_pos.1 hω'
    rw [DFinsupp.det_basis_basis hS hS' m hk] at h1
    rw [Finset.prod_congr rfl fun i _ => RelCWComplex.det_eq_det_of_isCellularRepresentative ℝ i
      (hR i) (hR' i) (hS i) (hS' i) (hrep i) (hrep' i)]
    exact h1
  exact (FundamentalFamily.IsTorsion.coe_sign_signRefinedTorsion_mul_eq htor htor'
    (fun n c => RelCWComplex.cellClass ℝ (id : X → X) (Set.univ : Set X) n (p.comp (f.lift n c)))
    cR cR' hcR hcR' hR hR' m m' hb hb' (even_sum_card_cell e ord m hb) hpos).symm

/-- **The torsion of an Euler structure is well defined.** The torsion `τ^φ(X, e, ω)` has at
most one value: it depends neither on the maximal abelian covering, nor on the fundamental
family of cells of the Euler structure, nor on the order and the orientations of the cells, nor
on the basis of the real homology determining the homology orientation. -/
theorem unique
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t t' : F}
    (h : IsEulerTorsion φ e ω t) (h' : IsEulerTorsion φ e ω t') : t = t' := by
  obtain ⟨E, _, _, p, hp, hc⟩ := h
  exact OfCovering.unique hp hc ((iff_ofCovering hp φ e ω t').1 h')

/-- **The torsion of an Euler structure exists and is unique** once the finite CW complex `X`
has a maximal abelian covering: for every ring homomorphism `φ : ℤ[H₁(X)] → F`, every Euler
structure `e` and every homology orientation `ω` of `X`, the torsion `τ^φ(X, e, ω)` has exactly
one value. -/
theorem existsUnique_of_isMaximalAbelianCovering (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) : ∃! t, IsEulerTorsion φ e ω t := by
  obtain ⟨t, ht⟩ := exists_of_isMaximalAbelianCovering hp φ e ω
  exact ⟨t, ht, fun t' ht' => unique ht' ht⟩

omit [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] in
/-- **The torsion of an Euler structure is well defined.** For a finite connected CW complex
`X`, every ring homomorphism `φ : ℤ[H₁(X)] → F` to a field, every Euler structure `e` and every
homology orientation `ω` of `X`, exactly one element of `F` is a value of the torsion
`τ^φ(X, e, ω)`: the complex has a maximal abelian covering, and the value does not depend on the
covering, the fundamental family of cells of `e`, the order and the orientations of the cells,
or the basis of the real homology determining `ω`. -/
theorem existsUnique [ConnectedSpace X]
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) : ∃! t, IsEulerTorsion φ e ω t := by
  obtain ⟨E, _, _, p, hp⟩ := Topology.CWComplex.exists_isMaximalAbelianCovering (X := X)
  exact existsUnique_of_isMaximalAbelianCovering hp φ e ω

end Choices

end Topology.CWComplex.IsEulerTorsion
