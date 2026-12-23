/-
The maximal abelian torsion times maximal minors of the first and the third differential.
-/
import Canon.EulerStructure.MaximalAbelianTorsion
import Canon.Lemmas.CWComplex.SemilocallySimplyConnected
import Canon.Lemmas.CWComplex.CoveringCokernelMinors
import Canon.Lemmas.EulerStructure.TorsionMatrix
import Canon.Lemmas.GroupRing.Basic
import Canon.Lemmas.GroupRing.FiltrationOfMinors
import Canon.Lemmas.Torsion.AppendSingleMinor
import Canon.Lemmas.Torsion.ThreeTermRing

/-!
# The maximal abelian torsion and the minors of the boundary matrices

Let `X` be a finite connected CW complex without cells of dimension above `3`, with an Euler
structure `e` and a homology orientation `ω`, and let `q ∈ Q(H₁(X))` be its maximal abelian
torsion.  In a maximal abelian covering, choose a fundamental family of cells of `e` and an
order of the cells; the differentials of the cellular chain complex of the covering then have
matrices `∂₁, ∂₂, ∂₃` over `ℤ[H₁(X)]`.  If the ideal of the maximal minors of `∂₁` (choices of
columns) and the ideal of the maximal minors of `∂₃` (choices of rows) each contain an element
that is invertible in `Q(H₁(X))`, then `q` times the product of a maximal minor of `∂₁` and a
maximal minor of `∂₃` lies in `ℤ[H₁(X)]`.

* `Topology.CWComplex.IsMaximalAbelianTorsion.exists_basis_forall_mul_mem_range`: the statement.
* `Topology.CWComplex.IsMaximalAbelianTorsion.mem_fractionFiltration_two`,
  `Topology.CWComplex.IsMaximalAbelianTorsion.mem_fractionFiltration_one`: if `H₁(X)` has an
  element of infinite order and the ideal of the maximal minors of `∂₃` contains the elements
  `g - 1` (respectively `1`), then `q` lies in the second (respectively first) term of the
  filtration of `Q(H₁(X))`; the ideal of the maximal minors of `∂₁` always contains the
  elements `g - 1`.
* `Topology.CWComplex.IsMaximalAbelianTorsion.existsUnique_of_connectedSpace`: the maximal
  abelian torsion of a finite connected CW complex exists and is unique.
-/

namespace Topology.CWComplex

universe u

open CategoryTheory AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

omit [T2Space X] in
/-- **The Euler characteristic of a complex with an Euler structure vanishes**: the alternating
sum of the numbers of cells of a finite CW complex that carries an Euler structure is zero. -/
theorem EulerStructure.sum_neg_one_pow_mul_card_cell (e : EulerStructure X) {N : ℕ → ℕ}
    (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n) (m : ℕ) (hm : ∀ i, m < i → N i = 0) :
    ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (N i : ℤ) = 0 := by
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
  rw [← Fintype.sum_equiv E (fun x => ((-1 : ℤ) ^ (x.1 : ℕ)) • (1 : ℤ)) _ (fun x => rfl),
    Fintype.sum_sigma] at h
  rw [← Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i * (N i : ℤ)) (m + 1), ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

section Core

variable {E : Type u} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

/-- **The maximal abelian torsion times minors of `∂₁` and `∂₃` is integral.**  Let `p : E → X`
be a maximal abelian covering of a finite connected CW complex without cells of dimension above
`3`, and `q ∈ Q(H₁(X))` the maximal abelian torsion of an Euler structure `e` and a homology
orientation `ω`.  There are a fundamental family `f` of cells, an order `ord` of the cells and
the bases `b n` of the cellular chain modules of `E` over `ℤ[H₁(X)]` made of the cells of `f`,
such that: if the ideal of the maximal minors of the matrix `∂₁` of the first differential
(choices of columns) and the ideal of the maximal minors of the matrix `∂₃` of the third
differential (choices of rows) each contain an element that is invertible in `Q(H₁(X))`, then
for every maximal minor `D₀` of `∂₁` and every maximal minor `D₂` of `∂₃` the product
`q · D₀ · D₂` lies in the image of `ℤ[H₁(X)]`. -/
theorem IsMaximalAbelianTorsion.exists_basis_forall_mul_mem_range [ConnectedSpace X]
    (hp : IsMaximalAbelianCovering p) (e : EulerStructure X) (ω : HomologyOrientation X)
    (q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))))
    (hq : IsMaximalAbelianTorsion e ω q)
    (hdim : ∀ n, 3 < n → IsEmpty (cell (Set.univ : Set X) n)) :
    ∃ (f : FundamentalFamily p) (N : ℕ → ℕ) (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n)
      (b : ∀ n, Module.Basis (Fin (N n))
        (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
        ((coveringCellularChainComplex hp.1.toMultiplicative).X n)),
      (∀ n j, haveI := hp.1.toMultiplicative.toContinuousConstSMul
        b n j = RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X)
        (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
        (fun g _ => hp.1.toMultiplicative.map_smul g) n (f.lift n (ord n j))) ∧
      ((∃ x ∈ Ideal.span (Set.range fun s : Fin (N 0) → Fin (N 1) =>
          ((Torsion.basisMatrix (coveringCellularChainComplex hp.1.toMultiplicative) b
            0).submatrix id s).det),
          IsUnit (algebraMap (MonoidAlgebra ℤ (Multiplicative
            (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
            (FractionRing (MonoidAlgebra ℤ (Multiplicative
              (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) x)) →
        (∃ y ∈ Ideal.span (Set.range fun s : Fin (N 3) → Fin (N 2) =>
          ((Torsion.basisMatrix (coveringCellularChainComplex hp.1.toMultiplicative) b
            2).submatrix s id).det),
          IsUnit (algebraMap (MonoidAlgebra ℤ (Multiplicative
            (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
            (FractionRing (MonoidAlgebra ℤ (Multiplicative
              (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) y)) →
        ∀ (s₁ : Fin (N 0) → Fin (N 1)) (s₃ : Fin (N 3) → Fin (N 2)),
          q * algebraMap (MonoidAlgebra ℤ (Multiplicative
              (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
              (FractionRing (MonoidAlgebra ℤ (Multiplicative
                (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
                  (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))))
              (((Torsion.basisMatrix (coveringCellularChainComplex hp.1.toMultiplicative) b
                  0).submatrix id s₁).det *
                ((Torsion.basisMatrix (coveringCellularChainComplex hp.1.toMultiplicative) b
                  2).submatrix s₃ id).det) ∈
            (algebraMap (MonoidAlgebra ℤ (Multiplicative
              (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
              (FractionRing (MonoidAlgebra ℤ (Multiplicative
                (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
                  (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))))).range) := by
  classical
  obtain ⟨f, N, ord, b, c, -, hb, hall⟩ := IsEulerTorsion.exists_basis_forall hp e ω
  refine ⟨f, N, ord, b, hb, fun hu₁ hu₃ s₁ s₃ => ?_⟩
  have hfg := homology_one_fg (X := X)
  have hbij := GroupRing.bijective_residues (Multiplicative
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
  set Λ := MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) with hΛ
  set M := fun i => Torsion.basisMatrix (coveringCellularChainComplex hp.1.toMultiplicative) b i
    with hMdef
  have hM : ∀ i, M i * M (i + 1) = 0 :=
    Torsion.basisMatrix_mul (coveringCellularChainComplex hp.1.toMultiplicative) b
  have hN : ∀ i, 3 < i → N i = 0 := fun i hi => by
    have := hdim i hi
    by_contra h0
    exact IsEmpty.false (ord i ⟨0, Nat.pos_of_ne_zero h0⟩)
  have hχ := e.sum_neg_one_pow_mul_card_cell ord 3 hN
  have hQ : Nontrivial (FractionRing Λ) := (IsFractionRing.injective Λ (FractionRing Λ)).nontrivial
  -- the numbers of cells
  obtain ⟨x, hx, hxu⟩ := hu₁
  obtain ⟨y, hy, hyu⟩ := hu₃
  have h01 : N 0 ≤ N 1 := by
    by_contra hlt
    have hbot : Ideal.span (Set.range fun s : Fin (N 0) → Fin (N 1) =>
        ((M 0).submatrix id s).det) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨s, rfl⟩
      refine Torsion.det_submatrix_id_eq_zero_of_not_injective _ s fun hinj => hlt ?_
      simpa using Fintype.card_le_of_injective s hinj
    rw [hbot, Ideal.mem_bot] at hx
    rw [hx, map_zero] at hxu
    exact not_isUnit_zero hxu
  have h32 : N 3 ≤ N 2 := by
    by_contra hlt
    have hbot : Ideal.span (Set.range fun s : Fin (N 3) → Fin (N 2) =>
        ((M 2).submatrix s id).det) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨s, rfl⟩
      refine Torsion.det_submatrix_eq_zero_of_not_injective _ s fun hinj => hlt ?_
      simpa using Fintype.card_le_of_injective s hinj
    rw [hbot, Ideal.mem_bot] at hy
    rw [hy, map_zero] at hyu
    exact not_isUnit_zero hyu
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h32
  have h₂ : N 3 + r = N 2 := hr.symm
  have h₁ : r + N 0 = N 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hχ
    rw [hr] at hχ
    push_cast at hχ
    omega
  -- the ideal of the minors of the third matrix lies in the ideal of the determinants `[∂₃, E_t]`
  have hminor : ∀ s : Fin (N 3) → Fin (N 2), ∃ (t : Fin r → Fin (N 2)) (a : Λ),
      ((M 2).submatrix s id).det =
        a * (Torsion.appendSingleMatrix h₂ (fun a i => M 2 i a) t).det := by
    intro s
    by_cases hs : Function.Injective s
    · obtain ⟨t, ε, h⟩ := Torsion.exists_det_submatrix_eq_mul_det_appendSingleMatrix h₂ (M 2) s hs
      exact ⟨t, _, h⟩
    · exact ⟨fun _ => s₃ ⟨0, by
        by_contra h0
        have : IsEmpty (Fin (N 3)) := ⟨fun i => h0 (Nat.pos_of_ne_zero fun h => by
          rw [h] at i; exact i.elim0)⟩
        exact hs (Function.injective_of_subsingleton s)⟩, 0, by
        rw [zero_mul, Torsion.det_submatrix_eq_zero_of_not_injective _ s hs]⟩
  have hy' : y ∈ Ideal.span (Set.range fun t : Fin r → Fin (N 2) =>
      (Torsion.appendSingleMatrix h₂ (fun a i => M 2 i a) t).det) := by
    refine (Ideal.span_le.2 ?_ : Ideal.span (Set.range fun s : Fin (N 3) → Fin (N 2) =>
      ((M 2).submatrix s id).det) ≤ _) hy
    rintro _ ⟨s, rfl⟩
    obtain ⟨t, a, h⟩ := hminor s
    show ((M 2).submatrix s id).det ∈ _
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)
  -- the classes of `q` in the residue fields
  have hres : ∀ z : FractionRing Λ, (∀ 𝔪 : MaximalSpectrum (FractionRing Λ),
      Ideal.Quotient.mk 𝔪.asIdeal z = 0) → z = 0 := fun z hz =>
    hbij.1 (funext fun 𝔪 => (hz 𝔪).trans (map_zero _).symm)
  have hcls : ∀ 𝔪 : MaximalSpectrum (FractionRing Λ),
      letI := Ideal.Quotient.field 𝔪.asIdeal
      Ideal.Quotient.mk 𝔪.asIdeal q =
        Ideal.Quotient.mk 𝔪.asIdeal (algebraMap Λ (FractionRing Λ) (c : Λ)) *
        Torsion.acyclicTorsion
          (Torsion.matrixComplex
            (fun i => (M i).map ((Ideal.Quotient.mk 𝔪.asIdeal).comp
              (algebraMap Λ (FractionRing Λ))))
            (Torsion.map_mul_map_eq_zero ((Ideal.Quotient.mk 𝔪.asIdeal).comp
              (algebraMap Λ (FractionRing Λ))) hM))
          (Torsion.matrixBasis _ _ fun _ => Equiv.refl _) := by
    intro 𝔪
    let _ : Field (FractionRing Λ ⧸ 𝔪.asIdeal) := Ideal.Quotient.field 𝔪.asIdeal
    have h1 := hall (FractionRing Λ ⧸ 𝔪.asIdeal)
      ((Ideal.Quotient.mk 𝔪.asIdeal).comp (algebraMap Λ (FractionRing Λ)))
    have h2 := IsEulerTorsion.unique (hq 𝔪) h1
    rw [h2, map_intCast, map_intCast]
  have key := Torsion.mul_algebraMap_det_mul_det_eq hres M hM hN h₁ h₂ q (c : Λ) hcls
    ⟨x, hx, hxu⟩ ⟨y, hy', hyu⟩ s₁
  obtain ⟨t, a, h⟩ := hminor s₃
  refine ⟨a * ((c : Λ) * (Torsion.appendSingleMatrix h₁ (fun a i => M 1 i (t a)) s₁).det), ?_⟩
  rw [map_mul, ← key t, h, map_mul, map_mul, map_mul]
  ring

end Core

section Filtration

variable {E : Type u} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

/-- **The maximal abelian torsion of a finite connected CW complex is well defined**: exactly
one element of `Q(H₁(X))` has as class in every residue field the torsion of the Euler
structure and the homology orientation for the projection of the group ring to that field. -/
theorem IsMaximalAbelianTorsion.existsUnique_of_connectedSpace [ConnectedSpace X]
    (e : EulerStructure X) (ω : HomologyOrientation X) :
    ∃! q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))),
      IsMaximalAbelianTorsion e ω q := by
  have hfg := homology_one_fg (X := X)
  have hbij := GroupRing.bijective_residues (Multiplicative
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
  have h : ∀ 𝔪 : MaximalSpectrum (FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))),
      letI := Ideal.Quotient.field 𝔪.asIdeal
      ∃! t, IsEulerTorsion ((Ideal.Quotient.mk 𝔪.asIdeal).comp
        (algebraMap (MonoidAlgebra ℤ (Multiplicative
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
          (FractionRing (MonoidAlgebra ℤ (Multiplicative
            (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))))) e ω t := fun 𝔪 =>
    letI := Ideal.Quotient.field 𝔪.asIdeal
    IsEulerTorsion.existsUnique _ e ω
  obtain ⟨q, hq⟩ := hbij.2 fun 𝔪 => (h 𝔪).choose
  have hq₀ : IsMaximalAbelianTorsion e ω q := fun 𝔪 => by
    have h1 : Ideal.Quotient.mk 𝔪.asIdeal q = (h 𝔪).choose := congrFun hq 𝔪
    rw [h1]
    exact (h 𝔪).choose_spec.1
  exact ⟨q, hq₀, fun q' hq' => hbij.1 (funext fun 𝔪 => (h 𝔪).unique (hq' 𝔪) (hq₀ 𝔪))⟩

/-- **The maximal abelian torsion in the second term of the filtration.**  Let `p : E → X` be a
maximal abelian covering of a finite connected CW complex without cells of dimension above `3`,
and suppose that `H₁(X)` has an element of infinite order.  If, for the bases of the cellular
chain complex of `E` given by any fundamental family and any order of the cells, the ideal of
the maximal minors of the matrix of `∂₃` contains `g - 1` for every `g ∈ H₁(X)`, then the
maximal abelian torsion `q` lies in `(ℤ[H₁(X)])₂`: the products `q (g - 1) (g' - 1)` are
integral. -/
theorem IsMaximalAbelianTorsion.mem_fractionFiltration_two [ConnectedSpace X]
    (hp : IsMaximalAbelianCovering p) (e : EulerStructure X) (ω : HomologyOrientation X)
    (q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))))
    (hq : IsMaximalAbelianTorsion e ω q)
    (hdim : ∀ n, 3 < n → IsEmpty (cell (Set.univ : Set X) n))
    {h₀ : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))} (hh₀ : ¬ IsOfFinOrder h₀)
    (htop : ∀ (f : FundamentalFamily p) (N : ℕ → ℕ)
      (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n)
      (b : ∀ n, Module.Basis (Fin (N n))
        (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
        ((coveringCellularChainComplex hp.1.toMultiplicative).X n)),
      (∀ n j, haveI := hp.1.toMultiplicative.toContinuousConstSMul
        b n j = RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X)
        (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
        (fun g _ => hp.1.toMultiplicative.map_smul g) n (f.lift n (ord n j))) →
      ∀ g : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)),
        MonoidAlgebra.of ℤ _ g - 1 ∈ Ideal.span (Set.range fun s : Fin (N 3) → Fin (N 2) =>
          ((Torsion.basisMatrix (coveringCellularChainComplex hp.1.toMultiplicative) b
            2).submatrix s id).det)) :
    q ∈ GroupRing.fractionFiltration (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) 2 := by
  classical
  obtain ⟨f, N, ord, b, hb, hmain⟩ := exists_basis_forall_mul_mem_range hp e ω q hq hdim
  have := hp.1.toMultiplicative.toContinuousConstSMul
  have := hp.2.1
  have h1 : ∀ g : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)),
      MonoidAlgebra.of ℤ _ g - 1 ∈ Ideal.span (Set.range fun s : Fin (N 0) → Fin (N 1) =>
        ((Torsion.basisMatrix (coveringCellularChainComplex hp.1.toMultiplicative) b
          0).submatrix id s).det) := fun g =>
    of_sub_one_mem_span_range_det_basisMatrix_zero hp.1.toMultiplicative b g
  have h3 := htop f N ord b hb
  exact GroupRing.mem_fractionFiltration_two_of_mul_mem_range _ _ q
    (hmain ⟨_, h1 h₀, GroupRing.isUnit_algebraMap_of_sub_one hh₀⟩
      ⟨_, h3 h₀, GroupRing.isUnit_algebraMap_of_sub_one hh₀⟩) h1 h3

/-- **The maximal abelian torsion in the first term of the filtration.**  Let `p : E → X` be a
maximal abelian covering of a finite connected CW complex without cells of dimension above `3`,
and suppose that `H₁(X)` has an element of infinite order.  If, for the bases of the cellular
chain complex of `E` given by any fundamental family and any order of the cells, the maximal
minors of the matrix of `∂₃` generate the unit ideal, then the maximal abelian torsion `q` lies
in `(ℤ[H₁(X)])₁`: the products `q (g - 1)` are integral. -/
theorem IsMaximalAbelianTorsion.mem_fractionFiltration_one [ConnectedSpace X]
    (hp : IsMaximalAbelianCovering p) (e : EulerStructure X) (ω : HomologyOrientation X)
    (q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))))
    (hq : IsMaximalAbelianTorsion e ω q)
    (hdim : ∀ n, 3 < n → IsEmpty (cell (Set.univ : Set X) n))
    {h₀ : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))} (hh₀ : ¬ IsOfFinOrder h₀)
    (htop : ∀ (f : FundamentalFamily p) (N : ℕ → ℕ)
      (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n)
      (b : ∀ n, Module.Basis (Fin (N n))
        (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
        ((coveringCellularChainComplex hp.1.toMultiplicative).X n)),
      (∀ n j, haveI := hp.1.toMultiplicative.toContinuousConstSMul
        b n j = RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X)
        (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
        (fun g _ => hp.1.toMultiplicative.map_smul g) n (f.lift n (ord n j))) →
      (1 : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) ∈
        Ideal.span (Set.range fun s : Fin (N 3) → Fin (N 2) =>
          ((Torsion.basisMatrix (coveringCellularChainComplex hp.1.toMultiplicative) b
            2).submatrix s id).det)) :
    q ∈ GroupRing.fractionFiltration (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) 1 := by
  classical
  obtain ⟨f, N, ord, b, hb, hmain⟩ := exists_basis_forall_mul_mem_range hp e ω q hq hdim
  have := hp.1.toMultiplicative.toContinuousConstSMul
  have := hp.2.1
  have h1 : ∀ g : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)),
      MonoidAlgebra.of ℤ _ g - 1 ∈ Ideal.span (Set.range fun s : Fin (N 0) → Fin (N 1) =>
        ((Torsion.basisMatrix (coveringCellularChainComplex hp.1.toMultiplicative) b
          0).submatrix id s).det) := fun g =>
    of_sub_one_mem_span_range_det_basisMatrix_zero hp.1.toMultiplicative b g
  have h3 := htop f N ord b hb
  exact GroupRing.mem_fractionFiltration_one_of_mul_mem_range _ _ q
    (hmain ⟨_, h1 h₀, GroupRing.isUnit_algebraMap_of_sub_one hh₀⟩
      ⟨1, h3, by rw [map_one]; exact isUnit_one⟩) h1 h3

end Filtration

end Topology.CWComplex
