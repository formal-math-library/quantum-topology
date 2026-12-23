/-
The proof that the graph algebra quantises the Fock–Rosly bracket.
-/
import Canon.FockRosly.Quantization.Statements
import Canon.FockRosly.Quantization.Proofs.CartanForm
import Canon.Lemmas.DefectTQFT.FockRosly.Assembly
import Canon.Lemmas.DefectTQFT.FockRosly.FockRoslyValue
import Canon.Lemmas.DefectTQFT.FockRosly.EntryFunctions

/-!
# The graph algebra quantises the Fock–Rosly bracket

The coend of matrix entries evaluates, through classical limits, onto the regular functions on the
group, so the graph algebra acts freely through a system of legs and reduces to the functions on
connections; the bracket induced by its commutators is the Fock–Rosly bracket of the standard
r-matrix.

## Main results

* `DefectTQFT.FockRosly.exists_fockRosly_quantization`: the theorem for a given braiding and given
  Chevalley generators.
* `graphAlgebra_quantizes_fockRosly_proved`: the theorem.
-/

open PowerSeries CategoryTheory LinearAlgebraicGroup QuantumGroup Combinatorics TensorProduct
  DefectTQFT.FockRosly Lie.SplitReductive

noncomputable section

namespace DefectTQFT.FockRosly

variable {n ι V H : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Finite V]
  [Finite H] {G T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} {e f : ι → lieAlgebra G}
  [IsCartanForm ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α]
  [Fact (∀ i, α i ∈ characterLattice G T)]
  [BraidedCategory
    (HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α)]

/-- **The graph algebra quantises the Fock–Rosly bracket**, for a given braiding by the R-matrix and
given Chevalley generators of the datum. -/
theorem exists_fockRosly_quantization
    {D : IsDatum (lieSubalgebra G T) ((2 : ℂ) • κ) (definingHom G)} (C : Chevalley D α)
    (hCe : C.e = e) (hCf : C.f = f) (hG : IsReductive G)
    (hconn : @IsConnected (GL n ℂ) (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hT : IsMaximalTorus G T) (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm)
    (hinv : κ.lieInvariant (lieAlgebra G)) (hα : (lieSubalgebra G T).IsRootBase α)
    (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f)
    (hβ : ∀ M N :
        HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α,
      HadicWeightRep.IsRMatrixBraiding (β_ M N).hom)
    (Γ : CiliatedGraph V H) (S : Set H) (hS : Γ.IsOrientation S) :
    ∃ Q : DeformationQuantization ℂ (powerRegularFunctions G S)
        (Hadic.completion ℂ (Γ.GraphAlgebra hS hβ)),
      ∃ r, (lieSubalgebra G T).IsStandardRMatrix κ α r ∧
        ∃ P : PoissonAlgebra ℂ (powerRegularFunctions G S),
          Γ.IsFockRoslyBracket G S r P ∧ ∃ hQ : Q.InducesBracket P,
        ∀ W : HadicWeightRep (characterLattice G T)
            ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α,
          ∃ (W₀ : Type) (_ : AddCommGroup W₀) (_ : Module ℂ W₀) (R : Representation ℂ G W₀)
            (π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W₀),
            W.IsClassicalLimit G T e f R π ∧
              ∀ (edge : S) (φ : Module.Dual ℂ⟦X⟧ W.M) (φ₀ : Module.Dual ℂ W₀) (v : W.M),
                (∀ w, φ₀ (π w) = constantCoeff (φ w)) → ∀ g : S → G,
                  ((PoissonAlgebra.Quantization.mk Q hQ).reduction
                      (Γ.completedEntry S edge W φ v)).1 g =
                    φ₀ (R (g edge) (π v)) := by
  subst hCe hCf
  let _ : Fintype S := Fintype.ofFinite S
  refine (exists_isEntryFun C hG hconn hT le_rfl).elim fun ev hev => ?_
  have hev' : IsEvaluation ev :=
    ⟨IsEntryFun.tensor C hG hconn hT le_rfl hev, funext fun g => by
      rw [hev.trivial (isGroupData_chevalley C hG hconn hT)]
      exact map_one _⟩
  have := free_entryCoend (Λ := characterLattice G T)
    (B := (lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) (α := α)
  let b := Module.Free.chooseBasis ℂ⟦X⟧
    (EntryCoend (characterLattice G T) ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α)
  have : Nontrivial
      (EntryCoend (characterLattice G T) ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α) :=
    nontrivial_of_ne _ 0 fun h => zero_ne_one
      ((congrFun (map_zero ev) 1).symm.trans
        ((congrFun (congrArg ev h) 1).symm.trans (congrFun hev'.map_trivial 1)))
  have := b.index_nonempty
  refine (exists_quantization Γ S hS hβ hev'
    (IsEntryFun.apply_mul C hG hconn hT le_rfl hev) b
    (IsEntryFun.linearIndependent_prodFun_basis C hG hconn hT le_rfl hev b)
    (IsEntryFun.span_prodFun_basis C hG hconn hT hev b)).elim fun P h => h.elim fun Q hQ => ?_
  have hval : ∀ W : HadicWeightRep (characterLattice G T)
      ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α,
      ∃ (W₀ : Type) (_ : AddCommGroup W₀) (_ : Module ℂ W₀) (R : Representation ℂ G W₀)
        (π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W₀),
        W.IsClassicalLimit G T C.e C.f R π ∧
          ∀ (edge : S) (φ : Module.Dual ℂ⟦X⟧ W.M) (φ₀ : Module.Dual ℂ W₀) (v : W.M),
            (∀ w, φ₀ (π w) = constantCoeff (φ w)) → ∀ g : S → G,
              (Q.reduction (Γ.completedEntry S edge W φ v)).1 g = φ₀ (R (g edge) (π v)) :=
                fun W => by
    refine (exists_classicalLimit (C := C) hG hconn hT le_rfl W).elim fun W₀ h =>
      h.elim fun i₁ h => h.elim fun i₂ h => h.elim fun R h => h.elim fun π h => ?_
    exact ⟨W₀, i₁, i₂, R, π, h, fun edge φ φ₀ v hφ g =>
      (hQ edge W φ v g).trans (hev W W₀ R π h φ φ₀ hφ v (g edge))⟩
  refine (exists_isFockRoslyBracket Γ S Q.toDeformationQuantization hG hconn hT hκ hsymm hinv hα hef
    hS hβ Q.inducesBracket hval).elim fun r hr => ?_
  exact ⟨Q.toDeformationQuantization, r, hr.1, P, hr.2, Q.inducesBracket, hval⟩

end DefectTQFT.FockRosly

-- the instances of the statement
attribute [local instance 1] LinearAlgebraicGroup.finite_lieAlgebra

/-- **The AGS graph algebra quantises the Fock–Rosly bracket**: proof of
`graphAlgebra_quantizes_fockRosly`.

Route: `DefectTQFT.FockRosly.isCartanForm_dualForm` makes the dual form a Cartan form,
`rMatrixBraided` braids its weight representations by the R-matrix,
`exists_chevalley_of_isChevalleyGenerators` carries the given generators to the datum, and
`exists_fockRosly_quantization` assembles the two parts of the published proof. For the first half
of its Theorem 7.5, that the deformation is flat, the coend of matrix entries is free
(`free_entryCoend`, `exists_isEntryFun`), so the completed graph algebra is a quantisation
(`DefectTQFT.FockRosly.exists_quantization`). In place of the second half, the bracket of an edge
with itself, of its Theorem 7.4, the bivector of a graph with one vertex, and of its comparison with
the first order of the braidings of two handles, `exists_isFockRoslyBracket` reads the bracket off
the first order of the commutators, for every ciliated graph at once. Departure: flatness is proved
here and not quoted. -/
theorem graphAlgebra_quantizes_fockRosly_proved {n ι V H : Type} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] [Finite V] [Finite H] (G T : Subgroup (GL n ℂ)) (hG : IsReductive G)
    (hconn : @IsConnected (GL n ℂ) (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hT : IsMaximalTorus G T) (κ : LinearMap.BilinForm ℂ (lieAlgebra G)) (hκ : κ.IsLieMetric)
    (α : ι → Module.Dual ℂ (lieSubalgebra G T)) (hα : (lieSubalgebra G T).IsRootBase α)
    (e f : ι → lieAlgebra G) (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f)
    (Γ : CiliatedGraph V H) (S : Set H) (hS : Γ.IsOrientation S) :
    ∃ (_ : IsCartanForm ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α)
      (_ : Fact (∀ i, α i ∈ characterLattice G T))
      (_ : ∀ M N :
          HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α,
        HadicWeightRep.IsRMatrixBraiding ((FurtherNotions.rMatrixBraided _ _ _).braiding M N).hom),
      ∃ Q : DeformationQuantization ℂ (powerRegularFunctions G S)
          (Hadic.completion ℂ (FurtherNotions.graphAlgebra Γ hS (characterLattice G T)
            ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α)),
        ∃ r, (lieSubalgebra G T).IsStandardRMatrix κ α r ∧
          ∃ P : PoissonAlgebra ℂ (powerRegularFunctions G S),
            Γ.IsFockRoslyBracket G S r P ∧ ∃ hQ : Q.InducesBracket P,
          ∀ W : HadicWeightRep (characterLattice G T)
              ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α,
            ∃ (W₀ : Type) (_ : AddCommGroup W₀) (_ : Module ℂ W₀) (R : Representation ℂ G W₀)
              (π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W₀),
              W.IsClassicalLimit G T e f R π ∧
                ∀ (edge : S) (φ : Module.Dual ℂ⟦X⟧ W.M) (φ₀ : Module.Dual ℂ W₀) (v : W.M),
                  (∀ w, φ₀ (π w) = constantCoeff (φ w)) →
                    ∃ u : Hadic.completion ℂ (FurtherNotions.graphAlgebra Γ hS (characterLattice G T)
                        ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α),
                      (∀ m, u.1 m = Ideal.Quotient.mk _ (Γ.holonomyEntry hS edge W φ v)) ∧
                        ∀ g : S → G, ((PoissonAlgebra.Quantization.mk Q hQ).reduction u).1 g =
                          φ₀ (R (g edge) (π v)) := by
  have D : IsDatum (lieSubalgebra G T) ((2 : ℂ) • κ) (definingHom G) :=
    hT.isDatum hG (nondegenerate_two_smul hκ.nondegenerate) (hκ.isSymm.smul (2 : ℂ))
      (lieInvariant_two_smul hκ.lieInvariant)
  have hB := isCartanForm_dualForm D hα
  have hΛ : Fact (∀ i, α i ∈ characterLattice G T) :=
    ⟨root_mem_characterLattice_of_isRootBase hT D hα⟩
  let _ := FurtherNotions.rMatrixBraided (characterLattice G T)
    ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α
  refine (exists_chevalley_of_isChevalleyGenerators D hα hef).elim fun C hC => ?_
  refine (exists_fockRosly_quantization C hC.1 hC.2 hG hconn hT hκ.nondegenerate hκ.isSymm
    hκ.lieInvariant hα hef (FurtherNotions.isRMatrixBraiding_braiding _ _ _) Γ S hS).elim fun Q h =>
      h.elim fun r h => ?_
  refine ⟨hB, hΛ, FurtherNotions.isRMatrixBraiding_braiding _ _ _, Q, r, h.1,
    h.2.elim fun P h => ⟨P, h.1, h.2.elim fun hQ h => ⟨hQ, fun W => ?_⟩⟩⟩
  refine (h W).elim fun W₀ h => h.elim fun i₁ h => h.elim fun i₂ h => h.elim fun R h =>
    h.elim fun π h => ?_
  exact ⟨W₀, i₁, i₂, R, π, h.1, fun edge φ φ₀ v hφ =>
    ⟨Γ.completedEntry S edge W φ v, fun _ => rfl, h.2 edge φ φ₀ v hφ⟩⟩
