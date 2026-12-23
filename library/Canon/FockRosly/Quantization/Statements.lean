/-
The graph algebra quantises the Fock–Rosly bracket.
-/
import Canon.FockRosly.ClassicalLimit
import Canon.FockRosly.GraphAlgebra
import Canon.Lie.StandardRMatrix
import Canon.LinearAlgebraicGroup.Torus
import Canon.RingTheory.Poisson.Quantization
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Graphical

/-!
# The graph algebra quantises the Fock–Rosly bracket

The h-adically completed graph algebra of a ciliated graph over the quantum group of a connected
reductive group is a deformation quantisation of the Fock–Rosly Poisson algebra `O(G^E)`.
-/

open PowerSeries CategoryTheory LinearAlgebraicGroup QuantumGroup Combinatorics TensorProduct

noncomputable section

/-- **The AGS graph algebra quantises the Fock–Rosly bracket.** Let `G` be a connected complex
reductive group, a Zariski closed subgroup of `GL n ℂ`, with maximal torus `T`, `κ` a
nondegenerate invariant symmetric form on its Lie algebra, `α` a system of simple roots with
Chevalley generators `e`, `f`, and `Γ` a ciliated graph with edges oriented by the set `S` of
their source half-edges. The quantum group has `q = exp ħ` for the form dual to `2 κ`, so that
its R-matrix is `1 + ħ r` modulo `ħ²` for the standard r-matrix `r` of `κ`; its representations
of type `G` are the weight representations with weights in `X*(T)`, braided by the R-matrix. Then
the bracket of `Γ` and `r` is a Poisson structure `P` on `O(G^E)`, and the completed graph
algebra is a quantisation of `P`: it is topologically free, its reduction modulo `ħ` is `O(G^E)`,
with the entry at `φ`, `v` of the holonomy of an edge going to the matrix coefficient of the
classical representation on that factor, and its commutators divided by `ħ` reduce to `P`.

Catalogue: qt-thm-w-the-ags-graph-algebra-quantises-the-fockrosly-br
First proved or stated (we believe): Alekseev (1993), Integrability in the Hamiltonian Chern–Simons theory [proposed, one-vertex graphs]; Alekseev, Grosse, Schomerus (1995), Combinatorial quantization of the Hamiltonian Chern–Simons theory I [proposed, general graphs]; Ben-Zvi, Brochier, Jordan (2018), Integrating quantum groups over surfaces [proof, one-vertex graphs]. -/
theorem graphAlgebra_quantizes_fockRosly {n ι V H : Type} [Fintype n] [DecidableEq n] [Fintype ι]
    [DecidableEq ι] [Finite V] [Finite H] (G T : Subgroup (GL n ℂ)) (hG : IsReductive G)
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
                          φ₀ (R (g edge) (π v)) :=
  sorry
