/-
Gluing of Milnor torsions.
-/
import Canon.Lemmas.CWComplex.MilnorInvariance
import Canon.Lemmas.Torsion.ConeTorsion

/-!
# Multiplicativity of the Milnor torsion

Let the singular chains of a maximal abelian covering of a finite CW complex `X` be, up to a map
bijective on homology, the quotient `S₃` of complexes `S₀ → S₁`, as for a cover of `X` by two
pieces: `S₁` the chains of the pieces, `S₀` those of their intersection.  Then for based free
complexes `P`, `Q` quasi-isomorphic to `S₀`, `S₁`, with `P` acyclic over `Q(ℤ[H])`, the Milnor
torsion of `X` is `± h τ(Q) / τ(P)`.
-/

universe u

open CategoryTheory AlgebraicTopology Topology.RelCWComplex ChainComplex

namespace Topology.CWComplex.IsMilnorTorsion

variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [Finite (Set.univ : Set X)]

/-- **The gluing formula for the Milnor torsion.** -/
theorem exists_eq_mul_div_of_shortExact
    {E : Type u} [TopologicalSpace E] [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] [ContinuousConstSMul (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) {τ} (h : IsMilnorTorsion (X := X) τ)
    {S₀ S₁ S₃ P Q : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) ℕ}
    (u : S₀ ⟶ S₁) (v : S₁ ⟶ S₃) (hu : ∀ n, Function.Injective (u.f n).hom)
    (hv : ∀ n, Function.Surjective (v.f n).hom)
    (hex : ∀ n, LinearMap.range (u.f n).hom = LinearMap.ker (v.f n).hom)
    {w : S₃ ⟶ equivariantSingularComplex ℤ E (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))}
    (hwi : InjectiveOnHomology w) (hws : SurjectiveOnHomology w)
    {g₀ : P ⟶ S₀} (hi₀ : InjectiveOnHomology g₀) (hs₀ : SurjectiveOnHomology g₀)
    {g₁ : Q ⟶ S₁} (hi₁ : InjectiveOnHomology g₁) (hs₁ : SurjectiveOnHomology g₁)
    {N N' : ℕ → ℕ} (c : ∀ n, Module.Basis (Fin (N' n)) (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) (P.X n))
    (b : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) (Q.X n))
    (m : ℕ) (hm : ∀ i, m < i → N i = 0) (hm' : ∀ i, m < i → N' i = 0)
    (hP : Torsion.acyclicTorsion (ExtendScalars.complex (milnorHom X) P)
      (fun n => ExtendScalars.basis (milnorHom X) (c n)) ≠ 0) :
    ∃ (ε : ℤˣ) (x : Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))),
      τ = ((ε : ℤ) : FractionRing _) * algebraMap _ _ (MonoidAlgebra.of ℤ _ x) *
        (Torsion.acyclicTorsion (ExtendScalars.complex (milnorHom X) Q)
            (fun n => ExtendScalars.basis (milnorHom X) (b n)) *
          (Torsion.acyclicTorsion (ExtendScalars.complex (milnorHom X) P)
            (fun n => ExtendScalars.basis (milnorHom X) (c n)))⁻¹) := by
  obtain ⟨f, hf, Φ, hΦi, hΦs⟩ :=
    Torsion.exists_coneMatrix_quasiIso c b u v hu hv hex hi₀ hs₀ hi₁ hs₁
  have hmc : ∀ i, m + 1 < i → N i + Torsion.shiftRank N' i = 0 := by
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      have h1 := hm (i + 1) (by omega)
      have h2 := hm' i (by omega)
      show N (i + 1) + N' i = 0
      omega
  obtain ⟨ε, x, hx⟩ := exists_eq_mul_of_quasiIso hp h (hΦi.comp hwi) (hΦs.comp hws)
    (Torsion.coordBasis _ _) (m + 1) hmc
  obtain ⟨ν, hν⟩ := Torsion.exists_acyclicTorsion_extendScalars_cone_eq (milnorHom X) c b f hf m
    hm hm' hP
  refine ⟨ε * (-1) ^ ν, x, hx.trans ((congrArg (_ * ·) hν).trans ?_)⟩
  push_cast
  ring

end Topology.CWComplex.IsMilnorTorsion
