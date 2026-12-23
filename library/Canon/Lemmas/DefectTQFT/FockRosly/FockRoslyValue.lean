/-
The bracket induced by a quantisation of a graph algebra is the Fock–Rosly bracket.
-/
import Canon.FockRosly.Bracket
import Canon.Lemmas.DefectTQFT.FockRosly.ClassicalLimit
import Canon.Lemmas.DefectTQFT.FockRosly.CommutatorValue
import Canon.Lemmas.DefectTQFT.FockRosly.Lifts
import Canon.Lemmas.DefectTQFT.FockRosly.RMatrixValue
import Canon.Lemmas.Lie.StandardRMatrix

/-!
# The induced bracket on matrix entries

Let a deformation quantisation of `O(G^E)` be given on the completed graph algebra, in which the
entry `φ ⊗ v` of an edge reduces to the matrix coefficient of a classical limit.  The entries of
the lift of the defining representation then reduce to the matrix entries, the holonomies at a
point `g` move vectors and forms by the defining representation, and the first order of the
R-matrix gives the Fock–Rosly bracket of the standard r-matrix.

## Main results

* `DefectTQFT.FockRosly.value_of_isClassicalLimit`: the values are the coefficients of every
  classical limit.
* `DefectTQFT.FockRosly.exists_isFockRoslyBracket`: the induced bracket is the Fock–Rosly bracket.
-/

open PowerSeries CategoryTheory TensorProduct LinearAlgebraicGroup QuantumGroup
  QuantumGroup.HadicWeightRep Lie.SplitReductive Combinatorics

open scoped Matrix.Norms.L2Operator Topology

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace DefectTQFT.FockRosly

/-- A semilinear form on a free module is the constant coefficient of a form. -/
theorem exists_dual_constantCoeff {k M : Type*} [CommRing k] [AddCommGroup M] [Module k⟦X⟧ M]
    [Module.Free k⟦X⟧ M] (ψ : M →ₛₗ[(constantCoeff : k⟦X⟧ →+* k)] k) :
    ∃ φ : Module.Dual k⟦X⟧ M, ∀ w, constantCoeff (φ w) = ψ w := by
  let b := Module.Free.chooseBasis k⟦X⟧ M
  refine ⟨b.constr k⟦X⟧ fun i => C (ψ (b i)), fun w => ?_⟩
  conv_rhs => rw [← b.linearCombination_repr w]
  rw [Module.Basis.constr_apply, Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum]
  simp [Finsupp.sum, map_smulₛₗ]

/-- The dual form of twice a form is half the dual form. -/
theorem dualForm_two_smul {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
    [AddCommGroup V] [Module ℂ V] {H : LieSubalgebra ℂ g} {κ : LinearMap.BilinForm ℂ g}
    {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (S : IsDatum H κ ρ) (S₂ : IsDatum H ((2 : ℂ) • κ) ρ)
    (l m : Module.Dual ℂ H) :
    H.dualForm ((2 : ℂ) • κ) l m = (2 : ℂ)⁻¹ * H.dualForm κ l m := by
  have h : S₂.dualVec m = (2 : ℂ)⁻¹ • S.dualVec m := by
    refine S₂.bijective_restrict.1 (LinearMap.ext fun x => ?_)
    change ((2 : ℂ) • κ) (S₂.dualVec m : g) (x : g) =
      ((2 : ℂ) • κ) (((2 : ℂ)⁻¹ • S.dualVec m : H) : g) (x : g)
    rw [S₂.apply_dualVec]
    simp [S.apply_dualVec]
  rw [S₂.dualForm_eq, S.dualForm_eq, h, map_smul, smul_eq_mul]

variable {n V H : Type} [Fintype n] [DecidableEq n] [Finite V] [Finite H]
  {G T : Subgroup (GL n ℂ)} {ι : Type} [Fintype ι] [DecidableEq ι]
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
  {e f : ι → lieAlgebra G}
  [IsCartanForm ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α]
  [Fact (∀ i, α i ∈ characterLattice G T)]
  [BraidedCategory
    (HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α)]
  (Γ : CiliatedGraph V H) (S : Set H)
  (Q : DeformationQuantization ℂ (powerRegularFunctions G S) (completedAlgebra
    (Λ := characterLattice G T) (B := (lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) (α := α) Γ S))

/-- **The values are the coefficients of every classical limit**, if they are those of one. -/
theorem value_of_isClassicalLimit
    {D : IsDatum (lieSubalgebra G T) ((2 : ℂ) • κ) (definingHom G)} (C : Chevalley D α)
    (hCe : C.e = e) (hCf : C.f = f) (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T)
    {W : HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α}
    (hQ : ∃ (W₀ : Type) (_ : AddCommGroup W₀) (_ : Module ℂ W₀) (R : Representation ℂ G W₀)
      (π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W₀),
      W.IsClassicalLimit G T e f R π ∧
        ∀ (edge : S) (φ : Module.Dual ℂ⟦X⟧ W.M) (φ₀ : Module.Dual ℂ W₀) (v : W.M),
          (∀ w, φ₀ (π w) = constantCoeff (φ w)) → ∀ g : S → G,
            (Q.reduction (Γ.completedEntry S edge W φ v)).1 g = φ₀ (R (g edge) (π v)))
    {V₁ : Type} [AddCommGroup V₁] [Module ℂ V₁] {R₁ : Representation ℂ G V₁}
    {π₁ : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V₁} (h₁ : W.IsClassicalLimit G T e f R₁ π₁)
    (edge : S) (φ : Module.Dual ℂ⟦X⟧ W.M) (φ₁ : Module.Dual ℂ V₁) (v : W.M)
    (hφ : ∀ w, φ₁ (π₁ w) = constantCoeff (φ w)) (g : S → G) :
    (Q.reduction (Γ.completedEntry S edge W φ v)).1 g = φ₁ (R₁ (g edge) (π₁ v)) := by
  obtain ⟨W₀, _, _, R, π, hlim, hval⟩ := hQ
  subst hCe hCf
  have hπ := isReduction_of_isClassicalLimit hlim
  have hπ₁ := isReduction_of_isClassicalLimit h₁
  refine (IsReduction.exists_comp (U := W₀) hπ₁ π).elim fun f₀ hf₀ => ?_
  refine (IsReduction.exists_comp (U := ℂ) hπ (φ₁.comp π₁)).elim fun φ₀ hφ₀ => ?_
  have e₁ : φ₀ ∘ₗ f₀ = φ₁ := hπ₁.hom_ext fun w => by
    rw [LinearMap.comp_apply, hf₀, hφ₀, LinearMap.comp_apply]
  rw [hval edge φ φ₀ v (fun w => (hφ₀ w).trans (hφ w)) g, ← e₁, LinearMap.comp_apply,
    (classicalLimit_comp_eq C hG hconn hT h₁ hlim (CategoryStruct.id W) (f₀ := f₀) hf₀).1, hf₀]

/-- **The induced bracket is the Fock–Rosly bracket of the standard r-matrix.** -/
theorem exists_isFockRoslyBracket (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T)
    (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hα : (lieSubalgebra G T).IsRootBase α)
    (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f) (hS : Γ.IsOrientation S)
    (hβ : ∀ M N :
      HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α,
      IsRMatrixBraiding (β_ M N).hom)
    {P : PoissonAlgebra ℂ (powerRegularFunctions G S)} (hP : Q.InducesBracket P)
    (hQ : ∀ W : HadicWeightRep (characterLattice G T)
        ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α,
      ∃ (W₀ : Type) (_ : AddCommGroup W₀) (_ : Module ℂ W₀) (R : Representation ℂ G W₀)
        (π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W₀),
        W.IsClassicalLimit G T e f R π ∧
          ∀ (edge : S) (φ : Module.Dual ℂ⟦X⟧ W.M) (φ₀ : Module.Dual ℂ W₀) (v : W.M),
            (∀ w, φ₀ (π w) = constantCoeff (φ w)) → ∀ g : S → G,
              (Q.reduction (Γ.completedEntry S edge W φ v)).1 g = φ₀ (R (g edge) (π v))) :
    ∃ r, (lieSubalgebra G T).IsStandardRMatrix κ α r ∧ Γ.IsFockRoslyBracket G S r P := by
  classical
  have D := hT.isDatum hG hκ hsymm hinv
  have D₂ : IsDatum (lieSubalgebra G T) ((2 : ℂ) • κ) (definingHom G) :=
    hT.isDatum hG ⟨fun x h => hκ.1 x fun y => by simpa using h y,
        fun x h => hκ.2 x fun y => by simpa using h y⟩
      (hsymm.smul 2) fun x y z => by simp [hinv x y z]
  obtain ⟨Ch, hCe, hCf⟩ := exists_chevalley_of_isChevalleyGenerators D₂ hα hef
  obtain ⟨r, hr, hrf⟩ := exists_standardRMatrix D hα
  obtain ⟨Pd, hPd⟩ := hT.1.2.2
  have hwf := isWeightFamily_torusWeight hPd hT.1.1 Ch
  obtain ⟨W₁, π₁, h₁⟩ := exists_isClassicalLimit_definingRep Ch hG hconn hT
  rw [hCe, hCf] at h₁
  -- the reduced actions, with the defining one on `W₁`
  have hred : ∀ W, Nonempty (ReducedAction e f W) := fun W => by
    obtain ⟨W₀, _, _, R, π, hlim, -⟩ := hQ W
    obtain ⟨σ, -, hH, hE, hF⟩ := exists_lieHom_of_isClassicalLimit hG.1 hlim
    exact ⟨⟨W₀, π, hlim.2.1, hlim.2.2.1, σ, hH, hE, hF⟩⟩
  obtain ⟨r₁, hd₁, hops₁⟩ : ∃ r₁, IsDifferential G (definingRep G) r₁ ∧ _ := h₁.2.2.2.2
  rw [hd₁.eq_of_isClosed_zariski hG.1 isDifferential_definingRep] at hops₁
  let red₁ : ReducedAction e f W₁ :=
    ⟨n → ℂ, π₁, h₁.2.1, h₁.2.2.1, definingHom G, hops₁.1, hops₁.2.1, hops₁.2.2⟩
  let red : ∀ W, ReducedAction e f W := Function.update (fun W => (hred W).some) W₁ red₁
  have hred₁ : red W₁ = red₁ := Function.update_self ..
  have hgen' : LieSubalgebra.lieSpan ℂ (lieAlgebra G)
      ((lieSubalgebra G T : Set (lieAlgebra G)) ∪ (Set.range e ∪ Set.range f)) = ⊤ := by
    refine eq_top_iff.2 fun A _ => ?_
    obtain ⟨b, hb, y, rfl⟩ := Ch.exists_add_eq hwf A
    rw [hCe, hCf] at hb
    exact add_mem (LieSubalgebra.lieSpan_mono Set.subset_union_right hb)
      (LieSubalgebra.subset_lieSpan (Or.inl y.2))
  have hR : IsFirstOrderCrossing r (derivOf red) :=
    isFirstOrderCrossing D red hβ (dualForm_two_smul D D₂) hr
      (fun i => hrf i _ (mem_rootVectors.2 fun x => by
        rw [LinearMap.neg_apply, neg_smul]
        exact ((hef.2.1 i).2.2 x).2))
      (hCe ▸ positiveRootSpan_le_lieSpan Ch hwf)
  have hspan : ∀ x, ∃ p ∈ (lieSubalgebra G T).positiveRootSpan α,
      ∃ m ∈ (lieSubalgebra G T).positiveRootSpan (-α), ∃ h : lieSubalgebra G T,
        x = p + m + (h : lieAlgebra G) := fun x => by
    obtain ⟨y, hy, m, hm, rfl⟩ :=
      Submodule.mem_sup.1 (triangular_sup D hα ▸ Submodule.mem_top (x := x))
    obtain ⟨p, hp, h, hh, rfl⟩ := Submodule.mem_sup.1 hy
    exact ⟨p, hp, m, hm, ⟨h, hh⟩, add_right_comm p h m⟩
  have hn := linearIndependent_neg_family hα.2.2.1
  refine ⟨r, hr, hS, ⟨hr.isClassicalYangBaxter hκ hsymm hinv D.abelian hspan
      (fun x hx y hy => apply_positive_positive D hα.2.2.1 hx hy)
      (fun x hx y hy => apply_positive_positive D hn hx hy)
      (fun x hx h => (D.symm x h).trans (apply_torus_positive D hα.2.2.1 h.2 hx))
      (fun x hx h => (D.symm x h).trans (apply_torus_positive D hn h.2 hx)),
    hr.lie_add_comm hκ hinv⟩, fun a b i j k l g => ?_⟩
  -- lifts of the coordinates and of the basis vectors
  choose v hv using fun j : n => h₁.2.1 (Pi.single j 1)
  have hφ' : ∀ i : n, ∃ φ : Module.Dual ℂ⟦X⟧ W₁.M, ∀ w, constantCoeff (φ w) = π₁ w i := fun i =>
    exists_dual_constantCoeff ((LinearMap.proj i : (n → ℂ) →ₗ[ℂ] ℂ).comp π₁)
  choose φ hφ using hφ'
  have hval := value_of_isClassicalLimit Γ S Q Ch hCe hCf hG hconn hT (hQ W₁) h₁
  have hentry : ∀ (a : S) (i j : n),
      Q.reduction (Γ.completedEntry S a W₁ (φ i) (v j)) = entryFun G a i j := fun a i j =>
    Subtype.ext (funext fun g => by
      rw [hval a (φ i) (LinearMap.proj i) (v j) (fun w => (hφ i w).symm) g, hv]
      simp [entryFun, definingRep])
  let χ : powerRegularFunctions G S →ₐ[ℂ] ℂ :=
    (Pi.evalAlgHom ℂ (fun _ => ℂ) g).comp (powerRegularFunctions G S).val
  have hshift : ∀ (a : S) (j : n), ∃ v' : W₁.M,
      π₁ v' = definingRep G (g a) (π₁ (v j)) ∧ IsShift Γ S Q χ a (v j) v' := fun a j => by
    obtain ⟨v', hv'⟩ := h₁.2.1 (definingRep G (g a) (π₁ (v j)))
    refine ⟨v', hv', fun ψ => ?_⟩
    obtain ⟨ψ₀, hψ₀⟩ := red₁.exists_form ψ
    rw [← hψ₀ v']
    exact (congrArg ψ₀ hv').trans (hval a ψ ψ₀ (v j) hψ₀ g).symm
  have hcoshift : ∀ (a : S) (i : n), ∃ φ' : Module.Dual ℂ⟦X⟧ W₁.M,
      (∀ w, constantCoeff (φ' w) = definingRep G (g a) (π₁ w) i) ∧
        IsCoshift Γ S Q χ a (φ i) φ' := fun a i => by
    obtain ⟨φ', hφ'⟩ := exists_dual_constantCoeff
      (((LinearMap.proj i : (n → ℂ) →ₗ[ℂ] ℂ) ∘ₗ definingRep G (g a)).comp π₁)
    refine ⟨φ', hφ', fun w => (hφ' w).trans ?_⟩
    exact (hval a (φ i) (LinearMap.proj i) w (fun w => (hφ i w).symm) g).symm
  choose v' hv' hsh using hshift
  choose φ' hφ' hcsh using hcoshift
  have hend : ∀ (a : S) (i j : n) (b : Bool),
      endPart (derivOf red) W₁ (φ i) (φ' a i) (v j) (v' a j) b =
        CiliatedGraph.endField G b ((g a : GL n ℂ) : Matrix n n ℂ) i j := by
    intro a i j b
    refine LinearMap.ext fun x => ?_
    cases b
    · have e₀ : red₁.form (φ' a i) =
          (LinearMap.proj i : (n → ℂ) →ₗ[ℂ] ℂ) ∘ₗ definingRep G (g a) := by
        refine (isReduction_of_isClassicalLimit h₁).hom_ext fun w => ?_
        exact (red₁.form_proj (φ' a i) w).trans (hφ' a i w)
      simp only [endPart, derivOf, hred₁, ReducedAction.deriv_apply]
      change red₁.form (φ' a i) (definingHom G x (π₁ (v j))) = _
      rw [e₀, hv, definingHom_apply]
      simp [CiliatedGraph.endField, definingRep, Matrix.mul_apply]
      rfl
    · have e₀ : red₁.form (φ i) = (LinearMap.proj i : (n → ℂ) →ₗ[ℂ] ℂ) := by
        refine (isReduction_of_isClassicalLimit h₁).hom_ext fun w => ?_
        exact (red₁.form_proj (φ i) w).trans (hφ i w)
      simp only [endPart, derivOf, hred₁, LinearMap.neg_apply, ReducedAction.deriv_apply]
      change -red₁.form (φ i) (definingHom G x (π₁ (v' a j))) = _
      rw [e₀, hv', hv, definingHom_apply]
      simp [CiliatedGraph.endField, definingRep, Matrix.mul_apply]
      rfl
  have key := character_bracket_entry Γ S Q χ G hP hS hR (isDualDerivative red hgen') a b
    (hsh a j) (hcsh a i) (hsh b l) (hcsh b k)
  refine (congrArg₂ (fun x y => χ (P.bracket x y)) (hentry a i j) (hentry b k l)).symm.trans ?_
  refine key.trans ?_
  simp only [hend]

end DefectTQFT.FockRosly

end
