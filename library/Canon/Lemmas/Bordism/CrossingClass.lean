/-
The cohomology class of the crossings with a closed curve on a closed oriented surface.
-/
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.SurfaceHomologyPairing
import Canon.Lemmas.Goldman.Product.Duality
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# The crossings with a closed curve

Let `α` and `β` be closed curves on a connected closed oriented surface that cross transversally,
`β` being immersed.  The signed number of crossings of `α` with `β` is the value on `α` of a first
cohomology class `u`, and the cup products with `u` are the values on `β`.

## Main results

* `BordismB.ClosedOrientedManifold.exists_crossingClass_of_connected`: the class `u`.
-/

open AlgebraicTopology CategoryTheory Goldman Set MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold

variable {M : ClosedOrientedManifold 2}
  {κ : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 1)}

/-- The cup product of the classes of two homomorphisms `h` and `k` of the fundamental group to the
integers is the sum, over the triangles of a fundamental cycle, of the value of `h` on the first
edge times that of `k` on the second edge. -/
theorem IsCupPairing.apply_equivHom_symm [PathConnectedSpace M.carrier]
    (hκ : M.IsCupPairing (p := 1) (q := 1) ℤ κ) {x : M.carrier} {z : singularChain M.carrier 2}
    (hz : Manifold.IsFundamentalCycle M.orientation z) (q : ∀ y, Path x y)
    (h k : Additive (FundamentalGroup M.carrier x) →+ ℤ) :
    κ ((singularCohomologyOneEquivHom ℤ M.carrier ℤ x).symm h)
        ((singularCohomologyOneEquivHom ℤ M.carrier ℤ x).symm k) =
      Finsupp.linearCombination ℤ (fun τ => h (Additive.ofMul (edgePair q τ).1.unop) *
        k (Additive.ofMul (edgePair q τ).2.unop)) z := by
  have hcoc : ∀ l : Additive (FundamentalGroup M.carrier x) →+ ℤ,
      (fun σ => l (Additive.ofMul (edgeLoop q σ).unop)) ∈ singularCocyclesB ℤ M.carrier ℤ 1 :=
    fun l => by
      rw [singularCocycles_one_eq, SingularCochain.mem_oneCocyclesSubmodule,
        SingularCochain.mem_oneCocycles]
      intro τ
      simp only [edgeLoop_triangle, unop_mul, ofMul_mul, map_add]
      abel
  have hclass : ∀ l : Additive (FundamentalGroup M.carrier x) →+ ℤ,
      (singularCohomologyOneEquivHom ℤ M.carrier ℤ x).symm l =
        Submodule.Quotient.mk ⟨_, hcoc l⟩ := fun l => by
    refine (LinearEquiv.symm_apply_eq _).2 (AddMonoidHom.ext fun a => ?_)
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a.toMul)
    have ha : a = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) := by
      rw [hp]
      rfl
    rw [ha, singularCohomologyOneEquivHom_mk]
    exact (apply_edgeLoop_ofPath q l p).symm
  rw [hclass, hclass]
  refine (IsCupPairing.apply_mk_mk (k := 1) (M := M) hκ hz _ _).trans ?_
  refine LinearMap.congr_fun (congrArg (Finsupp.linearCombination ℤ) (funext fun τ => ?_)) z
  have hf : frontFace 1 2 = SimplexCategory.δ (n := 1) 2 := simplexHom_ext_val _ _ fun i => by
    rw [frontFace_val, simplexδ_val_of_lt _ _ (by have := i.isLt; simp; omega)]
    have := i.isLt
    omega
  have hb : backFace 1 2 = SimplexCategory.δ (n := 1) 0 := simplexHom_ext_val _ _ fun i => by
    rw [backFace_val, simplexδ_val_of_le _ _ (by simp)]
    have := i.isLt
    omega
  rw [cochainCup_apply, LinearMap.mul_apply']
  change h (Additive.ofMul (edgeLoop q ((TopCat.toSSet.obj (TopCat.of M.carrier)).map
    (frontFace 1 2).op τ)).unop) * k (Additive.ofMul (edgeLoop q
      ((TopCat.toSSet.obj (TopCat.of M.carrier)).map (backFace 1 2).op τ)).unop) = _
  rw [hf, hb]
  rfl

/-- **The crossing class of a closed curve.**  Let `α` and `β` be smooth closed curves on a
connected closed oriented surface which cross each other transversally, `β` being immersed.  There
is a first cohomology class `u` whose cup product with a class `v` is the value of `v` on `β`, and
whose value on `α` is the signed number of crossings of `α` with `β`. -/
theorem exists_crossingClass_of_connected [PathConnectedSpace M.carrier]
    (hκ : M.IsCupPairing (p := 1) (q := 1) ℤ κ) {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, M.carrier⟯}
    (hβ : ∀ t, circleVelocity β t ≠ 0)
    (h : ∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t]) :
    ∃ u, (∀ v, κ u v = singularCohomologyB.evalLoop ℤ ℤ (loopFrom β 1) v) ∧
      singularCohomologyB.evalLoop ℤ ℤ (loopFrom α 1) u =
        ∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2},
          intersectionSign M.orientation α β st.1.1 st.1.2 := by
  have e : Path (β 1) (α 1) := PathConnectedSpace.somePath _ _
  let a : Path.Homotopic.Quotient (α 1) (α 1) := Path.Homotopic.Quotient.mk (loopFrom α 1)
  let b : FundamentalGroup M.carrier (α 1) := FundamentalGroup.fundamentalGroupMulEquivOfPath e
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopFrom β 1)))
  have ha : freeClassOf a = curveClass α := freeClassOf_loopFrom α 1
  have hb : freeClassOf (loopClassOf (op b)) = curveClass β := by
    have h := freeClassOf_conj (Path.Homotopic.Quotient.mk e.symm)
      (Path.Homotopic.Quotient.mk (loopFrom β 1))
    refine Eq.trans (congrArg freeClassOf ?_) (h.trans (freeClassOf_loopFrom β 1))
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
    rfl
  obtain ⟨w, hw, hdual, hval⟩ := exists_crossingCocycle
    (ρ := Representation.trivial ℤ (FundamentalGroup M.carrier (α 1))ᵐᵒᵖ ℤ) (B := LinearMap.mul ℤ ℤ)
    M.orientation (fun _ _ _ => rfl) (E := fun _ => (1 : ℤ)) (fun _ _ => rfl) (op b)
  have : IsManifold (𝓡 2) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  let l : Additive (FundamentalGroup M.carrier (α 1)) →+ ℤ :=
    AddMonoidHom.mk' (fun g => w (op g.toMul)) fun g g' => by
      show w (op (g.toMul * g'.toMul)) = _
      rw [op_mul, hw]
      exact add_comm _ _
  refine ⟨(singularCohomologyOneEquivHom ℤ M.carrier ℤ (α 1)).symm l, fun v => ?_, ?_⟩
  · obtain ⟨μ⟩ := FundamentalCycle.nonempty M
    let q : ∀ y, Path (α 1) y := fun y => PathConnectedSpace.somePath _ _
    let k := singularCohomologyOneEquivHom ℤ M.carrier ℤ (α 1) v
    have h1 := hdual (Finsupp.mapDomain (edgePair q) μ.chain)
      ⟨μ.chain, q, μ.isFundamentalCycle, by
        show Finsupp.mapDomain (edgePair q) μ.chain - Finsupp.mapDomain (edgePair q) μ.chain ∈ _
        rw [sub_self]
        exact Submodule.zero_mem _⟩
      (fun g => k (Additive.ofMul g.unop)) fun g g' => by
        rw [unop_mul, ofMul_mul, map_add]
        exact add_comm _ _
    rw [Finsupp.linearCombination_mapDomain] at h1
    have h2 := hκ.apply_equivHom_symm μ.isFundamentalCycle q l k
    rw [LinearEquiv.symm_apply_apply] at h2
    rw [singularCohomologyB.evalLoop_eq_equivHom (α 1) v (loopFrom β 1) e]
    exact h2.trans (h1.trans (one_mul _))
  · have h1 := hval (op (FundamentalGroup.fromPath a)) 1 rfl
      (Finsupp.linearCombination ℤ fun _ => (1 : ℤ)).toAddMonoidHom fun δ _ =>
        Finsupp.linearCombination_single ℤ _ _
    have ha' : freeClassOf (loopClassOf (op (FundamentalGroup.fromPath a))) = curveClass α := ha
    rw [hb, ha', ← loopBracket_eq_classPairing M.orientation hβ h] at h1
    have : Finite {st : Circle × Circle // α st.1 = β st.2} :=
      (finite_crossingPairs M.orientation hβ h).to_subtype
    rw [loopBracket, AddMonoidHom.map_finsum _ (Set.toFinite _)] at h1
    have h2 : singularCohomologyB.evalLoop ℤ ℤ (loopFrom α 1)
        ((singularCohomologyOneEquivHom ℤ M.carrier ℤ (α 1)).symm l) = w (op (.fromPath a)) := by
      obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq
        ((singularCohomologyOneEquivHom ℤ M.carrier ℤ (α 1)).symm l)
      rw [← hφ, singularCohomologyB.evalLoop_mk, ← singularCohomologyOneEquivHom_mk, hφ,
        LinearEquiv.apply_symm_apply]
      rfl
    rw [h2]
    refine ((h1.trans (mul_one _)).symm.trans (finsum_congr fun st => ?_))
    exact (Finsupp.linearCombination_single ℤ _ _).trans (mul_one _)

end BordismB.ClosedOrientedManifold
