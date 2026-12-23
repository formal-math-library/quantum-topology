/-
Stable cocycles of loops.
-/
import Canon.Lemmas.ComplementaryLemmas.StableCocycle.Basic
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Stable

/-!
# Stable cocycles of loops

A stable cocycle of a symmetric spectrum gives one of its spectrum of loops, by integration along
the loops. So the spectrum that represents stable cocycles is a retract of its spectrum of loops.

## Main definitions

* `ComplementaryLemmas.StableCocycle.loopCocycle`
* `ComplementaryLemmas.StableCocycle.retraction`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.SymmetricSpectrum ComplementaryLemmas.SymmetricSmash

noncomputable section

namespace ComplementaryLemmas.StableCocycle

variable {V : Type u} [AddCommGroup V] {A : SSet.SymmetricSpectrum.{u}}

variable (A) in
/-- The evaluation of loops. -/
def evalLoop (n : ℕ) : (loopSpectrum A).X n ⊗ Δ[1] ⟶ A.X (n + 1) where
  app k := TypeCat.ofHom fun x => coval x.1 (𝟙 k) x.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => (map_coval x.1 θ x.2).symm

/-- The integral of a negative. -/
theorem prismCochain_neg {X : SSet.{u}} {n : ℕ} (ω : (X ⊗ Δ[1] : SSet.{u}) _⦋n + 1⦌ → V) :
    prismCochain (-ω) = -prismCochain ω :=
  funext fun _ => (Finset.sum_congr rfl fun _ _ => smul_neg _ _).trans (Finset.sum_neg_distrib _)

/-- Cocycles of a level are integrated along a map that is compatible with the base points and the
permutations and takes the boundary to the base point. -/
theorem prismCochain_mem {B : SSet.SymmetricSpectrum.{u}} {n : ℕ} {b : (A.X (n + 1)) _⦋n + 1⦌ → V}
    (hb : b ∈ levelCocycles V A (n + 1)) (g : B.X n ⊗ Δ[1] ⟶ A.X (n + 1))
    (hpt : ∀ k t, g.app k (pt B n k, t) = pt A (n + 1) k)
    (hmv : ∀ k (γ : Equiv.Perm (Fin n)) x t, g.app k (mv γ x, t) = mv (up γ) (g.app k (x, t)))
    (hg : ∀ k x i, g.app k (x, vertex i k) = pt A (n + 1) k) :
    prismCochain (pullCochain g b) ∈ levelCocycles V B n := by
  refine ⟨Finset.sum_eq_zero fun k _ => ?_, ?_, fun γ x => ?_⟩
  · have h : g.app _ (prismSimplex k (pt B n _)) = pt A (n + 1) _ :=
      (congrArg (fun z => g.app _ (z, stdSimplex.objMk₁ k.succ.castSucc)) (map_pt _)).trans
        (hpt _ _)
    rw [pullCochain_apply, h, hb.1, smul_zero]
  · rw [coboundary_prismCochain, coboundary_pullCochain, hb.2.1, pullCochain_zero,
      prismCochain_zero, sub_zero]
    exact funext fun x => sub_eq_zero.2 (congrArg b ((hg _ x 1).trans (hg _ x 0).symm))
  · refine (Finset.sum_congr rfl fun k _ => ?_).trans Finset.smul_sum.symm
    have h : g.app _ (prismSimplex k (mv γ x)) = mv (up γ) (g.app _ (prismSimplex k x)) :=
      (congrArg (fun z => g.app _ (z, stdSimplex.objMk₁ k.succ.castSucc)) (map_mv γ _ x)).trans
        (hmv _ γ _ _)
    rw [pullCochain_apply, h, hb.2.2, sign_up, smul_comm]
    rfl

/-- The stable cocycle of loops. -/
def loopCocycle (c : cocycles V A) : cocycles V (loopSpectrum A) where
  val n := prismCochain (pullCochain (evalLoop A n) (c.1 (n + 1)))
  property := by
    refine ⟨fun n => prismCochain_mem (c.2.1 (n + 1)) _ (fun _ _ => rfl)
      (fun k γ φ t => coval_mv φ γ (𝟙 k) t)
      (fun k φ i => coval_zero φ (𝟙 k) (vertex_mem_boundary i k)), fun n => ?_⟩
    have h : pullCochain ((loopSpectrum A).σ n ▷ Δ[1] ≫ evalLoop A (n + 1)) (c.1 (n + 2)) =
        -(pullCochain (evalLoop A n ▷ Δ[1] ≫ A.σ (n + 1)) (c.1 (n + 2)) ∘ flip) := by
      funext p
      change c.1 (n + 2) (coval (q := 1) (n := n + 1) (st p.1.1 p.1.2) (𝟙 _) p.2) =
        -c.1 (n + 2) (st (coval (q := 1) p.1.1 (𝟙 _) p.2) p.1.2)
      rw [coval_st, (c.2.1 (n + 2)).2.2, turn_one, sign_swp, Units.neg_smul, one_smul]
    change prismCochain (pullCochain ((loopSpectrum A).σ n) (prismCochain (pullCochain
      (evalLoop A (n + 1)) (c.1 (n + 2))))) = _
    rw [← prismCochain_pullCochain, ← pullCochain_comp, h, prismCochain_neg, prismCochain_neg,
      prismCochain_flip, neg_neg, pullCochain_comp, prismCochain_pullCochain]
    exact congrArg (fun b => prismCochain (pullCochain (evalLoop A n) b)) (c.2.2 (n + 1))

/-- Integration along the structure map takes cocycles of a level to cocycles of a level. -/
theorem desc_mem {n : ℕ} {b : (A.X (n + 1)) _⦋n + 1⦌ → V} (hb : b ∈ levelCocycles V A (n + 1)) :
    desc V A n b ∈ levelCocycles V A n :=
  prismCochain_mem hb (A.σ n) (fun _ t => st_pt t) (fun _ γ x t => st_mv γ x t)
    (fun k x i => st_boundary x (vertex_mem_boundary i k))

variable (V) in
/-- The retraction of the spectrum of loops. -/
def retraction : loopSpectrum (space V) ⟶ space V :=
  classify (loopCocycle (univ V))

/-- The adjoint structure maps followed by the retraction. -/
theorem loopUnit_retraction : loopUnit (space V) ≫ retraction V = 𝟙 _ := by
  refine space_hom_ext ?_
  rw [← pull_pull, retraction, pull_classify]
  refine Subtype.ext (funext fun n => ?_)
  change pullCochain (Hom.app (loopUnit (space V)) n) (prismCochain (pullCochain
    (evalLoop (space V) n) ((univ V).1 (n + 1)))) = (univ V).1 n
  have h : Hom.app (loopUnit (space V)) n ▷ Δ[1] ≫ evalLoop (space V) n = (space V).σ n :=
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
      congrArg (fun z => st z x.2) (Functor.map_id_apply ((space V).X n) k x.1))
  rw [← prismCochain_pullCochain, ← pullCochain_comp, h]
  exact (univ V).2.2 n

end ComplementaryLemmas.StableCocycle
