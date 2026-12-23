import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Contractible


open Metric

universe u

structure IsEilenbergMacLaneOne.{u_1, u_2} (G : Type u_2) [Group G] (X : Type u_1)
    [TopologicalSpace X] : Prop where
  pathConnectedSpace : PathConnectedSpace X
  nonempty_mulEquiv (x : X) : Nonempty (FundamentalGroup X x ≃* G)
  exists_contractible_cover :
    ∃ (E : Type u_1) (_ : TopologicalSpace E) (p : E → X), IsCoveringMap p ∧ ContractibleSpace E

namespace EG

variable (G : Type u) [Group G]

abbrev Cells.{u_1} (G : Type u_1) : Type u_1 :=
  Σ p : Σ n : ℕ, Fin (n + 1) → G, stdSimplex ℝ (Fin (p.1 + 1))

inductive FaceRel : Cells G → Cells G → Prop
  | face (n : ℕ) (σ : Fin (n + 2) → G) (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))) :
      FaceRel ⟨⟨n, σ ∘ i.succAbove⟩, x⟩ ⟨⟨n + 1, σ⟩, stdSimplex.map i.succAbove x⟩

instance : MulAction G (Cells G) where
  smul g a := ⟨⟨a.1.1, fun j => g * a.1.2 j⟩, a.2⟩
  one_smul := fun ⟨⟨n, σ⟩, x⟩ =>
    congrArg (fun τ => (⟨⟨n, τ⟩, x⟩ : Cells G)) (funext fun j => one_mul (σ j))
  mul_smul g h := fun ⟨⟨n, σ⟩, x⟩ =>
    congrArg (fun τ => (⟨⟨n, τ⟩, x⟩ : Cells G)) (funext fun j => mul_assoc g h (σ j))

end EG

def EG (G : Type u) [Group G] : Type u :=
  Quot (EG.FaceRel G)

namespace EG

variable (G : Type u) [Group G]

instance : TopologicalSpace (EG G) :=
  inferInstanceAs <| TopologicalSpace (Quot (FaceRel G))

def simplex {n : ℕ} (τ : Fin (n + 1) → G) : C(stdSimplex ℝ (Fin (n + 1)), EG G) where
  toFun x := Quot.mk _ ⟨⟨n, τ⟩, x⟩
  continuous_toFun := continuous_quot_mk.comp <| continuous_sigmaMk
    (σ := fun q : Σ n : ℕ, Fin (n + 1) → G => stdSimplex ℝ (Fin (q.1 + 1))) (i := ⟨n, τ⟩)

instance : MulAction G (EG G) where
  smul g := Quot.map (g • ·) fun _ _ h => by
    cases h with | face n σ i x => exact .face n (fun j => g * σ j) i x
  one_smul := Quot.ind fun a => congrArg (Quot.mk _) (one_smul G a)
  mul_smul g h := Quot.ind fun a => congrArg (Quot.mk _) (mul_smul g h a)

variable {G} {H : Type u} [Group H]

def map (f : G →* H) : C(EG G, EG H) where
  toFun := Quot.map (fun a => ⟨⟨a.1.1, f ∘ a.1.2⟩, a.2⟩) fun _ _ h => by
    cases h with | face n σ i x => exact .face n (f ∘ σ) i x
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun p => ?_))
    exact continuous_sigmaMk
      (σ := fun q : Σ n : ℕ, Fin (n + 1) → H => stdSimplex ℝ (Fin (q.1 + 1))) (i := ⟨p.1, f ∘ p.2⟩)

end EG
