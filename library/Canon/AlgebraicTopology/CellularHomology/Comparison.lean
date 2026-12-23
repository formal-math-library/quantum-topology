import Canon.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.CWComplex.Classical.Basic


universe u

noncomputable section

open CategoryTheory Limits

namespace TopPair

variable (R : Type u) [CommRing R]

def singularHomologyδ (P : TopPair.{u}) (n : ℕ) :
    P.singularHomology R (n + 1) ⟶ ((TopCat.singularChainComplex R).obj P.snd).homology n :=
  have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
  (ShortComplex.ShortExact.mk'
    (S := ShortComplex.mk _ _ (cokernel.condition ((TopCat.singularChainComplex R).map P.map)))
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance
    inferInstance).δ (n + 1) n rfl

end TopPair

namespace Topology.RelCWComplex

variable (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X)
  {D : Set X} [RelCWComplex C D]

abbrev skeletonPair (n : ℕ) : TopPair.{u} :=
  have h : (skeletonLT C (n : ℕ∞) : Set X) ⊆ skeletonLT C ((n + 1 : ℕ) : ℕ∞) :=
    skeletonLT_mono (by exact_mod_cast n.le_succ)
  TopPair.of (A := TopCat.of (skeletonLT C (n : ℕ∞) : Set X))
    (X := TopCat.of (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
    (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩) (Topology.IsEmbedding.inclusion h)

def cellularChainComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n => (skeletonPair C n).singularHomology R n)
    (fun n => TopPair.singularHomologyδ R (skeletonPair C (n + 1)) n ≫
      HomologicalComplex.homologyMap
        (cokernel.π ((TopCat.singularChainComplex R).map (skeletonPair C n).map)) n)
    (fun n => by
      have : Mono (skeletonPair C (n + 1)).map :=
        (TopCat.mono_iff_injective _).2 (skeletonPair C (n + 1)).isEmbedding_map.injective
      have hS : (ShortComplex.mk _ _ (cokernel.condition
          ((TopCat.singularChainComplex R).map (skeletonPair C (n + 1)).map))).ShortExact :=
        ShortComplex.ShortExact.mk'
          (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance
          inferInstance
      have h : HomologicalComplex.homologyMap
          (cokernel.π ((TopCat.singularChainComplex R).map (skeletonPair C (n + 1)).map))
            (n + 1) ≫ TopPair.singularHomologyδ R (skeletonPair C (n + 1)) n = 0 :=
        hS.comp_δ (n + 1) n rfl
      have key : ∀ {A B B' E F : ModuleCat.{u} R} (a : A ⟶ B) (b : B ⟶ B') (c : B' ⟶ E)
          (e : E ⟶ F), b ≫ c = 0 → (a ≫ b) ≫ c ≫ e = 0 := fun a b c e hbc => by
        rw [Category.assoc, ← Category.assoc b, hbc, zero_comp, comp_zero]
      exact key _ _ _ _ h)

def cellularHomology (n : ℕ) : ModuleCat.{u} R :=
  (cellularChainComplex R C).homology n

end Topology.RelCWComplex
