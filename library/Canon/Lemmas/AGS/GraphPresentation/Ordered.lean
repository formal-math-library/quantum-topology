import Canon.Lemmas.AGS.GraphPresentation.Operators
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.OrderedFactors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Maps onto the algebra of a gluing pattern

The algebra of a gluing pattern on the powers of a coend algebra `F` is the ordered product of the
copies of `F`.  So a map of algebras whose range contains the copies of `F` is surjective.

## Main results

* `AGS.GraphPresentation.surjective_of_factors`: the criterion for surjectivity.
* `AGS.GraphPresentation.finrank_algebra`: the dimension of the algebra of a gluing pattern.
-/

open TensorProduct CategoryTheory MonoidalCategory MonObj Hopf Hopf.FDRep
  FurtherNotions.ModuliAlgebra

noncomputable section

namespace AGS.GraphPresentation

universe u v

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

/-- An ordered product of maps into an algebra lies in every subalgebra that contains their
values. -/
theorem orderedMap_mem {E A : FDRep k H} [MonObj A] (S : Subalgebra k (Carrier A))
    (y : ℕ → (E ⟶ A)) : ∀ n, (∀ i < n, ∀ x, ((y i).1 x : Carrier A) ∈ S) →
      ∀ t, ((orderedMap y n).1 t : Carrier A) ∈ S
  | 0, _, t => by
    have h : ∀ c : k, (η[A].1 c : Carrier A) = c • (1 : Carrier A) := fun c =>
      (congrArg η[A].1 (_root_.mul_one c).symm).trans (η[A].1.map_smul c (1 : k))
    exact (h t).symm ▸ S.smul_mem S.one_mem _
  | n + 1, h, t => by
    have hn := orderedMap_mem S y n fun i hi => h i (hi.trans (Nat.lt_succ_self n))
    have key : ∀ t : (GluingPattern.tensorPow E n).V ⊗[k] E.V,
        ((orderedMap y (n + 1)).1 t : Carrier A) ∈ S := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => exact (map_zero (orderedMap y (n + 1)).1).symm ▸ S.zero_mem
      | add s t hs ht => exact (map_add (orderedMap y (n + 1)).1 s t).symm ▸ S.add_mem hs ht
      | tmul s x => exact S.mul_mem (hn s) (h n (Nat.lt_succ_self n) x)
    exact key t

/-- The dimension of a tensor power. -/
theorem finrank_tensorPow (E : FDRep k H) : ∀ n, Module.finrank k (GluingPattern.tensorPow E n).V =
    Module.finrank k E.V ^ n
  | 0 => (Module.finrank_self k).trans (pow_zero _).symm
  | n + 1 => by
    refine (Module.finrank_tensorProduct (R := k) (S := k) (M := (GluingPattern.tensorPow E n).V)
      (M' := E.V)).trans ?_
    rw [finrank_tensorPow E n, pow_succ]

variable [BraidedCategory (FDRep k H)] [∀ X : FDRep k H, (tensorLeft X).IsLeftAdjoint] {n : ℕ}
  (P : GluingPattern n) (F : BraidedCategory.CoendAlgebra (FDRep k H))

/-- A map of algebras to the algebra of a gluing pattern is surjective if its range contains the
copies of the coend algebra. -/
theorem surjective_of_factors {B : Type*} [Ring B] [Algebra k B]
    (f : B →ₐ[k] Carrier (P.algebra F).X)
    (hf : ∀ p x, ((factorIncl F.one n p).1 x : Carrier (P.algebra F).X) ∈ f.range) :
    Function.Surjective f := fun t => by
  let y : ℕ → (F.X ⟶ (P.algebra F).X) := fun p =>
    if h : p < n then factorIncl F.one n ⟨p, h⟩ else 0
  have h1 : orderedMap y n = 𝟙 (P.algebra F).X := orderedMap_factorIncl P F fun i => dif_pos i.2
  have h2 := orderedMap_mem f.range y n (fun i hi x => by
    have : y i = factorIncl F.one n ⟨i, hi⟩ := dif_pos hi
    exact this ▸ hf ⟨i, hi⟩ x) t
  rwa [h1] at h2

/-- The values of the copies of the coend algebra at the legs suffice if the legs span it. -/
theorem surjective_of_legs {B : Type*} [Ring B] [Algebra k B] (f : B →ₐ[k] Carrier (P.algebra F).X)
    {ι : Type*} (V : ι → FDRep k H) (hV : ⨆ I, LinearMap.range (F.ι (V I)).1 = ⊤)
    (hf : ∀ p I x, ((F.ι (V I) ≫ factorIncl F.one n p).1 x : Carrier (P.algebra F).X) ∈ f.range) :
    Function.Surjective f :=
  surjective_of_factors P F f fun p x => by
    have hx : x ∈ ⨆ I, LinearMap.range (F.ι (V I)).1 := hV ▸ Submodule.mem_top
    have h : ⨆ I, LinearMap.range (F.ι (V I)).1 ≤
        (Subalgebra.toSubmodule f.range).comap (factorIncl F.one n p).1 :=
      iSup_le fun I => by
        rintro _ ⟨y, rfl⟩
        exact hf p I y
    exact h hx

/-- The dimension of the algebra of a gluing pattern. -/
theorem finrank_algebra : Module.finrank k (Carrier (P.algebra F).X) =
    Module.finrank k F.X.V ^ n :=
  finrank_tensorPow F.X n

end AGS.GraphPresentation

end
