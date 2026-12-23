/-
Families of disjoint unions of framed disks, and of cubes among them.
-/
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Framed disks

The disjoint unions of framed disks, with all the framed embeddings between them, form a part of the
∞-category `FrOp n` of framed manifolds.  The unions of cubes with their rectilinear embeddings lie
in this part.

## Main definitions and results

* `RefinedNotions.framedDisks n`, with `RefinedNotions.framedDisks.proj n`: this part.
* `RefinedNotions.cubeFamilies_le_framedDisks`: it contains the unions of cubes.
* `FurtherTheory.SetHomology.IsFactorizationHomology q G`: the functor `G` is left adjoint to
  restriction to the unions of cubes.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory InfinityCat FactorizationHomology

noncomputable section

namespace RefinedNotions

/-- The families of finite disjoint unions of framed disks, with all their framed embeddings: the
full part of `FrOp n` on the families that are isomorphic to a family of unions of cubes. -/
def framedDisks (n : ℕ) : (FrOp.{1} n).Subcomplex :=
  InfinityCat.fullSubcomplex (FrOp n)
    {v | ∃ (m : ℕ) (k : Fin m → ℕ), Nonempty (FrOp.family v ≅ .of fun i => Sum.inl (k i))}

/-- The structure map of the families of unions of framed disks to the nerve of pointed finite
sets. -/
abbrev framedDisks.proj (n : ℕ) : (framedDisks n : SSet.{1}) ⟶ NFin.{1} :=
  (framedDisks n).ι ≫ FrOp.proj n

/-- Unions of cubes are unions of framed disks, and rectilinear embeddings are framed
embeddings. -/
theorem cubeFamilies_le_framedDisks (n : ℕ) : cubeFamilies.{1} n ≤ framedDisks n := fun _ x hx =>
  range_le_fullSubcomplex (cubeFamilies.{1} n).ι (fun ⟨v, hv⟩ => by
    obtain ⟨X, rfl⟩ : ∃ X : FrFam.{1} n, v = FrOp.vertex X := ⟨_, (FrOp.vertex_family v).symm⟩
    choose k hk using (vertex_mem_cubeFamilies_iff _).1 hv
    exact ⟨X.card, k, ⟨eqToIso (congrArg (Sigma.mk X.1) (funext hk))⟩⟩) _ ⟨⟨x, hx⟩, rfl⟩

end RefinedNotions

namespace FurtherTheory.SetHomology

variable {n : ℕ} {V : SSet.{1}}

/-- The functor `G` from algebras over the little cubes to symmetric monoidal functors on framed
manifolds is left adjoint to restriction to the unions of cubes. -/
def IsFactorizationHomology (q : V ⟶ NFin.{1})
    (G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})) : Prop :=
  ∃ (res : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}))
    (hC : SSet.Quasicategory (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}))
    (hD : SSet.Quasicategory (FunTensor (FrOp.proj.{1} n) q : SSet.{1})),
    res ≫ (FunTensor (cubeFamilies.proj n) q).ι =
        (FunTensor (FrOp.proj n) q).ι ≫ (MonoidalClosed.pre (cubeFamilies n).ι).app V ∧
      Nonempty (Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (ObjectProperty.homMk G)
        (ObjectProperty.homMk res))

end FurtherTheory.SetHomology
