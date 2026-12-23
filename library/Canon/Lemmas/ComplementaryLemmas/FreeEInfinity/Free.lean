import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Canon.Lemmas.ComplementaryLemmas.FreeEInfinity.Presentation

/-!
# The free `E∞` algebra on a space over an `E∞` ring space

For an `E∞` ring space `R` and a space `T` there is an `E∞` ring space `free R T` with a map
`freeUnit` from `R` and a continuous map `freeGen` from `T`, such that maps of `E∞` ring spaces from
it to `C` are the pairs of a map from `R` to `C` and a continuous map from `T` to `C`.
-/

universe u

open Topology

namespace ComplementaryLemmas.FreeEInfinity

variable {P : Operad.EInfinityPair.{u}} (R : EInfinityRingSpace P) (T : Type u)
  [TopologicalSpace T]

/-- The relations of the free algebra: the operations on points of `R` are those of `R`. -/
inductive FreeRel : Word P (R.carrier ⊕ T) → Word P (R.carrier ⊕ T) → Prop
  | add {n : ℕ} (c : P.add.ops n) (y : Fin n → R.carrier) :
      FreeRel (.gen (.inl (R.addAct.act c y))) (.add c fun i => .gen (.inl (y i)))
  | mul {n : ℕ} (g : P.mul.ops n) (y : Fin n → R.carrier) :
      FreeRel (.gen (.inl (R.mulAct.act g y))) (.mul g fun i => .gen (.inl (y i)))

/-- The free `E∞` algebra over `R` on a space `T`. -/
noncomputable def free : EInfinityRingSpace P := ringSpace (FreeRel R T)

/-- The structure map of the free algebra. -/
noncomputable def freeUnit : R.Hom (free R T) where
  toContinuousMap := (genMap (FreeRel R T)).comp ⟨Sum.inl, continuous_inl⟩
  isHom_add c y := eval_genMap_eq (FreeRel.add c y)
  isHom_mul g y := eval_genMap_eq (FreeRel.mul g y)

/-- The generators of the free algebra. -/
noncomputable def freeGen : C(T, (free R T).carrier) :=
  (genMap (FreeRel R T)).comp ⟨Sum.inr, continuous_inr⟩

variable {R T} {C : EInfinityRingSpace P}

/-- The map out of the free algebra with given values on `R` and on the generators. -/
noncomputable def freeDesc (ι : R.Hom C) (c : C(T, C.carrier)) : (free R T).Hom C :=
  desc ⟨Sum.elim ι.toContinuousMap c, ι.toContinuousMap.continuous.sumElim c.continuous⟩ (by
      rintro _ _ (⟨k, y⟩ | ⟨g, y⟩)
      · exact ι.isHom_add k y
      · exact ι.isHom_mul g y)

/-- Maps out of the free algebra are determined by their values on `R` and on the generators. -/
theorem free_hom_ext {f g : (free R T).Hom C}
    (hR : ∀ r, f.toContinuousMap ((freeUnit R T).toContinuousMap r) =
      g.toContinuousMap ((freeUnit R T).toContinuousMap r))
    (hT : ∀ t, f.toContinuousMap (freeGen R T t) = g.toContinuousMap (freeGen R T t)) : f = g :=
  hom_ext fun x => by
    rcases x with r | t
    exacts [hR r, hT t]

end ComplementaryLemmas.FreeEInfinity
