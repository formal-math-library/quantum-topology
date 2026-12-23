/-
Morphisms out of families of three marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPairs

/-!
# Triples, member by member

* `FactorizationHomology.Bridge.tripleMap`: the morphism member by member.
* its composites with the morphisms that join two members, and those of these with `pairMap`.
-/

universe u

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

variable {A B C A' B' C' : MarkedPointSurface.{u}}

/-- The components of a morphism of triples member by member. -/
def tripleMapComponent (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    ∀ i : Fin 3, (markedTriple A B C).fam.2 i ⟶ (markedTriple A' B' C').fam.2 i
  | 0 => f
  | 1 => g
  | 2 => h

/-- The morphism of triples member by member. -/
def tripleMap (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (hf : ∀ q ∈ A'.marks, q ∈ range (MarkedPointSurface.forget.map f))
    (hg : ∀ q ∈ B'.marks, q ∈ range (MarkedPointSurface.forget.map g))
    (hh : ∀ q ∈ C'.marks, q ∈ range (MarkedPointSurface.forget.map h)) :
    markedTriple A B C ⟶ markedTriple A' B' C' :=
  ⟨Fam.Hom.ofIndexed (X := (markedTriple A B C).fam) (Y := (markedTriple A' B' C').fam) id
      (tripleMapComponent f g h) (fun _ => injective_markedForget_map _)
      fun _ _ hii' _ _ => Fam.sigma_mk_ne_of_fst hii'.ne _ _,
    fun j q hq => by
      fin_cases j
      exacts [⟨(0 : Fin 3), f, rfl, hf q hq⟩, ⟨(1 : Fin 3), g, rfl, hg q hq⟩,
        ⟨(2 : Fin 3), h, rfl, hh q hq⟩]⟩

theorem continuous_tripleMap {T : Type*} [TopologicalSpace T] (f : T → (A ⟶ A'))
    (g : T → (B ⟶ B')) (h : T → (C ⟶ C')) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h)
    (h₁ : ∀ t, ∀ q ∈ A'.marks, q ∈ range (MarkedPointSurface.forget.map (f t)))
    (h₂ : ∀ t, ∀ q ∈ B'.marks, q ∈ range (MarkedPointSurface.forget.map (g t)))
    (h₃ : ∀ t, ∀ q ∈ C'.marks, q ∈ range (MarkedPointSurface.forget.map (h t))) :
    Continuous fun t => tripleMap (f t) (g t) (h t) (h₁ t) (h₂ t) (h₃ t) := by
  refine continuous_induced_rng.2 ?_
  refine Fam.Hom.continuous_ofIndexed (X := (markedTriple A B C).fam)
    (Y := (markedTriple A' B' C').fam) id (fun t => tripleMapComponent (f t) (g t) (h t))
    (fun _ _ => injective_markedForget_map _)
    (fun t i i' hii' x x' => Fam.sigma_mk_ne_of_fst hii'.ne _ _) fun i => ?_
  fin_cases i
  exacts [hf, hg, hh]

end FactorizationHomology.Bridge

end
