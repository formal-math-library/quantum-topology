import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The nerve of a category relative to a diagram of simplicial sets

An `n`-simplex of the relative nerve is a chain of `n` maps in the index category together
with compatible simplices of the values at the last objects of the sub-chains.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Export

variable {I : Type u} [SmallCategory I]

/-- An `n`-simplex of the nerve of `I` relative to `F`: a chain `i₀ ⟶ ⋯ ⟶ iₙ` and, for every
`θ : [k] ⟶ [n]`, a `k`-simplex of `F i_{θ k}`, compatibly with restriction along `[l] ⟶ [k]`.
It is enough to give these for injective `θ`, that is for the nonempty subsets `J` of
`{0, …, n}`, where they are the maps `Δ^J ⟶ F i_{max J}`.

See more: lurie-htt p.213 -/
@[ext]
structure RelativeNerveSimplex (F : I ⥤ SSet.{u}) (n : SimplexCategory) : Type u where
  /-- The chain in the index category. -/
  chain : ComposableArrows I n.len
  /-- The simplices in the values at the last object of each sub-chain. -/
  family : ∀ (k : SimplexCategory) (θ : k ⟶ n),
    (F.obj (chain.obj (θ.toOrderHom (Fin.last k.len)))).obj (op k)
  compat : ∀ (k l : SimplexCategory) (ψ : l ⟶ k) (θ : k ⟶ n),
    (F.map (chain.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last _))))).app (op l)
        (family l (ψ ≫ θ)) =
      (F.obj (chain.obj (θ.toOrderHom (Fin.last k.len)))).map ψ.op (family k θ)

/-- The *relative nerve* `N_F(I)` of a diagram `F : I ⥤ SSet`: an `n`-simplex is a chain
`i₀ ⟶ ⋯ ⟶ iₙ` in `I` with a compatible family of maps `Δ^J ⟶ F i_{max J}`, `J` running through
the nonempty subsets of `{0, …, n}`, stored for all monotone maps into `[n]`.

See more: lurie-htt p.213 -/
noncomputable def relativeNerve (F : I ⥤ SSet.{u}) : SSet.{u} where
  obj n := RelativeNerveSimplex F n.unop
  map {n m} φ := ↾fun s ↦
    { chain := s.chain.whiskerLeft φ.unop.toOrderHom.monotone.functor
      family := fun k θ ↦ s.family k (θ ≫ φ.unop)
      compat := fun k l ψ θ ↦ s.compat k l ψ (θ ≫ φ.unop) }
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ RelativeNerveSimplex.ext ?_ ?_
    · rfl
    · refine heq_of_eq (funext fun k ↦ funext fun θ ↦ ?_)
      show s.family k (θ ≫ 𝟙 _) = s.family k θ
      exact eq_of_heq (congr_arg_heq (s.family k) (Category.comp_id θ))
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ RelativeNerveSimplex.ext ?_ ?_
    · rfl
    · refine heq_of_eq (funext fun k ↦ funext fun θ ↦ ?_)
      show s.family k (θ ≫ g.unop ≫ f.unop) = s.family k ((θ ≫ g.unop) ≫ f.unop)
      exact eq_of_heq (congr_arg_heq (s.family k) (Category.assoc θ g.unop f.unop).symm)

/-- The projection `N_F(I) ⟶ N(I)` sending a simplex of the relative nerve to its chain.

See more: lurie-htt p.214 -/
noncomputable def relativeNerve.proj (F : I ⥤ SSet.{u}) : relativeNerve F ⟶ nerve I where
  app n := ↾fun s ↦ (show RelativeNerveSimplex F n.unop from s).chain
  naturality _ _ _ := rfl

end Export
