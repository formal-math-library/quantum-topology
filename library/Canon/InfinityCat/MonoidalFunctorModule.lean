import Canon.InfinityCat.LeftModuleObject
import Canon.InfinityCat.RightSelfTensored

/-!
# The tensored infinity-categories of a monoidal functor

A functor `f : A ⟶ B` of monoidal infinity-categories lets `A` act on the underlying
infinity-category of `B`, on the left by `(a, b) ↦ f a ⊗ b` and on the right by
`(b, a) ↦ b ⊗ f a`.  In the description of tensored infinity-categories by maps to `A` over
`N(Δᵒᵖ)`, the two actions are the pullbacks along `f` of the actions of `B` on itself.

## Main definitions

* `InfinityCat.IsMonoidalFunctor p q f`: `f` is a monoidal functor.
* `InfinityCat.leftModuleOfFunctor q f`: `B` as left tensored over `A` through `f`.
* `InfinityCat.rightModuleOfFunctor q f`: `B` as right tensored over `A` through `f`.
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

variable {A B : SSet.{u}} (q : B ⟶ NDelta.{u} 1)

/-- A map `f : A ⟶ B` is a *monoidal functor* from `p : A ⟶ N(Δᵒᵖ)` to `q : B ⟶ N(Δᵒᵖ)` if
it is compatible with the two maps to the base and carries every edge of `A` that is coCartesian
over the base to such an edge of `B`.

See more: lurie-ha p.185
Convention: monoidal infinity-categories are taken over `N(Δᵒᵖ)`, the base `O⊗` of the source being that of associative algebras in this model; `p` and `q` may be any maps to the base. -/
def IsMonoidalFunctor (p : A ⟶ NDelta.{u} 1) (q : B ⟶ NDelta.{u} 1) (f : A ⟶ B) : Prop :=
  f ≫ q = p ∧ ∀ e : A _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (f.app _ e)

variable (f : A ⟶ B)

/-- The infinity-category `B` of a monoidal infinity-category `q : B ⟶ N(Δᵒᵖ)` as left
tensored over `A` through a monoidal functor `f : A ⟶ B`: the pullback along `f` of the action
of `B` on itself from the left.  An object over `[n]` is a family `(a₁, …, aₙ)` of `A` with a
coCartesian edge from a family over `[n + 1]` to `(f a₁, …, f aₙ)` that forgets the last
entry, which is the marked object of `B`.  The infinity-category `M^⊛` of a weak enrichment
`O ⟶ LM^⊗` is the case of the map `f` that includes the part of `O` over `N(Δᵒᵖ) × {1}` in the
part over `N(Δᵒᵖ) × Δ¹`.

See more: lurie-ha p.518 ; lurie-ha p.745 ; gaitsgory-rozenblyum-vol1 p.78 ; bzbj-quantum-character-varieties p.19
Convention: only the instance of Notation 4.2.2.17 for `B` acted on by `A` through `f` is formed, not that of any weak enrichment; this is the standard case of a tensor functor `f`; model over `N(Δᵒᵖ)`, inert = coCartesian; `f` may be any map, the source's tensored infinity-category when it is monoidal. The fibres are `B`, and `a` acts by `f a ⊗ b`. That of a given `O ⟶ LM^⊗` is the case where `f` includes its part over `N(Δᵒᵖ) × {1}` in its part over `N(Δᵒᵖ) × Δ¹`. -/
noncomputable abbrev leftModuleOfFunctor : SSet.{u} :=
  pullback f (selfTensored.toOperad q)

/-- The map of `B`, as left tensored over `A`, to `A`, which forgets the marked object.

See more: lurie-ha p.518 ; lurie-ha p.519
Convention: the standard case of `B` regarded as left tensored over `A` via `f`; defined for every map `f`; the source's map of a tensored infinity-category to the monoidal one, when `f` is a monoidal functor; formed only for the instance given by `f`. There `C` is `A`, and `M` is `leftModuleOfFunctor q f`. Any weak enrichment is such a case. -/
noncomputable def leftModuleOfFunctor.toAlgebra : leftModuleOfFunctor q f ⟶ A :=
  pullback.fst _ _

/-- The map that sends an object of `B`, as left tensored over `A`, to the coCartesian edge of
`B` that it is given by. -/
noncomputable def leftModuleOfFunctor.arrow :
    leftModuleOfFunctor q f ⟶ (ihom (Δ[1] : SSet.{u})).obj B :=
  pullback.snd _ _ ≫ Subcomplex.ι _

/-- The map that sends an object over `[n]` to its family over `[n + 1]`, the marked entry
last. -/
noncomputable def leftModuleOfFunctor.source : leftModuleOfFunctor q f ⟶ B :=
  pullback.snd _ _ ≫ selfTensored.source q

/-- The infinity-category `B` of a monoidal infinity-category `q : B ⟶ N(Δᵒᵖ)` as right
tensored over `A` through a monoidal functor `f : A ⟶ B`: the pullback along `f` of the action
of `B` on itself from the right.  An object over `[n]` is a family `(a₁, …, aₙ)` of `A` with a
coCartesian edge from a family over `[n + 1]` to `(f a₁, …, f aₙ)` that forgets the first
entry, which is the marked object of `B`.

The maps `q` and `f` may be any.  If `B` is a weak enrichment `O ⟶ RM^⊗` from the right, taken over
`N(Δᵒᵖ)` without its colours, and `f` the inclusion of its algebra part, then the infinity-category
`M^⊛` of the source is the full part on the objects whose marked entry has the colour of the module.

See more: lurie-ha p.518 ; lurie-ha p.745 ; bzbj-quantum-character-varieties p.19 ; gaitsgory-rozenblyum-vol1 p.78
Convention: `B` is regarded as right tensored over `A` via `f`. Only this instance of Notation 4.2.2.17 is formed, not that of any weak enrichment; this is the standard case of a tensor functor `f`; for right actions the marked entry is the first; model over `N(Δᵒᵖ)`, inert = coCartesian; `f` may be any map, the source's tensored infinity-category when it is monoidal. The fibres are `B`, and `a` acts by `b ⊗ f a`. That of a given `O ⟶ RM^⊗` is the case where `f` includes its part over `N(Δᵒᵖ) × {1}` in its part over `N(Δᵒᵖ) × Δ¹`, and `q` maps the latter by `([n], 0) ↦ [n + 2]`, `([n], 1) ↦ [n + 1]`. -/
noncomputable abbrev rightModuleOfFunctor : SSet.{u} :=
  pullback f (rightSelfTensored.toOperad q)

/-- The map of `B`, as right tensored over `A`, to `A`, which forgets the marked object.

See more: lurie-ha p.518 ; lurie-ha p.519 ; lurie-ha p.512
Convention: the standard case of `B` right tensored over `A` via `f`; defined for every map `f`; for right actions the marked entry is the first one; formed only for the instance given by `f`. It is the source's map of a tensored infinity-category `M` to the monoidal one `C`, with `C` the given `A` and `M` its `rightModuleOfFunctor q f`. Any weak enrichment is such a case, with the maps `q` and `f` named there. -/
noncomputable def rightModuleOfFunctor.toAlgebra : rightModuleOfFunctor q f ⟶ A :=
  pullback.fst _ _

/-- The map that sends an object of `B`, as right tensored over `A`, to the coCartesian edge
of `B` that it is given by. -/
noncomputable def rightModuleOfFunctor.arrow :
    rightModuleOfFunctor q f ⟶ (ihom (Δ[1] : SSet.{u})).obj B :=
  pullback.snd _ _ ≫ Subcomplex.ι _

/-- The map that sends an object over `[n]` to its family over `[n + 1]`, the marked entry
first. -/
noncomputable def rightModuleOfFunctor.source : rightModuleOfFunctor q f ⟶ B :=
  pullback.snd _ _ ≫ rightSelfTensored.source q

end InfinityCat
