/-
Composition of schemes for string links in a thickened surface, after Habiro, Claspers and finite
type invariants of links, §6.3.
-/
import Canon.Clasper.Boxed
import Canon.Clasper.StringLink

/-!
# Composition of schemes

A scheme for a link is a finite family of pairwise disjoint claspers for it.  Two string links
over the same points of a surface `S` are composed by squeezing the first into the lower half
`S × [0, 1/2]` and the second into the upper half `S × [1/2, 1]` of the thickened surface.  A
scheme for the first and a scheme for the second are composed in the same way: the composite is
the scheme for the composed string link made of the images of the members of the first scheme
under the squeezing map onto the lower half, followed by the images of the members of the second
scheme under the squeezing map onto the upper half.

## Main definitions

* `Clasper.BoxedClasper.IsImageUnder f G G'`: the clasper `G'` is the image of the clasper `G`
  under the map `f`.
* `Clasper.IsSchemeComposite 𝒮 𝒮' 𝒯`: the family `𝒯` is the composite of the schemes `𝒮` and
  `𝒮'`.
-/

open scoped Manifold

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The clasper `G'` for `γ'` is the image of the clasper `G` for `γ` under the map `f`: the
images under `f` of the leaves of `G` are the leaves of `G'`, and likewise for the disk-leaves,
for the nodes, for the edges, and for the boxes together with their output ends. -/
def BoxedClasper.IsImageUnder {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ γ' : Set M} (f : M → M)
    (G : BoxedClasper o γ) (G' : BoxedClasper o γ') : Prop :=
  Set.image f '' Set.range G.leaf = Set.range G'.leaf ∧
  Set.image f '' Set.range G.diskLeaf = Set.range G'.diskLeaf ∧
  Set.image f '' (G.node '' G.boxesᶜ) = G'.node '' G'.boxesᶜ ∧
  Set.image f '' Set.range G.edge = Set.range G'.edge ∧
  Prod.map (Set.image f) (Set.image f) '' Set.range (fun v : G.boxes => (G.node v, G.outputEnd v)) =
    Set.range fun v : G'.boxes => (G'.node v, G'.outputEnd v)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] {n : ℕ}
  {x : Fin n → S} {o : Manifold.Orientation (I.prod (𝓡∂ 1)) (S × unitInterval)}

/-- The family `𝒯` of claspers for the string link `δ` is the composite `𝒮 · 𝒮'` of the scheme
`𝒮 = {S₁, …, S_l}` for the string link `γ` and the scheme `𝒮' = {S'₁, …, S'_l'}` for the string
link `γ'`, all in the thickened surface `S × [0, 1]`.  This means: `δ` is the composition
`γ γ'`; the two families are schemes, that is, the surfaces of their members are pairwise
disjoint; and `𝒯` is the family `h₀(S₁), …, h₀(S_l), h₁(S'₁), …, h₁(S'_l')` of size `l + l'`,
where `h₀(y, t) = (y, t / 2)` squeezes the thickened surface onto its lower half and
`h₁(y, t) = (y, 1/2 + t / 2)` onto its upper half.  So `𝒮` is placed in the lower half and `𝒮'`
in the upper half.

See more: habiro-claspers p.51; habiro-claspers p.51
Convention: the composite is a relation between three numbered families, as the composition of string links is between three links, and determines the third up to the numbering of the pieces of its members; `o` is any orientation of the thickened surface, which the source orients (habiro-claspers p.6, 33-35). -/
def IsSchemeComposite {γ γ' δ : StringLink I x} {l l' : ℕ}
    (𝒮 : Fin l → BoxedClasper o γ.carrier) (𝒮' : Fin l' → BoxedClasper o γ'.carrier)
    (𝒯 : Fin (l + l') → BoxedClasper o δ.carrier) : Prop :=
  IsComposition γ γ' δ ∧
    Pairwise (fun i j => Disjoint (𝒮 i).carrier (𝒮 j).carrier) ∧
    Pairwise (fun i j => Disjoint (𝒮' i).carrier (𝒮' j).carrier) ∧
    (∀ i, (𝒮 i).IsImageUnder lowerHalf (𝒯 (Fin.castAdd l' i))) ∧
    ∀ j, (𝒮' j).IsImageUnder upperHalf (𝒯 (Fin.natAdd l j))

end Clasper
