/-
Pull back of vanishing cycles.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemMap

/-!
# Pull back of vanishing cycles

A map `G : U' → U` with `f' = f ∘ G` gives a map from the inverse image of the vanishing cycles of
`f` to the vanishing cycles of `f'`.

## Main definitions

* `FurtherTheory.LagrangianFloer.vanishingCyclesPullback k G m hf hG hm hm'`: the map of vanishing
  cycles with coefficients in the local systems of double covers.
-/

open CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable (k : Type) [CommRing k] {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {U U' : Type} [TopologicalSpace U] [ChartedSpace E U]
  [IsManifold 𝓘(ℂ, E) ω U] [TopologicalSpace U'] [ChartedSpace E' U'] [IsManifold 𝓘(ℂ, E') ω U']
  {f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯} {f' : C^ω⟮𝓘(ℂ, E'), U'; 𝓘(ℂ), ℂ⟯}
  {Q Q' : Type} [TopologicalSpace Q] [TopologicalSpace Q'] {p : Q → U} {p' : Q' → U'}
  {hp : IsDoubleCovering p} {hp' : IsDoubleCovering p'} {X : Set U} {X' : Set U'}
  {hX : ∀ x ∈ X, f x = 0} {hX' : ∀ x ∈ X', f' x = 0}

/-- The map of subsets to which a continuous map restricts. -/
def restrictMap (G : C(U', U)) (hG : MapsTo G X' X) : TopCat.of X' ⟶ TopCat.of X :=
  TopCat.ofHom ⟨hG.restrict G X' X, G.continuous.restrict hG⟩

/-- The natural map `G^* φ_f(L) → φ_{f ∘ G}(G^* L)` of vanishing cycles, for a map `G : U' → U`.
The local systems are those of double covers `Q → U` and `Q' → U'`, and a map `m : Q' → Q` over `G`
that separates the two sheets presents the second one as the inverse image of the first.

Original citation: Deligne, Katz, Groupes de monodromie en géométrie algébrique (SGA 7 II).
See more: standard notion (de Cataldo, Perverse Leray filtration and specialization with applications to the
Hitchin morphism, arXiv:2102.02264, Fact 1.4.6; Brav, Bussi, Dupont, Joyce, Szendrői, Symmetries and
stabilization for sheaves of vanishing cycles, arXiv:1211.3259, §2, Definition 2.15).
Convention: the map of complexes is given by a map of the injective resolutions on the covers, which is unique up to homotopy; the vanishing cycles are restricted to sets of zeros which `G` maps to each other; the map `G` need only be continuous, if the pull back `f ∘ G` is holomorphic. -/
def vanishingCyclesPullback (G : C(U', U)) (m : C(Q', Q)) (hf : ∀ u, f' u = f (G u))
    (hG : MapsTo G X' X) (hm : ∀ y, p (m y) = G (p' y))
    (hm' : ∀ y z, p' y = p' z → m y = m z → y = z) :
    inverseImage k (restrictMap G hG) (vanishingCycles k f hp hX) ⟶ vanishingCycles k f' hp' hX' :=
  vanishingCyclesMap k (j := restrictMap G hG) (G := TopCat.ofHom G) rfl (exp_coverLog hf)
    (localSystemMap k hp hp' G m hm hm')

end FurtherTheory.LagrangianFloer

end
