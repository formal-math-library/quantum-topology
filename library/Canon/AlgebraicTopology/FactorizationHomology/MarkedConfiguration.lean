import Canon.AlgebraicTopology.Quasicategory.Operad.Wreath
import Canon.CategoryTheory.Enriched.Diagram
import Mathlib.CategoryTheory.Enriched.Opposite

open CategoryTheory Opposite MonoidalCategory

namespace Operad

namespace LittleCubesTensor

/-- `Û(E, ρ)`: for `(E, ρ) ∈ E_a` and `p : ⟨a⟩° → ℝ^k`, the fibre over `p` of
`Ũ^a(E, ρ) = U^a(E) × (2^k)^a → (ℝ^k)^a`, `(f, q) ↦ (f(ρ(r), q_r))_r`: the pairs `(f, q)`, `f` an
active rectilinear embedding `⟨m⟩° × 2^k → 2^k` and `q_r ∈ 2^k`, with `f(ρ(r), q_r) = p(r)`.
See more: Lurie, Higher Algebra, §5.1.3, p. 787, prose; unwound in Remark 5.1.3.10.
Catalogue: qt-con-fiberwise-functors-t-and-over-a-marked-configuration-point-p. -/
def Marked.uHat {k a : ℕ} (p : Fin a → Fin k → ℝ) (X : Marked k a) : TopCat :=
  TopCat.of {x : (Marked.uFunctor k a).obj (op X) ×
      (Fin a → (LittleCube.unit : LittleCube k).openBox) //
    ∀ r, (x.1.hom.1 (X.mark r)).map (fun c ↦ c.2.toFun (x.2 r)) = some (p r)}

/-- `U : Eᵒᵖ → Top`, `U(E) = Map^act_{tE⊗_k}(E, ⟨n⟩)`, as a topological functor: a
`TopEnrichedDiagram` on the enriched opposite of `E`, acting by the jointly continuous
precomposition `uAction`. `Sing(U)` is its `TopEnrichedDiagram.sing`.
See more: Lurie, Higher Algebra, §5.1.2, prose after Notation 5.1.2.14.
Catalogue: qt-con-the-functors-t-u-identifying-both-sides-of-via-unstraighteni. -/
def uDiagram (k n : ℕ) : TopEnrichedDiagram.{0} (Envelope₀ k)ᵒᵖ where
  obj X := (uFunctor₀ k n).obj X
  act Y X := TopCat.ofHom (uAction k n X.unop Y.unop)
  act_id _ := TopCat.ext fun p ↦ Category.id_comp (obj := Envelope k) p.2
  act_comp _ _ _ := TopCat.ext fun p ↦
    Category.assoc (obj := Envelope k) ((Envelope₀.toEnvelope k).map p.1.2)
      ((Envelope₀.toEnvelope k).map p.1.1) p.2

end LittleCubesTensor

namespace WreathModel

/-- `T̂(W, ρ)`: for `(W, ρ) ∈ W_a` and `p : ⟨a⟩° → ℝ^{k+1}`, the fibre over `p` of
`T̃^a(W, ρ) = T^a(W) × (2^{k+1})^a → (ℝ^{k+1})^a`, `(f, q) ↦ (f(ρ(r), q_r))_r`: the pairs `(f, q)`
with `q_r ∈ 2^{k+1}` and `f(ρ(r), q_r) = p(r)`, where `f` on the cube of `ρ(r)` is the product of
its inner cube in `2^k` and its outer interval in `2¹` (the `E₁`-coordinate last).
See more: Lurie, Higher Algebra, §5.1.3, p. 787, prose; unwound in Remark 5.1.3.10.
Catalogue: qt-con-fiberwise-functors-t-and-over-a-marked-configuration-point-p. -/
def Marked.tHat {k a : ℕ} (p : Fin a → Fin (k + 1) → ℝ) (X : Marked 1 k a) : TopCat :=
  TopCat.of {x : (Marked.tFunctor k a).obj (op X) ×
      (Fin a → (LittleCube.unit : LittleCube (k + 1)).openBox) //
    ∀ r, (x.1.hom.1 (X.mark r).1).bind (fun q ↦ (q.2.2.1 (X.mark r).2).map
      fun d ↦ (d.2.prod q.2.1).toFun (x.2 r)) = some (p r)}

/-- `T : W₀ᵒᵖ → Top`, `T(W) = ` the summand of `Map_W(W, ⟨n⟩)` of maps active on `⟨b⟩ → ⟨1⟩` and
`⟨Σ mᵢ⟩ → ⟨n⟩`, as a topological functor: a `TopEnrichedDiagram` on the enriched opposite of `W₀`,
acting by the jointly continuous precomposition `tAction`. `Sing(T)` is its
`TopEnrichedDiagram.sing`.
See more: Lurie, Higher Algebra, §5.1.2, prose after Notation 5.1.2.14.
Catalogue: qt-con-the-functors-t-u-identifying-both-sides-of-via-unstraighteni. -/
def tDiagram (k k' n : ℕ) : TopEnrichedDiagram.{0} (Active₀ k k')ᵒᵖ where
  obj X := (tFunctor₀ k k' n).obj X
  act Y X := TopCat.ofHom (tAction k k' n X.unop Y.unop)
  act_id _ := TopCat.ext fun p ↦ Category.id_comp (obj := Active k k') p.2
  act_comp _ _ _ := TopCat.ext fun p ↦
    Category.assoc (obj := Active k k') ((Active₀.toActive k k').map p.1.2)
      ((Active₀.toActive k k').map p.1.1) p.2

end WreathModel

end Operad
