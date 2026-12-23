import Canon.AlgebraicTopology.TQFT.Extended.Family
import Canon.CategoryTheory.Monoidal.Opfibration

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

/-- The nerve `N(Δ^{n,op})` of the opposite of `Δⁿ`, the `n`-fold product of the simplex
category (the Pi category `Fin n → SimplexCategory`), lifted to universe `u`.
At `n = 0` it is the nerve of the terminal category.
See more: Haugseng, The higher Morita category of E_n-algebras, Definition 5.1 (pdf pp. 57–58;
the sentence before it, and Definition 3.1, pdf p. 24).
Catalogue: qt-def-delta-n-monoidal-infinity-category. -/
abbrev nerveDeltaPowOp (n : ℕ) : SSet.{u} :=
  nerve (AsSmall.{u} (Fin n → SimplexCategory))ᵒᵖ

/-- The vertex `I = ([m_1], …, [m_n])` of `N(Δ^{n,op})`.
`C_n = ([1], …, [1])` is `vertex (fun _ => 1)`.
See more: Haugseng, The higher Morita category of E_n-algebras, Definition 5.1 (pdf pp. 57–58;
notation of Remark 3.2, pdf p. 24).
Catalogue: qt-def-delta-n-monoidal-infinity-category. -/
def nerveDeltaPowOp.vertex {n : ℕ} (m : Fin n → ℕ) : (nerveDeltaPowOp.{u} n) _⦋0⦌ :=
  ComposableArrows.mk₀ (op (AsSmall.up.obj (fun k => ⦋m k⦌)))

/-- The inert edge `I → C_n` of `N(Δ^{n,op})` indexed by `i ∈ |I|`.
It is the opposite of the levelwise inert map `ρ^i : C_n → I` of `Δⁿ`. In factor `k`,
`ρ^{i_k} : [1] ↪ [m_k]` sends `0 ↦ i_k` and `1 ↦ i_k + 1`. The print's `j` is `i_k + 1`.
See more: Haugseng, The higher Morita category of E_n-algebras, Definition 5.1 (pdf pp. 57–58;
Remark 3.2 and Definition 3.3, pdf p. 24).
Catalogue: qt-def-delta-n-monoidal-infinity-category. -/
def nerveDeltaPowOp.inertEdge {n : ℕ} (m : Fin n → ℕ) (i : ∀ k, Fin (m k)) :
    (nerveDeltaPowOp.{u} n) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := op (AsSmall.up.obj (fun k => ⦋m k⦌)))
    (X₁ := op (AsSmall.up.obj (fun _ => ⦋1⦌)))
    (Quiver.Hom.op (AsSmall.up.map (fun k => SimplexCategory.mkOfSucc (i k))))

/-- A choice of the functors `C^⊗_I ⟶ C^⊗_{C_n}`, `i ∈ |I|`, for
`p : C^⊗ ⟶ N(Δ^{n,op})` and `I = ([m_1], …, [m_n])`. The fibres are strict pullbacks along
`Δ[0] ⟶ N(Δ^{n,op})`. Each `proj i` comes with a homotopy `C^⊗_I × Δ¹ ⟶ C^⊗` from the inclusion
of `C^⊗_I` to `proj i`. The homotopy lies over the inert edge `I → C_n` and consists of
`p`-coCartesian edges. At `n = 1` this is the form of `SSet.SegalTransport`.
See more: Haugseng, The higher Morita category of E_n-algebras, Definition 5.1 (pdf pp. 57–58;
display read with Remark 3.2, pdf p. 24, and Definition 5.3 (ii), pdf p. 58).
Catalogue: qt-def-delta-n-monoidal-infinity-category. -/
structure DeltaPowSegalTransport {n : ℕ} {E : SSet.{u}} (p : E ⟶ nerveDeltaPowOp.{u} n)
    (m : Fin n → ℕ) where
  /-- The functor `C^⊗_I ⟶ C^⊗_{C_n}` attached to `i ∈ |I|`. -/
  proj : (∀ k, Fin (m k)) →
    (pullback p (yonedaEquiv.symm (nerveDeltaPowOp.vertex m)) ⟶
      pullback p (yonedaEquiv.symm (nerveDeltaPowOp.vertex (fun _ => 1))))
  /-- The coCartesian transport from the inclusion of `C^⊗_I` to `proj i`. -/
  transport : (∀ k, Fin (m k)) →
    (pullback p (yonedaEquiv.symm (nerveDeltaPowOp.vertex m)) ⊗ Δ[1] ⟶ E)
  transport_over (i : ∀ k, Fin (m k)) :
    transport i ≫ p = snd _ _ ≫ yonedaEquiv.symm (nerveDeltaPowOp.inertEdge m i)
  transport_zero (i : ∀ k, Fin (m k)) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transport i = pullback.fst _ _
  transport_one (i : ∀ k, Fin (m k)) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transport i = proj i ≫ pullback.fst _ _
  transport_cocartesian (i : ∀ k, Fin (m k))
      (c : (pullback p (yonedaEquiv.symm (nerveDeltaPowOp.vertex m))) _⦋0⦌) :
    IsCocartesianEdge p (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ transport i))

/-- The map `p : C^⊗ ⟶ N(Δ^{n,op})` exhibits a *`Δⁿ`-monoidal ∞-category*. First, `p` is a
coCartesian fibration. Second, for every object `I = ([m_1], …, [m_n])` some choice of the
functor `C^⊗_I ⟶ (C^⊗_{C_n})^{×|I|}`, induced by the coCartesian edges over the inert edges
`I → C_n`, is a categorical equivalence. Quasicategory model. Every `n ≥ 0` is admitted; at
`n = 0` this is a plain ∞-category. No further hypothesis on `C^⊗` is printed or imposed.
See more: Haugseng, The higher Morita category of E_n-algebras, Definition 5.1 (pdf pp. 57–58).
Catalogue: qt-def-delta-n-monoidal-infinity-category. -/
structure IsDeltaPowMonoidal {n : ℕ} {E : SSet.{u}} (p : E ⟶ nerveDeltaPowOp.{u} n) : Prop where
  cocartesianFibration : IsCocartesianFibration p
  segal (m : Fin n → ℕ) :
    ∃ T : DeltaPowSegalTransport p m, IsCategoricalEquivalence (Pi.lift T.proj)

/-- A *`Δⁿ`-monoidal functor* `φ : M ⟶ N` over `N(Δ^{n,op})`. The triangle commutes strictly
(`φ ≫ q = p`), and `φ` sends every `p`-coCartesian edge to a `q`-coCartesian edge, over every
base edge.
The print assumes that `p` and `q` are `Δⁿ`-monoidal (or `Δⁿ`-uple). That assumption stands in no
binder here: every statement about these functors must supply `IsDeltaPowMonoidal p` and
`IsDeltaPowMonoidal q`. Definition 5.12 (preservation over inert edges only, the lax notion) is a
different notion. Not claimed: the ∞-category `Fun^{⊗,n}(M, N)`.
See more: Haugseng, The higher Morita category of E_n-algebras, Definition 5.13 (pdf p. 60).
Catalogue: qt-def-delta-n-monoidal-functor. -/
abbrev IsDeltaPowMonoidalFunctor {n : ℕ} {E F : SSet.{u}} (p : E ⟶ nerveDeltaPowOp.{u} n)
    (q : F ⟶ nerveDeltaPowOp.{u} n) (φ : E ⟶ F) : Prop :=
  PreservesCocartesianEdges p q (fun _ => True) φ

end SSet
