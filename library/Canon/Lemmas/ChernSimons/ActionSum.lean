/-
The exponentiated Chern–Simons action of a disjoint union.
-/
import Canon.ChernSimons.Classical.Action
import Canon.Lemmas.ChernSimons.LineTensor

/-!
# The action of a disjoint union

A section of the line of the boundary of a manifold split into two parts whose values are the
products of the values of the actions of the parts is the action of the manifold.

## Main results

* `ChernSimons.UniversalData.IsExponentiatedAction.of_mul`
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX}
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY}
  {X X₁ X₂ : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  [TopologicalSpace X₁] [CompactSpace X₁] [ChartedSpace HX X₁] [IsManifold IX ∞ X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [ChartedSpace HX X₂] [IsManifold IX ∞ X₂]
  {o : Orientation IX X} {o₁ : Orientation IX X₁} {o₂ : Orientation IX X₂}
  {Y Y₁ Y₂ : Type} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]
  [TopologicalSpace Y₁] [ChartedSpace HY Y₁] [IsManifold IY ∞ Y₁]
  [TopologicalSpace Y₂] [ChartedSpace HY Y₂] [IsManifold IY ∞ Y₂]
  {p : Orientation IY Y} {p₁ : Orientation IY Y₁} {p₂ : Orientation IY Y₂}
  {j : Y → X} {j₁ : Y₁ → X₁} {j₂ : Y₂ → X₂}
  {l₁ : X₁ → X} {l₂ : X₂ → X} {i₁ : Y₁ → Y} {i₂ : Y₂ → Y}
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  {EP₁ : Type} [NormedAddCommGroup EP₁] [NormedSpace ℝ EP₁] {HP₁ : Type} [TopologicalSpace HP₁]
  {IP₁ : ModelWithCorners ℝ EP₁ HP₁} {P₁ : PrincipalBundle.{0} G X₁} [ChartedSpace HP₁ P₁.E]
  {EP₂ : Type} [NormedAddCommGroup EP₂] [NormedSpace ℝ EP₂] {HP₂ : Type} [TopologicalSpace HP₂]
  {IP₂ : ModelWithCorners ℝ EP₂ HP₂} {P₂ : PrincipalBundle.{0} G X₂} [ChartedSpace HP₂ P₂.E]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {EQ₁ : Type} [NormedAddCommGroup EQ₁] [NormedSpace ℝ EQ₁] {HQ₁ : Type} [TopologicalSpace HQ₁]
  {IQ₁ : ModelWithCorners ℝ EQ₁ HQ₁} {Q₁ : PrincipalBundle.{0} G Y₁} [ChartedSpace HQ₁ Q₁.E]
  {EQ₂ : Type} [NormedAddCommGroup EQ₂] [NormedSpace ℝ EQ₂] {HQ₂ : Type} [TopologicalSpace HQ₂]
  {IQ₂ : ModelWithCorners ℝ EQ₂ HQ₂} {Q₂ : PrincipalBundle.{0} G Y₂} [ChartedSpace HQ₂ Q₂.E]
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {A₁ : ∀ p : P₁.E, TangentSpace IP₁ p →L[ℝ] GroupLieAlgebra I G}
  {A₂ : ∀ p : P₂.E, TangentSpace IP₂ p →L[ℝ] GroupLieAlgebra I G}
  {B : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {B₁ : ∀ q : Q₁.E, TangentSpace IQ₁ q →L[ℝ] GroupLieAlgebra I G}
  {B₂ : ∀ q : Q₂.E, TangentSpace IQ₂ q →L[ℝ] GroupLieAlgebra I G}
  {ψ : Q.E → P.E} {ψ₁ : Q₁.E → P₁.E} {ψ₂ : Q₂.E → P₂.E}
  {Λ₁ : P₁.E → P.E} {Λ₂ : P₂.E → P.E} {χ₁ : Q₁.E → Q.E} {χ₂ : Q₂.E → Q.E}

/-- A section whose values are the products of the values of the actions of the two parts is the
action of the manifold they make up. -/
theorem IsExponentiatedAction.of_mul {hj₁ : ContMDiff IY IX ∞ j₁} {hj₂ : ContMDiff IY IX ∞ j₂}
    {hj : ContMDiff IY IX ∞ j}
    {ΦX : (X₁ ⊕ X₂) ≃ₘ⟮IX, IX⟯ X} (hΦX : ⇑ΦX = Sum.elim l₁ l₂)
    (hΦXo : (o₁.sum o₂).Preserves o ΦX) (hl₁ : ContMDiff IX IX ∞ l₁) (hl₂ : ContMDiff IX IX ∞ l₂)
    {ΦY : (Y₁ ⊕ Y₂) ≃ₘ⟮IY, IY⟯ Y} (hΦY : ⇑ΦY = Sum.elim i₁ i₂)
    (hΦYo : (p₁.sum p₂).Preserves p ΦY) (hi₁ : ContMDiff IY IY ∞ i₁) (hi₂ : ContMDiff IY IY ∞ i₂)
    (hji₁ : j ∘ i₁ = l₁ ∘ j₁) (hji₂ : j ∘ i₂ = l₂ ∘ j₂)
    {hb₁ : p₁.IsBoundary j₁ o₁} {hψ₁ : ψ₁ ∈ PrincipalBundle.connectionMaps A₁ B₁}
    {hψj₁ : ∀ q, P₁.proj (ψ₁ q) = j₁ (Q₁.proj q)}
    {hb₂ : p₂.IsBoundary j₂ o₂} {hψ₂ : ψ₂ ∈ PrincipalBundle.connectionMaps A₂ B₂}
    {hψj₂ : ∀ q, P₂.proj (ψ₂ q) = j₂ (Q₂.proj q)}
    {hb : p.IsBoundary j o} {hψ : ψ ∈ PrincipalBundle.connectionMaps A B}
    {hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)}
    {s₁ : D.line p₁ B₁} (hs₁ : D.IsExponentiatedAction o₁ hj₁ ψ₁ A₁ hb₁ hψ₁ hψj₁ s₁)
    {s₂ : D.line p₂ B₂} (hs₂ : D.IsExponentiatedAction o₂ hj₂ ψ₂ A₂ hb₂ hψ₂ hψj₂ s₂)
    (hΛ₁ : Λ₁ ∈ PrincipalBundle.connectionMaps A A₁)
    (hΛ₂ : Λ₂ ∈ PrincipalBundle.connectionMaps A A₂)
    (hΛp₁ : ∀ p, P.proj (Λ₁ p) = l₁ (P₁.proj p)) (hΛp₂ : ∀ p, P.proj (Λ₂ p) = l₂ (P₂.proj p))
    (hχ₁ : χ₁ ∈ PrincipalBundle.connectionMaps B B₁)
    (hχ₂ : χ₂ ∈ PrincipalBundle.connectionMaps B B₂)
    (hcomm₁ : ψ ∘ χ₁ = Λ₁ ∘ ψ₁) (hcomm₂ : ψ ∘ χ₂ = Λ₂ ∘ ψ₂)
    {t : D.line p B}
    (ht : ∀ (F : PrincipalBundle.connectionMaps D.connection B)
      (F₁ : PrincipalBundle.connectionMaps D.connection B₁)
      (F₂ : PrincipalBundle.connectionMaps D.connection B₂)
      (y : SmoothFundamentalCycle p 2)
      (y₁ : SmoothFundamentalCycle p₁ 2) (y₂ : SmoothFundamentalCycle p₂ 2),
      F₁.1 = F.1 ∘ χ₁ → F₂.1 = F.1 ∘ χ₂ →
      y.chain = pushChain hi₁ 2 y₁.chain + pushChain hi₂ 2 y₂.chain →
      t.1 F y = s₁.1 F₁ y₁ * s₂.1 F₂ y₂) :
    D.IsExponentiatedAction o hj ψ A hb hψ hψj t := by
  intro F F' x y f hf hFF' hx hfF
  obtain ⟨x₁, x₂, hx'⟩ := x.exists_split hΦX hl₁ hl₂ hΦXo
  obtain ⟨y₁, y₂, hy'⟩ := y.exists_split hΦY hi₁ hi₂ hΦYo
  rw [hx', hy', map_add, map_add, chainBoundary_pushChain, chainBoundary_pushChain,
    pushChain_pushChain, pushChain_pushChain, pushChain_congr _ (hl₁.comp hj₁) (congrFun hji₁),
    pushChain_congr _ (hl₂.comp hj₂) (congrFun hji₂), ← pushChain_pushChain hj₁ hl₁,
    ← pushChain_pushChain hj₂ hl₂] at hx
  obtain ⟨hx₁, hx₂⟩ := (split_pushChain_inj hΦX hl₁ hl₂ 2).1 hx
  let F₁ : PrincipalBundle.connectionMaps D.connection B₁ :=
    ⟨F'.1 ∘ χ₁, PrincipalBundle.comp_mem_connectionMaps F'.2 hχ₁⟩
  let F₂ : PrincipalBundle.connectionMaps D.connection B₂ :=
    ⟨F'.1 ∘ χ₂, PrincipalBundle.comp_mem_connectionMaps F'.2 hχ₂⟩
  rw [ht F' F₁ F₂ y y₁ y₂ rfl rfl hy',
    hs₁ ⟨F.1 ∘ Λ₁, PrincipalBundle.comp_mem_connectionMaps F.2 hΛ₁⟩ F₁ x₁ y₁ _
      (hf.comp hl₁) (by
        show F'.1 ∘ χ₁ = (F.1 ∘ Λ₁) ∘ ψ₁
        rw [hFF', Function.comp_assoc, hcomm₁, Function.comp_assoc]) hx₁
      (fun p => by rw [Function.comp_apply, ← hΛp₁, hfF]; rfl),
    hs₂ ⟨F.1 ∘ Λ₂, PrincipalBundle.comp_mem_connectionMaps F.2 hΛ₂⟩ F₂ x₂ y₂ _
      (hf.comp hl₂) (by
        show F'.1 ∘ χ₂ = (F.1 ∘ Λ₂) ∘ ψ₂
        rw [hFF', Function.comp_assoc, hcomm₂, Function.comp_assoc]) hx₂
      (fun p => by rw [Function.comp_apply, ← hΛp₂, hfF]; rfl),
    hx', map_add, cochainPhase_add, pushChain_pushChain, pushChain_pushChain]

end ChernSimons.UniversalData
