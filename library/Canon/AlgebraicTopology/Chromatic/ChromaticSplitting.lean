import Canon.AlgebraicTopology.Chromatic.KnLocalSphere
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Preadditive

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [MonoidalPreadditive C] {p : ℕ} [Fact p.Prime]

/-- The height-one fibre sequence (4.4) of Barthel–Beaudry: for `hfp : F ↦ K^{hF}` the homotopy
fixed points of `K = E₁` (`L_{K(1)}S⁰ = K^{hℤ_pˣ}`) and `g ∈ ℤ_pˣ` a topological generator of
`ℤ_pˣ/μ ≅ ℤ_p`, the ring structure of `K^{hμ}` (`μ` the torsion of `ℤ_pˣ`) with its unit
`η : S⁰ → K^{hμ}`, the Adams operations `ψ^u` on `K^{hμ}` (`μ` acting trivially, every `ψ^u`
fixing `η`), and a distinguished triangle
`L_{K(1)}S⁰ → K^{hμ} --ψ^g - 1--> K^{hμ} --δ--> ΣL_{K(1)}S⁰` whose first map is restriction of
fixed points along `μ ≤ ℤ_pˣ`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Remark 4.16, pp. 33-34.
Catalogue: ht-con-zeta-class-chromatic-splitting-element. -/
structure HeightOneFiberSequence [MonoidalPreadditive C] (hfp : (Subgroup ℤ_[p]ˣ)ᵒᵖ ⥤ C)
    (g : ℤ_[p]ˣ) where
  /-- `g` topologically generates the principal units `U ≅ ℤ_pˣ/μ ≅ ℤ_p`. -/
  isTopologicalGenerator : PadicInt.IsTopologicalGenerator p g
  /-- The ring structure of `K^{hμ}`; its unit `η : S⁰ → K^{hμ}` is the source's unit map. -/
  monObj : MonObj (hfp.obj (op (CommGroup.torsion ℤ_[p]ˣ)))
  /-- The Adams operation `ψ^u` on `K^{hμ}`, `u ∈ ℤ_pˣ`: the residual action of `ℤ_pˣ/μ`. -/
  adams (u : ℤ_[p]ˣ) :
    hfp.obj (op (CommGroup.torsion ℤ_[p]ˣ)) ⟶ hfp.obj (op (CommGroup.torsion ℤ_[p]ˣ))
  /-- `ψ^{uv} = ψ^u ∘ ψ^v`: an action. -/
  adams_mul (u v : ℤ_[p]ˣ) : adams (u * v) = adams v ≫ adams u
  /-- `μ` acts trivially on `K^{hμ}` (in particular `ψ^1 = 1`). -/
  adams_eq_id (u : ℤ_[p]ˣ) (hu : u ∈ CommGroup.torsion ℤ_[p]ˣ) : adams u = 𝟙 _
  /-- Every `ψ^u` fixes `L_{K(1)}S⁰ → K^{hμ}`. -/
  map_comp_adams (u : ℤ_[p]ˣ) :
    hfp.map (homOfLE (le_top : CommGroup.torsion ℤ_[p]ˣ ≤ ⊤)).op ≫ adams u =
      hfp.map (homOfLE (le_top : CommGroup.torsion ℤ_[p]ˣ ≤ ⊤)).op
  /-- Every `ψ^u` fixes the unit `η : S⁰ → K^{hμ}` (the Adams operations are ring maps). -/
  one_comp_adams (u : ℤ_[p]ˣ) : monObj.one ≫ adams u = monObj.one
  /-- The connecting map `δ : K^{hμ} → ΣL_{K(1)}S⁰`. -/
  δ : hfp.obj (op (CommGroup.torsion ℤ_[p]ˣ)) ⟶ (hfp.obj (op ⊤))⟦(1 : ℤ)⟧
  /-- `L_{K(1)}S⁰ → K^{hμ} --ψ^g - 1--> K^{hμ} --δ--> ΣL_{K(1)}S⁰` is distinguished. -/
  distinguished :
    Triangle.mk (hfp.map (homOfLE (le_top : CommGroup.torsion ℤ_[p]ˣ ≤ ⊤)).op)
      (adams g - 𝟙 _) δ ∈ distTriang C

namespace HeightOneFiberSequence

variable {hfp : (Subgroup ℤ_[p]ˣ)ᵒᵖ ⥤ C} {g : ℤ_[p]ˣ} (F : HeightOneFiberSequence hfp g)

/-- The map `ζ₁ : S⁰ → ΣL_{K(1)}S⁰`: the unit `η : S⁰ → K^{hμ}` of the ring `K^{hμ}` followed by
the connecting map `δ : K^{hμ} → ΣL_{K(1)}S⁰` of (4.4). It is detected by the class
`ζ₁ ∈ H¹(ℤ_pˣ, K₀) ≅ Hom_c(ℤ_pˣ, ℤ_p)` of the projection `ℤ_pˣ → ℤ_pˣ/μ ≅ ℤ_p`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Remark 4.16, pp. 33-34.
Catalogue: ht-con-zeta-class-chromatic-splitting-element. -/
def zetaMap : 𝟙_ C ⟶ (hfp.obj (op ⊤))⟦(1 : ℤ)⟧ :=
  F.monObj.one ≫ F.δ

/-- The class `ζ₁ ∈ π₋₁L_{K(1)}S⁰ = [𝟙⟦-1⟧, L_{K(1)}S⁰]`: `zetaMap` desuspended,
`𝟙⟦-1⟧ → L_{K(1)}S⁰⟦1⟧⟦-1⟧ ≅ L_{K(1)}S⁰`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Remark 4.16, pp. 33-34.
Catalogue: ht-con-zeta-class-chromatic-splitting-element. -/
def zeta : (𝟙_ C)⟦(-1 : ℤ)⟧ ⟶ hfp.obj (op ⊤) :=
  F.zetaMap⟦(-1 : ℤ)⟧' ≫ (shiftShiftNeg (hfp.obj (op ⊤)) (1 : ℤ)).hom

end HeightOneFiberSequence

end CategoryTheory.Pretriangulated
