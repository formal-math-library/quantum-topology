import Canon.Geometry.Manifold.GenericMap.Singularity
import Canon.Geometry.Manifold.GenericMap.SingularityIndex
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace GenericMap

abbrev Graphic1D : Type := {S : Set ℝ // S.Finite}

def prism (S : Set (Fin 2 → ℝ)) (T : Set ℝ) : Set (Fin 3 → ℝ) := {y | ![y 0, y 1] ∈ S ∧ y 2 ∈ T}

def IsFoldOfIndexAt (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (a : Fin 3 → ℝ)
    (ε : SingularityType.fold.Index) : Prop :=
  ¬ Function.Surjective (fderiv ℝ F a) ∧
    (∀ w : Fin 3 → ℝ, ∃ u, fderiv ℝ F a u 1 = w 1 ∧ fderiv ℝ F a u 2 = w 2) ∧
    ∃ v, v ≠ 0 ∧ fderiv ℝ F a v = 0 ∧ ∃ c : ℝ, 0 < ((ε : ℤ) : ℝ) * c ∧
      ∃ u, iteratedDeriv 2 (fun s : ℝ => F (a + s • v)) 0 = c • Pi.single 0 1 + fderiv ℝ F a u

def foldGraphic (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (ε : SingularityType.fold.Index) :
    Set (Fin 3 → ℝ) :=
  F '' {a | IsFoldOfIndexAt F a ε}

/-- Near `p`, in the region `R`, the picture `S` with the fold surfaces `L ε` of index `ε` is the
graphic of `F` in coordinates `ψ` of the class `C`, centred at `p`. Unless another class is given,
the coordinates are compatible with the projections `ℝ² × I → ℝ × I → I`. -/
def IsLocalModelAt (R S : Set (Fin 3 → ℝ)) (L : SingularityType.fold.Index → Set (Fin 3 → ℝ))
    (p : Fin 3 → ℝ) (F : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (C : ((Fin 3 → ℝ) → Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop := IsFlagChartAt) : Prop :=
  ∃ ψ, C ψ p ∧ ψ p = 0 ∧ ∃ U ∈ 𝓝 p,
    S ∩ U ∩ R = ψ ⁻¹' Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) F ∩ U ∩ R ∧
    ∀ ε, L ε ∩ U ∩ R = ψ ⁻¹' foldGraphic F ε ∩ U ∩ R

structure Graphic2D (X : Set (Fin 2 → ℝ)) where
  Curve : Type
  [fintype : Fintype Curve]
  curve : Curve → Set (Fin 2 → ℝ)
  foldIndex : Curve → SingularityType.fold.Index
  morse : Finset (Fin 2 → ℝ)
  morseIndex : morse → SingularityType.morse2D.Index
  cusp : Finset (Fin 2 → ℝ)
  cuspIndex : cusp → SingularityType.cusp.Index
  subset : (⋃ c, curve c) ∪ ↑morse ∪ ↑cusp ⊆ X
  isPreconnected : ∀ c, IsPreconnected (curve c)
  isLocalGraph : ∀ c, ∀ p ∈ curve c, ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (p 1) ∧
    ∃ U ∈ 𝓝 p, curve c ∩ U = {q | q 0 = g (q 1)} ∩ U ∩ X
  closure_subset : ∀ c, closure (curve c) ∩ X ⊆ curve c ∪ ↑morse ∪ ↑cusp
  disjoint : ∀ c, Disjoint (curve c) (↑morse ∪ ↑cusp)
  disjoint_morse_cusp : Disjoint (morse : Set (Fin 2 → ℝ)) cusp
  transverse : ∀ c c', c ≠ c' → ∀ p ∈ curve c ∩ curve c',
    tangentConeAt ℝ (curve c) p ≠ tangentConeAt ℝ (curve c') p
  no_triple : ∀ (c : Fin 3 ↪ Curve) (p : Fin 2 → ℝ), ¬ ∀ i, p ∈ curve (c i)
  morse_model : ∀ p : morse, IsLocalModelAt (prism X univ)
    (prism ((⋃ c, curve c) ∪ ↑morse ∪ ↑cusp) univ)
    (fun ε => prism (⋃ (c) (_ : foldIndex c = ε), curve c) univ) ![p.1 0, p.1 1, 0]
    (SingularityType.morse2D.normalForm (morseIndex p))
  cusp_model : ∀ p : cusp, IsLocalModelAt (prism X univ)
    (prism ((⋃ c, curve c) ∪ ↑morse ∪ ↑cusp) univ)
    (fun ε => prism (⋃ (c) (_ : foldIndex c = ε), curve c) univ) ![p.1 0, p.1 1, 0]
    (SingularityType.cusp.normalForm (cuspIndex p))

attribute [instance] Graphic2D.fintype

namespace Graphic2D
variable {X : Set (Fin 2 → ℝ)} (G : Graphic2D X)

def foldLocus (ε : SingularityType.fold.Index) : Set (Fin 2 → ℝ) :=
  ⋃ (c) (_ : G.foldIndex c = ε), G.curve c

def morseLocus (i : SingularityType.morse2D.Index) : Set (Fin 2 → ℝ) :=
  {p | ∃ h : p ∈ G.morse, G.morseIndex ⟨p, h⟩ = i}

def cuspLocus (i : SingularityType.cusp.Index) : Set (Fin 2 → ℝ) :=
  {p | ∃ h : p ∈ G.cusp, G.cuspIndex ⟨p, h⟩ = i}

end Graphic2D

def Graphic3D.pointType : Fin 4 → SingularityType :=
  ![.morse2DRelation, .cuspInversion, .cuspFlip, ⟨ℤˣ × ℤˣ, fun ε x =>
    ![((ε.1 : ℤ) : ℝ) * x 0 ^ 4 + x 1 * x 0 + ((ε.2 : ℤ) : ℝ) * x 2 * x 0 ^ 2, x 1, x 2]⟩]

def IsLocalBranchAt {Sheet : Type} (sheet : Sheet → Set (Fin 3 → ℝ)) (p : Fin 3 → ℝ)
    (g : ℝ × ℝ → ℝ) : Prop :=
  ContDiffAt ℝ ∞ g (p 1, p 2) ∧ g (p 1, p 2) = p 0 ∧ ∃ s, p ∈ sheet s ∧ ∃ U ∈ 𝓝 p,
    ∀ q ∈ U, ∀ r ∈ sheet s ∩ U, r 1 = q 1 → r 2 = q 2 → q 0 = g (q 1, q 2) → q ∈ sheet s

def multijetEvents {Sheet Arc : Type} (sheet : Sheet → Set (Fin 3 → ℝ))
    (arc : Arc → Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {p | (∃ g : Fin 3 → ℝ × ℝ → ℝ, (∀ i, IsLocalBranchAt sheet p (g i)) ∧
      Pairwise fun i j => fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2)) ∨
    (∃ s a, p ∈ sheet s ∩ arc a) ∨
    ∃ g g', IsLocalBranchAt sheet p g ∧ IsLocalBranchAt sheet p g' ∧
      fderiv ℝ g (p 1, p 2) ≠ fderiv ℝ g' (p 1, p 2) ∧ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ v 2 = 0 ∧
        v 0 = fderiv ℝ g (p 1, p 2) (v 1, v 2) ∧ v 0 = fderiv ℝ g' (p 1, p 2) (v 1, v 2)}

end GenericMap

namespace ComplementaryLemmas
open GenericMap

/-- A single fold surface passes at `p` through an arc of singular values, the values of the
singularity with normal form `F`. In coordinates compatible with the projections the picture `S`,
with its fold surfaces `L ε`, is near `p` the graphic of `F` together with a graph `y₀ = g(y₁, y₂)`,
a piece of the surface `T` of index `ε₀`. In these coordinates the arc is the axis `y₀ = y₁ = 0`,
and the graph is transverse to it. If the arc is one of cusps, the graph is transverse to the
direction of the cusps in the time slice too. -/
def IsCrossedArcAt (R S : Set (Fin 3 → ℝ)) (L : SingularityType.fold.Index → Set (Fin 3 → ℝ))
    (p : Fin 3 → ℝ) (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (T : Set (Fin 3 → ℝ))
    (ε₀ : SingularityType.fold.Index) (isCusp : Prop) : Prop :=
  ∃ ψ, IsFlagChartAt ψ p ∧ ψ p = 0 ∧ ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = 0 ∧
    fderiv ℝ g 0 (0, 1) ≠ 0 ∧ (isCusp → fderiv ℝ g 0 (1, 0) ≠ 0) ∧ ∃ U ∈ 𝓝 p,
    ψ ⁻¹' {y | y 0 = g (y 1, y 2)} ∩ U ∩ R ⊆ T ∧
    S ∩ U ∩ R = ψ ⁻¹' (Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) F ∪
      {y | y 0 = g (y 1, y 2)}) ∩ U ∩ R ∧
    ∀ ε, L ε ∩ U ∩ R = ψ ⁻¹' (foldGraphic F ε ∪ {y | ε = ε₀ ∧ y 0 = g (y 1, y 2)}) ∩ U ∩ R

end ComplementaryLemmas

namespace GenericMap

/-- A graphic in `X × I`, a movie whose first and last pictures are the 2-dimensional graphics `ends`.
It consists of finitely many fold surfaces `sheet`, arcs `arc` of 2D Morse points and of cusps, and
points `point`, each with an index. The last label of a point is the swallowtail.

Around each arc and each point the picture is the graphic of its singularity, in coordinates
compatible with the projections `ℝ² × I → ℝ × I → I`; at a swallowtail the coordinates keep only the
orientations of the images of the projections. Everything is in general position: at most three fold
surfaces cross at a point, at most one passes through a point of an arc, and two of them are tangent
inside a time slice at finitely many points only, the inversion points, where the tangency has order
two and no third surface passes.

See more: standard textbooks
Convention: the source has the whole plane `X = univ`; other regions serve for graphics with boundary. A fold surface may cross itself. Its points on an arc, a point or the frontier of `X × I` are not required to be interior points of it. -/
structure Graphic3D (X : Set (Fin 2 → ℝ)) where
  Sheet : Type
  [fintypeSheet : Fintype Sheet]
  sheet : Sheet → Set (Fin 3 → ℝ)
  sheetIndex : Sheet → SingularityType.fold.Index
  Arc : Type
  [fintypeArc : Fintype Arc]
  arc : Arc → Set (Fin 3 → ℝ)
  arcLabel : Arc → SingularityType.morse2D.Index ⊕ SingularityType.cusp.Index
  point : Finset (Fin 3 → ℝ)
  pointLabel : point → Σ k, (Graphic3D.pointType k).Index
  ends : Fin 2 → Graphic2D X
  subset : (⋃ s, sheet s) ∪ (⋃ a, arc a) ∪ ↑point ⊆ prism X (Icc 0 1)
  sheet_isPreconnected : ∀ s, IsPreconnected (sheet s)
  arc_isPreconnected : ∀ a, IsPreconnected (arc a)
  sheet_isLocalGraph : ∀ s, ∀ p ∈ sheet s \ ⋃ a, arc a, ∃ (n : ℕ) (g : Fin n → ℝ × ℝ → ℝ),
    (∀ i, ContDiffAt ℝ ∞ (g i) (p 1, p 2)) ∧
    (∀ i j, i ≠ j → g i (p 1, p 2) = g j (p 1, p 2) →
      fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2)) ∧
    ∃ U ∈ 𝓝 p, sheet s ∩ U = (⋃ i, {q | q 0 = g i (q 1, q 2)}) ∩ U ∩ prism X (Icc 0 1)
  arc_isLocalGraph : ∀ a, ∀ p ∈ arc a, ∃ g : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ g (p 2) ∧
    ∃ U ∈ 𝓝 p, arc a ∩ U = {q | (q 0, q 1) = g (q 2)} ∩ U ∩ prism X (Icc 0 1)
  closure_sheet : ∀ s, closure (sheet s) ∩ prism X (Icc 0 1) ⊆ sheet s ∪ (⋃ a, arc a) ∪ ↑point
  closure_arc : ∀ a, closure (arc a) ∩ prism X (Icc 0 1) ⊆ arc a ∪ ↑point
  disjoint_arc : Pairwise fun a a' => Disjoint (arc a) (arc a')
  disjoint_point : Disjoint ((⋃ s, sheet s) ∪ ⋃ a, arc a) ↑point
  transverse : ∀ s s', s ≠ s' → ∀ p ∈ sheet s ∩ sheet s',
    tangentConeAt ℝ (sheet s) p ≠ tangentConeAt ℝ (sheet s') p
  transverse_branch : ∀ (p : Fin 3 → ℝ) (g g' : ℝ × ℝ → ℝ), IsLocalBranchAt sheet p g →
    IsLocalBranchAt sheet p g' → fderiv ℝ g (p 1, p 2) = fderiv ℝ g' (p 1, p 2) →
    ∃ U ∈ 𝓝 p, ∀ q ∈ U ∩ ⋃ s, sheet s, q 0 = g (q 1, q 2) ↔ q 0 = g' (q 1, q 2)
  transverse_arc : ∀ s a, ∀ p ∈ sheet s ∩ arc a, ComplementaryLemmas.IsCrossedArcAt (prism X (Icc 0 1))
    ((⋃ s, sheet s) ∪ (⋃ a, arc a) ∪ ↑point) (fun ε => ⋃ (s) (_ : sheetIndex s = ε), sheet s) p
    (Sum.elim SingularityType.morse2D.normalForm SingularityType.cusp.normalForm (arcLabel a))
    (sheet s) (sheetIndex s) (arcLabel a).isRight
  no_quadruple : ∀ (p : Fin 3 → ℝ) (g : Fin 4 → ℝ × ℝ → ℝ), (∀ i, IsLocalBranchAt sheet p (g i)) →
    ¬ Pairwise fun i j => fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2)
  finite_events : {p | ∃ g g', IsLocalBranchAt sheet p g ∧ IsLocalBranchAt sheet p g' ∧
    fderiv ℝ g (p 1, p 2) ≠ fderiv ℝ g' (p 1, p 2) ∧ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ v 2 = 0 ∧
      v 0 = fderiv ℝ g (p 1, p 2) (v 1, v 2) ∧ v 0 = fderiv ℝ g' (p 1, p 2) (v 1, v 2)}.Finite
  transverse_triple : ∀ (p : Fin 3 → ℝ) (g : Fin 3 → ℝ × ℝ → ℝ),
    (∀ i, IsLocalBranchAt sheet p (g i)) →
    (Pairwise fun i j => fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2)) →
    ∀ v : Fin 3 → ℝ, (∀ i, v 0 = fderiv ℝ (g i) (p 1, p 2) (v 1, v 2)) → v = 0
  nondegenerate_inversion : ∀ (p : Fin 3 → ℝ) (g g' : ℝ × ℝ → ℝ), IsLocalBranchAt sheet p g →
    IsLocalBranchAt sheet p g' → fderiv ℝ g (p 1, p 2) ≠ fderiv ℝ g' (p 1, p 2) →
    ∀ v : Fin 3 → ℝ, v ≠ 0 → v 2 = 0 → v 0 = fderiv ℝ g (p 1, p 2) (v 1, v 2) →
      v 0 = fderiv ℝ g' (p 1, p 2) (v 1, v 2) → (∃ b : ℝ → ℝ, ∃ U ∈ 𝓝 p,
        (∀ q ∈ U, q 0 = g (q 1, q 2) → q 0 = g' (q 1, q 2) → q 2 = b (q 1)) ∧
          deriv b (p 1) = 0 ∧ iteratedDeriv 2 b (p 1) ≠ 0) ∧
      ∀ h, IsLocalBranchAt sheet p h → fderiv ℝ h (p 1, p 2) = fderiv ℝ g (p 1, p 2) ∨
        fderiv ℝ h (p 1, p 2) = fderiv ℝ g' (p 1, p 2)
  arc_model : ∀ a, ∀ p ∈ arc a \ ⋃ s, sheet s, IsLocalModelAt (prism X (Icc 0 1))
    ((⋃ s, sheet s) ∪ (⋃ a, arc a) ∪ ↑point) (fun ε => ⋃ (s) (_ : sheetIndex s = ε), sheet s) p
    (Sum.elim SingularityType.morse2D.normalForm SingularityType.cusp.normalForm (arcLabel a))
  point_model : ∀ p : point, IsLocalModelAt (prism X (Icc 0 1))
    ((⋃ s, sheet s) ∪ (⋃ a, arc a) ∪ ↑point) (fun ε => ⋃ (s) (_ : sheetIndex s = ε), sheet s) p
    ((Graphic3D.pointType (pointLabel p).1).normalForm (pointLabel p).2)
    (if (pointLabel p).1 = 3 then ComplementaryLemmas.IsOrientedChartAt else IsFlagChartAt)
  point_interior : ∀ p ∈ point, p 2 ∈ Ioo 0 1
  ends_fold : ∀ (j : Fin 2) ε, {y | ![y 0, y 1, ((j : ℕ) : ℝ)] ∈
    ⋃ (s) (_ : sheetIndex s = ε), sheet s} = (ends j).foldLocus ε
  ends_morse : ∀ (j : Fin 2) i, {y | ![y 0, y 1, ((j : ℕ) : ℝ)] ∈
    ⋃ (a) (_ : arcLabel a = .inl i), arc a} = (ends j).morseLocus i
  ends_cusp : ∀ (j : Fin 2) i, {y | ![y 0, y 1, ((j : ℕ) : ℝ)] ∈
    ⋃ (a) (_ : arcLabel a = .inr i), arc a} = (ends j).cuspLocus i

attribute [instance] Graphic3D.fintypeSheet Graphic3D.fintypeArc

def RelativeGraphic2D (X : Set (Fin 2 → ℝ))
    (β : SingularityType.fold.Index → Finset (Fin 2 → ℝ)) :=
  {G : Graphic2D X // (∀ ε, G.foldLocus ε ∩ frontier X = ↑(β ε)) ∧
    Disjoint (↑G.morse ∪ ↑G.cusp) (frontier X) ∧
    (∀ c, ∀ p ∈ G.curve c ∩ frontier X,
      ¬ tangentConeAt ℝ (G.curve c) p ⊆ tangentConeAt ℝ (frontier X) p) ∧
    (∀ c c', c ≠ c' → Disjoint (G.curve c ∩ G.curve c') (frontier X)) ∧
    ∀ ε, ∀ p ∈ β ε, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      tangentConeAt ℝ (frontier X) p = ↑(ℝ ∙ v)}

def RelativeGraphic3D (X : Set (Fin 2 → ℝ)) (β : SingularityType.fold.Index → Set (Fin 3 → ℝ))
    (γ : SingularityType.morse2D.Index ⊕ SingularityType.cusp.Index → Finset (Fin 3 → ℝ)) :=
  {G : Graphic3D X // (∀ ε, (⋃ (s) (_ : G.sheetIndex s = ε), G.sheet s) ∩
      prism (frontier X) univ = β ε) ∧
    (∀ l, (⋃ (a) (_ : G.arcLabel a = l), G.arc a) ∩ prism (frontier X) univ = ↑(γ l)) ∧
    Disjoint (G.point : Set (Fin 3 → ℝ)) (prism (frontier X) univ) ∧
    (∀ p ∈ prism (frontier X) univ, ∀ g, IsLocalBranchAt G.sheet p g →
      ¬ {v : Fin 3 → ℝ | v 0 = fderiv ℝ g (p 1, p 2) (v 1, v 2)} ⊆
        tangentConeAt ℝ (prism (frontier X) univ) p) ∧
    (∀ a, ∀ p ∈ G.arc a ∩ prism (frontier X) univ,
      ¬ tangentConeAt ℝ (G.arc a) p ⊆ tangentConeAt ℝ (prism (frontier X) univ) p) ∧
    Disjoint (multijetEvents G.sheet G.arc) (prism (frontier X) univ) ∧
    (∀ j : Fin 2, ∃ (β' : SingularityType.fold.Index → Finset (Fin 2 → ℝ))
      (H : RelativeGraphic2D X β'), H.1 = G.ends j ∧
        ∀ ε, (β' ε : Set (Fin 2 → ℝ)) = {q | ![q 0, q 1, ((j : ℕ) : ℝ)] ∈ β ε}) ∧
    (∀ l, ∀ p ∈ γ l, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      tangentConeAt ℝ (frontier X) ![p 0, p 1] = ↑(ℝ ∙ v)) ∧
    ∀ p ∈ prism (frontier X) univ, ∀ g g', IsLocalBranchAt G.sheet p g →
      IsLocalBranchAt G.sheet p g' → fderiv ℝ g (p 1, p 2) ≠ fderiv ℝ g' (p 1, p 2) →
        ¬ {v : Fin 3 → ℝ | v 0 = fderiv ℝ g (p 1, p 2) (v 1, v 2) ∧
            v 0 = fderiv ℝ g' (p 1, p 2) (v 1, v 2)} ⊆
          tangentConeAt ℝ (prism (frontier X) univ) p}

/-- A movie move: a graphic over the unit square that is constant in time along the sides of the
square and has its elementary change at exactly one point. This is a labelled point, a triple
crossing, a fold surface passing through an arc, or an inversion point. In a generic movie no point
is of two of these kinds; here that is not asked for.

See more: standard textbooks
Convention: the source takes a small box around each critical time and place of a movie; here the box is the unit cube. -/
structure MovieMove extends Graphic3D (Icc 0 1) where
  product : ∀ y ∈ prism (frontier (Icc 0 1)) univ, ∀ t ∈ Icc (0 : ℝ) 1,
    (∀ s, y ∈ sheet s → Function.update y 2 t ∈ sheet s) ∧
      ∀ a, y ∈ arc a → Function.update y 2 t ∈ arc a
  event : ∃ p, ↑point ∪ multijetEvents sheet arc = {p}
  relative : ∃ (β : SingularityType.fold.Index → Set (Fin 3 → ℝ))
    (γ : SingularityType.morse2D.Index ⊕ SingularityType.cusp.Index → Finset (Fin 3 → ℝ))
    (H : RelativeGraphic3D (Icc 0 1) β γ), H.1 = toGraphic3D

structure ElementaryBordism where
  sign : ℤˣ
  lo : ℝ
  hi : ℝ
  lo_neg : lo < 0
  hi_pos : 0 < hi

namespace ElementaryBordism
variable (E : ElementaryBordism)

def morseFunction (x : ℝ) : ℝ := (E.sign : ℝ) * x ^ 2

def carrier : Set ℝ := E.morseFunction ⁻¹' Icc E.lo E.hi

def incoming : Set ℝ := E.morseFunction ⁻¹' {E.lo}
def outgoing : Set ℝ := E.morseFunction ⁻¹' {E.hi}

end ElementaryBordism

end GenericMap

end
