/-
The surfaces used in the uniqueness of large Seifert fibrations up to isotopy.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Topological
import Canon.Lemmas.Manifold3.SeifertFibred.Tubes
import Canon.Manifold3.FibredTube
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Crossing

/-!
# Systems of vertical annuli outside a common tube

Outside a fibred tube about a regular fibre a Seifert fibration has finitely many bands of fibres
whose middles cut the outside into fibred solid tori. For two fibrations with a common tube the
middles of one system are moved until they meet those of the other in fibres of both.

## Main definitions

* `Manifold3.SeifertIsotopy.IsCommonTube`
* `Manifold3.SeifertIsotopy.TorusSystem`, `Manifold3.SeifertIsotopy.IsRadialSystem`
* `Manifold3.SeifertIsotopy.IsEssentialCrossing`, `Manifold3.SeifertIsotopy.IsEssentialPosition`,
  `Manifold3.SeifertIsotopy.IsLevelPosition`
-/

open Set Function Topology Metric
open scoped unitInterval

noncomputable section

namespace Manifold3

namespace SeifertIsotopy

variable {M : Type} [TopologicalSpace M] {S S' : SeifertFibration M}

/-- The two tubes have one parametrisation and one model, their core is a regular fibre, and
they are the closed parts of one open tube of both fibrations. -/
structure IsCommonTube (T : S.FibredTube) (T' : S'.FibredTube) : Prop where
  /-- The tubes have one parametrisation. -/
  toFun_eq : T'.toFun = T.toFun
  /-- The tubes have one twist. -/
  p_eq : T'.p = T.p
  /-- The tubes have one multiplicity. -/
  α_eq : T'.α = T.α
  /-- The core is regular. -/
  regular : T.α = 1
  /-- The tubes extend to one open tube of both fibrations. -/
  extend : ∃ φ : ℂ × Circle → M, S.IsTube T.p 1 φ ∧ S'.IsTube T.p 1 φ ∧
    ∀ a, T.toFun a = φ ((a.1 : ℂ), a.2)

/-- Bands of fibres outside an open fibred tube, and fibred solid tori into which their middles
cut the outside. -/
structure TorusSystem (S : SeifertFibration M) (T : S.FibredTube) where
  /-- The number of bands. -/
  annuli : ℕ
  /-- The bands. -/
  band : Fin annuli → (Circle × I) × ℝ → (T.openPartᶜ : Set M)
  /-- Each band is a product neighbourhood of a proper annulus. -/
  isBand_band : ∀ i, NormalSurfaces.AnnulusCut.IsBand (band i)
  /-- The bands are disjoint. -/
  disjoint_band : Pairwise fun i j => Disjoint (range (band i)) (range (band j))
  /-- The circles of the bands are fibres. -/
  fibre_band : ∀ i t s, (range fun z => (band i ((z, t), s) : M)) ∈ S.fibres.classes
  /-- The number of solid tori. -/
  pieces : ℕ
  /-- The solid tori. -/
  piece : Fin pieces → S.FibredTube
  /-- The solid tori lie outside the tube. -/
  piece_subset : ∀ j, range (piece j).toFun ⊆ T.openPartᶜ
  /-- The solid tori cover the outside. -/
  cover : T.openPartᶜ ⊆ ⋃ j, range (piece j).toFun
  /-- The solid tori are open off the middles and the tube. -/
  openPart_subset : ∀ j, (piece j).openPart ⊆
    (range T.toFun ∪ ⋃ i, range fun a => (band i (a, 0) : M))ᶜ
  /-- The solid tori end on the middles and the tube. -/
  frontier_subset : ∀ j, range (piece j).toFun \ (piece j).openPart ⊆
    range T.toFun ∪ ⋃ i, range fun a => (band i (a, 0) : M)
  /-- Two solid tori meet on the middles alone. -/
  inter_subset : Pairwise fun j k => range (piece j).toFun ∩ range (piece k).toFun ⊆
    ⋃ i, range fun a => (band i (a, 0) : M)

namespace TorusSystem

variable {T : S.FibredTube}

/-- The middles of the bands. -/
def frame (A : TorusSystem S T) : Set M := ⋃ i, range fun a => (A.band i (a, 0) : M)

/-- The circle at the height `t` of the middle of a band. -/
def level (A : TorusSystem S T) (i : Fin A.annuli) (t : I) : Set M :=
  range fun z => (A.band i ((z, t), 0) : M)

end TorusSystem

/-- Near their rims the bands of the system are unions of the fibres of the open tube `φ` over
radial segments beyond the unit circle. -/
def IsRadialSystem {T : S.FibredTube} (φ : ℂ × Circle → M) (A : TorusSystem S T) : Prop :=
  ∀ i, ∃ ε > 0, ∃ a b : ℝ → Circle, IsOpenEmbedding a ∧ IsOpenEmbedding b ∧ ∀ z (t : I) s,
    ((t : ℝ) ≤ ε →
      S.fibres (φ (((1 + (t : ℝ) : ℝ) : ℂ) * (a s : ℂ), 1)) (A.band i ((z, t), s))) ∧
    (1 - ε ≤ (t : ℝ) →
      S.fibres (φ (((2 - (t : ℝ) : ℝ) : ℂ) * (b s : ℂ), 1)) (A.band i ((z, t), s)))

/-- The point of the segment from `a` to `b` with parameter `s`. -/
def between (a b s : I) : I :=
  ⟨(1 - (s : ℝ)) * a + s * b, convex_Icc 0 1 a.2 b.2 (sub_nonneg.2 s.2.2) s.2.1 (by ring)⟩

variable {T : S.FibredTube} {T' : S'.FibredTube}

/-- Two sets cross in `O` in circles that are null-homotopic in neither, and meet nowhere else. -/
structure IsEssentialCrossing (F G O : Set M) : Prop where
  /-- The sets cross. -/
  crossing : Nonempty (Canon.Crossing F G O)
  /-- They meet in `O` alone. -/
  inter_subset : F ∩ G ⊆ O
  /-- The common points lie on circles. -/
  circle : ∀ p ∈ F ∩ G, ∃ γ : C(Circle, M), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ F ∩ G
  /-- A circle of the common points is null-homotopic in neither set. -/
  not_nullhomotopic : ∀ γ : C(Circle, (F ∩ G : Set M)), Injective γ →
    ¬ ((⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ :
        C((F ∩ G : Set M), F)).comp γ).Nullhomotopic ∧
    ¬ ((⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
        C((F ∩ G : Set M), G)).comp γ).Nullhomotopic

/-- The frame of `B` and the moved frame of `A` cross outside the tube in circles that are
essential in both. -/
abbrev IsEssentialPosition (A : TorusSystem S' T') (B : TorusSystem S T) (h : M ≃ₜ M) : Prop :=
  IsEssentialCrossing B.frame (h '' A.frame) (range T.toFun)ᶜ

/-- The moved bands of `A` have finitely many levels that are fibres of `S`, and between
neighbouring ones they are proper annuli with bands in the solid tori of `B`. -/
def IsLevelPosition (A : TorusSystem S' T') (B : TorusSystem S T) (h : M ≃ₜ M) : Prop :=
  ∀ i, ∃ (n : ℕ) (t : Fin (n + 2) → I), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
    (∀ k, h '' A.level i (t k) ∈ S.fibres.classes) ∧
    ∃ (j : Fin (n + 1) → Fin B.pieces)
      (c : (k : Fin (n + 1)) → (Circle × I) × ℝ → range (B.piece (j k)).toFun),
      (∀ k, NormalSurfaces.AnnulusCut.IsBand (c k)) ∧
      (∀ k z s, (c k ((z, s), 0) : M) =
        h (A.band i ((z, between (t k.castSucc) (t k.succ) s), 0))) ∧
      ∀ k : Fin n, j k.castSucc ≠ j k.succ

end SeifertIsotopy

end Manifold3
