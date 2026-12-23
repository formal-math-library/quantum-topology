import Canon.Bridge.Proofs.Kirby.Invariants
import Canon.Bridge.Proofs.Kirby.MoveTranslation
import Canon.Kirby.Proofs.FennRourke
import Canon.Kirby.Proofs.Kirby
import Canon.Kirby.Proofs.LickorishWallace
import Canon.Kirby.Statements

/-!
# Invariants of 3-manifolds and invariants of framed links: proof
-/

open scoped Manifold ContDiff
open Metric Relation

namespace Kirby

/-- Invariants of closed connected oriented 3-manifolds are the functions of framed links
invariant under isotopy and Kirby moves, or under isotopy and Fenn–Rourke moves.

Route: every manifold has a presentation, the theorem of Lickorish and Wallace
(`Kirby.exists_isSurgery_proved`), and two framed links give homeomorphic manifolds exactly when
they are joined by moves of either kind, the theorems of Kirby and of Fenn and Rourke
(`Kirby.exists_homeomorphPreserves_iff_equivalent_proved`,
`Kirby.exists_homeomorphPreserves_iff_fennRourkeEquivalent_proved`), so evaluation on results of
surgery is a bijection (`Kirby.exists_invariants_equiv`). For links in space the chain of moves is
taken from the same theorems for framed links of period one, so that it stays in space:
`Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isFennRourkeEquivalent`,
`Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`. -/
theorem exists_invariants_equiv_link_invariants_proved (k : Type*) :
    let LinkS : ℕ → Type := fun n =>
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n
    let LinkR : ℕ → Type := fun n => Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n
    let Fun :=
      ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M], Manifold.Orientation (𝓡∂ 3) M → k
    let Inv := {τ : Fun //
      ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
        (M' : Type) [TopologicalSpace M'] [T2Space M']
        [SecondCountableTopology M'] [ChartedSpace (EuclideanHalfSpace 3) M']
        [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [BoundarylessManifold (𝓡∂ 3) M']
        [ConnectedSpace M'] (o' : Manifold.Orientation (𝓡∂ 3) M') (h : M ≃ₜ M'),
        o.HomeomorphPreserves o' h → τ M o = τ M' o'}
    let SurgS : (∀ n, LinkS n → k) → Fun → Prop := fun σ τ =>
      ∀ (n : ℕ) (L : LinkS n) (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M),
        IsSurgery L M o → σ n L = τ M o
    let SurgR : (∀ n, LinkR n → k) → Fun → Prop := fun σ τ =>
      ∀ (n : ℕ) (L : LinkR n) (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M),
        IsSurgery L.toSphere M o → σ n L = τ M o
    let KirbyS := {σ : ∀ n, LinkS n → k //
      (∀ (m n : ℕ) (L : LinkS m) (L' : LinkS n), L.IsotopicB L' → σ m L = σ n L') ∧
        ∀ (m n : ℕ) (L : LinkS m) (L' : LinkS n), IsMove L L' → σ m L = σ n L'}
    let FennS := {σ : ∀ n, LinkS n → k //
      (∀ (m n : ℕ) (L : LinkS m) (L' : LinkS n), L.IsotopicB L' → σ m L = σ n L') ∧
        ∀ (m n : ℕ) (L : LinkS m) (L' : LinkS n), IsFennRourkeMove L L' → σ m L = σ n L'}
    let KirbyR := {σ : ∀ n, LinkR n → k //
      (∀ (m n : ℕ) (L : LinkR m) (L' : LinkR n), L.IsotopicB L' → σ m L = σ n L') ∧
        ∀ (m n : ℕ) (L : LinkR m) (L' : LinkR n),
          IsMove L.toSphere L'.toSphere → σ m L = σ n L'}
    let FennR := {σ : ∀ n, LinkR n → k //
      (∀ (m n : ℕ) (L : LinkR m) (L' : LinkR n), L.IsotopicB L' → σ m L = σ n L') ∧
        ∀ (m n : ℕ) (L : LinkR m) (L' : LinkR n),
          IsFennRourkeMove L.toSphere L'.toSphere → σ m L = σ n L'}
    (∀ (n : ℕ) (L : LinkS n), ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : SecondCountableTopology M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
        (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : BoundarylessManifold (𝓡∂ 3) M)
        (_ : ConnectedSpace M) (o : Manifold.Orientation (𝓡∂ 3) M), IsSurgery L M o) ∧
    (∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M),
        (∃ (n : ℕ) (L : LinkS n), IsSurgery L M o) ∧
        (∃ (n : ℕ) (L : LinkR n), IsSurgery L.toSphere M o) ∧
        (∀ (σ : KirbyS) (m n : ℕ) (L : LinkS m) (L' : LinkS n),
          IsSurgery L M o → IsSurgery L' M o → σ.1 m L = σ.1 n L') ∧
        (∀ (σ : FennS) (m n : ℕ) (L : LinkS m) (L' : LinkS n),
          IsSurgery L M o → IsSurgery L' M o → σ.1 m L = σ.1 n L') ∧
        (∀ (σ : KirbyR) (m n : ℕ) (L : LinkR m) (L' : LinkR n),
          IsSurgery L.toSphere M o → IsSurgery L'.toSphere M o → σ.1 m L = σ.1 n L') ∧
        ∀ (σ : FennR) (m n : ℕ) (L : LinkR m) (L' : LinkR n),
          IsSurgery L.toSphere M o → IsSurgery L'.toSphere M o → σ.1 m L = σ.1 n L') ∧
    (∃ e : Inv ≃ KirbyS, (∀ τ, SurgS (e τ).1 τ.1) ∧ ∀ σ, SurgS σ.1 (e.symm σ).1) ∧
    (∃ e : Inv ≃ FennS, (∀ τ, SurgS (e τ).1 τ.1) ∧ ∀ σ, SurgS σ.1 (e.symm σ).1) ∧
    (∃ e : Inv ≃ KirbyR, (∀ τ, SurgR (e τ).1 τ.1) ∧ ∀ σ, SurgR σ.1 (e.symm σ).1) ∧
    ∃ e : Inv ≃ FennR, (∀ τ, SurgR (e τ).1 τ.1) ∧ ∀ σ, SurgR σ.1 (e.symm σ).1 := by
  intro LinkS LinkR Fun Inv SurgS SurgR KirbyS FennS KirbyR FennR
  obtain ⟨hwK, heKS, heKR⟩ := exists_invariants_equiv_sphere_space k
    (Mv := fun L L' => IsMove L L')
    (fun _ _ _ _ h h' => h.areOrientedHomeomorphic_iff_isKirbyEquivalent h')
    (fun _ _ _ _ a b h => h.eqvGen_isMove a b)
    exists_isSurgery_proved exists_homeomorphPreserves_iff_equivalent_proved.2
  obtain ⟨hwF, heFS, heFR⟩ := exists_invariants_equiv_sphere_space k
    (Mv := fun L L' => IsFennRourkeMove L L')
    (fun _ _ _ _ h h' => h.areOrientedHomeomorphic_iff_isFennRourkeEquivalent h')
    (fun m n F G a b h => eqvGen_of_spatial_isFennRourkeMove a b h)
    exists_isSurgery_proved fun m n L L' M _ _ _ _ _ _ _ _ o M' _ _ _ _ _ _ _ _ o' hM hM' =>
      (exists_homeomorphPreserves_iff_fennRourkeEquivalent_proved.2 m n L L' M o M' o'
        hM hM').trans fennRourkeEquivalent_iff_eqvGen
  refine ⟨exists_homeomorphPreserves_iff_equivalent_proved.1, fun M _ _ _ _ _ _ _ _ o => ?_,
    heKS, heFS, heKR, heFR⟩
  obtain ⟨n, L, hL⟩ := exists_isSurgery_proved M o
  obtain ⟨hKS, hKR⟩ := hwK M o
  obtain ⟨hFS, hFR'⟩ := hwF M o
  exact ⟨⟨n, L, hL⟩, exists_isSurgery_toSphere hL, hKS, hFS, hKR, hFR'⟩

end Kirby
