/-
One cut of a Seifert piece in space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Basic
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandCircle
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandDepth
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandLoops
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandPiece
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandTorsion
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CutMap
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Orders
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# One cut of a Seifert piece

Two matched levels with more than one torus are cut along matched bands.  The cut pieces are levels,
matched by the map of their frontiers, of one torus or of less depth, and their maps go back.

## Main results

* `LowDimensionalTopology.Tower.fibreOrders_seifertCut`: a cut keeps the exceptional orders.
* `LowDimensionalTopology.Tower.exists_cut_levels`: one step of the induction over Seifert pieces.
-/

open Set Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **A cut keeps the exceptional orders.** -/
theorem fibreOrders_seifertCut (hX : IsSeifertLevel t X h) (hb : IsSeifertBand X h β)
    {h₁ : ∀ x : seifertCut X β, FundamentalGroup (seifertCut X β) x}
    (hi : ∀ x, FundamentalGroup.map
      (⟨inclusion (sdiff_subset : seifertCut X β ⊆ X), continuous_inclusion _⟩ :
        C(seifertCut X β, X)) x (h₁ x) = h ⟨x.1, x.2.1⟩) :
    fibreOrders h₁ = fibreOrders h := by
  set f : C(seifertCut X β, X) :=
    ⟨inclusion (sdiff_subset : seifertCut X β ⊆ X), continuous_inclusion _⟩
  have hf : ∀ x a, FundamentalGroup.mapOfEq f (rfl : f x = f x) a = FundamentalGroup.map f x a :=
    fun x a => NormalSurfaces.SeifertClass.mapOfEq_rfl f a
  have hpath : IsPathConnected X := by
    have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hX.isConnected
    have := hX.isManifold.toOther.locallyPathConnectedSpace
    have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    exact isPathConnected_iff_pathConnectedSpace.2 this
  obtain ⟨x₁⟩ : Nonempty (seifertCut X β) :=
    (hb.isConnected_seifertCut hX.polyhedron.isCompact hX.isConnected).nonempty.to_subtype
  refine fibreOrders_eq_of_map f hX.isFibreClass hpath (fun x => (hf x _).trans (hi x))
    (fun x a b hab => hb.injective_map_seifertCut hX x (by rwa [hf, hf] at hab)) x₁
    fun a k hk ha => ?_
  obtain ⟨c, a₁, hca⟩ := hb.exists_conj_of_pow_mem hX x₁ hk a ha
  refine ⟨c⁻¹, a₁, ?_⟩
  rw [hf, hca]
  simp only [f]
  group

/-- **The sublevels of matched bands**: matched levels cut along matched bands are matched
levels with the orders of the first, and maps of the cut pieces go back. -/
theorem exists_matched_seifertCut {B N : ℕ} {X' : Set (EuclideanSpace ℝ (Fin 3))}
    {h' : ∀ x : X', FundamentalGroup X' x} {β' : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {g G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : IsSeifertLevel t X h)
    (hX' : IsSeifertLevel t X' h') (hN : HasPiecesOn N g (frontier X))
    (hm : IsSeifertMatched X h X' h' g) (hb : IsSeifertBand X h β) (hb' : IsSeifertBand X' h' β')
    (hends : ∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p)
    (hG : ∀ p ∈ seifertBandBox 1, G (β p) = β' p) (hP : IsPolyhedronWith B (seifertCut X β))
    (hP' : IsPolyhedronWith B (seifertCut X' β'))
    (hGB : HasPiecesOn B G (β '' seifertBandBox 1)) :
    ∃ (h₁ : ∀ x : seifertCut X β, FundamentalGroup (seifertCut X β) x)
      (h₁' : ∀ x : seifertCut X' β', FundamentalGroup (seifertCut X' β') x)
      (g₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel B (seifertCut X β) h₁ ∧ IsSeifertLevel B (seifertCut X' β') h₁' ∧
      HasPiecesOn (N + B) g₁ (frontier (seifertCut X β)) ∧
      IsSeifertMatched (seifertCut X β) h₁ (seifertCut X' β') h₁' g₁ ∧
      fibreOrders h₁ = fibreOrders h ∧
      ∀ (K : ℕ) (f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        HasPiecesOn K f₁ (seifertCut X β) → ContinuousOn f₁ (seifertCut X β) →
        BijOn f₁ (seifertCut X β) (seifertCut X' β') →
        EqOn f₁ g₁ (frontier (seifertCut X β)) →
        ∃ f, HasPiecesOn (K + B) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
          EqOn f g (frontier X) := by
  have hXc := hX.polyhedron.isCompact
  have hXc' := hX'.polyhedron.isCompact
  obtain ⟨g₁, hg₁N, hg₁c, hg₁b, hold, hside⟩ := exists_frontier_map_seifertCut hb hb' hXc hXc'
    hm.continuousOn hm.bijOn hends hG hN hGB
  obtain ⟨h₁, hh₁, hi⟩ :=
    hb.exists_isFibreClass_seifertCut hX (hb.isTopologicalManifold_seifertCut hX)
  obtain ⟨h₁', hh₁', hi'⟩ :=
    hb'.exists_isFibreClass_seifertCut hX' (hb'.isTopologicalManifold_seifertCut hX')
  have hX₁ : IsSeifertLevel B (seifertCut X β) h₁ :=
    ⟨hP, hb.isConnected_seifertCut hXc hX.isConnected, hb.isIrreducible_seifertCut hX,
      hb.isTopologicalManifold_seifertCut hX, hb.tori_seifertCut hX, hh₁⟩
  have hX₁' : IsSeifertLevel B (seifertCut X' β') h₁' :=
    ⟨hP', hb'.isConnected_seifertCut hXc' hX'.isConnected, hb'.isIrreducible_seifertCut hX',
      hb'.isTopologicalManifold_seifertCut hX', hb'.tori_seifertCut hX', hh₁'⟩
  obtain ⟨hpull, hpush⟩ := exists_circle_seifertCut hX hX' hm hb hb' hends hold hside
  have hm₁ : IsSeifertMatched (seifertCut X β) h₁ (seifertCut X' β') h₁' g₁ :=
    ⟨hg₁c, hg₁b, exists_fibre_loops_seifertCut hX hX' hm hb hb' hends hold hside hi hi', hpull,
      hpush, by rw [fibreOrders_seifertCut hX hb hi, fibreOrders_seifertCut hX' hb' hi', hm.orders]⟩
  exact ⟨h₁, h₁', g₁, hX₁, hX₁', hg₁N, hm₁, fibreOrders_seifertCut hX hb hi,
    fun _ _ hf hfc hfb hfe =>
      exists_pieces_of_seifertCut hb hb' hXc hends hG hGB hold hside hf hfc hfb hfe⟩

/-- **One cut.**  `hband`: two matched levels with more than one torus have, for some matched
fibres, matched bands, bounded with height `c`.  Then they have matched sublevels of one torus or
of less depth, bounded with height `c + 2`, whose maps go back. -/
theorem exists_cut_levels {c : ℕ}
    (hband : ∀ (t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → ¬ IsConnected (frontier X) →
      let B := iteratedExp c (t + N + 10)
      ∃ (h₂ : ∀ x : X, FundamentalGroup X x) (h₂' : ∀ x : X', FundamentalGroup X' x)
        (β β' : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        IsSeifertLevel t X h₂ ∧ IsSeifertLevel t X' h₂' ∧ IsSeifertMatched X h₂ X' h₂' g ∧
        IsSeifertBand X h₂ β ∧ IsSeifertBand X' h₂' β' ∧
        (∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) ∧
        (∀ p ∈ seifertBandBox 1, G (β p) = β' p) ∧
        IsPolyhedronWith B (seifertCut X β) ∧ IsPolyhedronWith B (seifertCut X' β') ∧
        HasPiecesOn B G (β '' seifertBandBox 1))
    (d t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3))) (h : ∀ x : X, FundamentalGroup X x)
    (X' : Set (EuclideanSpace ℝ (Fin 3))) (h' : ∀ x : X', FundamentalGroup X' x)
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hX : IsSeifertLevel t X h)
    (hX' : IsSeifertLevel t X' h') (hN : HasPiecesOn N g (frontier X))
    (hm : IsSeifertMatched X h X' h' g) (hd : HasDepthLE X d) (hnc : ¬ IsConnected (frontier X)) :
    ∃ (t₁ N₁ : ℕ) (X₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (h₁ : ∀ x : X₁, FundamentalGroup X₁ x) (X₁' : Set (EuclideanSpace ℝ (Fin 3)))
      (h₁' : ∀ x : X₁', FundamentalGroup X₁' x)
      (g₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      t₁ + N₁ + 10 ≤ iteratedExp (c + 2) (t + N + 10) ∧ IsSeifertLevel t₁ X₁ h₁ ∧
      IsSeifertLevel t₁ X₁' h₁' ∧ HasPiecesOn N₁ g₁ (frontier X₁) ∧
      IsSeifertMatched X₁ h₁ X₁' h₁' g₁ ∧
      (IsConnected (frontier X₁) ∨ ∃ e < d, HasDepthLE X₁ e) ∧
      ∀ (K : ℕ) (f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        HasPiecesOn K f₁ X₁ → ContinuousOn f₁ X₁ → BijOn f₁ X₁ X₁' →
        EqOn f₁ g₁ (frontier X₁) →
        ∃ f, HasPiecesOn (K + iteratedExp (c + 2) (t + N + 10)) f X ∧ ContinuousOn f X ∧
          BijOn f X X' ∧ EqOn f g (frontier X) := by
  -- the levels go on with the fibres of the bands
  obtain ⟨h, h', β, β', G, hX, hX', hm, hb, hb', hends, hG, hP, hP', hGB⟩ :=
    hband t N X h X' h' g hX hX' hN hm hnc
  set x := t + N + 10 with hx
  set B := iteratedExp c x with hBdef
  obtain ⟨h₁, h₁', g₁, hX₁, hX₁', hg₁N, hm₁, -, hback⟩ :=
    exists_matched_seifertCut hX hX' hN hm hb hb' hends hG hP hP' hGB
  have hxB : x ≤ B := self_le_iteratedExp c x
  have hB₁ : 2 * B ≤ iteratedExp (c + 1) x := two_mul_iteratedExp_le c (by omega)
  have hB₂ : 2 * iteratedExp (c + 1) x ≤ iteratedExp (c + 2) x :=
    two_mul_iteratedExp_le (c + 1) (by omega)
  refine ⟨B, N + B, seifertCut X β, h₁, seifertCut X' β', h₁', g₁, by omega, hX₁, hX₁', hg₁N, hm₁,
    hb.exists_depth_seifertCut hX hX₁ hd, fun K f₁ hf hfc hfb hfe => ?_⟩
  obtain ⟨f, hf', hrest⟩ := hback K f₁ hf hfc hfb hfe
  exact ⟨f, hf'.mono (by omega), hrest⟩

end LowDimensionalTopology.Tower
