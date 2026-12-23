/-
Bounded maps between solid tori extending a map of their frontiers.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ClassTorus
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Level
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.FlatRim
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.MarkedPiece
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.MeridianDisc
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.MeridianImage
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.SideCells
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.SideMatch
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Entry
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Triangulated
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces

/-!
# Maps between compressible pieces with tori as frontiers

Let `g` be a map with boundedly many pieces between the frontiers of two compressible irreducible
pieces of space with tori as frontiers, along which the maps to the circle pull back.  A flat
meridian disc of the first piece has bounded numbers, so its rim goes to a polygon of bounded size
on the second frontier.  That polygon misses a flat meridian disc of the second piece with bounded
numbers, whose rim comes back to a polygon that misses the first disc.  Each disc and the polygon
from the other side cut their piece into two balls, and coning extends `g` over them.

## Main results

* `LowDimensionalTopology.Tower.exists_pieces_of_compressible`: **the extension**.
* `LowDimensionalTopology.Tower.exists_pieces_solid_torus`: the extension for matched Seifert levels with
  one torus.

This file contains auxiliary lemmas only.
-/

open Set Metric Function Topology Diagram NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open Manifold3 NormalSurfaces.Haken.Hierarchy NormalSurfaces.Haken

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A flat disc off marked lines, with its rim as a loop that dies in the piece. -/
theorem exists_disc_with_rim {X : Set Space3} {d : ℕ × List (List ℕ)}
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Space3} {z : List (ℕ × ℕ)} (hd : IsTetrahedronList d)
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hplace : tetrahedraSpace d = ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4))
    (hP : InjOn P (tetrahedraSpace d)) (himg : P '' tetrahedraSpace d = X)
    (hXc : IsCompact X) (hconn : IsConnected X) (hman : TopManifold.IsTopologicalManifold 3 X)
    (hirr : Manifold3.IsIrreducible X) (htorus : Nonempty (frontier X ≃ₜ Circle × Circle))
    (hz : P '' (avoidedLines (d.1 + 1) z ∩ tetrahedraSpace d) ⊆ frontier X)
    {γ : C(Circle, frontier X)}
    (hγz : ∀ t, (γ t : Space3) ∉ P '' (avoidedLines (d.1 + 1) z ∩ tetrahedraSpace d))
    (hγ : ¬ γ.Nullhomotopic) {γX : C(Circle, X)} (hγX : ∀ t, (γX t : Space3) = γ t)
    (hnull : γX.Nullhomotopic) :
    ∃ x : Fin (tetraList d).length × Fin 10 → ℕ, IsLabelledNumbers V x ∧
      (∀ i, x i ≤ 2 ^ (20 * ((tetraList d).length + 1))) ∧ IsEssentialDisc (flatSet V x) ∧
      Disjoint (P '' (avoidedLines (d.1 + 1) z ∩ tetrahedraSpace d))
        (P '' placedBand V x {0}) ∧
      ∃ δ : C(Circle, frontier X), Injective δ ∧
        (range fun s => (δ s : Space3)) = frontier X ∩ P '' placedBand V x {0} ∧
        ¬ δ.Nullhomotopic ∧
        ∃ δX : C(Circle, X), δX.Nullhomotopic ∧ ∀ s, (δX s : Space3) = δ s := by
  obtain ⟨x, hx, hle, hess, hdisj⟩ :=
    exists_flat_disc_off hd hV hplace hP himg hXc hconn hman hirr hz hγz hγ hγX hnull
  have hsub := placedBand_subset_tetrahedraSpace x hplace
  rw [flatSet_eq_preimage_placedBand, Subtype.image_preimage_coe, inter_eq_right.2 hsub] at hdisj
  obtain ⟨-, Φ, hΦ⟩ := exists_homeomorph_of_triangulation hplace hP himg
  obtain ⟨j, δ, hjc, hji, hjD, hjf, hδj, hδ⟩ :=
    exists_rim_of_flat Φ hΦ hXc.isClosed hman htorus hsub hess
  have hjX : ∀ a, j a ∈ X := fun a => himg ▸ image_mono hsub (hjD ▸ mem_range_self a)
  refine ⟨x, hx, hle, hess, hdisj, δ, fun a b hab => ?_, ?_, hδ,
    ⟨fun s => ⟨j ⟨s, sphere_subset_closedBall s.2⟩, hjX _⟩, by fun_prop⟩,
    nullhomotopic_of_disc ⟨fun a => ⟨j a, hjX a⟩, hjc.subtype_mk _⟩ (fun _ => rfl),
    fun s => (hδj s).symm⟩
  · have h := congrArg (fun w : frontier X => (w : Space3)) hab
    simp only [hδj] at h
    exact Subtype.ext (congrArg (fun a : closedBall (0 : ℂ) 1 => (a : ℂ)) (hji h))
  · ext a
    rw [← hjD]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(δ s).2, _, (hδj s).symm⟩
    · rintro ⟨ha, ζ, rfl⟩
      exact ⟨⟨ζ, mem_sphere_zero_iff_norm.2 ((hjf ζ).1 ha)⟩, hδj _⟩

variable {y k : ℕ}

/-- A small number is below every tower of positive height over a number from ten on. -/
private theorem small_le_iteratedExp {c : ℕ} (hy : 10 ≤ y) (hc : c ≤ 1024) (hk : 1 ≤ k) :
    c ≤ iteratedExp k y :=
  (hc.trans (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hy))).trans
    (iteratedExp_le_iteratedExp (j := 1) hk le_rfl)

/-- The numbers, weight and rim of a flat disc under towers. -/
theorem disc_bounds {L : ℕ} (hy : 10 ≤ y) (hk : 1 ≤ k) (hL : L ≤ iteratedExp k y) :
    2 ^ (20 * (L + 1)) ≤ iteratedExp (k + 4) y ∧
    10 * 2 ^ (20 * (L + 1)) ≤ iteratedExp (k + 6) y ∧
    L * (112 * (2 ^ (20 * (L + 1)) * (6 + 128 * 200 ^ 12 + 2) ^ 12)) ≤
      iteratedExp (k + 10) y := by
  have hy0 : 0 < y := by omega
  have hsmall : ∀ c, c ≤ 1024 → ∀ {j}, 1 ≤ j → c ≤ iteratedExp j y := fun c hc j hj =>
    small_le_iteratedExp hy hc hj
  have h1 : 2 ^ (20 * (L + 1)) ≤ iteratedExp (k + 4) y := by
    rw [iteratedExp_succ, Nat.mul_succ]
    exact Nat.pow_le_pow_right two_pos
      (iteratedExp_linear_le hy0 (hsmall 20 (by norm_num) hk) hL (hsmall 20 (by norm_num) hk))
  have hC : (6 + 128 * 200 ^ 12 + 2) ^ 12 ≤ iteratedExp 5 y :=
    iteratedExp_pow_le hy0 ((by norm_num : 6 + 128 * 200 ^ 12 + 2 ≤ 2 ^ 128).trans
      (Nat.pow_le_pow_right two_pos (hsmall 128 (by norm_num) le_rfl)))
      (hsmall 12 (by norm_num) (by norm_num))
  refine ⟨h1, iteratedExp_mul_le hy0 (hsmall 10 (by norm_num) (by omega)) h1,
    iteratedExp_mul_le (k := k + 8) hy0
      (hL.trans (iteratedExp_le_iteratedExp (by omega) le_rfl))
      (iteratedExp_mul_le (k := k + 6) hy0 (hsmall 112 (by norm_num) (by omega))
        (iteratedExp_mul_le hy0 h1
          (hC.trans (iteratedExp_le_iteratedExp (by omega) le_rfl))))⟩

/-- The size of an image polyhedron under towers. -/
theorem image_bound {K n : ℕ} (hy : 10 ≤ y) (hk : 1 ≤ k) (hK : K ≤ iteratedExp k y)
    (hn : n ≤ iteratedExp k y) : (6 * K ^ 2 + 128 * n + 2) ^ 12 ≤ iteratedExp (k + 12) y := by
  have hy0 : 0 < y := by omega
  have hsmall : ∀ c, c ≤ 1024 → ∀ {j}, 1 ≤ j → c ≤ iteratedExp j y := fun c hc j hj =>
    small_le_iteratedExp hy hc hj
  refine iteratedExp_pow_le (k := k + 9) hy0 ?_ (hsmall 12 (by norm_num) (by omega))
  refine le_trans (le_of_eq (by ring))
    (iteratedExp_linear_le (k := k + 6) hy0 (hsmall 1 (by norm_num) (by omega))
      (iteratedExp_linear_le hy0 (hsmall 6 (by norm_num) (by omega))
        (iteratedExp_pow_le hy0 hK (hsmall 2 (by norm_num) hk))
        ((iteratedExp_mul_le hy0 (hsmall 128 (by norm_num) hk) hn).trans
          (iteratedExp_le_iteratedExp (j := k + 2) (k := k + 3) (by omega) le_rfl)))
      (hsmall 2 (by norm_num) (by omega)))

/-- **The extension.**  A map with boundedly many pieces of the frontiers of two compressible
irreducible pieces of space with tori as frontiers, along which the maps to the circle pull back,
extends to a map of the pieces with boundedly many pieces. -/
theorem exists_pieces_of_compressible
    (hball : ∀ (t : ℕ) (C : Set Space3), IsPolyhedronWith t C → IsConnected C →
      (interior C).Nonempty → Nonempty (frontier C ≃ₜ sphere (0 : Space3) 1) →
      ∃ (h : Space3 ≃ₜ Space3) (c : AffineBasis (Fin 4) ℝ Space3),
        HasPieces (iteratedExp 30 (t + 30)) h ∧
          h '' frontier C = frontier (convexHull ℝ (range c)))
    {t N : ℕ} {X X' : Set Space3} {g : Space3 → Space3}
    (hX : IsPolyhedronWith t X) (hX' : IsPolyhedronWith t X')
    (hconn : IsConnected X) (hconn' : IsConnected X')
    (hman : TopManifold.IsTopologicalManifold 3 X) (hman' : TopManifold.IsTopologicalManifold 3 X')
    (hirr : Manifold3.IsIrreducible X) (hirr' : Manifold3.IsIrreducible X')
    (htorus : Nonempty (frontier X ≃ₜ Circle × Circle))
    (htorus' : Nonempty (frontier X' ≃ₜ Circle × Circle))
    (hcomp : ∃ γ : C(Circle, frontier X), ¬ γ.Nullhomotopic ∧
      ∃ γX : C(Circle, X), γX.Nullhomotopic ∧ ∀ z, (γX z : Space3) = γ z)
    (hcomp' : ∃ γ : C(Circle, frontier X'), ¬ γ.Nullhomotopic ∧
      ∃ γX : C(Circle, X'), γX.Nullhomotopic ∧ ∀ z, (γX z : Space3) = γ z)
    (hg : HasPiecesOn N g (frontier X)) (hgc : ContinuousOn g (frontier X))
    (hgb : BijOn g (frontier X) (frontier X'))
    (hpull : ∀ F' : C(X', Circle), ∃ F : C(X, Circle), ∀ (x : X) (x' : X'),
      (x : Space3) ∈ frontier X → (x' : Space3) = g x → F x = F' x') :
    ∃ f, HasPiecesOn (iteratedExp 400 (t + N + 10)) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
      EqOn f g (frontier X) := by
  set y := t + N + 10 with hy_def
  have hy : 10 ≤ y := by omega
  have hy0 : 0 < y := by omega
  have hreg := subset_closure_interior_of_manifold hman
  have hreg' := subset_closure_interior_of_manifold hman'
  have hint : ∀ {Z : Set Space3}, IsConnected Z → Z ⊆ closure (interior Z) →
      (interior Z).Nonempty := fun hZ hZr => closure_nonempty_iff.1 (hZ.nonempty.mono hZr)
  have hfc : IsCompact (frontier X) :=
    hX.isCompact.of_isClosed_subset isClosed_frontier hX.isClosed.frontier_subset
  obtain ⟨G, hG⟩ := exists_homeomorph_of_bijOn hfc hgc hgb
  let G' : C(frontier X, frontier X') := G
  let Gi : C(frontier X', frontier X) := G.symm
  have hGnull : ∀ {α : C(Circle, frontier X)}, ¬ α.Nullhomotopic →
      ¬ (G'.comp α).Nullhomotopic := fun {α} hα h => hα (by
    convert h.comp_right Gi using 1
    exact ContinuousMap.ext fun s => (G.symm_apply_apply (α s)).symm)
  have hGinull : ∀ {α : C(Circle, frontier X')}, ¬ α.Nullhomotopic →
      ¬ (Gi.comp α).Nullhomotopic := fun {α} hα h => hα (by
    convert h.comp_right G' using 1
    exact ContinuousMap.ext fun s => (G.apply_symm_apply (α s)).symm)
  -- a disc of the first piece
  obtain ⟨d, V, P, hd, hlen, -, hV, -, hplace, hP, himg, hfront, -⟩ :=
    exists_triangulated_piece hX (hasPiecesOn_affine (AffineMap.const ℝ Space3 (0 : ℝ)) X)
      continuous_const.continuousOn hreg
  have hL : (tetraList d).length ≤ iteratedExp 2 y := by
    refine hlen.trans (le_trans (le_of_eq ?_) (((Nat.le_add_right _ 10).trans
      (polyhedron_size_le_iteratedExp t)).trans (iteratedExp_mono_right 2 (by omega))))
    simp
  have hlines : P '' (avoidedLines (d.1 + 1) [] ∩ tetrahedraSpace d) = ∅ := by
    simp [avoidedLines]
  obtain ⟨γ₀, hγ₀, γ₀X, hnull₀, hγ₀X⟩ := hcomp
  obtain ⟨x, hx, hxle, hess, -, δ, hδi, hδr, hδ, δX, hδnull, hδX⟩ :=
    exists_disc_with_rim hd hV hplace hP himg hX.isCompact hconn hman hirr htorus
      (hlines ▸ empty_subset _) (fun s hs => (hlines ▸ hs : _ ∈ (∅ : Set Space3))) hγ₀ hγ₀X
      hnull₀
  set D := P '' placedBand V x {0} with hD
  obtain ⟨hw₁, hw₂, hn₀⟩ := disc_bounds hy (by norm_num) hL
  have hR₀ : IsPolyhedronWith (iteratedExp 12 y) (frontier X ∩ D) :=
    (isPolyhedronWith_frontier_inter_placedDiscs hxle hplace hfront).mono hn₀
  -- a parallel of the rim dies on the other side
  obtain ⟨δp, -, hhom, hpdisj⟩ := exists_parallel_curve htorus.some hδi hδ
  have hδp : ¬ δp.Nullhomotopic := fun ⟨p, hp⟩ => hδ ⟨p, hhom.trans hp⟩
  let ι : C(frontier X, X) :=
    ⟨Set.inclusion hX.isClosed.frontier_subset, continuous_inclusion _⟩
  have hpnull : (ι.comp δp).Nullhomotopic := by
    obtain ⟨p, hp⟩ := hδnull
    refine ⟨p, ((ContinuousMap.Homotopic.refl ι).comp hhom.symm).trans ?_⟩
    convert hp using 1
    exact ContinuousMap.ext fun s => Subtype.ext (hδX s).symm
  obtain ⟨β, hβnull, hβ⟩ := exists_nullhomotopic_image hX'.isCompact hconn' hman' hirr' htorus'
    hcomp' hgc hgb hpull δp (ι.comp δp) (fun _ => rfl) hpnull
  -- the marked polygon and a disc of the second piece
  set R' := g '' (frontier X ∩ D)
  have hR'X : R' ⊆ frontier X' := fun a ha =>
    hgb.image_eq ▸ image_mono inter_subset_left ha
  have hR'r : (range fun s => ((G'.comp δ) s : Space3)) = R' := by
    simp only [R', ← hδr, ← range_comp]
    exact congrArg range (funext fun s => hG (δ s))
  have hR' : IsPolyhedronWith (iteratedExp 24 y) R' :=
    (hR₀.image (hg.mono_set inter_subset_left) (hgc.mono inter_subset_left)).mono
      (image_bound hy (by norm_num)
        ((by omega : N ≤ y).trans (self_le_iteratedExp _ _)) le_rfl)
  obtain ⟨d', V', P', z, hd', hlen', -, hV', -, hplace', hP', himg', hfront', hlines'⟩ :=
    exists_marked_piece hX' hreg' hR' hR'X
      ⟨fun s => ((G'.comp δ) s : Space3), continuous_subtype_val.comp (G'.comp δ).continuous,
        Subtype.val_injective.comp (G.injective.comp hδi), hR'r⟩
  have hL' : (tetraList d').length ≤ iteratedExp 47 y := by
    refine hlen'.trans ((iteratedExp_mono_right 20 ?_).trans (iteratedExp_add 20 27 y).ge)
    have h2 : t + 30 ≤ iteratedExp 24 y := by
      refine le_trans ?_ (iteratedExp_le_iteratedExp (j := 1) (by norm_num) le_rfl)
      rw [iteratedExp_succ, iteratedExp_zero]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hy
      have := (Nat.lt_two_pow_self : m < 2 ^ m)
      rw [hm, pow_add]
      omega
    calc t + iteratedExp 24 y + 30 = 1 * iteratedExp 24 y + (t + 30) := by ring
      _ ≤ _ := iteratedExp_linear_le hy0
          ((by omega : 1 ≤ y).trans (self_le_iteratedExp _ _)) le_rfl h2
  obtain ⟨x', hx', hxle', hess', hdisj', δ', hδi', hδr', hδ', -⟩ :=
    exists_disc_with_rim hd' hV' hplace' hP' himg' hX'.isCompact hconn' hman' hirr' htorus'
      (hlines' ▸ hR'X) (γ := G'.comp δp) (fun s hs => by
        obtain ⟨u, hu⟩ : (G' (δp s) : Space3) ∈ range fun s => ((G'.comp δ) s : Space3) :=
          hR'r ▸ hlines' ▸ hs
        exact disjoint_left.1 hpdisj ⟨u, G.injective (Subtype.ext hu)⟩ ⟨s, rfl⟩)
      (hGnull hδp) (γX := β) (fun s => (hβ s).trans (hG (δp s)).symm) hβnull
  rw [hlines'] at hdisj'
  set D' := P' '' placedBand V' x' {0} with hD'
  obtain ⟨hw₁', hw₂', hn₀'⟩ := disc_bounds hy (by norm_num) hL'
  -- the rim of the second disc comes back
  set h := invFunOn g (frontier X)
  have hR₀' : IsPolyhedronWith (iteratedExp 57 y) (frontier X' ∩ D') :=
    (isPolyhedronWith_frontier_inter_placedDiscs hxle' hplace' hfront').mono hn₀'
  obtain ⟨l, hl, T, hT⟩ := hX.isPolyhedronWith_frontier
  have hl2 : l ≤ iteratedExp 2 y :=
    hl.trans (((Nat.le_add_right _ 10).trans (polyhedron_size_le_iteratedExp t)).trans
      (iteratedExp_mono_right 2 (by omega)))
  have hh : HasPiecesOn (iteratedExp 57 y) h (frontier X') := by
    have h' := HasPiecesOn.invFunOn (P := fun i => convexHull ℝ (range (T i)))
      (fun i => convex_convexHull ℝ _) (hT ▸ hg)
      (fun i => hgc.mono ((subset_iUnion (fun i => convexHull ℝ (range (T i))) i).trans hT.ge))
      (hT ▸ hgb.injOn)
    rw [← hT, hgb.image_eq] at h'
    refine h'.mono ((iteratedExp_mul_le (k := 8) hy0
      (hl2.trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
      (iteratedExp_pow_le (k := 5) hy0 ?_ ?_)).trans
        (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
    · exact (by omega : 3 ≤ y).trans (self_le_iteratedExp _ _)
    · rw [finrank_euclideanSpace_fin]
      exact iteratedExp_mul_le (k := 3) hy0 ((by omega : 3 ≤ y).trans (self_le_iteratedExp _ _))
        (iteratedExp_pow_le (k := 0) hy0 (by simp; omega) (by simp; omega))
  have hhc : ContinuousOn h (frontier X') :=
    hgb.image_eq ▸ Jordan.continuousOn_invFunOn hfc hgc hgb.injOn
  set R := h '' (frontier X' ∩ D')
  have hRr : (range fun s => ((Gi.comp δ') s : Space3)) = R := by
    simp only [R, ← hδr', ← range_comp]
    refine congrArg range (funext fun s => ?_)
    show ((G.symm (δ' s) : frontier X) : Space3) = h (δ' s)
    conv_rhs => rw [← G.apply_symm_apply (δ' s), hG]
    exact (hgb.injOn.leftInvOn_invFunOn (G.symm (δ' s)).2).symm
  have hR : IsPolyhedronWith (iteratedExp 69 y) R :=
    (hR₀'.image (hh.mono_set inter_subset_left) (hhc.mono inter_subset_left)).mono
      (image_bound hy (by norm_num) le_rfl le_rfl)
  have hRD : Disjoint R D := disjoint_left.2 fun a ha haD => by
    obtain ⟨b, ⟨hb, hbD⟩, rfl⟩ := ha
    have hb' : b ∈ g '' frontier X := hgb.surjOn hb
    exact disjoint_left.1 hdisj' ⟨h b, ⟨invFunOn_mem hb', haD⟩, invFunOn_eq hb'⟩ hbD
  have hR'D' : Disjoint R' D' := hdisj'
  -- the cells on both sides
  have hwt : ∀ s, ∑ i, x (s, i) ≤ 10 * 2 ^ (20 * ((tetraList d).length + 1)) := fun s =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => hxle (s, i)).trans (by simp)
  have hwt' : ∀ s, ∑ i, x' (s, i) ≤ 10 * 2 ^ (20 * ((tetraList d').length + 1)) := fun s =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => hxle' (s, i)).trans (by simp)
  obtain ⟨A, S, c, b, hA, hAA, hDS, hSR, hAf, hAs, hDs, hSs, hAp⟩ :=
    exists_cells_of_flat_disc hball hV hx hwt hplace hP himg hfront hX.isCompact
      (hint hconn hreg) hreg hman htorus hess hR (γ := Gi.comp δ')
      (G.symm.injective.comp hδi') hRr (hGinull hδ') hRD
  obtain ⟨A', S', c', b', hA', hAA', hDS', hSR', hAf', hAs', hDs', hSs', hAp'⟩ :=
    exists_cells_of_flat_disc hball hV' hx' hwt' hplace' hP' himg' hfront' hX'.isCompact
      (hint hconn' hreg') hreg' hman' htorus' hess' hR' (γ := G'.comp δ)
      (G.injective.comp hδi) hR'r (hGnull hδ) hR'D'
  have hK : ∀ {a b c : ℕ}, a ≤ iteratedExp 69 y → b ≤ iteratedExp 69 y → c ≤ iteratedExp 69 y →
      iteratedExp 160 (a + b + c + 30) ≤ iteratedExp 231 y := fun {a b c} ha hb hc => by
    refine (iteratedExp_mono_right 160 ?_).trans (iteratedExp_add 160 71 y).ge
    have h30 : 30 ≤ iteratedExp 69 y := by
      refine le_trans ?_ (iteratedExp_le_iteratedExp (j := 1) (by norm_num) le_rfl)
      exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hy)
    have h1 : 2 * iteratedExp 69 y ≤ iteratedExp 70 y := two_mul_iteratedExp_le 69 hy0
    have h2 : 2 * iteratedExp 70 y ≤ iteratedExp 71 y := two_mul_iteratedExp_le 70 hy0
    omega
  have hK₁ := hK (hL.trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
    (hw₂.trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl)) (le_refl (iteratedExp 69 y))
  have hK₂ := hK (hL'.trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
    (hw₂'.trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
    (iteratedExp_le_iteratedExp (j := 24) (k := 69) (y := y) (by norm_num) le_rfl)
  obtain ⟨f, hf, hfc', hfb, hfg⟩ := exists_piecesOn_of_swapped_rims hA hAA hDS hAf
    (fun i => (hAs i).mono hK₁) (hDs.mono hK₁) (hSs.mono hK₁) (fun i => (hAp i).2) hA' hAA' hDS'
    hAf'
    (fun i => (hAs' i).mono hK₂) (hDs'.mono hK₂) (hSs'.mono hK₂) (fun i => (hAp' i).1) hg hgc hgb
    hSR'.symm (by
      rw [hSR]
      simp only [R, ← image_comp]
      refine (image_congr fun a ha => ?_).trans (image_id' _)
      exact invFunOn_eq (hgb.surjOn ha.1))
  refine ⟨f, hf.mono ?_, hfc', hfb, hfg⟩
  have h8 : ∀ c, c ≤ 10 → c ≤ iteratedExp 234 y := fun c hc =>
    (hc.trans hy).trans (self_le_iteratedExp _ _)
  have hK4 : iteratedExp 231 y ^ 4 ≤ iteratedExp 234 y :=
    iteratedExp_pow_le hy0 le_rfl ((by omega : 4 ≤ y).trans (self_le_iteratedExp _ _))
  have h6 := iteratedExp_mul_le hy0 (h8 6 (by norm_num)) hK4
  have hN : N ≤ iteratedExp 236 y := (by omega : N ≤ y).trans (self_le_iteratedExp _ _)
  have hsum : N + 6 * iteratedExp 231 y ^ 4 * N ≤ iteratedExp 239 y := by
    have h1 : 6 * iteratedExp 231 y ^ 4 * N ≤ iteratedExp 238 y :=
      iteratedExp_mul_le hy0 h6 hN
    have h2 : 2 * iteratedExp 238 y ≤ iteratedExp 239 y := two_mul_iteratedExp_le 238 hy0
    have h3 := iteratedExp_le_iteratedExp (j := 236) (k := 238) (by norm_num) (le_refl y)
    omega
  exact (iteratedExp_mul_le hy0 ((iteratedExp_mul_le hy0 (h8 8 (by norm_num)) hK4).trans
    (iteratedExp_le_iteratedExp (by norm_num) le_rfl)) hsum).trans
      (iteratedExp_le_iteratedExp (by norm_num) le_rfl)

/-- **Solid torus levels.**  A matching of two compressible levels with one torus extends with
boundedly many pieces. -/
theorem exists_pieces_solid_torus
    (hball : ∀ (t : ℕ) (C : Set Space3), IsPolyhedronWith t C → IsConnected C →
      (interior C).Nonempty → Nonempty (frontier C ≃ₜ sphere (0 : Space3) 1) →
      ∃ (h : Space3 ≃ₜ Space3) (c : AffineBasis (Fin 4) ℝ Space3),
        HasPieces (iteratedExp 30 (t + 30)) h ∧
          h '' frontier C = frontier (convexHull ℝ (range c)))
    (t N : ℕ) (X X' : Set Space3) (h : ∀ x : X, FundamentalGroup X x)
    (h' : ∀ x : X', FundamentalGroup X' x) (g : Space3 → Space3) (hX : IsSeifertLevel t X h)
    (hX' : IsSeifertLevel t X' h') (hg : HasPiecesOn N g (frontier X))
    (hm : IsSeifertMatched X h X' h' g) (hc : IsConnected (frontier X))
    (hcomp : ∃ (γ : C(Circle, frontier X)) (γX : C(Circle, X)),
      (∀ z, (γX z : Space3) = γ z) ∧ ¬ γ.Nullhomotopic ∧ γX.Nullhomotopic)
    (hcomp' : ∃ (γ : C(Circle, frontier X')) (γX : C(Circle, X')),
      (∀ z, (γX z : Space3) = γ z) ∧ ¬ γ.Nullhomotopic ∧ γX.Nullhomotopic) :
    ∃ f, HasPiecesOn (iteratedExp 400 (t + N + 10)) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
      EqOn f g (frontier X) := by
  obtain ⟨γ, γX, hγ, hess, hnull⟩ := hcomp
  obtain ⟨γ', γX', hγ', hess', hnull'⟩ := hcomp'
  have htorus : ∀ {Z : Set Space3} {hZ : ∀ x : Z, FundamentalGroup Z x}, IsSeifertLevel t Z hZ →
      IsConnected (frontier Z) → Nonempty (frontier Z ≃ₜ Circle × Circle) :=
    fun hZ ⟨⟨x, hx⟩, hp⟩ => hp.connectedComponentIn hx ▸ hZ.tori x hx
  exact exists_pieces_of_compressible hball hX.polyhedron hX'.polyhedron hX.isConnected
    hX'.isConnected hX.isManifold hX'.isManifold hX.isIrreducible hX'.isIrreducible
    (htorus hX hc) (htorus hX' (hm.bijOn.image_eq ▸ hc.image g hm.continuousOn))
    ⟨γ, hess, γX, hnull, hγ⟩ ⟨γ', hess', γX', hnull', hγ'⟩ hg hm.continuousOn hm.bijOn
    hm.circle_pullback

end LowDimensionalTopology.Tower
