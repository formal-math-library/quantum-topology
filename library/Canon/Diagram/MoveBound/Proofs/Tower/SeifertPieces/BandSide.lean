/-
The annulus of a matched class in one triangulated level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandCollar
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CollarRestrict
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.FlatAnnulus
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.FlatPolyhedra
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.RimLevel
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.TriangulatedLevel
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ClassNumbers
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronComponents

/-!
# The annulus of a class in a level

In a triangulated level with the class of a band the numbers of an incompressible surface of the
class have sides, and their flat discs at the two rims are an annulus with a collar, all of bounded
size, as long as numbers into which discs do not retreat leave a bounded compressor.

## Main results

* `LowDimensionalTopology.Tower.exists_band_side`: the numbers, the annulus and its collar.

This file contains auxiliary lemmas only.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy NormalSurfaces.Knottedness Canon.Chartwise
open Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A closed connected part with closed rest is a component. -/
theorem eq_connectedComponentIn_of_isClosed {E : Type*} [TopologicalSpace E] {A U : Set E} {x : E}
    (hU : IsClosed U) (hUA : U ⊆ A) (hc : IsClosed (A \ U)) (hp : IsPreconnected U) (hx : x ∈ U) :
    U = connectedComponentIn A x := by
  refine subset_antisymm (hp.subset_connectedComponentIn hx hUA) ?_
  refine ((isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    U (A \ U) hU hc (fun y hy => ?_) ?_).resolve_right fun h => ?_)
  · by_cases hyU : y ∈ U
    exacts [.inl hyU, .inr ⟨connectedComponentIn_subset A x hy, hyU⟩]
  · rw [show U ∩ (A \ U) = ∅ from disjoint_sdiff_right.inter_eq, inter_empty]
  · exact (h (mem_connectedComponentIn (hUA hx))).2 hx

/-- Rims in different components of the frontier make it disconnected. -/
theorem IsBandClass.not_isConnected {B : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ∀ x : X, FundamentalGroup X x} {d P z ρ} (hz : IsBandClass B X h d P z ρ) :
    ¬ IsConnected (frontier X) := by
  intro hc
  have hmem : ∀ i, ρ i 1 ∈ frontier X := fun i => by
    have : ρ i 1 ∈ range (ρ 0) ∪ range (ρ 1) := by
      fin_cases i
      exacts [.inl (mem_range_self _), .inr (mem_range_self _)]
    rw [← hz.rim_eq] at this
    obtain ⟨u, -, -, hfr, -⟩ := this
    exact hfr
  exact hz.components_ne (by
    rw [hc.isPreconnected.connectedComponentIn (hmem 0),
      hc.isPreconnected.connectedComponentIn (hmem 1)])

section Side

variable {cT : ℕ}
  (hcomp : ∀ (d : ℕ × List (List ℕ)), IsTetrahedronList d →
    TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) →
    Manifold3.IsIrreducible (tetrahedraSpace d) →
    (∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e) →
    DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace d))) →
    ∀ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)) (h : IsStageData V),
    (∀ t, ∃ σ : Equiv.Perm (Fin 4), ∀ a,
      (V t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (σ a)) →
    ∀ (c : ℕ) (Q : h.simplicialComplex.Pattern)
      (t : PatternedComplex.Point Q.count → Bool), Q.IsCoorientation t → Q.complexity ≤ c →
    (∀ e (i j : Fin (Q.count e)), Q.SameCurve ⟨e, i⟩ ⟨e, j⟩ → i = j) →
    (∀ x, CarriesPattern x Q → DiscsRetreat (tetrahedraSpace d) (placedBand V x {0})) ∨
      ∃ (D : (h.simplicialComplex.cut Q).Pattern) (b : Bool),
        PatternedComplex.Pattern.IsCompressor D t b ∧ D.IsDisc ∧
        ¬ PatternedComplex.Pattern.IsRimNull D ∧
        Fintype.card (PatternedComplex.Point D.count) ≤
          (h.simplicialComplex.size + 3 * Fintype.card (PatternedComplex.Point Q.count)) *
            (2 * (iteratedExp cT (h.simplicialComplex.size + d.1 + c + 10) *
              (Fintype.card (PatternedComplex.Point Q.count) + 2) ^
                iteratedExp cT (h.simplicialComplex.size + d.1 + c + 10))))
include hcomp

/-- **The annulus of a class with its collar.** -/
theorem exists_band_side {t B : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ∀ x : X, FundamentalGroup X x} {d : ℕ × List (List ℕ)}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)} {z ρ}
    (hX : IsSeifertLevel t X h) (hT : IsBandTriangulation B X d P)
    (hz : IsBandClass B X h d P z ρ) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ)
      (ν : Fin (tetraList d).length × Fin 7 × ℕ → Bool)
      (A : Set (EuclideanSpace ℝ (Fin 3))) (e : Circle × unitInterval ≃ₜ A),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4),
        cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ IsEdgeSideChoice V y ν ∧
      (∀ t a b, (z (V t a) (V t b) : ℝ) =
        signedDiscs y (fun t k j => if ν (t, k, j) then -1 else 1) t a b) ∧
      (∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → ∀ t a b, a ≠ b → u (V t a) ≠ 0 →
        u (V t b) ≠ 0 → (edgeGaps y t a b : ℤ) ≤ |z (V t a) (V t b)| + 1) ∧
      A ⊆ P '' placedBand V y {0} ∧
      IsPolyhedronWith (iteratedExp (cT + 58) (B + 10)) A ∧
      (∀ i, IsPolyhedronWith (iteratedExp (cT + 58) (B + 10)) (range (ρ i))) ∧
      IsAnnulusCollar (iteratedExp (cT + 76) (B + 10)) X A (bandCollar P V y ν) ∧
      (∀ w, (e (w, 0) : EuclideanSpace ℝ (Fin 3)) = ρ 0 w) ∧
      (∀ w, (e (w, 1) : EuclideanSpace ℝ (Fin 3)) = ρ 1 w) ∧
      ∀ p, (e p : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ↔ p.2 = 0 ∨ p.2 = 1 := by
  classical
  set x := B + 10 with hx
  have up : ∀ {a j k : ℕ}, a ≤ iteratedExp j x → j ≤ k → a ≤ iteratedExp k x := fun h hjk =>
    h.trans (iteratedExp_le_iteratedExp hjk le_rfl)
  obtain ⟨hman, -, hirr, hemb, hinc, hedge⟩ := hT.exists_space hX hz.not_isConnected
  obtain ⟨V, y, ν, hV, hy, hw, hν, hret, hsum, hgaps⟩ := exists_classNumbers (cT := cT) hT.isList
    hT.card_tetraList_le hT.card_label_le hman hirr hemb hinc (z := z) (fun u v =>
      (hz.abs_le u v).trans (by
        have := self_le_iteratedExp 3 (B + 10)
        exact_mod_cast (show B ≤ iteratedExp 3 (B + 10) by omega)))
    hz.cocycle hcomp
  obtain ⟨V', hV', hinj, hne, -, -⟩ := exists_memberLabels hT.isList
  obtain rfl : V' = V := funext fun t => funext fun b => Fin.ext ((hV' t b).symm.trans (hV t b))
  have hfront : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → ∀ t a b, a ≠ b → u (V' t a) ≠ 0 →
      u (V' t b) ≠ 0 → (edgeGaps y t a b : ℤ) ≤ |z (V' t a) (V' t b)| + 1 := by
    intro u hu hfr t a b hab ha hb
    obtain ⟨w, hw3, hone, hsupp⟩ :=
      exists_boundary_face hT.isList hV hinj hne hman ((hedge u hu).2 hfr)
    obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.1 hone
    have huniq : ∀ s, w ⊆ Finset.univ.image (V' s) → s = t₀ := fun s hs => by
      have : s ∈ ({t₀} : Finset _) := ht₀ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩
      simpa using this
    have hsub : w ⊆ Finset.univ.image (V' t₀) := (Finset.mem_filter.1
      (ht₀.symm ▸ Finset.mem_singleton_self t₀ : t₀ ∈ _)).2
    obtain ⟨a', -, ha'⟩ := Finset.mem_image.1 (hsub (hsupp _ ha))
    obtain ⟨b', -, hb'⟩ := Finset.mem_image.1 (hsub (hsupp _ hb))
    obtain ⟨c, hc⟩ : ∃ c, V' t₀ c ∉ w := by
      by_contra! hall
      have := Finset.card_le_card (show Finset.univ.image (V' t₀) ⊆ w from fun _ he => by
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 he
        exact hall c)
      rw [Finset.card_image_of_injective _ (hinj t₀), Finset.card_univ, Fintype.card_fin] at this
      omega
    have hout : ∀ q, ¬ Stage.Matched V' (t₀, c) q := fun q hq => by
      refine hq.1 (huniq q.1 ?_)
      have hw_eq : w = Stage.faceSet V' (t₀, c) := Finset.eq_of_subset_of_card_le
        (fun v hv => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hsub hv)
          exact Finset.mem_image_of_mem _
            (Finset.mem_erase.2 ⟨fun (h : i = c) => hc (h ▸ hv), Finset.mem_univ i⟩))
        (by rw [hw3]; exact Finset.card_image_le.trans (by simp))
      rw [hw_eq, ← hq.2]
      exact Finset.image_subset_image (Finset.erase_subset _ _)
    have := hgaps t₀ a' b' c (fun e => hab (hinj t (ha'.symm.trans (e ▸ hb'))))
      (fun e => hc (e ▸ ha'.symm ▸ hsupp _ ha)) (fun e => hc (e ▸ hb'.symm ▸ hsupp _ hb)) hout
    rw [hy.edgeGaps_eq t₀ t a' b' a b ha' hb', ha', hb'] at this
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hret' : DiscsRetreat univ
      (Subtype.val ⁻¹' placedBand V' y {0} : Set (tetrahedraSpace d)) := by
    convert hret using 1
    ext p
    simp only [placedBand, mem_preimage, mem_iUnion, mem_image, flatSet, mem_ofPred_eq]
  have hperm : ∀ t, ∃ σ : Equiv.Perm (Fin 4), ∀ a,
      (V' t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (σ a) :=
    fun t => ⟨1, fun a => (hV t a).symm⟩
  have hrim := image_placedBand_inter_frontier hT hz hperm hy
    (fun t k j => by split_ifs <;> simp) hsum hfront
  obtain ⟨A, e, hsubA, hA, hA', he0, he1, heiff⟩ :=
    exists_annulus_flat hX hT hz hperm hy hν hret' hrim
  -- sizes
  have hconst : ∀ n ≤ 1024, n ≤ iteratedExp 4 x := fun n hn => by
    refine hn.trans (up (j := 1) ?_ (by omega))
    rw [iteratedExp_succ, iteratedExp_zero]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 10 ≤ x by omega))
  have h200 : 200 ^ 12 ≤ iteratedExp 7 x :=
    iteratedExp_pow_le (by omega) (hconst 200 (by omega)) (hconst 12 (by omega))
  have hslice : sliceBound ≤ iteratedExp 13 x := by
    refine iteratedExp_pow_le (k := 10) (by omega) ?_ (up (hconst 12 (by omega)) (by omega))
    have := iteratedExp_linear_le (k := 7) (show 0 < x by omega)
      (up (hconst 128 (by omega)) (by omega)) h200 (up (hconst 8 (by omega)) (by omega))
    omega
  set W := iteratedExp (cT + 50) x with hWdef
  have hW : ∀ i, y i ≤ W := fun i =>
    (Finset.single_le_sum (fun k _ => Nat.zero_le (y (i.1, k))) (Finset.mem_univ i.2)).trans
      (hw i.1)
  have hBx : B ≤ iteratedExp 0 x := by rw [iteratedExp_zero]; omega
  have h7W : 7 * W * sliceBound ≤ iteratedExp (cT + 54) x :=
    iteratedExp_mul_le (by omega) (iteratedExp_mul_le (by omega) (up (hconst 7 (by omega))
      (by omega)) le_rfl) (up hslice (by omega))
  have hflatB : B * (7 * W * sliceBound) ≤ iteratedExp (cT + 58) x :=
    iteratedExp_mul_le (by omega) (up hBx (by omega)) (up h7W (by omega))
  have hrimB : B * (256 * (7 * W * sliceBound)) ≤ iteratedExp (cT + 58) x :=
    iteratedExp_mul_le (by omega) (up hBx (by omega))
      (iteratedExp_mul_le (by omega) (up (hconst 256 (by omega)) (by omega)) h7W)
  have hAflat := hT.isPolyhedronWith_flat (V := V') hW
  have hconn : ∀ i, IsPreconnected (range (ρ i)) := fun i => by
    have : ConnectedSpace Circle :=
      Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact (isConnected_range (hz.continuous i)).isPreconnected
  have hAeq : A = connectedComponentIn (P '' placedBand V' y {0}) (ρ 0 1) := by
    refine eq_connectedComponentIn_of_isClosed hA hsubA hA' ?_ (he0 1 ▸ (e (1, 0)).2)
    have : ConnectedSpace Circle :=
      Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have := e.surjective.connectedSpace e.continuous
    exact (isConnected_iff_connectedSpace.2 this).isPreconnected
  have hApoly : IsPolyhedronWith (iteratedExp (cT + 58) x) A := by
    rw [hAeq]
    exact (hAflat.connectedComponentIn (hsubA (he0 1 ▸ (e (1, 0)).2))).mono hflatB
  have hclosed : ∀ i, IsClosed (range (ρ i)) := fun i =>
    (isCompact_range (hz.continuous i)).isClosed
  have hfr : ∀ i, range (ρ i) ⊆ frontier X := fun i => by
    refine Subset.trans ?_ (hrim.symm.subset.trans inter_subset_right)
    fin_cases i
    exacts [subset_union_left, subset_union_right]
  have hdisj : Disjoint (range (ρ 0)) (range (ρ 1)) := disjoint_left.2 fun q hq hq' => by
    refine hz.components_ne ?_
    rw [connectedComponentIn_eq
        ((hconn 0).subset_connectedComponentIn (mem_range_self 1) (hfr 0) hq),
      connectedComponentIn_eq
        ((hconn 1).subset_connectedComponentIn (mem_range_self 1) (hfr 1) hq')]
  have hrims := hT.isPolyhedronWith_rims hV hW
  rw [hrim] at hrims
  have hρ : ∀ i, IsPolyhedronWith (iteratedExp (cT + 58) x) (range (ρ i)) := fun i => by
    have hmem : ρ i 1 ∈ range (ρ 0) ∪ range (ρ 1) := by
      fin_cases i
      exacts [.inl (mem_range_self _), .inr (mem_range_self _)]
    rw [eq_connectedComponentIn_of_isClosed (A := range (ρ 0) ∪ range (ρ 1)) (hclosed i) ?_ ?_
      (hconn i) (mem_range_self 1)]
    · exact (hrims.connectedComponentIn hmem).mono hrimB
    · fin_cases i
      exacts [subset_union_left, subset_union_right]
    · fin_cases i
      · show IsClosed ((range (ρ 0) ∪ range (ρ 1)) \ range (ρ 0))
        rw [union_sdiff_left, hdisj.symm.sdiff_eq_left]
        exact hclosed 1
      · show IsClosed ((range (ρ 0) ∪ range (ρ 1)) \ range (ρ 1))
        rw [union_sdiff_right, hdisj.sdiff_eq_left]
        exact hclosed 0
  have hspace := hT.space_eq hV
  have hcollar := isAnnulusCollar_bandCollar (X := X) (B := B) (W := W) hy hν
    (hspace ▸ hT.injOn) (hspace ▸ hT.image_eq) (hspace ▸ hT.frontier_face)
    (by rw [Fintype.card_fin]; exact hT.card_tetraList_le) hW
  have hres := hcollar.restrict (hT.isPolyhedronWith hV) hAflat.isCompact hsubA hA hA'
  have hK₁ : iteratedExp 2 (B + W + 100) ≤ iteratedExp (cT + 56) x := by
    have hB100 : B + 100 ≤ iteratedExp 5 x := by
      have h2 : 2 * iteratedExp 4 x ≤ iteratedExp 5 x := two_mul_iteratedExp_le 4 (by omega)
      have := hconst 100 (by omega)
      have := up hBx (show 0 ≤ 4 by omega)
      omega
    have hBW : B + W + 100 ≤ iteratedExp (cT + 54) x := by
      have := iteratedExp_linear_le (k := cT + 51) (show 0 < x by omega)
        (up (hconst 1 (by omega)) (by omega)) (up (le_refl W) (show cT + 50 ≤ cT + 51 by omega))
        (up hB100 (by omega))
      rw [show cT + 51 + 3 = cT + 54 by omega] at this
      omega
    rw [show cT + 56 = 2 + (cT + 54) by omega, iteratedExp_add]
    exact iteratedExp_mono_right 2 hBW
  refine ⟨V', y, ν, A, e, hV, hy, hν, hsum, hfront, hsubA, hApoly, hρ, ?_, he0, he1, heiff⟩
  refine
    { hres with
      hasPiecesOn := hres.hasPiecesOn.mono ?_
      exists_inverse := hres.exists_inverse.imp fun ci hci => ⟨hci.1.mono ?_, hci.2⟩
      polyhedron := hres.polyhedron.mono ?_ }
  all_goals
    set K₁ := iteratedExp 2 (B + W + 100)
    have h21 : 2 * K₁ + 1 ≤ iteratedExp (cT + 59) x :=
      iteratedExp_linear_le (by omega) (up (hconst 2 (by omega)) (by omega)) hK₁
        (up (hconst 1 (by omega)) (by omega))
    have hsq : 2 * (2 * K₁ + 1) ^ 2 + 2 ≤ iteratedExp (cT + 65) x :=
      iteratedExp_linear_le (by omega) (up (hconst 2 (by omega)) (by omega))
        (iteratedExp_pow_le (by omega) h21 (up (hconst 2 (by omega)) (by omega)))
        (up (hconst 2 (by omega)) (by omega))
    have hin : 128 * B + 2 * (2 * K₁ + 1) ^ 2 + 2 ≤ iteratedExp (cT + 68) x := by
      rw [add_assoc]
      exact iteratedExp_linear_le (by omega) (up (hconst 128 (by omega)) (by omega))
        (up hBx (by omega)) hsq
    have hpow : (128 * B + 2 * (2 * K₁ + 1) ^ 2 + 2) ^ 12 * 200 ^ 12 ≤
        iteratedExp (cT + 73) x :=
      iteratedExp_mul_le (by omega)
        (iteratedExp_pow_le (by omega) hin (up (hconst 12 (by omega)) (by omega)))
        (up h200 (by omega))
    have hsum' := iteratedExp_linear_le (show 0 < x by omega)
      (up (hconst 1 (by omega)) (show 4 ≤ cT + 73 by omega)) hpow
      (up hK₁ (show cT + 56 ≤ cT + 73 by omega))
    rw [one_mul, add_comm] at hsum'
    exact hsum'

end Side

end LowDimensionalTopology.Tower
