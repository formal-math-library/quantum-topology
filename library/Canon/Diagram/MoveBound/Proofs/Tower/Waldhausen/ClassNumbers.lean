/-
The numbers of an incompressible surface of a class.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Retreat
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ClassPattern
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.RelabelledSides
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.SignedDiscs
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetLinks
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.SideChoice

/-!
# Numbers of a surface of a class

The dual pattern of a bounded cocycle on the labels of a list in space is compressed until its
discs retreat.  It keeps the signed numbers of points and adds none on the outer faces, so the
numbers of discs that carry it have the signed numbers of the cocycle, in the order of the labels
as well.

## Main results

* `LowDimensionalTopology.Tower.exists_classNumbers`: the numbers with sides.

This file contains auxiliary lemmas only.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy NormalSurfaces.Knottedness Canon.Chartwise
open Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Linking at edges does not depend on the names of the corners. -/
theorem IsEdgeLinked.perm {τ : Type} {N : ℕ} {V V' : τ → Fin 4 → Fin N}
    {ρ : τ → Equiv.Perm (Fin 4)} (hlink : IsEdgeLinked V)
    (hV : ∀ t a, V' t a = V t (ρ t a)) : IsEdgeLinked V' := by
  intro t u b c b' c' hbc hb hc
  rw [hV, hV] at hb hc
  refine Relation.ReflTransGen.mono (fun w w' hw => ?_) _ _
    (hlink t u _ _ _ _ ((ρ t).injective.ne hbc) hb hc)
  obtain ⟨a, i, j, hij, hia, hja, hi, hj, hne, hsub⟩ := hw
  have hsymm : ∀ w e, V' w ((ρ w).symm e) = V w e := fun w e => by
    rw [hV, Equiv.apply_symm_apply]
  refine ⟨(ρ w).symm a, (ρ w).symm i, (ρ w).symm j, (ρ w).symm.injective.ne hij,
    (ρ w).symm.injective.ne hia, (ρ w).symm.injective.ne hja, by rw [hsymm, hi, hV],
    by rw [hsymm, hj, hV], hne, fun e he => ?_⟩
  obtain ⟨e', he'⟩ := hsub (ρ w e) fun h => he (by rw [← h, Equiv.symm_apply_apply])
  exact ⟨(ρ w').symm e', by rw [hsymm, hV, he']⟩

/-- The bound of the compressions of a pattern of a bounded class is a tower. -/
theorem classBound_le {s cT n N M e c : ℕ} (he : e ≤ s) (hn : n ≤ s)
    (hc : c ≤ iteratedExp 12 (s + 10))
    (hN : N ≤ iteratedExp 12 (s + 10)) (hM : M ≤ 12 * n) :
    compressionBound M (iteratedExp cT (M + e + c + 10)) (iteratedExp cT (M + e + c + 10)) c N ≤
      iteratedExp (cT + 40) (s + 10) := by
  set X := s + 10 with hX
  have hX0 : 0 < X := by omega
  have hmon : ∀ {a j k : ℕ}, a ≤ iteratedExp j X → j ≤ k → a ≤ iteratedExp k X := fun h hjk =>
    h.trans (iteratedExp_le_iteratedExp hjk le_rfl)
  have hconst : ∀ a, a ≤ 12 * X → a ≤ iteratedExp 4 X := fun a ha => by
    refine ha.trans ?_
    have := two_mul_iteratedExp_le 0 hX0
    have := two_mul_iteratedExp_le 1 hX0
    have := two_mul_iteratedExp_le 2 hX0
    have := two_mul_iteratedExp_le 3 hX0
    simp only [iteratedExp_zero, Nat.reduceAdd] at *
    omega
  have h10 : M + e + c + 10 ≤ iteratedExp 14 X := by
    have h₁ := hmon (hconst (M + 10) (by omega)) (show 4 ≤ 12 by omega)
    have h₁' := hmon (hconst e (by omega)) (show 4 ≤ 12 by omega)
    have h₂ : 2 * iteratedExp 12 X ≤ iteratedExp 13 X := two_mul_iteratedExp_le 12 hX0
    have h₃ : 2 * iteratedExp 13 X ≤ iteratedExp 14 X := two_mul_iteratedExp_le 13 hX0
    omega
  set T := iteratedExp cT (M + e + c + 10) with hT
  have hTX : T ≤ iteratedExp (cT + 14) X := by
    rw [hT, iteratedExp_add]
    exact iteratedExp_mono_right cT h10
  have hc' := hmon hc (show 12 ≤ cT + 14 by omega)
  have hsm : ∀ a, a ≤ 12 * X → a ≤ iteratedExp (cT + 14) X := fun a ha =>
    hmon (hconst a ha) (by omega)
  have hB : 4 * T * (M + 3) + 3 ≤ iteratedExp (cT + 19) X :=
    iteratedExp_linear_le hX0 (iteratedExp_mul_le hX0 (hsm 4 (by omega)) hTX)
      (hmon (hsm (M + 3) (by omega)) (by omega)) (hmon (hsm 3 (by omega)) (by omega))
  have hn2 : N + 2 ≤ iteratedExp (cT + 19) X := by
    refine (?_ : N + 2 ≤ iteratedExp 14 X).trans (iteratedExp_le_iteratedExp (by omega) le_rfl)
    have h₁ := hmon (hconst 2 (by omega)) (show 4 ≤ 12 by omega)
    have h₂ : 2 * iteratedExp 12 X ≤ iteratedExp 13 X := two_mul_iteratedExp_le 12 hX0
    have h₃ := iteratedExp_le_iteratedExp (show 13 ≤ 14 by omega) (le_refl X)
    omega
  have hk : 2 * T + 3 ≤ iteratedExp (cT + 17) X :=
    iteratedExp_linear_le hX0 (hsm 2 (by omega)) hTX (hsm 3 (by omega))
  have hexp : (2 * T + 3) ^ c ≤ iteratedExp (cT + 20) X :=
    iteratedExp_pow_le hX0 hk (hmon hc (by omega))
  refine hmon (j := cT + 24) ?_ (by omega)
  exact iteratedExp_pow_le hX0 (iteratedExp_mul_le hX0 hB hn2) (hmon hexp (by omega))

variable {dY : ℕ × List (List ℕ)}

/-- **The numbers of an incompressible surface of a class.** -/
theorem exists_classNumbers {s cT : ℕ} (hY : IsTetrahedronList dY)
    (hs : (tetraList dY).length ≤ s) (hl : dY.1 ≤ s)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hinc : DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace dY))))
    {z : Fin (dY.1 + 1) → Fin (dY.1 + 1) → ℤ} (hzb : ∀ u v, |z u v| ≤ iteratedExp 3 (s + 10))
    (hz : ∀ l ∈ dY.2, ∀ u v w : Fin (dY.1 + 1), (u : ℕ) ∈ l → (v : ℕ) ∈ l → (w : ℕ) ∈ l →
      z u v + z v w = z u w)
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
                  iteratedExp cT (h.simplicialComplex.size + d.1 + c + 10)))) :
    ∃ (V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1))
      (x : Fin (tetraList dY).length × Fin 10 → ℕ)
      (ν : Fin (tetraList dY).length × Fin 7 × ℕ → Bool),
      (∀ (t : Fin (tetraList dY).length) (b : Fin 4),
        cornerLabel (tetraList dY) t b = V t b) ∧
      IsLabelledNumbers V x ∧ (∀ t, ∑ k, x (t, k) ≤ iteratedExp (cT + 50) (s + 10)) ∧
      IsEdgeSideChoice V x ν ∧ DiscsRetreat univ (flatSet V x) ∧
      (∀ t a b, (z (V t a) (V t b) : ℝ) =
        signedDiscs x (fun t k j => if ν (t, k, j) then -1 else 1) t a b) ∧
      ∀ t a b c, a ≠ b → c ≠ a → c ≠ b → (∀ q, ¬ Stage.Matched V (t, c) q) →
        edgeGaps x t a b ≤ (z (V t a) (V t b)).natAbs + 1 := by
  classical
  obtain ⟨V₀, hV₀, -, -, -, -, -⟩ := exists_cornerLabels hY
  obtain ⟨V, h, P, u, hσ, hu, hcount, hsigned⟩ := exists_classPattern hY hman hemb hz
  choose σ hσ using hσ
  have hVV₀ : ∀ t a, V t a = V₀ t (σ t a) := fun t a => Fin.ext ((hσ t a).trans (hV₀ t _))
  have hV₀V : ∀ t a, V₀ t a = V t ((σ t).symm a) := fun t a => by
    rw [hVV₀, Equiv.apply_symm_apply]
  have hlink : IsEdgeLinked V := (isEdgeLinked_of_manifold hY hV₀ hman).perm hVV₀
  obtain ⟨-, hne₀⟩ := injective_label_and_range hY hV₀
  have hrange : ∀ t, range (V t) = range (V₀ t) := fun t => by
    rw [show V t = V₀ t ∘ σ t from funext (hVV₀ t), (σ t).surjective.range_comp]
  have heq : ∀ t w, range (V t) = range (V w) → t = w := fun t w e =>
    hne₀ t w (by rw [← hrange, ← hrange, e])
  obtain ⟨Q, v, x, hv, hcarry, hR, honce, hlake, -, hQW, htr⟩ :=
    exists_tracked_carrying heq hlink
      (fun x => DiscsRetreat (tetrahedraSpace dY) (placedBand V x {0})) P hu
      (T := iteratedExp cT (h.simplicialComplex.size + dY.1 + P.complexity + 10))
      (k := iteratedExp cT (h.simplicialComplex.size + dY.1 + P.complexity + 10))
      fun Q t ht hQc honce => hcomp dY hY hman hirr hemb hinc V h (fun t => ⟨σ t, hσ t⟩) _ Q t ht
        hQc honce
  -- the signed numbers are kept
  have hmem : ∀ t, ∃ l ∈ dY.2, ∀ a, (V t a : ℕ) ∈ l := fun t => by
    obtain ⟨V', hV', -, -, hmem', -⟩ := exists_memberLabels hY
    obtain rfl : V' = V₀ :=
      funext fun t => funext fun b => Fin.ext ((hV' t b).symm.trans (hV₀ t b))
    obtain ⟨l, hl, hr⟩ := hmem' t
    exact ⟨l, hl, fun a => (hr _).1 (by rw [← hrange]; exact mem_range_self a)⟩
  let φ : h.simplicialComplex.Vertex → h.simplicialComplex.Vertex → ℤ := fun a b =>
    z (h.vertexLabel a) (h.vertexLabel b)
  have hφ : ∀ a b c, h.simplicialComplex.CellFill a b c → φ a b + φ b c = φ a c := by
    intro a b c hf
    obtain ⟨t, i, j, k, ha, hb, hc⟩ := h.exists_corners_of_cellFill hf
    obtain ⟨l, hl, hlt⟩ := hmem t
    simp only [φ, ha, hb, hc]
    exact hz l hl _ _ _ (hlt i) (hlt j) (hlt k)
  have hkept : Q.signedCount v = P.signedCount u :=
    htr.signedCount_eq hu h.isSpherical_simplicialComplex hφ fun e => (hsigned e).symm
  obtain ⟨hx, hQx⟩ : ∃ hx, Q = h.numbersPattern hx := ⟨hcarry.1, hcarry.eq_numbersPattern⟩
  subst hQx
  obtain ⟨σ', hσ'⟩ := h.exists_sideSign_eq hx hv
  subst hσ'
  have hν := h.isEdgeSideChoice_of_sideSign hlink hx hv
  -- in the sign of the sides: `σ'` is the side of minus
  let ν : Fin (tetraList dY).length × Fin 7 × ℕ → Bool := fun q => !σ' q.1 q.2.1 q.2.2
  have hν' : IsEdgeSideChoice V x ν := fun t w k k' j j' y y' b b' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by
    have := hν t w k k' j j' y y' b b' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    simp only [ν] at this ⊢
    revert this
    cases σ' t k j <;> cases σ' w k' j' <;> cases decide (b ∈ separatedCorners k) <;>
      cases decide (b' ∈ separatedCorners k') <;> decide
  have hzV : ∀ t a b, (z (V t a) (V t b) : ℝ) =
      signedDiscs x (fun t k j => if ν (t, k, j) then -1 else 1) t a b := by
    intro t a b
    rw [intCast_eq_signedDiscs hx σ' (fun w i => ?hz₀)
      (fun e => (congrFun hkept e).trans (hsigned e)) t a b]
    case hz₀ =>
      obtain ⟨l, hl, hlt⟩ := hmem w
      have := hz l hl (V w i) (V w i) (V w i) (hlt i) (hlt i) (hlt i)
      linarith
    congr 1
    funext t k j
    rcases Bool.eq_false_or_eq_true (σ' t k j) with e | e <;> simp [ν, e]
  -- few discs
  have hsize : h.simplicialComplex.size = (tetraList dY).length * 12 := rfl
  have hP : Fintype.card (PatternedComplex.Point P.count) ≤ iteratedExp 10 (s + 10) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    refine (Finset.sum_le_card_nsmul _ _ (iteratedExp 3 (s + 10)) fun e _ => ?_).trans ?_
    · rw [hcount]
      have := hzb (h.vertexLabel (h.simplicialComplex.vertexOf e))
        (h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e)))
      rw [Int.abs_eq_natAbs] at this
      omega
    · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsize]
      refine le_trans ?_ (iteratedExp_le_iteratedExp (show 6 ≤ 10 by omega) le_rfl)
      refine iteratedExp_mul_le (by omega) ?_ (iteratedExp_le_iteratedExp (by omega) le_rfl)
      have := two_mul_iteratedExp_le 0 (show 0 < s + 10 by omega)
      have := two_mul_iteratedExp_le 1 (show 0 < s + 10 by omega)
      have := two_mul_iteratedExp_le 2 (show 0 < s + 10 by omega)
      have := two_mul_iteratedExp_le 3 (show 0 < s + 10 by omega)
      simp only [iteratedExp_zero, Nat.reduceAdd] at *
      omega
  have hc : P.complexity ≤ iteratedExp 12 (s + 10) :=
    (flagComplexity_le_two_mul_card _ _ _).trans (by
      rw [Nat.card_eq_fintype_card]
      have : 2 * iteratedExp 10 (s + 10) ≤ iteratedExp 11 (s + 10) :=
        two_mul_iteratedExp_le 10 (by omega)
      have := iteratedExp_le_iteratedExp (show 11 ≤ 12 by omega) (le_refl (s + 10))
      omega)
  have hW := hQW.trans (classBound_le (cT := cT) (n := (tetraList dY).length) hl hs hc
    (hP.trans (iteratedExp_le_iteratedExp (by omega) le_rfl)) (by omega))
  obtain ⟨x₀, ν₀, hx₀, hν₀, hgaps, hsum, hbands, -, hsd⟩ :=
    exists_relabelledSides (V' := V₀) (ρ := fun t => (σ t).symm) hx hV₀V hν'
  have hflat : flatSet V₀ x₀ = flatSet V x := by
    ext p
    have := Set.ext_iff.1 (hbands {0} fun r hr => by
      rw [mem_singleton_iff] at hr ⊢; rw [hr, neg_zero]) p.1
    simpa only [flatSet, placedBand, mem_iUnion, mem_image, mem_ofPred_eq] using this
  refine ⟨V₀, x₀, ν₀, hV₀, hx₀, fun t => ?_, hν₀, ?_, fun t a b => ?_,
    fun t a b c hab hca hcb hout => ?_⟩
  · have hk : ∀ k : Fin 10, x (t, k) ≤ iteratedExp (cT + 40) (s + 10) := by
      intro k
      rcases Nat.lt_or_ge k.val 7 with hk | hk
      · rcases Nat.eq_zero_or_pos (x (t, k)) with h0 | h0
        · rw [h0]; exact Nat.zero_le _
        obtain ⟨y, hy₁, hy₂⟩ : ∃ y : Simplicial.EdgeDart,
            y.1 ∈ separatedCorners ⟨k.val, hk⟩ ∧
              Simplicial.far y ∉ separatedCorners ⟨k.val, hk⟩ :=
          (by decide +kernel : ∀ k : Fin 7, ∃ y : Simplicial.EdgeDart,
            y.1 ∈ separatedCorners k ∧ Simplicial.far y ∉ separatedCorners k) _
        set e := (Simplicial.edgeDartEquiv (tetraList dY).length).symm (t, y)
        have he : h.dartCoord e = (t, y) := Equiv.apply_symm_apply _ _
        have hg := h.edgeGaps_dart x e
        rw [he] at hg
        simp only at hg
        rw [edgeGaps_eq_sum_separating hx.numbers (Simplicial.ends_ne y).1] at hg
        have hle := Finset.single_le_sum (f := fun i : Fin 7 =>
          if (y.1 ∈ separatedCorners i ↔ Simplicial.far y ∉ separatedCorners i)
          then x (t, i.castLE (by norm_num)) else 0) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ (⟨k.val, hk⟩ : Fin 7))
        simp only [if_pos (iff_of_true hy₁ hy₂)] at hle
        have hcard : h.edgePoints x e ≤ Fintype.card (PatternedComplex.Point (h.edgePoints x)) := by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_fin]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
        have hW' : Fintype.card (PatternedComplex.Point (h.edgePoints x)) ≤
            iteratedExp (cT + 40) (s + 10) := hW
        have hk' : x (t, k) ≤ h.edgePoints x e := by
          have : x (t, (⟨k.val, hk⟩ : Fin 7).castLE (by norm_num)) ≤ h.edgePoints x e := by omega
          exact this
        omega
      · rw [hx.numbers.octagon t k hk]
        exact Nat.zero_le _
    rw [hsum]
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hk k).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    refine le_trans ?_ (iteratedExp_le_iteratedExp (show cT + 44 ≤ cT + 50 by omega) le_rfl)
    refine le_trans (iteratedExp_mul_le (k := cT + 42) (by omega) ?_ ?_) le_rfl
    swap
    · exact iteratedExp_le_iteratedExp (by omega) le_rfl
    refine le_trans ?_ (iteratedExp_le_iteratedExp (show 4 ≤ cT + 42 by omega) le_rfl)
    have := two_mul_iteratedExp_le 0 (show 0 < s + 10 by omega)
    have := two_mul_iteratedExp_le 1 (show 0 < s + 10 by omega)
    have := two_mul_iteratedExp_le 2 (show 0 < s + 10 by omega)
    have := two_mul_iteratedExp_le 3 (show 0 < s + 10 by omega)
    simp only [iteratedExp_zero, Nat.reduceAdd] at *
    omega
  · -- the discs retreat in the space itself
    have hband : placedBand V x {0} = Subtype.val '' flatSet V x := by
      ext p
      simp only [placedBand, mem_iUnion, mem_image, flatSet, mem_ofPred_eq]
      constructor
      · rintro ⟨t, y, hy, rfl⟩
        obtain ⟨l, hl, hlt⟩ := hmem t
        exact ⟨⟨_, mem_space_iff_support.2 ⟨placeMap_mem_stdSimplex t y.2, l, hl,
          fun i hi => not_not.1 fun hn => hi (placeMap_apply_of_notMem (V := V) t y fun b e =>
            hn (by have := hlt b; rwa [e] at this))⟩⟩, ⟨t, y, hy, rfl⟩, rfl⟩
      · rintro ⟨q, ⟨t, y, hy, e⟩, rfl⟩
        exact ⟨t, y, hy, e⟩
    rw [hflat]
    intro f hf _ hfS
    obtain ⟨f', hf', hf'S, hEq⟩ := hR (Subtype.val ∘ f)
      (continuous_subtype_val.comp_continuousOn hf) (fun w _ => (f w).2)
      fun w hw => hband ▸ mem_image_of_mem _ (hfS hw)
    have hmem' : ∀ w, f' (discRetraction w) ∈ Subtype.val '' flatSet V x := fun w =>
      hband ▸ hf'S (discRetraction_mem w)
    have hsp : ∀ w, f' (discRetraction w) ∈ tetrahedraSpace dY := fun w => by
      obtain ⟨q, -, e⟩ := hmem' w
      exact e ▸ q.2
    refine ⟨fun w => ⟨f' (discRetraction w), hsp w⟩,
      ((hf'.comp_continuous continuous_discRetraction discRetraction_mem).subtype_mk
        _).continuousOn,
      fun w _ => ?_, fun w hw => Subtype.ext ?_⟩
    · obtain ⟨q, hq, e⟩ := hmem' w
      show (⟨_, hsp w⟩ : tetrahedraSpace dY) ∈ flatSet V x
      obtain rfl : q = ⟨_, hsp w⟩ := Subtype.ext e
      exact hq
    · show f' (discRetraction w) = _
      rw [discRetraction_of_mem (Metric.sphere_subset_closedBall hw)]
      exact hEq hw
  · rw [hsd, hV₀V t a, hV₀V t b]
    exact hzV t _ _
  · -- on an outer face the loop adds no point
    rw [hgaps, hV₀V t a, hV₀V t b]
    set a' := (σ t).symm a
    set b' := (σ t).symm b
    obtain ⟨y, hy, hyab⟩ := Simplicial.exists_dart_of_edge a' b' ((σ t).symm c)
      ((σ t).symm.injective.ne hab) ((σ t).symm.injective.ne hca) ((σ t).symm.injective.ne hcb)
    set e := (Simplicial.edgeDartEquiv (tetraList dY).length).symm (t, y)
    have he : h.dartCoord e = (t, y) := Equiv.apply_symm_apply _ _
    have hkind : h.simplicialComplex.kind e ≠ .glued := fun hk => by
      obtain ⟨q, hq⟩ := Simplicial.exists_matched_of_kind h (d := h.dartCoord e) hk
      rw [he] at hq
      simp only [hy] at hq
      refine hout (q.1, σ q.1 q.2) ⟨hq.1, ?_⟩
      have hface : ∀ w g, Stage.faceSet V (w, g) = Stage.faceSet V₀ (w, σ w g) := fun w g => by
        simp only [Stage.faceSet]
        ext i
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun ⟨o, ho, e'⟩ => ⟨σ w o, (σ w).injective.ne ho, by rw [← hVV₀, e']⟩,
          fun ⟨o, ho, e'⟩ => ⟨(σ w).symm o,
            fun e'' => ho (by rw [← e'', Equiv.apply_symm_apply]), by rw [← hV₀V, e']⟩⟩
      rw [← hface, hq.2, hface, Equiv.apply_symm_apply]
    have hle := (hlake e hkind).trans (hcount e).le
    erw [h.vertexLabel_vertexOf, h.vertexLabel_vertexOf_flip] at hle
    rw [show Simplicial.edgeDartEquiv (tetraList dY).length e = (t, y) from he] at hle
    have hg := h.edgeGaps_dart x e
    rw [he] at hg
    have hsym : (z (V t b') (V t a')).natAbs = (z (V t a') (V t b')).natAbs := by
      obtain ⟨l, hl, hlt⟩ := hmem t
      have h₁ := hz l hl (V t a') (V t a') (V t a') (hlt a') (hlt a') (hlt a')
      have h₂ := hz l hl (V t a') (V t b') (V t a') (hlt a') (hlt b') (hlt a')
      omega
    change h.edgePoints x e ≤ _ at hle
    rcases hyab with ⟨ya, yb⟩ | ⟨ya, yb⟩ <;> simp only [ya, yb] at hle hg
    · omega
    · rw [edgeGaps_comm]
      omega

end LowDimensionalTopology.Tower
