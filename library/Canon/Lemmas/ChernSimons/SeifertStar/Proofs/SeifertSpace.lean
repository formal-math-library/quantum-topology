/-
The plumbed manifold of a star of chains is a Seifert fibred space.
-/
import Canon.Aarhus.SurgeryPairing
import Canon.ChernSimons.SeifertEigenvalue.Proofs.StarGraph
import Canon.Lemmas.ChernSimons.SeifertStar.Expansion
import Canon.Lemmas.GukovManolescu.PlumbedManifold
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.Farey
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.Presentation

/-!
# The star of chains and the Seifert fibred space

The plumbing graph `ChernSimons.seifertStar b h` is a centre of weight `b` with chains that expand
the coefficients `p j / q j`. Its plumbed manifold is the surgery on an unknot with `n` meridians
with the coefficient `b` on the unknot and `p j / q j` on the meridians, which is the Seifert fibred
space over the sphere with these invariants.

## Main results

* `ChernSimons.exists_seifertStar_presentation_iff_keyChain`: the surgery on the key chain.
* `ChernSimons.exists_seifertStar_presentation_iff`: the Seifert fibred space.
-/

open Metric Knot Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

namespace SeifertStar

variable {n : ℕ} {b : ℤ} {a : Fin n → List ℤ}

/-- The place of a vertex of the star of chains. -/
def starPlace (a : Fin n → List ℤ) : StarVertex a → Option (Fin n × ℕ)
  | .inl _ => none
  | .inr s => some (s.1, s.2)

/-- Different vertices have different places. -/
theorem starPlace_injective : Function.Injective (starPlace a) := by
  rintro (x | ⟨i, x⟩) (y | ⟨j, y⟩) h
  · rw [Subsingleton.elim x y]
  · simp [starPlace] at h
  · simp [starPlace] at h
  · obtain ⟨rfl, h⟩ : i = j ∧ (x : ℕ) = y := by simpa [starPlace] using h
    rw [Fin.ext h]

variable {p q : Fin n → ℤ}

/-- The edges of the star of chains join neighbouring places. -/
theorem adj_starVertex_iff (h : ∀ j, IsSurgeryChain (p j) (q j) (a j)) (x y : StarVertex a) :
    (seifertStar b h).graph.Adj (starVertex a x) (starVertex a y) ↔
      (placeGraph n).Adj (starPlace a x) (starPlace a y) := by
  rw [seifertStar, placeGraph, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj,
    (starVertex a).injective.ne_iff, starPlace_injective.ne_iff]
  refine and_congr_right fun _ => ?_
  rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩ <;>
    simp only [starPosition_inl, starPosition_inr, starPlace]
  · simp [IsNext]
  · simp [IsNext]
  · simp [IsNext]
  · simp only [IsNext, Fin.ext_iff]
    omega

/-- A surgery on the chained link of the whole star is the plumbed manifold of the star. -/
theorem IsPartialStar.exists_isPlumbingPresentation {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hs : IsPartialStar b a (fun i => (a i).length) o)
    (h : ∀ j, IsSurgeryChain (p j) (q j) (a j)) :
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + ∑ j, (a j).length))
      (T : Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      (seifertStar b h).IsPlumbingPresentation T o φ := by
  obtain ⟨N, f, L, T, hnone, hf, hL, hT, hM⟩ := hs
  have hr : Set.range (starPlace a) = Set.range f := by
    ext x
    rcases x with - | ⟨i, k⟩
    · exact iff_of_true ⟨.inl 0, rfl⟩ hnone
    · rw [hf]
      refine ⟨?_, fun hk => ⟨.inr ⟨i, k, hk⟩, rfl⟩⟩
      rintro ⟨x | ⟨j, x⟩, hx⟩
      · simp [starPlace] at hx
      · obtain ⟨rfl, rfl⟩ : j = i ∧ (x : ℕ) = k := by simpa [starPlace] using hx
        exact x.isLt
  let e : StarVertex a ≃ Fin N := (Equiv.ofInjective _ starPlace_injective).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective f f.injective).symm)
  have he : ∀ x, f (e x) = starPlace a x := fun x => Equiv.apply_ofInjective_symm f.injective _
  obtain rfl : N = 1 + ∑ j, (a j).length :=
    (Fin.equiv_iff_eq.1 ⟨(starVertex a).symm.trans e⟩).symm
  set σ : Equiv.Perm (Fin (1 + ∑ j, (a j).length)) := (starVertex a).symm.trans e
  have hσ : ∀ x, f (σ (starVertex a x)) = starPlace a x := fun x => by simp [σ, he]
  have hw : ∀ v, coefficient b a (fun i => (a i).length) (f (σ v)) =
      ((seifertStar b h).weight v, 1) := fun v => by
    obtain ⟨x | ⟨i, k⟩, rfl⟩ := (starVertex a).surjective v <;> rw [hσ]
    · simp [starPlace, coefficient, seifertStar, starVertex]
    · have hk : (seifertStar b h).weight (starVertex a (.inr ⟨i, k⟩)) = (a i).getD k 0 := by
        rw [List.getD_eq_getElem _ 0 k.isLt]
        refine Eq.trans ?_ (weight_inr a h ⟨i, k⟩)
        simp only [seifertStar, starVertex, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.symm_apply_apply]
      rw [hk, starPlace, coefficient]
      split_ifs with hlt
      · rfl
      · have hd : (a i).drop k = [(a i).getD k 0] := by
          rw [List.getD_eq_getElem _ 0 k.isLt, List.drop_eq_getElem_cons k.isLt,
            List.drop_eq_nil_of_le (not_lt.1 hlt)]
        simp [hd, Plumbing.chainPair]
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1
    (FloerTheory.SurgeryChain.isOrientedDehnSurgery_sublink_perm hM σ)
  have hlink : Plumbing.IsPlumbingLink (seifertStar b h)
      ((T.sublink σ.toEmbedding).twist (seifertStar b h).weight) := by
    refine ⟨?_, fun i => ?_⟩
    · convert isChainedLink_perm hL σ using 1
      ext x y
      obtain ⟨x, rfl⟩ := (starVertex a).surjective x
      obtain ⟨y, rfl⟩ := (starVertex a).surjective y
      rw [adj_starVertex_iff, SimpleGraph.comap_adj, SimpleGraph.comap_adj, hσ, hσ]
    · rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hg.2.1,
        (Tube.isZeroFramed_iff_sphereLinkingNumber_corePair _).1
          (FurtherTheory.KeyChain.isZeroFramed_sublink hT _), zero_add]
  obtain ⟨L', T', hT'⟩ := FurtherTheorems.PlumbedSurgery.exists_isPlumbingPresentation (g := g)
    (o := o) hlink (by
      convert hg.twist (seifertStar b h).weight using 1 <;> funext v <;> simp [hw])
  exact ⟨L', T', g, hT'⟩

end SeifertStar

open SeifertStar

variable {n : ℕ} {b : ℤ} {a : Fin n → List ℤ} {p q : Fin n → ℤ}

/-- A surgery chain for a coefficient in lowest terms has it, up to sign, as numerator and
denominator of its continued fraction, and it is empty exactly for the coefficient `∞`. -/
theorem IsSurgeryChain.eq_or_eq_neg {p q : ℤ} {a : List ℤ} (h : IsSurgeryChain p q a)
    (hpq : IsCoprime p q) :
    (Plumbing.chainPair a = (p, q) ∨ Plumbing.chainPair a = -(p, q)) ∧ (a ≠ [] ↔ q ≠ 0) := by
  have hc : IsCoprime (Plumbing.chainPair a).1 (Plumbing.chainPair a).2 := by
    rw [Checks.StarShaped.chainPair_eq]
    exact Greene.isCoprime_num_den _
  have key := FurtherTheorems.CurveGraphDiameter.eq_or_eq_neg_of_det_eq_zero (v := (p, q)) hpq hc
    (by rw [FurtherTheorems.CurveGraphDiameter.det_eq]; linarith [h.2.2])
  refine ⟨key, not_congr ⟨fun ha => ?_, fun hq => ?_⟩⟩
  · subst ha
    rcases key with e | e
    · exact (congrArg Prod.snd e).symm
    · exact neg_eq_zero.1 (congrArg Prod.snd e).symm
  · rcases a with - | ⟨x, t⟩
    · rfl
    · have h0 : (Plumbing.chainPair t).1 = 0 := by
        have : (Plumbing.chainPair (x :: t)).2 = 0 := by
          rcases key with e | e <;> rw [e] <;> simp [hq]
        exact this
      refine absurd h0 (h.2.1 t (List.suffix_cons x t) (List.cons_ne_self x t).symm fun e => ?_)
      rw [e] at h0
      exact one_ne_zero h0

/-- **The plumbed manifold of the star is a surgery on the key chain.**  For coefficients in lowest
terms the plumbed manifold of `seifertStar b h` is the surgery on an unknot with `n` meridians with
the coefficient `b` on the unknot and `p j / q j` on the meridians. -/
theorem exists_seifertStar_presentation_iff_keyChain
    (h : ∀ j, IsSurgeryChain (p j) (q j) (a j)) (hpq : ∀ j, IsCoprime (p j) (q j))
    (M : BordismB.ClosedOrientedManifold 3) :
    (∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + ∑ j, (a j).length))
        (T : Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier),
        (seifertStar b h).IsPlumbingPresentation T M.orientation φ) ↔
      ∃ T : Tube (keyChain n).toSphere, T.IsZeroFramed ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (Fin.cons b p : Fin (n + 1) → ℤ)
          (Fin.cons 1 q : Fin (n + 1) → ℤ) M.orientation := by
  have key : ∀ N : BordismB.ClosedOrientedManifold 3,
      FurtherTheory.KeyChain.IsSurgeryOn (keyChain n) (Fin.cons b p : Fin (n + 1) → ℤ)
        (Fin.cons 1 q : Fin (n + 1) → ℤ) N →
        ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + ∑ j, (a j).length))
          (T : Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier),
          (seifertStar b h).IsPlumbingPresentation T N.orientation φ := fun N hN => by
    obtain ⟨k, f, hf, T, hT, hM⟩ := exists_keys hpq hN
    exact ((isPartialStar_of_keyChain f (fun i => (hf i).trans ((h i).eq_or_eq_neg (hpq i)).2.symm)
      (fun i => ((h i).eq_or_eq_neg (hpq i)).1.imp (fun e => by simp [e]) fun e => by simp [e])
      hT hM).expand (fun i => min_le_right _ _) fun i hi => by
        simpa using hi).exists_isPlumbingPresentation h
  refine ⟨fun ⟨L, T, φ, hM⟩ => ?_, key M⟩
  obtain ⟨T', N, hT', hN⟩ := KeyChainSurgery.exists_closed_surgery_keyChain n (P := Fin.cons b p)
    (Q := Fin.cons 1 q) (Fin.cases isCoprime_one_right hpq)
  obtain ⟨L', V, φ', hN'⟩ := key N ⟨T', hT', hN⟩
  obtain ⟨ψ, hψ⟩ := hN'.exists_diffeomorph hM
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  exact ⟨T', hT', (hg.comp_diffeomorph ψ hψ).isOrientedDehnSurgery⟩

/-- **The plumbed manifold of the star is the Seifert fibred space.**  For orders `p j ≥ 1` and
`q j` prime to them, the plumbed manifold of the star with central weight `b` and with chains that
expand `p j / q j` is the Seifert fibred space over the sphere with the orbit invariants
`(p j, q j)` and the bundle invariant `-b`. -/
theorem exists_seifertStar_presentation_iff {p : Fin n → ℕ}
    (h : ∀ j, IsSurgeryChain (p j) (q j) (a j)) (hp : ∀ j, 1 ≤ p j)
    (hpq : ∀ j, IsCoprime (p j : ℤ) (q j)) (M : BordismB.ClosedOrientedManifold 3) :
    (∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + ∑ j, (a j).length))
        (T : Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier),
        (seifertStar b h).IsPlumbingPresentation T M.orientation φ) ↔
      Aarhus.IsSeifertSurgery (-b) p q M := by
  rw [exists_seifertStar_presentation_iff_keyChain h hpq, Aarhus.IsSeifertSurgery, neg_neg,
    and_iff_right fun i => ⟨hp i, hpq i⟩]

end ChernSimons

end
