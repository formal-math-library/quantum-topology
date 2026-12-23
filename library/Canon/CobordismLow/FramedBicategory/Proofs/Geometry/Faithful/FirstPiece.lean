import Canon.CobordismLow.Framed.Composition
import Canon.CobordismLow.Framed.Examples
import Canon.CobordismLow.Framed.TwoCell
import Canon.CobordismLow.Framed.Whiskering
import Canon.Lemmas.CobordismLow.Pieces

/-!
# The first piece of a horizontal composite

A closing of `M` followed in time by a second curve and then closed contains the closing as a
piece. If all parts of two closings reach down to the bottom, framed diffeomorphisms
of composites keep the closings.

## Main definitions

* `CobordismLow.FramedSurface.ReachesBelow`: every point is joined to arbitrarily low points.

## Main results

* `CobordismLow.FramedTwoBordism.exists_firstPiece`
* `CobordismLow.FramedTwoBordism.mem_firstPiece_iff`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- Every point of the surface lies in a connected part with arbitrarily low points. -/
def FramedSurface.ReachesBelow (S : FramedSurface) : Prop :=
  ∀ p ∈ S.carrier, ∀ a : ℝ,
    ∃ A ⊆ S.carrier, IsPreconnected A ∧ p ∈ A ∧ ∃ q ∈ A, q.1 < a

namespace FramedTwoBordism

open FramedSurface

variable {M₁ M₂ P : FramedBordism FramedPoints.empty FramedPoints.empty}
  {S₁ S₁' : FramedTwoBordism M₁ (.id FramedPoints.empty)}
  {W W' : FramedTwoBordism (M₁.comp M₂) ((FramedBordism.id FramedPoints.empty).comp M₂)}
  {S₂ S₂' : FramedTwoBordism ((FramedBordism.id FramedPoints.empty).comp M₂) P}
  {T T' : FramedTwoBordism (M₁.comp M₂) P}

/-- The closing of `M₁` is a piece of the closing of `M₁` then `M₂`; far below, the piece consists
of the points before the length of `M₁`. -/
theorem exists_firstPiece (hW : IsWhiskerRight S₁ M₂ W) (hT : IsVertComp W S₂ T) :
    ∃ (O : Set SurfaceSpace) (hO : IsOpen O), IsClosed (T.toSurface.carrier ∩ O) ∧
      T.toSurface.restrict hO = S₁.toSurface ∧
      ∃ a, ∀ q : SurfaceSpace, q.1 < a → (q ∈ O ↔ q.2.1 < M₁.length) := by
  obtain ⟨c, μ, η, hη, hc, -, -, hsheet, hleft, -⟩ := hW
  obtain ⟨d, k₁, k₂, hk, hWtop, -, hTW, -⟩ := hT
  obtain ⟨K, hKlo, hKhi⟩ := hc.exists_eq
  have hcc : Continuous fun q : SurfaceSpace ↦ c q.1 :=
    hc.contDiff.continuous.comp continuous_fst
  have htime : Continuous fun q : SurfaceSpace ↦ q.2.1 := continuous_fst.comp continuous_snd
  have hS₁ : ∀ q ∈ S₁.toSurface.carrier, q.2.1 ≤ c q.1 - η := fun q hq ↦
    not_lt.1 fun h ↦ Finset.notMem_empty _ ((hsheet q h).1.1 hq)
  have hband : ∀ q ∈ W.toSurface.carrier, q.2.1 < c q.1 → q.2.1 ≤ c q.1 - η := fun q hq h ↦
    hS₁ q ((hleft q (show q.2.1 < c q.1 + η by linarith)).1.1 hq)
  -- above the gluing height no point of the whiskering lies before the profile
  have habove : ∀ q ∈ W.toSurface.carrier, k₁ < q.1 → c q.1 ≤ q.2.1 := by
    intro q hq hs
    by_contra hlt
    rw [not_le] at hlt
    set s' : ℝ := max q.1 K + 1
    let A : Set SurfaceSpace := (fun s : ℝ ↦ ((s, q.2) : SurfaceSpace)) '' Icc q.1 s'
    have hN := ((FramedBordism.id FramedPoints.empty).comp M₂).isHeightInvariant
    have hmem : ∀ s, k₁ < s → ((s, q.2) : SurfaceSpace) ∈ W.toSurface.carrier := fun s hs' ↦ by
      exact (hWtop _ hs').1.2 ((hN.mem_iff s q).1 ((hWtop q hs).1.1 hq))
    have hA : A ⊆ W.toSurface.carrier := by
      rintro _ ⟨s, hs', rfl⟩
      exact hmem s (hs.trans_le hs'.1)
    have hAc : IsPreconnected A :=
      isPreconnected_Icc.image _ (by fun_prop)
    have hle : q.1 ≤ s' := by linarith [le_max_left q.1 K]
    have hcl : IsClosed (W.toSurface.carrier ∩ {r | r.2.1 < c r.1}) := by
      have : W.toSurface.carrier ∩ {r : SurfaceSpace | r.2.1 < c r.1} =
          W.toSurface.carrier ∩ {r | r.2.1 ≤ c r.1 - η} :=
        Set.ext fun r ↦ ⟨fun h ↦ ⟨h.1, hband r h.1 h.2⟩,
          fun h ↦ ⟨h.1, show r.2.1 < c r.1 by linarith [show r.2.1 ≤ c r.1 - η from h.2]⟩⟩
      rw [this]
      exact (isClosed_of_isCompact_inter W.isCompact_inter).inter
        (isClosed_le htime (hcc.sub continuous_const))
    have hend := (mem_iff_of_isPreconnected (isOpen_lt htime hcc) hcl hAc hA
      ⟨q.1, left_mem_Icc.2 hle, rfl⟩ ⟨s', right_mem_Icc.2 hle, rfl⟩).1 hlt
    have htop : c s' = 0 := (hKhi s' (by linarith [le_max_right q.1 K])).trans rfl
    obtain ⟨δ, hδ, hN', -⟩ := ((FramedBordism.id FramedPoints.empty).comp M₂).exists_collar
    have hneg : q.2.1 < 0 := htop ▸ hend
    exact Finset.notMem_empty _
      ((hN' q (show q.2.1 < δ by linarith)).1.1 ((hWtop q hs).1.1 hq))
  refine ⟨{q | q.2.1 < c q.1} ∩ {q | q.1 < k₂},
    (isOpen_lt htime hcc).inter (isOpen_lt continuous_fst continuous_const), ?_, ?_,
    min k₂ (-K), fun q hq ↦ ?_⟩
  · have : T.toSurface.carrier ∩ ({q | q.2.1 < c q.1} ∩ {q | q.1 < k₂}) =
        W.toSurface.carrier ∩ ({q | q.2.1 ≤ c q.1 - η} ∩ {q | q.1 ≤ k₁}) := by
      ext q
      constructor
      · rintro ⟨hq, hqc, hqk⟩
        have hqW := (hTW q hqk).1.1 hq
        exact ⟨hqW, hband q hqW hqc,
          not_lt.1 fun h ↦ (habove q hqW h).not_gt hqc⟩
      · rintro ⟨hq, hqc, hqk⟩
        have hqk' : q.1 < k₂ := lt_of_le_of_lt hqk hk
        exact ⟨(hTW q hqk').1.2 hq,
          show q.2.1 < c q.1 by linarith [show q.2.1 ≤ c q.1 - η from hqc], hqk'⟩
    rw [this]
    exact (isClosed_of_isCompact_inter W.isCompact_inter).inter
      ((isClosed_le htime (hcc.sub continuous_const)).inter
        (isClosed_le continuous_fst continuous_const))
  · refine restrict_eq_of_agreeOn _ ((hleft.symm.mono fun q hq ↦ ?_).trans
      (hTW.symm.mono fun q hq ↦ hq.2)) fun q hq ↦ ?_
    · change q.2.1 < c q.1 + η
      linarith [show q.2.1 < c q.1 from hq.1]
    · have hqc : q.2.1 < c q.1 := by linarith [hS₁ q hq]
      have hqW := (hleft q (show q.2.1 < c q.1 + η by linarith)).1.2 hq
      exact ⟨hqc, lt_of_le_of_lt (not_lt.1 fun h ↦ (habove q hqW h).not_gt hqc) hk⟩
  · rw [lt_min_iff] at hq
    simp only [mem_inter_iff, mem_ofPred_eq, hq.1, and_true, hKlo q.1 hq.2.le]

/-- A framed diffeomorphism between two composites carries the first piece onto the first piece,
if these reach down to the bottom. -/
theorem mem_firstPiece_iff (hW : IsWhiskerRight S₁ M₂ W) (hT : IsVertComp W S₂ T)
    (hW' : IsWhiskerRight S₁' M₂ W') (hT' : IsVertComp W' S₂' T')
    (hS : S₁.toSurface.ReachesBelow) (hS' : S₁'.toSurface.ReachesBelow) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) {f g : SurfaceSpace → SurfaceSpace}
    (hfg : FramedSurface.IsFramedDiffeo K T.toSurface T'.toSurface f g) {p : SurfaceSpace}
    (hp : p ∈ T.toSurface.carrier) : f p ∈ S₁'.toSurface.carrier ↔ p ∈ S₁.toSurface.carrier := by
  obtain ⟨O, hO, hcl, hres, a, ha⟩ := exists_firstPiece hW hT
  obtain ⟨O', hO', hcl', hres', a', ha'⟩ := exists_firstPiece hW' hT'
  obtain ⟨b, hb⟩ := (hK.image continuous_fst).bddBelow
  have key : ∀ {R R' : FramedSurface} {f g : SurfaceSpace → SurfaceSpace}
      {U U' : Set SurfaceSpace} {a a' : ℝ} (hU : IsOpen U) (_ : IsOpen U'),
      FramedSurface.IsFramedDiffeo K R R' f g → IsClosed (R'.carrier ∩ U') →
      (∀ q : SurfaceSpace, q.1 < a → (q ∈ U ↔ q.2.1 < M₁.length)) →
      (∀ q : SurfaceSpace, q.1 < a' → (q ∈ U' ↔ q.2.1 < M₁.length)) →
      (R.restrict hU).ReachesBelow → ∀ p ∈ R.carrier, p ∈ U → f p ∈ U' := by
    intro R R' f g U U' a a' hU hU' hfg hclR hlo hlo' hreach p hp hpU
    obtain ⟨A, hAR, hA, hpA, q, hqA, hq⟩ :=
      hreach p ((mem_restrict hU).2 ⟨hp, hpU⟩) (min b (min a a'))
    rw [lt_min_iff, lt_min_iff] at hq
    have hAsub : A ⊆ R.carrier := fun x hx ↦ ((mem_restrict hU).1 (hAR hx)).1
    have hfix : f q = q := hfg.eq_of_notMem (hAsub hqA) fun hqK ↦
      (hb ⟨_, hqK, rfl⟩).not_gt hq.1
    refine (mem_iff_of_isPreconnected hU' hclR (hA.image f (hfg.contDiffOn.continuousOn.mono hAsub))
      ?_ ⟨q, hqA, rfl⟩ ⟨p, hpA, rfl⟩).1 ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hfg.mapsTo (hAsub hx)
    · rw [hfix]
      exact (hlo' q hq.2.2).2 ((hlo q hq.2.1).1 ((mem_restrict hU).1 (hAR hqA)).2)
  rw [← hres, ← hres', mem_restrict, mem_restrict]
  refine ⟨fun h ↦ ⟨hp, ?_⟩, fun h ↦
    ⟨hfg.mapsTo hp, key hO hO' hfg hcl' ha ha' (hres.symm ▸ hS) p hp h.2⟩⟩
  have := key hO' hO hfg.symm hcl ha' ha (hres'.symm ▸ hS') (f p) (hfg.mapsTo hp) h.2
  rwa [hfg.invOn.1 hp] at this

end FramedTwoBordism

end CobordismLow
