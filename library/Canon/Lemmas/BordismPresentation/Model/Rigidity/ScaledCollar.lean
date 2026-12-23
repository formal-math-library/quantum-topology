/-
Collars of bordisms cut down to a given height, and weights made of them.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.BordismPresentation.Model.Rigidity.SlabHalf
import Canon.Lemmas.Manifold.HalfLine

/-!
# Collars of height `δ`

The collars of a bordism, cut down to a height `δ` and read on the unit segment, are collars in
the sense of the spreading of homeomorphisms of the square.  The height in the incoming collar
is a weight which vanishes exactly on the incoming end and is `1` outside that collar.

## Main results

* `BordismPresentation.Rigidity.colScaled`: a collar cut down to height `δ`.
* `BordismPresentation.Rigidity.exists_collarWeight`: the weight.
-/

open scoped Manifold ContDiff unitInterval
open Set Function BordismB
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Rigidity

/-- The collar `c` up to the height `δ`, read on the unit segment. -/
def colScaled {K X : Type} (δ : ℝ) (c : EuclideanHalfSpace 1 × K → X) (p : I × K) : X :=
  c (halfLineMk (δ * p.1), p.2)

theorem colScaled_zero {K X : Type} (δ : ℝ) (c : EuclideanHalfSpace 1 × K → X) (x : K) :
    colScaled δ c (0, x) = c (halfLineMk 0, x) := by
  simp [colScaled]

theorem coord_colScaled {δ : ℝ} (hδ : 0 < δ) (τ : I) :
    halfLineCoord (halfLineMk (δ * τ)) = δ * τ :=
  Manifold.halfLineCoord_mk_of_nonneg (mul_nonneg hδ.le τ.2.1)

theorem injective_colScaled {K X : Type} {δ : ℝ} (hδ : 0 < δ)
    {c : EuclideanHalfSpace 1 × K → X} (hc : Injective c) : Injective (colScaled δ c) :=
  fun p q h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hc h)
    refine Prod.ext (Subtype.ext (mul_left_cancel₀ hδ.ne' ?_)) h₂
    simpa [coord_colScaled hδ] using congrArg halfLineCoord h₁

theorem continuous_colScaled {K X : Type} [TopologicalSpace K] [TopologicalSpace X] (δ : ℝ)
    {c : EuclideanHalfSpace 1 × K → X} (hc : Continuous c) : Continuous (colScaled δ c) :=
  hc.comp ((Manifold.continuous_halfLineMk.comp
    (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)

/-- The part of a scaled collar below the height one is the collar below `δ`. -/
theorem lowPart_colScaled {K X : Type} {δ : ℝ} (hδ : 0 < δ)
    (c : EuclideanHalfSpace 1 × K → X) :
    lowPart (colScaled δ c) = c '' {q | halfLineCoord q.1 < δ} := by
  ext z
  constructor
  · rintro ⟨⟨τ, x⟩, hτ, rfl⟩
    refine ⟨(halfLineMk (δ * τ), x), ?_, rfl⟩
    show halfLineCoord _ < δ
    rw [coord_colScaled hδ]
    have : (τ : ℝ) < 1 := lt_of_le_of_ne τ.2.2 fun h => hτ (Subtype.ext h)
    nlinarith
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    have ht' : halfLineCoord t < δ := ht
    have h1 : halfLineCoord t / δ < 1 := (div_lt_one hδ).2 ht'
    refine ⟨(⟨halfLineCoord t / δ, div_nonneg (Manifold.halfLineCoord_nonneg t) hδ.le, h1.le⟩, x),
      fun h => h1.ne (congrArg Subtype.val h), ?_⟩
    show c (halfLineMk (δ * (halfLineCoord t / δ)), x) = c (t, x)
    rw [mul_div_cancel₀ _ hδ.ne', Manifold.halfLineMk_coord]

variable {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N) {δ : ℝ}

theorem isOpen_lowPart_in (hδ : 0 < δ) : IsOpen (lowPart (colScaled δ S.inCollar)) := by
  rw [lowPart_colScaled hδ]
  exact S.isLocalDiffeomorph_inCollar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)

theorem isOpen_lowPart_out (hδ : 0 < δ) : IsOpen (lowPart (colScaled δ S.outCollar)) := by
  rw [lowPart_colScaled hδ]
  exact S.isLocalDiffeomorph_outCollar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)

theorem colScaled_in_ne_out (p : I × M.carrier) (q : I × N.carrier) :
    colScaled δ S.inCollar p ≠ colScaled δ S.outCollar q := fun h =>
  disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩

/-- **The weight of a collar.**  For an embedded collar there is a weight which is the height in
it and `1` outside it. -/
theorem exists_collarWeight {X K : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace K] [CompactSpace K] {e : I × K → X} (hec : Continuous e) (he : Injective e)
    (ho : IsOpen (lowPart e)) :
    ∃ w : X → I, Continuous w ∧ (∀ τ x, w (e (τ, x)) = τ) ∧ ∀ p, p ∉ lowPart e → w p = 1 := by
  have : CompactSpace ↥((lowPart e)ᶜ) := isCompact_iff_compactSpace.1 ho.isClosed_compl.isCompact
  let P : (I × K) ⊕ ↥((lowPart e)ᶜ) → X := Sum.elim e Subtype.val
  have hPc : Continuous P := hec.sumElim continuous_subtype_val
  have hPs : Surjective P := fun p => by
    by_cases hp : p ∈ lowPart e
    · obtain ⟨q, -, rfl⟩ := hp
      exact ⟨.inl q, rfl⟩
    · exact ⟨.inr ⟨p, hp⟩, rfl⟩
  let h : (I × K) ⊕ ↥((lowPart e)ᶜ) → I := Sum.elim Prod.fst fun _ => 1
  have hfac : FactorsThrough h P := by
    rintro (c | c) (c' | c') hP <;> simp only [P, Sum.elim_inl, Sum.elim_inr] at hP
    · rw [he hP]
    · show c.1 = 1
      by_contra hc
      exact c'.2 (hP ▸ ⟨c, hc, rfl⟩)
    · show (1 : I) = c'.1
      by_contra hc
      exact c.2 (hP.symm ▸ ⟨c', Ne.symm hc, rfl⟩)
    · rfl
  have hv : ∀ c, extend P h (fun _ => 1) (P c) = h c := hfac.extend_apply _
  refine ⟨extend P h fun _ => 1, ?_, fun τ x => hv (.inl (τ, x)), fun p hp => hv (.inr ⟨p, hp⟩)⟩
  refine (Topology.IsQuotientMap.of_compact_t2 hPc hPs).continuous_iff.2 ?_
  exact ((continuous_fst.sumElim continuous_const : Continuous h)).congr fun c => (hv c).symm

end BordismPresentation.Rigidity
