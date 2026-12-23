/-
The slabs of a slicing of an adapted Morse function are elementary cobordisms.
-/
import Canon.Bordism.Morse
import Canon.Lemmas.Bordism.ElementaryForm
import Canon.Lemmas.Bordism.ElementarySqueeze
import Canon.Lemmas.Bordism.ElementaryTransport
import Canon.Lemmas.Bordism.ModelStep
import Canon.Lemmas.Bordism.MorseChartIndex
import Canon.Lemmas.Bordism.MorseEmbedding
import Canon.Lemmas.Bordism.MorseNormalise
import Canon.Lemmas.Bordism.MorseStateSum
import Canon.Lemmas.Bordism.TrivialCobordism
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# The slabs of a Morse decomposition are elementary cobordisms

Let `f` be a Morse function adapted to a two-dimensional bordism, with a slicing by regular
levels.  Each slab between two consecutive levels contains one critical point, and it is an
elementary cobordism: a union of cylinders, except for the component of the critical point, which
is a disc at a minimum, a cap at a maximum, and a pair of pants or a reversed pair of pants at a
saddle.

## Main results

* `BordismB.IsElementary.exists_isElementaryBetween`: the part of a bordism below a level above
  its lowest critical point is an elementary cobordism, of the kind given by the signs of a
  Morse chart.
* `BordismB.AdaptedMorseFunction.Slicing.exists_isElementaryBetween`: every slab of a slicing of
  an adapted Morse function with a critical point is an elementary cobordism, of the kind given
  by the index of its critical point.
* `BordismB.AdaptedMorseFunction.Slicing.exists_isElementaryOfIndex`: the same, in terms of
  `BordismB.IsElementaryOfIndex`: the slab is an elementary cobordism at its only critical point,
  of the index of this point.
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- **The part below the lowest critical point is an elementary cobordism.**  Let `p` be the only
critical point of the adapted Morse function `f` on the bordism `W` at or below the level `t`,
below the top value, with signs `ε₁, ε₂` in its Morse chart.  Then the part of `W` between the
bottom level `a` and the level `t` is a union of cylinders, except for the component of `p`,
which has the form of the elementary piece with these signs: the disc at a minimum, the cap at a
maximum, the pair of pants or the reversed pair of pants at a saddle. -/
theorem IsElementary.exists_isElementaryBetween {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a b r ε₁ ε₂ t : ℝ} (hW : IsElementary W f X χ p a b r ε₁ ε₂ t)
    (htb : t < b) :
    ∃ (S L₀ : ClosedOrientedManifold 1) (P : BordismB S L₀), IsElementaryPiece ε₁ ε₂ P ∧
      IsElementaryBetween W f a t p P := by
  obtain ⟨L, E, F, XE, χE, pE, χ', r', η, ζ, hshape, hE, hW', hc, hη, hζ, haη, hηt, hH, hdef,
    hatt⟩ := hW.hasModel
  obtain ⟨j, hjc, hji, hjr, hjf, hjl, -, -⟩ :=
    hE.exists_embedding hW' htb hc hη hζ haη hηt hH hdef hatt
  -- the embedding carries the critical point of the model to the critical point of `W`
  have hpE : pE ∉ E.outCollar '' {q | q.1.1 0 = 0} := by
    rintro ⟨q, hq, hqE⟩
    have h1 : F pE = t := by
      rw [← hqE]
      exact hE.isMorseOn.apply_outCollar_of_eq_zero hq
    have h2 := hE.lt
    linarith
  have hjp : j pE = p := by
    refine hW'.eq_of_le _ ?_ (by rw [hjf, hc]; exact hW.lt.le)
    have hFj : F = f ∘ j := funext fun z => (hjf z).symm
    have hcrit : Manifold.IsCriticalPoint (𝓡∂ 2) (f ∘ j) pE := hFj ▸ hE.mem_criticalSet
    exact (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hjl pE hpE).1
      (hW.isMorseOn.contMDiff.mdifferentiableAt (by simp))).1 hcrit
  have hemb : Topology.IsEmbedding j := (hjc.isClosedEmbedding hji).isEmbedding
  have hS : j '' (F ⁻¹' Icc a t) = f ⁻¹' Icc a t := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_preimage, hjf]
      exact hz
    · intro hx
      have hx' : x ∈ range j := by
        rw [hjr]
        exact hx.2
      obtain ⟨z, rfl⟩ := hx'
      exact ⟨z, by rw [mem_preimage, ← hjf]; exact hx, rfl⟩
  obtain @⟨M₁, S, L₀, P, hP, φ, hφ, pP⟩ := hshape
  refine ⟨S, L₀, P, hP, ?_⟩
  have hform : IsElementaryBetween (((cylinder M₁).sum P).relabelIn φ hφ) F a t (Sum.inr pP)
      P := by
    cases hP
    · have := connectedSpace_disc
      exact hE.isMorseOn.isElementaryBetween_sum_relabelIn _ φ hφ pP
    · have := connectedSpace_cap
      exact hE.isMorseOn.isElementaryBetween_sum_relabelIn _ φ hφ pP
    · have := connectedSpace_pants
      exact hE.isMorseOn.isElementaryBetween_sum_relabelIn _ φ hφ pP
    · have := connectedSpace_copants
      exact hE.isMorseOn.isElementaryBetween_sum_relabelIn _ φ hφ pP
  rw [← hjp]
  exact (IsElementaryBetween.of_isEmbedding hemb hS (fun y _ => by rw [hjf])
    (fun y _ => by rw [hjf]) _ P).2 hform

namespace AdaptedMorseFunction.Slicing

variable {W : BordismB M N} {f : AdaptedMorseFunction W} {p q : ℕ}
  {oin : Fin p ≃ ConnectedComponents M.carrier} {oout : Fin q ≃ ConnectedComponents N.carrier}

/-- **A slab of a normalised Morse function is an elementary cobordism.**  Let `f` be an adapted
Morse function which is normalised along the two collars, with a slicing, and let `x` be a
critical point of `f` in the `i`-th slab.  Then the slab is a union of cylinders, except for the
component of `x`, which is a disc if the index of `x` is `0`, a cap if it is `2`, and a pair of
pants or a reversed pair of pants if it is `1`. -/
theorem isElementaryBetween_of_isMorseOn (s : f.Slicing oin oout)
    (hf : IsMorseOn W f.toFun 0 1) (i : Fin s.slabs) {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
    (hxi : f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ)) :
    (Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 0 ∧
        IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x disc) ∨
      (Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 2 ∧
        IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x cap) ∨
      (Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 1 ∧
        (IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x pants ∨
          IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x copants)) := by
  obtain ⟨L, V, ι, e, hV⟩ := s.exists_isUpperPart hf i.castSucc (Fin.castSucc_lt_last i).ne
  -- the critical point lies in the upper part
  have hxr : x ∈ range ι := by
    rw [hV.range_eq]
    exact hxi.1.le
  obtain ⟨z, rfl⟩ := hxr
  have hz : z ∈ criticalSet V (f.toFun ∘ ι) := hV.mem_criticalSet hx hxi.1.ne'
  -- it is the only critical point of the upper part up to the next level
  have hle : ∀ y ∈ criticalSet V (f.toFun ∘ ι), (f.toFun ∘ ι) y ≤ s.level i.succ → y = z := by
    intro y hy hyt
    have hyc := hV.isCriticalPoint_apply hy
    have h1 : s.level i.castSucc < f.toFun (ι y) :=
      lt_of_le_of_ne (hV.level_le y) (Ne.symm (s.regular _ hyc _))
    have h2 : f.toFun (ι y) < s.level i.succ := lt_of_le_of_ne hyt (s.regular _ hyc _)
    rcases s.existsUnique_critical i with hu | ⟨-, hn⟩
    · exact hV.injective (hu.unique ⟨hyc, h1, h2⟩ ⟨hx, hxi⟩)
    · exact absurd hx (hn _)
  obtain ⟨X, hX, hcharts⟩ := hV.isMorseOn.exists_isGradientLike
  obtain ⟨χ, r, ε₁, ε₂, hχ⟩ := hcharts z hz
  -- the index of the critical point, from the signs of the chart
  have hidx : Manifold.morseIndexB (𝓡∂ 2) f.toFun (ι z) =
      (if ε₁ < 0 then 1 else 0) + (if ε₂ < 0 then 1 else 0) := by
    rw [← IsUpperPart.morseIndex_comp s hV hz]
    exact hχ.morseIndex_eq
  -- the form of the part of the upper part below the next level
  have key : ∃ (S L₀ : ClosedOrientedManifold 1) (P : BordismB S L₀), IsElementaryPiece ε₁ ε₂ P ∧
      IsElementaryBetween V (f.toFun ∘ ι) (s.level i.castSucc) (s.level i.succ) z P := by
    by_cases htop : s.level i.succ < 1
    · exact IsElementary.exists_isElementaryBetween
        ⟨hV.isMorseOn, hX, hχ, hz, hxi.2, htop.le, hle⟩ htop
    · have hle1 : s.level i.succ ≤ 1 := by
        rw [← s.level_last]
        exact s.strictMono_level.monotone (Fin.le_last _)
      have ht1 : s.level i.succ = 1 := le_antisymm hle1 (not_lt.1 htop)
      obtain ⟨t', -, ht'b, hcrit, hsq⟩ := hV.isMorseOn.exists_lt_isElementaryBetween
      have hW : IsElementary V (f.toFun ∘ ι) X χ z (s.level i.castSucc) 1 r ε₁ ε₂ t' :=
        ⟨hV.isMorseOn, hX, hχ, hz, hcrit z hz, ht'b.le, fun y hy _ => hle y hy (by
          rw [ht1]
          exact (hV.isMorseOn.apply_mem_Icc y).2)⟩
      obtain ⟨S, L₀, P, hP, h⟩ := hW.exists_isElementaryBetween ht'b
      exact ⟨S, L₀, P, hP, by rw [ht1]; exact hsq _ _ P z h⟩
  obtain ⟨S, L₀, P, hP, h⟩ := key
  -- transport to the ambient bordism
  have hemb : Topology.IsEmbedding ι :=
    (hV.continuous.isClosedEmbedding hV.injective).isEmbedding
  have hS : ι '' ((f.toFun ∘ ι) ⁻¹' Icc (s.level i.castSucc) (s.level i.succ)) =
      f.toFun ⁻¹' Icc (s.level i.castSucc) (s.level i.succ) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hy
      have hy' : y ∈ range ι := by
        rw [hV.range_eq]
        exact hy.1
      obtain ⟨w, rfl⟩ := hy'
      exact ⟨w, hy, rfl⟩
  have hW := (IsElementaryBetween.of_isEmbedding hemb hS (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) z P).2 h
  cases hP
  · exact Or.inl ⟨by rw [hidx]; norm_num, hW⟩
  · exact Or.inr (Or.inl ⟨by rw [hidx]; norm_num, hW⟩)
  · exact Or.inr (Or.inr ⟨by rw [hidx]; norm_num, Or.inl hW⟩)
  · exact Or.inr (Or.inr ⟨by rw [hidx]; norm_num, Or.inr hW⟩)

/-- **The slabs of a Morse decomposition are elementary cobordisms.**  Let `f` be a Morse
function adapted to a two-dimensional bordism, with a critical point, and let `s` be a slicing of
`f`.  Then each slab of `s` contains a critical point `x` of `f` such that the slab is a union of
cylinders, except for the component of `x`, which is a disc if the index of `x` is `0`, a cap if
it is `2`, and a pair of pants or a reversed pair of pants if it is `1`. -/
theorem exists_isElementaryBetween (s : f.Slicing oin oout)
    (hc : ∃ x, Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x) (i : Fin s.slabs) :
    ∃ x, Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x ∧
      ((Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 0 ∧
          IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x disc) ∨
        (Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 2 ∧
          IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x cap) ∨
        (Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 1 ∧
          (IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x pants ∨
            IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x copants))) := by
  obtain ⟨x₀, hx₀⟩ := hc
  rcases s.existsUnique_critical i with ⟨x, ⟨hx, hxi⟩, -⟩ | ⟨-, hn⟩
  swap
  · exact absurd hx₀.2.1 (hn x₀)
  obtain ⟨g, hg, hcrit, hval, hle, hidx⟩ := s.exists_isMorseOn_morseIndex
  have key := (s.transfer g hcrit hval hle).isElementaryBetween_of_isMorseOn hg i
    ((hcrit x).2 hx) (by rw [hval x hx]; exact hxi)
  rw [hidx x hx] at key
  have hab : g.toFun ⁻¹' Icc (s.level i.castSucc) (s.level i.succ) =
      f.toFun ⁻¹' Icc (s.level i.castSucc) (s.level i.succ) := by
    ext y
    exact and_congr (hle i.castSucc y).2 (hle i.succ y).1
  have ha : ∀ j y, g.toFun y = s.level j ↔ f.toFun y = s.level j := fun j y =>
    ⟨fun h => le_antisymm ((hle j y).1.1 h.le) ((hle j y).2.1 h.ge),
      fun h => le_antisymm ((hle j y).1.2 h.le) ((hle j y).2.2 h.ge)⟩
  have hcongr : ∀ {M' N' : ClosedOrientedManifold 1} (E : BordismB M' N'),
      IsElementaryBetween W g.toFun (s.level i.castSucc) (s.level i.succ) x E ↔
        IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E := fun E =>
    IsElementaryBetween.congr hab (fun y _ => ha _ y) (fun y _ => ha _ y)
  refine ⟨x, f.nondegenerate x hx, ?_⟩
  rcases key with ⟨h0, h⟩ | ⟨h2, h⟩ | ⟨h1, h | h⟩
  · exact Or.inl ⟨h0, (hcongr _).1 h⟩
  · exact Or.inr (Or.inl ⟨h2, (hcongr _).1 h⟩)
  · exact Or.inr (Or.inr ⟨h1, Or.inl ((hcongr _).1 h)⟩)
  · exact Or.inr (Or.inr ⟨h1, Or.inr ((hcongr _).1 h)⟩)

/-- **The slabs of a Morse decomposition are elementary cobordisms, by index.**  Let `f` be a
Morse function adapted to a two-dimensional bordism, with a critical point, and let `s` be a
slicing of `f`.  Then each slab of `s` is an elementary cobordism at a point `x`, of the index of
`x`: the two levels of the slab lie between `0` and `1`, the point `x` is the only critical point
of `f` with value between them, its value lies strictly between them, and the slab is a union of
cylinders, except for the component of `x`, which has the form that belongs to the index of
`x`. -/
theorem exists_isElementaryOfIndex (s : f.Slicing oin oout)
    (hc : ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) (i : Fin s.slabs) :
    ∃ x, IsElementaryOfIndex f (s.level i.castSucc) (s.level i.succ) x
      (Manifold.morseIndexB (𝓡∂ 2) f.toFun x) := by
  obtain ⟨x₀, hx₀⟩ := hc
  obtain ⟨x, hx, hform⟩ := s.exists_isElementaryBetween ⟨x₀, f.nondegenerate x₀ hx₀⟩ i
  have hmem : ∀ y, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun y →
      f.toFun y ∈ Icc (s.level i.castSucc) (s.level i.succ) →
      f.toFun y ∈ Ioo (s.level i.castSucc) (s.level i.succ) := fun y hy h =>
    ⟨lt_of_le_of_ne h.1 (Ne.symm (s.regular y hy _)), lt_of_le_of_ne h.2 (s.regular y hy _)⟩
  have hxI : f.toFun x ∈ Icc (s.level i.castSucc) (s.level i.succ) := by
    rcases hform with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ <;> exact h.1
  have h0 : 0 ≤ s.level i.castSucc :=
    s.level_zero ▸ s.strictMono_level.monotone (Fin.zero_le _)
  have h1 : s.level i.succ ≤ 1 :=
    s.level_last ▸ s.strictMono_level.monotone (Fin.le_last _)
  have hxc : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x :=
    hx.2.1
  refine ⟨x, h0, h1, hxc, hmem x hxc hxI, fun y hy hyI => ?_, rfl, hform⟩
  rcases s.existsUnique_critical i with hu | ⟨-, hn⟩
  · exact hu.unique ⟨hy, hmem y hy hyI⟩ ⟨hxc, hmem x hxc hxI⟩
  · exact absurd hxc (hn x)

end AdaptedMorseFunction.Slicing

end BordismB
