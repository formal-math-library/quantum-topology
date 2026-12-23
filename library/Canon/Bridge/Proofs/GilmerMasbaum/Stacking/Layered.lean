/-
Two nets at two levels joined to a tangle at the middle level.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.UprightMove
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RowNet
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.TensorTangle
import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Category

/-!
# Layered nets

Below the holes of the standard handlebody two sheets, each a tangle from no points to a row, lie
at two heights above one another; their legs come down to the middle level and continue there by a
tangle into the legs beside the holes, closed above the holes.  When the legs of the upper sheet
are to the left of those of the lower one the link is isotopic to a flat banded net.

## Main definitions

* `Canon.BHMVPlanar.IsSheet`, `Canon.BHMVPlanar.IsTop`, `Canon.BHMVPlanar.IsLayering`.

## Main results

* `Canon.BHMVPlanar.IsUpright.exists_flattened`: the heights are scaled;
* `Canon.BHMVPlanar.IsLayering.mk_eq_of_one`: the side-by-side case.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (IsPlanarTangle)
open Skein.LineKink (Space)

/-- A tangle from no points to a row just below the holes, within the extreme places of the row. -/
structure IsSheet {n : ℕ} (u : Fin n → ℝ) (D : PlanarMatching 0 n) (U : Set (ℝ × ℝ)) : Prop where
  tangle : ∃ lo, -(3 / 2) ≤ lo ∧ IsPlanarTangle Fin.elim0 u lo (-(103 / 100)) U D 0
  hull : ∀ q ∈ U, ∃ i j, u i ≤ q.1 ∧ q.1 ≤ u j

lemma IsSheet.level_mem {n : ℕ} {u : Fin n → ℝ} {D : PlanarMatching 0 n} {U : Set (ℝ × ℝ)}
    (h : IsSheet u D U) {q : ℝ × ℝ} (hq : q ∈ U) :
    q.2 ∈ Icc (-(3 / 2) : ℝ) (-(103 / 100)) := by
  obtain ⟨lo, hlo, ht⟩ := h.tangle
  exact ⟨hlo.trans (ht.level_mem hq).1, (ht.level_mem hq).2⟩

/-- A sheet moved by an increasing change of places is one. -/
lemma IsSheet.image {n : ℕ} {u : Fin n → ℝ} {D : PlanarMatching 0 n} {U : Set (ℝ × ℝ)}
    (h : IsSheet u D U) {η : ℝ → ℝ} (hη : Continuous η) (hm : StrictMono η) :
    IsSheet (η ∘ u) D ((fun p : ℝ × ℝ => (η p.1, p.2)) '' U) := by
  obtain ⟨lo, hlo, ht⟩ := h.tangle
  refine ⟨⟨lo, hlo, ht.image ((hη.comp continuous_fst).prodMk continuous_snd) (fun p q e =>
    Prod.ext (hm.injective (congrArg Prod.fst e :)) (congrArg Prod.snd e :)) (fun i => i.elim0)
    (fun i => rfl) fun p hp => ⟨hp, id, id⟩⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨i, j, h₁, h₂⟩ := h.hull q hq
  exact ⟨i, j, hm.monotone h₁, hm.monotone h₂⟩

variable {g : ℕ}

/-- The part of a banded net above the holes, without circles. -/
def IsTop {N : ℕ} (g : ℕ) (y : Fin N → ℝ) (Q : PlanarMatching N 0) (V : Set (ℝ × ℝ)) : Prop :=
  ∃ hi, IsPlanarTangle y Fin.elim0 (101 / 100) hi V Q 0 ∧
    ∀ q ∈ V, 0 < q.1 ∧ q.1 < 3 * g + 6 / 5 ∧ |q.2| < 8 / 5

/-- The height of a sheet: above or below the middle level, by a share depending on the level. -/
def sheetHeight (ε : ℝ) (μ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 1 / 2 + ε * (μ p.2 / 16)

lemma sheetHeight_one_of_eq_one {μ : ℝ → ℝ} {p : ℝ × ℝ} (h : μ p.2 = 1) :
    sheetHeight 1 μ p = 9 / 16 := by
  rw [sheetHeight, h]; norm_num

lemma sheetHeight_neg_one_of_eq_one {μ : ℝ → ℝ} {p : ℝ × ℝ} (h : μ p.2 = 1) :
    sheetHeight (-1) μ p = 7 / 16 := by
  rw [sheetHeight, h]; norm_num

lemma sheetHeight_of_eq_zero {μ : ℝ → ℝ} (ε : ℝ) {p : ℝ × ℝ} (h : μ p.2 = 0) :
    sheetHeight ε μ p = 1 / 2 := by
  rw [sheetHeight, h]; simp

/-- The points of two sheets with their legs, and of the middle level above them. -/
def layeredSet {n n' : ℕ} (u : Fin n → ℝ) (v : Fin n' → ℝ) (U U' M : Set (ℝ × ℝ)) (μ : ℝ → ℝ)
    (b : ℝ) : Set Space :=
  lifted (sheetHeight 1 μ) (U ∪ legSegments u (-(103 / 100)) b) ∪
    lifted (sheetHeight (-1) μ) (U' ∪ legSegments v (-(103 / 100)) b) ∪
    lifted (fun _ => 1 / 2) M

variable {n n' : ℕ}

/-- Two sheets at two heights, their legs at the places `z` taken in the order of `e`, continued at
the middle level by a tangle and the top. -/
structure IsLayering (D : PlanarMatching 0 n) (D' : PlanarMatching 0 n')
    (y : Fin (n + n') → ℝ) (V : Set (ℝ × ℝ)) (e : Equiv.Perm (Fin (n + n')))
    (z : Fin (n + n') → ℝ) (b : ℝ) (μ : ℝ → ℝ) (T : Set (ℝ × ℝ))
    (G : PlanarMatching (n + n') (n + n')) (c : ℕ)
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) : Prop where
  mono : StrictMono z
  range_mem : ∀ r, z r ∈ Ioo (0 : ℝ) (3 * g + 6 / 5)
  lt_top : b < -(101 / 100)
  contDiff : ContDiff ℝ ∞ μ
  mem_unit : ∀ t, μ t ∈ Icc (0 : ℝ) 1
  eq_one : ∃ m, -(103 / 100) < m ∧ ∀ t ≤ m, μ t = 1
  eq_zero : ∀ t, b ≤ t → μ t = 0
  middle : IsPlanarTangle z y b (-(101 / 100)) T G c
  middle_mem : ∀ q ∈ T, q.1 ∈ Ioo (0 : ℝ) (3 * g + 6 / 5)
  sheets : ∃ U U', IsSheet (fun i => z (e (Fin.castAdd n' i))) D U ∧
    IsSheet (fun i => z (e (Fin.natAdd n i))) D' U' ∧
    IsUpright L (layeredSet (fun i => z (e (Fin.castAdd n' i)))
      (fun i => z (e (Fin.natAdd n i))) U U' (T ∪ (middleLegs y ∪ V)) μ b)

/-- The heights scaled towards the middle level. -/
def flattenMap (l : ℝ → ℝ) (q : Space) : Space := !₂[q 0, q 1, 1 / 2 + (q 2 - 1 / 2) * l (q 1)]

lemma flattenMap_lifted (l : ℝ → ℝ) (h : ℝ × ℝ → ℝ) (T : Set (ℝ × ℝ)) :
    flattenMap l '' lifted h T = lifted (fun p => 1 / 2 + (h p - 1 / 2) * l p.2) T := by
  rw [lifted, lifted, image_image]
  exact image_congr fun p _ => by simp [flattenMap]

/-- The heights of an upright link may be scaled by a share depending on the level, if the link
has no crossings where the share is zero. -/
theorem IsUpright.exists_flattened {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {S : Set Space} (hL : IsUpright L S) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l)
    (hl' : ∀ t, l t ∈ Icc (0 : ℝ) 1)
    (hinj : InjOn (fun q : Space => (q 0, q 1)) (S ∩ {q | l (q 1) = 0})) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      L.IsIsotopic L' ∧ IsUpright L' (flattenMap l '' S) := by
  refine (hL.exists_moved (F := fun s => flattenMap fun t => 1 - s + s * l t)
    ?_ ?_ ?_ ?_ ?_).imp fun L' h => ⟨h.1, by simpa using h.2⟩
  · have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × Space => p.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [hc 0, hc 1, contDiff_const.add (((hc 2).sub contDiff_const).mul
      ((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (hl.comp (hc 1)))))]
  · intro q _
    ext i
    fin_cases i <;> simp [flattenMap]
  · intro s hs p hp q hq e
    have e0 := congrArg (fun v : Space => v 0) e
    have e1 := congrArg (fun v : Space => v 1) e
    have e2 := congrArg (fun v : Space => v 2) e
    simp [flattenMap] at e0 e1 e2
    rw [e1] at e2
    rcases eq_or_ne (1 - s + s * l (q 1)) 0 with hz | hz
    swap
    · ext i
      fin_cases i
      exacts [e0, e1, sub_left_injective (mul_right_cancel₀ hz e2)]
    · have hl0 : l (q 1) = 0 := by
        rcases (hl' (q 1)).1.eq_or_lt with h | h
        · exact h.symm
        · nlinarith [mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.2 (hl' (q 1)).2)]
      exact hinj ⟨hp, show l (p 1) = 0 by rw [e1]; exact hl0⟩ ⟨hq, hl0⟩ (Prod.ext e0 e1)
  · intro s hs q hq
    obtain ⟨h₁, h₂, h₃⟩ := mem_union_singleton.1 (hL.subset_handlebody hq)
    refine mem_union_singleton.2 ⟨by simpa [flattenMap] using h₁, ?_⟩
    have hc : 1 - s + s * l (q 1) ∈ Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [hs.1, hs.2, (hl' (q 1)).1, (hl' (q 1)).2]
    simp [flattenMap]
    constructor <;> nlinarith [hc.1, hc.2]
  · intro s _ q _ v h0 h1
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space => p i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have hd : HasFDerivAt (flattenMap fun t => 1 - s + s * l t)
        (fderiv ℝ (flattenMap fun t => 1 - s + s * l t) q) q := by
      refine (ContDiff.differentiable ?_ (n := ∞) (by simp) q).hasFDerivAt
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      exacts [hc 0, hc 1, contDiff_const.add (((hc 2).sub contDiff_const).mul
        (contDiff_const.add (contDiff_const.mul (hl.comp (hc 1)))))]
    have key : ∀ i : Fin 3, (∀ p : Space, flattenMap (fun t => 1 - s + s * l t) p i = p i) →
        fderiv ℝ (flattenMap fun t => 1 - s + s * l t) q v i = v i := fun i h => by
      have h' := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q hd
      exact DFunLike.congr_fun (h'.unique
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall h))) v
    exact ⟨(key 0 fun p => by simp [flattenMap]).symm.trans h0,
      (key 1 fun p => by simp [flattenMap]).symm.trans h1⟩

variable {D : PlanarMatching 0 n} {D' : PlanarMatching 0 n'} {y z : Fin (n + n') → ℝ}
  {V : Set (ℝ × ℝ)} {Q : PlanarMatching (n + n') 0} {e : Equiv.Perm (Fin (n + n'))} {b : ℝ}
  {μ : ℝ → ℝ} {T : Set (ℝ × ℝ)} {G : PlanarMatching (n + n') (n + n')} {c : ℕ}
  {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}

lemma IsLayering.top_gt (h : IsLayering D D' y V e z b μ T G c L) : -(103 / 100) < b := by
  obtain ⟨m, hm, h1⟩ := h.eq_one
  by_contra hb
  have := h1 m le_rfl
  rw [h.eq_zero m (by linarith [not_lt.1 hb])] at this
  exact zero_ne_one this

variable {K : Type*} [CommRing K] {A : Kˣ} {δ : K}

/-- **Side by side.** A layering with the upper sheet to the left of the lower one has the class of
the banded net of the two matchings side by side under the tangle. -/
theorem IsLayering.mk_eq_of_one (h : IsLayering D D' y V 1 z b μ T G c L)
    (hV : IsTop g y Q V)
    (val : PlanarMatching 0 (n + n') →
      SkeinModule (standardHandlebodyOrientation [g]) K A)
    (hval : ∀ P c L, IsBandedNet y P Q c 0 L →
      SkeinModule.mk (standardHandlebodyOrientation [g]) K A L = δ ^ c • val P) :
    SkeinModule.mk (standardHandlebodyOrientation [g]) K A L =
      δ ^ (c + PlanarMatching.loopCount (D.tensor D') G) •
        val ((D.tensor D' : PlanarMatching 0 (n + n')).comp G) := by
  obtain ⟨U, U', hU, hU', hL⟩ := h.sheets
  obtain ⟨hi, hVt, hVb⟩ := hV
  have hb := h.top_gt
  set u : Fin n → ℝ := fun i => z ((1 : Equiv.Perm (Fin (n + n'))) (Fin.castAdd n' i)) with hu
  set v : Fin n' → ℝ := fun i => z ((1 : Equiv.Perm (Fin (n + n'))) (Fin.natAdd n i)) with hv
  have hu' : StrictMono u := h.mono.comp (Fin.strictMono_castAdd n')
  have hv' : StrictMono v := h.mono.comp (Fin.strictMono_natAdd n)
  have huv : ∀ i j, u i < v j := fun i j => h.mono (by simp [Fin.lt_def]; omega)
  have hside : ∀ q ∈ U ∪ legSegments u (-(103 / 100)) b,
      ∀ q' ∈ U' ∪ legSegments v (-(103 / 100)) b, q.1 < q'.1 := by
    intro q hq q' hq'
    obtain ⟨i, hi'⟩ : ∃ i, q.1 ≤ u i := hq.elim
      (fun h' => (hU.hull q h').elim fun _ ⟨j, _, h₂⟩ => ⟨j, h₂⟩) fun ⟨_, i, h'⟩ => ⟨i, h'.le⟩
    obtain ⟨j, hj⟩ : ∃ j, v j ≤ q'.1 := hq'.elim
      (fun h' => (hU'.hull q' h').elim fun i ⟨_, h₁, _⟩ => ⟨i, h₁⟩) fun ⟨_, i, h'⟩ => ⟨i, h'.ge⟩
    linarith [huv i j]
  have hlow : ∀ {k : ℕ} {w : Fin k → ℝ} {P : PlanarMatching 0 k} {W : Set (ℝ × ℝ)},
      IsSheet w P W → ∀ q ∈ W ∪ legSegments w (-(103 / 100)) b, q.2 ≤ b := by
    rintro k w P W hW q (hq | hq)
    exacts [(hW.level_mem hq).2.trans hb.le, hq.1.2]
  have hhigh : ∀ q ∈ T ∪ (middleLegs y ∪ V), b ≤ q.2 := by
    rintro q (hq | hq | hq)
    exacts [(h.middle.level_mem hq).1, by linarith [(abs_le.1 hq.2).1, h.lt_top],
      by linarith [(hVt.level_mem hq).1, h.lt_top]]
  obtain ⟨L', hiso, hL'⟩ := hL.exists_flattened (l := fun _ => 0) contDiff_const
    (fun _ => ⟨le_rfl, zero_le_one⟩) (by
      have hz : ∀ {k : ℕ} {w : Fin k → ℝ} {P : PlanarMatching 0 k} {W : Set (ℝ × ℝ)} (ε : ℝ),
          IsSheet w P W → ∀ p ∈ W ∪ legSegments w (-(103 / 100)) b,
            p ∈ T ∪ (middleLegs y ∪ V) → sheetHeight ε μ p = 1 / 2 := fun ε hW p hp hp' =>
        sheetHeight_of_eq_zero ε (h.eq_zero _ (hhigh p hp'))
      intro p hp q hq e
      suffices e2 : p 2 = q 2 by
        ext i
        fin_cases i
        exacts [(congrArg Prod.fst e :), (congrArg Prod.snd e :), e2]
      obtain ⟨hp, -⟩ := hp
      obtain ⟨hq, -⟩ := hq
      simp only [layeredSet, mem_union, mem_lifted] at hp hq
      simp only at e
      rcases hp with (⟨hp, hp2⟩ | ⟨hp, hp2⟩) | ⟨hp, hp2⟩ <;>
        rcases hq with (⟨hq, hq2⟩ | ⟨hq, hq2⟩) | ⟨hq, hq2⟩ <;> rw [hp2, hq2] <;>
        (try rw [e] at hp) <;> (try rw [e])
      · exact absurd (hside _ hp _ hq) (lt_irrefl _)
      · exact hz 1 hU _ hp hq
      · exact absurd (hside _ hq _ hp) (lt_irrefl _)
      · exact hz (-1) hU' _ hp hq
      · exact (hz 1 hU _ hq hp).symm
      · exact (hz (-1) hU' _ hq hp).symm)
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso]
  have hL'' : IsUpright L' (lifted (fun _ => 1 / 2)
      (((U ∪ legSegments u (-(103 / 100)) b) ∪ (U' ∪ legSegments v (-(103 / 100)) b)) ∪
        (T ∪ (middleLegs y ∪ V)))) := by
    refine hL'.trans (congrArg _ ?_)
    simp only [layeredSet, image_union, flattenMap_lifted, lifted_union, mul_zero, add_zero]
  -- the banded net
  have hsheet : ∀ {k : ℕ} {w : Fin k → ℝ} {P : PlanarMatching 0 k} {W : Set (ℝ × ℝ)},
      IsSheet w P W → Injective w → IsPlanarTangle Fin.elim0 w (-(31 / 20)) b
        (W ∪ legSegments w (-(103 / 100)) b) P 0 := fun hW hw => by
    obtain ⟨lo, hlo, ht⟩ := hW.tangle
    have := (ht.change_low (lo' := -(31 / 20)) fun p hp => by
      linarith [(ht.level_mem hp).1]).stack (by norm_num) hb hw (isPlanarTangle_legSegments hw hb)
    rwa [PlanarMatching.comp_id, PlanarMatching.loopCount_id_right] at this
  have hbot := (hsheet hU hu'.injective).tensor (hsheet hU' hv'.injective)
    (Set.disjoint_left.2 fun q hq hq' => lt_irrefl _ (hside q hq q hq'))
  have happ : Fin.append u v = z := funext fun i => by
    induction i using Fin.addCases <;> simp [u, v]
  rw [happ, show Fin.append (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 = Fin.elim0 from
    funext fun i => i.elim0] at hbot
  have hfull := hbot.stack (by linarith) h.lt_top h.mono.injective h.middle
  have key := hval _ (0 + 0 + c + PlanarMatching.loopCount (D.tensor D') G) L'
    ⟨_, V, _, hi, hfull, hVt, ?_, ?_⟩
  · simpa using key
  · have hbound : ∀ {k : ℕ} {w : Fin k → ℝ} {P : PlanarMatching 0 k} {W : Set (ℝ × ℝ)},
        IsSheet w P W → (∀ i, w i ∈ Ioo (0 : ℝ) (3 * g + 6 / 5)) →
        ∀ q ∈ W ∪ legSegments w (-(103 / 100)) b,
          0 < q.1 ∧ q.1 < 3 * g + 6 / 5 ∧ |q.2| < 8 / 5 := by
      intro k w P W hW hw q hq
      have := hlow hW q hq
      have := h.lt_top
      rcases hq with hq | ⟨hq, i, hi'⟩
      · obtain ⟨i, j, h₁, h₂⟩ := hW.hull q hq
        exact ⟨(hw i).1.trans_le h₁, h₂.trans_lt (hw j).2,
          abs_lt.2 ⟨by linarith [(hW.level_mem hq).1], by linarith⟩⟩
      · exact ⟨hi' ▸ (hw i).1, hi' ▸ (hw i).2, abs_lt.2 ⟨by linarith [hq.1], by linarith⟩⟩
    rintro q (((hq | hq) | hq) | hq)
    · exact hbound hU (fun i => h.range_mem _) q hq
    · exact hbound hU' (fun i => h.range_mem _) q hq
    · exact ⟨(h.middle_mem q hq).1, (h.middle_mem q hq).2, abs_lt.2
        ⟨by linarith [(h.middle.level_mem hq).1], by linarith [(h.middle.level_mem hq).2]⟩⟩
    · exact hVb q hq
  · refine hL''.flat.trans (congrArg _ (congrArg _ ?_))
    ext q
    simp only [mem_union]
    tauto

end Canon.BHMVPlanar

end
