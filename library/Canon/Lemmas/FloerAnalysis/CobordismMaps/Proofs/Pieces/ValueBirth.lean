/-
Births do not change the value.
-/
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.BirthPullback
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.BirthShrink
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.OrderedHeights
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.SameSides
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Value

/-!
# Births and the value of an ordered height

A birth between ordered heights is first shrunk along ordered heights into a short interval of
values.  If the two new indices are of one class it lies in one piece, whose map it keeps;
otherwise it is a cancelling pair in a strip around the separating level, whose two maps compose
to the one of the strip without critical points.  So all ordered heights of a based cobordism
have one value.

## Main results

* `FloerAnalysis.PieceMaps.classComp_eq_of_birth`: a cancelling birth across a cut;
* `FloerAnalysis.PieceMaps.value_eq_of_isBirth`: births;
* `FloerAnalysis.PieceMaps.value_eq_of_isOrdered`: independence of the ordered height.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FloerAnalysis

namespace Piece

variable {X X' Y : BasedThreeManifold}

/-- A birth with values in an interval has no effect on the comparisons with values outside. -/
theorem IsBirthVia.sameSides {W : BasedCobordism X X'} {f g : W.bordism.carrier → ℝ} {j : ℕ}
    {a c : ℝ} {ψ : OpenPartialHomeomorph W.bordism.carrier (HandleCalculus.BirthModel.Space 3)}
    (h : IsBirthVia W f g j a c ψ) {u u' : ℝ}
    (hin : ∀ x ∈ ψ.source, f x ∈ Ioo u u' ∧ g x ∈ Ioo u u') {t : ℝ} (ht : t ≤ u ∨ u' ≤ t)
    (x : W.bordism.carrier) : (g x ≤ t ↔ f x ≤ t) ∧ (t ≤ g x ↔ t ≤ f x) := by
  by_cases hx : x ∈ ψ.source
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hin x hx
    rcases ht with ht | ht <;> constructor <;> constructor <;> intro e <;> linarith
  · rw [h.eq_outside x hx]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- Critical values outside the interval of a birth are those of the old function. -/
theorem IsBirthVia.old_of_isCriticalPoint {W : BasedCobordism X X'}
    {f g : W.bordism.carrier → ℝ} {j : ℕ} {a c : ℝ}
    {ψ : OpenPartialHomeomorph W.bordism.carrier (HandleCalculus.BirthModel.Space 3)}
    (h : IsBirthVia W f g j a c ψ) {x : W.bordism.carrier}
    (hx : IsCriticalPoint (𝓡∂ 4) g x) (hxs : x ∉ ψ.source) :
    IsCriticalPoint (𝓡∂ 4) f x ∧ g x = f x ∧
      morseIndexB (𝓡∂ 4) g x = morseIndexB (𝓡∂ 4) f x := by
  rcases h.index_of_isCriticalPoint hx with ⟨h1, -⟩ | ⟨-, hev⟩
  · exact absurd h1 hxs
  · exact ⟨(isCriticalPoint_congr_of_eventuallyEq hev).1 hx, hev.eq_of_nhds,
      morseIndex_congr_of_eventuallyEq hev⟩

/-- An index is at most four. -/
theorem morseIndexB_le_four {W : BasedCobordism X X'} (f : W.bordism.carrier → ℝ)
    (x : W.bordism.carrier) : morseIndexB (𝓡∂ 4) f x ≤ 4 :=
  (morseIndex_le_finrank f x).trans_eq finrank_euclideanSpace_fin

/-- The upper part of an ordered height, cut at a value below two thirds under which nothing of
index above one is critical, falls into the two higher classes. -/
theorem IsOrdered.highProp_right {P : Piece X X'} (hP : P.IsOrdered) {L : Piece X Y}
    {B : Piece Y X'} {u : ℝ} {j₁ : L.cob.bordism.carrier → P.cob.bordism.carrier}
    {j₂ : B.cob.bordism.carrier → P.cob.bordism.carrier} (hc : P.IsCutVia L B u j₁ j₂)
    (hL : L.IsHeight) (hB : B.IsHeight) (hu : u < 2 / 3)
    (hhigh : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → u < P.fn x →
      2 ≤ morseIndexB (𝓡∂ 4) P.fn x) : PieceMaps.highProp B := by
  obtain ⟨φ, -, hd, hf⟩ := hc.right.reparam
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  have hreg : ∀ x, P.fn x = u → ¬ IsCriticalPoint (𝓡∂ 4) P.fn x :=
    fun x hx => hc.not_isCriticalPoint hL hx
  obtain ⟨z, hz⟩ := hP.1.exists_eq (v := 2 / 3) (by norm_num)
  obtain ⟨r, hr⟩ : z ∈ range j₂ := hc.right.range_eq.ge (show u ≤ P.fn z by linarith)
  have hφr : φ (B.fn r) = 2 / 3 := by rw [← hf, hr, hz]
  have hr01 : B.fn r ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨(hB.mem_Icc r).1.lt_of_ne' fun e => ?_, (hB.mem_Icc r).2.lt_of_ne fun e => ?_⟩
    · obtain ⟨q, hq⟩ := (hB.eq_zero_iff r).1 e
      have := hc.fn_seam q
      rw [hc.seam, hq, hr, hz] at this
      linarith
    · obtain ⟨q, hq⟩ := (hB.eq_one_iff r).1 e
      have := congrArg P.fn (hc.apply_outEnd q)
      rw [hq, hr, hz, hP.1.apply_outEnd] at this
      norm_num at this
  have key : ∀ x, IsCriticalPoint (𝓡∂ 4) B.fn x → B.fn x ≠ B.fn r ∧
      (B.fn x < B.fn r → morseIndexB (𝓡∂ 4) B.fn x = 2) ∧
      (B.fn r < B.fn x → 3 ≤ morseIndexB (𝓡∂ 4) B.fn x) := fun x hx => by
    obtain ⟨hiff, hside⟩ := hc.isCriticalPoint_right hP.1 hreg hB x
    obtain ⟨hux, hidx⟩ := hside hx
    obtain ⟨hl, hmid, hh⟩ := hP.2 _ (hiff.1 hx)
    have h2 := hhigh _ (hiff.1 hx) hux
    rw [hidx]
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rcases h2.eq_or_lt with e2 | e2
      · linarith [(hmid e2.symm).2, hf x, congrArg φ e]
      · linarith [hh e2, hf x, congrArg φ e]
    · by_contra hne
      linarith [hh (by omega), hf x, hm e]
    · by_contra hne
      linarith [(hmid (by omega)).2, hf x, hm e]
  obtain ⟨Z, Q₁, Q₂, hcut, h₁, h₂⟩ := hB.exists_isCut_of_indices hr01
    (fun x hx hcx => (key x hcx).1 hx) (s := block 1) (t := block 2)
    (fun i hi => by simp [block] at hi; omega) (fun i hi => by simp [block] at hi; omega)
    (fun x hx hlt => by simpa [block] using (key x hx).2.1 hlt)
    (fun x hx hlt => by
      have := (key x hx).2.2 hlt
      have := morseIndexB_le_four B.fn x
      simp [block]
      omega)
  exact ⟨Z, Q₁, Q₂, B.fn r, ⟨hB, hcut, h₁, h₂⟩, h₁, h₂⟩

end Piece

namespace PieceMaps

open Piece

variable {R : Type*} [Semiring R] {M : BasedThreeManifold → Type*}
  [∀ X, AddCommMonoid (M X)] [∀ X, Module R (M X)] (D : PieceMaps R M)
  {X X' : BasedThreeManifold}

/-- **A cancelling birth across a cut between two classes** does not change the composite. -/
theorem classComp_eq_of_birth (k : Fin 2) {t : Set ℕ} {q : PieceProp}
    {b : ∀ {X X' : BasedThreeManifold}, Piece X X' → M X →ₗ[R] M X'}
    (hst : IsClassPair (block k.castSucc) t) (hb : D.IsUpperFamily t q b)
    (hext : ∀ {X Y X' : BasedThreeManifold} (P : Piece X X') (S : Piece X Y) (B : Piece Y X')
      (v : ℝ), P.IsHeight → P.IsCut S B v → S.HasIndices (block k.succ) → B.IsHeight → q B →
        q P ∧ b P = (b B).comp (D.map k.succ S))
    {W : BasedCobordism X X'} {f g : W.bordism.carrier → ℝ} (hf : Piece.IsHeight ⟨W, f⟩)
    (hg : Piece.IsHeight ⟨W, g⟩) {a c : ℝ}
    {ψ : OpenPartialHomeomorph W.bordism.carrier (HandleCalculus.BirthModel.Space 3)}
    (hψ : IsBirthVia W f g (k + 1) a c ψ) {u v u' : ℝ} (hu : 0 < u) (huv : u < v) (hvu : v < u')
    (hu' : u' < 1) (hin : ∀ x ∈ ψ.source, f x ∈ Ioo u u' ∧ g x ∈ Ioo u u')
    (hno : ∀ x, IsCriticalPoint (𝓡∂ 4) f x → f x ∉ Icc u u')
    (hlow : ∀ x, IsCriticalPoint (𝓡∂ 4) f x → f x < u →
      morseIndexB (𝓡∂ 4) f x ∈ block k.castSucc)
    (hhigh : ∀ x, IsCriticalPoint (𝓡∂ 4) f x → u' < f x → 2 ≤ morseIndexB (𝓡∂ 4) f x)
    (hsep : ∀ x, IsCriticalPoint (𝓡∂ 4) g x → g x ≠ v ∧
      (g x < v → morseIndexB (𝓡∂ 4) g x ≤ k + 1) ∧ (v < g x → k + 2 ≤ morseIndexB (𝓡∂ 4) g x))
    (hq : ∀ (Y : BasedThreeManifold) (Q : Piece X Y) (B : Piece Y X')
      (j₁ : Q.cob.bordism.carrier → W.bordism.carrier)
      (j₂ : B.cob.bordism.carrier → W.bordism.carrier),
      IsCutVia ⟨W, f⟩ Q B u' j₁ j₂ → Q.IsHeight → B.IsHeight → q B) :
    classProp (block k.castSucc) t (fun P => P.HasIndices (block k.castSucc)) q
        ⟨W, f⟩ ∧
      classProp (block k.castSucc) t (fun P => P.HasIndices (block k.castSucc)) q ⟨W, g⟩ ∧
      classComp (block k.castSucc) t (fun P => P.HasIndices (block k.castSucc)) q
          (fun P => D.map k.castSucc P) b ⟨W, g⟩ =
        classComp (block k.castSucc) t (fun P => P.HasIndices (block k.castSucc)) q
          (fun P => D.map k.castSucc P) b ⟨W, f⟩ := by
  have hcs : ∀ i ∈ block k.castSucc, i ≤ 2 := fun i hi => by
    fin_cases k <;> simp [block] at hi <;> omega
  have hk1 : ({(k : ℕ) + 1} : Set ℕ) ⊆ block k.castSucc := by fin_cases k <;> simp [block]
  have hk2 : ({(k : ℕ) + 2} : Set ℕ) ⊆ block k.succ := by fin_cases k <;> simp [block]
  have hregu : ∀ {t}, t ∈ Icc u u' → ∀ x, f x = t → ¬ IsCriticalPoint (𝓡∂ 4) f x :=
    fun ht x hx hc => hno x hc (hx.symm ▸ ht)
  -- cut at `u'`, then the lower part at the image of `u`
  obtain ⟨Y, Q, B, j₁, j₂, hc, hQ, hB⟩ := hf.exists_cut_affine (u := u') ⟨by linarith, hu'⟩
    (hregu ⟨by linarith, le_rfl⟩) (s := {0, 1, 2}) (t := {2, 3, 4})
    (fun i hi => by simp at hi; omega) (fun i hi => by simp at hi; omega)
    (fun x hx hxu => by
      have := hcs _ (hlow x hx (lt_of_not_ge fun e => hno x hx ⟨e, hxu.le⟩))
      simp
      omega)
    (fun x hx hxu => by
      have := hhigh x hx hxu
      have := morseIndexB_le_four f x
      simp
      omega)
  have hqB := hq Y _ _ j₁ j₂ hc hQ.1 hB.1
  have hu'0 : 0 < u' := by linarith
  set w := u'⁻¹ * u
  have hw : w ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos (inv_pos.2 hu'0) hu, by
    rw [inv_mul_lt_one₀ hu'0]; linarith⟩
  have hlo : ∀ x t, lowerFn f u' j₁ x ≤ u'⁻¹ * t ↔ f (j₁ x) ≤ t := fun x t =>
    mul_le_mul_iff_of_pos_left (inv_pos.2 hu'0)
  have hfQ : ∀ x, IsCriticalPoint (𝓡∂ 4) (lowerFn f u' j₁) x →
      IsCriticalPoint (𝓡∂ 4) f (j₁ x) ∧ f (j₁ x) < u ∧
        morseIndexB (𝓡∂ 4) (lowerFn f u' j₁) x ∈ block k.castSucc := fun x hx => by
    obtain ⟨hiff, hside⟩ := hc.isCriticalPoint_left hf (hregu ⟨by linarith, le_rfl⟩) hQ.1 x
    obtain ⟨hlt, hidx⟩ := hside hx
    have hcx := hiff.1 hx
    have hxu : f (j₁ x) < u := lt_of_not_ge fun e => hno _ hcx ⟨e, hlt.le⟩
    exact ⟨hcx, hxu, hidx ▸ hlow _ hcx hxu⟩
  have hregw : ∀ x, lowerFn f u' j₁ x = w → ¬ IsCriticalPoint (𝓡∂ 4) (lowerFn f u' j₁) x :=
    fun x hx hcx => (hfQ x hcx).2.1.not_ge
      (le_of_not_gt fun e => ((mul_lt_mul_iff_of_pos_left (inv_pos.2 hu'0)).2 e).ne hx)
  obtain ⟨Z, L, S, k₁, k₂, hd, hL, hS⟩ := hQ.1.exists_cut_affine hw hregw
    (s := block k.castSucc) (t := ∅) hcs (fun i hi => hi.elim) (fun x hx _ => (hfQ x hx).2.2)
    (fun x hx hlt => absurd (hfQ x hx).2.1 (not_lt.2 (le_of_not_gt fun e =>
      hlt.not_ge ((hlo x u).2 e.le))))
  -- the two cuts for the new function
  have hreg' : ∀ {t}, t ≤ u ∨ u' ≤ t → (∀ x, f x = t → ¬ IsCriticalPoint (𝓡∂ 4) f x) →
      ∀ x, g x = t → ¬ IsCriticalPoint (𝓡∂ 4) g x := fun ht hr x hx hcx => by
    by_cases hxs : x ∈ ψ.source
    · obtain ⟨-, h1, h2⟩ := hin x hxs
      rcases ht with ht | ht <;> linarith
    · obtain ⟨h1, h2, -⟩ := hψ.old_of_isCriticalPoint hcx hxs
      exact hr x (h2 ▸ hx) h1
  obtain ⟨hQg, hBg, hcg⟩ := hc.exists_sameSides hf hQ.1 hB.1 (g := g) hg
    (fun x => (hψ.sameSides hin (.inr le_rfl) x).1) (fun x => (hψ.sameSides hin (.inr le_rfl) x).2)
    (hreg' (.inr le_rfl) (hregu ⟨by linarith, le_rfl⟩))
  have hBeq : upperFn g u' j₂ = upperFn f u' j₂ := funext fun x => by
    have hx : u' ≤ f (j₂ x) := hc.right.range_eq.subset ⟨x, rfl⟩
    have : j₂ x ∉ ψ.source := fun hs => (hin _ hs).1.2.not_ge hx
    simp only [upperFn, hψ.eq_outside _ this]
  have hwu : ∀ x, lowerFn g u' j₁ x ≤ w ↔ g (j₁ x) ≤ u := fun x =>
    mul_le_mul_iff_of_pos_left (inv_pos.2 hu'0)
  have hwu' : ∀ x, w ≤ lowerFn g u' j₁ x ↔ u ≤ g (j₁ x) := fun x =>
    mul_le_mul_iff_of_pos_left (inv_pos.2 hu'0)
  have hregwg : ∀ x, lowerFn g u' j₁ x = w →
      ¬ IsCriticalPoint (𝓡∂ 4) (lowerFn g u' j₁) x := fun x hx hcx => by
    have hx' : g (j₁ x) = u := le_antisymm ((hwu x).1 hx.le) ((hwu' x).1 hx.ge)
    exact hreg' (.inl le_rfl) (hregu ⟨le_rfl, by linarith⟩) _ hx'
      ((hcg.isCriticalPoint_left hg (hreg' (.inr le_rfl) (hregu ⟨by linarith, le_rfl⟩)) hQg x).1.1
        hcx)
  obtain ⟨hLg, hSg, hdg⟩ := hd.exists_sameSides hQ.1 hL.1 hS.1 (g := lowerFn g u' j₁) hQg
    (fun x => (hwu x).trans ((hψ.sameSides hin (.inl le_rfl) _).1.trans (hlo x u).symm))
    (fun x => (hwu' x).trans ((hψ.sameSides hin (.inl le_rfl) _).2.trans
      (mul_le_mul_iff_of_pos_left (inv_pos.2 hu'0)).symm)) hregwg
  have hLeq : lowerFn (lowerFn g u' j₁) w k₁ = lowerFn (lowerFn f u' j₁) w k₁ := funext fun x => by
    have hx : f (j₁ (k₁ x)) ≤ u := (hlo _ u).1 (hd.left.range_eq.subset ⟨x, rfl⟩)
    have : j₁ (k₁ x) ∉ ψ.source := fun hs => (hin _ hs).1.1.not_ge hx
    simp only [lowerFn, hψ.eq_outside _ this]
  -- the strip
  set Sf : Piece Z Y := ⟨S, upperFn (lowerFn f u' j₁) w k₂⟩
  set Sg : Piece Z Y := ⟨S, upperFn (lowerFn g u' j₁) w k₂⟩
  have hside := hc.left.trans hd.right
  have hval : ∀ x, u ≤ f (j₁ (k₂ x)) ∧ f (j₁ (k₂ x)) ≤ u' := fun x => by
    refine ⟨?_, hc.left.range_eq.subset ⟨k₂ x, rfl⟩⟩
    exact (mul_le_mul_iff_of_pos_left (inv_pos.2 hu'0)).1 (hd.right.range_eq.subset ⟨x, rfl⟩)
  obtain ⟨a', c', ψ', hbS, hsrc⟩ := hψ.pullback (P := ⟨W, f⟩) (Q := Sf) hside
    (fun x hx => by
      obtain ⟨⟨h1, h2⟩, -⟩ := hin x hx
      obtain ⟨y, rfl⟩ := hc.left.range_eq.ge (show f x ≤ u' from h2.le)
      exact ⟨y, (mul_le_mul_iff_of_pos_left (inv_pos.2 hu'0)).2 h1.le, rfl⟩)
    (fun x hx => by
      rw [(𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint]
      intro hxb
      obtain ⟨⟨h1, h2⟩, -⟩ := hin _ hx
      have hxb' : x ∈ (𝓡∂ 4).boundary S.bordism.carrier := hxb
      rw [S.bordism.boundary_eq, BordismB.image_inCollar_zero,
        BordismB.image_outCollar_zero] at hxb'
      rcases hxb' with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · have := hd.fn_seam z
        rw [hd.seam] at this
        exact h1.ne' ((mul_right_inj' (inv_ne_zero hu'0.ne')).1 this)
      · exact h2.ne ((congrArg (fun y => f (j₁ y)) (hd.apply_outEnd z)).trans (hc.fn_seam z)))
    (f' := Sf.fn) (g' := Sg.fn) (α := (1 - w)⁻¹ * u'⁻¹) (β := (1 - w)⁻¹ * -w)
    (mul_pos (inv_pos.2 (sub_pos.2 hw.2)) (inv_pos.2 hu'0))
    (fun x => by simp only [Sf, upperFn, lowerFn, comp_apply]; ring)
    (fun x => by simp only [Sg, upperFn, lowerFn, comp_apply]; ring)
  -- the cut of the strip at the value
  set v' := (1 - w)⁻¹ * (u'⁻¹ * v + -w)
  have hSv : ∀ x, (Sg.fn x < v' ↔ g (j₁ (k₂ x)) < v) ∧ (v' < Sg.fn x ↔ v < g (j₁ (k₂ x))) :=
    fun x => by
      simp only [Sg, v', upperFn, lowerFn, mul_lt_mul_iff_of_pos_left (inv_pos.2 (sub_pos.2 hw.2)),
        add_lt_add_iff_right, mul_lt_mul_iff_of_pos_left (inv_pos.2 hu'0), and_self]
  have hv' : v' ∈ Ioo (0 : ℝ) 1 := by
    have h1 : w < u'⁻¹ * v := (mul_lt_mul_iff_of_pos_left (inv_pos.2 hu'0)).2 huv
    have h2 : u'⁻¹ * v < 1 := by rw [inv_mul_lt_one₀ hu'0]; exact hvu
    exact ⟨mul_pos (inv_pos.2 (sub_pos.2 hw.2)) (by linarith),
      by rw [inv_mul_lt_one₀ (sub_pos.2 hw.2)]; linarith⟩
  have hSidx : ∀ x, IsCriticalPoint (𝓡∂ 4) Sg.fn x → Sg.fn x ≠ v' ∧
      (Sg.fn x < v' → morseIndexB (𝓡∂ 4) Sg.fn x = k + 1) ∧
      (v' < Sg.fn x → morseIndexB (𝓡∂ 4) Sg.fn x = k + 2) := fun x hx => by
    have hregt := hreg' (.inr le_rfl) (hregu ⟨by linarith, le_rfl⟩)
    obtain ⟨hiff, hs⟩ := hdg.isCriticalPoint_right hQg hregwg hSg x
    obtain ⟨hiff', hs'⟩ := hcg.isCriticalPoint_left hg hregt hQg (k₂ x)
    have hcx := hiff'.1 (hiff.1 hx)
    obtain ⟨hne, hsl, hsr⟩ := hsep _ hcx
    rw [(hs hx).2, (hs' (hiff.1 hx)).2, (hSv x).1, (hSv x).2]
    have hxs : j₁ (k₂ x) ∈ ψ.source := by
      by_contra hxs
      obtain ⟨h1, h2, -⟩ := hψ.old_of_isCriticalPoint hcx hxs
      exact hno _ h1 (hval x)
    have hi : morseIndexB (𝓡∂ 4) g (j₁ (k₂ x)) = k + 1 ∨
        morseIndexB (𝓡∂ 4) g (j₁ (k₂ x)) = k + 2 :=
      (hψ.index_of_isCriticalPoint hcx).elim (·.2) fun h => absurd hxs h.1
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rcases hne.lt_or_gt with h | h
      · exact ((hSv x).1.2 h).ne e
      · exact ((hSv x).2.2 h).ne' e
    · have := hsl e
      show morseIndexB (𝓡∂ 4) g (j₁ (k₂ x)) = _
      omega
    · have := hsr e
      show morseIndexB (𝓡∂ 4) g (j₁ (k₂ x)) = _
      omega
  obtain ⟨V, Q₁, Q₂, hSc, hQ₁, hQ₂⟩ := hSg.exists_isCut_of_indices hv'
    (fun x hx hcx => (hSidx x hcx).1 hx) (s := {(k : ℕ) + 1}) (t := {(k : ℕ) + 2})
    (fun i hi => by have := k.isLt; simp at hi; omega) (fun i hi => by simp at hi; omega)
    (fun x hx hlt => (hSidx x hx).2.1 hlt) (fun x hx hlt => (hSidx x hx).2.2 hlt)
  have hcancel := D.map_cancel k S Sf.fn Sg.fn Q₁ Q₂ v' hS
    (isBirth_iff.2 ⟨a', c', ψ', hbS⟩) hSc hQ₁ hQ₂
  -- the old function
  obtain ⟨E, l, w₁, m₁, m₂, hE, hPE, hEc⟩ := hc.exists_assoc_left hf hQ.1 hB.1 hL.1 hS.1 hd
  obtain ⟨hqE, hbE⟩ := hext E Sf ⟨B, upperFn f u' j₂⟩ _ hE (isCut_iff.2 ⟨_, _, hEc⟩)
    (hS.mono (empty_subset _)) hB.1 hqB
  have hPc : Piece.IsClassCut ⟨W, f⟩ ⟨L, lowerFn (lowerFn f u' j₁) w k₁⟩ E (block k.castSucc) t
      _ := ⟨hf, isCut_iff.2 ⟨_, _, hPE⟩, hL, hb.hasIndices E hqE⟩
  -- the new function
  rw [hBeq] at hcg
  rw [hLeq] at hdg hLg
  obtain ⟨j₃, j₄, hSc'⟩ := isCut_iff.1 hSc
  obtain ⟨L₁, l₁, w₂, n₁, n₂, hL₁, hQL, hL₁c⟩ :=
    hdg.exists_assoc_right hQg hL.1 hSg hQ₁.1 hQ₂.1 hSc'
  have hL₁k : L₁.HasIndices (block k.castSucc) :=
    (isCut_iff.2 ⟨_, _, hL₁c⟩).hasIndices hL₁ hL (hQ₁.mono hk1)
  obtain ⟨E', l', w₃, m₃, m₄, hE', hPE', hEc'⟩ :=
    hcg.exists_assoc_left hg hQg hB.1 hL₁ hQ₂.1 hQL
  obtain ⟨hqE', hbE'⟩ := hext E' Q₂ ⟨B, upperFn f u' j₂⟩ _ hE' (isCut_iff.2 ⟨_, _, hEc'⟩)
    (hQ₂.mono hk2) hB.1 hqB
  have hPc' : Piece.IsClassCut ⟨W, g⟩ L₁ E' (block k.castSucc) t _ :=
    ⟨hg, isCut_iff.2 ⟨_, _, hPE'⟩, hL₁k, hb.hasIndices E' hqE'⟩
  refine ⟨⟨_, _, E, _, hPc, hL, hqE⟩, ⟨_, _, E', _, hPc', hL₁k, hqE'⟩, ?_⟩
  rw [D.classComp_eq_of_classCut hst (D.isLowerFamily_map _) hb hPc hL hqE,
    D.classComp_eq_of_classCut hst (D.isLowerFamily_map _) hb hPc' hL₁k hqE', hbE, hbE',
    D.map_cut _ L₁ _ Q₁ w₂ hL₁k hL (hQ₁.mono hk1) (isCut_iff.2 ⟨_, _, hL₁c⟩),
    D.map_of_noCritical k.succ 0 Sf hS, ← hcancel]
  simp only [LinearMap.comp_assoc]

/-- **A thin birth between ordered heights does not change the value.** -/
theorem value_eq_of_thinBirth {W : BasedCobordism X X'} {f g : W.bordism.carrier → ℝ}
    (hf : Piece.IsOrdered ⟨W, f⟩) (hg : Piece.IsOrdered ⟨W, g⟩) {j : ℕ} {a c : ℝ}
    {ψ : OpenPartialHomeomorph W.bordism.carrier (HandleCalculus.BirthModel.Space 3)}
    (hψ : IsBirthVia W f g j a c ψ) {u u' : ℝ}
    (hin : ∀ x ∈ ψ.source, f x ∈ Ioo u u' ∧ g x ∈ Ioo u u') (h0 : j = 0 → u' < 1 / 3)
    (h3 : j = 3 → 2 / 3 < u)
    (h1 : j = 1 → 0 < u ∧ u < 1 / 3 ∧ 1 / 3 < u' ∧ u' < 2 / 3 ∧
      ∀ x, IsCriticalPoint (𝓡∂ 4) f x → f x ∉ Icc u u')
    (h2 : j = 2 → 1 / 3 < u ∧ u < 2 / 3 ∧ 2 / 3 < u' ∧ u' < 1 ∧
      ∀ x, IsCriticalPoint (𝓡∂ 4) f x → f x ∉ Icc u u') :
    D.value ⟨W, g⟩ = D.value ⟨W, f⟩ := by
  have hlow : ∀ {h : W.bordism.carrier → ℝ}, Piece.IsOrdered ⟨W, h⟩ →
      ∀ x, IsCriticalPoint (𝓡∂ 4) h x →
        (h x < 1 / 3 → morseIndexB (𝓡∂ 4) h x ≤ 1) ∧
        (1 / 3 < h x → 2 ≤ morseIndexB (𝓡∂ 4) h x) ∧
        (h x < 2 / 3 → morseIndexB (𝓡∂ 4) h x ≤ 2) ∧
        (2 / 3 < h x → 3 ≤ morseIndexB (𝓡∂ 4) h x) ∧ h x ≠ 1 / 3 ∧ h x ≠ 2 / 3 := by
    intro h ho x hx
    obtain ⟨hl, hm, hh⟩ : (morseIndexB (𝓡∂ 4) h x ≤ 1 → h x < 1 / 3) ∧
        (morseIndexB (𝓡∂ 4) h x = 2 → 1 / 3 < h x ∧ h x < 2 / 3) ∧
        (3 ≤ morseIndexB (𝓡∂ 4) h x → 2 / 3 < h x) := ho.2 x hx
    rcases le_or_gt (morseIndexB (𝓡∂ 4) h x) 1 with e | e
    · have := hl e
      exact ⟨fun _ => e, fun _ => by linarith, fun _ => by omega, fun _ => by linarith,
        by linarith, by linarith⟩
    rcases (show 2 ≤ morseIndexB (𝓡∂ 4) h x from e).eq_or_lt with e | e
    · have := hm e.symm
      exact ⟨fun _ => by linarith, fun _ => e.le, fun _ => e.ge, fun _ => by linarith,
        by linarith, by linarith⟩
    · have := hh e
      exact ⟨fun _ => by linarith, fun _ => by omega, fun _ => by linarith, fun _ => e,
        by linarith, by linarith⟩
  by_cases hj1 : j = 1
  · subst hj1
    obtain ⟨hu0, hu1, h1u, hu2, hno⟩ := h1 rfl
    exact (D.classComp_eq_of_birth 0 isClassPair_zero D.isUpperFamily_high
      (fun P S B v hP hc hS hB hqB => D.classComp_cut isClassPair_one_two
        (D.isUpperFamily_map 2) hP hc hS hB hqB)
      hf.1 hg.1 hψ hu0 hu1 h1u (by linarith) hin hno
      (fun x hx hlt => by
        have := (hlow hf x hx).1 (by linarith)
        simp [block]
        omega)
      (fun x hx hlt => (hlow hf x hx).2.1 (by linarith))
      (fun x hx => ⟨(hlow hg x hx).2.2.2.2.1, fun e => (hlow hg x hx).1 e,
        fun e => (hlow hg x hx).2.1 e⟩)
      fun Y Q B j₁ j₂ hc hQ hB => hf.highProp_right hc hQ hB hu2
        fun x hx hlt => (hlow hf x hx).2.1
          (show 1 / 3 < f x by linarith [show u' < f x from hlt])).2.2
  -- otherwise the lowest class is cut off at one third
  have hthird : (1 / 3 : ℝ) ≤ u ∨ u' ≤ 1 / 3 := by
    rcases (show j = 0 ∨ j = 2 ∨ j = 3 by have := hψ.le; omega) with rfl | rfl | rfl
    · exact .inr (h0 rfl).le
    · exact .inl (h2 rfl).1.le
    · exact .inl (by linarith [h3 rfl])
  have hreg : ∀ {h : W.bordism.carrier → ℝ}, Piece.IsOrdered ⟨W, h⟩ →
      ∀ x, h x = 1 / 3 → ¬ IsCriticalPoint (𝓡∂ 4) h x := fun ho x hx hcx =>
    (hlow ho x hcx).2.2.2.2.1 hx
  obtain ⟨Y, L, B, j₁, j₂, hc, hL, hB⟩ := hf.1.exists_cut_affine (u := 1 / 3) (by norm_num)
    (hreg hf) (s := block 0) (t := {2, 3, 4}) (fun i hi => by simp [block] at hi; omega)
    (fun i hi => by simp at hi; omega)
    (fun x hx hlt => by have := (hlow hf x hx).1 hlt; simp [block]; omega)
    (fun x hx hlt => by
      have := (hlow hf x hx).2.1 hlt
      have := morseIndexB_le_four f x
      simp
      omega)
  obtain ⟨hLg, hBg, hcg⟩ := hc.exists_sameSides hf.1 hL.1 hB.1 (g := g) hg.1
    (fun x => (hψ.sameSides hin hthird x).1) (fun x => (hψ.sameSides hin hthird x).2) (hreg hg)
  have hLg' := hcg.hasIndices_left hg.1 (hreg hg) hLg (s := block 0) fun x hx hlt => by
    have := (hlow hg x hx).1 hlt
    simp [block]
    omega
  have hqB := hf.highProp_right hc hL.1 hB.1 (by norm_num) fun x hx hlt => (hlow hf x hx).2.1 hlt
  have hqBg := hg.highProp_right hcg hLg hBg (by norm_num) fun x hx hlt => (hlow hg x hx).2.1 hlt
  simp only [value]
  rw [D.classComp_eq_of_classCut isClassPair_zero (D.isLowerFamily_map 0)
      D.isUpperFamily_high ⟨hg.1, isCut_iff.2 ⟨_, _, hcg⟩, hLg',
        D.isUpperFamily_high.hasIndices _ hqBg⟩ hLg' hqBg,
    D.classComp_eq_of_classCut isClassPair_zero (D.isLowerFamily_map 0) D.isUpperFamily_high
      ⟨hf.1, isCut_iff.2 ⟨_, _, hc⟩, hL, D.isUpperFamily_high.hasIndices _ hqB⟩ hL hqB]
  by_cases hj0 : j = 0
  · subst hj0
    have hx3 : ∀ x ∈ ψ.source, f x < 1 / 3 := fun x hx => (hin x hx).1.2.trans (h0 rfl)
    have hBeq : upperFn g (1 / 3) j₂ = upperFn f (1 / 3) j₂ := funext fun x => by
      have : j₂ x ∉ ψ.source := fun hs =>
        (hx3 _ hs).not_ge (hc.right.range_eq.subset ⟨x, rfl⟩)
      simp only [upperFn, hψ.eq_outside _ this]
    obtain ⟨a', c', ψ', hbL, -⟩ := hψ.pullback (P := ⟨W, f⟩) hc.left
      (fun x hx => (hx3 x hx).le)
      (fun x hx => by
        rw [(𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint]
        intro hxb
        rcases hc.boundary_left x hxb with e | e
        · exact (hx3 _ hx).ne e
        · exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hψ.source_subset hx) e)
      (f' := lowerFn f (1 / 3) j₁) (g' := lowerFn g (1 / 3) j₁) (α := (1 / 3)⁻¹) (β := 0)
      (by norm_num) (fun x => (add_zero _).symm) (fun x => (add_zero _).symm)
    rw [hBeq, D.map_birth 0 L _ _ 0 hL hLg' (isBirth_iff.2 ⟨a', c', ψ', hbL⟩)]
  -- the birth lies above one third
  have hu13 : 1 / 3 < u := by
    rcases (show j = 2 ∨ j = 3 by have := hψ.le; omega) with rfl | rfl
    · exact (h2 rfl).1
    · linarith [h3 rfl]
  have hx3 : ∀ x ∈ ψ.source, 1 / 3 < f x := fun x hx => hu13.trans (hin x hx).1.1
  have hLeq : lowerFn g (1 / 3) j₁ = lowerFn f (1 / 3) j₁ := funext fun x => by
    have : j₁ x ∉ ψ.source := fun hs =>
      (hx3 _ hs).not_ge (hc.left.range_eq.subset ⟨x, rfl⟩)
    simp only [lowerFn, hψ.eq_outside _ this]
  rw [hLeq]
  refine congrArg (fun φ => LinearMap.comp φ (D.map 0 ⟨L, lowerFn f (1 / 3) j₁⟩)) ?_
  obtain ⟨a', c', ψ', hbB, hsrc⟩ := hψ.pullback (P := ⟨W, f⟩) hc.right
    (fun x hx => (hx3 x hx).le)
    (fun x hx => by
      rw [(𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint]
      intro hxb
      rcases hc.boundary_right x hxb with e | e
      · exact (hx3 _ hx).ne' e
      · exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hψ.source_subset hx) e)
    (f' := upperFn f (1 / 3) j₂) (g' := upperFn g (1 / 3) j₂) (α := (1 - 1 / 3)⁻¹)
    (β := (1 - 1 / 3)⁻¹ * -(1 / 3)) (by norm_num) (fun x => mul_add _ _ _) (fun x => mul_add _ _ _)
  set ρ : ℝ → ℝ := fun z => (1 - 1 / 3)⁻¹ * (z + -(1 / 3)) with hρ
  have hρm : StrictMono ρ := fun x y hxy => by simp only [hρ]; norm_num; linarith
  have hcrit : ∀ {h : W.bordism.carrier → ℝ}, Piece.IsOrdered ⟨W, h⟩ →
      ∀ {ℓ : L.bordism.carrier → ℝ},
        IsCutVia ⟨W, h⟩ ⟨L, ℓ⟩ ⟨B, upperFn h (1 / 3) j₂⟩ (1 / 3) j₁ j₂ →
      Piece.IsHeight ⟨B, upperFn h (1 / 3) j₂⟩ →
      ∀ x, IsCriticalPoint (𝓡∂ 4) (upperFn h (1 / 3) j₂) x →
        IsCriticalPoint (𝓡∂ 4) h (j₂ x) ∧
          morseIndexB (𝓡∂ 4) (upperFn h (1 / 3) j₂) x = morseIndexB (𝓡∂ 4) h (j₂ x) :=
    fun ho _ hcut hh x hx =>
      have hi := hcut.isCriticalPoint_right ho.1 (hreg ho) hh x
      ⟨hi.1.1 hx, (hi.2 hx).2⟩
  by_cases hj2 : j = 2
  · subst hj2
    obtain ⟨-, hu2, h2u, hu', hno⟩ := h2 rfl
    refine (D.classComp_eq_of_birth 1 isClassPair_one_two (D.isUpperFamily_map 2)
      (fun P S B v hP hc hS hB hqB =>
        have hPi : P.HasIndices (block 2) := hc.hasIndices hP hS hqB
        ⟨hPi, D.map_cut 2 P S B v hPi hS hqB hc⟩)
      hB.1 hBg hbB (u := ρ u) (v := ρ (2 / 3)) (u' := ρ u') ?_ (hρm hu2) (hρm h2u) ?_
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx hlt => ?_) (fun x hx hlt => ?_) (fun x hx => ?_)
      fun Y Q B' k₁ k₂ hd hQ hB' => ?_).2.2
    · simp only [hρ]; norm_num; linarith
    · simp only [hρ]; norm_num; linarith
    · obtain ⟨⟨p, q⟩, r, s⟩ := hin _ (hsrc.subset hx)
      exact ⟨⟨hρm p, hρm q⟩, hρm r, hρm s⟩
    · intro hmem
      exact hno _ (hcrit hf hc hB.1 x hx).1
        ⟨hρm.le_iff_le.1 hmem.1, hρm.le_iff_le.1 hmem.2⟩
    · obtain ⟨hcx, hi⟩ := hcrit hf hc hB.1 x hx
      have h₂ := (hlow hf _ hcx).2.2.1 ((hρm.lt_iff_lt.1 hlt).trans hu2)
      have h₃ : 2 ≤ morseIndexB (𝓡∂ 4) f (j₂ x) := by
        rw [← hi]
        have := hB.2 x hx
        simp only [mem_insert_iff, mem_singleton_iff] at this
        omega
      rw [hi]
      simp [block]
      omega
    · obtain ⟨hcx, hi⟩ := hcrit hf hc hB.1 x hx
      have := (hlow hf _ hcx).2.2.2.1 (h2u.trans (hρm.lt_iff_lt.1 hlt))
      rw [hi]
      omega
    · obtain ⟨hcx, hi⟩ := hcrit hg hcg hBg x hx
      obtain ⟨-, -, g₁, g₂, -, g₃⟩ := hlow hg _ hcx
      exact ⟨fun e => g₃ (hρm.injective e), fun e => hi ▸ g₁ (hρm.lt_iff_lt.1 e),
        fun e => hi ▸ g₂ (hρm.lt_iff_lt.1 e)⟩
    · refine hd.hasIndices_right hB.1 (fun x hx => hd.not_isCriticalPoint hQ hx) hB'
        fun x hx hlt => ?_
      obtain ⟨hcx, hi⟩ := hcrit hf hc hB.1 x hx
      have := (hlow hf _ hcx).2.2.2.1 (h2u.trans (hρm.lt_iff_lt.1 hlt))
      have := morseIndexB_le_four f (j₂ x)
      rw [hi]
      simp [block]
      omega
  -- the birth lies in the highest class
  obtain rfl : j = 3 := by have := hψ.le; omega
  have hx23 : ∀ x ∈ ψ.source, 2 / 3 < f x ∧ 2 / 3 < g x := fun x hx =>
    ⟨(h3 rfl).trans (hin x hx).1.1, (h3 rfl).trans (hin x hx).2.1⟩
  have hρ23 : ρ (2 / 3) = 1 / 2 := by simp only [hρ]; norm_num
  have hsepB : ∀ {h : W.bordism.carrier → ℝ}, Piece.IsOrdered ⟨W, h⟩ →
      ∀ {ℓ : L.bordism.carrier → ℝ},
        IsCutVia ⟨W, h⟩ ⟨L, ℓ⟩ ⟨B, upperFn h (1 / 3) j₂⟩ (1 / 3) j₁ j₂ →
      Piece.HasIndices ⟨B, upperFn h (1 / 3) j₂⟩ {2, 3, 4} →
      ∀ x, IsCriticalPoint (𝓡∂ 4) (upperFn h (1 / 3) j₂) x → upperFn h (1 / 3) j₂ x ≠ 1 / 2 ∧
        (upperFn h (1 / 3) j₂ x < 1 / 2 →
          morseIndexB (𝓡∂ 4) (upperFn h (1 / 3) j₂) x ∈ block 1) ∧
        (1 / 2 < upperFn h (1 / 3) j₂ x →
          morseIndexB (𝓡∂ 4) (upperFn h (1 / 3) j₂) x ∈ block 2) := by
      intro h ho ℓ hcut hh x hx
      obtain ⟨hcx, hi⟩ := hcrit ho hcut hh.1 x hx
      obtain ⟨-, -, g₁, g₂, -, g₃⟩ := hlow ho _ hcx
      have h₂ := hh.2 x hx
      rw [← hρ23]
      refine ⟨fun e => g₃ (hρm.injective e), fun e => ?_, fun e => ?_⟩
      · have := g₁ (hρm.lt_iff_lt.1 e)
        rw [hi] at h₂ ⊢
        simp [block] at h₂ ⊢
        omega
      · have := g₂ (hρm.lt_iff_lt.1 e)
        have := morseIndexB_le_four h (j₂ x)
        rw [hi]
        simp [block]
        omega
  have hBgi := D.isUpperFamily_high.hasIndices _ hqBg
  obtain ⟨Z, N, H, k₁, k₂, hd, hN, hH⟩ := hB.1.exists_cut_affine (u := 1 / 2) (by norm_num)
    (fun x hx hcx => (hsepB hf hc hB x hcx).1 hx) (s := block 1) (t := block 2)
    (fun i hi => by simp [block] at hi; omega) (fun i hi => by simp [block] at hi; omega)
    (fun x hx => (hsepB hf hc hB x hx).2.1) (fun x hx => (hsepB hf hc hB x hx).2.2)
  have hsame : ∀ x, x ∉ ψ'.source ∨ (1 / 2 < upperFn f (1 / 3) j₂ x ∧
      1 / 2 < upperFn g (1 / 3) j₂ x) := fun x => by
    by_cases hx : x ∈ ψ'.source
    · exact .inr ⟨hρ23 ▸ hρm (hx23 _ (hsrc.subset hx)).1,
        hρ23 ▸ hρm (hx23 _ (hsrc.subset hx)).2⟩
    · exact .inl hx
  have hregH : ∀ x, upperFn g (1 / 3) j₂ x = 1 / 2 →
      ¬ IsCriticalPoint (𝓡∂ 4) (upperFn g (1 / 3) j₂) x :=
    fun x hx hcx => (hsepB hg hcg hBgi x hcx).1 hx
  obtain ⟨hNg, hHg, hdg⟩ := hd.exists_sameSides hB.1 hN.1 hH.1 (g := upperFn g (1 / 3) j₂) hBg
    (fun x => by
      rcases hsame x with h | ⟨h, h'⟩
      · rw [hbB.eq_outside x h]
      · constructor <;> intro e <;> linarith)
    (fun x => by
      rcases hsame x with h | ⟨h, h'⟩
      · rw [hbB.eq_outside x h]
      · constructor <;> intro e <;> linarith) hregH
  have hNeq : lowerFn (upperFn g (1 / 3) j₂) (1 / 2) k₁ =
      lowerFn (upperFn f (1 / 3) j₂) (1 / 2) k₁ := funext fun x => by
    rcases hsame (k₁ x) with h | ⟨h, -⟩
    · simp only [lowerFn, hbB.eq_outside _ h]
    · exact absurd (hd.left.range_eq.subset ⟨x, rfl⟩) h.not_ge
  have hHgi := hdg.hasIndices_right hBg hregH hHg (s := block 2)
    fun x hx => (hsepB hg hcg hBgi x hx).2.2
  obtain ⟨a'', c'', ψ'', hbH, -⟩ := hbB.pullback (P := ⟨B, upperFn f (1 / 3) j₂⟩) hd.right
    (fun x hx => ((hsame x).resolve_left (not_not.2 hx)).1.le)
    (fun x hx => by
      rw [(𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint]
      intro hxb
      rcases hd.boundary_right x hxb with e | e
      · exact ((hsame _).resolve_left (not_not.2 hx)).1.ne' e
      · exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hbB.source_subset hx) e)
    (f' := upperFn (upperFn f (1 / 3) j₂) (1 / 2) k₂)
    (g' := upperFn (upperFn g (1 / 3) j₂) (1 / 2) k₂) (α := (1 - 1 / 2)⁻¹)
    (β := (1 - 1 / 2)⁻¹ * -(1 / 2)) (by norm_num) (fun x => mul_add _ _ _) (fun x => mul_add _ _ _)
  rw [hNeq] at hdg
  show classComp _ _ _ _ _ _ _ = classComp _ _ _ _ _ _ _
  rw [D.classComp_eq_of_classCut isClassPair_one_two (D.isLowerFamily_map 1)
      (D.isUpperFamily_map 2) ⟨hBg, isCut_iff.2 ⟨_, _, hdg⟩, hN, hHgi⟩ hN hHgi,
    D.classComp_eq_of_classCut isClassPair_one_two (D.isLowerFamily_map 1)
      (D.isUpperFamily_map 2) ⟨hB.1, isCut_iff.2 ⟨_, _, hd⟩, hN, hH⟩ hN hH,
    D.map_birth 2 H _ _ 3 hH hHgi (isBirth_iff.2 ⟨a'', c'', ψ'', hbH⟩)]

/-- **A birth between ordered heights does not change the value.** -/
theorem value_eq_of_isBirth {W : BasedCobordism X X'} {f g : W.bordism.carrier → ℝ} {j : ℕ}
    (hf : Piece.IsOrdered ⟨W, f⟩) (hg : Piece.IsOrdered ⟨W, g⟩) (h : Piece.IsBirth W f g j) :
    D.value ⟨W, f⟩ = D.value ⟨W, g⟩ := by
  have hj : j ≤ 3 := let ⟨_, _, _, h'⟩ := isBirth_iff.1 h; h'.le
  obtain ⟨θ, h0, h1, h2, h3, hθ⟩ := h.exists_thin hf hg
  -- a margin
  have hcrit : j = 1 ∨ j = 2 → ∃ δ > 0, ∀ x, IsCriticalPoint (𝓡∂ 4) f x → δ ≤ |f x - θ| := by
    intro hj12
    have hK : IsClosed (f '' {x | IsCriticalPoint (𝓡∂ 4) f x}) :=
      ((isClosed_setOf_isCriticalPoint (hf.1.contMDiff.of_le (by simp))).isCompact.image
        hf.1.contMDiff.continuous).isClosed
    have hθK : θ ∉ f '' {x | IsCriticalPoint (𝓡∂ 4) f x} := by
      rintro ⟨x, hx, e⟩
      refine hf.not_mem_of_isCriticalPoint hx ?_
      rcases hj12 with e' | e'
      · exact .inl (e.trans (h1 e'))
      · exact .inr (e.trans (h2 e'))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl θ hθK
    exact ⟨δ, hδ, fun x hx => le_of_not_gt fun e => hball e ⟨x, hx, rfl⟩⟩
  obtain ⟨ε, hε, hε0, hε3, hε12⟩ : ∃ ε > 0, (j = 0 → θ + ε < 1 / 3) ∧ (j = 3 → 2 / 3 < θ - ε) ∧
      (j = 1 ∨ j = 2 → ε < 1 / 3 ∧ ∀ x, IsCriticalPoint (𝓡∂ 4) f x → ε < |f x - θ|) := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | e | e | rfl
    · exact ⟨(1 / 3 - θ) / 2, by linarith [h0 rfl], fun _ => by linarith [h0 rfl],
        fun e => by omega, fun e => by omega⟩
    rotate_left 2
    · exact ⟨(θ - 2 / 3) / 2, by linarith [h3 rfl], fun e => by omega,
        fun _ => by linarith [h3 rfl], fun e => by omega⟩
    all_goals
      obtain ⟨δ, hδ, hd⟩ := hcrit (by omega)
      exact ⟨min (δ / 2) (1 / 6), by positivity, fun e' => by omega, fun e' => by omega,
        fun _ => ⟨by linarith [min_le_right (δ / 2) (1 / 6 : ℝ)],
          fun x hx => by linarith [min_le_left (δ / 2) (1 / 6 : ℝ), hd x hx]⟩⟩
  obtain ⟨H, a, c, ψ, hH, hHo, hH0, hψ, hthin⟩ := hθ ε hε
  have hH1 := hHo 1 (right_mem_Icc.2 zero_le_one)
  rw [← hH0, D.value_eq_of_path hH hHo]
  have hab : ∀ x ∈ ψ.source, f x ∈ Ioo (θ - ε) (θ + ε) ∧ H 1 x ∈ Ioo (θ - ε) (θ + ε) :=
    fun x hx => by
      obtain ⟨p, q⟩ := hthin x hx
      rw [abs_lt] at p q
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hno : j = 1 ∨ j = 2 → ∀ x, IsCriticalPoint (𝓡∂ 4) f x → f x ∉ Icc (θ - ε) (θ + ε) :=
    fun e x hx hmem => by
      have := (hε12 e).2 x hx
      rw [lt_abs] at this
      rcases this with h | h <;> linarith [hmem.1, hmem.2]
  refine (D.value_eq_of_thinBirth hf hH1 hψ (u := θ - ε) (u' := θ + ε) hab hε0 hε3 (fun e => ?_)
    fun e => ?_).symm
  · have := (hε12 (.inl e)).1
    rw [h1 e] at hno ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith, hno (.inl e)⟩
  · have := (hε12 (.inr e)).1
    rw [h2 e] at hno ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith, hno (.inr e)⟩

/-- **All ordered heights of a based cobordism have one value.** -/
theorem value_eq_of_isOrdered {W : BasedCobordism X X'} {f g : W.bordism.carrier → ℝ}
    (hf : Piece.IsOrdered ⟨W, f⟩) (hg : Piece.IsOrdered ⟨W, g⟩) :
    D.value ⟨W, f⟩ = D.value ⟨W, g⟩ := by
  have h := eqvGen_isOrderedStep hf hg
  clear hf hg
  induction h with
  | rel f g hs =>
    rcases hs with ⟨H, hH, ho, rfl, rfl⟩ | ⟨hf, hg, j, hb⟩
    · exact D.value_eq_of_path hH ho
    · exact D.value_eq_of_isBirth hf hg hb
  | refl f => rfl
  | symm f g _ ih => exact ih.symm
  | trans f g h _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end PieceMaps

end FloerAnalysis
