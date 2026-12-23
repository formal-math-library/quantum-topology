/-
The birth of a sphere is not annihilated.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.BirthBands
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.BirthClass

/-!
# The balls on the two sides of the unit sphere are not annihilated

The birth of the sphere round `u`, followed by the next critical level, is joined by bands to the
degenerate cell of the unit sphere, and its short face beyond the slice to the ball below the
unit sphere; with the heights negated the same joins the death to the ball above.  So an
equivalence with the bimodule functors that does not annihilate the identity of the unit sphere
annihilates neither of the two balls.

## Main results

* `FusionFieldTheory.Normalisation.map_sphereBelow_ne_zero`: the ball below.
* `FusionFieldTheory.Normalisation.map_sphereAbove_ne_zero`: the ball above.
-/

open Bundle Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace MonoidalCategory TensorCat
open scoped ContDiff Topology
open Filter (EventuallyEq)

noncomputable section

namespace FusionFieldTheory.Normalisation

open Handles (HasUnitSides slabCutFace)
open Handles.Tower (levelIntervals chainIntervals chainFace)

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E] in
/-- Heights that agree near their points in the boxes have the same graph there. -/
theorem heightGraphIn_congr {T₀ T₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {K : Fin 3 → ℕ}
    (I : ∀ i, IntSimplex (K i) 0) (e : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E)
    (h : ∀ q, (heightPoint T₀ q).2 ∈ boxFamily I ∨ (heightPoint T₁ q).2 ∈ boxFamily I →
      T₀ =ᶠ[𝓝 q] T₁) :
    heightGraphIn T₀ I e = heightGraphIn T₁ I e := by
  have key : ∀ q, T₀ =ᶠ[𝓝 q] T₁ → heightPoint T₀ q = heightPoint T₁ q ∧
      ∀ u, heightTangent T₀ q u = heightTangent T₁ q u := fun q hq => by
    refine ⟨?_, fun u => ?_⟩
    · simp only [heightPoint, hq.eq_of_nhds]
    · simp only [heightTangent, hq.fderiv_eq]
  ext w
  constructor
  · rintro ⟨q, u, hb, rfl⟩
    obtain ⟨hp, ht⟩ := key q (h q (Or.inl hb))
    exact ⟨q, u, hp ▸ hb, by rw [hp, ht]⟩
  · rintro ⟨q, u, hb, rfl⟩
    obtain ⟨hp, ht⟩ := key q (h q (Or.inr hb))
    exact ⟨q, u, hp ▸ hb, by rw [hp, ht]⟩

/-- The ends of intervals of one radius round two negated levels, in the reverse order. -/
theorem neg_levels {t t' : Fin 2 → ℝ} {r : ℝ} (h₀ : t' 0 = -t 1) (h₁ : t' 1 = -t 0) (j : Fin 2) :
    t' j - r = -(t j.rev + r) ∧ t' j + r = -(t j.rev - r) := by
  fin_cases j
  · exact ⟨show t' 0 - r = -(t 1 + r) by rw [h₀]; ring,
      show t' 0 + r = -(t 1 - r) by rw [h₀]; ring⟩
  · exact ⟨show t' 1 - r = -(t 0 + r) by rw [h₁]; ring,
      show t' 1 + r = -(t 0 - r) by rw [h₁]; ring⟩

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {e₀ : (A.obj (0 : ℕ)).Obj}

/-- **A ball joined to a cut pair by bands.**  Let a pair with a cut step be given by a height,
bands join its short face to the ball `q` and its composite, by way of a middle height, to a
degenerate cell on the end `i` of `q`.  If the identity of this end is not annihilated, neither
is the class of `q`. -/
theorem map_ne_zero_of_bands (P : TCPresentation k A) (hP : P.IsStrictAtUnit e₀)
    (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ symmMonoidalFun.resolution A)
    (V : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) ⥤
      (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)))
    [V.IsEquivalence] (e : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    {H : EuclideanSpace ℝ (Fin 3) → ℝ} (hH : ContDiff ℝ ∞ H) {ts : Fin 3 → ℝ} (hts : Monotone ts)
    (j₀ : Fin 2)
    (hbound : ∀ z, ts 0 - birthRadius ≤ H z → H z ≤ ts 2 + birthRadius → ‖z‖ ≤ 5)
    (hreg : ∀ z j, ts j - birthRadius ≤ H z → H z ≤ ts j + birthRadius → fderiv ℝ H z ≠ 0)
    (hslice : ∀ z, ts j₀.castSucc - birthRadius ≤ H z → H z ≤ ts j₀.succ + birthRadius →
      z 0 < 1 / 4 - birthRadius ∨ 1 / 4 + birthRadius < z 0)
    {T₁ T₂ T₃ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hT₁ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => T₁ p.1 p.2)
    (hT₂ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => T₂ p.1 p.2)
    (hT₃ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => T₃ p.1 p.2)
    {lo hi ε : ℝ} {hq₂ : Monotone ![lo, hi]} {hε : 0 < ε} {h₀ : Monotone ![(0 : ℝ), 0]}
    {hts₂ : Monotone ![ts j₀.castSucc, ts j₀.succ]} {hts₃ : Monotone ![ts 0, ts 2]}
    (hb₁ : IsBand T₁ (upperIntervals ![ts j₀.castSucc, ts j₀.succ] hts₂)
      (chainIntervals ![lo, hi] hq₂ hε))
    (hb₂ : IsBand T₂ (birthIntervals ![ts 0, ts 2] hts₃) (birthIntervals ![ts 0, ts 2] hts₃))
    (hb₃ : IsBand T₃ (birthIntervals ![ts 0, ts 2] hts₃) (chainIntervals ![0, 0] h₀ hε))
    (h10 : heightGraphIn (T₁ 0) (upperIntervals ![ts j₀.castSucc, ts j₀.succ] hts₂) e =
      heightGraphIn H (upperIntervals ![ts j₀.castSucc, ts j₀.succ] hts₂) e)
    (h11 : T₁ 1 = T) (h20 : T₂ 0 = H) (h23 : T₂ 1 = T₃ 0) (h31 : T₃ 1 = T)
    (q : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op oneStepIndex)) _⦋0⦌)
    (hqI : q.1.1 = chainIntervals ![lo, hi] hq₂ hε) (hqG : q.1.2 0 = heightGraphIn T q.1.1 e)
    (h : closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    {x y : (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).Obj}
    (hx : edgeSource (closedCells 2 (n := 1) _).zeroSlice (loopedCell _ ⦋1⦌ q h) =
      (closedCells 2 (n := 1) _).objZero x)
    (hy : edgeTarget (closedCells 2 (n := 1) _).zeroSlice (loopedCell _ ⦋1⦌ q h) =
      (closedCells 2 (n := 1) _).objZero y)
    (i : Fin 2) (hi0 : ![lo, hi] i = 0)
    (hne : 𝟙 ((hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V).obj (hoCat.mk (![x, y] i))) ≠ 0) :
    (hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V).map (loopedHom q h hx hy) ≠ 0 := by
  let F := PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3
  obtain ⟨t, sc, htI, htu, htG, hside, hq, hlong, hsI, hsG⟩ :=
    exists_cutPair e hH hts j₀ hbound hreg hslice
  obtain ⟨q₀, q₁, hq₀I, hq₀G, hq₁I, hq₁G, -, -, hsq₁⟩ := exists_band hT₁ hb₁ e
  obtain ⟨c₀, c₁, hc₀I, hc₀G, hc₁I, hc₁G, -, hu₁, hsq₂⟩ := exists_band hT₂ hb₂ e
  obtain ⟨d₀, d₁, hd₀I, hd₀G, hd₁I, hd₁G, -, hv₁, hsq₃⟩ := exists_band hT₃ hb₃ e
  have hshort : q₀ = slabCutFace sc 0 :=
    eq_of_heightGraphIn (T₀ := H) (e := e) ((hq₀G.trans h10).trans (by rw [hq₀I])) hsG
      (hq₀I.trans hsI.symm)
  have hball : q₁ = q :=
    eq_of_heightGraphIn (T₀ := T) (e := e) (hq₁G.trans (by rw [hq₁I, h11])) hqG
      (hq₁I.trans hqI.symm)
  have hmid : c₁ = d₀ :=
    eq_of_heightGraphIn (T₀ := T₃ 0) (e := e) (hc₁G.trans (by rw [hc₁I, h23]))
      (hd₀G.trans (by rw [hd₀I])) (hc₁I.trans hd₀I.symm)
  have hcomp : chainFace (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)) t = c₀ := by
    refine eq_of_heightGraphIn (T₀ := H) (e := e) (map_heightGraphIn _ htG)
      (hc₀G.trans (by rw [hc₀I, h20])) ?_
    rw [hc₀I]
    show (fun i => (t.1.1 i).reindex _) = _
    rw [htI]
    funext i
    fin_cases i <;>
      exact IntSimplex.ext (funext₂ fun j _ => by fin_cases j <;> rfl)
        (funext₂ fun j _ => by fin_cases j <;> rfl)
  have hd₁G' : d₁.1.2 0 = heightGraphIn T d₁.1.1 e := hd₁G.trans (by rw [hd₁I, h31])
  have hdeg : d₁ = ((F.obj (1 : ℕ)).map (loopedMap (SimplexCategory.σ (0 : Fin 1))).op).app
      (op ⦋0⦌) (((F.obj (1 : ℕ)).map (loopedMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op).app
        (op ⦋0⦌) d₁) := by
    refine eq_of_heightGraphIn (e := e) hd₁G'
      (map_heightGraphIn _ (map_heightGraphIn _ hd₁G')) ?_
    show d₁.1.1 = fun i => ((d₁.1.1 i).reindex _).reindex _
    rw [hd₁I]
    funext c
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals
      fin_cases c <;>
        exact IntSimplex.ext (funext₂ fun j _ => by fin_cases j <;> rfl)
          (funext₂ fun j _ => by fin_cases j <;> rfl)
  refine map_ne_zero_of_cutPair P hP α V htu hside hq hlong (hball ▸ hshort ▸ hsq₁)
    (hcomp ▸ (hsq₂.trans hu₁ (hmid ▸ hsq₃))) hv₁ i hdeg ?_ h hx hy hne
  refine eq_of_heightGraphIn (e := e) (map_heightGraphIn _ hd₁G') (map_heightGraphIn _ hqG) ?_
  show (fun i => (d₁.1.1 i).reindex _) = fun i => (q.1.1 i).reindex _
  rw [hd₁I, hqI]
  funext c
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    obtain rfl : _ = (0 : ℝ) := hi0
    fin_cases c <;>
      exact IntSimplex.ext (funext₂ fun j _ => by fin_cases j <;> rfl)
        (funext₂ fun j _ => by fin_cases j <;> rfl)

/-- **The ball below the unit sphere.** See the module's doc. -/
theorem map_sphereBelow_ne_zero (P : TCPresentation k A) (hP : P.IsStrictAtUnit e₀)
    (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ symmMonoidalFun.resolution A)
    (V : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) ⥤
      (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)))
    [V.IsEquivalence] (e : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    {s ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hs : s + ε < -1) {hts : Monotone ![s, 0]}
    (q : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op oneStepIndex)) _⦋0⦌)
    (hqI : q.1.1 = chainIntervals ![s, 0] hts hε)
    (hqG : q.1.2 0 = heightGraphIn (fun z => ‖z‖ ^ 2 - 1) q.1.1 e)
    (h : closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    {x y : (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).Obj}
    (hx : edgeSource (closedCells 2 (n := 1) _).zeroSlice (loopedCell _ ⦋1⦌ q h) =
      (closedCells 2 (n := 1) _).objZero x)
    (hy : edgeTarget (closedCells 2 (n := 1) _).zeroSlice (loopedCell _ ⦋1⦌ q h) =
      (closedCells 2 (n := 1) _).objZero y)
    (hne : 𝟙 ((hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V).obj (hoCat.mk y)) ≠ 0) :
    (hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V).map (loopedHom q h hx hy) ≠ 0 := by
  refine map_ne_zero_of_bands P hP α V e (H := birthHeight 1) (contDiff_birthHeight_apply 1)
    (ts := ![1 / 4, 37 / 36, 9])
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> norm_num) 0 ?_ ?_ ?_
    (T₁ := shortFamily) (T₂ := fun μ => birthHeight (1 - μ)) (T₃ := shrinkFamily)
    contDiff_shortFamily
    (contDiff_birthHeight.comp (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk
      contDiff_snd))
    contDiff_shrinkFamily
    (hts₂ := Fin.monotone_iff_le_succ.2 fun j => by
      fin_cases j; show (1 / 4 : ℝ) ≤ 37 / 36; norm_num)
    (hts₃ := Fin.monotone_iff_le_succ.2 fun j => by
      fin_cases j; show (1 / 4 : ℝ) ≤ 9; norm_num)
    (h₀ := Fin.monotone_iff_le_succ.2 fun j => by fin_cases j; norm_num)
    (isBand_short hε hε4 hs) isBand_birth (isBand_shrink hε hε4) ?_ ?_ ?_ ?_ ?_
    q hqI hqG h hx hy 1 rfl hne
  · exact fun z _ hz => norm_le_of_birthHeight_le (hz.trans
      (show (9 : ℝ) + 1 / 100 ≤ 10 by norm_num))
  · intro z j h1 h2
    fin_cases j
    · change 1 / 4 - 1 / 100 ≤ _ at h1
      change _ ≤ 1 / 4 + (1 / 100 : ℝ) at h2
      exact fderiv_birthHeight_ne_zero ⟨zero_le_one, le_rfl⟩ (by linarith) (Or.inl (by linarith))
    · change 37 / 36 - 1 / 100 ≤ _ at h1
      change _ ≤ 37 / 36 + (1 / 100 : ℝ) at h2
      exact fderiv_birthHeight_one_ne_zero (by linarith) (by linarith)
    · change 9 - 1 / 100 ≤ _ at h1
      change _ ≤ 9 + (1 / 100 : ℝ) at h2
      exact fderiv_birthHeight_ne_zero ⟨zero_le_one, le_rfl⟩ (by linarith) (Or.inr (by linarith))
  · intro z _ hz
    change _ ≤ 37 / 36 + (1 / 100 : ℝ) at hz
    rcases birthHeight_one_cases (q := z) (by linarith) with ⟨-, hl⟩ | ⟨-, hr, -⟩
    · exact Or.inl (show z 0 < 1 / 4 - 1 / 100 by linarith)
    · exact Or.inr (show 1 / 4 + 1 / 100 < z 0 by linarith)
  · refine heightGraphIn_congr _ e fun z hz => shortFamily_zero_eventuallyEq ?_
    exact hz.imp (fun hb => (hb 2).2) fun hb => ⟨(hb 2).2, (hb 1).1⟩
  · funext p; simp [shortFamily]; ring
  · simp
  · funext p; simp [shrinkFamily, birthHeight]
  · funext p; simp [shrinkFamily]

/-- **The ball above the unit sphere.** See the module's doc. -/
theorem map_sphereAbove_ne_zero (P : TCPresentation k A) (hP : P.IsStrictAtUnit e₀)
    (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ symmMonoidalFun.resolution A)
    (V : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) ⥤
      (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)))
    [V.IsEquivalence] (e : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    {s ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hs : 1 < s - ε) {hts : Monotone ![0, s]}
    (q : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op oneStepIndex)) _⦋0⦌)
    (hqI : q.1.1 = chainIntervals ![0, s] hts hε)
    (hqG : q.1.2 0 = heightGraphIn (fun z => 1 - ‖z‖ ^ 2) q.1.1 e)
    (h : closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    {x y : (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).Obj}
    (hx : edgeSource (closedCells 2 (n := 1) _).zeroSlice (loopedCell _ ⦋1⦌ q h) =
      (closedCells 2 (n := 1) _).objZero x)
    (hy : edgeTarget (closedCells 2 (n := 1) _).zeroSlice (loopedCell _ ⦋1⦌ q h) =
      (closedCells 2 (n := 1) _).objZero y)
    (hne : 𝟙 ((hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V).obj (hoCat.mk x)) ≠ 0) :
    (hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V).map (loopedHom q h hx hy) ≠ 0 := by
  have hneg : ∀ z, fderiv ℝ (fun p => -birthHeight 1 p) z = -fderiv ℝ (birthHeight 1) z :=
    fun z => fderiv_fun_neg
  refine map_ne_zero_of_bands P hP α V e (H := fun z => -birthHeight 1 z)
    (contDiff_birthHeight_apply 1).neg (ts := ![-9, -(37 / 36), -(1 / 4)])
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> norm_num) 1 ?_ ?_ ?_
    (T₁ := fun μ p => -shortFamily μ p) (T₂ := fun μ p => -birthHeight (1 - μ) p)
    (T₃ := fun μ p => -shrinkFamily μ p)
    contDiff_shortFamily.neg
    (contDiff_birthHeight.comp (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk
      contDiff_snd)).neg
    contDiff_shrinkFamily.neg
    (hts₂ := Fin.monotone_iff_le_succ.2 fun j => by
      fin_cases j; show -(37 / 36 : ℝ) ≤ -(1 / 4); norm_num)
    (hts₃ := Fin.monotone_iff_le_succ.2 fun j => by
      fin_cases j; show (-9 : ℝ) ≤ -(1 / 4); norm_num)
    (h₀ := Fin.monotone_iff_le_succ.2 fun j => by fin_cases j; norm_num)
    ((isBand_short (s := -s) (hts := Fin.monotone_iff_le_succ.2 fun j => by
        fin_cases j; simp; linarith) (hts₂ := Fin.monotone_iff_le_succ.2 fun j => by
        fin_cases j; norm_num) hε hε4 (by linarith)).neg ?_ ?_ ?_ ?_)
    ((isBand_birth (hts := Fin.monotone_iff_le_succ.2 fun j => by
        fin_cases j; norm_num)).neg ?_ ?_ ?_ ?_)
    ((isBand_shrink (hts := Fin.monotone_iff_le_succ.2 fun j => by fin_cases j; norm_num)
        (h0 := Fin.monotone_iff_le_succ.2 fun j => by fin_cases j; norm_num) hε hε4).neg
      ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ q hqI hqG h hx hy 0 rfl hne
  · intro z h1 _
    change -9 - (1 / 100 : ℝ) ≤ -birthHeight 1 z at h1
    exact norm_le_of_birthHeight_le (s := 1) (by linarith)
  · intro z j h1 h2
    rw [hneg, neg_ne_zero]
    fin_cases j
    · change -9 - (1 / 100 : ℝ) ≤ -birthHeight 1 z at h1
      change -birthHeight 1 z ≤ -9 + (1 / 100 : ℝ) at h2
      exact fderiv_birthHeight_ne_zero ⟨zero_le_one, le_rfl⟩ (by linarith) (Or.inr (by linarith))
    · change -(37 / 36) - (1 / 100 : ℝ) ≤ -birthHeight 1 z at h1
      change -birthHeight 1 z ≤ -(37 / 36) + (1 / 100 : ℝ) at h2
      exact fderiv_birthHeight_one_ne_zero (by linarith) (by linarith)
    · change -(1 / 4) - (1 / 100 : ℝ) ≤ -birthHeight 1 z at h1
      change -birthHeight 1 z ≤ -(1 / 4) + (1 / 100 : ℝ) at h2
      exact fderiv_birthHeight_ne_zero ⟨zero_le_one, le_rfl⟩ (by linarith) (Or.inl (by linarith))
  · intro z hz _
    change -(37 / 36) - (1 / 100 : ℝ) ≤ -birthHeight 1 z at hz
    rcases birthHeight_one_cases (q := z) (by linarith) with ⟨-, hl⟩ | ⟨-, hr, -⟩
    · exact Or.inl (show z 0 < 1 / 4 - 1 / 100 by linarith)
    · exact Or.inr (show 1 / 4 + 1 / 100 < z 0 by linarith)
  iterate 3
    · intro c hc
      fin_cases c <;> first | rfl | exact absurd rfl hc
    · intro c hc
      fin_cases c <;> first | rfl | exact absurd rfl hc
    · intro c
      refine neg_levels ?_ ?_ c <;> simp
    · intro c
      refine neg_levels ?_ ?_ c <;> simp
  · refine heightGraphIn_congr _ e fun z hz =>
      EventuallyEq.neg (shortFamily_zero_eventuallyEq ?_)
    refine hz.imp (fun hb => ?_) fun hb => ⟨?_, (hb 1).1⟩
    all_goals
      have h1 : -(37 / 36) - (1 / 100 : ℝ) < _ := (hb 2).1
      show _ < (37 / 36 : ℝ) + 1 / 100
      simp [heightPoint] at h1
      linarith
  · funext p; simp [shortFamily]; ring
  · simp
  · funext p; simp [shrinkFamily, birthHeight]
  · funext p; simp [shrinkFamily]

end FusionFieldTheory.Normalisation
