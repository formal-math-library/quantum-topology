import Canon.Bridge.Proofs.Clasper.SlabCommutator.CableBraid
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Degree
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Plug
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CableTracks
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.TrackInsertion

/-!
# Parallels of a pure braid commutator have its degree

Parallels of every track of a pure braid in a term of the lower central series draw a cabled
braid in the same term, so the tangle with them in a box has the degree of that term.

## Main definitions

* `Canon.SlabTangle.thirdDepth`: the depth that reads a word in the middle third;
* `Canon.SlabTangle.columnTracks`: the tracks of a word in a column.

## Main results

* `Canon.SlabTangle.isInsertion_plugArcs_trackTangle`
* `Canon.SlabTangle.exists_moved_isCongruent`
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.SlabTangle

open PlaneMotion (Homotopic rect slots slotPoint layerTracks point IsParallel parallelTracks)
open BraidGroup (ofWord toPerm pureBraidGroup)
open BraidWord (Layer)

variable {n k : ℕ}

/-- The depth that reads a word in the middle third. -/
def thirdDepth (w : BraidWord n) (t : ℝ) : ℝ :=
  (w.length : ℝ) * (1 - Real.smoothTransition (3 * t - 1))

theorem isDepth_thirdDepth (w : BraidWord n) : IsDepth w.length (thirdDepth w) :=
  ⟨contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 3 * t - 1))),
    1 / 4, by norm_num,
    fun t ht => by
      rw [thirdDepth, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one],
    fun t ht => by
      rw [thirdDepth, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]⟩

/-- The tracks of a word, squeezed into the column of a box.  They run through the whole word while
the height `z` goes from `1` to `0` (`columnTracks_slot`). -/
def columnTracks (w : BraidWord n) (q : ℂ) (z : ℝ) : ℂ :=
  ⟨columnX n (layerTracks (Layer.ofWord w) q (Real.smoothTransition z)).re,
    columnY n (layerTracks (Layer.ofWord w) q (Real.smoothTransition z)).im⟩

/-- The tracks at the height `z` are the strands of the word at the depth
`w.length * (1 - smoothTransition z)`, which takes all values from `0` to `w.length`. -/
theorem columnTracks_slot (w : BraidWord n) (p : Fin n) (z : ℝ) :
    columnTracks w (slotPoint p) z =
      ⟨columnX n (Layer.x (Layer.ofWord w) p (w.length * (1 - Real.smoothTransition z))),
        columnY n (Layer.y (Layer.ofWord w) p (w.length * (1 - Real.smoothTransition z)))⟩ := by
  simp [columnTracks, PlaneMotion.layerTracks_slot,
    show (Layer.ofWord w).length = w.length by simp [BraidWord.Layer.ofWord]]

theorem point_columnTracks {w : BraidWord n} (hw : toPerm (ofWord w) = 1) (p : Fin n) (z : ℝ) :
    point (columnTracks w (slotPoint p) z) z =
      plugArcs (trackTangle w hw _ (isDepth_thirdDepth w)) p z := by
  ext j
  fin_cases j <;>
    simp [columnTracks, plugArcs, columnMap, trackTangle_toFun, thirdDepth, point,
      PlaneMotion.layerTracks_slot, BraidWord.Layer.x_ofWord, BraidWord.Layer.y_ofWord,
      show (Layer.ofWord w).length = w.length by simp [BraidWord.Layer.ofWord]] <;> ring_nf

theorem columnTracks_mem_interior (w : BraidWord n) (q : ℂ) (z : ℝ) :
    columnTracks w q z ∈ interior (rect n) := by
  rw [show rect n = Icc (0 : ℝ) (n + 1) ×ℂ Icc (-1 : ℝ) 1 from rfl, Complex.interior_reProdIm,
    interior_Icc, interior_Icc]
  exact ⟨(column_spec n).2.2.2.2.1 _, (column_spec n).2.2.2.2.2.1 _⟩

/-- A word's tracks are homotopic to their squeeze into the column. -/
theorem homotopic_columnTracks {w : BraidWord n} (hw : toPerm (ofWord w) = 1) :
    Homotopic (rect n) (slots n) (layerTracks (Layer.ofWord w)) (columnTracks w) := by
  have hL : PlaneMotion.IsTracks (rect n) (slots n) (layerTracks (Layer.ofWord w)) :=
    (PlaneMotion.isTracks_layerTracks_ofWord hw).1
  set L := layerTracks (Layer.ofWord w)
  obtain ⟨hX, hY, hXd, hYd, hXr, hYr, hXf, hYf⟩ := column_spec n
  set τ : ℝ → ℝ → ℝ := fun s z => (1 - s) * z + s * Real.smoothTransition z
  have hτ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∉ Ioo (0 : ℝ) 1, τ s z ∉ Ioo (0 : ℝ) 1 := fun s hs z hz => by
    rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
    · simp only [τ, Real.smoothTransition.zero_of_nonpos h, mem_Ioo, not_and_or, not_lt]
      exact .inl (by nlinarith [hs.1, hs.2])
    · simp only [τ, Real.smoothTransition.one_of_one_le h, mem_Ioo, not_and_or, not_lt]
      exact .inr (by nlinarith [hs.1, hs.2])
  set Φ : ℝ → ℂ → ℂ := fun s v =>
    ⟨(1 - s) * v.re + s * columnX n v.re, (1 - s) * v.im + s * columnY n v.im⟩
  have hmono : ∀ {f : ℝ → ℝ}, StrictMono f → ∀ s ∈ Icc (0 : ℝ) 1,
      StrictMono fun x => (1 - s) * x + s * f x := fun {f} hf s hs a b hab => by
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using hab
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 hs.2))
        (mul_lt_mul_of_pos_left (hf hab) hs0)
  refine .single (PlaneMotion.IsHomotopyStep.of_family
    (Γ := fun s q z => Φ s (L q (τ s z))) (fun q hq => ?_) (fun s hs => ?_) (fun q _ => ?_)
    (fun q _ => ?_))
  · have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => L q (τ x.1 x.2) := (hL.contDiff q hq).comp
      (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
        (contDiff_fst.mul (Real.smoothTransition.contDiff.comp contDiff_snd)))
    have hre := Complex.reCLM.contDiff.comp h1
    have him := Complex.imCLM.contDiff.comp h1
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((((contDiff_const.sub contDiff_fst).mul hre).add (contDiff_fst.mul (hX.comp hre))).prodMk
        (((contDiff_const.sub contDiff_fst).mul him).add (contDiff_fst.mul (hY.comp him))))
  · refine ⟨fun q hq => ?_, fun q hq z hz => ?_, fun q hq z => ?_, fun q hq q' hq' z e => ?_⟩
    · have h1 : ContDiff ℝ ∞ fun z => L q (τ s z) := (hL.contDiff q hq).comp
        ((contDiff_const.mul contDiff_id).add (contDiff_const.mul Real.smoothTransition.contDiff))
      have hre := Complex.reCLM.contDiff.comp h1
      have him := Complex.imCLM.contDiff.comp h1
      exact Complex.equivRealProdCLM.symm.contDiff.comp
        (((contDiff_const.mul hre).add (contDiff_const.mul (hX.comp hre))).prodMk
          ((contDiff_const.mul him).add (contDiff_const.mul (hY.comp him))))
    · rw [hL.ends q hq _ (hτ s hs z hz)]
      obtain ⟨p, rfl⟩ := hq
      refine Complex.ext ?_ ?_ <;> simp [Φ, slotPoint, hXf, hYf]
      ring
    · obtain ⟨h1, h2⟩ := hL.mem q hq (τ s z)
      exact ⟨convex_Icc _ _ h1 (Ioo_subset_Icc_self (hXr _)) (sub_nonneg.2 hs.2) hs.1 (by ring),
        convex_Icc _ _ h2 (Ioo_subset_Icc_self (hYr _)) (sub_nonneg.2 hs.2) hs.1 (by ring)⟩
    · refine hL.injective q hq q' hq' (τ s z) (Complex.ext ?_ ?_)
      · exact (hmono (strictMono_of_deriv_pos hXd) s hs).injective
          (by simpa [Φ] using congrArg Complex.re e)
      · exact (hmono (strictMono_of_deriv_pos hYd) s hs).injective
          (by simpa [Φ] using congrArg Complex.im e)
  · simp [Φ, τ, L]
  · funext z
    simp [Φ, τ, L, columnTracks]

/-- The strands of a pure word plugged into a box are an insertion of its braid. -/
theorem isInsertion_plugArcs_trackTangle {w : BraidWord n} (hw : toPerm (ofWord w) = 1) :
    IsInsertion (∅ : Finset (Fin n)) (ofWord w)
      fun p => plugArcs (trackTangle w hw _ (isDepth_thirdDepth w)) p '' Icc (-1) 2 := by
  obtain ⟨X, hX, hXe⟩ := exists_isInsertion_of_homotopic (obst := ∅) hw (homotopic_columnTracks hw)
    (fun q _ z => columnTracks_mem_interior w q z) (by simp)
  convert hX using 2 with p
  simp [hXe, ← point_columnTracks hw]

/-- In a box crossed in straight slots an inserted pure braid of degree `a` changes the tangle by
that degree. -/
theorem IsInserted.isCongruent_of_isInsertion {e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ
    (Fin 3)}
    {X : Fin n → Set (EuclideanSpace ℝ (Fin 3))} {Γ δ : SlabTangle k 0}
    (hI : IsInserted e (∅ : Finset (Fin n)) X Γ δ) {w : BraidWord n}
    (hw : toPerm (ofWord w) = 1) {a : ℕ}
    (ha : (⟨ofWord w, hw⟩ : pureBraidGroup n) ∈
      (⊤ : Subgroup (pureBraidGroup n)).lowerCentralSeries a)
    (hX : IsInsertion (∅ : Finset (Fin n)) (ofWord w) X) : IsCongruent (2 * (a + 1)) δ Γ := by
  have h1 := map_lowerCentralSeries_le_degree (braidHom (m := n) (2 * (a + 1))) a
    (Subgroup.mem_map_of_mem _ ha)
  rw [braidHom_ofWord, cls_mem_level_iff le_rfl] at h1
  have h2 : IsCongruent (2 * (a + 1)) (trackTangle w hw _ (isDepth_thirdDepth w))
      (straight n 0) :=
    .trans _ _ _ ((isIsotopic_trackTangle hw _ (isDepth_midDepth w)).isCongruent _) h1
  have h3 := hI.crosses.plug_isCongruent h2
  rw [Crosses.plug_straight] at h3
  exact .trans _ _ _ ((hI.isIsotopic_of_insertions hI.crosses.isInserted_plug hX
    (isInsertion_plugArcs_trackTangle hw) hw).isCongruent _) h3

/-- An increasing coordinate keeps points some distance apart that are `c` apart. -/
theorem exists_gap_of_strictMono {g : ℝ → ℝ} (hg : StrictMono g) (hgc : Continuous g) (L : ℝ)
    {c : ℝ} (hc : 0 < c) :
    ∃ d > 0, ∀ x ∈ Icc 0 L, ∀ x', x + c ≤ x' → g x + d < g x' := by
  rcases lt_or_ge L 0 with hL | hL
  · exact ⟨1, one_pos, fun x hx => absurd (hx.1.trans hx.2) (not_le.2 hL)⟩
  obtain ⟨x₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hL)
    ((hgc.comp (continuous_id.add continuous_const)).sub hgc).continuousOn
      (f := fun x => g (x + c) - g x)
  refine ⟨(g (x₀ + c) - g x₀) / 2, half_pos (sub_pos.2 (hg (by linarith))), fun x hx x' hxx => ?_⟩
  have h1 : g (x₀ + c) - g x₀ ≤ g (x + c) - g x := hmin hx
  linarith [hg.monotone hxx, sub_pos.2 (hg (show x₀ < x₀ + c by linarith))]

/-- **Shifted copies of a commutator have its degree.**  Parallels shifted in any increasing
coordinate `g`, not only in that of the slots, change a tangle by degree `a + 1`. -/
theorem exists_moved_isCongruent {w : BraidWord n} (hw : toPerm (ofWord w) = 1) {a : ℕ}
    (ha : (⟨ofWord w, hw⟩ : pureBraidGroup n) ∈
      (⊤ : Subgroup (pureBraidGroup n)).lowerCentralSeries a) {γ : ℂ → ℝ → ℂ}
    (hγ : Homotopic (rect n) (slots n) (layerTracks (Layer.ofWord w)) γ)
    (hint : ∀ q ∈ slots n, ∀ z, γ q z ∈ interior (rect n)) {g : ℝ → ℝ} (hg : StrictMono g)
    (hgc : ContDiff ℝ ∞ g) :
    ∃ η : ℝ, 0 < η ∧ ∀ {M : ℕ} {π : Fin M → Fin n}, Function.Surjective π →
      ∀ {o : Fin M → ℝ} {S : ℝ → ℝ}, (∀ m, o m ∈ Icc 0 η) → ContDiff ℝ ∞ S → StrictMono S →
        (∀ m, S (g ((π m : ℝ) + 1) + o m) = (m : ℝ) + 1) → 0 ≤ S (g 0) →
        S (g (n + 1) + η) ≤ M + 1 →
        ∀ {k : ℕ} {e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
          {Γ δ : SlabTangle k 0}, IsInserted e (∅ : Finset (Fin M))
            (fun m : Fin M => (fun z => point ⟨S (g (γ (slotPoint (π m)) z).re + o m),
              (γ (slotPoint (π m)) z).im⟩ z) '' Icc (-1) 2)
            Γ δ → IsCongruent (2 * (a + 1)) δ Γ := by
  obtain ⟨η₁, hη₁, hη₁', hap, hpar⟩ :=
    PlaneMotion.exists_isCabling_homotopic (obst := Finset.univ) hγ
  obtain ⟨d, hd, hgap⟩ := exists_gap_of_strictMono hg hgc.continuous (n + 1) hη₁
  refine ⟨d, hd, fun {M π} hs {o S} ho hSc hS hSa hS₀ hS₁ {k e Γ δ} hI => ?_⟩
  -- different slots are in order, copies of one slot in the order of their shifts
  have hfar : ∀ m m', ∀ x ∈ Icc (0 : ℝ) (n + 1), ∀ x', x + η₁ ≤ x' →
      S (g x + o m) < S (g x' + o m') := fun m m' x hx x' hxx =>
    hS (by linarith [hgap x hx x' hxx, (ho m).2, (ho m').1])
  have hslot : ∀ m, ((π m : ℕ) : ℝ) + 1 ∈ Icc (0 : ℝ) (n + 1) := fun m => by
    have : ((π m : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (π m).isLt
    exact ⟨by positivity, by linarith⟩
  have hm : Monotone π := fun m m' hmm => by
    by_contra hlt
    have h1 : ((π m' : ℕ) : ℝ) + 1 ≤ (π m : ℕ) := by exact_mod_cast not_le.1 hlt
    have h2 := hfar m' m _ (hslot m') _ (show ((π m' : ℕ) : ℝ) + 1 + η₁ ≤ (π m : ℕ) + 1 by linarith)
    rw [hSa, hSa] at h2
    have h3 : ((m : ℕ) : ℝ) ≤ (m' : ℕ) := by exact_mod_cast hmm
    linarith
  have hnear : ∀ m m', m < m' → π m = π m' → o m < o m' := fun m m' hmm e => by
    have h1 : ((m : ℕ) : ℝ) < (m' : ℕ) := by exact_mod_cast hmm
    by_contra hle
    have h2 := hS.monotone (show g ((π m' : ℝ) + 1) + o m' ≤ g ((π m : ℝ) + 1) + o m by
      rw [e]; linarith)
    rw [hSa, hSa] at h2
    linarith
  -- the parallels in the coordinate of the slots
  set o' : Fin M → ℝ := fun m => η₁ * ((m : ℝ) / (M + 1))
  have ho' : ∀ m, o' m ∈ Ico 0 η₁ := fun m => by
    have hmM : ((m : ℕ) : ℝ) < M + 1 := by
      have : ((m : ℕ) : ℝ) < M := by exact_mod_cast m.isLt
      linarith
    exact ⟨by positivity, mul_lt_of_lt_one_right hη₁ ((div_lt_one (by positivity)).2 hmM)⟩
  have ho'lt : ∀ m m', m < m' → π m = π m' → o' m < o' m' := fun m m' hmm _ => by
    have h1 : ((m : ℕ) : ℝ) < (m' : ℕ) := by exact_mod_cast hmm
    exact mul_lt_mul_of_pos_left (by gcongr) hη₁
  obtain ⟨F, hP⟩ : ∃ F, IsParallel π η₁ o' F :=
    ⟨_, PlaneMotion.exists_isParallel hm hη₁' hη₁ ho' ho'lt⟩
  obtain ⟨g', hg', hcab, hga⟩ := BraidGroup.exists_isCabling_mem_lowerCentralSeries hw ha hm hs
  -- they move to the given copies
  set Φ : ℝ → Fin M → ℝ → ℝ → ℝ := fun s m _ x => (1 - s) * F (x + o' m) + s * S (g x + o m)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m, ∀ x ∈ Icc (0 : ℝ) (n + 1),
      Φ s m 0 x ∈ Icc (0 : ℝ) (M + 1) := fun s hs m x hx =>
    convex_Icc _ _ (hP.mapsTo (hP.add_mem m hx))
      ⟨hS₀.trans (hS.monotone (by linarith [hg.monotone hx.1, (ho m).1])),
        (hS.monotone (by linarith [hg.monotone hx.2, (ho m).2])).trans hS₁⟩
      (sub_nonneg.2 hs.2) hs.1 (by ring)
  have hmov : ∀ s ∈ Icc (0 : ℝ) 1, PlaneMotion.IsMovement π η₁ (Φ s) := fun s hs => by
    have lt : ∀ {u v u' v' : ℝ}, u < u' → v < v' →
        (1 - s) * u + s * v < (1 - s) * u' + s * v' := fun {u v u' v'} hu hv => by
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using hu
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le (sub_nonneg.2 hs.2))
          (mul_lt_mul_of_pos_left hv hs0)
    refine ⟨fun m z _ => ?_, fun m _ x hx => hmem s hs m x hx,
      fun m m' hne z x hx x' hx' hxx e => ?_⟩
    · simp only [Φ, hP.apply, hSa]
      ring
    · have far : ∀ m m', ∀ x ∈ Icc (0 : ℝ) (n + 1), ∀ x' ∈ Icc (0 : ℝ) (n + 1), x + η₁ ≤ x' →
          Φ s m z x < Φ s m' z x' := fun m m' x hx x' hx' hxx => lt
        (hP.strictMonoOn (hP.add_mem m hx) (hP.add_mem m' hx')
          (by linarith [(ho' m).2, (ho' m').1])) (hfar m m' x hx x' hxx)
      have near : ∀ m m', m < m' → π m = π m' → ∀ x ∈ Icc (0 : ℝ) (n + 1),
          Φ s m z x < Φ s m' z x := fun m m' hmm e x hx => lt
        (hP.strictMonoOn (hP.add_mem m hx) (hP.add_mem m' hx) (by linarith [ho'lt m m' hmm e]))
        (hS (by linarith [hnear m m' hmm e]))
      refine ⟨fun he => ?_, abs_lt.2 ⟨?_, ?_⟩⟩
      · obtain rfl := hxx he
        rcases lt_or_gt_of_ne hne with h | h
        · exact (near m m' h he x hx).ne e
        · exact (near m' m h he.symm x hx).ne' e
      · by_contra hc
        exact (far m m' x hx x' hx' (by linarith)).ne e
      · by_contra hc
        exact (far m' m x' hx' x hx (by linarith)).ne' e
  have hhom : Homotopic (rect M) (slots M) (parallelTracks π o' F γ)
      (PlaneMotion.movedTracks π (Φ 1) γ) := by
    have h := PlaneMotion.homotopic_movedTracks hγ.right hap (Φ := Φ)
      (fun m => ((contDiff_const.sub contDiff_fst).mul (hP.contDiff.comp
        ((contDiff_snd.comp contDiff_snd).add contDiff_const))).add (contDiff_fst.mul
        (hSc.comp ((hgc.comp (contDiff_snd.comp contDiff_snd)).add contDiff_const)))) hmov
    simpa [Φ, parallelTracks] using h
  have hin : ∀ q ∈ slots M, ∀ z, PlaneMotion.movedTracks π (Φ 1) γ q z ∈ interior (rect M) := by
    rintro _ ⟨m, rfl⟩ z
    rw [PlaneMotion.movedTracks_slot]
    have h := hint _ ⟨π m, rfl⟩ z
    rw [show rect n = Icc (0 : ℝ) (n + 1) ×ℂ Icc (-1 : ℝ) 1 from rfl,
      Complex.interior_reProdIm, interior_Icc, interior_Icc] at h
    rw [show rect M = Icc (0 : ℝ) (M + 1) ×ℂ Icc (-1 : ℝ) 1 from rfl, Complex.interior_reProdIm,
      interior_Icc, interior_Icc]
    obtain ⟨⟨h0, h0'⟩, h1⟩ := h
    refine ⟨?_, h1⟩
    simp only [Φ, sub_self, zero_mul, one_mul, zero_add]
    exact ⟨hS₀.trans_lt (hS (by linarith [hg h0, (ho m).1])),
      (hS (by linarith [hg h0', (ho m).2])).trans_le hS₁⟩
  obtain ⟨X, hX, hXe⟩ := exists_isInsertion_of_homotopic (obst := ∅) hg'
    ((hpar hcab hP).trans hhom) hin (by simp)
  obtain rfl : X = fun m : Fin M => (fun z => point ⟨S (g (γ (slotPoint (π m)) z).re + o m),
      (γ (slotPoint (π m)) z).im⟩ z) '' Icc (-1) 2 := funext fun m => by
    simp [hXe, PlaneMotion.movedTracks_slot, Φ]
  exact hI.isCongruent_of_isInsertion hg' hga hX

end Canon.SlabTangle

end
