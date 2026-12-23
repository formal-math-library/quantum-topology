/-
The vacuum sector axiom of a fusion of defects from the standard interval.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleBuild
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectAxioms
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm
import Canon.Lemmas.VonNeumann.NormalHom.Range

/-!
# The vacuum sector axiom at the standard interval suffices

Every positive bicoloured interval is carried onto the standard one by an embedding that is a
translation near both ends, so the embedding reflected at an end is an embedding of the doubles.
By strong additivity it gives an isomorphism of the algebras of a fusion, along which standard
forms and their extensions to doubles move. So a fusion of two defects is a defect once the
vacuum sector axiom holds at the standard interval.

## Main results

* `FieldTheoryResults.ConformalNets.StandardEnds.exists_endMove`: the diffeomorphism of the line.
* `FieldTheoryResults.ConformalNets.isDefect_of_standardEnds`: the criterion.
-/

open Set Filter VonNeumannAlgebra ConformalNet
open scoped Topology ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

namespace StandardEnds

/-- Two smooth functions of positive derivative that agree near a point glue there. -/
theorem exists_glue {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t)
    (hh : ContDiff ℝ ∞ h) (hh' : ∀ t, 0 < deriv h t) {c ε : ℝ} (hε : 0 < ε)
    (hc : ∀ t, |t - c| < ε → g t = h t) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t, 0 < deriv G t) ∧ (∀ t, t ≤ c → G t = g t) ∧
      ∀ t, c ≤ t → G t = h t := by
  let G : ℝ → ℝ := fun t => if t ≤ c then g t else h t
  have hl : ∀ t, t < c + ε → G t = g t := fun t ht => by
    show (if t ≤ c then g t else h t) = g t
    split_ifs with h₁
    · rfl
    · exact (hc t (abs_lt.2 ⟨by linarith [not_le.1 h₁], by linarith⟩)).symm
  have hr : ∀ t, c - ε < t → G t = h t := fun t ht => by
    show (if t ≤ c then g t else h t) = h t
    split_ifs with h₁
    · exact hc t (abs_lt.2 ⟨by linarith, by linarith⟩)
    · rfl
  have hev : ∀ x, G =ᶠ[𝓝 x] g ∨ G =ᶠ[𝓝 x] h := fun x => by
    rcases lt_or_ge x (c + ε) with hx | hx
    · exact Or.inl ((eventually_lt_nhds hx).mono hl)
    · exact Or.inr ((eventually_gt_nhds (show c - ε < x by linarith)).mono hr)
  refine ⟨G, contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_,
    fun t ht => hl t (by linarith), fun t ht => hr t (by linarith)⟩
  · rcases hev x with e | e
    · exact hg.contDiffAt.congr_of_eventuallyEq e
    · exact hh.contDiffAt.congr_of_eventuallyEq e
  · rcases hev x with e | e
    · rw [e.deriv_eq]
      exact hg' x
    · rw [e.deriv_eq]
      exact hh' x

/-- The point reflection of a function of positive derivative is one. -/
theorem reflected {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hF' : ∀ t, 0 < deriv F t) (c v : ℝ) :
    ContDiff ℝ ∞ (fun t => v - F (c - t)) ∧ ∀ t, 0 < deriv (fun t => v - F (c - t)) t := by
  refine ⟨contDiff_const.sub (hF.comp (contDiff_const.sub contDiff_id)), fun t => ?_⟩
  rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]
  exact hF' _

/-- **A diffeomorphism of the line that carries `[a, b]` onto `[-1, 1]`**, is the identity near
`0` and is a translation near both ends. -/
theorem exists_endMove {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t, 0 < deriv F t) ∧ ∃ ε > (0 : ℝ),
      (∀ t, |t - a| < ε → F t = t - a - 1) ∧ (∀ t, |t| < ε → F t = t) ∧
        ∀ t, |t - b| < ε → F t = t - b + 1 := by
  obtain ⟨f, hf, hf', δ, hδ, hfa, hf0⟩ :=
    exists_interpolation (P := -1) (Q := 0) ha (by norm_num) one_pos
  obtain ⟨g, hg, hg', η, hη, hg0, hgb⟩ :=
    exists_interpolation (P := 0) (Q := 1) hb (by norm_num) one_pos
  obtain ⟨G, hG, hG', hl, hr⟩ := exists_glue hf hf' hg hg' (c := 0) (lt_min hδ hη) fun t ht => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
    rw [hf0 t (by linarith [min_le_left δ η]), hg0 t (by linarith [min_le_right δ η])]
  have ha' : 0 < -a := neg_pos.2 ha
  refine ⟨G, hG, hG', min (min δ η) (min (-a) b), lt_min (lt_min hδ hη) (lt_min ha' hb),
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩ <;>
    simp only [lt_min_iff, abs_lt] at ht <;> obtain ⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, _, _⟩ := ht
  · rw [hl t (by linarith), hfa t (by linarith)]
    ring
  · rcases le_total t 0 with h | h
    · rw [hl t h, hf0 t (by linarith)]
      ring
    · rw [hr t h, hg0 t (by linarith)]
      ring
  · rw [hr t (by linarith), hgb t (by linarith)]
    ring

end StandardEnds

open StandardEnds FusionAxioms

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}

/-- **A fusion of two defects is a defect once the vacuum sector axiom holds at the standard
interval.** -/
theorem isDefect_of_standardEnds (φ : BicolouredNet.Fusion D E F) (hD : D.IsDefect)
    (hE : E.IsDefect)
    (hlo : ∀ {m : ℝ} (h : standard.lo < m) (h' : m < 0),
      A.ExtendsToDouble (F.alg standard) (F.white (standard.initialWhite h h'))
        (Interval.Emb.incl (J := (standard.toInterval.initial h).doubleLo)
          (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m))
        (standard.toInterval.initial h).reflectLo)
    (hhi : ∀ {m : ℝ} (h : 0 < m) (h' : m < standard.hi),
      C.ExtendsToDouble (F.alg standard) (F.black (standard.finalBlack h h'))
        (Interval.Emb.incl (J := (standard.toInterval.final h').doubleHi) (le_refl m)
          (by simp only [Interval.doubleHi, Interval.final]; linarith))
        (standard.toInterval.final h').reflectHi) :
    F.IsDefect := by
  -- every positive interval moves onto the standard one
  have key : ∀ I : BiInterval, I.positive → ∃ (M : ℝ → ℝ) (f : BiInterval.Emb I standard)
      (ψ : NormalStarAlgHom (F.alg I).alg (F.alg standard).alg),
      ContDiff ℝ ∞ M ∧ (∀ t, 0 < deriv M t) ∧ (∀ x, (f.toFun x : ℝ) = M x) ∧
        (M I.lo = -1 ∧ M 0 = 0 ∧ M I.hi = 1) ∧
        (∃ ε > (0 : ℝ), (∀ t, |t - I.lo| < ε → M t = t - I.lo - 1) ∧
          ∀ t, |t - I.hi| < ε → M t = t - I.hi + 1) ∧
        Function.Bijective ψ.toStarAlgHom ∧ ∀ z, ψ z = F.map f z := by
    intro I hI
    obtain ⟨M, hM, hM', ε, hε, hMa, hM0, hMb⟩ := exists_endMove I.lo_neg I.hi_pos
    have hmono : StrictMono M := strictMono_of_deriv_pos hM'
    have ea : M I.lo = -1 := by
      rw [hMa I.lo (by rw [sub_self, abs_zero]; exact hε)]; ring
    have e0 : M 0 = 0 := hM0 0 (by rw [abs_zero]; exact hε)
    have eb : M I.hi = 1 := by
      rw [hMb I.hi (by rw [sub_self, abs_zero]; exact hε)]; ring
    let f : BiInterval.Emb I standard :=
      ⟨Interval.Emb.ofFun M hM (fun t _ => (hM' t).ne') fun t ht =>
        ⟨ea.ge.trans (hmono.monotone ht.1), (hmono.monotone ht.2).trans eb.le⟩,
        ε, hε, fun x hx => hM0 x hx⟩
    have hf : f.IsPreserving := hI
    have hr : f.toEmb.range = standard.toInterval.carrier := by
      refine (range_subset_carrier _).antisymm fun t ht => ?_
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc I.lt.le hM.continuous.continuousOn
        (show t ∈ Icc (M I.lo) (M I.hi) by rw [ea, eb]; exact ht)
      exact ⟨⟨x, hx⟩, rfl⟩
    let g : (F.alg I).Elements →⋆ₐ[ℂ] ((F.alg standard).space →L[ℂ] (F.alg standard).space) :=
      compHom (F.alg standard).alg.toStarSubalgebra.subtype (F.map f) (F.map_oriented f) hf
    have hg : IsNormalMap fun z => g z := (F.map_oriented f).normal
    refine ⟨M, f, NormalStarAlgHom.ofRep g hg fun z => (F.map f z).2, hM, hM', fun _ => rfl,
      ⟨ea, e0, eb⟩, ⟨ε, hε, hMa, hMb⟩, ⟨F.map_injective f, fun y => ?_⟩, fun _ => rfl⟩
    have hgen := (additivity φ hD hE f f (by rw [union_self, hr])).2
    have hsub : (range (fun x => (F.map f x).1) ∪ range fun x => (F.map f x).1) ⊆
        (IsNormalMap.range g hg : Set _) := by
      rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact IsNormalMap.mem_range.2 ⟨x, rfl⟩
    have hy : (y : (F.alg standard).space →L[ℂ] (F.alg standard).space) ∈
        IsNormalMap.range g hg := hgen hsub y.2
    obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 hy
    exact ⟨x, Subtype.ext hx⟩
  refine isDefect_of_vacuumSector φ hD hE (fun I {m} h h' hI => ?_) fun I {m} h h' hI => ?_
  · obtain ⟨M, f, ψ, hM, hM', hf, ⟨ea, e0, -⟩, ⟨ε, hε, hMa, -⟩, hψ, hψf⟩ := key I hI
    have hmono : StrictMono M := strictMono_of_deriv_pos hM'
    have hn : standard.lo < M m := ea.ge.trans_lt (hmono h)
    have hn' : M m < 0 := (hmono h').trans_eq e0
    obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := hlo hn hn'
    obtain ⟨hR, hR'⟩ := reflected hM hM' (2 * I.lo) (-2)
    obtain ⟨G, hG, hG', hGl, hGr⟩ := exists_glue hR hR' hM hM' (c := I.lo) hε fun t ht => by
      show -2 - M (2 * I.lo - t) = M t
      rw [hMa t ht, hMa (2 * I.lo - t) (by
        rw [show 2 * I.lo - t - I.lo = -(t - I.lo) by ring, abs_neg]; exact ht)]
      ring
    have hGm : StrictMono G := strictMono_of_deriv_pos hG'
    let e : Interval.Emb (I.toInterval.initial h).doubleLo
        (standard.toInterval.initial hn).doubleLo :=
      .ofFun G hG (fun t _ => (hG' t).ne') fun t ht => by
        refine ⟨?_, (hGm.monotone ht.2).trans (hGr m h.le).le⟩
        refine le_trans (le_of_eq ?_) (hGm.monotone ht.1)
        show 2 * (-1 : ℝ) - M m = G (2 * I.lo - m)
        rw [hGl _ (by linarith)]
        show _ = -2 - M (2 * I.lo - (2 * I.lo - m))
        rw [sub_sub_cancel]
        ring
    have he : e.IsPreserving := fun _ _ hab => hGm hab
    let k : Interval.Emb (I.toInterval.initial h) (standard.toInterval.initial hn) :=
      .ofFun M hM (fun t _ => (hM' t).ne') fun t ht =>
        ⟨ea.ge.trans (hmono.monotone ht.1), hmono.monotone ht.2⟩
    have hj : ∀ x, ψ (F.white (I.initialWhite h h') x) =
        F.white (standard.initialWhite hn hn') (A.map k x) := fun x => by
      rw [hψf, ← F.map_white, ← F.white_comp]
      exact congrArg (fun g => F.white g x)
        (BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext (hf _)))
    refine ⟨S.pullback ψ hψ, compHom Φ (A.map e) (A.isOrientedHom e) he,
      isNormalMap_comp (φ := fun z => A.map e z) (π := fun z => Φ z) (A.map_normal e) hΦ,
      fun x => ?_, fun x => ?_⟩
    · refine (congrArg Φ ?_).trans ((hσ (A.map k x)).trans (congrArg S.rep (hj x).symm))
      rw [← A.map_comp, ← A.map_comp]
      refine congrArg (fun g => A.map g x) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
      exact hGr t t.2.1
    · refine (congrArg Φ ?_).trans
        ((hτ (A.map k x)).trans (congrArg (fun y => (S.right y).unop) (hj x).symm))
      rw [← A.map_comp, ← A.map_comp]
      refine congrArg (fun g => A.map g x) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
      show G (2 * I.lo - (t : ℝ)) = 2 * (-1) - M t
      rw [hGl _ (by linarith [show I.lo ≤ (t : ℝ) from t.2.1])]
      show -2 - M (2 * I.lo - (2 * I.lo - (t : ℝ))) = _
      rw [sub_sub_cancel]
      ring
  · obtain ⟨M, f, ψ, hM, hM', hf, ⟨-, e0, eb⟩, ⟨ε, hε, -, hMb⟩, hψ, hψf⟩ := key I hI
    have hmono : StrictMono M := strictMono_of_deriv_pos hM'
    have hn : 0 < M m := e0.ge.trans_lt (hmono h)
    have hn' : M m < standard.hi := (hmono h').trans_eq eb
    obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := hhi hn hn'
    obtain ⟨hR, hR'⟩ := reflected hM hM' (2 * I.hi) 2
    obtain ⟨G, hG, hG', hGl, hGr⟩ := exists_glue hM hM' hR hR' (c := I.hi) hε fun t ht => by
      show M t = 2 - M (2 * I.hi - t)
      rw [hMb t ht, hMb (2 * I.hi - t) (by
        rw [show 2 * I.hi - t - I.hi = -(t - I.hi) by ring, abs_neg]; exact ht)]
      ring
    have hGm : StrictMono G := strictMono_of_deriv_pos hG'
    let e : Interval.Emb (I.toInterval.final h').doubleHi
        (standard.toInterval.final hn').doubleHi :=
      .ofFun G hG (fun t _ => (hG' t).ne') fun t ht => by
        refine ⟨(hGl m h'.le).ge.trans (hGm.monotone ht.1), ?_⟩
        refine le_trans (hGm.monotone ht.2) (le_of_eq ?_)
        show G (2 * I.hi - m) = 2 * (1 : ℝ) - M m
        rw [hGr _ (by linarith)]
        show 2 - M (2 * I.hi - (2 * I.hi - m)) = _
        rw [sub_sub_cancel]
        ring
    have he : e.IsPreserving := fun _ _ hab => hGm hab
    let k : Interval.Emb (I.toInterval.final h') (standard.toInterval.final hn') :=
      .ofFun M hM (fun t _ => (hM' t).ne') fun t ht =>
        ⟨hmono.monotone ht.1, (hmono.monotone ht.2).trans eb.le⟩
    have hj : ∀ x, ψ (F.black (I.finalBlack h h') x) =
        F.black (standard.finalBlack hn hn') (C.map k x) := fun x => by
      rw [hψf, ← F.map_black, ← F.black_comp]
      exact congrArg (fun g => F.black g x)
        (BiInterval.BlackEmb.ext (funext fun t => Subtype.ext (hf _)))
    refine ⟨S.pullback ψ hψ, compHom Φ (C.map e) (C.isOrientedHom e) he,
      isNormalMap_comp (φ := fun z => C.map e z) (π := fun z => Φ z) (C.map_normal e) hΦ,
      fun x => ?_, fun x => ?_⟩
    · refine (congrArg Φ ?_).trans ((hσ (C.map k x)).trans (congrArg S.rep (hj x).symm))
      rw [← C.map_comp, ← C.map_comp]
      refine congrArg (fun g => C.map g x) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
      exact hGl t t.2.2
    · refine (congrArg Φ ?_).trans
        ((hτ (C.map k x)).trans (congrArg (fun y => (S.right y).unop) (hj x).symm))
      rw [← C.map_comp, ← C.map_comp]
      refine congrArg (fun g => C.map g x) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
      show G (2 * I.hi - (t : ℝ)) = 2 * 1 - M t
      rw [hGr _ (by linarith [show (t : ℝ) ≤ I.hi from t.2.2])]
      show 2 - M (2 * I.hi - (2 * I.hi - (t : ℝ))) = _
      rw [sub_sub_cancel]
      ring

end FieldTheoryResults.ConformalNets
