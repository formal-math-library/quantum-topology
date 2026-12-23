import Canon.CobordismLow.Framed.TwoCell
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.FrameTurning
import Canon.Lemmas.CobordismLow.Exchange

/-!
# Framings turned by a complex factor, and their composites

A framed surface is turned from another by a complex function if it has the same points and its
coordinates of every tangent vector are those of the other multiplied by the function. Vertical
composites of turned 2-bordisms are turned by the factor of the lower one below the height of
gluing and that of the upper one above it.

## Main definitions

* `CobordismLow.FramedSurface.IsTurnedBy`: surfaces with coordinates multiplied by a function.
* `CobordismLow.FramedTwoBordism.moved`: a 2-bordism moved in height.
* `CobordismLow.stackFactor`: one function below a height and another from it on.

## Main results

* `CobordismLow.FramedTwoBordism.exists_isTurnedBy_vcomp`
-/

open Set
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The coordinates depend smoothly on an independent pair and a vector. -/
theorem contDiffOn_frameCoord :
    ContDiffOn ℝ ∞ (fun x : (Fin 2 → SurfaceSpace) × SurfaceSpace ↦ frameCoord x.1 x.2)
      {x | LinearIndependent ℝ x.1} := by
  have hd : ContDiff ℝ ∞ fun x : SurfaceSpace × SurfaceSpace ↦ dotProd x.1 x.2 := by
    unfold dotProd
    have h : ContDiff ℝ ∞ fun x : Ambient × Ambient ↦ (inner ℝ x.1 x.2 : ℝ) := contDiff_inner
    have := h.comp ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)) :
        ContDiff ℝ ∞ fun x : SurfaceSpace × SurfaceSpace ↦ (x.1.2.2, x.2.2.2))
    exact (((contDiff_fst.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).add
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).mul
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).add this
  have hd' : ∀ i j, ContDiff ℝ ∞ fun x : (Fin 2 → SurfaceSpace) × SurfaceSpace ↦
      dotProd (x.1 i) (x.1 j) := fun i j ↦
    hd.comp (((contDiff_apply ℝ SurfaceSpace i).comp contDiff_fst).prodMk
      ((contDiff_apply ℝ SurfaceSpace j).comp contDiff_fst))
  have hw : ∀ i, ContDiff ℝ ∞ fun x : (Fin 2 → SurfaceSpace) × SurfaceSpace ↦
      dotProd (x.1 i) x.2 := fun i ↦
    hd.comp (((contDiff_apply ℝ SurfaceSpace i).comp contDiff_fst).prodMk contDiff_snd)
  have hden := ((hd' 0 0).mul (hd' 1 1)).sub ((hd' 0 1).mul (hd' 0 1))
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
    (((((hd' 1 1).mul (hw 0)).sub ((hd' 0 1).mul (hw 1))).contDiffOn.div hden.contDiffOn
      fun x hx ↦ gram_ne_zero hx).prodMk
    ((((hd' 0 0).mul (hw 1)).sub ((hd' 0 1).mul (hw 0))).contDiffOn.div hden.contDiffOn
      fun x hx ↦ gram_ne_zero hx))

namespace FramedSurface

/-- `T` has the points of `S`, and its coordinates of tangent vectors are those of `S` multiplied
by `u`. -/
structure IsTurnedBy (T S : FramedSurface) (u : SurfaceSpace → ℂ) : Prop where
  /-- The points are the same. -/
  carrier_eq : T.carrier = S.carrier
  /-- The coordinates are multiplied. -/
  frameCoord_eq : ∀ q ∈ S.carrier, ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier q),
    frameCoord (T.frame q) w = u q * frameCoord (S.frame q) w

variable {S T R : FramedSurface} {u v : SurfaceSpace → ℂ}

/-- Turning by one changes nothing. -/
theorem isTurnedBy_self (h : ∀ q ∈ S.carrier, u q = 1) : IsTurnedBy S S u :=
  ⟨rfl, fun q hq _ _ ↦ by rw [h q hq, one_mul]⟩

/-- A translate of a turned surface is turned by the translated factor. -/
theorem IsTurnedBy.translate (h : IsTurnedBy T S u) (d : ℝ) :
    IsTurnedBy (T.translate d 0) (S.translate d 0) fun q ↦ u (q - (d, (0, 0))) where
  carrier_eq := Set.ext fun q ↦ by
    change q - (d, ((0, 0) : ℝ × Ambient)) ∈ T.carrier ↔ _
    rw [h.carrier_eq]
    rfl
  frameCoord_eq q hq w hw := by
    have hq' : q - (d, ((0, 0) : ℝ × Ambient)) ∈ S.carrier := hq
    refine h.frameCoord_eq _ hq' w ?_
    have hT := (S.translate d 0).isTangentFrame q hq
    rw [← comb_frameCoord (S := S.translate d 0) hq hw]
    exact add_mem (Submodule.smul_mem _ _ ((S.isTangentFrame _ hq').2.2 0))
      (Submodule.smul_mem _ _ ((S.isTangentFrame _ hq').2.2 1))

/-- The factor is the coordinate of the first vector of the framing that is turned from. -/
theorem IsTurnedBy.eq_frameCoord (h : IsTurnedBy T S u) {q : SurfaceSpace} (hq : q ∈ S.carrier) :
    u q = frameCoord (T.frame q) (S.frame q 0) := by
  have h0 : frameCoord (S.frame q) (S.frame q 0) = 1 := by
    simpa [Complex.ext_iff] using frameCoord_combination (S.isTangentFrame q hq).2.1 1 0
  rw [h.frameCoord_eq q hq _ ((S.isTangentFrame q hq).2.2 0), h0, mul_one]

/-- The factor of a turned surface is smooth on it. -/
theorem IsTurnedBy.contDiffOn (h : IsTurnedBy T S u) : ContDiffOn ℝ ∞ u S.carrier :=
  (contDiffOn_frameCoord.comp (f := fun q ↦ (T.frame q, S.frame q 0))
    ((h.carrier_eq ▸ T.contDiffOn_frame).prodMk
    ((contDiff_apply ℝ SurfaceSpace (0 : Fin 2)).comp_contDiffOn S.contDiffOn_frame))
    fun q hq ↦ (T.isTangentFrame q (h.carrier_eq.symm ▸ hq)).2.1).congr
      fun q hq ↦ h.eq_frameCoord (q := q) hq

end FramedSurface

open FramedSurface

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

namespace FramedTwoBordism

/-- A 2-bordism moved in height. -/
def moved (S : FramedTwoBordism M N) (d : ℝ) : FramedTwoBordism M N where
  toSurface := S.toSurface.translate d 0
  isCompact_inter K hK := by
    have hK' : IsCompact ((fun x : ℝ × ℝ ↦ (x.1 - d, x.2)) '' K) :=
      hK.image ((continuous_fst.sub continuous_const).prodMk continuous_snd)
    refine (congrArg IsCompact ?_).mp
      ((S.isCompact_inter _ hK').image (continuous_id.add (continuous_const
        (y := ((d, ((0 : ℝ), (0 : Ambient))) : SurfaceSpace)))))
    ext q
    constructor
    · rintro ⟨p, ⟨hp, x, hx, hxp⟩, rfl⟩
      refine ⟨show p + _ - _ ∈ S.toSurface.carrier by simpa using hp, ?_⟩
      have h1 : x.1 - d = p.1 := congrArg Prod.fst hxp
      have h2 : x.2 = p.2.1 := congrArg Prod.snd hxp
      change (p.1 + d, p.2.1 + 0) ∈ K
      rwa [show (p.1 + d, p.2.1 + 0) = x from Prod.ext (by linarith) (by linarith)]
    · rintro ⟨hq, hqK⟩
      exact ⟨q - (d, (0, 0)), ⟨hq, heightTime q, hqK, by simp [heightTime]⟩, sub_add_cancel q _⟩
  exists_bottom := S.exists_bottom.imp' (· + d) fun _ ha ↦ agreeOn_translate_below ha d
  exists_top := S.exists_top.imp' (· + d) fun _ hb ↦ agreeOn_translate_above hb d
  exists_left := by
    obtain ⟨δ, hδ, h⟩ := S.exists_left
    exact ⟨δ, hδ, agreeOn_translate_sheet (W := {x | x.1 < δ}) h d⟩
  exists_right := by
    obtain ⟨R, h⟩ := S.exists_right
    exact ⟨R, agreeOn_translate_sheet (W := {x | R < x.1}) h d⟩

/-- A moved 2-bordism has the class of the original. -/
theorem mk_moved (S : FramedTwoBordism M N) (d : ℝ) :
    FramedTwoCell.mk (S.moved d) = FramedTwoCell.mk S := by
  refine FramedTwoCell.mk_eq_mk_iff.2 ?_
  change (S.toSurface.translate d 0).IsEquivalent S.toSurface
  rcases le_total 0 d with hd | hd
  · exact (S.isEquivalent_translate hd).symm
  · have := (S.isEquivalent_translate (neg_nonneg.2 hd)).translate d 0
    rw [translate_translate, neg_add_cancel, add_zero, translate_zero] at this
    exact this

end FramedTwoBordism

open scoped Classical in
/-- The function `ψ` below the height `k` and `u` from it on. -/
def stackFactor (k : ℝ) (ψ u : SurfaceSpace → ℂ) (q : SurfaceSpace) : ℂ :=
  if q.1 < k then ψ q else u q

namespace FramedTwoBordism

/-- If `W` is `S₁` below and `S₂` above, then turns `R` of `S₁` and `T` of `S₂` compose to the turn
of `W` by the stacked factor. -/
theorem exists_isTurnedBy_vcomp {P : FramedBordism X Y} {R S₁ : FramedTwoBordism P M}
    {T S₂ : FramedTwoBordism M N} {W : FramedTwoBordism P N}
    {ψ u : SurfaceSpace → ℂ} (hR : IsTurnedBy R.toSurface S₁.toSurface ψ)
    (hT : IsTurnedBy T.toSurface S₂.toSurface u) {k : ℝ}
    (hRtop : AgreeOn (aboveHeight k) R.toSurface M.toSurface)
    (hTbot : AgreeOn (belowHeight (k + 1)) T.toSurface M.toSurface)
    (hWl : AgreeOn (belowHeight (k + 1)) W.toSurface S₁.toSurface)
    (hWu : AgreeOn (aboveHeight k) W.toSurface S₂.toSurface) :
    ∃ U : FramedTwoBordism P N, R.IsVertComp T U ∧
      IsTurnedBy U.toSurface W.toSurface (stackFactor (k + 1) ψ u) := by
  have hT0 : AgreeOn (belowHeight (k + 1)) (T.toSurface.translate 0 0) M.toSurface := by
    rwa [translate_zero]
  obtain ⟨U, hl, hu⟩ := exists_glue_heights R T (lt_add_one k) hRtop hT0
  refine ⟨U, ⟨0, k, k + 1, lt_add_one k, hRtop, hT0, hl, hu⟩, ⟨?_, fun q hq w hw ↦ ?_⟩⟩
  · ext q
    rcases lt_or_ge q.1 (k + 1) with h | h
    · rw [(hl q h).1, hR.carrier_eq]
      exact (hWl q h).1.symm
    · rw [(hu q (show k < q.1 by linarith)).1, translate_zero, hT.carrier_eq]
      exact (hWu q (show k < q.1 by linarith)).1.symm
  · rcases lt_or_ge q.1 (k + 1) with h | h
    · rw [(hl q h).2, stackFactor, if_pos h, (hWl q h).2]
      refine hR.frameCoord_eq q ((hWl q h).1.1 hq) w ?_
      rwa [← hWl.tangentConeAt_eq (isOpen_lt continuous_fst continuous_const) h]
    · have h' : k < q.1 := by linarith
      rw [(hu q h').2, translate_zero, stackFactor, if_neg h.not_gt, (hWu q h').2]
      refine hT.frameCoord_eq q ((hWu q h').1.1 hq) w ?_
      rwa [← hWu.tangentConeAt_eq (isOpen_lt continuous_const continuous_fst) h']

end FramedTwoBordism

end CobordismLow
