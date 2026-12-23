import Canon.Bridge.Proofs.Knot.Movie.SaddleLevels
import Canon.Lemmas.BarNatan.FrameRecord
import Canon.Lemmas.Diagram.PresentsUnique
import Canon.Lemmas.Diagram.Raw.Drawing.SameDarts

/-!
# The window of a saddle step between records

The drawings of the two frames of a saddle step have a window: the affine square of the saddle.
Corresponding darts of the two records are over and under alike.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_window_of_isSaddleStep`.
-/

noncomputable section

open scoped Manifold Topology
open Set Filter

namespace BarNatan.OrientedTangleDiagram

open Diagram.RawPD.ComplexDrawing (squareMap squareImage unitBox IsProfileDrawing)
open Knot (shadowC)

variable {T U : OrientedTangleDiagram []} {F : Knot.Frame T.toCode} {G : Knot.Frame U.toCode}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep T.toCode U.toCode}

private theorem curve_eq_shadowC (F : Knot.Frame T.toCode) (i : Fin F.n) (t : ℝ) :
    F.complexDrawing.curve i t = shadowC (F.link i t) := by
  rw [F.complexDrawing_curve, F.isProjectionOf.1]
  apply Complex.ext <;>
    simp [Diagram.planeToComplex_re, Diagram.planeToComplex_im, Knot.shadowC_re, Knot.shadowC_im,
      Diagram.vertProj]

private theorem exists_dart_of_not_isSimple (F : Knot.Frame T.toCode) {j : Fin F.n} {u : ℝ}
    (h : ¬ F.complexDrawing.IsSimple j u) :
    ∃ d, Diagram.SameParam (F.complexDrawing.comp d) j (F.complexDrawing.par d) u := by
  simp only [Diagram.RawPD.ComplexDrawing.IsSimple, not_forall] at h
  obtain ⟨l, v, he, hne⟩ := h
  rw [F.complexDrawing_curve, F.complexDrawing_curve] at he
  have hc := F.diagram.mem_crossings (Diagram.planeToComplex_injective he).symm
    fun hs => hne hs.symm
  obtain ⟨c, -, hcc⟩ := F.isMarking.toRaw.2.2.2.2.1.surjOn hc
  set d : T.toCode.1.toRaw.Dart := (c, 0) with hd
  have hpt : F.complexDrawing.curve j u =
      F.complexDrawing.curve (F.complexDrawing.comp d) (F.complexDrawing.par d) := by
    simp only [F.complexDrawing_curve, F.complexDrawing_comp, F.complexDrawing_par]
    exact congrArg _ hcc.symm
  rcases F.complexDrawing.sameParam_of_curve_eq d j u hpt with hs | hs
  · exact ⟨_, hs.symm⟩
  · exact ⟨_, hs.symm⟩

private theorem isProfileDrawing {F : Knot.Frame T.toCode} {c : ℂ} {L : (ℝ × ℝ) ≃L[ℝ] ℂ} {h : ℝ}
    {γ : ℝ → ℝ} (hlt : ∀ q ∈ Icc (-1 : ℝ) 1, γ q < 1)
    (hin : ∀ x, shadowC x ∈ squareImage c L → (x ∈ F.link.carrier ↔ x 2 = h ∧
      ∃ z ∈ unitBox, squareMap c L z = shadowC x ∧ z.1 ^ 2 = γ z.2))
    (hleave : ∀ i, ∃ t, shadowC (F.link i t) ∉ squareImage c L) :
    F.complexDrawing.IsProfileDrawing c L γ := by
  refine ⟨fun z hz => ⟨?_, fun hq => ?_⟩, hlt, fun i t hit j u he => ?_, fun i => ?_⟩
  · rintro ⟨i, t, he⟩
    rw [curve_eq_shadowC] at he
    obtain ⟨-, z', -, hz', hq⟩ := (hin _ (he ▸ mem_image_of_mem _ hz)).1
      (mem_iUnion.2 ⟨i, t, rfl⟩)
    rwa [(squareMap c L).injective (hz'.trans he)] at hq
  · set x : EuclideanSpace ℝ (Fin 3) :=
      !₂[(squareMap c L z).re, (squareMap c L z).im, h]
    have hx : shadowC x = squareMap c L z := by
      apply Complex.ext <;> simp [x, Knot.shadowC_re, Knot.shadowC_im]
    obtain ⟨i, t, hit⟩ := mem_iUnion.1 ((hin x (hx ▸ mem_image_of_mem _ hz)).2
      ⟨by simp [x], z, hz, hx.symm, hq⟩)
    exact ⟨i, t, by rw [curve_eq_shadowC, hit, hx]⟩
  · rw [curve_eq_shadowC] at hit
    rw [curve_eq_shadowC, curve_eq_shadowC] at he
    have h1 := ((hin _ hit).1 (mem_iUnion.2 ⟨i, t, rfl⟩)).1
    have h2 := ((hin _ (he ▸ hit)).1 (mem_iUnion.2 ⟨j, u, rfl⟩)).1
    refine F.link.injective (?_ : F.link j u = F.link i t)
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    rw [Knot.shadowC_re, Knot.shadowC_re] at hre
    rw [Knot.shadowC_im, Knot.shadowC_im] at him
    ext k
    fin_cases k
    · exact hre
    · exact him
    · exact h2.trans h1.symm
  · obtain ⟨t, ht⟩ := hleave i
    exact ⟨t, by rwa [curve_eq_shadowC]⟩

/-- Whether the strand of a dart is the higher one at its crossing. -/
private theorem isOver_iff (F : Knot.Frame T.toCode) (d : T.toCode.1.Dart) :
    T.toCode.1.isOver d = true ↔
      F.link (F.comp (T.toCode.1.rot d)) (F.par (T.toCode.1.rot d)) 2 <
        F.link (F.comp d) (F.par d) 2 := by
  rw [Diagram.PD.marking_isOver_iff F.isMarking.1 F.isMarking.2.1 F.isMarking.2.2.1]
  have hne := F.complexDrawing.not_sameParam_rot d
  have he := F.complexDrawing.curve_rot d
  rw [F.complexDrawing_comp, F.complexDrawing_par] at hne he
  simp only [F.complexDrawing_curve] at he
  exact F.isProjectionOf.2 _ _ _ _ (Diagram.planeToComplex_injective he).symm hne

/-- **The window of a saddle step.**  The drawings of the frames of a saddle step have a window,
and corresponding darts are over and under alike. -/
theorem exists_window_of_isSaddleStep (hs : Knot.IsSaddleStep F G E s) :
    ∃ W : F.complexDrawing.Window G.complexDrawing, ∀ c : Fin T.numCrossings,
      U.oddOver (W.crossing c) =
        (T.oddOver c != decide (W.turn c = 1 ∨ W.turn c = 3)) := by
  obtain ⟨c₀, L, h, γ, γ', hd, hlt, hends, hshape, hinF, hinG, hlF, hlG, hcar, hray⟩ :=
    hs.exists_levels
  set A := F.complexDrawing
  set B := G.complexDrawing
  set K := squareImage c₀ L
  have hA : ∀ i t, A.curve i t = shadowC (F.link i t) := curve_eq_shadowC F
  have hB : ∀ j u, B.curve j u = shadowC (G.link j u) := curve_eq_shadowC G
  have hPA : A.IsProfileDrawing c₀ L γ := isProfileDrawing (fun q hq => (hlt q hq).1) hinF hlF
  have hPB : B.IsProfileDrawing c₀ L γ' := isProfileDrawing (fun q hq => (hlt q hq).2) hinG hlG
  have hm₀ : ∀ i t, shadowC (F.link i t) ∉ interior K → F.link i t ∈ G.link.carrier :=
    fun i t ht => (hcar _ ht).1 (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hm₁ : ∀ j u, shadowC (G.link j u) ∉ interior K → G.link j u ∈ F.link.carrier :=
    fun j u hu => (hcar _ hu).2 (mem_iUnion.2 ⟨j, u, rfl⟩)
  have hr₁ : ∀ j u i t, shadowC (G.link j u) ∉ K → F.link i t = G.link j u →
      SameRay ℝ (deriv (G.link j) u) (deriv (F.link i) t) :=
    fun j u i t hu he => (hray i t j u (he.symm ▸ hu) he.symm).symm
  -- the parameters not inside the square are limits of parameters outside it
  have hlim : (∀ i t, A.curve i t ∉ interior K → t ∈ closure {v | A.curve i v ∉ K}) ∧
      ∀ j u, B.curve j u ∉ interior K → u ∈ closure {v | B.curve j v ∉ K} := by
    rcases hshape with ⟨hthru, q₁, q₂, h1, h12, h2, hγ⟩ | ⟨⟨q₁, q₂, h1, h12, h2, hγ⟩, hthru⟩
    · obtain ⟨_, a, ha⟩ := hPA.exists_arcsIn_through hd hthru
      obtain ⟨_, b, hb⟩ := hPB.exists_arcsIn_cut hd h1 h12 h2 hγ
      exact ⟨fun i t => a.mem_closure_outside ha, fun j u => b.mem_closure_outside hb⟩
    · obtain ⟨_, a, ha⟩ := hPA.exists_arcsIn_cut hd h1 h12 h2 hγ
      obtain ⟨_, b, hb⟩ := hPB.exists_arcsIn_through hd hthru
      exact ⟨fun i t => a.mem_closure_outside ha, fun j u => b.mem_closure_outside hb⟩
  have hF : A.Follows B K := Knot.Link.follows_of_carrier hA hB hm₀ hray hlim.1
  have hF' : B.Follows A K := Knot.Link.follows_of_carrier hB hA hm₁ hr₁ hlim.2
  have hoff : ∀ d, A.point d ∉ K := fun d hm => A.not_isSimple_par d (hPA.isSimple _ _ hm)
  have hoff' : ∀ d, B.point d ∉ K := fun d hm => B.not_isSimple_par d (hPB.isSimple _ _ hm)
  have hfwd := fun d => Knot.Link.exists_dart_of_carrier hA hB hm₀ hray d (hoff d)
    fun j u => exists_dart_of_not_isSimple G
  have hbwd := fun d => Knot.Link.exists_dart_of_carrier hB hA hm₁ hr₁ d (hoff' d)
    fun j u => exists_dart_of_not_isSimple F
  obtain ⟨e, turn, hdart⟩ := Diagram.RawPD.ComplexDrawing.exists_crossing_turn
    (A := A) (B := B)
    (fun d => by
      obtain ⟨d', ho, hp, hr, -⟩ := hfwd d
      exact ⟨d', ho, hp, hr⟩)
    (fun d' => by
      obtain ⟨d, ho, hp, ⟨r, hr, hdir⟩, -⟩ := hbwd d'
      refine ⟨d, ho.symm, hp.symm, r⁻¹, inv_pos.2 hr, ?_⟩
      rw [hdir, Complex.ofReal_inv, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne'), one_mul])
  obtain ⟨W, rfl, rfl⟩ := hPA.exists_window hPB hd hends hshape hF hF' e turn hdart
  refine ⟨W, fun c => ?_⟩
  -- corresponding darts are at one point of space
  have hlink : ∀ i : ZMod 4, G.link (G.comp (W.crossing c, i + W.turn c))
      (G.par (W.crossing c, i + W.turn c)) = F.link (F.comp (c, i)) (F.par (c, i)) := by
    intro i
    obtain ⟨d', -, hp, ⟨r, hr, hdir⟩, hL⟩ := hfwd (c, i)
    obtain ⟨-, hp', r', hr', hdir'⟩ := hdart c i
    have hd' : d' = (W.crossing c, i + W.turn c) := by
      refine B.eq_of_point_eq (hp.trans hp'.symm) (div_pos hr hr') ?_
      rw [hdir, hdir', Complex.ofReal_div, ← mul_assoc,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hr'.ne')]
    subst hd'
    rw [show A.comp = F.comp from F.complexDrawing_comp,
      show A.par = F.par from F.complexDrawing_par,
      show B.comp = G.comp from G.complexDrawing_comp,
      show B.par = G.par from G.complexDrawing_par] at hL
    exact hL
  have hover : U.toCode.1.isOver (W.crossing c, (0 : ZMod 4) + W.turn c) =
      T.toCode.1.isOver (c, (0 : ZMod 4)) := by
    rw [Bool.eq_iff_iff, isOver_iff G, isOver_iff F,
      show U.toCode.1.rot (W.crossing c, (0 : ZMod 4) + W.turn c) =
        (W.crossing c, (0 + 1 : ZMod 4) + W.turn c) from Prod.ext rfl (add_right_comm _ _ _)]
    exact (by rw [hlink 0, hlink (0 + 1)] :
      G.link (G.comp (W.crossing c, (0 + 1 : ZMod 4) + W.turn c))
          (G.par (W.crossing c, (0 + 1 : ZMod 4) + W.turn c)) 2 <
        G.link (G.comp (W.crossing c, (0 : ZMod 4) + W.turn c))
          (G.par (W.crossing c, (0 : ZMod 4) + W.turn c)) 2 ↔
      F.link (F.comp (c, (0 + 1 : ZMod 4))) (F.par (c, (0 + 1 : ZMod 4))) 2 <
        F.link (F.comp (c, (0 : ZMod 4))) (F.par (c, (0 : ZMod 4))) 2)
  change Diagram.PD.overOfOdd U.oddOver (W.crossing c, (0 : ZMod 4) + W.turn c) =
    Diagram.PD.overOfOdd T.oddOver (c, (0 : ZMod 4)) at hover
  have key : ∀ (a b : Bool) (u : ZMod 4),
      (decide ((0 : ZMod 4) + u = 1 ∨ (0 : ZMod 4) + u = 3) == b) =
        (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == a) →
      b = (a != decide (u = 1 ∨ u = 3)) := by decide
  exact key _ _ (W.turn c) hover

end BarNatan.OrientedTangleDiagram

end
