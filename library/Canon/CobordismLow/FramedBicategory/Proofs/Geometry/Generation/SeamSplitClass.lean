import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.SeamPrepare
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.SeamTurning
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.SeamSplitOriented

/-!
# Splitting classes along connected seams

A class whose oriented class is whiskered, composed below or above with a turning along the
connected seam, is a whiskering of a class over the given oriented one.

## Main results

* `CobordismLow.exists_whiskerLeft_below`, `CobordismLow.exists_whiskerLeft_above`.
* `CobordismLow.exists_whiskerRight_below`, `CobordismLow.exists_whiskerRight_above`.
-/

open Set Topology Filter CategoryTheory

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y Z : FramedPoints}

/-- Along a connected seam a band turns one whole number of times. -/
theorem exists_int_forall_seamWinding_eq {A U : FramedSurface} {J : Set ℝ} {a b : ℝ}
    (h : IsSeamBand A U J a b)
    (hconn : IsPreconnected {x : ℝ × Ambient | ((0 : ℝ), x) ∈ A.carrier ∧ x.1 ∈ J}) :
    ∃ n : ℤ, ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ A.carrier → x.1 ∈ J →
      seamWinding A U a b x = n := by
  rcases {x : ℝ × Ambient | ((0 : ℝ), x) ∈ A.carrier ∧ x.1 ∈ J}.eq_empty_or_nonempty with
    he | ⟨y, hy, hyJ⟩
  · exact ⟨0, fun x hx hxJ ↦ absurd (show x ∈ (∅ : Set (ℝ × Ambient)) from he ▸ ⟨hx, hxJ⟩)
      (notMem_empty x)⟩
  · obtain ⟨n, hn⟩ := h.exists_seamWinding_eq_int hy hyJ
    exact ⟨n, fun x hx hxJ ↦ (h.seamWinding_eq_of_isPreconnected hconn (fun z hz ↦ hz) (x := x)
      ⟨hx, hxJ⟩ (y := y) ⟨hy, hyJ⟩).trans hn⟩

namespace FramedTwoBordism

variable {M P : FramedBordism X Z} {A : FramedSurface} {J : Set ℝ} {a b : ℝ}

/-- Some turning below a band takes its turning away and keeps the orientation. -/
theorem exists_clear_below (U : FramedTwoBordism M P) (hU : IsSeamBand A U.toSurface J a b)
    (hconn : IsPreconnected {x : ℝ × Ambient | ((0 : ℝ), x) ∈ A.carrier ∧ x.1 ∈ J})
    {e : ℤ → FramedTwoCell M M} (he : IsSeamTurning e A J) :
    ∃ (k : ℤ) (W : FramedTwoBordism M P) (a' b' : ℝ),
      FramedTwoCell.mk W = (e k).vcomp (FramedTwoCell.mk U) ∧
      W.toSurface.orientation = U.toSurface.orientation ∧ IsSeamBand A W.toSurface J a' b' ∧
      ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ A.carrier → x.1 ∈ J →
        seamWinding A W.toSurface a' b' x = 0 := by
  obtain ⟨n, hn⟩ := exists_int_forall_seamWinding_eq hU hconn
  obtain ⟨a₀, ha₀⟩ := U.exists_bottom
  obtain ⟨R, hR, hRor, -, hRM, hRb, hRw⟩ := he (-n) (a₀ - 2)
  have hU0 : AgreeOn (belowHeight a₀) (U.toSurface.translate 0 0) M.toSurface := by
    rwa [translate_zero]
  obtain ⟨W, hWR, hWU⟩ := exists_glue_heights R U (c := 0) (k₁ := a₀ - 2 + 1) (k₂ := a₀)
    (by linarith) hRM hU0
  have hW : IsVertComp R U W :=
    ⟨0, a₀ - 2 + 1, a₀, by linarith, hRM, hU0, hWR, hWU⟩
  obtain ⟨a', b', hWb⟩ := hW.exists_isSeamBand hRb hU
  refine ⟨-n, W, a', b', by rw [← hR, FramedTwoCell.vcomp_mk hW], ?_, hWb, fun x hx hxJ ↦ ?_⟩
  · refine Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_
    rcases lt_or_ge q.1 a₀ with h | h
    · have e₁ := hWR.orientation
      rw [hRor] at e₁
      exact (e₁.trans (ha₀.orientation.mono fun r (hr : r.1 < a₀) ↦ hr).symm) q h
    · have e₁ := hWU.orientation
      rw [translate_zero] at e₁
      exact e₁ q (show a₀ - 2 + 1 < q.1 by linarith)
  · rw [hW.seamWinding_eq hRb hU hWb hx hxJ, hRw x hx hxJ, hn x hx hxJ]
    push_cast
    ring

/-- Some turning above a band takes its turning away and keeps the orientation. -/
theorem exists_clear_above (U : FramedTwoBordism M P) (hU : IsSeamBand A U.toSurface J a b)
    (hconn : IsPreconnected {x : ℝ × Ambient | ((0 : ℝ), x) ∈ A.carrier ∧ x.1 ∈ J})
    {e : ℤ → FramedTwoCell P P} (he : IsSeamTurning e A J) :
    ∃ (k : ℤ) (W : FramedTwoBordism M P) (a' b' : ℝ),
      FramedTwoCell.mk W = (FramedTwoCell.mk U).vcomp (e k) ∧
      W.toSurface.orientation = U.toSurface.orientation ∧ IsSeamBand A W.toSurface J a' b' ∧
      ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ A.carrier → x.1 ∈ J →
        seamWinding A W.toSurface a' b' x = 0 := by
  obtain ⟨n, hn⟩ := exists_int_forall_seamWinding_eq hU hconn
  obtain ⟨b₀, hb₀⟩ := U.exists_top
  obtain ⟨R, hR, hRor, hRP, -, hRb, hRw⟩ := he (-n) (b₀ + 1)
  have hR0 : AgreeOn (belowHeight (b₀ + 1)) (R.toSurface.translate 0 0) P.toSurface := by
    rwa [translate_zero]
  obtain ⟨W, hWU, hWR⟩ := exists_glue_heights U R (c := 0) (lt_add_one b₀) hb₀ hR0
  have hW : IsVertComp U R W := ⟨0, b₀, b₀ + 1, lt_add_one b₀, hb₀, hR0, hWU, hWR⟩
  obtain ⟨a', b', hWb⟩ := hW.exists_isSeamBand hU hRb
  refine ⟨-n, W, a', b', by rw [← hR, FramedTwoCell.vcomp_mk hW], ?_, hWb, fun x hx hxJ ↦ ?_⟩
  · refine Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_
    rcases le_or_gt q.1 b₀ with h | h
    · exact hWU.orientation q (show q.1 < b₀ + 1 by linarith)
    · have e₁ := hWR.orientation
      rw [translate_zero, hRor] at e₁
      exact (e₁.trans hb₀.orientation.symm) q h
  · rw [hW.seamWinding_eq hU hRb hWb hx hxJ, hRw x hx hxJ, hn x hx hxJ]
    push_cast
    ring

end FramedTwoBordism

open FramedTwoBordism

variable {f : FramedBordism X Y} {N N' : FramedBordism Y Z} {M M' : FramedBordism X Y}
  {g : FramedBordism Y Z} {η₀ : ℝ}

/-- A class over a whiskering on the left, with a band that can be cleared, gives a whiskering. -/
theorem exists_whiskerLeft_of_clear (hη₀ : 0 < η₀) (x : f.comp N ⟶ f.comp N')
    (s : N.oriented ⟶ N'.oriented) (hx : FramedTwoCell.oriented x = eqToHom (f.oriented_comp N) ≫
      Canon.TwoCell.hcomp (𝟙 f.oriented) s ≫ eqToHom (f.oriented_comp N').symm)
    {P : (f.comp N ⟶ f.comp N') → Prop}
    (hclear : ∀ (η : ℝ) (U : FramedTwoBordism (f.comp N) (f.comp N')) (a b : ℝ),
      0 < η → η ≤ η₀ → IsSeamBand f.toSurface U.toSurface (Iio (f.length + η)) a b →
      FramedTwoCell.mk U = x → ∃ (W : FramedTwoBordism (f.comp N) (f.comp N')) (a' b' : ℝ),
        P (FramedTwoCell.mk W) ∧ W.toSurface.orientation = U.toSurface.orientation ∧
        IsSeamBand f.toSurface W.toSurface (Iio (f.length + η)) a' b' ∧
        ∀ y : ℝ × Ambient, ((0 : ℝ), y) ∈ f.toSurface.carrier → y.1 < f.length + η →
          seamWinding f.toSurface W.toSurface a' b' y = 0) :
    ∃ m : N ⟶ N', FramedTwoCell.oriented m = s ∧ P (FramedTwoCell.whiskerLeft f m) := by
  obtain ⟨σ, rfl⟩ := Canon.TwoCell.exists_rep s
  obtain ⟨U, η, hUx, hex⟩ := FramedTwoCell.exists_rep_isExactLeft x σ hx
  obtain ⟨η', a, b, hη', hle, hband⟩ := hex.exists_isSeamBand
  have hm : 0 < min η' η₀ := lt_min hη' hη₀
  obtain ⟨W, a', b', hW, hor, hWb, hw⟩ := hclear (min η' η₀) U a b hm (min_le_right _ _)
    (hband.mono (Iio_subset_Iio (by linarith [min_le_left η' η₀])) isOpen_Iio le_rfl le_rfl) hUx
  obtain ⟨S, U', hwh, heq, hS⟩ := (show IsExactLeft f σ W η by
    unfold IsExactLeft
    rw [hor]
    exact hex).exists_split hm hWb hw
  refine ⟨FramedTwoCell.mk S, by rw [FramedTwoCell.oriented_mk, hS], ?_⟩
  rwa [FramedTwoCell.whiskerLeft_mk hwh, heq]

/-- A class over a whiskering on the right between middles of one positive length, with a band
that can be cleared, gives a whiskering. -/
theorem exists_whiskerRight_of_clear (hlen : M'.length = M.length) (hη₀ : 0 < η₀)
    (x : M.comp g ⟶ M'.comp g) (s : M.oriented ⟶ M'.oriented) {η₁ : ℝ} (hη₁ : 0 < η₁)
    {σ : Canon.TwoBordism M.oriented M'.oriented} (hσs : Canon.TwoCell.mk σ = s)
    (hσ : Canon.SignedSubmanifold.AgreeOn (afterTime (M.length - η₁)) σ.toSubmanifold
      Y.orientedPoints.sheet)
    (hx : FramedTwoCell.oriented x = eqToHom (M.oriented_comp g) ≫
      Canon.TwoCell.hcomp s (𝟙 g.oriented) ≫ eqToHom (M'.oriented_comp g).symm)
    {P : (M.comp g ⟶ M'.comp g) → Prop}
    (hclear : ∀ (η : ℝ) (U : FramedTwoBordism (M.comp g) (M'.comp g)) (a b : ℝ),
      0 < η → η ≤ η₀ →
      IsSeamBand (g.toSurface.translate 0 M.length) U.toSurface (Ioi (M.length - η)) a b →
      FramedTwoCell.mk U = x → ∃ (W : FramedTwoBordism (M.comp g) (M'.comp g)) (a' b' : ℝ),
        P (FramedTwoCell.mk W) ∧ W.toSurface.orientation = U.toSurface.orientation ∧
        IsSeamBand (g.toSurface.translate 0 M.length) W.toSurface (Ioi (M.length - η)) a' b' ∧
        ∀ y : ℝ × Ambient, ((0 : ℝ), y) ∈ (g.toSurface.translate 0 M.length).carrier →
          M.length - η < y.1 →
            seamWinding (g.toSurface.translate 0 M.length) W.toSurface a' b' y = 0) :
    ∃ m : M ⟶ M', FramedTwoCell.oriented m = s ∧ P (FramedTwoCell.whiskerRight m g) := by
  subst hσs
  obtain ⟨U, η, hUx, hex⟩ := FramedTwoCell.exists_rep_isExactRight hlen x σ hη₁ hσ hx
  obtain ⟨η', a, b, hη', hle, hband⟩ := hex.exists_isSeamBand hlen
  have hm : 0 < min η' η₀ := lt_min hη' hη₀
  obtain ⟨W, a', b', hW, hor, hWb, hw⟩ := hclear (min η' η₀) U a b hm (min_le_right _ _)
    (hband.mono (Ioi_subset_Ioi (by linarith [min_le_left η' η₀])) isOpen_Ioi le_rfl le_rfl) hUx
  obtain ⟨S, U', hwh, heq, hS⟩ := (show IsExactRight σ g W η by
    unfold IsExactRight
    rw [hor]
    exact hex).exists_split hlen hm hWb hw
  refine ⟨FramedTwoCell.mk S, by rw [FramedTwoCell.oriented_mk, hS], ?_⟩
  rwa [FramedTwoCell.whiskerRight_mk hwh, heq]

/-- A class over a whiskering on the left is, below some turning along the connected seam, a
whiskering. -/
theorem exists_whiskerLeft_below (hη₀ : 0 < η₀)
    (hconn : ∀ η ∈ Ioc 0 η₀, IsPreconnected
      {y : ℝ × Ambient | ((0 : ℝ), y) ∈ f.toSurface.carrier ∧ y.1 ∈ Iio (f.length + η)})
    {e : ℤ → FramedTwoCell (f.comp N) (f.comp N)}
    (he : ∀ η ∈ Ioc 0 η₀, IsSeamTurning e f.toSurface (Iio (f.length + η)))
    (x : f.comp N ⟶ f.comp N') (s : N.oriented ⟶ N'.oriented)
    (hx : FramedTwoCell.oriented x = eqToHom (f.oriented_comp N) ≫
      Canon.TwoCell.hcomp (𝟙 f.oriented) s ≫ eqToHom (f.oriented_comp N').symm) :
    ∃ (k : ℤ) (m : N ⟶ N'), FramedTwoCell.oriented m = s ∧
      (e k).vcomp x = FramedTwoCell.whiskerLeft f m := by
  obtain ⟨m, hm, k, hk⟩ := exists_whiskerLeft_of_clear hη₀ x s hx
    (P := fun z ↦ ∃ k, (e k).vcomp x = z) fun η U a b h0 h1 hU hUx ↦ by
      obtain ⟨k, W, a', b', hW, hor, hWb, hw⟩ :=
        U.exists_clear_below hU (hconn η ⟨h0, h1⟩) (he η ⟨h0, h1⟩)
      exact ⟨W, a', b', ⟨k, by rw [hW, hUx]⟩, hor, hWb, hw⟩
  exact ⟨k, m, hm, hk⟩

/-- A class over a whiskering on the left is, above some turning along the connected seam, a
whiskering. -/
theorem exists_whiskerLeft_above (hη₀ : 0 < η₀)
    (hconn : ∀ η ∈ Ioc 0 η₀, IsPreconnected
      {y : ℝ × Ambient | ((0 : ℝ), y) ∈ f.toSurface.carrier ∧ y.1 ∈ Iio (f.length + η)})
    {e : ℤ → FramedTwoCell (f.comp N') (f.comp N')}
    (he : ∀ η ∈ Ioc 0 η₀, IsSeamTurning e f.toSurface (Iio (f.length + η)))
    (x : f.comp N ⟶ f.comp N') (s : N.oriented ⟶ N'.oriented)
    (hx : FramedTwoCell.oriented x = eqToHom (f.oriented_comp N) ≫
      Canon.TwoCell.hcomp (𝟙 f.oriented) s ≫ eqToHom (f.oriented_comp N').symm) :
    ∃ (k : ℤ) (m : N ⟶ N'), FramedTwoCell.oriented m = s ∧
      x ≫ e k = FramedTwoCell.whiskerLeft f m := by
  obtain ⟨m, hm, k, hk⟩ := exists_whiskerLeft_of_clear hη₀ x s hx
    (P := fun z ↦ ∃ k, x ≫ e k = z) fun η U a b h0 h1 hU hUx ↦ by
      obtain ⟨k, W, a', b', hW, hor, hWb, hw⟩ :=
        U.exists_clear_above hU (hconn η ⟨h0, h1⟩) (he η ⟨h0, h1⟩)
      exact ⟨W, a', b', ⟨k, by rw [hW, hUx]; rfl⟩, hor, hWb, hw⟩
  exact ⟨k, m, hm, hk⟩

/-- A class over a whiskering on the right between middles of one length is, below some turning
along the connected seam, a whiskering. -/
theorem exists_whiskerRight_below (hlen : M'.length = M.length) (hη₀ : 0 < η₀)
    (hconn : ∀ η ∈ Ioc 0 η₀, IsPreconnected {y : ℝ × Ambient |
      ((0 : ℝ), y) ∈ (g.toSurface.translate 0 M.length).carrier ∧ y.1 ∈ Ioi (M.length - η)})
    {e : ℤ → FramedTwoCell (M.comp g) (M.comp g)}
    (he : ∀ η ∈ Ioc 0 η₀,
      IsSeamTurning e (g.toSurface.translate 0 M.length) (Ioi (M.length - η)))
    (x : M.comp g ⟶ M'.comp g) (s : M.oriented ⟶ M'.oriented) {η₁ : ℝ} (hη₁ : 0 < η₁)
    {σ : Canon.TwoBordism M.oriented M'.oriented} (hσs : Canon.TwoCell.mk σ = s)
    (hσ : Canon.SignedSubmanifold.AgreeOn (afterTime (M.length - η₁)) σ.toSubmanifold
      Y.orientedPoints.sheet)
    (hx : FramedTwoCell.oriented x = eqToHom (M.oriented_comp g) ≫
      Canon.TwoCell.hcomp s (𝟙 g.oriented) ≫ eqToHom (M'.oriented_comp g).symm) :
    ∃ (k : ℤ) (m : M ⟶ M'), FramedTwoCell.oriented m = s ∧
      (e k).vcomp x = FramedTwoCell.whiskerRight m g := by
  obtain ⟨m, hm, k, hk⟩ := exists_whiskerRight_of_clear hlen hη₀ x s hη₁ hσs hσ hx
    (P := fun z ↦ ∃ k, (e k).vcomp x = z) fun η U a b h0 h1 hU hUx ↦ by
      obtain ⟨k, W, a', b', hW, hor, hWb, hw⟩ :=
        U.exists_clear_below hU (hconn η ⟨h0, h1⟩) (he η ⟨h0, h1⟩)
      exact ⟨W, a', b', ⟨k, by rw [hW, hUx]⟩, hor, hWb, hw⟩
  exact ⟨k, m, hm, hk⟩

/-- A class over a whiskering on the right between middles of one length is, above some turning
along the connected seam, a whiskering. -/
theorem exists_whiskerRight_above (hlen : M'.length = M.length) (hη₀ : 0 < η₀)
    (hconn : ∀ η ∈ Ioc 0 η₀, IsPreconnected {y : ℝ × Ambient |
      ((0 : ℝ), y) ∈ (g.toSurface.translate 0 M.length).carrier ∧ y.1 ∈ Ioi (M.length - η)})
    {e : ℤ → FramedTwoCell (M'.comp g) (M'.comp g)}
    (he : ∀ η ∈ Ioc 0 η₀,
      IsSeamTurning e (g.toSurface.translate 0 M.length) (Ioi (M.length - η)))
    (x : M.comp g ⟶ M'.comp g) (s : M.oriented ⟶ M'.oriented) {η₁ : ℝ} (hη₁ : 0 < η₁)
    {σ : Canon.TwoBordism M.oriented M'.oriented} (hσs : Canon.TwoCell.mk σ = s)
    (hσ : Canon.SignedSubmanifold.AgreeOn (afterTime (M.length - η₁)) σ.toSubmanifold
      Y.orientedPoints.sheet)
    (hx : FramedTwoCell.oriented x = eqToHom (M.oriented_comp g) ≫
      Canon.TwoCell.hcomp s (𝟙 g.oriented) ≫ eqToHom (M'.oriented_comp g).symm) :
    ∃ (k : ℤ) (m : M ⟶ M'), FramedTwoCell.oriented m = s ∧
      x ≫ e k = FramedTwoCell.whiskerRight m g := by
  obtain ⟨m, hm, k, hk⟩ := exists_whiskerRight_of_clear hlen hη₀ x s hη₁ hσs hσ hx
    (P := fun z ↦ ∃ k, x ≫ e k = z) fun η U a b h0 h1 hU hUx ↦ by
      obtain ⟨k, W, a', b', hW, hor, hWb, hw⟩ :=
        U.exists_clear_above hU (hconn η ⟨h0, h1⟩) (he η ⟨h0, h1⟩)
      exact ⟨W, a', b', ⟨k, by rw [hW, hUx]; rfl⟩, hor, hWb, hw⟩
  exact ⟨k, m, hm, hk⟩

end CobordismLow
