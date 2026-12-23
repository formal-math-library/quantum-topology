/-
The deep levels of placed cores and the shrinking of their parallels.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.ParallelShrink
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.DeepLevels
import Canon.Lemmas.Knot.Framed

/-!
# Carried cores

Two cores in a sheet model with constant fields, placed in two ways, and isotopies of both framed
images to one round link with vertical fields give everything deep in the tower: the diffeomorphism
that carries the round circles, the thin tubes and balls with the inner map, and an isotopy inside
the placed slab of any parallels along the fields to straight thin parallels in the tubes.

## Main results

* `FarFloer.HaydenSundberg.exists_carriedCores`.
-/

open AlgebraicTopology CategoryTheory Set Metric Filter Knot
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four-dimensional Euclidean space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The first integral homology functor. -/
private abbrev F₁ : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

/-- A set of directions. -/
private abbrev dirs (F : E4 → ℝ) (c : ℝ) : Set E4 :=
  sphere (0 : E4) 1 ∩ {u | F u < c}

/-- The derivative of a placement is undone by that of its inverse. -/
theorem IsSheetPlacement.fderiv_comp {S : SheetData} {ι ι' : E3 → E3} (H : S.IsGood)
    (P : IsSheetPlacement S ι ι') {x : E3} (hx : x ∈ S.modelRegion) (u : E3) :
    fderiv ℝ ι' (ι x) (fderiv ℝ ι x u) = u := by
  have hi := ((P.map' (ι x) (mem_image_of_mem ι hx)).2.2.differentiableAt (by simp)).hasFDerivAt
  have h := hi.comp x ((P.map x hx).2.differentiableAt (by simp)).hasFDerivAt
  have e : ι' ∘ ι =ᶠ[𝓝 x] id :=
    (H.isOpen_modelRegion.eventually_mem hx).mono fun z hz => (P.map z hz).1
  exact DFunLike.congr_fun ((h.congr_of_eventuallyEq e.symm).unique (hasFDerivAt_id x)) u

variable {S : SheetData} {ι₀ ι₀' ι₁ ι₁' : E3 → E3} (H : S.IsGood)
  (P : IsSheetPlacement S ι₀ ι₀') (Q : IsSheetPlacement S ι₁ ι₁')

include H P Q in
/-- **Carried cores**: the deep levels, the inner map and the shrinking of parallels, from the two
isotopies of the framed placed cores to round circles. -/
theorem exists_carriedCores {C : Fin 2 → E3} {R : Fin 2 → ℝ} (hR : ∀ i, 0 < R i)
    (hsep : ∀ i j, i ≠ j → 2 * R i + 2 * R j ≤ dist (C i) (C j))
    {K : Fin 2 → ℝ → E3} {ν : Fin 2 → E3} (hK : ∀ i, ContDiff ℝ ∞ (K i))
    (hKp : ∀ i, Function.Periodic (K i) (2 * Real.pi)) (hKd : ∀ i t, deriv (K i) t ≠ 0)
    (hregion : ∀ i t (s : ℝ), |s| < 2 → K i t + s • ν i ∈ S.modelRegion)
    (hslab : ∀ i t (s : ℝ), |s| ≤ 1 → S.slabFun (K i t + s • ν i) < 3/2)
    (hribbon : ∀ i j t (s : ℝ) t' (s' : ℝ), |s| ≤ 1 → |s'| ≤ 1 →
      K i t + s • ν i = K j t' + s' • ν j → i = j ∧ s = s' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi))
    (hpos : ∀ y ∈ ι₀ '' S.modelRegion, 0 < (fderiv ℝ (ι₁ ∘ ι₀') y).det)
    {M L L' : FramedLink E3 2} (hM : ∀ i, range (M.toFun i) = {p | torusQ (C i) (R i) p = 0})
    (hMf : ∀ i t, M.framing i t = !₂[0, 0, 1])
    (hL : ∀ i t, L.toFun i t = ι₀ (K i t))
    (hLf : ∀ i t, L.framing i t = fderiv ℝ ι₀ (K i t) (ν i))
    (hL' : ∀ i t, L'.toFun i t = ι₁ (K i t))
    (hLf' : ∀ i t, L'.framing i t = fderiv ℝ ι₁ (K i t) (ν i))
    (hML : M.IsotopicB L) (hML' : M.IsotopicB L') :
    ∃ (X X' : E3 → E3) (b e : E3 → ℝ) (Y Y' : E3 → E3), ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ X' ∧
      (∀ x, X' (X x) = x) ∧ (∀ y, X (X' y) = y) ∧ (∀ x, 0 < (fderiv ℝ X x).det) ∧
      (∀ i t, X (M.toFun i t) = ι₀ (K i t)) ∧
      (∃ r > 0, (∀ i, r ≤ R i / 2) ∧ b = roundTube C R r ∘ X' ∧
        e = nested (ballFun C R) (roundTube C R r) ∘ X') ∧
      IsDeep S ι₀ b ∧ (∀ i p, torusQ (C i) (R i) p = 0 → b (X p) = 1/2) ∧
      IsTowerTransport (1/20) (sphereFun 3 e)
        (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
          (sphereFun (3/2) (S.middleFun ι₀ b)))
        (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
          (sphereFun (1/2) S.slabG))
        (sphereFun (1/2) S.colFun) (dirSet univ) (dirSet univ) (dirSet (ι₀ '' S.modelRegion))
        (dirSet (ι₁ '' S.modelRegion)) (sphereMap Y) (sphereMap Y') (sphereMap ι₁ ∘ sphereMap ι₀')
        (sphereMap ι₀ ∘ sphereMap ι₁') ∧
      (∀ D Z : Set E4, D = dirs (sphereFun 3 e) 2 →
        Z = dirs (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
          (sphereFun (3/2) (S.middleFun ι₀ b))) 1 →
        Subsingleton (F₁.obj (TopCat.of D)) ∧
          (∀ u ∈ Z, ∀ v ∈ Z, JoinedIn D u v → JoinedIn Z u v) ∧
          ∀ u ∈ D, ∃ v ∈ Z, JoinedIn D u v) ∧
      ∀ {m : ℕ} (Λ : Link 𝓘(ℝ, E3) E3 m) (κ : Fin m → Fin 2) {h sgn : Fin m → ℝ},
        (∀ j, sgn j = 1 ∨ sgn j = -1) →
        (∀ j j', κ j = κ j' → h j = h j' → j = j') → (∀ j, |h j| ≤ 1) →
        (∀ j t, Λ j t = ι₀ (K (κ j) (sgn j * t) + h j • ν (κ j))) →
        ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∃ (Λ₂ : Link 𝓘(ℝ, E3) E3 m) (f : Link.Isotopy Λ Λ₂),
          (∀ j t, Λ₂ j t = X (M.toFun (κ j) (sgn j * t) + (η * h j) • !₂[0, 0, 1]) ∧
            b (Λ₂ j t) < 1) ∧
          ∀ τ j t, ∃ p, S.slabFun p < 3/2 ∧ ι₀ p = f.toFun τ j t := by
  obtain ⟨X, X', hX, hX', hl, hr, ⟨KX, hKX, hXfix⟩, hdet, hXM⟩ :=
    exists_supported_diffeomorph hML
  have hXfix' : ∀ y ∉ KX, X' y = y := fun y hy => by
    conv_lhs => rw [← hXfix y hy]
    exact hl y
  have hK0 : ∀ i t, K i t ∈ S.modelRegion ∧ S.slabFun (K i t) < 3/2 := fun i t => by
    have h₁ := hregion i t 0 (by simp)
    have h₂ := hslab i t 0 (by simp)
    rw [zero_smul, add_zero] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hXK : ∀ i t, X (M.toFun i t) = ι₀ (K i t) := fun i t => ((hXM i t).1).trans (hL i t)
  obtain ⟨b, e, Y, Y', hform, D, hcore, htr, hslice⟩ :=
    exists_deepLevels H P Q hR hsep hX hX' hl hr hKX hXfix' (hML.symm.trans hML')
      (fun i p hp => by
        obtain ⟨t, rfl⟩ := (hM i).ge hp
        refine ⟨?_, ?_, i, t, (hXM i t).1⟩ <;> rw [hXK]
        exacts [mem_image_of_mem ι₀ (hK0 i t).1,
          (congrArg S.slabFun (P.map _ (hK0 i t).1).1).trans_lt (hK0 i t).2])
      (fun i t => hL i t ▸ mem_image_of_mem ι₀ (hK0 i t).1)
      (fun i t => hpos _ (hL i t ▸ mem_image_of_mem ι₀ (hK0 i t).1))
      (fun i t => by rw [hL, (P.map _ (hK0 i t).1).1, hL'])
      (fun i t => by
        have hx := (hK0 i t).1
        have hi : HasFDerivAt ι₁ (fderiv ℝ ι₁ (K i t)) (ι₀' (ι₀ (K i t))) := by
          rw [(P.map _ hx).1]
          exact ((Q.map _ hx).2.differentiableAt (by simp)).hasFDerivAt
        rw [hL, hLf, hLf', (hi.comp _ ((P.map' _ (mem_image_of_mem ι₀ hx)).2.2.differentiableAt
          (by simp)).hasFDerivAt).fderiv]
        exact congrArg (fderiv ℝ ι₁ (K i t)) (P.fderiv_comp H hx (ν i)))
  refine ⟨X, X', b, e, Y, Y', hX, hX', hl, hr, hdet, hXK, hform, D, hcore, htr, hslice,
    fun {m} Λ κ {h sgn} hσ hκ hh hΛ => ?_⟩
  have hcore' : ∀ i t, b (X (M.toFun i t)) = 1/2 := fun i t =>
    hcore i _ ((hM i).le (mem_range_self t))
  have hz : ∀ i t, (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) (M.toFun i t) = C i 2 :=
    fun i t => by
      have h : torusQ (C i) (R i) (M.toFun i t) = 0 := (hM i).le (mem_range_self t)
      rw [torusQ, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at h
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 h.2)
  have hinjP : ∀ {x y}, x ∈ S.modelRegion → y ∈ S.modelRegion → ι₀ x = ι₀ y → x = y :=
    fun {x y} hx hy he => by rw [← (P.map x hx).1, he, (P.map y hy).1]
  have hline : ∀ i (t s : ℝ),
      HasDerivAt (fun u => K i u + s • ν i) (deriv (K i) t) t := fun i t s =>
    ((hK i).differentiable (by simp) t).hasDerivAt.add_const _
  obtain ⟨η₀, hη₀, hη⟩ := exists_parallelShrink (P := fun i p => ι₀ (K i p.1 + p.2 • ν i))
    (fun i p hp => ((P.map _ (hregion i p.1 p.2 (abs_lt.2 hp.2))).2.comp p
      (((hK i).comp contDiff_fst).add (contDiff_snd.smul contDiff_const)).contDiffAt
      ).contDiffWithinAt)
    (fun i t s => congrArg ι₀ (by rw [hKp i t]))
    (fun i j t s t' s' hs hs' he => hribbon i j t s t' s' hs hs'
      (hinjP (hregion i t s (by linarith)) (hregion j t' s' (by linarith)) he))
    (fun i t s hs h0 => by
      have hx := hregion i t s (by linarith)
      rw [show deriv (fun u => ι₀ (K i u + s • ν i)) t =
          fderiv ℝ ι₀ (K i t + s • ν i) (deriv (K i) t) from
        (((P.map _ hx).2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
          (hline i t s)).deriv] at h0
      exact hKd i t (by rw [← P.fderiv_comp H hx (deriv (K i) t), h0, map_zero]))
    hX hX' hl hr (c := M.toFun)
    (fun i t => by
      show X' (ι₀ (K i t + (0 : ℝ) • ν i)) = _
      rw [zero_smul, add_zero, ← hXK, hl])
    (v := !₂[0, 0, 1]) (z := fun i => C i 2) (by simp) hz
    (fun i t => by
      have hx := (hK0 i t).1
      have hs : HasDerivAt (fun s : ℝ => K i t + s • ν i) (ν i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ν i)).const_add (K i t)
      have hι : HasDerivAt (fun s : ℝ => ι₀ (K i t + s • ν i))
          (fderiv ℝ X (M.toFun i t) (M.framing i t)) 0 := by
        rw [(hXM i t).2.2, hLf]
        exact HasFDerivAt.comp_hasDerivAt_of_eq (y := K i t) 0
          ((P.map _ hx).2.differentiableAt (by simp)).hasFDerivAt hs (by simp)
      have hd := HasFDerivAt.comp_hasDerivAt_of_eq (y := X (M.toFun i t)) 0
        (hX'.differentiable (by simp) _).hasFDerivAt hι (by simp [hXK])
      have e := ((hX'.differentiable (by simp) (X (M.toFun i t))).hasFDerivAt.comp _
        (hX.differentiable (by simp) (M.toFun i t)).hasFDerivAt)
      rw [show X' ∘ X = id from funext hl] at e
      rwa [show fderiv ℝ X' (X (M.toFun i t)) (fderiv ℝ X (M.toFun i t) (M.framing i t)) =
        M.framing i t from DFunLike.congr_fun (e.unique (hasFDerivAt_id _)) _, hMf] at hd)
    (N := {p | b (X p) < 1})
    (isOpen_lt (D.contDiff.continuous.comp hX.continuous) continuous_const)
    (fun i t => by simp [hcore']; norm_num) Λ κ hσ hκ hh hΛ
  refine ⟨η₀, hη₀, fun η h0 hle => ?_⟩
  obtain ⟨Λ₂, f, hΛ₂, hlev⟩ := hη η h0 hle
  refine ⟨Λ₂, f, fun j t => ⟨(hΛ₂ j t).1, ?_⟩, fun τ j t => ?_⟩
  · rw [(hΛ₂ j t).1]
    exact (hΛ₂ j t).2
  · rcases hlev τ j t with ⟨i, u, s, hs, he⟩ | ⟨q, hq, he⟩
    · exact ⟨_, hslab i u s hs, he.symm⟩
    · rw [← he]
      exact D.deep _ (lt_trans hq (by norm_num))

end FarFloer.HaydenSundberg

end
