/-
An interval bundle meets a lifted ball in two faces at most.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.FaceTree
import Canon.Lemmas.Topology.InvolutionCover
import Canon.Manifold3.CharacteristicSubmanifold
import Mathlib.Analysis.Convex.Contractible

/-!
# Interval bundles against a prime disc system

Let `W` be a compact interval bundle piece of `(X, P)` and `D` a prime disc system.  Points of
`W ∩ P` joined inside `W` by paths with the trivial word lie in two faces at most: pushed to
the base and lifted to the horizontal boundary, such paths would join two of three faces by a
path in `P` with the trivial word.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsPrime.face_eq_or_face_eq_of_intervalBundle`.
-/

open Set Topology Metric Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A piece swept by segments from its compact horizontal boundary retracts along them onto the
points where they meet, with continuous tracks. -/
theorem exists_retraction_of_intervalBundle {X K : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace K] [CompactSpace K] {W : Set X} {h : K × I → X} (hh : Continuous h)
    (hr : range h = W) {τ : K → K}
    (heq : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x))) :
    ∃ H : W × I → X, Continuous H ∧ (∀ w, H (w, 0) = w) ∧
      ∀ x s t (hw : h (x, s) ∈ W), H (⟨h (x, s), hw⟩, t) = h (x, unitInterval.symm t * s) := by
  let q : (K × I) × I → W × I := fun p => (⟨h p.1, hr ▸ mem_range_self _⟩, p.2)
  have hq : Continuous q :=
    ((hh.comp continuous_fst).subtype_mk fun p => hr ▸ mem_range_self _).prodMk continuous_snd
  have hqs : Function.Surjective q := fun ⟨⟨w, hw⟩, t⟩ => by
    obtain ⟨p, rfl⟩ := hr.symm.subset hw
    exact ⟨(p, t), rfl⟩
  let down : (K × I) × I → X := fun p => h (p.1.1, unitInterval.symm p.2 * p.1.2)
  have hdown : Continuous down := hh.comp (by fun_prop)
  have hfac : ∀ p p', q p = q p' → down p = down p' := by
    rintro ⟨⟨x, s⟩, t⟩ ⟨⟨y, s'⟩, t'⟩ e
    obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e
    obtain ⟨rfl, hxy⟩ := (heq x y s s').1 (congrArg Subtype.val e₁)
    exact (heq _ _ _ _).2 ⟨rfl, hxy.imp_right fun hs => ⟨by simp [hs.1], hs.2⟩⟩
  have hqq : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hqs
  let H : W × I → X := fun p => down (Function.surjInv hqs p)
  have hH : H ∘ q = down := funext fun p => hfac _ _ (Function.surjInv_eq hqs _)
  refine ⟨H, hqq.continuous_iff.2 (hH ▸ hdown), fun ⟨w, hw⟩ => ?_,
    fun x s t hw => congrFun hH ((x, s), t)⟩
  obtain ⟨p, rfl⟩ := hr.symm.subset hw
  exact (congrFun hH (p, 0)).trans (by simp [down])

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The word depends only on the points of a path. -/
theorem word_congr {x y x' y' : X} {γ : Path x y} {γ' : Path x' y'} (h : ∀ t, γ t = γ' t) :
    D.word γ = D.word γ' := by
  obtain rfl : x = x' := by rw [← γ.source, h 0, γ'.source]
  obtain rfl : y = y' := by rw [← γ.target, h 1, γ'.target]
  rw [Path.ext (funext h)]

/-- The words round a square in `X`. -/
theorem word_square (G : C(I × I, X)) {a b a' b' : X} (bot : Path a b) (top : Path a' b')
    (left : Path a a') (right : Path b b') (hbot : ∀ t, bot t = G (t, 0))
    (htop : ∀ t, top t = G (t, 1)) (hleft : ∀ t, left t = G (0, t))
    (hright : ∀ t, right t = G (1, t)) :
    D.word bot * D.word right = D.word left * D.word top := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let b₀ : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let t₁ : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  let l₀ : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let r₁ : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  have hhom := (SimplyConnectedSpace.paths_homotopic (b₀.trans r₁) (l₀.trans t₁)).map G
  have := D.word_eq_of_homotopic hhom
  rw [Path.map_trans, Path.map_trans, word_trans, word_trans] at this
  rwa [word_congr (γ := bot) (γ' := b₀.map G.continuous) hbot,
    word_congr (γ := top) (γ' := t₁.map G.continuous) htop,
    word_congr (γ := left) (γ' := l₀.map G.continuous) hleft,
    word_congr (γ := right) (γ' := r₁.map G.continuous) hright]

/-- **Interval bundles have two faces in a lifted ball.**  Of three points of the horizontal
boundary joined inside the bundle by paths with the trivial word, two lie in one face. -/
theorem IsPrime.face_eq_or_face_eq_of_intervalBundle (hD : D.IsPrime) (hP : IsClosed P)
    {W : Set X} (hW : IsIntervalBundlePiece P W) (hWc : IsCompact W) {x₁ x₂ x₃ : X}
    (h₁ : x₁ ∈ W ∩ P ∩ D.cut) (h₂ : x₂ ∈ W ∩ P ∩ D.cut) (h₃ : x₃ ∈ W ∩ P ∩ D.cut)
    (α : Path x₁ x₂) (hα : ∀ t, α t ∈ W) (hαw : D.word α = 1)
    (β : Path x₁ x₃) (hβ : ∀ t, β t ∈ W) (hβw : D.word β = 1) :
    D.face x₁ = D.face x₂ ∨ D.face x₁ = D.face x₃ ∨ D.face x₂ = D.face x₃ := by
  obtain ⟨τ, h, hτ, hfree, hh, -, hone, heq, hr⟩ := hW
  have : CompactSpace ↥(W ∩ P) := isCompact_iff_compactSpace.1 (hWc.inter_right hP)
  obtain ⟨H, hH, hH0, hHh⟩ := exists_retraction_of_intervalBundle hh hr heq
  -- the points where the segments meet, a double cover by the horizontal boundary
  let c : ↥(W ∩ P) → range fun x => h (x, 0) := rangeFactorization fun x => h (x, 0)
  have hc : Continuous c :=
    (hh.comp (by fun_prop : Continuous fun x => (x, (0 : I)))).subtype_mk _
  have hker : ∀ a b, c a = c b ↔ b = a ∨ b = τ a := fun a b => by
    rw [Subtype.ext_iff]
    exact (heq a b 0 0).trans (by simp [eq_comm])
  have hττ : Function.Involutive τ := fun a =>
    (((hker (τ a) a).1 ((hker a (τ a)).2 (Or.inr rfl)).symm).resolve_left (hfree a).symm).symm
  have hcov : IsCoveringMap c :=
    isCoveringMap_of_involution hc rangeFactorization_surjective hτ hττ hfree hker
  -- the segment from a point of the horizontal boundary
  let seg : ∀ x : ↥(W ∩ P), Path (x : X) (c x).1 := fun x =>
    ⟨⟨fun t => h (x, unitInterval.symm t), hh.comp (by fun_prop)⟩, by simp [hone],
      by simp [c, rangeFactorization]⟩
  have htrack : ∀ (w : W) (x : ↥(W ∩ P)), (w : X) = x → ∀ t,
      H (w, t) = h (x, unitInterval.symm t) := by
    intro w x hwx t
    have := hHh x 1 t (by rw [hone]; exact x.2.1)
    rw [mul_one] at this
    exact (congrArg (fun v => H (v, t)) (Subtype.ext (hwx.trans (hone x).symm))).trans this
  have hcore : ∀ w, H (w, 1) ∈ range fun x => h (x, 0) := by
    rintro ⟨w, hw⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := hr.symm.subset hw
    exact ⟨x, by simp [hHh]⟩
  -- a path in the piece, read on the core
  have key : ∀ (x y : ↥(W ∩ P)) (γ : Path (x : X) y) (hγ : ∀ t, γ t ∈ W)
      (δ : Path (c x).1 (c y).1), (∀ t, δ t = H (⟨γ t, hγ t⟩, 1)) →
      D.word γ * D.word (seg y) = D.word (seg x) * D.word δ := fun x y γ hγ δ hδ =>
    word_square ⟨fun p => H (⟨γ p.1, hγ p.1⟩, p.2), hH.comp
      (((γ.continuous.comp continuous_fst).subtype_mk fun p => hγ p.1).prodMk continuous_snd)⟩
      γ δ (seg x) (seg y) (fun t => (hH0 ⟨γ t, hγ t⟩).symm) hδ
      (fun t => (htrack _ x γ.source t).symm) (fun t => (htrack _ y γ.target t).symm)
  -- a path in the horizontal boundary
  have keyP : ∀ {x y : ↥(W ∩ P)} (q : Path x y),
      D.word (q.map continuous_subtype_val) * D.word (seg y) =
        D.word (seg x) * D.word ((q.map hc).map continuous_subtype_val) := fun {x y} q =>
    key x y (q.map continuous_subtype_val) (fun t => (q t).2.1) _ fun t => by
      refine Eq.trans ?_ (htrack ⟨(q t).1, (q t).2.1⟩ (q t) rfl 1).symm
      rw [unitInterval.symm_one]
      rfl
  have step : ∀ (x y : ↥(W ∩ P)), (x : X) ∈ D.cut → (y : X) ∈ D.cut →
      ∀ (γ : Path (x : X) y), (∀ t, γ t ∈ W) → D.word γ = 1 → D.face x ≠ D.face y →
        ∃ q : Path x (τ y), D.word ((q.map hc).map continuous_subtype_val) =
          (D.word (seg x))⁻¹ * D.word (seg y) := by
    intro x y hx hy γ hγ hγw hne
    let r : C(I, range fun x => h (x, 0)) := ⟨fun t => ⟨H (⟨γ t, hγ t⟩, 1), hcore _⟩,
      (hH.comp (((γ.continuous).subtype_mk hγ).prodMk continuous_const)).subtype_mk _⟩
    have hrx : ∀ (t : I) (z : ↥(W ∩ P)), γ t = z → r t = c z := fun t z e => Subtype.ext (by
      simp [r, c, rangeFactorization, htrack ⟨γ t, hγ t⟩ z e])
    let Γ : C(I, ↥(W ∩ P)) := hcov.liftPath r x (hrx 0 x γ.source)
    have hΓ : ∀ t, c (Γ t) = r t := congrFun (hcov.liftPath_lifts r x _)
    have hΓ0 : Γ 0 = x := hcov.liftPath_zero r x _
    have hlast := (hker y (Γ 1)).1 ((hrx 1 y γ.target).symm.trans (hΓ 1).symm)
    let δ : Path (c x).1 (c y).1 := ⟨⟨fun t => (r t).1, by fun_prop⟩,
      congrArg Subtype.val (hrx 0 x γ.source), congrArg Subtype.val (hrx 1 y γ.target)⟩
    have hδ : D.word δ = (D.word (seg x))⁻¹ * D.word (seg y) := by
      have := key x y γ hγ δ fun t => rfl
      rw [hγw, one_mul] at this
      rw [this, inv_mul_cancel_left]
    rcases hlast with h1 | h1
    · let q : Path x y := ⟨Γ, hΓ0, h1⟩
      have hq : D.word ((q.map hc).map continuous_subtype_val) = D.word δ :=
        word_congr fun t => congrArg Subtype.val (hΓ t)
      have := keyP q
      rw [hq, hδ, mul_inv_cancel_left] at this
      exact absurd (hD.face_eq_of_word_eq_one hx hy (q.map continuous_subtype_val)
        (fun t => (q t).2.2) (mul_eq_right.1 this)) hne
    · exact ⟨⟨Γ, hΓ0, h1⟩, (word_congr fun t => congrArg Subtype.val (hΓ t)).trans hδ⟩
  by_contra! hcon
  obtain ⟨q₂, hq₂⟩ := step ⟨x₁, h₁.1⟩ ⟨x₂, h₂.1⟩ h₁.2 h₂.2 α hα hαw hcon.1
  obtain ⟨q₃, hq₃⟩ := step ⟨x₁, h₁.1⟩ ⟨x₃, h₃.1⟩ h₁.2 h₃.2 β hβ hβw hcon.2.1
  let p : Path (⟨x₂, h₂.1⟩ : ↥(W ∩ P)) ⟨x₃, h₃.1⟩ :=
    ((q₂.symm.trans q₃).map hτ).cast (hττ _).symm (hττ _).symm
  have hp : D.word ((p.map hc).map continuous_subtype_val) =
      (D.word ((q₂.map hc).map continuous_subtype_val))⁻¹ *
        D.word ((q₃.map hc).map continuous_subtype_val) := by
    rw [← word_symm, ← word_trans, Path.map_symm, Path.map_symm, ← Path.map_trans,
      ← Path.map_trans]
    exact word_congr fun t => congrArg Subtype.val ((hker _ _).2 (Or.inr (hττ _).symm))
  rw [hq₂, hq₃, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at hp
  have := keyP p
  rw [hp, mul_inv_cancel_left] at this
  exact hcon.2.2 (hD.face_eq_of_word_eq_one h₂.2 h₃.2 (p.map continuous_subtype_val)
    (fun t => (p t).2.2) (mul_eq_right.1 this))

end DiscSystem

end SkeinStructure.Guts

end
