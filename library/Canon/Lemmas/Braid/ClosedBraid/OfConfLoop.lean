/-
A link that winds around the axis along a loop of configurations is isotopic to a closed braid.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Braid.ClosedBraid.Upright
import Canon.Lemmas.Braid.ConfLoop.Discretise

/-!
# From loops of configurations to closed braids

A link that winds around the vertical axis is described by a loop of configurations: the radii
and heights of its strands as functions of the angle.  This file proves that every such link is
isotopic to the closed braid of a word.  The loop is deformed to a loop that reads a word
(`Braid.IsConfLoop.exists_confHomotopic_readsOn`), the strands are renumbered by their slots, and
a loop that reads a word is homotopic, up to a reparametrisation of the angle, to the loop of the
strands of the closed braid of that word; homotopies of loops are isotopies of the links, and of
the links with the vertical field (`Braid.ClosedBraid.upright_isotopic_of_confHomotopic`).

## Main results

* `Braid.ClosedBraid.exists_confHomotopic_strandPos`: every loop of configurations is homotopic,
  after a renumbering of its strands, to the loop of the closed braid of a word.
* `Braid.ClosedBraid.exists_isClosedBraid_upright_isotopic`: a link swept by a loop of
  configurations is isotopic to a closed braid of some word, as a framed link with the vertical
  field; `Braid.ClosedBraid.exists_isClosedBraid_isotopic_of_equiv` is the statement for links.
* `Braid.isClosure_of_confLoop`: a link swept by a loop of configurations with `N` strands is a
  closure of a braid on `N` strands.
-/

open scoped Manifold ContDiff

namespace Braid

variable {n m : ℕ}

/-- Conjugating a permutation by a bijection conjugates its powers. -/
theorem conj_zpow_apply {A B : Type*} (e : A ≃ B) (π : Equiv.Perm A) (j : ℤ) (a : A) :
    (((e.symm.trans π).trans e) ^ j) (e a) = e ((π ^ j) a) := by
  have h : ((e.symm.trans π).trans e) ^ j = e.permCongr (π ^ j) := by
    rw [← Equiv.permCongr_def]
    exact (map_zpow e.permCongrHom π j).symm
  rw [h, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- Two points are in the same cycle of a conjugate permutation if and only if their preimages
are in the same cycle of the permutation. -/
theorem sameCycle_conj_iff {A B : Type*} (e : A ≃ B) (π : Equiv.Perm A) (a : A) (b : B) :
    Equiv.Perm.SameCycle ((e.symm.trans π).trans e) (e a) b ↔ π.SameCycle a (e.symm b) := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [conj_zpow_apply] at hj
    rw [← hj, Equiv.symm_apply_apply]
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [conj_zpow_apply, hj, Equiv.apply_symm_apply]⟩

/-- A point and its image under a bijection have the same period under a permutation and its
conjugate. -/
theorem minimalPeriod_conj {A B : Type*} (e : A ≃ B) (π : Equiv.Perm A) (a : A) :
    Function.minimalPeriod ((e.symm.trans π).trans e) (e a) = Function.minimalPeriod π a := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  have h : ((e.symm.trans π).trans e)^[k] (e a) = e (π^[k] a) := by
    have h1 := conj_zpow_apply e π (k : ℤ) a
    rw [zpow_natCast, zpow_natCast] at h1
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow]
    exact h1
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [h, e.apply_eq_iff_eq]

namespace ClosedBraid

/-- A loop of configurations with `n` strands is homotopic, after a renumbering of its strands
by their slots, to the loop of the strands of the closed braid of a word, whose permutation is
the renumbered monodromy. -/
theorem exists_confHomotopic_strandPos {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (hc : IsConfLoop π r z) :
    ∃ (e : Fin n ≃ Fin n) (w : List (Fin (n - 1) × Bool)),
      (e.symm.trans π).trans e = strandPerm w ∧
        ConfHomotopic (strandPerm w) (fun b => r (e.symm b)) (fun b => z (e.symm b))
          (fun k θ => (strandPos w k θ).1) (fun k θ => (strandPos w k θ).2) := by
  obtain ⟨e, w, r', z', hhom, hread⟩ := hc.exists_confHomotopic_readsOn (Equiv.refl (Fin n))
  -- the strands are renumbered by their slots
  have hhom₁ := hhom.relabel e
  have hread₁ := hread.relabel e
  rw [Equiv.symm_trans_self] at hread₁
  have hc₁ := hhom₁.isConfLoop_right
  have hπw : (e.symm.trans π).trans e = strandPerm w := by
    ext a
    have h1 := ReadsOn.monodromy_eq hc₁ hread₁ a
    have h2 := ReadsOn.monodromy_eq (isConfLoop_strandPos w) (readsOn_strandPos w) a
    rw [Equiv.refl_apply] at h1 h2
    rw [h1, h2]
  rw [hπw] at hhom₁ hc₁
  -- the loop that reads the word is homotopic to the loop of the closed braid of the word
  obtain ⟨Φ, hΦ, hΦs, hhom₂⟩ :=
    ReadsOn.confHomotopic hc₁ (isConfLoop_strandPos w) hread₁ (readsOn_strandPos w)
  have hhom₃ := (ConfHomotopic.comp_reparam (isConfLoop_strandPos w) hΦ hΦs).symm
  exact ⟨e, w, hπw, (hhom₁.trans hhom₂).trans hhom₃⟩

/-- A link that winds around the axis along a loop of configurations with `n` strands is
braided, and it is isotopic to a closed braid of a word on `n` strands as a framed link with the
vertical field. -/
theorem exists_isClosedBraid_upright_isotopic {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (hc : IsConfLoop π r z) {f : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, π.SameCycle (f c) k)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod π (f c) * t),
      z (f c) (Function.minimalPeriod π (f c) * t)) (Function.minimalPeriod π (f c) * t)) :
    ∃ (w : List (Fin (n - 1) × Bool))
      (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (h : IsBraided L) (h' : IsBraided L'),
      IsClosedBraid w L' ∧ (upright L h).IsotopicB (upright L' h') := by
  obtain ⟨e, w, hπw, hall⟩ := exists_confHomotopic_strandPos hc
  have hf₁ : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (e (f c)) k := by
    intro k
    obtain ⟨c, hc1, hc2⟩ := hf (e.symm k)
    rw [← hπw]
    exact ⟨c, (sameCycle_conj_iff e π _ _).2 hc1,
      fun c' hc' => hc2 c' ((sameCycle_conj_iff e π _ _).1 hc')⟩
  have hper : ∀ c, Function.minimalPeriod (strandPerm w) (e (f c)) =
      Function.minimalPeriod π (f c) := by
    intro c
    rw [← hπw]
    exact minimalPeriod_conj e π (f c)
  have hcb := isClosedBraid_closedBraid w (fun c => e (f c)) hf₁
  refine ⟨w, closedBraid w (fun c => e (f c)) hf₁, isBraided_of_confLoop hc f L hL,
    hcb.isBraided, hcb, ?_⟩
  refine upright_isotopic_of_confHomotopic hall (fun c => e (f c)) hf₁ L _ _ _ (fun c t => ?_)
    (fun c t => ?_)
  · rw [hL, hper, Equiv.symm_apply_apply]
  · rw [closedBraid_apply]

/-- A link that winds around the axis along a loop of configurations whose strands are indexed
by any type with `N` elements is braided, and it is isotopic to a closed braid of a word on `N`
strands as a framed link with the vertical field. -/
theorem exists_isClosedBraid_upright_isotopic_of_equiv {A : Type*} {N : ℕ} (ι : A ≃ Fin N)
    {π : Equiv.Perm A} {r z : A → ℝ → ℝ} (hc : IsConfLoop π r z) {f : Fin m → A}
    (hf : ∀ a : A, ∃! c : Fin m, π.SameCycle (f c) a)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod π (f c) * t),
      z (f c) (Function.minimalPeriod π (f c) * t)) (Function.minimalPeriod π (f c) * t)) :
    ∃ (w : List (Fin (N - 1) × Bool))
      (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (h : IsBraided L) (h' : IsBraided L'),
      IsClosedBraid w L' ∧ (upright L h).IsotopicB (upright L' h') := by
  refine exists_isClosedBraid_upright_isotopic (hc.relabel ι) (f := fun c => ι (f c))
    (fun k => ?_) (fun c t => ?_)
  · obtain ⟨c, hc1, hc2⟩ := hf (ι.symm k)
    exact ⟨c, (sameCycle_conj_iff ι π _ _).2 hc1,
      fun c' hc' => hc2 c' ((sameCycle_conj_iff ι π _ _).1 hc')⟩
  · rw [hL, minimalPeriod_conj, Equiv.symm_apply_apply]

/-- A link that winds around the axis along a loop of configurations whose strands are indexed
by any type with `N` elements is isotopic to a closed braid of a word on `N` strands. -/
theorem exists_isClosedBraid_isotopic_of_equiv {A : Type*} {N : ℕ} (ι : A ≃ Fin N)
    {π : Equiv.Perm A} {r z : A → ℝ → ℝ} (hc : IsConfLoop π r z) {f : Fin m → A}
    (hf : ∀ a : A, ∃! c : Fin m, π.SameCycle (f c) a)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod π (f c) * t),
      z (f c) (Function.minimalPeriod π (f c) * t)) (Function.minimalPeriod π (f c) * t)) :
    ∃ (w : List (Fin (N - 1) × Bool))
      (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosedBraid w L' ∧ L.IsotopicB L' := by
  obtain ⟨w, L', h, h', hL', hiso⟩ := exists_isClosedBraid_upright_isotopic_of_equiv ι hc hf hL
  exact ⟨w, L', hL', hiso.toLink⟩

end ClosedBraid

open ClosedBraid in
/-- A link that winds around the axis along a loop of configurations with `N` strands is a
closure of a braid on `N` strands: of the braid of the word that a suitable deformation of the
loop reads. -/
theorem isClosure_of_confLoop {A : Type*} {N : ℕ} (ι : A ≃ Fin N) {π : Equiv.Perm A}
    {r z : A → ℝ → ℝ} (hc : IsConfLoop π r z) (f : Fin m → A)
    (hf : ∀ a : A, ∃! c : Fin m, π.SameCycle (f c) a)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod π (f c) * t),
      z (f c) (Function.minimalPeriod π (f c) * t)) (Function.minimalPeriod π (f c) * t)) :
    ∃ w : List (Fin (N - 1) × Bool), IsClosure (BraidGroup.mk N (FreeGroup.mk w)) L := by
  obtain ⟨w, L', hL', hiso⟩ := exists_isClosedBraid_isotopic_of_equiv ι hc hf hL
  exact ⟨w, w, L', rfl, hL', hiso.symm⟩

end Braid
