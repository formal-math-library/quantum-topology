/-
Ribbon movies and the collapsed homology of their ends.
-/
import Canon.KnotFloer.TorsionCobordism.Proofs.RibbonLevel
import Canon.Lemmas.Grid.Concordance.BraidBirth
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.Torsion.LevelInvariance
import Canon.Lemmas.Grid.Torsion.LevelState
import Canon.Lemmas.Grid.Torsion.OSwitchBraid
import Canon.Lemmas.Grid.Torsion.SplitBirth

/-!
# Ribbon movies and collapsed grid homology

A birth and a saddle joining two components, between labelled braids, carry the state of a level
of a ribbon movie to the next level.  So along a movie without deaths and of Euler characteristic
zero the collapsed homologies of presentations of the two ends are related by maps which invert
each other up to a power of the variable at most the number of saddle steps.

## Main results

* `Grid.Diagram.IsBraidBirth.levelState`, `Grid.Diagram.IsBraidSaddle.levelState`: the two steps.
* `KnotFloer.exists_maps_of_ribbonMovie`: the maps between the ends of a movie.
-/

open scoped Manifold
open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {M₀ : Type*} [AddCommGroup M₀] [Module (ZMod 2) M₀] {v₀ : Module.End (ZMod 2) M₀}
  {n n' l b s : ℕ} {G : Diagram n} {G' : Diagram n'}

/-- Every column of a diagram with a small unknot is an old one or one of the two new ones. -/
private theorem exists_old_or_new {N : ℕ} (c : Fin N) (i : Fin (N + 2)) :
    i = c.succ.castSucc ∨ i = c.succ.succ ∨
      ∃ k, i = c.succ.succ.succAbove (c.succ.succAbove k) := by
  rcases Fin.eq_self_or_eq_succAbove c.succ.succ i with h | ⟨k, rfl⟩
  · exact Or.inr (Or.inl h)
  · rcases Fin.eq_self_or_eq_succAbove c.succ k with rfl | ⟨a, rfl⟩
    · exact Or.inl (Fin.succAbove_succ_self _)
    · exact Or.inr (Or.inr ⟨a, rfl⟩)

/-- **A birth between labelled braids keeps the state**, with one birth more. -/
theorem IsBraidBirth.levelState {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin (l + 1 + 1)}
    {j₀ : Fin (l + 1 + 1)} (h : IsBraidBirth G lab G' lab' j₀)
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin (l + 1 + 1)) (he' : ∀ c, e' (G'.comp c) = lab' c)
    {m : Fin (l + 1) → Fin n} (hm : ∀ t, lab (m t) = t)
    {m' : Fin (l + 1 + 1) → Fin n'} (hm' : ∀ t, lab' (m' t) = t)
    {r : Fin (l + 1)} (hG : LevelState v₀ G lab m r b s) :
    LevelState v₀ G' lab' m' (j₀.succAbove r) (b + 1) s := by
  classical
  obtain ⟨N, H, μ, ε, c, j, hε, hμc, rfl, hH, hb⟩ := h.exists_splitUnknot e he e' he' r
  obtain ⟨ν, ε', hε', hold, hν₁, hν₂, hH'⟩ := hb false
  obtain ⟨mH, hmH⟩ := H.exists_marking ε hε
  set S := H.splitUnknot c.succ (H.X c).castSucc false
  replace hH' : G'.LMoveEquiv lab' S ν := hH'
  set mS : Fin (l + 1 + 1) → Fin (N + 2) :=
    Fin.insertNth j₀ c.succ.succ fun t => c.succ.succ.succAbove (c.succ.succAbove (mH t)) with hmS
  have hmSlab : ∀ t, ν (mS t) = t := fun t => by
    rcases Fin.eq_self_or_eq_succAbove j₀ t with rfl | ⟨t, rfl⟩
    · simp only [mS, Fin.insertNth_apply_same, hν₂]
    · simp only [mS, Fin.insertNth_apply_succAbove, hold, hmH]
  have hSt : LevelState v₀ H μ mH r b s :=
    (levelEquiv_of_lMoveEquiv hH e he ε hε hm hmH).levelState e he hG
  refine (levelEquiv_of_lMoveEquiv hH' e' he' ε' hε' hm' hmSlab).symm.levelState
    (ε' : S.Component ≃ Fin (l + 1 + 1)) hε' fun g hg => ?_
  obtain ⟨f, hf⟩ := H.exists_labelOps ε hε mH
  obtain ⟨H₁, hH₁, hB⟩ := H.exists_blockTwo c
  have hrange : Set.range mS = insert c.succ.succ
      ((fun i => c.succ.succ.succAbove (c.succ.succAbove i)) '' Set.range mH) := by
    rw [hmS, Fin.range_insertNth, ← Set.range_comp]
    rfl
  obtain ⟨E, -, -, hEv, hEu, hED⟩ := H.exists_splitBirth hH₁ hB hrange
    (isInduced_mulVar_of_comp_eq (t := μ c) (ε.injective (by rw [hε, hε, hmH])))
  have hnew : (univ.filter fun i => ν i = j₀) = {c.succ.castSucc, c.succ.succ} := by
    ext i
    rcases exists_old_or_new c i with rfl | rfl | ⟨k, rfl⟩
    · simp only [mem_filter, mem_univ, true_and, hν₁, mem_insert, mem_singleton, true_or]
    · simp only [mem_filter, mem_univ, true_and, hν₂, mem_insert, mem_singleton, or_true]
    · have h1 : c.succ.succ.succAbove (c.succ.succAbove k) ≠ c.succ.castSucc := fun h' => by
        rw [← Fin.succAbove_succ_self c.succ] at h'
        exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective h')
      simp only [mem_filter, mem_univ, true_and, hold, Fin.succAbove_ne, mem_insert,
        mem_singleton, h1, or_false, Fin.succAbove_ne c.succ.succ]
  have hnew' : ∀ y z, g j₀ (E (y, z)) = E (H.collapsedVar mH z, 0) :=
    hEu _ (hnew ▸ hg j₀)
  have hold' : ∀ t, t ≠ r → ∀ y z, g (j₀.succAbove t) (E (y, z)) = E (f t y, f t z) := by
    intro t ht y z
    refine (hED (univ.filter fun i => μ i = t) _ _ (hf t) ?_ y z).trans
      (by rw [if_neg (by simpa [hμc] using ht.symm), add_zero])
    have hset : (univ.filter fun i => ν i = j₀.succAbove t) = (univ.filter fun i => μ i = t).image
        fun i => c.succ.succ.succAbove (c.succ.succAbove i) := by
      ext i
      rcases exists_old_or_new c i with rfl | rfl | ⟨k, rfl⟩
      · simp only [mem_filter, mem_univ, true_and, hν₁, mem_image,
          (Fin.succAbove_ne j₀ t).symm, false_iff, not_exists, not_and]
        intro k _ h'
        rw [← Fin.succAbove_succ_self c.succ] at h'
        exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective h')
      · simp [hν₂, (Fin.succAbove_ne j₀ t).symm, Fin.succAbove_ne]
      · simp [hold]
    rw [← hset]
    exact hg _
  have hv : ∀ y, E.symm (S.collapsedVar mS y) =
      (H.collapsedVar mH (E.symm y).1, H.collapsedVar mH (E.symm y).2) := fun y =>
    E.injective (by rw [E.apply_symm_apply, hEv, Prod.mk.eta, E.apply_symm_apply])
  refine (hSt f hf).birth (v' := S.collapsedVar mS) (f' := g) j₀
    (E.toLinearMap ∘ₗ LinearMap.inl (ZMod 2) _ _)
    (LinearMap.snd (ZMod 2) _ _ ∘ₗ E.symm.toLinearMap)
    (LinearMap.fst (ZMod 2) _ _ ∘ₗ E.symm.toLinearMap) (fun x => ?_) (fun y => ?_) (fun y => ?_)
    (fun x => ?_) (fun x => ?_) (fun y => ?_) (fun t ht x => ?_) (fun t ht y => ?_)
    fun a c _ _ => commute_of_isInduced_oneXOp (hg a) (hg c)
  · simpa using hEv x 0
  · simp [hv]
  · simp [hv]
  · simp
  · simpa [Prod.mk_zero_zero] using hnew' x 0
  · obtain ⟨⟨p, q⟩, rfl⟩ := E.surjective y
    simpa [hnew'] using hEv q 0
  · simp [hold' t ht]
  · obtain ⟨⟨p, q⟩, rfl⟩ := E.surjective y
    simp [hold' t ht]

/-- **A saddle between labelled braids that joins two components keeps the state**, with one
saddle more. -/
theorem IsBraidSaddle.levelState {lab : Fin n → Fin (l + 1 + 1)} {lab' : Fin n' → Fin (l + 1)}
    {π : Fin (l + 1 + 1) → Fin (l + 1)} (h : IsBraidSaddle G lab G' lab' π)
    (hπ : Function.Surjective π) (e : G.Component ≃ Fin (l + 1 + 1))
    (he : ∀ c, e (G.comp c) = lab c) (e' : G'.Component ≃ Fin (l + 1))
    (he' : ∀ c, e' (G'.comp c) = lab' c)
    {m : Fin (l + 1 + 1) → Fin n} (hm : ∀ t, lab (m t) = t)
    {m' : Fin (l + 1) → Fin n'} (hm' : ∀ t, lab' (m' t) = t)
    {r : Fin (l + 1 + 1)} (hG : LevelState v₀ G lab m r b s) :
    LevelState v₀ G' lab' m' (π r) b (s + 1) := by
  obtain ⟨N, S, S', j, j', μ, ε, ε', hsw, hε, hε', hne, heq, hS, hS'⟩ :=
    h.exists_isOSwitch e he e' he'
  obtain ⟨mS, mS', hmS, hmS', hjoin⟩ :=
    hsw.exists_levelState_join (v₀ := v₀) (b := b) (s := s) ε hε hπ ε' hε' hne heq r
  exact (levelEquiv_of_lMoveEquiv hS' e' he' ε' hε' hm' hmS').symm.levelState ε' hε'
    (hjoin ((levelEquiv_of_lMoveEquiv hS e he ε hε hm hmS).levelState e he hG))

end Diagram

end Grid

namespace KnotFloer

/-- **The maps of a ribbon movie.**  The collapsed homologies of presentations of the two ends of a
movie without deaths and of Euler characteristic `0` are related by maps that commute with the
variable and invert each other up to a power of it, at most the number of saddle steps. -/
theorem exists_maps_of_ribbonMovie (M : Diagram.PlaneMovie)
    (hdeath : ∀ i a, ∃ b, (M.step i).Rel a b) (heuler : M.euler = 0)
    {D₀ D₁ : Diagram.PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩)
    {k₀ k₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD₀ : D₀.IsDiagramOf k₀) (hD₁ : D₁.IsDiagramOf k₁)
    {n : ℕ} {G : Grid.Diagram n} {m : Fin 1 → Fin n} (hG : G.PresentsAt m k₀.toSphere)
    {n' : ℕ} {G' : Grid.Diagram n'} {m' : Fin 1 → Fin n'}
    (hG' : G'.PresentsAt m' k₁.toSphere) :
    ∃ b ≤ Nat.card {i // (M.step i).euler = -1},
      ∃ (Φ : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m')
        (E : G'.collapsedHomology m' →ₗ[ZMod 2] G.collapsedHomology m),
        (∀ x, Φ (G.collapsedVar m x) = G'.collapsedVar m' (Φ x)) ∧
        (∀ y, E (G'.collapsedVar m' y) = G.collapsedVar m (E y)) ∧
        (∀ x, (G.collapsedVar m ^ b) (E (Φ x)) = (G.collapsedVar m ^ b) x) ∧
        ∀ y, (G'.collapsedVar m' ^ b) (Φ (E y)) = (G'.collapsedVar m' ^ b) y := by
  obtain ⟨e, he⟩ := hG.exists_labelling
  have base : ∀ (n₁ : ℕ) (G₁ : Grid.Diagram n₁) (start : Fin 1 → Fin n₁),
      G₁.PresentsAt start k₀.toSphere → ∀ e₁ : G₁.Component ≃ Fin 1,
        Grid.Diagram.LevelState (G.collapsedVar m) G₁ (fun c => e₁ (G₁.comp c)) start 0 0 0 :=
    fun n₁ G₁ start hG₁ e₁ => (Grid.Diagram.levelEquiv_of_lMoveEquiv
      (Grid.Diagram.lMoveEquiv_of_presentsAt _ G G₁ m start hG hG₁ (fun c => e (G.comp c))
        (fun c => e₁ (G₁.comp c)) (fun c => Subsingleton.elim (α := Fin 1) _ _) he
        (fun c => Subsingleton.elim (α := Fin 1) _ _) fun c => Subsingleton.elim (α := Fin 1) _ _)
      e (fun _ => rfl) e₁ (fun _ => rfl) he
      fun _ => Subsingleton.elim (α := Fin 1) _ _).levelState_base
  obtain ⟨s, hs, hQ⟩ := exists_of_ribbonMovie
    (Q := fun n l G' lab' m' r b s =>
      Grid.Diagram.LevelState (n := n) (l := l) (G.collapsedVar m) G' lab' m' r b s)
    M hdeath heuler h0 hN hD₀ hD₁ base
    (fun h e he e' he' _ hm _ hm' r b s => h.levelState e he e' he' hm hm')
    fun h hπ e he e' he' _ hm _ hm' r _ _ b s _ _ _ => h.levelState hπ e he e' he' hm hm'
  obtain ⟨e', he'⟩ := hG'.exists_labelling
  obtain ⟨f, hf⟩ := G'.exists_labelOps (lab := fun c => e' (G'.comp c)) e' (fun _ => rfl) m'
  exact ⟨s, hs, (hQ n' G' m' hG' e' f hf).exists_inverse⟩

end KnotFloer
