import Canon.CobordismLurie.TopologicalEquivariant
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.HigherCat.ExtendedSingular

/-!
# Continuous equivariant maps form a Kan complex

A horn of families of equivariant maps is filled by composing with a retraction of the extended
simplex onto the extended horn, which does not touch the point of the source.

## Main results

* `CobordismLurie.TopEq.kanComplex_topEquivariantHom`
-/

universe u

open CategoryTheory Simplicial HigherCat

open HigherBord (ExtSimplex)

noncomputable section

namespace CobordismLurie.TopEq

variable {P Y : Type u} [TopologicalSpace P] [TopologicalSpace Y]

/-- Compatible maps on all faces but one of a product with an extended simplex extend to it, and
every value of the extension is a value of one of them at the same point. -/
theorem exists_horn_filler_param {l : ℕ} (i : Fin (l + 2))
    (σ : ∀ j : Fin (l + 2), j ≠ i → C(P × ExtSimplex l, Y))
    (hσ : ∀ (j k : Fin (l + 2)) (hj : j ≠ i) (hk : k ≠ i) (p : P) (y : ExtSimplex (l + 1)),
      y.1 j = 0 → y.1 k = 0 →
      σ j hj (p, ExtSimplex.faceProj j y) = σ k hk (p, ExtSimplex.faceProj k y)) :
    ∃ τ : C(P × ExtSimplex (l + 1), Y),
      (∀ (j : Fin (l + 2)) (hj : j ≠ i) (p : P) (z : ExtSimplex l),
        τ (p, ExtSimplex.map j.succAbove z) = σ j hj (p, z)) ∧
      ∀ x : ExtSimplex (l + 1), ∃ (j : Fin (l + 2)) (hj : j ≠ i) (z : ExtSimplex l),
        ∀ p, τ (p, x) = σ j hj (p, z) := by
  classical
  let K : ExtSimplex (l + 1) → Fin (l + 1) := fun x =>
    Classical.choose (ExtSimplex.exists_hornRetract_eq_zero i x)
  have hK : ∀ x, (ExtSimplex.hornRetract i x).1 (i.succAbove (K x)) = 0 := fun x =>
    Classical.choose_spec (ExtSimplex.exists_hornRetract_eq_zero i x)
  let g : P × ExtSimplex (l + 1) → Y := fun x =>
    σ (i.succAbove (K x.2)) (Fin.succAbove_ne i _)
      (x.1, ExtSimplex.faceProj (i.succAbove (K x.2)) (ExtSimplex.hornRetract i x.2))
  have hg : ∀ (j : Fin (l + 2)) (hj : j ≠ i) (x : P × ExtSimplex (l + 1)),
      (ExtSimplex.hornRetract i x.2).1 j = 0 →
      g x = σ j hj (x.1, ExtSimplex.faceProj j (ExtSimplex.hornRetract i x.2)) :=
    fun j hj x hx => hσ _ _ _ hj _ _ (hK x.2) hx
  have hr : Continuous fun x : P × ExtSimplex (l + 1) => ExtSimplex.hornRetract i x.2 :=
    (ExtSimplex.continuous_hornRetract i).comp continuous_snd
  have hcont : Continuous g := by
    refine LocallyFinite.continuous (f := fun j : {j : Fin (l + 2) // j ≠ i} =>
      {x | (ExtSimplex.hornRetract i (Prod.snd (α := P) x)).1 j.1 = 0})
      (locallyFinite_of_finite _) ?_ ?_ ?_
    · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
      exact ⟨⟨i.succAbove (K x.2), Fin.succAbove_ne i _⟩, hK x.2⟩
    · intro j
      exact isClosed_eq ((continuous_apply j.1).comp (continuous_subtype_val.comp hr))
        continuous_const
    · intro j
      have hc : Continuous fun x : P × ExtSimplex (l + 1) =>
          σ j.1 j.2 (x.1, ExtSimplex.faceProj j.1 (ExtSimplex.hornRetract i x.2)) :=
        (σ j.1 j.2).continuous.comp
          (continuous_fst.prodMk ((ExtSimplex.continuous_faceProj j.1).comp hr))
      exact hc.continuousOn.congr fun x hx => hg j.1 j.2 x hx
  refine ⟨⟨g, hcont⟩, fun j hj p z => ?_, fun x =>
    ⟨_, Fin.succAbove_ne i (K x),
      ExtSimplex.faceProj (i.succAbove (K x)) (ExtSimplex.hornRetract i x), fun p => rfl⟩⟩
  have h0 := ExtSimplex.map_succAbove_val_self j z
  have he : ExtSimplex.hornRetract i (ExtSimplex.map j.succAbove z) =
      ExtSimplex.map j.succAbove z := ExtSimplex.hornRetract_eq_self hj h0
  have := hg j hj (p, ExtSimplex.map j.succAbove z) (by rw [he]; exact h0)
  rw [he, ExtSimplex.faceProj_map] at this
  exact this

variable {G : Type u} [SMul G P] [SMul G Y]

/-- The continuous equivariant maps form a Kan complex. -/
theorem kanComplex_topEquivariantHom : SSet.KanComplex (topEquivariantHom G P Y) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let a : ∀ j : Fin (n + 2), j ≠ i → (topEquivariantHom G P Y) _⦋n⦌ :=
    fun j hj => SSet.yonedaEquiv (f j hj)
  have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i) (p : P) (y : ExtSimplex (n + 1)),
      j < k → y.1 j = 0 → y.1 k = 0 →
      (a j hj).1 (p, ExtSimplex.faceProj j y) = (a k hk).1 (p, ExtSimplex.faceProj k y) := by
    intro j k hj hk p y hjk hyj hyk
    obtain _ | n := n
    · exfalso
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    · have hc := congrArg SSet.yonedaEquiv (hf j k hj hk hjk)
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at hc
      have hu := ExtSimplex.map_faceProj j y hyj
      have hu0 : (ExtSimplex.faceProj j y).1 (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
        have := ExtSimplex.map_succAbove_val_succAbove j (ExtSimplex.faceProj j y)
          (k.pred (Fin.ne_zero_of_lt hjk))
        rw [hu, Fin.succAbove_pred_of_lt j k hjk] at this
        rw [← this, hyk]
      have hw := ExtSimplex.map_faceProj _ _ hu0
      set w := ExtSimplex.faceProj (k.pred (Fin.ne_zero_of_lt hjk)) (ExtSimplex.faceProj j y)
      have hk' : ExtSimplex.faceProj k y =
          ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w := by
        rw [← ExtSimplex.faceProj_map k
          (ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w),
          map_succAbove_map_succAbove j k hjk w, hw, hu]
      rw [hk', ← hw]
      exact congrArg (fun τ : (topEquivariantHom G P Y) _⦋n⦌ => τ.1 (p, w)) hc
  obtain ⟨τ, hτ, hτ'⟩ := exists_horn_filler_param i (fun j hj => (a j hj).1)
    fun j k hj hk p y hyj hyk => by
      rcases lt_trichotomy j k with h | rfl | h
      · exact key j k hj hk p y h hyj hyk
      · rfl
      · exact (key k j hk hj p y h hyk hyj).symm
  let t : (topEquivariantHom G P Y) _⦋n + 1⦌ := ⟨τ, fun g p x => by
    obtain ⟨j, hj, z, hz⟩ := hτ' x
    rw [hz, hz]
    exact (a j hj).2 g p z⟩
  refine ⟨SSet.yonedaEquiv.symm t, fun j hj => ?_⟩
  refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm t j).trans ?_
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (ContinuousMap.ext fun x => hτ j hj x.1 x.2)

end CobordismLurie.TopEq
