import Canon.CobordismSingularities.Reduction.Proofs.ShiftPath
import Canon.Lemmas.Bordism.Higher.StrStabilize

/-!
# Paths to shifts with a constant for each entry of a tuple

The entries of a tuple of disjoint bordisms can be moved along the straight paths to shifts with
different constants: on a finite-dimensional space two such paths with different constants have
no common value at a positive time, so the entries stay disjoint.

## Main definitions

* `CobordismSingularities.Looping.spreadTuple he w c p`: the entry `β` moved with constant `c β`.

## Main results

* `CobordismSingularities.Looping.eq_of_enumPath_eq`: the constant is determined at positive
  times.
* `CobordismSingularities.Looping.spreadTuple_spatial`: naturality in the parameters.
-/

open HigherBord Bundle CobordismSingularities.Reduction

noncomputable section

namespace CobordismSingularities.Looping

/-- At a non-zero time the constant of the path is determined by the value at a sequence of
finite support. -/
theorem eq_of_enumPath_eq {e : ℕ → ℕ} (he : StrictMono e) {t c c' : ℝ} (ht : t ≠ 0) {r : ℕ}
    {v v' : ℕ → ℝ} (hv : ∀ j, r ≤ j → v j = 0) (hv' : ∀ j, r ≤ j → v' j = 0)
    (h : enumPath e t c v = enumPath e t c' v') : c = c' := by
  have h0 := congrFun h (e 0)
  rw [enumPath_apply_zero he.injective, enumPath_apply_zero he.injective] at h0
  by_cases ht1 : t = 1
  · subst ht1
    linarith
  · by_contra hne
    have hd : ∀ i, v (e i) - v' (e i) ≠ 0 := by
      intro i
      induction i with
      | zero =>
        intro hz
        exact hne (mul_left_cancel₀ ht (by rw [sub_eq_zero.1 hz] at h0; linarith))
      | succ i ih =>
        intro hz
        have h1 := congrFun h (e (i + 1))
        rw [enumPath_apply_succ he.injective, enumPath_apply_succ he.injective,
          sub_eq_zero.1 hz] at h1
        exact ih (sub_eq_zero.2 (mul_left_cancel₀ ht (by linarith)))
    exact hd r (by rw [hv _ he.le_apply, hv' _ he.le_apply, sub_zero])

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {e : ℕ → ℕ} {n d m l : ℕ} {k : Fin d → ℕ}

/-- The entries moved by the paths with their constants are the entries of a tuple. -/
theorem isTuple_spread (he : StrictMono e) (w : Fin (l + 1) → ℝ) (c : Fin m → ℝ)
    (p : StableStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex F E r n d k l,
        σ.I = p.1.1 ∧ σ.graphInf = enumTriple e w (c β) '' p.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support F E (enumTriple e w (c β) '' p.1.2 β)) := by
  have hex : ∀ β, ∃ (r : ℕ) (σ : StrSimplex F E r n d k l),
      σ.I = p.1.1 ∧ σ.graphInf = enumTriple e w (c β) '' p.1.2 β := by
    intro β
    obtain ⟨p', hI, hG⟩ := exists_stableStrTuple_enumTriple he w (c β) p
    obtain ⟨r, hr⟩ := p'.2.1
    obtain ⟨σ, hσI, hσG⟩ := hr β
    exact ⟨r, σ, hσI.trans hI, hσG.trans (hG β)⟩
  choose r σ hI hG using hex
  refine ⟨⟨Finset.univ.sup r, fun β => ?_⟩, fun β β' hne => Set.disjoint_left.2 ?_⟩
  · obtain ⟨τ, hτI, hτG⟩ := StrSimplex.exists_graphInf_eq
      (Finset.le_sup (Finset.mem_univ β) : r β ≤ Finset.univ.sup r) (σ β)
    exact ⟨τ, hτI.trans (hI β), hτG.trans (hG β)⟩
  obtain ⟨⟨R, hR⟩, hdisj⟩ := p.2
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨z', hz', rfl⟩, hzz⟩
  have hbound : ∀ γ, ∀ y ∈ p.1.2 γ, ∀ j, R ≤ j → y.1.1.1 j = 0 := by
    intro γ y hy j hj
    obtain ⟨ρ, -, hρ⟩ := hR γ
    rw [← hρ] at hy
    obtain ⟨q, rfl⟩ := hy
    exact extendZero_apply_of_le q.1.1.1 hj
  have h2 : z'.1.1.2 = z.1.1.2 := (congrArg (fun y : TotalInf d l => y.2) hzz :)
  have h1 : enumPath e (ExtSimplex.stepTime w z.1.1.2.2) (c β') z'.1.1.1 =
      enumPath e (ExtSimplex.stepTime w z.1.1.2.2) (c β) z.1.1.1 := by
    have h := (congrArg (fun y : TotalInf d l => y.1) hzz :)
    simp only [enumTriple, h2] at h
    exact h
  refine Set.disjoint_left.1 (hdisj hne) ⟨z, hz, rfl⟩ ⟨z', hz', ?_⟩
  refine Prod.ext ?_ h2
  by_cases ht : ExtSimplex.stepTime w z.1.1.2.2 = 0
  · rwa [ht, enumPath_zero, enumPath_zero] at h1
  · rw [eq_of_enumPath_eq he ht (hbound β' z' hz') (hbound β z hz) h1] at h1
    exact enumPath_injective he.injective _ _ h1

/-- A tuple with the entry `β` moved along the path with constant `c β` at the time of the
weights. -/
def spreadTuple (he : StrictMono e) (w : Fin (l + 1) → ℝ) (c : Fin m → ℝ)
    (p : StableStrTuple F E n d m k l) : StableStrTuple F E n d m k l :=
  ⟨(p.1.1, fun β => enumTriple e w (c β) '' p.1.2 β), isTuple_spread he w c p⟩

/-- Moving commutes with the maps of the parameters. -/
theorem spreadTuple_spatial (he : StrictMono e) {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (w : Fin (l + 1) → ℝ) (c : Fin m → ℝ) (p : StableStrTuple F E n d m k l) :
    (spreadTuple he w c p).spatial f = spreadTuple he (w ∘ f) c (p.spatial f) :=
  Subtype.ext (Prod.ext rfl (funext fun β => preimage_map_enumTriple f w (c β) _))

/-- At the weights zero nothing moves. -/
theorem spreadTuple_zero (he : StrictMono e) (c : Fin m → ℝ)
    (p : StableStrTuple F E n d m k l) : spreadTuple he (fun _ => 0) c p = p :=
  Subtype.ext (Prod.ext rfl (funext fun β =>
    (Set.image_congr fun z _ => enumTriple_zero (c β) z).trans (Set.image_id' _)))

end CobordismSingularities.Looping
