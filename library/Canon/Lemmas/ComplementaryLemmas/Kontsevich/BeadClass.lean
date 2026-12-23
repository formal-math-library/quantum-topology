import Canon.Lemmas.Jacobi.FullOpenSpace
import Canon.Lemmas.FurtherTheorems.LoopExpansion.ClosedMoves
import Canon.Lemmas.FurtherTheorems.LoopExpansion.CommonFactor
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Marked

/-!
# Marked graphs in the space of all open Jacobi diagrams

A graph with a power series on each half-edge stands for a series of open Jacobi diagrams: a power
series on the half-edge `h` counts the legs that are attached from `h`. The terms of this series are
classes in the space of all open diagrams, in which a component need not have a leg. They are
antisymmetric, satisfy the relation IHX at an edge without a mark, and do not change when the marks
at a vertex are multiplied by a common exponential.

## Main definitions

* `ComplementaryLemmas.HairMap.beadClass`: the class of a graph with given numbers of legs.
* `ComplementaryLemmas.HairMap.beadValue`: the terms of the series of a marked graph.
-/

noncomputable section

namespace ComplementaryLemmas.HairMap

open Jacobi Jacobi.Diagram SkeinStructure.LoopExpansion SkeinStructure.LoopExpansion.Beads
  FurtherTheorems.LoopExpansion

variable (k : Type*) [CommRing k] {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
  [DecidableEq L]

/-- The class of the graph `G` with `n h` legs attached from each half-edge `h`. -/
def beadClass (G : Diagram V L) (n : HalfEdge V L → ℕ) : FullOpenSpace k :=
  FullOpenSpace.cls k (attachGraph G n)

/-- The term with `d` new legs of the series that the graph `G` with the marks `f` stands for. -/
def beadValue (G : Diagram V L) (f : HalfEdge V L → PowerSeries k) (d : ℕ) : FullOpenSpace k :=
  ∑ n ∈ (Fintype.piFinset fun _ : HalfEdge V L => Finset.range (d + 1)) with ∑ h, n h = d,
    (∏ h, PowerSeries.coeff (n h) (f h)) • beadClass k G n

variable {k}

/-- The new vertices can be told apart. -/
local instance decidableEqBead (n : HalfEdge V L → ℕ) : DecidableEq (Bead n) := inferInstance

section Flip

variable (G : Diagram V L)

/-- Permuting the half-edges at the vertices multiplies the class by the signs. -/
theorem cls_conj_slotsPerm {W M : Type} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M]
    (H : Diagram W M) (σ : W → Equiv.Perm (Fin 3)) :
    FullOpenSpace.cls k (H.conj (slotsPerm M σ)) =
      ((∏ w, Equiv.Perm.sign (σ w) : ℤˣ) : ℤ) • FullOpenSpace.cls k H := by
  rw [← FullOpenSpace.ofSpace_cls, Diagram.cls_conj_slotsPerm, map_zsmul,
    FullOpenSpace.ofSpace_cls]

/-- Legs attached from the other half of an edge count with a sign each. -/
theorem beadClass_mergeCount (n : HalfEdge V L → ℕ) (h₀ : HalfEdge V L) :
    beadClass k G (mergeCount G n h₀) = (-1 : k) ^ n (G.pair h₀) • beadClass k G n := by
  have hsign : ((∏ v, Equiv.Perm.sign (mergeTurn (G := G) n h₀ v) : ℤˣ) : ℤ) =
      (-1) ^ n (G.pair h₀) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sigma]
    have : ∀ x, ∏ i : Fin (n x), Equiv.Perm.sign (mergeTurn (G := G) n h₀ (Sum.inr ⟨x, i⟩)) =
        if x = G.pair h₀ then (-1 : ℤˣ) ^ n x else 1 := fun x => by
      by_cases hx : x = G.pair h₀ <;> simp [mergeTurn, hx]
    rw [Finset.prod_congr rfl fun x _ => this x, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
    simp [mergeTurn]
  rw [beadClass, attachGraph_mergeCount, mergeHalf, ← map_map, FullOpenSpace.cls_map,
    cls_conj_slotsPerm, hsign, ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one,
    beadClass]

/-- The mark of one half of an edge may be moved to the other half. -/
theorem beadValue_mergeMark (f : HalfEdge V L → PowerSeries k) (h₀ : HalfEdge V L) (d : ℕ) :
    beadValue k G (mergeMark G f h₀) d = beadValue k G f d :=
  sum_mergeMark (beadClass k G) h₀ (fun n => beadClass_mergeCount G n h₀) f d

/-- The marks of both halves of every edge may be gathered on one half. -/
theorem beadValue_gather {c : HalfEdge V L → Prop} [DecidablePred c] (hc : OneHalf G c)
    (f : HalfEdge V L → PowerSeries k) (d : ℕ) :
    beadValue k G (fun h => if c h then f h * PowerSeries.rescale (-1) (f (G.pair h)) else 1) d =
      beadValue k G f d := by
  let F : Finset (HalfEdge V L) → HalfEdge V L → PowerSeries k := fun s h =>
    if h ∈ s then f h * PowerSeries.rescale (-1) (f (G.pair h))
    else if G.pair h ∈ s then 1 else f h
  have key : ∀ s : Finset (HalfEdge V L), (∀ h ∈ s, c h) →
      beadValue k G (F s) d = beadValue k G f d := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun _ => congrArg (fun f => beadValue k G f d) (funext fun h => by simp [F])
    | insert a s ha ih =>
      intro hs
      have hca : c a := hs a (Finset.mem_insert_self a s)
      have hpa : G.pair a ∉ s := fun h => (hc a).1 (hs _ (Finset.mem_insert_of_mem h)) hca
      rw [← ih fun h hh => hs h (Finset.mem_insert_of_mem hh), ← beadValue_mergeMark G (F s) a]
      obtain ⟨h0, h1, h2⟩ := mergeMark_values a G (F s)
      refine congrArg (fun f => beadValue k G f d) (funext fun h => ?_)
      by_cases e0 : h = a
      · subst e0
        rw [h0]
        simp [F, ha, hpa]
      by_cases e1 : h = G.pair a
      · subst e1
        rw [h1]
        simp [F, hpa, G.pair_ne]
      · have e2 : G.pair h ≠ a := fun e => e1 (by rw [← e, G.pair_pair])
        rw [h2 h e0 e1]
        simp [F, e0, e2]
  rw [← key (Finset.univ.filter c) fun h hh => (Finset.mem_filter.1 hh).2]
  refine congrArg (fun f => beadValue k G f d) (funext fun h => ?_)
  by_cases hh : c h
  · simp [F, hh]
  · simp [F, hh, (hc h).2 hh]

end Flip

section Exponential

variable (G : Diagram V L)

/-- A graph with one leg more, in terms of the graph with a detached vertex. -/
theorem beadClass_incr (n : HalfEdge V L → ℕ) (h₀ h₁ : HalfEdge V L) :
    beadClass k G (incr n h₀) = FullOpenSpace.cls k ((detach G n h₁).conj
      (Equiv.swap (keepHalf n (oldHalf n h₀)) (Sum.inl (Sum.inr none, 1)))) := by
  rw [detach_eq G n h₁ h₀, detach, conj_swap_conj_swap, beadClass,
    ← FullOpenSpace.cls_map _ ((Equiv.refl V).sumCongr (shiftEquiv n h₀))
      ((Equiv.refl L).sumCongr (shiftEquiv n h₀)), map_map, Equiv.symm_trans_self, map_refl]

/-- **The Kirchhoff law**: one leg more, on the three half-edges at a vertex in turn. -/
theorem sum_beadClass_incr (n : HalfEdge V L → ℕ) (v : V) :
    ∑ j, beadClass k G (incr n (Sum.inl (v, j))) = 0 := by
  set D := detach G n (Sum.inl (v, 0))
  have hloop : D.pair (Sum.inl (Sum.inr none, 1)) = Sum.inl (Sum.inr none, 2) := by
    rw [← (detach_new G n (Sum.inl (v, 0))).1, pair_pair]
  have hD : D.conj (Equiv.swap (Sum.inl (Sum.inr none, 1)) (Sum.inl (Sum.inr none, 2))) = D := by
    have h := D.conj_swap_self_pair (Sum.inl (Sum.inr none, 1))
    rwa [hloop] at h
  have key : ∀ j : Fin 3, beadClass k G (incr n (Sum.inl (v, j))) =
      -FullOpenSpace.ofSpace k _ ((D.conj (Equiv.swap (Sum.inl (Sum.inl v, j))
        (Sum.inl (Sum.inr none, 2)))).cls k) := fun j => by
    rw [beadClass_incr G n _ (Sum.inl (v, 0)), FullOpenSpace.ofSpace_cls,
      ← FullOpenSpace.cls_swap_slots _ (Sum.inr none) (show (1 : Fin 3) ≠ 2 by decide),
      ← Diagram.conj_mul, Equiv.mul_swap_eq_swap_mul,
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), Equiv.swap_apply_right, Diagram.conj_mul,
      hD]
    rfl
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_neg_distrib, ← map_sum,
    kirchhoff_vertex D hloop (by simp), map_zero, neg_zero]

/-- **The marks at a vertex may be multiplied by a common exponential.** -/
theorem beadValue_mul_exp [Algebra ℚ k] (v : V) (f : HalfEdge V L → PowerSeries k) (d : ℕ) :
    beadValue k G (fun h => if h ∈ Finset.univ.image fun j => Sum.inl (v, j) then
      PowerSeries.exp k * f h else f h) d = beadValue k G f d := by
  refine sum_mul_exp (beadClass k G) _ (fun n => ?_) f d
  rw [Finset.sum_image fun i _ j _ h => by simpa using h, ← sum_beadClass_incr G n v]
  refine Finset.sum_congr rfl fun j _ => congrArg _ (funext fun h => ?_)
  simp [incr, Pi.single_apply]

end Exponential

section Exchange

variable (G : Diagram V L)

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- When the half-edges exchange their partners together with their legs, the old half-edges do so
in the graph with the legs. -/
theorem attachGraph_conj (σ : Equiv.Perm (HalfEdge V L)) (m : HalfEdge V L → ℕ)
    (τ : Equiv.Perm (BeadedHalfEdge fun h => m (σ h)))
    (h₀ : ∀ h, τ (oldHalf _ h) = oldHalf _ (σ h))
    (h₁ : ∀ b j, τ (Sum.inl (Sum.inr b, j)) = Sum.inl (Sum.inr b, j))
    (h₂ : ∀ b, τ (Sum.inr (Sum.inr b)) = Sum.inr (Sum.inr b)) :
    attachGraph (G.conj σ) m = ((attachGraph G fun h => m (σ h)).conj τ).map
      (isoEquiv ((Equiv.refl V).sumCongr (Equiv.sigmaCongrLeft (β := fun h => Fin (m h)) σ))
        ((Equiv.refl L).sumCongr (Equiv.sigmaCongrLeft (β := fun h => Fin (m h)) σ))) := by
  set Θ := isoEquiv ((Equiv.refl V).sumCongr (Equiv.sigmaCongrLeft (β := fun h => Fin (m h)) σ))
    ((Equiv.refl L).sumCongr (Equiv.sigmaCongrLeft (β := fun h => Fin (m h)) σ)) with hΘ
  have hold : ∀ h, Θ (oldHalf _ h) = oldHalf m h := by rintro (⟨v, j⟩ | l) <;> rfl
  have key : ∀ x : BeadedHalfEdge fun h => m (σ h), Θ (τ x) = embedHalf σ m x := by
    rintro (⟨v | ⟨h, i⟩, j⟩ | l | ⟨h, i⟩)
    · exact (congrArg Θ (h₀ (Sum.inl (v, j)))).trans (hold _)
    · rw [h₁]
      rfl
    · exact (congrArg Θ (h₀ (Sum.inr l))).trans (hold _)
    · rw [h₂]
      rfl
  refine Diagram.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (τ.trans Θ).surjective y
  rw [Equiv.trans_apply, map_pair_apply, map_pair_apply, attachGraph_pair, attachGraph_pair, key,
    key]
  exact (attachFun_natural σ m (fun h => map_pair_apply _ _ h) x).symm

omit [DecidableEq V] [DecidableEq L] in
/-- The class of a graph with legs when the half-edges exchange their partners. -/
theorem beadClass_conj (σ : Equiv.Perm (HalfEdge V L)) (n : HalfEdge V L → ℕ)
    (τ : Equiv.Perm (BeadedHalfEdge n)) (h₀ : ∀ h, τ (oldHalf n h) = oldHalf n (σ h))
    (h₁ : ∀ b j, τ (Sum.inl (Sum.inr b, j)) = Sum.inl (Sum.inr b, j))
    (h₂ : ∀ b, τ (Sum.inr (Sum.inr b)) = Sum.inr (Sum.inr b)) :
    beadClass k (G.conj σ) (fun h => n (σ.symm h)) =
      FullOpenSpace.cls k ((attachGraph G n).conj τ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = fun h => m (σ h) :=
    ⟨fun h => n (σ.symm h), funext fun h => congrArg n (σ.symm_apply_apply h).symm⟩
  simp only [Equiv.apply_symm_apply]
  rw [beadClass, attachGraph_conj G σ m τ h₀ h₁ h₂, FullOpenSpace.cls_map]

/-- The value of a graph with permuted marks, as a sum over the numbers of legs in the old order. -/
theorem beadValue_comp (G' : Diagram V L) (σ : Equiv.Perm (HalfEdge V L))
    (f : HalfEdge V L → PowerSeries k) (d : ℕ) :
    beadValue k G' (fun h => f (σ.symm h)) d =
      ∑ n ∈ (Fintype.piFinset fun _ : HalfEdge V L => Finset.range (d + 1)) with ∑ h, n h = d,
        (∏ h, PowerSeries.coeff (n h) (f h)) • beadClass k G' fun h => n (σ.symm h) := by
  refine Finset.sum_equiv (σ.symm.arrowCongr (Equiv.refl ℕ)) (fun n => ?_) fun n _ => ?_
  · simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact and_congr ⟨fun h x => h (σ x), fun h x => by simpa using h (σ.symm x)⟩
      (iff_of_eq (congrArg (· = d) (Equiv.sum_comp σ n).symm))
  · simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq, Function.comp_apply,
      Equiv.symm_apply_apply]
    exact congrArg₂ (· • ·) (Fintype.prod_equiv σ.symm _ _ fun h => by simp)
      (congrArg _ (funext fun h => by simp))

/-- **Antisymmetry.** Permuting the half-edges at every vertex multiplies the value of a marked
graph by the signs. -/
theorem beadValue_conj_slotsPerm (ρ : V → Equiv.Perm (Fin 3)) (f : HalfEdge V L → PowerSeries k)
    (d : ℕ) :
    beadValue k (G.conj (slotsPerm L ρ)) (fun h => f ((slotsPerm L ρ).symm h)) d =
      ((∏ v, Equiv.Perm.sign (ρ v) : ℤˣ) : ℤ) • beadValue k G f d := by
  rw [beadValue_comp, beadValue, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [beadClass_conj G (slotsPerm L ρ) n (slotsPerm (L ⊕ Bead n) (Sum.elim ρ fun _ => 1))
    (by rintro (⟨v, j⟩ | l) <;> rfl) (fun _ _ => rfl) (fun _ => rfl), cls_conj_slotsPerm,
    Fintype.prod_sum_type, smul_comm, beadClass]
  simp

/-- The exchange of the relation IHX in its cyclic form, for the half-edges at two vertices. -/
abbrev cyclePerm {W M : Type} [DecidableEq W] [DecidableEq M] (v w : W) :
    Equiv.Perm (HalfEdge W M) :=
  Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) * Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))

/-- The other half-edges stay where they are. -/
theorem cyclePerm_of_ne {W M : Type} [DecidableEq W] [DecidableEq M] {v w : W} {x : HalfEdge W M}
    (h₁ : x ≠ Sum.inl (v, 1)) (h₂ : x ≠ Sum.inl (v, 2)) (h₃ : x ≠ Sum.inl (w, 1)) :
    cyclePerm v w x = x := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h₂ h₃, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- **The relation IHX in its cyclic form**, for graphs. -/
theorem cls_add_cyclePerm {W M : Type} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M]
    (H : Diagram W M) {v w : W} (hvw : v ≠ w) (h : H.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    FullOpenSpace.cls k H + FullOpenSpace.cls k (H.conj (cyclePerm v w)) +
      FullOpenSpace.cls k (H.conj (cyclePerm v w * cyclePerm v w)) = 0 := by
  obtain ⟨φ, hφ, -⟩ := exists_swapHom _ (injective_six (L := M) hvw)
  have hs : H.conj (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (w, 0))) = H := by
    have h' := H.conj_swap_self_pair (Sum.inl (v, 0))
    rwa [h] at h'
  have e : cyclePerm (M := M) v w * cyclePerm v w =
      Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) * (vertexEquiv M (Equiv.swap v w) *
        (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) *
          Equiv.swap (Sum.inl (v, 0)) (Sum.inl (w, 0)))) := by
    rw [vertexEquiv_swap]
    have := congrArg φ (show Equiv.swap (1 : Fin 6) 2 * Equiv.swap 2 4 *
        (Equiv.swap 1 2 * Equiv.swap 2 4) = Equiv.swap 1 2 * ((Equiv.swap 0 3 * Equiv.swap 1 4 *
          Equiv.swap 2 5) * (Equiv.swap 2 5 * Equiv.swap 0 3)) by decide)
    simpa [hφ] using this
  have hv : ∀ D : Diagram W M, FullOpenSpace.cls k (D.conj (vertexEquiv M (Equiv.swap v w))) =
      FullOpenSpace.cls k D := fun D => FullOpenSpace.cls_map D (Equiv.swap v w) (Equiv.refl M)
  have h₁ : FullOpenSpace.cls k (H.conj (cyclePerm v w)) =
      -FullOpenSpace.cls k (H.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) := by
    rw [Diagram.conj_mul, FullOpenSpace.cls_swap_slots _ _ (by decide)]
  have h₂ : FullOpenSpace.cls k (H.conj (cyclePerm v w * cyclePerm v w)) =
      -FullOpenSpace.cls k (H.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
    rw [e, Diagram.conj_mul, FullOpenSpace.cls_swap_slots _ _ (by decide), Diagram.conj_mul, hv,
      Diagram.conj_mul, hs]
  rw [h₁, h₂, FullOpenSpace.cls_ihx H hvw h]
  abel

/-- **The relation IHX** for the values of a marked graph, at an edge without marks. -/
theorem beadValue_ihx {v w : V} (hvw : v ≠ w) (hG : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    {f : HalfEdge V L → PowerSeries k} (hv : f (Sum.inl (v, 0)) = 1) (hw : f (Sum.inl (w, 0)) = 1)
    (d : ℕ) :
    beadValue k G f d +
        beadValue k (G.conj (cyclePerm v w)) (fun h => f ((cyclePerm v w).symm h)) d +
      beadValue k (G.conj (cyclePerm v w * cyclePerm v w))
        (fun h => f ((cyclePerm v w * cyclePerm v w).symm h)) d = 0 := by
  rw [beadValue_comp, beadValue_comp, beadValue, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [← smul_add, ← smul_add]
  by_cases hn : n (Sum.inl (v, 0)) = 0 ∧ n (Sum.inl (w, 0)) = 0
  · have hpair : (attachGraph G n).pair (Sum.inl (Sum.inl v, 0)) = Sum.inl (Sum.inl w, 0) := by
      rw [attachGraph_pair]
      change enter G n (Sum.inl (v, 0)) = _
      rw [enter, dif_neg (by omega), dif_neg (by rw [hG]; omega), hG]
      rfl
    have hc : ∀ h, cyclePerm (M := L ⊕ Bead n) (Sum.inl v) (Sum.inl w) (oldHalf n h) =
        oldHalf n (cyclePerm v w h) := fun h => by
      have h₁ := (oldHalf_injective n).swap_apply (Sum.inl (v, 2)) (Sum.inl (w, 1)) h
      exact (congrArg _ h₁).trans
        ((oldHalf_injective n).swap_apply (Sum.inl (v, 1)) (Sum.inl (v, 2)) _)
    have hb₁ : ∀ (b : Bead n) j, cyclePerm (M := L ⊕ Bead n) (Sum.inl v) (Sum.inl w)
        (Sum.inl (Sum.inr b, j)) = Sum.inl (Sum.inr b, j) := fun b j =>
      cyclePerm_of_ne (by simp) (by simp) (by simp)
    have hb₂ : ∀ b : Bead n, cyclePerm (W := V ⊕ Bead n) (M := L ⊕ Bead n) (Sum.inl v) (Sum.inl w)
        (Sum.inr (Sum.inr b)) = Sum.inr (Sum.inr b) := fun b =>
      cyclePerm_of_ne (by simp) (by simp) (by simp)
    rw [beadClass_conj G (cyclePerm v w) n (cyclePerm (Sum.inl v) (Sum.inl w)) hc hb₁ hb₂,
      beadClass_conj G (cyclePerm v w * cyclePerm v w) n
        (cyclePerm (Sum.inl v) (Sum.inl w) * cyclePerm (Sum.inl v) (Sum.inl w))
        (fun h => by rw [Equiv.Perm.mul_apply, hc, hc]; rfl)
        (fun b j => by rw [Equiv.Perm.mul_apply, hb₁, hb₁])
        (fun b => by rw [Equiv.Perm.mul_apply, hb₂, hb₂]), beadClass,
      cls_add_cyclePerm _ (fun h => hvw (Sum.inl_injective h)) hpair, smul_zero]
  · obtain ⟨h, hh, hf⟩ : ∃ h, n h ≠ 0 ∧ f h = 1 :=
      (not_and_or.1 hn).elim (fun h => ⟨_, h, hv⟩) fun h => ⟨_, h, hw⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ h) (by rw [hf, PowerSeries.coeff_one, if_neg hh]),
      zero_smul]

end Exchange

section Linear

variable (G : Diagram V L) (f : HalfEdge V L → PowerSeries k) (h : HalfEdge V L)

/-- The value is additive in each mark. -/
theorem beadValue_update_add (s t : PowerSeries k) (d : ℕ) :
    beadValue k G (Function.update f h (s + t)) d =
      beadValue k G (Function.update f h s) d + beadValue k G (Function.update f h t) d := by
  simp only [beadValue, prod_coeff_update, map_add, add_mul, add_smul, Finset.sum_add_distrib]

/-- A scalar in one mark multiplies the value. -/
theorem beadValue_update_smul (c : k) (s : PowerSeries k) (d : ℕ) :
    beadValue k G (Function.update f h (c • s)) d =
      c • beadValue k G (Function.update f h s) d := by
  simp only [beadValue, prod_coeff_update, map_smul, smul_eq_mul, mul_assoc, Finset.smul_sum,
    smul_smul]

end Linear

end ComplementaryLemmas.HairMap
