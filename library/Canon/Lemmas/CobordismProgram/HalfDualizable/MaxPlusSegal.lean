import Canon.Lemmas.CobordismProgram.HalfDualizable.MaxPlus
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Function.Basic

/-!
# The Segal condition for tuples of finite sets

A tuple of finite sets of naturals is determined up to isomorphism by its sets, a morphism by
its values at the colours, and the order is that of the values.  So the functor from `m`-tuples to
`m` single sets is an equivalence and reflects the order.

## Main definitions and results

* `CobordismProgram.HalfDualizableTarget.Colouring.relabelIso`: renaming the elements.
* `CobordismProgram.HalfDualizableTarget.Colouring.isEquivalence_segalFunctor`
* `CobordismProgram.HalfDualizableTarget.Colouring.le_iff_forall_segal_le`
-/

open CategoryTheory Finset HigherCat

namespace CobordismProgram.HalfDualizableTarget.Colouring

variable {m : ℕ} {c d : Colouring m}

section Relabel

variable {σ : ℕ → ℕ} (hσ : Function.Injective σ) (hc : ∀ i, c.colour (σ i) = d.colour i)
  (hr : ∀ i, c.colour i ≠ 0 → i ∈ Set.range σ)

include hσ hc hr

/-- Renaming the elements keeps the distances. -/
theorem dist_comp (j : Fin (m + 1)) (a b : ℕ → Fin 3) :
    d.dist j (a ∘ σ) (b ∘ σ) = c.dist j a b := by
  refine sum_bij (fun i _ => σ i) (fun i hi => mem_support.2 ?_) (fun _ _ _ _ h => hσ h)
    (fun i hi => ?_) fun i _ => ?_
  · rw [hc]
    exact mem_support.1 hi
  · obtain ⟨k, rfl⟩ := hr i (mem_support.1 hi)
    exact ⟨k, mem_support.2 (hc k ▸ mem_support.1 hi), rfl⟩
  · simp only [hc, Function.comp_apply]

/-- The bimodules of a renaming and of the renaming backwards are inverse. -/
noncomputable def relabelIso : c ≅ d where
  hom :=
    { val := fun j a b => -d.dist j (a ∘ σ) b
      val_zero := by simp
      le_add_dist := fun j a a' b b' => by
        have := dist_triangle (c := d) j (a' ∘ σ) (a ∘ σ) b'
        have := dist_triangle (c := d) j (a ∘ σ) b b'
        have := (dist_comp hσ hc hr j a' a).trans (dist_comm j a' a)
        omega }
  inv :=
    { val := fun j b a => -d.dist j b (a ∘ σ)
      val_zero := by simp
      le_add_dist := fun j b b' a a' => by
        have := dist_triangle (c := d) j b (a ∘ σ) (a' ∘ σ)
        have := dist_triangle (c := d) j b' b (a' ∘ σ)
        have := dist_comp hσ hc hr j a a'
        have := dist_comm (c := d) j b b'
        omega }
  hom_inv_id := Hom.ext <| funext fun j => funext fun a => funext fun a' => by
    refine le_antisymm (compVal_le fun b => ?_) (le_trans ?_ (le_compVal _ _ j a (a ∘ σ) a'))
    · have := dist_triangle (c := d) j (a ∘ σ) b (a' ∘ σ)
      have := dist_comp hσ hc hr j a a'
      simp only [id_val]
      omega
    · simp [id_val, dist_comp hσ hc hr]
  inv_hom_id := Hom.ext <| funext fun j => funext fun b => funext fun b' => by
    refine le_antisymm (compVal_le fun a => ?_)
      (le_trans ?_ (le_compVal _ _ j b (Function.extend σ b fun _ => 0) b'))
    · have := dist_triangle (c := d) j b (a ∘ σ) b'
      simp only [id_val]
      omega
    · have e : (Function.extend σ b fun _ => 0) ∘ σ = b := funext fun i => hσ.extend_apply _ _ _
      simp [id_val, e]

end Relabel

/-- A bimodule of single sets is determined by its values at the colour `1`. -/
theorem Hom.ext_one {c d : Colouring 1} {f g : c ⟶ d}
    (h : ∀ a b, f.val 1 a b = g.val 1 a b) : f = g :=
  Hom.ext <| funext <| Fin.forall_fin_two.2
    ⟨funext fun a => funext fun b => (Hom.val_zero f a b).trans (Hom.val_zero g a b).symm,
      funext fun a => funext (h a)⟩

/-- The `m` sets of a tuple. -/
noncomputable abbrev segalFunctor (m : ℕ) : Colouring m ⥤ (Fin m → Colouring 1) :=
  Functor.pi' fun β => (pushFunctor (n := 1) (SegalGamma.segalMorphism m β).hom.toFun
    (SegalGamma.segalMorphism m β).hom.map_point).functor

/-- The only colour sent to `1` by a Segal morphism. -/
theorem filter_segalMorphism (β : Fin m) :
    univ.filter (fun j => (SegalGamma.segalMorphism m β).hom.toFun j = 1) = {β.succ} := by
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  change (if j.val = β.succ.val then (1 : Fin 2) else 0) = 1 ↔ _
  split_ifs with h
  · simp [Fin.ext (h : j.val = β.succ.val)]
  · simpa using fun e : j = β.succ => h (congrArg Fin.val e)

/-- The values of the `β`-th set of a bimodule. -/
theorem segalFunctor_map_val (f : c ⟶ d) (β : Fin m) (a b : ℕ → Fin 3) :
    ((segalFunctor m).map f β).val 1 a b = f.val β.succ a b := by
  change (pushHom _ (SegalGamma.segalMorphism m β).hom.map_point f).val 1 a b = _
  rw [pushHom_val _ _ _ (show (1 : Fin 2) ≠ 0 by decide), filter_segalMorphism, sum_singleton]

/-- The distances in the `β`-th set. -/
theorem dist_segalFunctor_obj (c : Colouring m) (β : Fin m) (a b : ℕ → Fin 3) :
    ((segalFunctor m).obj c β).dist 1 a b = c.dist β.succ a b := by
  change (c.push _ (SegalGamma.segalMorphism m β).hom.map_point).dist 1 a b = _
  rw [dist_push _ _ _ (show (1 : Fin 2) ≠ 0 by decide), filter_segalMorphism, sum_singleton]

/-- The order is that of the sets. -/
theorem le_iff_forall_segal_le (f g : c ⟶ d) :
    Hom.val f ≤ g.val ↔
      ∀ β, Hom.val ((segalFunctor m).map f β) ≤ ((segalFunctor m).map g β).val := by
  refine ⟨fun h β => (pushFunctor (n := 1) _ (SegalGamma.segalMorphism m β).hom.map_point).map_le h,
    fun h => ?_⟩
  intro j
  refine Fin.cases (fun a b => by simp [Hom.val_zero]) (fun β a b => ?_) j
  have := h β 1 a b
  rwa [segalFunctor_map_val, segalFunctor_map_val] at this

/-- **The Segal condition.** -/
theorem isEquivalence_segalFunctor (m : ℕ) : (segalFunctor m).IsEquivalence where
  faithful := ⟨fun {c d} f g h => Hom.ext <| funext <| Fin.cases
    (funext fun a => funext fun b => (f.val_zero a b).trans (g.val_zero a b).symm) fun β =>
      funext fun a => funext fun b => by
        rw [← segalFunctor_map_val f β, ← segalFunctor_map_val g β, h]⟩
  full := ⟨fun {c d} g => by
    refine ⟨⟨Fin.cases (fun _ _ => 0) fun β a b => (g β).val 1 a b, fun _ _ => rfl,
      Fin.cases (fun a a' b b' => by simp) fun β a a' b b' => ?_⟩, funext fun β =>
        Hom.ext_one fun a b => segalFunctor_map_val _ β a b⟩
    have h := (g β).le_add_dist 1 a a' b b'
    rwa [dist_segalFunctor_obj, dist_segalFunctor_obj] at h⟩
  essSurj := ⟨fun Y => by
    classical
    let c : Colouring m :=
      { colour := fun i => if h : i.unpair.1 < m then
          if (Y ⟨_, h⟩).colour i.unpair.2 = 0 then 0 else Fin.succ ⟨_, h⟩
        else 0
        finite := Set.Finite.subset (Set.finite_iUnion fun β : Fin m =>
            (Y β).finite.image (Nat.pair β)) fun i hi => by
          simp only [Set.mem_ofPred_eq, ne_eq] at hi
          split_ifs at hi with h h' <;> try exact (hi rfl).elim
          exact Set.mem_iUnion.2 ⟨⟨_, h⟩, i.unpair.2, h', Nat.pair_unpair i⟩ }
    refine ⟨c, ⟨CategoryTheory.Pi.isoMk fun β => relabelIso (σ := Nat.pair β)
      (fun i k h => (Nat.pair_eq_pair.1 h).2) (fun i => ?_) fun i hi => ?_⟩⟩
    · change (if (c.colour (Nat.pair β i)).val = β.succ.val then (1 : Fin 2) else 0) = _
      simp only [c, Nat.unpair_pair, β.isLt, dif_pos, Fin.eta]
      by_cases h : (Y β).colour i = 0
      · simp [h]
      · simp [Fin.eq_one_of_ne_zero _ h]
    · replace hi : (if (c.colour i).val = β.succ.val then (1 : Fin 2) else 0) ≠ 0 := hi
      refine ⟨i.unpair.2, ?_⟩
      have e : (c.colour i).val = β.succ.val := by
        by_contra e
        exact hi (if_neg e)
      have h : i.unpair.1 = (β : ℕ) := by
        simp only [c] at e
        split_ifs at e with h₁ h₂ <;> simp_all
      conv_rhs => rw [← Nat.pair_unpair i, h]⟩

end CobordismProgram.HalfDualizableTarget.Colouring
