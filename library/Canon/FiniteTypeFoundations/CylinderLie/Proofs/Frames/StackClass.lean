/-
The classes of stacked plats.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.FrameClass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.IdentityWord
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.ClaspLine
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.StackPairs

/-!
# Stacked plats

A plat of clasps, none of which joins two top arcs, presents a Lagrangian class; so does the plat
of stacked frames.  A class presented by a word on a word beside pairs of strands is that of the
composite.

## Main results

* `FiniteTypeFoundations.exists_isPlatClass_of_clasps`.
* `FiniteTypeFoundations.CylinderLie.exists_isPlatClass_stack`, `stack_eq_of_presentsWord`.
-/

open TangleB
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.DeltaTangle (dirWeight)

noncomputable section

namespace FiniteTypeFoundations

/-- **A plat of clasps presents a Lagrangian class**, when the first strand of each clasp is that
of a bottom arc. -/
theorem exists_isPlatClass_of_clasps {g f : ℕ} (ts : Fin f → ℤ) (ps : List (ℕ × ℕ))
    (hps : ∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < 2 * (f + g) ∧ pq.1 < 2 * f) :
    ∃ x : LagrangianClass g f, IsPlatClass ts (ps.flatMap fun pq => claspAt pq.1 pq.2) x.1 := by
  let E := pairEnds (platArcs g f)
  let clasp : ArcIndex g f → ArcIndex g f → ℕ × ℕ → ℤ := fun u v pq =>
    dirWeight (labelPair u v) (E.getD pq.1 (u, true)) (E.getD pq.2 (u, true))
  let L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ := Matrix.of fun u v =>
    (∑ a, ts a * labelPair u v (.inr a) (.inr a)) +
      (ps.map fun pq => (if u = v then -2 else -1) * clasp u v pq).sum
  have hlp : ∀ u v a b : ArcIndex g f, labelPair u v a b = labelPair v u a b := fun u v a b => by
    simp only [labelPair]
    exact if_congr ⟨Or.symm, Or.symm⟩ rfl rfl
  have hlen : E.length = 2 * (f + g) := by
    rw [← List.length_map (as := E) Prod.snd, map_snd_pairEnds, length_pairSigns]
    simp [platArcs]
  have hget : ∀ p < 2 * (f + g), ∀ d d' : ArcIndex g f × Bool, E.getD p d = E.getD p d' :=
    fun p hp d d' => by
      simp [List.getD_eq_getElem?_getD, hlen, hp]
  have hclasp : ∀ u v, ∀ pq ∈ ps, clasp u v pq = clasp v u pq := fun u v pq h => by
    obtain ⟨h₁, h₂, -⟩ := hps pq h
    simp only [clasp, DeltaTangle.dirWeight, hlp u v,
      hget pq.1 (h₁.trans h₂) (u, true) (v, true), hget pq.2 h₂ (u, true) (v, true)]
  have hL : L.IsSymm := Matrix.IsSymm.ext fun u v => by
    simp only [L, Matrix.of_apply, hlp u v, eq_comm (a := u) (b := v)]
    exact congrArg₂ _ rfl
      (congrArg List.sum (List.map_congr_left fun pq h => by rw [hclasp v u pq h]))
  suffices h : ∃ x : LagrangianClass g f,
      IsPlatClass ts (ps.flatMap fun pq => claspAt pq.1 pq.2) x.1 ∧ x.HasLinking L by
    obtain ⟨x, hx, -⟩ := h
    exact ⟨x, hx⟩
  refine exists_isPlatClass_clasps ts ps (fun pq h => ⟨(hps pq h).1, (hps pq h).2.1⟩) hL
    (fun i j => ?_) fun u v => ?_
  · have hzero : ∀ pq ∈ ps, clasp (.inl i) (.inl j) pq = 0 := fun pq h => by
      obtain ⟨-, -, hp⟩ := hps pq h
      have e : E.getD pq.1 (.inl i, true) =
          (.inr ⟨pq.1 / 2, by omega⟩, !decide (pq.1 % 2 = 1)) := by
        conv_lhs =>
          rw [show pq.1 = 2 * (pq.1 / 2) + (decide (pq.1 % 2 = 1)).toNat by
            rcases Nat.mod_two_eq_zero_or_one pq.1 with h | h <;> simp [h] <;> omega]
        exact getD_pairEnds_platArcs _ _ _ (by
          simp [platArcs, List.getElem?_append, show pq.1 / 2 < f by omega])
      simp only [clasp, e]
      simp [DeltaTangle.dirWeight, labelPair]
    simp only [L, Matrix.of_apply]
    rw [Finset.sum_eq_zero fun a _ => by simp [labelPair], List.sum_eq_zero, add_zero]
    simp only [List.mem_map]
    rintro _ ⟨pq, h, rfl⟩
    rw [hzero pq h, mul_zero]
  · simp only [L, Matrix.of_apply]
    rcases eq_or_ne u v with rfl | huv
    · simp [clasp, E]
    · rw [Finset.sum_eq_zero fun a _ => by
        rw [labelPair, if_neg (by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact huv rfl), mul_zero],
        if_neg huv, zero_add, zero_add, ← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun pq _ => by simp [clasp, E, huv])

namespace CylinderLie

variable {g m n : ℕ}

/-- **The plat of stacked frames presents a Lagrangian class.** -/
theorem exists_isPlatClass_stack (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n) :
    ∃ y : LagrangianClass g (g + (m + n)), IsPlatClass (frameTwists (besideSites col col'))
      ((stackPairs col col').flatMap fun pq => claspAt pq.1 pq.2) y.1 := by
  refine exists_isPlatClass_of_clasps _ _ fun pq h => ?_
  obtain ⟨h₁, h₂⟩ := lt_of_mem_stackPairs h
  refine ⟨h₁, h₂, ?_⟩
  have hleaf : ∀ (a : Fin (m + n)) (σ : Bool), leafLeg g a σ < 2 * (g + (m + n)) := fun a σ => by
    have := σ.toNat_le
    simp only [leafLeg]
    omega
  have hbot : ∀ (i : Fin g) a x, ∀ pq ∈ bottomStrands (m := m + n) i a x,
      pq.1 < 2 * (g + (m + n)) := by
    intro i a x pq h
    cases x <;> simp [bottomStrands] at h
    obtain ⟨-, rfl⟩ := h
    simp only
    omega
  have htop : ∀ (i : Fin g) a x, ∀ pq ∈ topStrands (m := m + n) i a x,
      pq.1 < 2 * (g + (m + n)) := by
    intro i a x pq h
    cases x <;> simp [topStrands] at h
    obtain ⟨-, rfl⟩ := h
    exact hleaf a _
  simp only [stackPairs, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_reverse] at h
  rcases h with ⟨a, h⟩ | ⟨i, (⟨a, h⟩ | ⟨p, hp, h⟩) | ⟨b, h⟩⟩
  · cases hx : besideSites col col' a <;> simp [hx, pairStrands] at h
    obtain ⟨-, rfl⟩ := h
    exact hleaf a _
  · exact hbot _ _ _ _ h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
    simp only [intoStrands, List.mem_cons, List.mem_map, List.mem_flatMap, List.mem_finRange,
      true_and] at hp
    rcases hp with rfl | ⟨w, ⟨a, ha⟩, rfl⟩
    · simp only
      omega
    · exact htop _ _ _ w ha
  · exact htop _ _ _ _ h

end CylinderLie

/-- A composite with identities beside is presented by the lower word beside pairs of strands and
the upper one. -/
theorem comp_tensor_eq_of_presentsWord {g f n : ℕ} {W W' : List (Slab RibbonCat.sig)}
    {R : LagrangianClass g f} {R' : LagrangianClass g (g + n)} {y : CobordismClass g (f + n)}
    (hR : PresentsWord (pairSigns f) (pairSigns g) W R.1)
    (hR' : PresentsWord (pairSigns (g + n)) (pairSigns g) W' R'.1)
    (hy : PresentsWord (pairSigns (f + n)) (pairSigns g)
      ((W ++ claspSlabs g).map (Slab.addRight (pairSigns n)) ++ W') y) :
    (LagrangianClass.comp R' (LagrangianClass.tensor R (idClass n))).1 = y := by
  -- the lower class on the identity
  have hR₀ : PresentsWord (pairSigns f) (pairSigns g) (hookRow f ++ claspSlabs f ++ W) R.1 := by
    have h := PresentsWord.comp_class hR (presentsWord_hookRow f)
    rwa [show CobordismClass.comp R.1 (idClass f).1 = R.1 from
      CobordismClass.comp_identity R.1] at h
  have hstack := hR'.comp (hR₀.tensor (presentsWord_hookRow n))
  -- the given class on the identity
  have hid : PresentsWord (pairSigns (f + n)) (pairSigns (f + n))
      ((hookRow n).map (Slab.addLeft (pairSigns f)) ++
        (hookRow f).map (Slab.addRight (pairSigns n))) (idClass (f + n)).1 := by
    have h := (presentsWord_hookRow f).tensor (presentsWord_hookRow n)
    rwa [show (LagrangianClass.tensor (idClass f) (idClass n)).1 = (idClass (f + n)).1 from
      CobordismClass.tensor_mk (Cobordism.isTensor_identity f n)] at h
  have hy₀ := hy.comp_class hid
  rw [show CobordismClass.comp y (idClass (f + n)).1 = y from CobordismClass.comp_identity y]
    at hy₀
  -- the clasps of the pairs pass the lower word
  have hn := isPath_claspSlabs n
  have hmid : IsPath (pairSigns f) (claspSlabs f ++ W) (pairSigns g) :=
    (isPath_claspSlabs f).append hR.isPath
  refine hstack.eq_of_ofWord_eq hy₀ fun h h' => ?_
  have hx := SameHom.exchange hmid hn
  rw [← pairSigns_add, ← pairSigns_add] at hx
  have hlow : IsPath (pairSigns (f + n))
      ((hookRow n).map (Slab.addLeft (pairSigns f)) ++
        (hookRow f).map (Slab.addRight (pairSigns n))) (pairSigns (f + n)) := hid.isPath
  have hup : IsPath (pairSigns (g + n))
      ((claspSlabs g).map (Slab.addRight (pairSigns n)) ++ W') (pairSigns g) := by
    have hp := (isPath_claspSlabs g).addRight (pairSigns n)
    rw [← pairSigns_add] at hp
    exact hp.append hR'.isPath
  have hall := ((SameHom.refl hlow).append hx).append (SameHom.refl hup)
  refine (RibbonCat.ofWord_congr ?_ h hall.left).trans ((hall.eq hall.left hall.right).trans
    (RibbonCat.ofWord_congr ?_ hall.right h'))
  · simp only [claspSlabs_add, List.map_append, List.append_assoc]
  · simp only [claspSlabs_add, List.map_append, List.append_assoc]

namespace CylinderLie

variable {g m n : ℕ}

/-- **The class of stacked words**, as the composite of frames stacked. -/
theorem stack_eq_of_presentsWord {W W' : List (Slab RibbonCat.sig)}
    {R : LagrangianClass g (g + m)} {R' : LagrangianClass g (g + n)}
    {y : CobordismClass g (g + (m + n))}
    (hR : PresentsWord (pairSigns (g + m)) (pairSigns g) W R.1)
    (hR' : PresentsWord (pairSigns (g + n)) (pairSigns g) W' R'.1)
    (hy : PresentsWord (pairSigns (g + (m + n))) (pairSigns g)
      ((W ++ claspSlabs g).map (Slab.addRight (pairSigns n)) ++ W') y) :
    (cast (congrArg (LagrangianClass g) (Nat.add_assoc g m n))
      (LagrangianClass.comp R' (LagrangianClass.tensor R (idClass n)))).1 = y := by
  suffices key : ∀ {k : ℕ} (e : g + m + n = k) (y : CobordismClass g k),
      PresentsWord (pairSigns k) (pairSigns g)
        ((W ++ claspSlabs g).map (Slab.addRight (pairSigns n)) ++ W') y →
      (cast (congrArg (LagrangianClass g) e)
        (LagrangianClass.comp R' (LagrangianClass.tensor R (idClass n)))).1 = y from
    key (Nat.add_assoc g m n) y hy
  rintro k rfl y hy
  exact comp_tensor_eq_of_presentsWord hR hR' hy

end CylinderLie

end FiniteTypeFoundations

end
