import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ContractStages
import Canon.Lemmas.Jacobi.GlueLegCount

/-!
# Gluing struts onto legs

A strut glued by one end onto a leg only moves the name of the leg to the other end of the strut.
This is the unit law of every composition of diagrams by gluing.

## Main definitions and results

* `FiniteTypeFoundations.strutsGraph K`: the struts indexed by `K`.
* `FiniteTypeFoundations.contract_union_struts`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.Diagram

/-- The struts indexed by `K`, with ends `Sum.inl k` and `Sum.inr k`. -/
def strutsGraph (K : Type*) [Finite K] : Diagram (Fin 0) (K ⊕ K) where
  pair := Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm K K)
  pair_pair := by
    rintro (⟨v, _⟩ | l | l)
    · exact v.elim0
    · rfl
    · rfl
  pair_ne := by
    rintro (⟨v, _⟩ | l | l)
    · exact v.elim0
    · exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)
    · exact fun h => Sum.inl_ne_inr (Sum.inr_injective h)

/-- The edge at the first end of a strut. -/
theorem strutsGraph_pair_inl {K : Type*} [Finite K] (k : K) :
    (strutsGraph K).pair (Sum.inr (Sum.inl k)) = Sum.inr (Sum.inr k) :=
  rfl

variable {L K : Type*} [DecidableEq L] [DecidableEq K] [Fintype L] [Fintype K] (e : K ↪ L)

/-- The involution that glues the first end of the strut `k` to the leg `e k`. -/
def strutMatching : L ⊕ (K ⊕ K) → L ⊕ (K ⊕ K)
  | Sum.inl l => if h : ∃ k, e k = l then Sum.inr (Sum.inl h.choose)
      else Sum.inl l
  | Sum.inr (Sum.inl k) => Sum.inl (e k)
  | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)

omit [DecidableEq K] [Fintype L] in
/-- A leg in the image is glued to the first end of its strut. -/
theorem strutMatching_inl_apply (k : K) :
    strutMatching e (Sum.inl (e k)) = Sum.inr (Sum.inl k) := by
  have h : ∃ k', e k' = e k := ⟨k, rfl⟩
  rw [strutMatching, dif_pos h]
  exact congrArg (fun x => Sum.inr (Sum.inl x)) (e.injective h.choose_spec)

omit [DecidableEq K] [Fintype L] in
/-- A leg outside the image stays. -/
theorem strutMatching_inl_of_not_exists {l : L} (h : ¬ ∃ k, e k = l) :
    strutMatching e (Sum.inl l) = Sum.inl l := by
  rw [strutMatching, dif_neg h]

omit [DecidableEq K] [Fintype L] in
/-- The gluing of struts is an involution. -/
theorem strutMatching_strutMatching (z : L ⊕ (K ⊕ K)) :
    strutMatching e (strutMatching e z) = z := by
  rcases z with l | k | k
  · by_cases h : ∃ k, e k = l
    · obtain ⟨k, rfl⟩ := h
      rw [strutMatching_inl_apply]
      rfl
    · rw [strutMatching_inl_of_not_exists e h, strutMatching_inl_of_not_exists e h]
  · exact strutMatching_inl_apply e k
  · rfl

/-- Where a leg ends up after the gluing: at the other end of its strut, if it has one. -/
def strutLeg (l : L) : {z : L ⊕ (K ⊕ K) // strutMatching e z = z} :=
  if h : ∃ k, e k = l then ⟨Sum.inr (Sum.inr h.choose), rfl⟩
  else ⟨Sum.inl l, strutMatching_inl_of_not_exists e h⟩

omit [DecidableEq K] [Fintype L] in
/-- A leg in the image ends up at the second end of its strut. -/
theorem strutLeg_apply (k : K) : (strutLeg e (e k)).1 = Sum.inr (Sum.inr k) := by
  have h : ∃ k', e k' = e k := ⟨k, rfl⟩
  rw [strutLeg, dif_pos h]
  exact congrArg (fun x => Sum.inr (Sum.inr x)) (e.injective h.choose_spec)

omit [DecidableEq K] [Fintype L] in
/-- A leg outside the image keeps its name. -/
theorem strutLeg_of_not_exists {l : L} (h : ¬ ∃ k, e k = l) : (strutLeg e l).1 = Sum.inl l := by
  rw [strutLeg, dif_neg h]

omit [DecidableEq K] [Fintype L] in
/-- The renaming of the legs by the gluing of struts is a bijection. -/
theorem strutLeg_bijective : Function.Bijective (strutLeg e) := by
  constructor
  · intro l l' h
    have h' := congrArg Subtype.val h
    by_cases hl : ∃ k, e k = l <;> by_cases hl' : ∃ k, e k = l'
    · obtain ⟨k, rfl⟩ := hl
      obtain ⟨k', rfl⟩ := hl'
      rw [strutLeg_apply, strutLeg_apply] at h'
      exact congrArg e (Sum.inr_injective (Sum.inr_injective h'))
    · obtain ⟨k, rfl⟩ := hl
      rw [strutLeg_apply, strutLeg_of_not_exists e hl'] at h'
      exact absurd h' Sum.inr_ne_inl
    · obtain ⟨k', rfl⟩ := hl'
      rw [strutLeg_apply, strutLeg_of_not_exists e hl] at h'
      exact absurd h' Sum.inl_ne_inr
    · rw [strutLeg_of_not_exists e hl, strutLeg_of_not_exists e hl'] at h'
      exact Sum.inl_injective h'
  · rintro ⟨l | k | k, hz⟩
    · refine ⟨l, Subtype.ext (strutLeg_of_not_exists e ?_)⟩
      rintro ⟨k, rfl⟩
      rw [strutMatching_inl_apply] at hz
      exact Sum.inr_ne_inl hz
    · exact absurd hz Sum.inl_ne_inr
    · exact ⟨e k, Subtype.ext (strutLeg_apply e k)⟩

variable {R : Type*} [CommRing R] (δ : R)

/-- **Struts glued by one end onto legs only rename them.** -/
theorem contract_union_struts (x : Space R L) :
    Space.contract R δ (strutMatching e) (strutMatching_strutMatching e)
        (Space.union R x ((strutsGraph K).cls R)) =
      Space.relabelLegs R (Equiv.ofBijective _ (strutLeg_bijective e)) x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hof n G =>
    set S := G.sum (strutsGraph K) with hS
    set f := Equiv.ofBijective _ (strutLeg_bijective e) with hf
    have hedge : ∀ k : K, S.Reach (strutMatching e) (Sum.inr (Sum.inr (Sum.inl k)))
        (Sum.inr (Sum.inr (Sum.inr k))) := fun k => by
      refine Relation.ReflTransGen.single (Or.inl ?_)
      exact (sum_pair_inr G (strutsGraph K) (Sum.inr (Sum.inl k))).symm
    have hends : ∀ l : L, S.Reach (strutMatching e) (Sum.inr (Sum.inl l))
        (Sum.inr (strutLeg e l).1) := fun l => by
      by_cases h : ∃ k, e k = l
      · obtain ⟨k, rfl⟩ := h
        rw [strutLeg_apply]
        refine Reach.trans ?_ (hedge k)
        refine Relation.ReflTransGen.single (Or.inr ?_)
        rw [legMap_inr, strutMatching_inl_apply]
      · rw [strutLeg_of_not_exists e h]
        exact Reach.refl _ _ _
    have hloops : S.glueLoops (strutMatching e) = 0 := by
      refine glueLoops_eq_zero_of_glueProper
        ((glueProper_iff_reach _ (strutMatching_strutMatching e)).mpr ?_)
      rintro (l | k | k)
      · exact ⟨Sum.inr (strutLeg e l).1, congrArg Sum.inr (strutLeg e l).2, hends l⟩
      · exact ⟨_, rfl, hedge k⟩
      · exact ⟨_, rfl, Reach.refl _ _ _⟩
    rw [← cls_fin n G, Space.union_cls_cls, Space.contract_cls, hloops, pow_zero, one_smul,
      Space.relabelLegs_cls]
    set v : Fin n ≃ Fin n ⊕ Fin 0 := (Equiv.sumEmpty (Fin n) (Fin 0)).symm with hv
    rw [← cls_relabel (G.relabelLegs f) v, Diagram.relabel, Diagram.relabelLegs, Diagram.map_map]
    refine congrArg (fun D : Diagram (Fin n ⊕ Fin 0) _ => D.cls R) ?_
    refine S.glue_eq_map_of_reach (strutMatching_strutMatching e) _ _ _ fun a => ?_
    have hincl : ∀ b : HalfEdge (Fin n) L, S.Reach (strutMatching e)
        (sumEquiv (Fin n) (Fin 0) L (K ⊕ K) (Sum.inl b))
        (glueIncl (strutMatching e) ((legEquiv (Fin n) f).trans (vertexEquiv _ v) b)) := by
      rintro (⟨q, i⟩ | l)
      · exact Reach.refl _ _ _
      · exact hends l
    refine ((hincl a).symm (strutMatching_strutMatching e)).trans (Reach.trans ?_ (hincl _))
    rw [← sum_pair_inl G (strutsGraph K) a]
    exact reach_pair _ _ _

end FiniteTypeFoundations

end
