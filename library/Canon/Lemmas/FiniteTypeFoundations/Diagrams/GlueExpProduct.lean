import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueExpStrut
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Recolour

/-!
# Weighted gluing of a product

When the weight joins no colour of one factor to a colour of the other, gluing a product is the
product of the glued factors.

## Main results

* `DiagramSpace.glueExp_mul`: the product rule.
* `DiagramSpace.wick_mul_inl`, `wick_recolour_left`, `wick_recolour_right`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {A B C D S T : Type} (δ : k)

/-- Gluing each side of a disjoint union gives the product of the glued classes. -/
theorem ofSpace_contract_sumPairs {L M : Type} [Fintype L] [DecidableEq L] [Fintype M]
    [DecidableEq M] (c : L → C) (d : M → C) (m : LegPairs L) (m' : LegPairs M)
    (x : Space k L) (y : Space k M) :
    ofSpace k (fun z => Sum.elim c d z.1)
        (Space.contract k δ (sumPairs m m').1 (sumPairs m m').2 (Space.union k x y)) =
      ofSpace k (fun z : {l // m.1 l = l} => c z.1) (Space.contract k δ m.1 m.2 x) *
        ofSpace k (fun z : {l // m'.1 l = l} => d z.1) (Space.contract k δ m'.1 m'.2 y) := by
  have h := congrArg
    (ofSpace k fun z : {z // Sum.map m.1 m'.1 z = z} => Sum.elim c d z.1)
    (contract_union δ m.2 m'.2 x y)
  refine Eq.trans h ?_
  rw [ofSpace_relabelLegs]
  have hc : ((fun z : {z // Sum.map m.1 m'.1 z = z} => Sum.elim c d z.1) ∘ sumInvFixed) =
      Sum.elim (fun z => c z.1) fun z => d z.1 := by
    funext z
    rcases z with z | z <;> rfl
  rw [hc, ofSpace_union]

/-- **Gluing a product** whose factors are not joined by the weight. -/
theorem glueExp_mul (w : Sym2 C → k) (u : A → C) (v : B → C)
    (hw : ∀ a b, w s(u a, v b) = 0) (x : DiagramSpace k A) (y : DiagramSpace k B) :
    glueExp δ w (recolour k u x * recolour k v y) =
      recolour k u (glueExp δ (fun z => w (z.map u)) x) *
        recolour k v (glueExp δ (fun z => w (z.map v)) y) := by
  classical
  have h : ((mulHom k C).compl₁₂ (recolour k u).toLinearMap (recolour k v).toLinearMap).compr₂
      (glueExp δ w) = (mulHom k C).compl₁₂
        ((recolour k u).toLinearMap.comp (glueExp δ fun z => w (z.map u)))
        ((recolour k v).toLinearMap.comp (glueExp δ fun z => w (z.map v))) := by
    refine hom_ext fun n L _ _ G col => hom_ext fun m M _ _ H col' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply,
      LinearMap.comp_apply, recolour_of, mulHom_of_of]
    change _ = recolour k u (glueExp δ _ (of k G col)) * recolour k v (glueExp δ _ (of k H col'))
    simp only [glueExp_of, glueExpAt_apply, map_sum, map_smul, Finset.sum_mul_sum,
      recolour_ofSpace, smul_mul_assoc, mul_smul_comm, smul_smul, ← ofSpace_union]
    rw [← Space.union_cls_cls, ← Fintype.sum_prod_type']
    refine (Fintype.sum_of_injective (fun p : LegPairs L × LegPairs M => sumPairs p.1 p.2)
      ?_ _ _ (fun q hq => ?_) fun p => ?_).symm
    · intro p q h
      refine Prod.ext (Subtype.ext (funext fun l => ?_)) (Subtype.ext (funext fun l => ?_))
      · exact Sum.inl_injective (congrFun (congrArg Subtype.val h) (Sum.inl l))
      · exact Sum.inr_injective (congrFun (congrArg Subtype.val h) (Sum.inr l))
    · obtain ⟨l, b, hlb⟩ : ∃ l b, q.1 (Sum.inl l) = Sum.inr b := by
        by_contra hne
        have hl : ∀ l, ∃ l', q.1 (Sum.inl l) = Sum.inl l' := fun l => by
          rcases hl : q.1 (Sum.inl l) with l' | b
          · exact ⟨l', rfl⟩
          · exact absurd ⟨l, b, hl⟩ hne
        have hr : ∀ b, ∃ b', q.1 (Sum.inr b) = Sum.inr b' := fun b => by
          rcases hb : q.1 (Sum.inr b) with l | b'
          · exact absurd ⟨l, b, by rw [← hb, q.2]⟩ hne
          · exact ⟨b', rfl⟩
        choose f hf using hl
        choose g hg using hr
        refine hq ⟨(⟨f, fun l => Sum.inl_injective (β := M) (by rw [← hf, ← hf, q.2])⟩,
          ⟨g, fun b => Sum.inr_injective (α := L) (by rw [← hg, ← hg, q.2])⟩),
          Subtype.ext (funext fun z => ?_)⟩
        rcases z with l | b
        · exact (hf l).symm
        · exact (hg b).symm
      rw [pairWeight, Finset.prod_eq_zero (mk_mem_movedPairs (by rw [hlb]; exact Sum.inr_ne_inl))
        (by rw [hlb]; simp [hw]), zero_smul]
    · have hwt : pairWeight (fun z => w (z.map (Sum.elim (u ∘ col) (v ∘ col'))))
            (sumPairs p.1 p.2).1 =
          pairWeight (fun z => w (z.map (v ∘ col'))) p.2.1 *
            pairWeight (fun z => w (z.map (u ∘ col))) p.1.1 := by
        rw [pairWeight_sumPairs, mul_comm]
        simp only [Sym2.map_map, Sum.elim_comp_inl, Sum.elim_comp_inr]
      rw [hwt, ofSpace_contract_sumPairs]
      simp only [Sym2.map_map]
      exact congrArg _ (ofSpace_union _ _ _ _)
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- A factor with colours outside `S` passes unchanged through the gluing of the legs in `S`. -/
theorem wick_mul_inl (w : Sym2 S → k) (x : DiagramSpace k (C ⊕ S)) (z : DiagramSpace k C) :
    wick δ w (x * recolour k Sum.inl z) = wick δ w x * z := by
  have h := glueExp_mul δ (rightWeight (C := C) w) id Sum.inl
    (fun a b => rightWeight_inl' w b a) x z
  rw [recolour_id_apply] at h
  rw [wick_apply, h, map_mul, recolour_id_apply, wick_apply, keepLeft_recolour_inl]
  have hz : (fun q : Sym2 C => rightWeight w (q.map (Sum.inl : C → C ⊕ S))) = 0 := by
    funext q
    induction q using Sym2.ind with
    | _ a b => simp
  rw [hz, glueExp_zero]
  simp

/-- A change of the colours that are kept passes through the gluing. -/
theorem wick_recolour_left (w : Sym2 S → k) (f : C → D) (x : DiagramSpace k (C ⊕ S)) :
    wick δ w (recolour k (Sum.map f id) x) = recolour k f (wick δ w x) := by
  have hf : (fun z : Sym2 (C ⊕ S) => rightWeight (C := D) w (z.map (Sum.map f id))) =
      rightWeight w := by
    funext z
    induction z using Sym2.ind with
    | _ a b => rcases a with a | a <;> rcases b with b | b <;> simp
  rw [wick_apply, glueExp_recolour, hf, keepLeft_recolour_map, wick_apply]

/-- A change of the colours that are glued pulls the weight back. -/
theorem wick_recolour_right (w : Sym2 T → k) (g : S → T) (x : DiagramSpace k (C ⊕ S)) :
    wick δ w (recolour k (Sum.map id g) x) = wick δ (fun z => w (z.map g)) x := by
  have hg : (fun z : Sym2 (C ⊕ S) => rightWeight (C := C) w (z.map (Sum.map id g))) =
      rightWeight fun z => w (z.map g) := by
    funext z
    induction z using Sym2.ind with
    | _ a b => rcases a with a | a <;> rcases b with b | b <;> simp
  rw [wick_apply, glueExp_recolour, hg, keepLeft_recolour_map, recolour_id_apply, wick_apply]

end DiagramSpace

end FiniteTypeFoundations

end
