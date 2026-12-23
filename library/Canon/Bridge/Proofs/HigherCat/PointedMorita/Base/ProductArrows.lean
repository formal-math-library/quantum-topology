import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.UnderlyingSegalProduct

/-!
# Arrows of a product of simplicial spaces

A homotopy fibre product of products is the product of the homotopy fibre products, so the
classes of arrows of a product of two simplicial spaces are the pairs of classes of arrows.

## Main results

* `HigherCat.HoArrow.eq_of_map_fst_snd`, `HigherCat.HoArrow.exists_map_fst_snd`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section Arrows

variable (M L : SimplicialObject SSet.{u})

/-- The classes of arrows of a product are the pairs of classes. -/
theorem mapSpace.bijective_mapπ₀_prod (x y : ((M ⊗ L) _⦋0⦌) _⦋0⦌) :
    Function.Bijective fun c => (SSet.mapπ₀ (mapSpace.map (fst M L) x y) c,
      SSet.mapπ₀ (mapSpace.map (snd M L) x y) c) := by
  have hb : IsIso (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0])) :=
    ⟨fst _ _, by simp, by ext : 1 <;> exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have ha : IsIso (lift ((fst M L).app (op ⦋1⦌)) ((snd M L).app (op ⦋1⦌))) := by
    change IsIso (lift (fst (M _⦋1⦌) (L _⦋1⦌)) (snd (M _⦋1⦌) (L _⦋1⦌)))
    rw [lift_fst_snd]
    infer_instance
  have hc : IsIso (lift ((fst M L).app (op ⦋0⦌) ⊗ₘ (fst M L).app (op ⦋0⦌))
      ((snd M L).app (op ⦋0⦌) ⊗ₘ (snd M L).app (op ⦋0⦌))) := by
    refine ⟨lift (fst _ _ ⊗ₘ fst _ _) (snd _ _ ⊗ₘ snd _ _), ?_, ?_⟩
    · change lift (fst (M _⦋0⦌) (L _⦋0⦌) ⊗ₘ fst (M _⦋0⦌) (L _⦋0⦌))
        (snd (M _⦋0⦌) (L _⦋0⦌) ⊗ₘ snd (M _⦋0⦌) (L _⦋0⦌)) ≫ _ = _
      ext : 1 <;> ext : 1 <;> simp
    · change _ ≫ lift (fst (M _⦋0⦌) (L _⦋0⦌) ⊗ₘ fst (M _⦋0⦌) (L _⦋0⦌))
        (snd (M _⦋0⦌) (L _⦋0⦌) ⊗ₘ snd (M _⦋0⦌) (L _⦋0⦌)) = _
      ext : 1 <;> ext : 1 <;> simp
  have e : IsIso (lift (mapSpace.map (fst M L) x y) (mapSpace.map (snd M L) x y)) :=
    isIso_lift_hoPullback_map _ _ _ _ _ _ _ _ _ _ ha hb hc
  set θ := lift (mapSpace.map (fst M L) x y) (mapSpace.map (snd M L) x y) with hθ
  have h₁ : θ ≫ fst _ _ = mapSpace.map (fst M L) x y := lift_fst _ _
  have h₂ : θ ≫ snd _ _ = mapSpace.map (snd M L) x y := lift_snd _ _
  constructor
  · intro a b h
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    simp only [SSet.mapπ₀_mk, Prod.mk.injEq, ← h₁, ← h₂] at h
    have h' := π₀_mk_prod_eq h.1 h.2
    have := congrArg (SSet.mapπ₀ (inv θ)) h'
    have e₁ : ∀ a, (inv θ).app (op ⦋0⦌) (θ.app (op ⦋0⦌) a) = a := fun a =>
      congrArg (fun φ => φ.app (op ⦋0⦌) a) (IsIso.hom_inv_id θ)
    exact (congrArg SSet.π₀.mk (e₁ a).symm).trans (this.trans (congrArg SSet.π₀.mk (e₁ b)))
  · rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    refine ⟨SSet.π₀.mk ((inv θ).app (op ⦋0⦌) (a, b)), ?_⟩
    have e₂ : θ.app (op ⦋0⦌) ((inv θ).app (op ⦋0⦌) (a, b)) = (a, b) :=
      congrArg (fun φ => φ.app (op ⦋0⦌) (a, b)) (IsIso.inv_hom_id θ)
    simp only [SSet.mapπ₀_mk, ← h₁, ← h₂]
    exact Prod.ext (congrArg (fun q => SSet.π₀.mk q.1) e₂) (congrArg (fun q => SSet.π₀.mk q.2) e₂)

variable {M L}

/-- Arrows of a product with the same ends are equal when their two images are. -/
theorem HoArrow.eq_of_map_fst_snd {u v : HoArrow (M ⊗ L)} (hs : u.src = v.src)
    (ht : u.tgt = v.tgt) (h₁ : u.map (fst M L) = v.map (fst M L))
    (h₂ : u.map (snd M L) = v.map (snd M L)) : u = v := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨x', y', c'⟩ := v
  change x = x' at hs
  change y = y' at ht
  subst hs ht
  have e₁ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h₁).2)).2
  have e₂ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h₂).2)).2
  obtain rfl : c = c' := (mapSpace.bijective_mapπ₀_prod M L x y).1 (Prod.ext e₁ e₂)
  rfl

/-- Two arrows are the images of an arrow of the product. -/
theorem HoArrow.exists_map_fst_snd (u : HoArrow M) (v : HoArrow L)
    {x y : ((M ⊗ L) _⦋0⦌) _⦋0⦌} (hx₁ : ((fst M L).app (op ⦋0⦌)).app (op ⦋0⦌) x = u.src)
    (hx₂ : ((snd M L).app (op ⦋0⦌)).app (op ⦋0⦌) x = v.src)
    (hy₁ : ((fst M L).app (op ⦋0⦌)).app (op ⦋0⦌) y = u.tgt)
    (hy₂ : ((snd M L).app (op ⦋0⦌)).app (op ⦋0⦌) y = v.tgt) :
    ∃ w : HoArrow (M ⊗ L), w.src = x ∧ w.tgt = y ∧ w.map (fst M L) = u ∧
      w.map (snd M L) = v := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨a', b', c'⟩ := v
  change _ = a at hx₁
  change _ = a' at hx₂
  change _ = b at hy₁
  change _ = b' at hy₂
  subst hx₁ hx₂ hy₁ hy₂
  obtain ⟨d, hd⟩ := (mapSpace.bijective_mapπ₀_prod M L x y).2 (c, c')
  refine ⟨⟨x, y, d⟩, rfl, rfl, ?_, ?_⟩
  · exact congrArg (fun e => (⟨_, _, e⟩ : HoArrow M)) (congrArg Prod.fst hd)
  · exact congrArg (fun e => (⟨_, _, e⟩ : HoArrow L)) (congrArg Prod.snd hd)

end Arrows

end HigherCat
