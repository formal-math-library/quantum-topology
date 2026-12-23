/-
Cycles of six 2-morphisms under mates and bends.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Mate

/-!
# Pentagon cycles under mates and bends

The six 2-morphisms around the nodes of a pentagon, of which three squares are replaced by their
mates, keep the value of every trace that is cyclic and blind to planar traces.  If the mated
cycle is whiskered with a 1-morphism through which the outer sides slide, it is conjugate to the
cycle of the bent pieces.  Both facts are stated for the two directions of the cycle.

## Main results

* `DouglasReutter.Reorder.trace_mateCyclePos`, `trace_mateCycleNeg`: traces of mated cycles.
* `DouglasReutter.Reorder.bentCyclePos_eq`, `bentCycleNeg_eq`: bent cycles are conjugate to
  whiskered ones.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] (P : Bicategory.PlanarPivotal B)

section Natural

variable {a b c d : B} {n : a ⟶ b} {p p' : b ⟶ d} {z z' : a ⟶ c} {t : c ⟶ d}

/-- Mates are natural in the two sides that stay. -/
theorem mate_natural (ε : z' ⟶ z) (γ : p ⟶ p') (α : z ≫ t ⟶ n ≫ p) :
    mate P (ε ▷ t ≫ α ≫ n ◁ γ) = P.dual n ◁ ε ≫ mate P α ≫ γ ▷ P.dual t := by
  simp only [mate, Bicategory.mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ P.dual n ◁ (z' ◁ (P.adj t).unit ≫ ε ▷ (t ≫ P.dual t)) ⊗≫
        P.dual n ◁ α ▷ P.dual t ⊗≫
        ((P.dual n ≫ n) ◁ γ ≫ (P.adj n).counit ▷ p') ▷ P.dual t ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P.dual n ◁ (ε ▷ 𝟙 c ≫ z ◁ (P.adj t).unit) ⊗≫ P.dual n ◁ α ▷ P.dual t ⊗≫
        ((P.adj n).counit ▷ p ≫ 𝟙 b ◁ γ) ▷ P.dual t ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]
    _ = _ := by bicategory

/-- Mates in the opposite direction are natural in the two sides that stay. -/
theorem comate_natural (γ : p' ⟶ p) (ε : z ⟶ z') (β : n ≫ p ⟶ z ≫ t) :
    comate P (n ◁ γ ≫ β ≫ ε ▷ t) = γ ▷ P.dual t ≫ comate P β ≫ P.dual n ◁ ε := by
  simp only [comate, Bicategory.mateEquiv_symm_apply']
  calc
    _ = 𝟙 _ ⊗≫ ((coAdj P n).unit ▷ p' ≫ (P.dual n ≫ n) ◁ γ) ▷ P.dual t ⊗≫
        P.dual n ◁ β ▷ P.dual t ⊗≫
        P.dual n ◁ (ε ▷ (t ≫ P.dual t) ≫ z' ◁ (coAdj P t).counit) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 b ◁ γ ≫ (coAdj P n).unit ▷ p) ▷ P.dual t ⊗≫
        P.dual n ◁ β ▷ P.dual t ⊗≫
        P.dual n ◁ (z ◁ (coAdj P t).counit ≫ ε ▷ 𝟙 c) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]
    _ = _ := by bicategory

end Natural

section Pasting

variable {a b c d e f : B} {n : a ⟶ b} {z : a ⟶ c} {m : c ⟶ d} {p : b ⟶ d} {z' : c ⟶ e}
  {u : e ⟶ f} {q : d ⟶ f}

/-- The mate of two squares pasted side by side. -/
theorem mate_paste (x : z ≫ m ⟶ n ≫ p) (x' : z' ≫ u ⟶ m ≫ q) :
    mate P (n := n) (z := z ≫ z') (p := p ≫ q) (t := u)
        (𝟙 _ ⊗≫ z ◁ x' ⊗≫ x ▷ q ⊗≫ 𝟙 _) =
      (𝟙 (P.dual n ≫ z ≫ z') ⊗≫ mate P x ▷ z' ⊗≫ p ◁ mate P x' ⊗≫ 𝟙 _) := by
  have h := mateEquiv_vcomp (P.adj n) (P.adj m) (P.adj u) x x'
  simp only [leftAdjointSquare.vcomp, rightAdjointSquare.vcomp] at h
  simp only [mate]
  refine Eq.trans (congrArg _ ?_) (h.trans ?_) <;> bicategory

/-- The mate in the opposite direction of two squares pasted side by side. -/
theorem comate_paste (y : n ≫ p ⟶ z ≫ m) (y' : m ≫ q ⟶ z' ≫ u) :
    comate P (n := n) (z := z ≫ z') (p := p ≫ q) (t := u)
        (𝟙 _ ⊗≫ y ▷ q ⊗≫ z ◁ y' ⊗≫ 𝟙 _) =
      (𝟙 ((p ≫ q) ≫ P.dual u) ⊗≫ p ◁ comate P y' ⊗≫ comate P y ▷ z' ⊗≫ 𝟙 _) := by
  rw [comate, Equiv.symm_apply_eq]
  have h := mateEquiv_vcomp (coAdj P n) (coAdj P m) (coAdj P u) (comate P y) (comate P y')
  simp only [leftAdjointSquare.vcomp, rightAdjointSquare.vcomp, comate,
    Equiv.apply_symm_apply] at h
  simp only [comate]
  refine Eq.trans ?_ (h.symm.trans (congrArg _ ?_)) <;> bicategory

end Pasting

section Mated

variable {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ : B} {n : o₀ ⟶ o₁} {p : o₁ ⟶ o₂} {q : o₂ ⟶ o₃}
  {z : o₀ ⟶ o₄} {m : o₄ ⟶ o₂} {z' : o₄ ⟶ o₅} {t : o₅ ⟶ o₃} {s : o₁ ⟶ o₆} {m' : o₆ ⟶ o₃}
  {s' : o₀ ⟶ o₇} {n' : o₇ ⟶ o₆} {w : o₇ ⟶ o₅} {R : Sort*}
  (τ : ∀ {x y : B} {f : x ⟶ y}, (f ⟶ f) → R)
  (hcomm : ∀ {x y : B} {f g : x ⟶ y} (α : f ⟶ g) (β : g ⟶ f), τ (α ≫ β) = τ (β ≫ α))
  (hright : ∀ {x y : B} {f : x ⟶ y} (α : f ⟶ f), τ (P.rightTrace α) = τ α)
  (hleft : ∀ {x y : B} {f : x ⟶ y} (α : f ⟶ f), τ (P.leftTrace α) = τ α)

/-- The cycle of mates, in the direction of a positive 4-simplex. -/
abbrev mateCyclePos (x₄ : z ≫ m ⟶ n ≫ p) (x₂ : z' ≫ t ⟶ m ≫ q) (y₁ : p ≫ q ⟶ s ≫ m')
    (σ : n ≫ s ⟶ s' ≫ n') (y₃ : n' ≫ m' ⟶ w ≫ t) (y₀ : s' ≫ w ⟶ z ≫ z') :
    P.dual n ≫ z ≫ z' ⟶ P.dual n ≫ z ≫ z' :=
  𝟙 _ ⊗≫ mate P x₄ ▷ z' ⊗≫ p ◁ mate P x₂ ⊗≫ y₁ ▷ P.dual t ⊗≫ s ◁ comate P y₃ ⊗≫
    comate P σ ▷ w ⊗≫ P.dual n ◁ y₀ ⊗≫ 𝟙 _

include hcomm hright hleft in
/-- A cycle of mates has the trace of the old cycle. -/
theorem trace_mateCyclePos (x₄ : z ≫ m ⟶ n ≫ p) (x₂ : z' ≫ t ⟶ m ≫ q)
    (y₁ : p ≫ q ⟶ s ≫ m') (σ : n ≫ s ⟶ s' ≫ n') (y₃ : n' ≫ m' ⟶ w ≫ t)
    (y₀ : s' ≫ w ⟶ z ≫ z') :
    τ (mateCyclePos P x₄ x₂ y₁ σ y₃ y₀) = τ (𝟙 (n ≫ p ≫ q) ⊗≫ n ◁ y₁ ⊗≫ σ ▷ m' ⊗≫
      s' ◁ y₃ ⊗≫ y₀ ▷ t ⊗≫ z ◁ x₂ ⊗≫ x₄ ▷ q ⊗≫ 𝟙 _) := by
  let X : (z ≫ z') ≫ t ⟶ n ≫ p ≫ q := 𝟙 _ ⊗≫ z ◁ x₂ ⊗≫ x₄ ▷ q ⊗≫ 𝟙 _
  let Y : n ≫ p ≫ q ⟶ (z ≫ z') ≫ t :=
    n ◁ y₁ ≫ (𝟙 _ ⊗≫ σ ▷ m' ⊗≫ s' ◁ y₃ ⊗≫ 𝟙 ((s' ≫ w) ≫ t)) ≫ y₀ ▷ t
  have h : mateCyclePos P x₄ x₂ y₁ σ y₃ y₀ = mate P X ≫ comate P Y := by
    rw [mate_paste, comate_natural, comate_paste]
    simp only [mateCyclePos]
    bicategory
  rw [h, trace_mate_comp_comate P τ hcomm hright hleft, hcomm]
  congr 1
  bicategory

/-- The cycle of mates, in the direction of a negative 4-simplex. -/
abbrev mateCycleNeg (y₀ : z ≫ z' ⟶ s' ≫ w) (σ : s' ≫ n' ⟶ n ≫ s) (y₃ : w ≫ t ⟶ n' ≫ m')
    (y₁ : s ≫ m' ⟶ p ≫ q) (x₂ : m ≫ q ⟶ z' ≫ t) (x₄ : n ≫ p ⟶ z ≫ m) :
    P.dual n ≫ z ≫ z' ⟶ P.dual n ≫ z ≫ z' :=
  𝟙 _ ⊗≫ P.dual n ◁ y₀ ⊗≫ mate P σ ▷ w ⊗≫ s ◁ mate P y₃ ⊗≫ y₁ ▷ P.dual t ⊗≫
    p ◁ comate P x₂ ⊗≫ comate P x₄ ▷ z' ⊗≫ 𝟙 _

include hcomm hright hleft in
/-- A cycle of mates in the opposite direction has the trace of the old cycle. -/
theorem trace_mateCycleNeg (y₀ : z ≫ z' ⟶ s' ≫ w) (σ : s' ≫ n' ⟶ n ≫ s)
    (y₃ : w ≫ t ⟶ n' ≫ m') (y₁ : s ≫ m' ⟶ p ≫ q) (x₂ : m ≫ q ⟶ z' ≫ t)
    (x₄ : n ≫ p ⟶ z ≫ m) :
    τ (mateCycleNeg P y₀ σ y₃ y₁ x₂ x₄) = τ (𝟙 (n ≫ p ≫ q) ⊗≫ x₄ ▷ q ⊗≫ z ◁ x₂ ⊗≫
      y₀ ▷ t ⊗≫ s' ◁ y₃ ⊗≫ σ ▷ m' ⊗≫ n ◁ y₁ ⊗≫ 𝟙 _) := by
  let X : n ≫ p ≫ q ⟶ (z ≫ z') ≫ t := 𝟙 _ ⊗≫ x₄ ▷ q ⊗≫ z ◁ x₂ ⊗≫ 𝟙 _
  let Y : (z ≫ z') ≫ t ⟶ n ≫ p ≫ q :=
    y₀ ▷ t ≫ (𝟙 ((s' ≫ w) ≫ t) ⊗≫ s' ◁ y₃ ⊗≫ σ ▷ m' ⊗≫ 𝟙 _) ≫ n ◁ y₁
  have h : mateCycleNeg P y₀ σ y₃ y₁ x₂ x₄ = mate P Y ≫ comate P X := by
    rw [mate_natural, mate_paste, comate_paste]
    simp only [mateCycleNeg]
    bicategory
  rw [h, trace_mate_comp_comate P τ hcomm hright hleft, hcomm]
  congr 1
  bicategory

end Mated

section Bent

variable {h₁ h₂ h₃ k₀ k₁ k₂ k₃ g₀ g₁ g₂ g₃ : B} {S₀ : B}
  {Ln : S₀ ⟶ k₀} {Lz : k₀ ⟶ k₁} {Lz' : k₁ ⟶ k₂} {Lp : S₀ ⟶ h₁} {Lm : h₁ ⟶ k₁}
  {Lq : h₁ ⟶ h₂} {Lt : h₂ ⟶ k₂} {Ls : S₀ ⟶ h₃} {Lm' : h₃ ⟶ h₂} {Ln' : h₃ ⟶ k₃}
  {Ls' : k₀ ⟶ k₃} {Lw : k₃ ⟶ k₂}
  {E₀ : k₀ ⟶ g₀} {E₁ : k₁ ⟶ g₁} {E₂ : k₂ ⟶ g₂} {E₃ : k₃ ⟶ g₃}
  {G : S₀ ⟶ g₀} {GM : h₁ ⟶ g₁} {GT : h₂ ⟶ g₂} {G' : h₃ ⟶ g₃}
  {r : g₀ ⟶ g₁} {r' : g₁ ⟶ g₂} {rs : g₀ ⟶ g₃} {rw' : g₃ ⟶ g₂}
  (cn : G ≅ Ln ≫ E₀) (cm : GM ≅ Lm ≫ E₁) (ct : GT ≅ Lt ≫ E₂) (cn' : G' ≅ Ln' ≫ E₃)
  (ξ : Lz ≫ E₁ ≅ E₀ ≫ r) (ξ' : Lz' ≫ E₂ ≅ E₁ ≫ r') (ξs : Ls' ≫ E₃ ≅ E₀ ≫ rs)
  (ξw : Lw ≫ E₂ ≅ E₃ ≫ rw')

/-- The conjugating isomorphism of a bent cycle. -/
def bentCycleIso : G ≫ r ≫ r' ≅ (Ln ≫ Lz ≫ Lz') ≫ E₂ :=
  whiskerRightIso cn _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso Ln ((α_ _ _ _).symm ≪≫
    whiskerRightIso ξ.symm r' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso Lz ξ'.symm ≪≫ (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm

/-- The cycle of bent pieces is conjugate to the whiskered cycle. -/
theorem bentCyclePos_eq (X₄ : Ln ≫ Lz ⟶ Lp ≫ Lm) (X₂ : Lm ≫ Lz' ⟶ Lq ≫ Lt)
    (Y₁ : Lp ≫ Lq ⟶ Ls ≫ Lm') (Y₃ : Lm' ≫ Lt ⟶ Ln' ≫ Lw) (Sl : Ls ≫ Ln' ⟶ Ln ≫ Ls')
    (Y₀ : Ls' ≫ Lw ⟶ Lz ≫ Lz') (y₀ : rs ≫ rw' ⟶ r ≫ r') (σ : Ls ≫ G' ⟶ G ≫ rs)
    (hy₀ : 𝟙 (Ls' ≫ Lw ≫ E₂) ⊗≫ Y₀ ▷ E₂ ⊗≫ Lz ◁ ξ'.hom ⊗≫ ξ.hom ▷ r' ⊗≫
        𝟙 (E₀ ≫ r ≫ r') =
      𝟙 _ ⊗≫ Ls' ◁ ξw.hom ⊗≫ ξs.hom ▷ rw' ⊗≫ E₀ ◁ y₀ ⊗≫ 𝟙 _)
    (hσ : σ = 𝟙 _ ⊗≫ Ls ◁ cn'.hom ⊗≫ Sl ▷ E₃ ⊗≫ Ln ◁ ξs.hom ⊗≫ cn.inv ▷ rs ⊗≫ 𝟙 _) :
    (𝟙 (G ≫ r ≫ r') ⊗≫
      (𝟙 (G ≫ r) ⊗≫ cn.hom ▷ r ⊗≫ Ln ◁ ξ.inv ⊗≫ X₄ ▷ E₁ ⊗≫ Lp ◁ cm.inv) ▷ r' ⊗≫
      Lp ◁ (𝟙 (GM ≫ r') ⊗≫ cm.hom ▷ r' ⊗≫ Lm ◁ ξ'.inv ⊗≫ X₂ ▷ E₂ ⊗≫ Lq ◁ ct.inv) ⊗≫
      Y₁ ▷ GT ⊗≫
      Ls ◁ (𝟙 (Lm' ≫ GT) ⊗≫ Lm' ◁ ct.hom ⊗≫ Y₃ ▷ E₂ ⊗≫ Ln' ◁ ξw.hom ⊗≫ cn'.inv ▷ rw') ⊗≫
      σ ▷ rw' ⊗≫ G ◁ y₀ ⊗≫ 𝟙 (G ≫ r ≫ r')) =
    (bentCycleIso cn ξ ξ').hom ≫
      (𝟙 _ ⊗≫ X₄ ▷ Lz' ⊗≫ Lp ◁ X₂ ⊗≫ Y₁ ▷ Lt ⊗≫ Ls ◁ Y₃ ⊗≫ Sl ▷ Lw ⊗≫ Ln ◁ Y₀ ⊗≫
        𝟙 _) ▷ E₂ ≫ (bentCycleIso cn ξ ξ').inv := by
  subst hσ
  calc
    _ = 𝟙 _ ⊗≫ cn.hom ▷ (r ≫ r') ⊗≫ Ln ◁ ξ.inv ▷ r' ⊗≫
        X₄ ▷ (E₁ ≫ r') ⊗≫ Lp ◁ (cm.inv ≫ cm.hom) ▷ r' ⊗≫ (Lp ≫ Lm) ◁ ξ'.inv ⊗≫
        Lp ◁ X₂ ▷ E₂ ⊗≫ ((Lp ≫ Lq) ◁ ct.inv ≫ Y₁ ▷ GT) ⊗≫ (Ls ≫ Lm') ◁ ct.hom ⊗≫
        Ls ◁ Y₃ ▷ E₂ ⊗≫ (Ls ≫ Ln') ◁ ξw.hom ⊗≫ Ls ◁ (cn'.inv ≫ cn'.hom) ▷ rw' ⊗≫
        Sl ▷ (E₃ ≫ rw') ⊗≫ Ln ◁ ξs.hom ▷ rw' ⊗≫ (cn.inv ▷ (rs ≫ rw') ≫ G ◁ y₀) ⊗≫
        𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ cn.hom ▷ (r ≫ r') ⊗≫ Ln ◁ ξ.inv ▷ r' ⊗≫
        (X₄ ▷ (E₁ ≫ r') ≫ (Lp ≫ Lm) ◁ ξ'.inv) ⊗≫
        Lp ◁ X₂ ▷ E₂ ⊗≫ (Y₁ ▷ (Lt ≫ E₂) ≫ (Ls ≫ Lm') ◁ (ct.inv ≫ ct.hom)) ⊗≫
        Ls ◁ Y₃ ▷ E₂ ⊗≫ ((Ls ≫ Ln') ◁ ξw.hom ≫ Sl ▷ (E₃ ≫ rw')) ⊗≫
        Ln ◁ ξs.hom ▷ rw' ⊗≫ ((Ln ≫ E₀) ◁ y₀ ≫ cn.inv ▷ (r ≫ r')) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id, whisker_exchange Y₁ ct.inv,
        ← whisker_exchange cn.inv y₀]
      bicategory
    _ = 𝟙 _ ⊗≫ cn.hom ▷ (r ≫ r') ⊗≫ Ln ◁ ξ.inv ▷ r' ⊗≫
        ((Ln ≫ Lz) ◁ ξ'.inv ≫ X₄ ▷ (Lz' ≫ E₂)) ⊗≫
        Lp ◁ X₂ ▷ E₂ ⊗≫ Y₁ ▷ (Lt ≫ E₂) ⊗≫
        Ls ◁ Y₃ ▷ E₂ ⊗≫ Sl ▷ (Lw ≫ E₂) ⊗≫
        Ln ◁ (𝟙 (Ls' ≫ Lw ≫ E₂) ⊗≫ Ls' ◁ ξw.hom ⊗≫ ξs.hom ▷ rw' ⊗≫ E₀ ◁ y₀ ⊗≫
          𝟙 (E₀ ≫ r ≫ r')) ⊗≫
        cn.inv ▷ (r ≫ r') ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, ← whisker_exchange X₄ ξ'.inv, whisker_exchange Sl ξw.hom]
      bicategory
    _ = _ := by
      rw [← hy₀]
      simp only [bentCycleIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
      bicategory

/-- The cycle of bent pieces in the opposite direction is conjugate to the whiskered cycle. -/
theorem bentCycleNeg_eq (X₄ : Lp ≫ Lm ⟶ Ln ≫ Lz) (X₂ : Lq ≫ Lt ⟶ Lm ≫ Lz')
    (Y₁ : Ls ≫ Lm' ⟶ Lp ≫ Lq) (Y₃ : Ln' ≫ Lw ⟶ Lm' ≫ Lt) (Sl : Ln ≫ Ls' ⟶ Ls ≫ Ln')
    (Y₀ : Lz ≫ Lz' ⟶ Ls' ≫ Lw) (y₀ : r ≫ r' ⟶ rs ≫ rw') (σ : G ≫ rs ⟶ Ls ≫ G')
    (hy₀ : 𝟙 (E₀ ≫ r ≫ r') ⊗≫ ξ.inv ▷ r' ⊗≫ Lz ◁ ξ'.inv ⊗≫ Y₀ ▷ E₂ ⊗≫
        𝟙 (Ls' ≫ Lw ≫ E₂) =
      𝟙 _ ⊗≫ E₀ ◁ y₀ ⊗≫ ξs.inv ▷ rw' ⊗≫ Ls' ◁ ξw.inv ⊗≫ 𝟙 _)
    (hσ : σ = 𝟙 _ ⊗≫ cn.hom ▷ rs ⊗≫ Ln ◁ ξs.inv ⊗≫ Sl ▷ E₃ ⊗≫ Ls ◁ cn'.inv ⊗≫ 𝟙 _) :
    (𝟙 (G ≫ r ≫ r') ⊗≫ G ◁ y₀ ⊗≫ σ ▷ rw' ⊗≫
      Ls ◁ (𝟙 (G' ≫ rw') ⊗≫ cn'.hom ▷ rw' ⊗≫ Ln' ◁ ξw.inv ⊗≫ Y₃ ▷ E₂ ⊗≫ Lm' ◁ ct.inv) ⊗≫
      Y₁ ▷ GT ⊗≫
      Lp ◁ (𝟙 (Lq ≫ GT) ⊗≫ Lq ◁ ct.hom ⊗≫ X₂ ▷ E₂ ⊗≫ Lm ◁ ξ'.hom ⊗≫ cm.inv ▷ r') ⊗≫
      (𝟙 (Lp ≫ GM) ⊗≫ Lp ◁ cm.hom ⊗≫ X₄ ▷ E₁ ⊗≫ Ln ◁ ξ.hom ⊗≫ cn.inv ▷ r) ▷ r' ⊗≫
      𝟙 (G ≫ r ≫ r')) =
    (bentCycleIso cn ξ ξ').hom ≫
      (𝟙 _ ⊗≫ Ln ◁ Y₀ ⊗≫ Sl ▷ Lw ⊗≫ Ls ◁ Y₃ ⊗≫ Y₁ ▷ Lt ⊗≫ Lp ◁ X₂ ⊗≫ X₄ ▷ Lz' ⊗≫
        𝟙 _) ▷ E₂ ≫ (bentCycleIso cn ξ ξ').inv := by
  subst hσ
  calc
    _ = 𝟙 _ ⊗≫ (G ◁ y₀ ≫ cn.hom ▷ (rs ≫ rw')) ⊗≫ Ln ◁ ξs.inv ▷ rw' ⊗≫
        (Sl ▷ (E₃ ≫ rw')) ⊗≫ Ls ◁ (cn'.inv ≫ cn'.hom) ▷ rw' ⊗≫ (Ls ≫ Ln') ◁ ξw.inv ⊗≫
        Ls ◁ Y₃ ▷ E₂ ⊗≫ ((Ls ≫ Lm') ◁ ct.inv ≫ Y₁ ▷ GT) ⊗≫ (Lp ≫ Lq) ◁ ct.hom ⊗≫
        Lp ◁ X₂ ▷ E₂ ⊗≫ (Lp ≫ Lm) ◁ ξ'.hom ⊗≫ Lp ◁ (cm.inv ≫ cm.hom) ▷ r' ⊗≫
        X₄ ▷ (E₁ ≫ r') ⊗≫ Ln ◁ ξ.hom ▷ r' ⊗≫ cn.inv ▷ (r ≫ r') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (cn.hom ▷ (r ≫ r') ≫ (Ln ≫ E₀) ◁ y₀) ⊗≫ Ln ◁ ξs.inv ▷ rw' ⊗≫
        (Sl ▷ (E₃ ≫ rw') ≫ (Ls ≫ Ln') ◁ ξw.inv) ⊗≫
        Ls ◁ Y₃ ▷ E₂ ⊗≫ (Y₁ ▷ (Lt ≫ E₂) ≫ (Lp ≫ Lq) ◁ (ct.inv ≫ ct.hom)) ⊗≫
        Lp ◁ X₂ ▷ E₂ ⊗≫ ((Lp ≫ Lm) ◁ ξ'.hom ≫ X₄ ▷ (E₁ ≫ r')) ⊗≫
        Ln ◁ ξ.hom ▷ r' ⊗≫ cn.inv ▷ (r ≫ r') ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id, whisker_exchange Y₁ ct.inv,
        whisker_exchange cn.hom y₀]
      bicategory
    _ = 𝟙 _ ⊗≫ cn.hom ▷ (r ≫ r') ⊗≫
        Ln ◁ (𝟙 (E₀ ≫ r ≫ r') ⊗≫ E₀ ◁ y₀ ⊗≫ ξs.inv ▷ rw' ⊗≫ Ls' ◁ ξw.inv ⊗≫
          𝟙 (Ls' ≫ Lw ≫ E₂)) ⊗≫
        Sl ▷ (Lw ≫ E₂) ⊗≫ Ls ◁ Y₃ ▷ E₂ ⊗≫ Y₁ ▷ (Lt ≫ E₂) ⊗≫ Lp ◁ X₂ ▷ E₂ ⊗≫
        (X₄ ▷ (Lz' ≫ E₂) ≫ (Ln ≫ Lz) ◁ ξ'.hom) ⊗≫
        Ln ◁ ξ.hom ▷ r' ⊗≫ cn.inv ▷ (r ≫ r') ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, ← whisker_exchange Sl ξw.inv, whisker_exchange X₄ ξ'.hom]
      bicategory
    _ = _ := by
      rw [← hy₀]
      simp only [bentCycleIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
      bicategory

end Bent

end DouglasReutter.Reorder
