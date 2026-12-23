/-
Families of oriented bordisms over the unit box.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Proofs.Rescale
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.AdditionalLemmas.PBordSegal.SmoothHomotopy

/-!
# Families of bordisms over the unit box

The bordisms over a single box can be scaled to the unit box, in families and together with their
isomorphisms.  This does not change the space of bordisms up to weak equivalence.

## Main definitions

* `HigherBord.unitKind n d`: the families of oriented bordisms over the unit box.
* `HigherBord.unitKind.scale`: the families over any box and their isomorphisms, scaled.

## Main results

* `HigherBord.unitKind.isWeakEquivalence_scale`
-/

open CategoryTheory Opposite Simplicial Set HigherCat
open TangleGeneral.Generation (BoxMove)

noncomputable section

namespace HigherBord

variable {r n d l m N N' : ℕ}

variable (n d) in
/-- The families of oriented bordisms over the unit box. -/
def unitKind : FamilyKind n d (fun _ => 0) (Fin n) SignType where
  Mem σ f := (orientedKind n fun _ => 0).Mem σ f ∧ σ.I = fun _ => .const 0 _ 0 1 zero_lt_one
  spatial hf e := ⟨(orientedKind n fun _ => 0).spatial hf.1 e,
    (congrArg (fun I i => (I i).spatial e) hf.2 :)⟩

/-- The scaling of the heights that moves the intervals `I` towards the unit interval, as far as the
function `τ` says. -/
def unitMove (I : Fin d → IntSimplex 0 l) {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) :
    BoxMove d l :=
  .zoom (fun i s => Real.smoothTransition (τ s) * (I i).a 0 s)
    (fun i s => (1 - Real.smoothTransition (τ s)) +
      Real.smoothTransition (τ s) * ((I i).b 0 s - (I i).a 0 s))
    (fun i => (hτ.comp_contDiff Real.smoothTransition.contDiff).mul ((I i).smooth_a 0))
    (fun i => ((ExtSimplex.isSmooth_const 1).sub
      (hτ.comp_contDiff Real.smoothTransition.contDiff)).add
        ((hτ.comp_contDiff Real.smoothTransition.contDiff).mul
          (((I i).smooth_b 0).sub ((I i).smooth_a 0))))
    fun i s => by
      have h₀ := Real.smoothTransition.nonneg (τ s)
      have h₁ := Real.smoothTransition.le_one (τ s)
      have h₂ := sub_pos.2 ((I i).lt 0 s)
      rcases h₁.eq_or_lt with h | h
      · rw [h, sub_self, zero_add, one_mul]
        exact h₂
      · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg h₀ h₂.le)

theorem unitMove_zero (I : Fin d → IntSimplex 0 l) (i : Fin d) (s : ExtSimplex l) (t : ℝ) :
    (unitMove I (ExtSimplex.isSmooth_const 0)).toFun i s t = t := by
  simp [unitMove, BoxMove.zoom]

theorem unitMove_one (I : Fin d → IntSimplex 0 l) (i : Fin d) (s : ExtSimplex l) (t : ℝ) :
    (unitMove I (ExtSimplex.isSmooth_const 1)).toFun i s t =
      (I i).a 0 s + ((I i).b 0 s - (I i).a 0 s) * t := by
  simp [unitMove, BoxMove.zoom]

theorem intervals_unitMove_one (I : Fin d → IntSimplex 0 l) :
    (unitMove I (ExtSimplex.isSmooth_const 1)).intervals I =
      fun _ => .const 0 _ 0 1 zero_lt_one := by
  have key : ∀ i s t u, (I i).a 0 s + ((I i).b 0 s - (I i).a 0 s) * u = t →
      (unitMove I (ExtSimplex.isSmooth_const 1)).inv i s t = u := fun i s t u h =>
    (BoxMove.strictMono _ i s).injective
      ((BoxMove.toFun_inv _ i s t).trans (h.symm.trans (unitMove_one I i s u).symm))
  refine funext fun i => IntSimplex.ext (funext fun j => funext fun s => ?_)
    (funext fun j => funext fun s => ?_)
  · rw [Fin.fin_one_eq_zero j]
    exact key i s _ 0 (by ring)
  · rw [Fin.fin_one_eq_zero j]
    exact key i s _ 1 (by ring)

theorem moveChainPoint_eq_self {ν Y : Type} {m : BoxMove d l} (h : ∀ i s t, m.toFun i s t = t)
    (z : ChainPoint ν Y d N l) : moveChainPoint m z = z := by
  refine Prod.ext (Prod.ext (funext fun i => Prod.ext (Prod.ext rfl (funext fun j => h _ _ _))
    (funext fun a => Prod.ext rfl (funext fun j => ?_))) rfl) rfl
  have h' : m.toFun j z.1.2 = id := funext fun t => h _ _ _
  change deriv (m.toFun j z.1.2) _ * _ = _
  rw [h', deriv_id, one_mul]

theorem FamilyKind.Chain.move_eq_self (p : (orientedKind n fun _ : Fin d => 0).Chain N l)
    {m : BoxMove d l} (h : ∀ i s t, m.toFun i s t = t) : p.move m = p := by
  have h' : ∀ i s t, m.inv i s t = t := fun i s t =>
    (h i s _).symm.trans (m.toFun_inv i s t)
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.ext (funext fun j => funext fun s => ?_)
    (funext fun j => funext fun s => ?_)) (Set.ext fun z => ?_))
  · exact h' i s _
  · exact h' i s _
  · exact iff_of_eq (congrArg (· ∈ p.1.2) (moveChainPoint_eq_self h z))

namespace unitKind

/-- The families over the unit box among all families over a single box. -/
def incl (p : (unitKind n d).Chain N l) : (orientedKind n fun _ : Fin d => 0).Chain N l :=
  ⟨p.1, by
    obtain ⟨r, σ, f, φ, φ', hf, hφ, hI, hG⟩ := p.2
    exact ⟨r, σ, f, φ, φ', hf.1, hφ, hI, hG⟩⟩

theorem intervals_eq (p : (unitKind n d).Chain N l) :
    p.1.1 = fun _ => .const 0 _ 0 1 zero_lt_one := by
  obtain ⟨r, σ, f, φ, φ', hf, hφ, hI, hG⟩ := p.2
  exact hI.symm.trans hf.2

/-- A chain of isomorphisms over the unit box. -/
def ofIntervals (p : (orientedKind n fun _ : Fin d => 0).Chain N l)
    (h : p.1.1 = fun _ => .const 0 _ 0 1 zero_lt_one) : (unitKind n d).Chain N l :=
  ⟨p.1, by
    obtain ⟨r, σ, f, φ, φ', hf, hφ, hI, hG⟩ := p.2
    exact ⟨r, σ, f, φ, φ', ⟨hf, hI.trans h⟩, hφ, hI, hG⟩⟩

/-- A chain of isomorphisms over a single box, scaled to the unit box. -/
def scaleChain (p : (orientedKind n fun _ : Fin d => 0).Chain N l) : (unitKind n d).Chain N l :=
  ofIntervals (p.move (unitMove p.1.1 (ExtSimplex.isSmooth_const 1)))
    (intervals_unitMove_one p.1.1)

theorem scaleChain_pull (p : (orientedKind n fun _ : Fin d => 0).Chain N l)
    (α : Fin (N' + 1) → Fin (N + 1)) : (scaleChain p).pull α = scaleChain (p.pull α) :=
  Subtype.ext (congrArg Subtype.val
    (p.move_pull (unitMove p.1.1 (ExtSimplex.isSmooth_const 1)) α) :)

theorem scaleChain_incl (p : (unitKind n d).Chain N l) : scaleChain (incl p) = p := by
  have h := intervals_eq p
  refine Subtype.ext (Prod.ext ((intervals_unitMove_one _).trans h.symm) (Set.ext fun z => ?_))
  change moveChainPoint (unitMove p.1.1 (ExtSimplex.isSmooth_const 1)) z ∈ p.1.2 ↔ _
  rw [moveChainPoint_eq_self fun i s t => ?_]
  rw [unitMove_one, h]
  simp [IntSimplex.const]

variable (n d) in
/-- The families over a single box and their isomorphisms, scaled to the unit box. -/
def scale : (orientedKind n fun _ : Fin d => 0).nerve ⟶ (unitKind n d).nerve where
  app N :=
    { app l := TypeCat.ofHom scaleChain
      naturality _ _ _ := rfl }
  naturality N N' α := by
    ext l p : 4
    exact (scaleChain_pull p α.unop.toOrderHom).symm

/-- **Scaling to the unit box** is a weak equivalence of the spaces of bordisms. -/
theorem isWeakEquivalence_scale : IsWeakEquivalence ((scale n d).app (op ⦋0⦌)) := by
  let i : (unitKind n d).nerve.obj (op ⦋0⦌) ⟶
      (orientedKind n fun _ : Fin d => 0).nerve.obj (op ⦋0⦌) :=
    { app l := TypeCat.ofHom incl
      naturality _ _ _ := rfl }
  refine isWeakEquivalence_of_homotopyInverse _ i ?_ ?_
  · refine (AdditionalLemmas.PBordSegal.mk_eq_mk_of_smooth
      (A := (orientedKind n fun _ : Fin d => 0).nerve.obj (op ⦋0⦌))
      (B := (orientedKind n fun _ : Fin d => 0).nerve.obj (op ⦋0⦌))
      (fun {L} p τ hτ => FamilyKind.Chain.move p (unitMove p.1.1 hτ)) (fun θ p τ hτ => rfl)
      (fun p => FamilyKind.Chain.move_eq_self p (unitMove_zero p.1.1)) fun p => rfl).symm
  · refine congrArg HomotopyClass.mk ?_
    exact NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun p => scaleChain_incl p)

end unitKind

end HigherBord
