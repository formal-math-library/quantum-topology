/-
The invertible endomorphism fixed by the loops in a composite of halves.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.IdempotentSplitting
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The invariant endomorphism of a boundary

Let a finite group act on an endofunctor `N` of a boundary, as loops of halves act on their
composite, permuting simply transitively the components of its value at a generator, and let its
order be invertible in the field. The average of the actions is an idempotent, whose image is an
endofunctor with a transformation into `N` fixed by all the actions. At the generator it is one
component; so when that component is the translate of the generator by an invertible object the
endofunctor is invertible. So a lift of a line to a central object exists without any choice
of commutations.

* `FusionFieldTheory.Boundary.exists_invariant`: the image of the average.
* `FusionFieldTheory.Boundary.exists_invertible_invariant`: it is invertible.
-/

noncomputable section

open CategoryTheory Limits TensorCat TensorCat.FinBimodCat MonoidalCategory
open scoped Bicategory CategoryTheory.MonoidalCategory.MonoidalRightAction

namespace FusionFieldTheory.Boundary

universe w v' u₀

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k} {c : FinBimodCat k A B}

section Translate

variable {V : Type u₀} [Category.{v'} V] [MonoidalCategory V] (ι : V ⥤ B.carrier) [ι.Monoidal]
  (o : c.carrier) [(ι ⋙ MonoidalRightAction.actionLeft B.carrier o).IsEquivalence]

/-- An endofunctor that translates a generator by an invertible object is invertible. -/
theorem exists_inverse_of_generator (j : c ⟶ c) (L : V) [(tensorLeft L).IsEquivalence]
    (e : j.toFunctor.obj o ≅ o ⊙ᵣ ι.obj L) :
    ∃ j' : c ⟶ c, Nonempty (j ≫ j' ≅ 𝟙 c) ∧ Nonempty (j' ≫ j ≅ 𝟙 c) := by
  let F := ι ⋙ MonoidalRightAction.actionLeft B.carrier o
  let i : F ⋙ j.toFunctor ≅ tensorLeft L ⋙ F := NatIso.ofComponents
    (fun a => (Functor.RightLinear.μᵣIso j.toFunctor o (ι.obj a)).symm ≪≫
      ((MonoidalRightAction.actionRight c.carrier (ι.obj a)).mapIso e) ≪≫
      (MonoidalRightAction.actionAssocIso o (ι.obj L) (ι.obj a)).symm ≪≫
      (MonoidalRightAction.actionLeft B.carrier o).mapIso (Functor.Monoidal.μIso ι L a))
    fun {a b} f => by
      change j.toFunctor.map (o ⊴ᵣ ι.map f) ≫ Functor.OplaxRightLinear.δᵣ j.toFunctor o (ι.obj b) ≫
          e.hom ⊵ᵣ ι.obj b ≫ (MonoidalRightAction.actionAssocIso o (ι.obj L) (ι.obj b)).inv ≫
            o ⊴ᵣ Functor.LaxMonoidal.μ ι L b =
        (Functor.OplaxRightLinear.δᵣ j.toFunctor o (ι.obj a) ≫ e.hom ⊵ᵣ ι.obj a ≫
          (MonoidalRightAction.actionAssocIso o (ι.obj L) (ι.obj a)).inv ≫
            o ⊴ᵣ Functor.LaxMonoidal.μ ι L a) ≫ o ⊴ᵣ ι.map (L ◁ f)
      rw [Functor.OplaxRightLinear.δᵣ_naturality_right_assoc,
        MonoidalRightAction.action_exchange_assoc]
      simp only [Category.assoc]
      rw [MonoidalRightAction.action_actionHomRight]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← MonoidalRightAction.actionHomRight_comp, Functor.LaxMonoidal.μ_natural_right,
        MonoidalRightAction.actionHomRight_comp]
  have : (F ⋙ j.toFunctor).IsEquivalence := Functor.isEquivalence_of_iso i.symm
  exact exists_inverse_of_isEquivalence j (Functor.isEquivalence_of_comp_left F j.toFunctor)

end Translate

variable {G : Type*} [Group G] [Fintype G] {N : c ⟶ c} (a : G → (N ⟶ N)) [∀ g, IsIso (a g)]
  {o : c.carrier} (S : G → c.carrier) (p : ∀ g, N.toFunctor.obj o ⟶ S g)
  (q : ∀ g, S g ⟶ N.toFunctor.obj o) (hsum : ∑ g, p g ≫ q g = 𝟙 (N.toFunctor.obj o))
  (hid : ∀ g, q g ≫ p g = 𝟙 (S g)) (horth : ∀ g h, g ≠ h → q g ≫ p h = 0)
  (hzero : ∀ g h, h ≠ 1 → q h ≫ (a g).1.app o ≫ p g = 0)
  (hmul : ∀ g h, a h ≫ a g = a (g * h))
  [IsSemisimple c.carrier] (hG : (Fintype.card G : k) ≠ 0) [∀ g, Simple (S g)]

include hsum hid horth hzero hmul hG in
/-- **The invariant.** Some endofunctor has a transformation into `N` fixed by all the actions,
non-zero at the generator, where it is the component at the unit. -/
theorem exists_invariant :
    ∃ (j : c ⟶ c) (θ : j ⟶ N), θ.1.app o ≠ 0 ∧ (∀ g, θ ≫ a g = θ) ∧
      Nonempty (j.toFunctor.obj o ≅ S 1) := by
  classical
  have : HasKernels c.carrier := by
    obtain ⟨b, hb⟩ := c.isFiniteAbelian.abelian
    have key : ∀ (P : Preadditive c.carrier), b.toPreadditive = P →
        letI := P; HasKernels c.carrier := fun P h => by subst h; exact @Abelian.has_kernels _ _ b
    exact key _ hb
  have ha1 : a 1 = 𝟙 N := by
    rw [← cancel_mono (a 1), Category.id_comp, hmul, one_mul]
  have happ : ∀ g h, (a h).1.app o ≫ (a g).1.app o = (a (g * h)).1.app o := fun g h =>
    congrArg (fun σ => σ.1.app o) (hmul g h)
  have happ1 : (a 1).1.app o = 𝟙 _ := congrArg (fun σ => σ.1.app o) ha1
  let t : ∀ g, S 1 ⟶ S g := fun g => q 1 ≫ (a g).1.app o ≫ p g
  have ht : ∀ g, (a g).1.app o ≫ p g = p 1 ≫ t g := fun g => by
    conv_lhs => rw [← Category.id_comp ((a g).1.app o ≫ p g), ← hsum, Preadditive.sum_comp]
    rw [Finset.sum_eq_single 1 (fun h _ hh => by rw [Category.assoc, hzero g h hh, comp_zero])
      fun h => absurd (Finset.mem_univ _) h, Category.assoc]
  have hp : ∀ g, (a g⁻¹).1.app o ≫ p 1 ≫ t g = p g := fun g => by
    rw [← ht g, ← Category.assoc, happ, mul_inv_cancel, happ1]
    exact Category.id_comp _
  have hti : ∀ g, IsIso (t g) := fun g => isIso_of_hom_simple fun h0 => id_nonzero _ (by
    rw [← hid g, ← hp g, h0]
    simp)
  have hz : ∀ g, g ≠ 1 → q 1 ≫ (a g).1.app o ≫ p 1 = 0 := fun g hg => by
    have := hti g⁻¹
    rw [← cancel_mono (t g⁻¹), Category.assoc, Category.assoc, zero_comp]
    have h := hp g⁻¹
    rw [inv_inv] at h
    rw [h]
    exact horth _ _ fun e => hg (inv_eq_one.1 e.symm)
  -- the average
  let e : N ⟶ N := (Fintype.card G : k)⁻¹ • ∑ g, a g
  have hea : ∀ h, e ≫ a h = e := fun h => by
    simp only [e, Linear.smul_comp, Preadditive.sum_comp, hmul]
    exact congrArg ((Fintype.card G : k)⁻¹ • ·)
      (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => rfl)
  have he : e ≫ e = e := by
    conv_lhs => arg 2; simp only [e]
    rw [Linear.comp_smul, Preadditive.comp_sum]
    simp only [hea, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hG, one_smul]
  obtain ⟨j, θ, r, hθr, hrθ⟩ := exists_splitting_of_idempotent N e he
  have hθ : ∀ g, θ ≫ a g = θ := fun g => by
    have hθe : θ ≫ e = θ := by rw [← hrθ, reassoc_of% hθr]
    rw [← hθe, Category.assoc, hea]
  let x : j.toFunctor.obj o ⟶ N.toFunctor.obj o := θ.1.app o
  have hxa : ∀ g, x ≫ (a g).1.app o = x := fun g => congrArg (fun σ => σ.1.app o) (hθ g)
  have hx : ∀ g, x ≫ p g = (x ≫ p 1) ≫ t g := fun g => by
    conv_lhs => rw [← hxa g]
    rw [Category.assoc, ht, Category.assoc]
  have : Mono x := (IsSplitMono.mk' ⟨r.1.app o, congrArg (fun σ => σ.1.app o) hθr⟩).mono
  have hm : Mono (x ≫ p 1) := Preadditive.mono_of_cancel_zero _ fun {Z} y hy => by
    refine zero_of_comp_mono x ?_
    rw [← Category.comp_id (y ≫ x), ← hsum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [← Category.assoc, Category.assoc y, hx, ← Category.assoc, hy, zero_comp, zero_comp]
  have he1 : q 1 ≫ e.1.app o ≫ p 1 = (Fintype.card G : k)⁻¹ • 𝟙 _ := by
    have happ : e.1.app o = (Fintype.card G : k)⁻¹ • ∑ g, (a g).1.app o := by
      let ev : (N ⟶ N) →+ (N.toFunctor.obj o ⟶ N.toFunctor.obj o) :=
        AddMonoidHom.mk' (fun σ => σ.1.app o) fun _ _ => rfl
      exact congrArg ((Fintype.card G : k)⁻¹ • ·) (map_sum ev a Finset.univ)
    rw [happ, Linear.smul_comp, Linear.comp_smul, Preadditive.sum_comp, Preadditive.comp_sum,
      Finset.sum_eq_single 1 (fun g _ hg => hz g hg) fun h => absurd (Finset.mem_univ _) h,
      happ1]
    simp [hid]
  have hrx : r.1.app o ≫ x = e.1.app o := congrArg (fun σ => σ.1.app o) hrθ
  have : IsSplitEpi (x ≫ p 1) := IsSplitEpi.mk' ⟨(Fintype.card G : k) • (q 1 ≫ r.1.app o), by
    rw [Linear.smul_comp, Category.assoc, reassoc_of% hrx, he1, smul_smul, mul_inv_cancel₀ hG,
      one_smul]⟩
  have := isIso_of_mono_of_isSplitEpi (x ≫ p 1)
  refine ⟨j, θ, fun h0 => id_nonzero (S 1) ?_, hθ, ⟨asIso (x ≫ p 1)⟩⟩
  have hx0 : x ≫ p 1 = 0 := by rw [show x = 0 from h0, zero_comp]
  rw [← IsIso.inv_hom_id (x ≫ p 1)]
  exact (congrArg (inv (x ≫ p 1) ≫ ·) hx0).trans comp_zero

include hsum hid horth hzero hmul hG in
/-- **The invertible invariant.** When the component at the unit is the translate of the generator
by an invertible object, the invariant is invertible. -/
theorem exists_invertible_invariant {V : Type u₀} [Category.{v'} V] [MonoidalCategory V]
    (F : V ⥤ B.carrier) [F.Monoidal]
    [(F ⋙ MonoidalRightAction.actionLeft B.carrier o).IsEquivalence] (L : V)
    [(tensorLeft L).IsEquivalence] (eL : S 1 ≅ o ⊙ᵣ F.obj L) :
    ∃ (j j' : c ⟶ c) (θ : j ⟶ N), Nonempty (j ≫ j' ≅ 𝟙 c) ∧ Nonempty (j' ≫ j ≅ 𝟙 c) ∧
      θ.1.app o ≠ 0 ∧ (∀ g, θ ≫ a g = θ) ∧
      Nonempty (j.toFunctor.obj o ≅ o ⊙ᵣ F.obj L) := by
  obtain ⟨j, θ, hne, hθ, ⟨e⟩⟩ := exists_invariant a S p q hsum hid horth hzero hmul hG
  obtain ⟨j', h, h'⟩ := exists_inverse_of_generator F o j L (e ≪≫ eL)
  exact ⟨j, j', θ, h, h', hne, hθ, ⟨e ≪≫ eL⟩⟩

end FusionFieldTheory.Boundary
