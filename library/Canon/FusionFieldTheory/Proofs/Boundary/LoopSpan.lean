/-
The actions of loops span the endomorphisms of a composite of halves.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.InvariantEndomorphism
import Canon.Lemmas.FusionFieldTheory.Boundary.GeneratorLines
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularTranslations
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The actions of loops span

Let a finite group `G` act on an endofunctor `N` of a boundary as loops of halves act on their
composite, permuting simply transitively simple components of its value at an object `o`. The
components of the actions show that they are linearly independent; so when the transformations
of `N` inject linearly in a quotient of `G → k`, the actions span them.

* `FusionFieldTheory.Boundary.linearIndependent_loops`: the actions are independent.
* `FusionFieldTheory.Boundary.exists_eq_sum_smul_loops`: **the actions span.**
* `FusionFieldTheory.Boundary.exists_eq_sum_smul_loops_of_adjunction`: **they span on halves**
  whose first half has a left adjoint.
* `FusionFieldTheory.Boundary.exists_eq_smul_of_simple`: morphisms of simple objects with scalar
  endomorphisms lie on one line.
-/

noncomputable section

open CategoryTheory Limits TensorCat TensorCat.FinBimodCat MonoidalCategory
open scoped Bicategory CategoryTheory.MonoidalCategory.MonoidalRightAction

namespace FusionFieldTheory.Boundary

universe w v u

/-- Morphisms from a simple object with scalar endomorphisms to a simple object are the multiples
of one of them. -/
theorem exists_eq_smul_of_simple {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [HasKernels C] {X Y : C} [Simple X] [Simple Y]
    (hX : ∀ e : X ⟶ X, ∃ r : k, e = r • 𝟙 X) : ∃ f₀ : X ⟶ Y, ∀ f, ∃ r : k, f = r • f₀ := by
  by_cases h : ∃ f₀ : X ⟶ Y, f₀ ≠ 0
  · obtain ⟨f₀, hf₀⟩ := h
    have := isIso_of_hom_simple hf₀
    refine ⟨f₀, fun f => ?_⟩
    obtain ⟨r, hr⟩ := hX (f ≫ inv f₀)
    exact ⟨r, by rw [← cancel_mono (inv f₀), hr, Linear.smul_comp, IsIso.hom_inv_id]⟩
  · push Not at h
    exact ⟨0, fun f => ⟨0, by rw [h f, zero_smul]⟩⟩

section Actions

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k} {c : FinBimodCat k A B}
  {G : Type*} [Group G] [Fintype G] {N : c ⟶ c} (a : G → (N ⟶ N)) [∀ g, IsIso (a g)]
  {o : c.carrier} (S : G → c.carrier) (p : ∀ g, N.toFunctor.obj o ⟶ S g)
  (q : ∀ g, S g ⟶ N.toFunctor.obj o) (hsum : ∑ g, p g ≫ q g = 𝟙 (N.toFunctor.obj o))
  (hid : ∀ g, q g ≫ p g = 𝟙 (S g)) (horth : ∀ g h, g ≠ h → q g ≫ p h = 0)
  (hzero : ∀ g h, h ≠ 1 → q h ≫ (a g).1.app o ≫ p g = 0)
  (hmul : ∀ g h, a h ≫ a g = a (g * h)) [∀ g, Simple (S g)]

include hsum hid horth hzero hmul in
/-- Actions permuting simply transitively simple components at an object are linearly
independent. -/
theorem linearIndependent_loops : LinearIndependent k a := by
  classical
  have : HasKernels c.carrier := by
    obtain ⟨b, hb⟩ := c.isFiniteAbelian.abelian
    have key : ∀ (P : Preadditive c.carrier), b.toPreadditive = P →
        letI := P; HasKernels c.carrier := fun P h => by subst h; exact @Abelian.has_kernels _ _ b
    exact key _ hb
  have ha1 : (a 1).1.app o = 𝟙 _ := congrArg (fun σ => σ.1.app o) (show a 1 = 𝟙 N by
    rw [← cancel_mono (a 1), Category.id_comp, hmul, one_mul])
  have happ : ∀ g h, (a h).1.app o ≫ (a g).1.app o = (a (g * h)).1.app o := fun g h =>
    congrArg (fun σ => σ.1.app o) (hmul g h)
  let t : ∀ g, S 1 ⟶ S g := fun g => q 1 ≫ (a g).1.app o ≫ p g
  have ht : ∀ g, (a g).1.app o ≫ p g = p 1 ≫ t g := fun g => by
    conv_lhs => rw [← Category.id_comp ((a g).1.app o ≫ p g), ← hsum, Preadditive.sum_comp]
    rw [Finset.sum_eq_single 1 (fun h _ hh => by rw [Category.assoc, hzero g h hh, comp_zero])
      fun h => absurd (Finset.mem_univ _) h, Category.assoc]
  have hback : ∀ g, (a g⁻¹).1.app o ≫ p 1 ≫ t g = p g := fun g => by
    rw [← ht g, ← Category.assoc, happ, mul_inv_cancel, ha1]
    exact Category.id_comp _
  have hne : ∀ g, t g ≠ 0 := fun g h0 => id_nonzero (S g) (by
    rw [← hid g, ← hback g, h0]
    simp)
  have hoff : ∀ f, f ≠ 1 → q 1 ≫ (a f).1.app o ≫ p 1 = 0 := fun f hf => by
    have := isIso_of_hom_simple (hne f⁻¹)
    rw [← cancel_mono (t f⁻¹), Category.assoc, Category.assoc, zero_comp]
    have h := hback f⁻¹
    rw [inv_inv] at h
    rw [h]
    exact horth _ _ fun e => hf (inv_eq_one.1 e.symm)
  have hgh : ∀ g h, g ≠ h → q 1 ≫ (a g).1.app o ≫ p h = 0 := fun g h hgh => by
    rw [← hback h, ← Category.assoc ((a g).1.app o), happ]
    have := hoff (h⁻¹ * g) fun e => hgh (inv_mul_eq_one.1 e).symm
    rw [← Category.assoc, ← Category.assoc, Category.assoc (q 1), this, zero_comp]
  refine Fintype.linearIndependent_iff.2 fun r hr h => ?_
  let ev : (N ⟶ N) →ₗ[k] (S 1 ⟶ S h) :=
    { toFun := fun σ => q 1 ≫ σ.1.app o ≫ p h
      map_add' := fun σ τ => by
        rw [show (σ + τ).1.app o = σ.1.app o + τ.1.app o from rfl, Preadditive.add_comp,
          Preadditive.comp_add]
      map_smul' := fun x σ => by
        rw [show (x • σ).1.app o = x • σ.1.app o from rfl, Linear.smul_comp, Linear.comp_smul]
        rfl }
  have h0 : ∑ g, r g • ev (a g) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg ev hr
  rw [Finset.sum_eq_single h (fun g _ hg => by rw [show ev (a g) = 0 from hgh g h hg, smul_zero])
    fun h' => absurd (Finset.mem_univ _) h'] at h0
  exact (smul_eq_zero.1 h0).resolve_right (hne h)

include hsum hid horth hzero hmul in
/-- **The actions span.** If moreover the transformations of `N` inject linearly in a quotient of
`G → k`, every one is a combination of the actions. -/
theorem exists_eq_sum_smul_loops {W : Type*} [AddCommGroup W] [Module k W]
    (D : (N ⟶ N) →ₗ[k] W) (hD : Function.Injective D) (T : (G → k) →ₗ[k] W)
    (hT : Function.Surjective T) (φ : N ⟶ N) : ∃ r : G → k, φ = ∑ g, r g • a g := by
  obtain ⟨s, hs⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hT)
  have hsi : Function.Injective s := fun x y h => by
    simpa only [← LinearMap.comp_apply, hs, LinearMap.id_apply] using congrArg T h
  let C : (G → k) →ₗ[k] (N ⟶ N) := Fintype.linearCombination k a
  have hC : Function.Injective C := (linearIndependent_loops a S p q hsum hid horth hzero
    hmul).fintypeLinearCombination_injective
  obtain ⟨r, hr⟩ := LinearMap.injective_iff_surjective.1
    (show Function.Injective (s ∘ₗ D ∘ₗ C) from hsi.comp (hD.comp hC)) (s (D φ))
  exact ⟨r, (hD (hsi hr)).symm⟩

end Actions

section Halves

open TensorCat.FinTensorCat (vect)

variable {k : Type w} [Field k] {E : FinTensorCat.{w, w, w + 1} k} {c : FinBimodCat k (vect k) E}
  {u : c ⟶ vectRegular E} {u' L : vectRegular E ⟶ c} (adj : Bicategory.Adjunction L u)
  {G : Type*} [Group G] [Fintype G] (a : G → (u ≫ u' ⟶ u ≫ u')) [∀ g, IsIso (a g)]
  {o : c.carrier} (S : G → c.carrier) (p : ∀ g, (u ≫ u').toFunctor.obj o ⟶ S g)
  (q : ∀ g, S g ⟶ (u ≫ u').toFunctor.obj o)
  (hsum : ∑ g, p g ≫ q g = 𝟙 ((u ≫ u').toFunctor.obj o))
  (hid : ∀ g, q g ≫ p g = 𝟙 (S g)) (horth : ∀ g h, g ≠ h → q g ≫ p h = 0)
  (hzero : ∀ g h, h ≠ 1 → q h ≫ (a g).1.app o ≫ p g = 0)
  (hmul : ∀ g h, a h ≫ a g = a (g * h)) [∀ g, Simple (S g)]

include adj hsum hid horth hzero hmul in
/-- **The actions span on halves.** If the first half has a left adjoint whose value at the unit is
the object moved by `e₀`, the transformations of the composite are morphisms into the moved
components from the value at the unit of the second half; so, when these lie on lines, they are
the combinations of the actions. -/
theorem exists_eq_sum_smul_loops_of_adjunction (e₀ : E.carrier)
    (eL : L.toFunctor.obj (𝟙_ E.carrier) ≅ o ⊙ᵣ e₀) [Simple (u'.toFunctor.obj (𝟙_ E.carrier))]
    (hend : ∀ e : u'.toFunctor.obj (𝟙_ E.carrier) ⟶ u'.toFunctor.obj (𝟙_ E.carrier),
      ∃ r : k, e = r • 𝟙 _)
    [∀ g, Simple (S g ⊙ᵣ e₀)] (φ : u ≫ u' ⟶ u ≫ u') : ∃ r : G → k, φ = ∑ g, r g • a g := by
  have : HasKernels c.carrier := by
    obtain ⟨b, hb⟩ := c.isFiniteAbelian.abelian
    have key : ∀ (P : Preadditive c.carrier), b.toPreadditive = P →
        letI := P; HasKernels c.carrier := fun P h => by subst h; exact @Abelian.has_kernels _ _ b
    exact key _ hb
  choose f₀ hf₀ using fun g => exists_eq_smul_of_simple (Y := S g ⊙ᵣ e₀) hend
  let N : c.carrier ⥤ c.carrier := (u ≫ u').toFunctor
  let _ : N.RightLinear E.carrier := (u ≫ u').rightLinear
  let m : N.obj (L.toFunctor.obj (𝟙_ E.carrier)) ≅ N.obj o ⊙ᵣ e₀ :=
    N.mapIso eL ≪≫ (Functor.RightLinear.μᵣIso N o e₀).symm
  let R := MonoidalRightAction.actionRight c.carrier e₀
  let ev : (u ≫ u' ⟶ u ≫ u') → (u'.toFunctor.obj (𝟙_ E.carrier) ⟶
      N.obj (L.toFunctor.obj (𝟙_ E.carrier))) :=
    fun σ => (adj.homEquiv₁.symm σ).1.app (𝟙_ E.carrier)
  have hadd : ∀ σ τ, ev (σ + τ) = ev σ + ev τ := fun σ τ => by
    have hw : L ◁ (σ + τ) = L ◁ σ + L ◁ τ := (Bicategory.precomp _ L).map_add (f := σ) (g := τ)
    have h : adj.homEquiv₁.symm (σ + τ) = adj.homEquiv₁.symm σ + adj.homEquiv₁.symm τ := by
      simp only [Bicategory.Adjunction.homEquiv₁_symm_apply, hw, Preadditive.comp_add]
    exact congrArg (fun t => t.1.app (𝟙_ E.carrier)) h
  have hsmul : ∀ (x : k) σ, ev (x • σ) = x • ev σ := fun x σ => by
    have hw : L ◁ (x • σ) = x • L ◁ σ := (Bicategory.precomp _ L).map_smul (f := σ) x
    have h : adj.homEquiv₁.symm (x • σ) = x • adj.homEquiv₁.symm σ := by
      simp only [Bicategory.Adjunction.homEquiv₁_symm_apply, hw, Linear.comp_smul]
    exact congrArg (fun t => t.1.app (𝟙_ E.carrier)) h
  let D : (u ≫ u' ⟶ u ≫ u') →ₗ[k] ∀ g, u'.toFunctor.obj (𝟙_ E.carrier) ⟶ S g ⊙ᵣ e₀ :=
    { toFun := fun σ g => ev σ ≫ m.hom ≫ R.map (p g)
      map_add' := fun σ τ => funext fun g => by
        rw [hadd, Preadditive.add_comp]
        rfl
      map_smul' := fun x σ => funext fun g => by
        rw [hsmul, Linear.smul_comp]
        rfl }
  refine exists_eq_sum_smul_loops a S p q hsum hid horth hzero hmul D (fun σ τ h => ?_)
    (LinearMap.pi fun g => (LinearMap.proj g).smulRight (f₀ g)) (fun w => ?_) φ
  · have hp : 𝟙 (R.obj ((u ≫ u').toFunctor.obj o)) = ∑ g, R.map (p g) ≫ R.map (q g) := by
      simp only [← R.map_comp, ← R.map_sum]
      exact (R.map_id _).symm.trans (congrArg R.map hsum.symm)
    have key : ∀ {X : c.carrier} (x y : X ⟶ R.obj ((u ≫ u').toFunctor.obj o)),
        (∀ g, x ≫ R.map (p g) = y ≫ R.map (p g)) → x = y := fun x y hxy => by
      rw [← Category.comp_id x, ← Category.comp_id y, hp, Preadditive.comp_sum,
        Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun g _ => by rw [← Category.assoc, hxy g, Category.assoc]
    refine adj.homEquiv₁.symm.injective ((existsUnique_hom_of_obj_unit (ev τ)).unique ?_ rfl)
    exact (cancel_mono m.hom).1 (key _ _ fun g =>
      (Category.assoc _ _ _).trans ((congrFun h g).trans (Category.assoc _ _ _).symm))
  · choose r hr using fun g => hf₀ g (w g)
    exact ⟨r, funext fun g => (hr g).symm⟩

end Halves

end FusionFieldTheory.Boundary
