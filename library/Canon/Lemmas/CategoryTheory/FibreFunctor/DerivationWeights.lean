import Canon.Lemmas.CategoryTheory.FibreFunctor.Elements
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The weight components of a derivation of a graded fibre functor

A natural derivation `N` of a monoidal functor to vector spaces with an additive natural grading
by a group `Λ` splits on every object as a finite sum of natural derivations `N_γ`, the one of
index `γ` taking weight `a` to weight `a + γ`. Only the `γ` of degree `d` occur if `N` raises a
degree that is additive in the weight by `d`. For the Satake category this puts the element given
by the Chern class into the sum of the root spaces of height one.

* `CategoryTheory.FibreFunctor.gradingProj`: the projection to a weight space.
* `CategoryTheory.FibreFunctor.exists_weight_components`: the splitting.
-/

universe w v u t

open CategoryTheory MonoidalCategory DirectSum

namespace CategoryTheory.FibreFunctor

noncomputable section

variable {k : Type w} [Field k] {Λ : Type t} [DecidableEq Λ]

section Projection

variable {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- The projection to the summand of degree `a`. -/
def gradingProj (W : Λ → Submodule k V) (hW : DirectSum.IsInternal W) (a : Λ) : V →ₗ[k] V :=
  (W a).subtype ∘ₗ DirectSum.component k Λ (fun a => W a) a ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hW).symm.toLinearMap

theorem gradingProj_mem (W : Λ → Submodule k V) (hW : DirectSum.IsInternal W) (a : Λ) (v : V) :
    gradingProj W hW a v ∈ W a :=
  Submodule.coe_mem _

theorem gradingProj_of_mem (W : Λ → Submodule k V) (hW : DirectSum.IsInternal W) {a b : Λ}
    {v : V} (hv : v ∈ W b) : gradingProj W hW a v = if b = a then v else 0 := by
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hW).symm v =
      DirectSum.lof k Λ (fun a => W a) b ⟨v, hv⟩ :=
    (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of W b ⟨v, hv⟩).symm
  rw [gradingProj, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
    DirectSum.component.of]
  split_ifs with hba
  · subst hba
    rfl
  · rfl

/-- Linear maps agree if they agree on every summand. -/
theorem ext_of_isInternal {W : Λ → Submodule k V} (hW : DirectSum.IsInternal W)
    {f g : V →ₗ[k] V'} (h : ∀ a, ∀ v ∈ W a, f v = g v) : f = g := by
  have hle : (⊤ : Submodule k V) ≤ LinearMap.eqLocus f g :=
    hW.submodule_iSup_eq_top ▸ iSup_le h
  exact LinearMap.ext fun v => hle Submodule.mem_top

/-- A vector is the sum of its components. -/
theorem sum_gradingProj [Module.Finite k V] (W : Λ → Submodule k V) (hW : DirectSum.IsInternal W)
    (s : Finset Λ) (hs : ∀ a, W a ≠ ⊥ → a ∈ s) (v : V) : ∑ a ∈ s, gradingProj W hW a v = v := by
  have h : ∑ a ∈ s, gradingProj W hW a = LinearMap.id := ext_of_isInternal hW fun b x hx => by
    simp only [LinearMap.sum_apply, LinearMap.id_apply, gradingProj_of_mem W hW hx]
    rw [Finset.sum_ite_eq s b]
    split_ifs with hb
    · rfl
    · by_contra h0
      refine hb (hs b fun hbot => h0 ?_)
      rw [hbot, Submodule.mem_bot] at hx
      exact hx.symm
  simpa using LinearMap.congr_fun h v

end Projection

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{w} k)
  [F.Monoidal] [∀ X, Module.Finite k (F.obj X)] [AddCommGroup Λ]

/-- **Weight components of a derivation.** A natural derivation of a graded fibre functor is on
each object a finite sum of natural derivations of pure weight; these weights have degree `d` if
it raises an additive degree by `d`. -/
theorem exists_weight_components
    (W : ∀ X : C, Λ → Submodule k (F.obj X)) (hW : ∀ X, DirectSum.IsInternal (W X))
    (hmap : ∀ (X Y : C) (f : X ⟶ Y) (a : Λ), ∀ v ∈ W X a, (F.map f).hom v ∈ W Y a)
    (hμ : ∀ (X Y : C) (a b : Λ), ∀ v ∈ W X a, ∀ w' ∈ W Y b,
      tensorImage F X Y v w' ∈ W (X ⊗ Y) (a + b))
    (N : ∀ X : C, F.obj X →ₗ[k] F.obj X)
    (hnat : ∀ (X Y : C) (f : X ⟶ Y) (v : F.obj X), (F.map f).hom (N X v) = N Y ((F.map f).hom v))
    (hN : ∀ (X Y : C) (v : F.obj X) (w' : F.obj Y), N (X ⊗ Y) (tensorImage F X Y v w') =
      tensorImage F X Y (N X v) w' + tensorImage F X Y v (N Y w'))
    (deg : Λ →+ ℤ) (d : ℤ) (hdeg : ∀ (X : C) (a : Λ), ∀ v ∈ W X a,
      N X v ∈ ⨆ (c : Λ) (_ : deg c = deg a + d), W X c) :
    ∃ Nγ : Λ → ∀ X : C, F.obj X →ₗ[k] F.obj X,
      (∀ γ X Y (f : X ⟶ Y) v, (F.map f).hom (Nγ γ X v) = Nγ γ Y ((F.map f).hom v)) ∧
      (∀ γ X Y v w', Nγ γ (X ⊗ Y) (tensorImage F X Y v w') =
        tensorImage F X Y (Nγ γ X v) w' + tensorImage F X Y v (Nγ γ Y w')) ∧
      (∀ γ X a, ∀ v ∈ W X a, Nγ γ X v ∈ W X (a + γ)) ∧
      (∀ γ, deg γ ≠ d → ∀ X, Nγ γ X = 0) ∧
      ∀ X, ∃ s : Finset Λ, (∀ γ ∉ s, Nγ γ X = 0) ∧ ∀ v, ∑ γ ∈ s, Nγ γ X v = N X v := by
  classical
  let p := fun (X : C) (a : Λ) => gradingProj (W X) (hW X) a
  have hp : ∀ {X : C} {a b : Λ} {v : F.obj X}, v ∈ W X b → p X a v = if b = a then v else 0 :=
    @fun X _ _ _ hv => gradingProj_of_mem (W X) (hW X) hv
  have hpnat : ∀ (X Y : C) (f : X ⟶ Y) (a : Λ),
      (F.map f).hom ∘ₗ p X a = p Y a ∘ₗ (F.map f).hom := fun X Y f a =>
    ext_of_isInternal (hW X) fun b v hv => by
      simp only [LinearMap.comp_apply, hp hv, hp (hmap X Y f b v hv)]
      split_ifs <;> simp
  have hpleft : ∀ (X Y : C) (b c : Λ) (w' : F.obj Y), w' ∈ W Y b →
      p (X ⊗ Y) (c + b) ∘ₗ (tensorImage F X Y).flip w' = (tensorImage F X Y).flip w' ∘ₗ p X c :=
    fun X Y b c w' hw' => ext_of_isInternal (hW X) fun a x hx => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, hp hx, hp (hμ X Y a b x hx w' hw'),
        add_left_inj]
      split_ifs <;> simp
  have hpright : ∀ (X Y : C) (a c : Λ) (v : F.obj X), v ∈ W X a →
      p (X ⊗ Y) (a + c) ∘ₗ tensorImage F X Y v = tensorImage F X Y v ∘ₗ p Y c :=
    fun X Y a c v hv => ext_of_isInternal (hW Y) fun b y hy => by
      simp only [LinearMap.comp_apply, hp hy, hp (hμ X Y a b v hv y hy), add_right_inj]
      split_ifs <;> simp
  let S := fun X => Submodule.finite_ne_bot_of_iSupIndep (hW X).submodule_iSupIndep
  have hS : ∀ X a, W X a ≠ ⊥ → a ∈ (S X).toFinset := fun X a h =>
    (S X).mem_toFinset.2 h
  let M := fun (γ : Λ) (X : C) => ∑ a ∈ (S X).toFinset, p X (a + γ) ∘ₗ N X ∘ₗ p X a
  have hM : ∀ γ X a, ∀ v ∈ W X a, M γ X v = p X (a + γ) (N X v) := by
    intro γ X a v hv
    simp only [M, LinearMap.sum_apply, LinearMap.comp_apply, hp hv, apply_ite (N X),
      apply_ite (p X _), map_zero]
    rw [Finset.sum_ite_eq (S X).toFinset a]
    split_ifs with ha
    · rfl
    · have h0 : v = 0 := by
        by_contra h0
        exact ha (hS X a fun hbot => h0 (by rwa [hbot, Submodule.mem_bot] at hv))
      rw [h0, map_zero, map_zero]
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ X Y f
    have h : (F.map f).hom ∘ₗ M γ X = M γ Y ∘ₗ (F.map f).hom :=
      ext_of_isInternal (hW X) fun a v hv => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hM γ X a v hv,
          hM γ Y a _ (hmap X Y f a v hv), ← LinearMap.comp_apply, hpnat, LinearMap.comp_apply,
          hnat]
    exact fun v => LinearMap.congr_fun h v
  · intro γ X Y
    let L : F.obj X →ₗ[k] F.obj Y →ₗ[k] F.obj (X ⊗ Y) :=
      (tensorImage F X Y).compr₂ (M γ (X ⊗ Y))
    let R : F.obj X →ₗ[k] F.obj Y →ₗ[k] F.obj (X ⊗ Y) :=
      (tensorImage F X Y).comp (M γ X) + (tensorImage F X Y).compl₂ (M γ Y)
    have hLR : L = R := ext_of_isInternal (hW X) fun a v hv =>
      ext_of_isInternal (hW Y) fun b w' hw' => by
        simp only [L, R, LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.compl₂_apply]
        rw [hM γ _ _ _ (hμ X Y a b v hv w' hw'), hM γ X a v hv, hM γ Y b w' hw', hN, map_add]
        congr 1
        · rw [add_right_comm]
          exact LinearMap.congr_fun (hpleft X Y b (a + γ) w' hw') (N X v)
        · rw [add_assoc]
          exact LinearMap.congr_fun (hpright X Y a (b + γ) v hv) (N Y w')
    exact fun v w' => LinearMap.congr_fun (LinearMap.congr_fun hLR v) w'
  · intro γ X a v hv
    rw [hM γ X a v hv]
    exact gradingProj_mem _ _ _ _
  · intro γ hγ X
    refine ext_of_isInternal (hW X) fun a v hv => ?_
    rw [hM γ X a v hv, LinearMap.zero_apply]
    have hle : (⨆ (c : Λ) (_ : deg c = deg a + d), W X c) ≤ LinearMap.ker (p X (a + γ)) :=
      iSup₂_le fun c hc x hx => by
        rw [LinearMap.mem_ker, hp hx, if_neg fun h => hγ ?_]
        rw [h, map_add] at hc
        omega
    exact hle (hdeg X a v hv)
  · intro X
    refine ⟨((S X).toFinset ×ˢ (S X).toFinset).image fun q => q.2 - q.1, fun γ hγ => ?_, ?_⟩
    · refine ext_of_isInternal (hW X) fun a v hv => ?_
      rw [hM γ X a v hv, LinearMap.zero_apply]
      by_contra h0
      have ha : W X a ≠ ⊥ := fun hbot => h0 (by
        rw [hbot, Submodule.mem_bot] at hv
        rw [hv, map_zero, map_zero])
      have hc : W X (a + γ) ≠ ⊥ := fun hbot => h0 (by
        have := gradingProj_mem (W X) (hW X) (a + γ) (N X v)
        rwa [hbot, Submodule.mem_bot] at this)
      exact hγ (Finset.mem_image.2 ⟨(a, a + γ),
        Finset.mem_product.2 ⟨hS X a ha, hS X _ hc⟩, add_sub_cancel_left a γ⟩)
    · let s := ((S X).toFinset ×ˢ (S X).toFinset).image fun q => q.2 - q.1
      have h : ∑ γ ∈ s, M γ X = N X := ext_of_isInternal (hW X) fun a v hv => by
        rw [LinearMap.sum_apply]
        simp only [hM _ X a v hv]
        rcases em (W X a = ⊥) with hbot | ha
        · rw [hbot, Submodule.mem_bot] at hv
          simp [hv]
        · rw [← Finset.sum_image (g := fun γ => a + γ) (f := fun c => p X c (N X v))
            (fun x _ y _ hxy => add_left_cancel hxy)]
          refine sum_gradingProj (W X) (hW X) _ (fun c hc => ?_) (N X v)
          exact Finset.mem_image.2 ⟨c - a, Finset.mem_image.2 ⟨(a, c),
            Finset.mem_product.2 ⟨hS X a ha, hS X c hc⟩, rfl⟩, add_sub_cancel a c⟩
      exact fun v => (LinearMap.sum_apply _ _ v).symm.trans (LinearMap.congr_fun h v)

end

end CategoryTheory.FibreFunctor
