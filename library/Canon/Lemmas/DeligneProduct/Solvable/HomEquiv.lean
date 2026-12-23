import Canon.Lemmas.DeligneProduct.Solvable.Defs
import Canon.Lemmas.Bimod.Underlying
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Morphisms of bimodules over the external product of two algebras

For a monoidal functor `T : C × D ⥤ E` that
exhibits a Deligne product, the morphisms of bimodules between the images `T (M, N)` and
`T (M', N')` of two pairs of bimodules are the tensor product of the spaces of morphisms of
bimodules `M ⟶ M'` and `N ⟶ N'`.

The proof needs neither duals nor a Frobenius structure. Write a morphism of bimodules `h` as
the image of a tensor `t` of `Hom (M.X, M'.X) ⊗ Hom (N.X, N'.X)`. That `h` commutes with the left
actions says that `(a ⊗ a') t = (b ⊗ b') t` for `a f = act ≫ f` and `b f = A ◁ f ≫ act`; composing
one factor with the unit of the algebra gives `((a - b) ⊗ 1) t = 0` and `(1 ⊗ (a' - b')) t = 0`,
and the same on the right. Over a field this puts `t` in the tensor product of the two subspaces
of morphisms of bimodules.

* `LinearMap.rTensor_comp_apply_eq_self`, `LinearMap.lTensor_comp_apply_eq_self`: a tensor
  killed by `L₁ ⊗ 1` and `L₂ ⊗ 1` is fixed by `p ⊗ 1` for a projector `p` onto the common kernel
  of `L₁` and `L₂`.
* `BimodCatB.exists_hom_linearMap`, `BimodCatB.exists_left_linearMaps`,
  `BimodCatB.exists_right_linearMaps`: the linear maps of the argument, for one algebra.
* `TensorCat.IsDeligneProduct.rTensor_sub_eq_zero_and_lTensor_sub_eq_zero`: the step from
  `(a ⊗ a') t = (b ⊗ b') t` to the two equations in one variable.
* `TensorCat.deligneBimod_exists_homEquiv`: the result.
-/

universe w v v₁ v₂ u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj

open TensorProduct

namespace LinearMap

variable {k : Type*} [Field k] {V₀ V Z₁ Z₂ W : Type*} [AddCommGroup V₀] [Module k V₀]
  [AddCommGroup V] [Module k V] [AddCommGroup Z₁] [Module k Z₁] [AddCommGroup Z₂] [Module k Z₂]
  [AddCommGroup W] [Module k W]

/-- Let `ι ∘ ρ` fix every vector killed by `L₁` and by `L₂`. Over a field, a tensor of `V ⊗ W`
killed by `L₁ ⊗ 1` and by `L₂ ⊗ 1` is fixed by `(ι ∘ ρ) ⊗ 1`: it lies in the tensor product of
the common kernel with `W`. -/
theorem rTensor_comp_apply_eq_self (ι : V₀ →ₗ[k] V) (ρ : V →ₗ[k] V₀) (L₁ : V →ₗ[k] Z₁)
    (L₂ : V →ₗ[k] Z₂) (h : ∀ v, L₁ v = 0 → L₂ v = 0 → ι (ρ v) = v) (t : V ⊗[k] W)
    (h₁ : L₁.rTensor W t = 0) (h₂ : L₂.rTensor W t = 0) : (ι ∘ₗ ρ).rTensor W t = t := by
  have hL : (L₁.prod L₂).rTensor W t = 0 := by
    have e : L₁.prod L₂ = LinearMap.inl k Z₁ Z₂ ∘ₗ L₁ + LinearMap.inr k Z₁ Z₂ ∘ₗ L₂ := by
      ext v <;> simp
    rw [e, rTensor_add, rTensor_comp, rTensor_comp, add_apply, comp_apply, comp_apply, h₁, h₂,
      map_zero, map_zero, add_zero]
  obtain ⟨s, rfl⟩ :=
    (Module.Flat.rTensor_exact W (exact_subtype_ker_map (L₁.prod L₂)) t).1 hL
  clear h₁ h₂ hL
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x w =>
    have hx : L₁ x.1 = 0 ∧ L₂ x.1 = 0 := Prod.mk_eq_zero.1 (mem_ker.1 x.2)
    simp only [rTensor_tmul, Submodule.subtype_apply, comp_apply]
    rw [h x.1 hx.1 hx.2]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Let `ι ∘ ρ` fix every vector killed by `L₁` and by `L₂`. Over a field, a tensor of `W ⊗ V`
killed by `1 ⊗ L₁` and by `1 ⊗ L₂` is fixed by `1 ⊗ (ι ∘ ρ)`. -/
theorem lTensor_comp_apply_eq_self (ι : V₀ →ₗ[k] V) (ρ : V →ₗ[k] V₀) (L₁ : V →ₗ[k] Z₁)
    (L₂ : V →ₗ[k] Z₂) (h : ∀ v, L₁ v = 0 → L₂ v = 0 → ι (ρ v) = v) (t : W ⊗[k] V)
    (h₁ : L₁.lTensor W t = 0) (h₂ : L₂.lTensor W t = 0) : (ι ∘ₗ ρ).lTensor W t = t := by
  have hL : (L₁.prod L₂).lTensor W t = 0 := by
    have e : L₁.prod L₂ = LinearMap.inl k Z₁ Z₂ ∘ₗ L₁ + LinearMap.inr k Z₁ Z₂ ∘ₗ L₂ := by
      ext v <;> simp
    rw [e, lTensor_add, lTensor_comp, lTensor_comp, add_apply, comp_apply, comp_apply, h₁, h₂,
      map_zero, map_zero, add_zero]
  obtain ⟨s, rfl⟩ :=
    (Module.Flat.lTensor_exact W (exact_subtype_ker_map (L₁.prod L₂)) t).1 hL
  clear h₁ h₂ hL
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul w x =>
    have hx : L₁ x.1 = 0 ∧ L₂ x.1 = 0 := Prod.mk_eq_zero.1 (mem_ker.1 x.2)
    simp only [lTensor_tmul, Submodule.subtype_apply, comp_apply]
    rw [h x.1 hx.1 hx.2]
  | add a b ha hb => simp only [map_add, ha, hb]

end LinearMap

namespace BimodCatB

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {A : Mon C}
  (M M' : BimodCatB A)

/-- The underlying morphism of a morphism of bimodules is a linear map `ι`; it has a linear
left inverse `ρ`, and `ι ∘ ρ` fixes every morphism of the underlying objects that commutes with
the left and the right actions. -/
theorem exists_hom_linearMap :
    ∃ (ι : (M ⟶ M') →ₗ[k] (M.X ⟶ M'.X)) (ρ : (M.X ⟶ M'.X) →ₗ[k] (M ⟶ M')),
      (∀ f, ι f = f.hom) ∧ (∀ f, ρ (ι f) = f) ∧
        ∀ v : M.X ⟶ M'.X, M.actLeft ≫ v = A.X ◁ v ≫ M'.actLeft →
          M.actRight ≫ v = v ▷ A.X ≫ M'.actRight → ι (ρ v) = v := by
  let ι : (M ⟶ M') →ₗ[k] (M.X ⟶ M'.X) :=
    { toFun := fun f => f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι : Function.Injective ι := fun f g h => Bimod.hom_ext _ _ h
  obtain ⟨ρ, hρ⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  have hρ' : ∀ f, ρ (ι f) = f := fun f => LinearMap.congr_fun hρ f
  refine ⟨ι, ρ, fun _ => rfl, hρ', fun v hl hr => ?_⟩
  exact congrArg ι (hρ' ⟨v, hl, hr⟩)

/-- The two sides `a f = act ≫ f` and `b f = A ◁ f ≫ act` of the equation saying that `f`
commutes with the left actions are linear in `f`, and composition with the unit of `A` is a
common linear left inverse `c` of `a` and `b`. -/
theorem exists_left_linearMaps :
    ∃ (a b : (M.X ⟶ M'.X) →ₗ[k] (A.X ⊗ M.X ⟶ M'.X))
      (c : (A.X ⊗ M.X ⟶ M'.X) →ₗ[k] (M.X ⟶ M'.X)),
      c ∘ₗ a = LinearMap.id ∧ c ∘ₗ b = LinearMap.id ∧ (∀ f, a f = M.actLeft ≫ f) ∧
        ∀ f, b f = A.X ◁ f ≫ M'.actLeft := by
  refine ⟨Linear.leftComp k M'.X M.actLeft,
    Linear.rightComp k (A.X ⊗ M.X) M'.actLeft ∘ₗ (tensorLeft A.X).mapLinearMap k,
    Linear.leftComp k M'.X ((λ_ M.X).inv ≫ η[A.X] ▷ M.X), ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · refine LinearMap.ext fun f => ?_
    change ((λ_ M.X).inv ≫ η[A.X] ▷ M.X) ≫ M.actLeft ≫ f = f
    rw [Category.assoc, ← Category.assoc (η[A.X] ▷ M.X), BimodCatB.one_actLeft,
      Iso.inv_hom_id_assoc]
  · refine LinearMap.ext fun f => ?_
    change ((λ_ M.X).inv ≫ η[A.X] ▷ M.X) ≫ A.X ◁ f ≫ M'.actLeft = f
    rw [Category.assoc, ← whisker_exchange_assoc, BimodCatB.one_actLeft,
      ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The two sides `a f = act ≫ f` and `b f = f ▷ A ≫ act` of the equation saying that `f`
commutes with the right actions are linear in `f`, and composition with the unit of `A` is a
common linear left inverse `c` of `a` and `b`. -/
theorem exists_right_linearMaps :
    ∃ (a b : (M.X ⟶ M'.X) →ₗ[k] (M.X ⊗ A.X ⟶ M'.X))
      (c : (M.X ⊗ A.X ⟶ M'.X) →ₗ[k] (M.X ⟶ M'.X)),
      c ∘ₗ a = LinearMap.id ∧ c ∘ₗ b = LinearMap.id ∧ (∀ f, a f = M.actRight ≫ f) ∧
        ∀ f, b f = f ▷ A.X ≫ M'.actRight := by
  refine ⟨Linear.leftComp k M'.X M.actRight,
    Linear.rightComp k (M.X ⊗ A.X) M'.actRight ∘ₗ (tensorRight A.X).mapLinearMap k,
    Linear.leftComp k M'.X ((ρ_ M.X).inv ≫ M.X ◁ η[A.X]), ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · refine LinearMap.ext fun f => ?_
    change ((ρ_ M.X).inv ≫ M.X ◁ η[A.X]) ≫ M.actRight ≫ f = f
    rw [Category.assoc, ← Category.assoc (M.X ◁ η[A.X]), BimodCatB.actRight_one,
      Iso.inv_hom_id_assoc]
  · refine LinearMap.ext fun f => ?_
    change ((ρ_ M.X).inv ≫ M.X ◁ η[A.X]) ≫ f ▷ A.X ≫ M'.actRight = f
    rw [Category.assoc, whisker_exchange_assoc, BimodCatB.actRight_one,
      ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

end BimodCatB

namespace TensorCat

section Side

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

/-- Let `a`, `b` be linear maps on `Hom (X, X')` with a common left inverse `c`, and `a'`, `b'`
linear maps on `Hom (Y, Y')` with a common left inverse `c'`. Let `Θa`, `Θb` be linear maps on
`Hom (T (X, Y), T (X', Y'))` that are `T (a f, a' g)` and `T (b f, b' g)` at `T (f, g)`. If `Θa`
and `Θb` agree at the image of a tensor `t`, then `((a - b) ⊗ 1) t = 0` and
`(1 ⊗ (a' - b')) t = 0`. -/
theorem IsDeligneProduct.rTensor_sub_eq_zero_and_lTensor_sub_eq_zero (hT : IsDeligneProduct k T)
    {X X' K : C} {Y Y' K' : D} (a b : (X ⟶ X') →ₗ[k] (K ⟶ X'))
    (c : (K ⟶ X') →ₗ[k] (X ⟶ X')) (hca : c ∘ₗ a = LinearMap.id) (hcb : c ∘ₗ b = LinearMap.id)
    (a' b' : (Y ⟶ Y') →ₗ[k] (K' ⟶ Y')) (c' : (K' ⟶ Y') →ₗ[k] (Y ⟶ Y'))
    (hca' : c' ∘ₗ a' = LinearMap.id) (hcb' : c' ∘ₗ b' = LinearMap.id)
    (Θa Θb : (T.obj (X, Y) ⟶ T.obj (X', Y')) →ₗ[k] (T.obj (K, K') ⟶ T.obj (X', Y')))
    (hΘa : ∀ f g, Θa (T.map (Prod.mkHom f g)) = T.map (Prod.mkHom (a f) (a' g)))
    (hΘb : ∀ f g, Θb (T.map (Prod.mkHom f g)) = T.map (Prod.mkHom (b f) (b' g)))
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ f g, e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g)) (t : (X ⟶ X') ⊗[k] (Y ⟶ Y'))
    (ht : Θa (e t) = Θb (e t)) :
    (a - b).rTensor (Y ⟶ Y') t = 0 ∧ (a' - b').lTensor (X ⟶ X') t = 0 := by
  obtain ⟨e2, he2⟩ := hT.exists_homEquiv K X' K' Y'
  have hA : ∀ s, Θa (e s) = e2 (TensorProduct.map a a' s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => rw [he, hΘa, TensorProduct.map_tmul, he2]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hB : ∀ s, Θb (e s) = e2 (TensorProduct.map b b' s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => rw [he, hΘb, TensorProduct.map_tmul, he2]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hab : TensorProduct.map a a' t = TensorProduct.map b b' t :=
    e2.injective (by rw [← hA, ← hB, ht])
  constructor
  · have h := congrArg (TensorProduct.map LinearMap.id c') hab
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, hca', hcb', LinearMap.id_comp, LinearMap.id_comp] at h
    rw [LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero]
    exact h
  · have h := congrArg (TensorProduct.map c LinearMap.id) hab
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, hca, hcb, LinearMap.id_comp, LinearMap.id_comp] at h
    rw [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero]
    exact h

end Side

end TensorCat

namespace TensorCat

section Main

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E]
  (T : C × D ⥤ E) [T.Monoidal] (B : Mon C) (B' : Mon D)

/-- Morphisms of bimodules between the images of two pairs of bimodules
are the tensor product of the spaces of morphisms of bimodules. -/
theorem deligneBimod_exists_homEquiv (hT : IsDeligneProduct k T)
    (M M' : BimodCatB B) (N N' : BimodCatB B') :
    ∃ e : ((M ⟶ M') ⊗[k] (N ⟶ N')) ≃ₗ[k]
        ((deligneBimod T B B').obj (M, N) ⟶ (deligneBimod T B B').obj (M', N')),
      ∀ (f : M ⟶ M') (g : N ⟶ N'),
        e (f ⊗ₜ[k] g) = (deligneBimod T B B').map (Prod.mkHom f g) := by
  obtain ⟨e0, he0⟩ := hT.exists_homEquiv M.X M'.X N.X N'.X
  obtain ⟨ιV, ρV, hιV, hρV, hιρV⟩ := BimodCatB.exists_hom_linearMap k M M'
  obtain ⟨ιW, ρW, hιW, hρW, hιρW⟩ := BimodCatB.exists_hom_linearMap k N N'
  obtain ⟨ιH, ρH, hιH, hρH, hιρH⟩ := BimodCatB.exists_hom_linearMap k
    ((deligneBimod T B B').obj (M, N)) ((deligneBimod T B B').obj (M', N'))
  let Φ : (M ⟶ M') ⊗[k] (N ⟶ N') →ₗ[k]
      ((deligneBimod T B B').obj (M, N) ⟶ (deligneBimod T B B').obj (M', N')) :=
    ρH ∘ₗ e0.toLinearMap ∘ₗ TensorProduct.map ιV ιW
  have hpure : ∀ f g, e0 (ιV f ⊗ₜ[k] ιW g) =
      ιH ((deligneBimod T B B').map (Prod.mkHom f g)) := fun f g => by
    rw [he0, hιV, hιW, hιH]
    rfl
  have hΦ' : ιH ∘ₗ Φ = e0.toLinearMap ∘ₗ TensorProduct.map ιV ιW :=
    TensorProduct.ext' fun f g => by
      change ιH (ρH (e0 (TensorProduct.map ιV ιW (f ⊗ₜ[k] g)))) =
        e0 (TensorProduct.map ιV ιW (f ⊗ₜ[k] g))
      rw [TensorProduct.map_tmul, hpure, hρH]
  have hΦ : ∀ t, ιH (Φ t) = e0 (TensorProduct.map ιV ιW t) := fun t =>
    LinearMap.congr_fun hΦ' t
  have hιHinj : Function.Injective ιH := Function.LeftInverse.injective hρH
  have hιVinj : Function.Injective ιV := Function.LeftInverse.injective hρV
  have hιWinj : Function.Injective ιW := Function.LeftInverse.injective hρW
  have hinj : Function.Injective Φ := fun t t' h =>
    TensorProduct.map_injective_of_flat_flat ιV ιW hιVinj hιWinj
      (e0.injective (by rw [← hΦ, ← hΦ, h]))
  have hsurj : Function.Surjective Φ := fun h => by
    obtain ⟨aL, bL, cL, hcaL, hcbL, haL, hbL⟩ := BimodCatB.exists_left_linearMaps k M M'
    obtain ⟨aL', bL', cL', hcaL', hcbL', haL', hbL'⟩ := BimodCatB.exists_left_linearMaps k N N'
    obtain ⟨aR, bR, cR, hcaR, hcbR, haR, hbR⟩ := BimodCatB.exists_right_linearMaps k M M'
    obtain ⟨aR', bR', cR', hcaR', hcbR', haR', hbR'⟩ := BimodCatB.exists_right_linearMaps k N N'
    obtain ⟨x, hx⟩ : ∃ x : T.obj (M.X, N.X) ⟶ T.obj (M'.X, N'.X), x = h.hom := ⟨_, rfl⟩
    have hhl : (Functor.LaxMonoidal.μ T (B.X, B'.X) (M.X, N.X) ≫
          T.map (Prod.mkHom M.actLeft N.actLeft)) ≫ x =
        T.obj (B.X, B'.X) ◁ x ≫ Functor.LaxMonoidal.μ T (B.X, B'.X) (M'.X, N'.X) ≫
          T.map (Prod.mkHom M'.actLeft N'.actLeft) := by
      subst hx
      exact Bimod.Hom.left_act_hom h
    have hhr : (Functor.LaxMonoidal.μ T (M.X, N.X) (B.X, B'.X) ≫
          T.map (Prod.mkHom M.actRight N.actRight)) ≫ x =
        x ▷ T.obj (B.X, B'.X) ≫ Functor.LaxMonoidal.μ T (M'.X, N'.X) (B.X, B'.X) ≫
          T.map (Prod.mkHom M'.actRight N'.actRight) := by
      subst hx
      exact Bimod.Hom.right_act_hom h
    obtain ⟨t, ht⟩ : ∃ t, e0 t = x := ⟨e0.symm x, e0.apply_symm_apply _⟩
    let ΘaL : (T.obj (M.X, N.X) ⟶ T.obj (M'.X, N'.X)) →ₗ[k]
        (T.obj (B.X ⊗ M.X, B'.X ⊗ N.X) ⟶ T.obj (M'.X, N'.X)) :=
      Linear.leftComp k _ (T.map (Prod.mkHom M.actLeft N.actLeft))
    let ΘbL : (T.obj (M.X, N.X) ⟶ T.obj (M'.X, N'.X)) →ₗ[k]
        (T.obj (B.X ⊗ M.X, B'.X ⊗ N.X) ⟶ T.obj (M'.X, N'.X)) :=
      Linear.leftComp k _ (Functor.OplaxMonoidal.δ T (B.X, B'.X) (M.X, N.X)) ∘ₗ
        Linear.rightComp k _ (Functor.LaxMonoidal.μ T (B.X, B'.X) (M'.X, N'.X) ≫
          T.map (Prod.mkHom M'.actLeft N'.actLeft)) ∘ₗ
        (tensorLeft (T.obj (B.X, B'.X))).mapLinearMap k
    let ΘaR : (T.obj (M.X, N.X) ⟶ T.obj (M'.X, N'.X)) →ₗ[k]
        (T.obj (M.X ⊗ B.X, N.X ⊗ B'.X) ⟶ T.obj (M'.X, N'.X)) :=
      Linear.leftComp k _ (T.map (Prod.mkHom M.actRight N.actRight))
    let ΘbR : (T.obj (M.X, N.X) ⟶ T.obj (M'.X, N'.X)) →ₗ[k]
        (T.obj (M.X ⊗ B.X, N.X ⊗ B'.X) ⟶ T.obj (M'.X, N'.X)) :=
      Linear.leftComp k _ (Functor.OplaxMonoidal.δ T (M.X, N.X) (B.X, B'.X)) ∘ₗ
        Linear.rightComp k _ (Functor.LaxMonoidal.μ T (M'.X, N'.X) (B.X, B'.X) ≫
          T.map (Prod.mkHom M'.actRight N'.actRight)) ∘ₗ
        (tensorRight (T.obj (B.X, B'.X))).mapLinearMap k
    obtain ⟨hl, hl'⟩ := hT.rTensor_sub_eq_zero_and_lTensor_sub_eq_zero aL bL cL hcaL hcbL
      aL' bL' cL' hcaL' hcbL' ΘaL ΘbL
      (fun f g => by
        change T.map (Prod.mkHom M.actLeft N.actLeft) ≫ T.map (Prod.mkHom f g) = _
        rw [haL, haL', ← T.map_comp]
        rfl)
      (fun f g => by
        have hw := Functor.Monoidal.map_whiskerLeft_assoc T (B.X, B'.X) (Prod.mkHom f g)
          (T.map (Prod.mkHom M'.actLeft N'.actLeft))
        rw [hbL, hbL']
        exact hw.symm.trans (by rw [← T.map_comp]; rfl))
      e0 he0 t (by
        rw [ht]
        change T.map (Prod.mkHom M.actLeft N.actLeft) ≫ x =
          Functor.OplaxMonoidal.δ T (B.X, B'.X) (M.X, N.X) ≫ T.obj (B.X, B'.X) ◁ x ≫
            Functor.LaxMonoidal.μ T (B.X, B'.X) (M'.X, N'.X) ≫
              T.map (Prod.mkHom M'.actLeft N'.actLeft)
        rw [← hhl, Category.assoc, Functor.Monoidal.δ_μ_assoc])
    obtain ⟨hr, hr'⟩ := hT.rTensor_sub_eq_zero_and_lTensor_sub_eq_zero aR bR cR hcaR hcbR
      aR' bR' cR' hcaR' hcbR' ΘaR ΘbR
      (fun f g => by
        change T.map (Prod.mkHom M.actRight N.actRight) ≫ T.map (Prod.mkHom f g) = _
        rw [haR, haR', ← T.map_comp]
        rfl)
      (fun f g => by
        have hw := Functor.Monoidal.map_whiskerRight_assoc T (Prod.mkHom f g) (B.X, B'.X)
          (T.map (Prod.mkHom M'.actRight N'.actRight))
        rw [hbR, hbR']
        exact hw.symm.trans (by rw [← T.map_comp]; rfl))
      e0 he0 t (by
        rw [ht]
        change T.map (Prod.mkHom M.actRight N.actRight) ≫ x =
          Functor.OplaxMonoidal.δ T (M.X, N.X) (B.X, B'.X) ≫ x ▷ T.obj (B.X, B'.X) ≫
            Functor.LaxMonoidal.μ T (M'.X, N'.X) (B.X, B'.X) ≫
              T.map (Prod.mkHom M'.actRight N'.actRight)
        rw [← hhr, Category.assoc, Functor.Monoidal.δ_μ_assoc])
    have h1 : (ιV ∘ₗ ρV).rTensor (N.X ⟶ N'.X) t = t :=
      LinearMap.rTensor_comp_apply_eq_self ιV ρV (aL - bL) (aR - bR)
        (fun v hv1 hv2 => hιρV v (by rw [← haL, ← hbL]; exact sub_eq_zero.1 hv1)
          (by rw [← haR, ← hbR]; exact sub_eq_zero.1 hv2)) t hl hr
    have h2 : (ιW ∘ₗ ρW).lTensor (M.X ⟶ M'.X) t = t :=
      LinearMap.lTensor_comp_apply_eq_self ιW ρW (aL' - bL') (aR' - bR')
        (fun v hv1 hv2 => hιρW v (by rw [← haL', ← hbL']; exact sub_eq_zero.1 hv1)
          (by rw [← haR', ← hbR']; exact sub_eq_zero.1 hv2)) t hl' hr'
    have h3 : TensorProduct.map (ιV ∘ₗ ρV) (ιW ∘ₗ ρW) t = t := by
      rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, h2, h1]
    refine ⟨TensorProduct.map ρV ρW t, hιHinj ?_⟩
    rw [hΦ, ← LinearMap.comp_apply, ← TensorProduct.map_comp, h3, ht, hιH, hx]
  refine ⟨LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩, fun f g => hιHinj ?_⟩
  change ιH (Φ (f ⊗ₜ[k] g)) = _
  rw [hΦ, TensorProduct.map_tmul, hpure]

end Main

end TensorCat
