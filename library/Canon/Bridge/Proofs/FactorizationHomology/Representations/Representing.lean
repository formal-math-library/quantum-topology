/-
Representing objects for bifunctors on representations of two group functors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Representations.Continuous
import Canon.Bridge.Proofs.FactorizationHomology.Representations.InternalHom
import Canon.Bridge.Proofs.FactorizationHomology.Representations.Nerve
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Existence
import Mathlib.CategoryTheory.Limits.Shapes.End

/-!
# Representing objects for cocontinuous bifunctors

For a bifunctor cocontinuous in each variable and an object of its target, the presheaf of maps
out of its values on finite-dimensional representations is that of maps out of external products
into a representation of the product group functor, built as a coend of external products.
-/

universe u u'

open CategoryTheory Limits Opposite TensorProduct

noncomputable section

namespace FactorizationHomology.Bridge

open Canon

variable {k : Type u} [Field k] {G G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {α : G ⟶ G₁} {β : G ⟶ G₂} (h : IsPointsProduct α β)

/-- A linear map out of an external product is one of representations of the second factor if its
partial maps are. -/
def homOfPartialsRight {a : AlgebraicRep G₁} {b : AlgebraicRep G₂} {Z : AlgebraicRep G₂}
    (φ : a.module ⊗[k] b.module →ₗ[k] Z.module) (p : a.module → (b ⟶ Z))
    (hp : ∀ v, (p v).hom = φ ∘ₗ TensorProduct.mk k a.module b.module v) :
    (AlgebraicRep.restrict h.right).obj (((externalProduct α β).obj a).obj b) ⟶ Z :=
  ⟨φ, fun R g z ↦ by
    have key : ∀ (x : R ⊗[k] a.module) (y : R ⊗[k] b.module),
        φ.lTensor R ((AlgebraTensorModule.distribBaseChange k R a.module b.module).symm
            (x ⊗ₜ b.action R g y)) =
          Z.action R g (φ.lTensor R
            ((AlgebraTensorModule.distribBaseChange k R a.module b.module).symm (x ⊗ₜ y))) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
      | tmul r v =>
        have hc := (p v).comm R g y
        rw [hp] at hc
        rw [lTensor_distrib_tmul_left, lTensor_distrib_tmul_left]
        exact (congrArg (r • ·) hc).trans ((Z.action R g).map_smul r _).symm
    refine AlgebraicRep.tensor_comm_of_tmul (V := (AlgebraicRep.restrict α).obj a)
      (W := (AlgebraicRep.restrict β).obj b) (h.right.app R g) φ
      (Z.action R g).toLinearMap (fun x y ↦ ?_) z
    show φ.lTensor R ((AlgebraTensorModule.distribBaseChange k R a.module b.module).symm
      (a.action R (α.app R (h.right.app R g)) x ⊗ₜ
        b.action R (β.app R (h.right.app R g)) y)) = _
    rw [h.fst_right, h.snd_right, map_one]
    exact key x y⟩

variable {U₁ U₂ : CommAlgCat.{u} k} {w₁ : G₁.obj U₁} {w₂ : G₂.obj U₂}
  (hw₁ : AlgebraicRep.IsUniversalPoint U₁ w₁) (hw₂ : AlgebraicRep.IsUniversalPoint U₂ w₂)
  {𝒜 : Type u} [SmallCategory 𝒜] {i : 𝒜 ⥤ AlgebraicRep G₁} [i.IsDense]
  {ℬ : Type u} [SmallCategory ℬ] {j : ℬ ⥤ AlgebraicRep G₂} [j.Full] [j.Faithful] [j.IsDense]
  [∀ b, Module.Finite k (j.obj b).module]
  (hi : ∀ (V : AlgebraicRep G₁) (v : V.module),
    ∃ (a : 𝒜) (f : i.obj a ⟶ V) (x : (i.obj a).module), f.hom x = v)
  (hj : ∀ V : AlgebraicRep G₂, Module.Finite k V.module → ∃ b, Nonempty (j.obj b ≅ V))
  {L : Type u'} [Category.{u} L] [Preadditive L] [Linear k L] [HasColimitsOfSize.{u, u} L]
  {F : AlgebraicRep G₁ ⥤ AlgebraicRep G₂ ⥤ L}

variable {Φ : ℬᵒᵖ ⥤ AlgebraicRep G₁} {l : L}
  (e : ∀ (c : AlgebraicRep G₁) (b : ℬ),
    ((F.obj c).obj (j.obj b) ⟶ l) ≃ₗ[k] (c ⟶ Φ.obj (op b)))
  (hl : ∀ {c c' : AlgebraicRep G₁} (b : ℬ) (f : c ⟶ c') (u : (F.obj c').obj (j.obj b) ⟶ l),
    e c b ((F.map f).app (j.obj b) ≫ u) = f ≫ e c' b u)
  (hr : ∀ (c : AlgebraicRep G₁) {b b' : ℬ} (g : b ⟶ b') (u : (F.obj c).obj (j.obj b') ⟶ l),
    e c b ((F.obj c).map (j.map g) ≫ u) = e c b' u ≫ Φ.map g.op)

omit [i.IsDense] [j.Full] [j.Faithful] [j.IsDense] [∀ b, Module.Finite k (j.obj b).module]
  [HasColimitsOfSize.{u, u} L] in
include hi hr in
/-- The family of right adjoints of a bifunctor is a continuous presheaf. -/
theorem isContinuousPresheaf_rightAdjointFamily (hF : IsCocontinuousBilinear k F) :
    IsContinuousPresheaf j (Φ ⋙ AlgebraicRep.forgetAction G₁) := by
  have hΦ {b b' : ℬ} (g : b ⟶ b') : Φ.map g.op = e (Φ.obj (op b')) b
      ((F.obj _).map (j.map g) ≫ (e (Φ.obj (op b')) b').symm (𝟙 _)) := by
    rw [hr, LinearEquiv.apply_symm_apply, Category.id_comp]
  refine ⟨fun {b b'} f g m hm ↦ ?_, fun {b b'} r f m hm ↦ ?_,
    fun {b b' b''} f g q w ⟨hq⟩ x hx ↦ ?_⟩
  · have := (hF.cocontinuousLinear_left (Φ.obj (op b'))).additive
    show (AlgebraicRep.forgetAction G₁).map (Φ.map m.op) = _
    rw [hΦ m, hm, Functor.map_add, Preadditive.add_comp, map_add, ← hΦ, ← hΦ, Functor.map_add]
    rfl
  · have := (hF.cocontinuousLinear_left (Φ.obj (op b'))).linear
    show (AlgebraicRep.forgetAction G₁).map (Φ.map m.op) = _
    rw [hΦ m, hm, Functor.map_smul, Linear.smul_comp, map_smul, ← hΦ, Functor.map_smul]
    rfl
  · have hW := AlgebraicRep.isStable_ker (Φ.map f.op - Φ.map g.op)
    have hx' : x ∈ LinearMap.ker (Φ.map f.op - Φ.map g.op).hom := by
      show (Φ.map f.op).hom x + -((Φ.map g.op).hom x) = (0 : (Φ.obj (op b)).module)
      exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero.2 hx)
    obtain ⟨a, u₀, v, hv⟩ := hi (AlgebraicRep.subRep hW) ⟨x, hx'⟩
    let u₁ : i.obj a ⟶ Φ.obj (op b') := u₀ ≫ AlgebraicRep.subRepι hW
    have hu₁ : u₁ ≫ Φ.map f.op = u₁ ≫ Φ.map g.op := by
      rw [← sub_eq_zero, ← Preadditive.comp_sub]
      exact AlgebraicRep.hom_ext (LinearMap.ext fun z ↦ (u₀.hom z).2)
    obtain ⟨_, _, _⟩ := hF.cocontinuousLinear_left (i.obj a)
    let u := (e (i.obj a) b').symm u₁
    have hu : (F.obj (i.obj a)).map (j.map f) ≫ u = (F.obj (i.obj a)).map (j.map g) ≫ u :=
      (e (i.obj a) b).injective (by rw [hr, hr, LinearEquiv.apply_symm_apply, hu₁])
    have := preservesSmallestColimits_of_preservesColimits (F.obj (i.obj a))
    obtain ⟨u', hu'⟩ := Cofork.IsColimit.desc'
      (isColimitCoforkMapOfIsColimit (F.obj (i.obj a)) w hq) u hu
    refine ⟨(e (i.obj a) b'' u').hom v, ?_⟩
    have hfac : e (i.obj a) b'' u' ≫ Φ.map q.op = u₁ :=
      (hr (i.obj a) q u').symm.trans ((congrArg (e (i.obj a) b') hu').trans
        ((e (i.obj a) b').apply_symm_apply u₁))
    refine (LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom hfac) v).trans ?_
    exact congrArg Subtype.val hv

include h hw₁ hw₂ hi hj in
/-- For a bifunctor cocontinuous in each variable, the maps out of its values on the families are
those out of external products into one representation of the product. -/
theorem linearNerve_essImage_externalFamily (hF : IsCocontinuousBilinear k F) (l : L) :
    (linearNerve k (externalFamily α β i j)).essImage
      ((linearNerve k (i.prod j ⋙ Functor.uncurry.obj F)).obj l) := by
  obtain ⟨Rf, e, hl, hr⟩ := ContinuousLinear.exists_rightAdjointFamily j i hF l
  let Φ : ℬᵒᵖ ⥤ AlgebraicRep G₁ := Rf.obj
  obtain ⟨C, γ, hγ, hext, hdesc⟩ := exists_representing hw₂ hj
    (isContinuousPresheaf_rightAdjointFamily hi e hr hF)
  obtain ⟨U, w, hw⟩ := IsPointsProduct.exists_isUniversalPoint hw₁ hw₂ h
  let Rs := AlgebraicRep.restrict h.right
  have : Rs.IsLeftAdjoint := AlgebraicRep.isLeftAdjoint_of_preservesColimits hw Rs
  let adj := Adjunction.ofIsLeftAdjoint Rs
  let Tc : ℬᵒᵖ ⥤ ℬ ⥤ AlgebraicRep G :=
    Φ ⋙ externalProduct α β ⋙ (Functor.whiskeringLeft ℬ _ _).obj j
  let R := coend Tc
  let ι (b : ℬ) : ((externalProduct α β).obj (Φ.obj (op b))).obj (j.obj b) ⟶ R := coend.ι Tc b
  have hι {b b' : ℬ} (g : b ⟶ b') (x : (Φ.obj (op b')).module) (y : (j.obj b).module) :
      (ι b).hom ((Φ.map g.op).hom x ⊗ₜ[k] y) = (ι b').hom (x ⊗ₜ[k] (j.map g).hom y) :=
    LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom (coend.condition Tc g)) (x ⊗ₜ[k] y)
  let p (b : ℬ) : Rs.obj (((externalProduct α β).obj (Φ.obj (op b))).obj (j.obj b)) ⟶ C :=
    homOfPartialsRight h (TensorProduct.lift (homLinearMap (j.obj b) C ∘ₗ (γ b).toLinearMap))
      (γ b) fun _ ↦ rfl
  obtain ⟨π, hπ⟩ : ∃ π : Rs.obj R ⟶ C, ∀ b, Rs.map (ι b) ≫ π = p b := by
    refine ⟨(adj.homEquiv R C).symm (coend.desc (F := Tc) (fun b ↦ adj.homEquiv _ _ (p b))
      fun b b' g ↦ ?_), fun b ↦ ?_⟩
    · rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
      refine congrArg _ (AlgebraicRep.hom_ext (TensorProduct.ext' fun x y ↦ ?_))
      exact LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom (hγ g x)) y
    · rw [← adj.homEquiv_naturality_left_symm, coend.ι_desc]
      exact Equiv.symm_apply_apply _ _
  obtain ⟨σ, hσ⟩ := hdesc (Rs.obj R) (fun b x ↦ insertLeft h x ≫ Rs.map (ι b)) fun {b b'} g x ↦
    AlgebraicRep.hom_ext (LinearMap.ext fun y ↦ hι g x y)
  have hπσ : π ≫ σ = 𝟙 (Rs.obj R) := by
    refine (adj.homEquiv _ _).injective (coend.hom_ext fun b ↦ ?_)
    refine ((adj.homEquiv_naturality_left (ι b) _).symm.trans ?_).trans
      (adj.homEquiv_naturality_left (ι b) _)
    refine congrArg _ ?_
    rw [← Category.assoc, hπ, Category.comp_id]
    refine AlgebraicRep.hom_ext (TensorProduct.ext' fun x y ↦ ?_)
    exact LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom (hσ b x)) y
  have hσπ : σ ≫ π = 𝟙 C := hext C _ _ fun b x ↦ by
    rw [← Category.assoc, hσ, Category.assoc, hπ, Category.comp_id]
    exact AlgebraicRep.hom_ext (LinearMap.ext fun y ↦ rfl)
  let η (b : ℬ) : Φ.obj (op b) ⟶ internalHom h R (j.obj b) hw₁ :=
    internalHomAdjEquiv h hw₁ (Φ.obj (op b)) (ι b)
  have hη (b : ℬ) : IsIso (η b) := by
    have hcomp : (η b).hom = (((γ b).trans (Linear.homCongr k (Iso.refl (j.obj b))
        (⟨σ, π, hσπ, hπσ⟩ : C ≅ Rs.obj R))).trans
          (internalHomEquiv h R (j.obj b) hw₁).symm).toLinearMap := by
      refine LinearMap.ext fun x ↦ (internalHomEquiv h R (j.obj b) hw₁).injective ?_
      refine (internalHomEquiv_adjEquiv h hw₁ (ι b) x).trans ((hσ b x).symm.trans ?_)
      refine Eq.trans ?_ ((internalHomEquiv h R (j.obj b) hw₁).apply_symm_apply _).symm
      exact (Category.id_comp _).symm
    have : IsIso ((AlgebraicRep.forgetAction G₁).map (η b)) := by
      refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
      show Function.Bijective (η b).hom
      rw [hcomp]
      exact LinearEquiv.bijective _
    exact isIso_of_reflects_iso (η b) (AlgebraicRep.forgetAction G₁)
  let E (a : 𝒜) (b : ℬ) : (((externalProduct α β).obj (i.obj a)).obj (j.obj b) ⟶ R) ≃ₗ[k]
      ((F.obj (i.obj a)).obj (j.obj b) ⟶ l) :=
    ((internalHomAdjEquiv h hw₁ (i.obj a)).trans
      (Linear.homCongr k (Iso.refl (i.obj a)) (asIso (η b)).symm)).trans (e (i.obj a) b).symm
  have hE (a : 𝒜) (b : ℬ) (u : (F.obj (i.obj a)).obj (j.obj b) ⟶ l) :
      (E a b).symm u = ((externalProduct α β).map (e (i.obj a) b u)).app (j.obj b) ≫ ι b := by
    rw [LinearEquiv.symm_apply_eq]
    show u = (e (i.obj a) b).symm ((𝟙 _ ≫ internalHomAdjEquiv h hw₁ (i.obj a)
      (((externalProduct α β).map (e (i.obj a) b u)).app (j.obj b) ≫ ι b)) ≫ inv (η b))
    rw [internalHomAdjEquiv_natural, Category.id_comp, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, LinearEquiv.symm_apply_apply]
  refine ⟨R, ⟨(NatIso.ofComponents (fun x ↦
    ((E x.unop.1 x.unop.2).symm.toModuleIso)) fun {x x'} m ↦ ?_).symm⟩⟩
  ext (u : (F.obj (i.obj x.unop.1)).obj (j.obj x.unop.2) ⟶ l)
  show (E x'.unop.1 x'.unop.2).symm (((F.map (i.map m.unop.1)).app (j.obj x'.unop.2) ≫
      (F.obj (i.obj x.unop.1)).map (j.map m.unop.2)) ≫ u) =
    (externalFamily α β i j).map m.unop ≫ (E x.unop.1 x.unop.2).symm u
  rw [hE, hE, Category.assoc, hl, hr]
  refine AlgebraicRep.hom_ext (TensorProduct.ext' fun v y ↦ ?_)
  exact hι m.unop.2 ((e (i.obj x.unop.1) x.unop.2 u).hom ((i.map m.unop.1).hom v)) y

end FactorizationHomology.Bridge

end
