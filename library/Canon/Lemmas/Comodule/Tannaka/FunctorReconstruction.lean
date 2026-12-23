/-
Functors between categories of comodules over the underlying vector spaces.
-/
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Canon.Lemmas.Comodule.Tannaka.MonoidalEndomorphism
import Canon.Lemmas.LinearAlgebra.TensorFunctionals

/-!
# Functors over the forgetful functor are corestrictions

A functor between categories of finite-dimensional comodules with natural linear isomorphisms of
the underlying spaces is corestriction along one map of coalgebras, and along a map of bialgebras
when these isomorphisms respect tensor products and units. This is the uniqueness half of
Tannakian duality: functors over the fibre functor are homomorphisms of groups.

* `FDComod.exists_coalgHom_of_functor`: the map of coalgebras.
* `FDComod.corestrict_coalgHom_injective`: it is unique.
* `FDComod.exists_bialgHom_of_monoidal_functor`: the map of bialgebras.
* `FDComod.conjTrans`: a functional conjugating `f` to the identity gives a natural map from the
  identity functor to corestriction along `f`, and conversely `FDComod.exists_point_of_natTrans`.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory WithConv

universe u v w

noncomputable section

namespace FDComod

section Coalgebra

variable {k : Type u} {A : Type v} {B : Type w} [Field k] [AddCommGroup A] [Module k A]
  [Coalgebra k A] [AddCommGroup B] [Module k B] [Coalgebra k B]

/-- A functor with natural linear isomorphisms of underlying spaces is corestriction along a map
of coalgebras: the isomorphisms are maps of comodules to the corestricted ones. -/
theorem exists_coalgHom_of_functor (F : FDComod k A ⥤ FDComod k B)
    (e : ∀ M, F.obj M ≃ₗ[k] M)
    (he : ∀ {M N : FDComod k A} (g : M ⟶ N),
      Hom.toLinearMap g ∘ₗ (e M).toLinearMap = (e N).toLinearMap ∘ₗ Hom.toLinearMap (F.map g)) :
    ∃ f : A →ₗc[k] B,
      ∀ M, (e M).toLinearMap ∈ homSubmodule (F.obj M) (corestrictObj f M) := by
  have hη : ∀ ψ : B →ₗ[k] k, ∃ φ : A →ₗ[k] k,
      ∀ M, (e M).toLinearMap ∘ₗ act ψ (F.obj M) ∘ₗ (e M).symm.toLinearMap = act φ M := by
    intro ψ
    refine exists_act_eq _ fun {M N} g => LinearMap.ext fun v => ?_
    have h1 : ∀ x, Hom.toLinearMap g (e M x) = e N (Hom.toLinearMap (F.map g) x) :=
      fun x => LinearMap.congr_fun (he g) x
    have h2 : ∀ x, Hom.toLinearMap (F.map g) (act ψ (F.obj M) x) =
        act ψ (F.obj N) (Hom.toLinearMap (F.map g) x) :=
      fun x => LinearMap.congr_fun (act_comm ψ (F.map g)) x
    have h3 : Hom.toLinearMap (F.map g) ((e M).symm v) = (e N).symm (Hom.toLinearMap g v) := by
      apply (e N).injective
      rw [← h1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, h2, h3]
  choose T hT using hη
  have hst : ∀ (a : A), ∀ φ : A →ₗ[k] k, ∀ w ∈ orbitSpan (k := k) a,
      regAct φ w ∈ orbitSpan (k := k) a := fun a φ w hw => regAct_mem_orbitSpan a φ hw
  have hex : ∀ a : A, ∃ b : B, ∀ ψ : B →ₗ[k] k, ψ b = T ψ a := by
    intro a
    let S := regularSub (orbitSpan a) (hst a)
    let ε : S →ₗ[k] k := Coalgebra.counit ∘ₗ regularSubIncl _ (hst a)
    obtain ⟨x, hx⟩ := exists_regularSubIncl_eq _ (hst a) (self_mem_orbitSpan a)
    refine ⟨coeffMap (F.obj S) (ε ∘ₗ (e S).toLinearMap) ((e S).symm x), fun ψ => ?_⟩
    rw [← apply_act]
    have h := LinearMap.congr_fun (hT ψ S) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
    rw [h]
    exact (apply_act S ε (T ψ) x).trans (congrArg (T ψ) ((coeffMap_counit_comp _ _ x).trans hx))
  choose f hf using hex
  let F₀ : A →ₗ[k] B :=
    { toFun := f
      map_add' := fun a b => sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff k _).1
        fun ψ => by simp only [map_sub, map_add, hf, sub_self]
      map_smul' := fun c a => sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff k _).1
        fun ψ => by simp only [map_sub, map_smul, hf, RingHom.id_apply, sub_self] }
  have hTF : ∀ ψ, T ψ = ψ ∘ₗ F₀ := fun ψ => LinearMap.ext fun a => (hf a ψ).symm
  have hc : Coalgebra.counit ∘ₗ F₀ = Coalgebra.counit := by
    rw [← hTF]
    refine act_injective fun M => ?_
    rw [← hT, act_counit, act_counit]
    ext v
    simp
  have hm : TensorProduct.map F₀ F₀ ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ F₀ := by
    refine LinearMap.ext fun a => Module.eq_of_forall_mul'_map_eq fun φ ψ => ?_
    have h : T (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ ∘ₗ Coalgebra.comul) =
        LinearMap.mul' k k ∘ₗ TensorProduct.map (T φ) (T ψ) ∘ₗ Coalgebra.comul := by
      refine act_injective fun M => ?_
      rw [← hT, ← act_comp_act, ← act_comp_act, ← hT, ← hT]
      ext v
      simp
    rw [hTF, hTF φ, hTF ψ, TensorProduct.map_comp] at h
    exact (LinearMap.congr_fun h a).symm
  refine ⟨{ toLinearMap := F₀, counit_comp := hc, map_comp_comul := hm }, fun M => ?_⟩
  refine mem_homSubmodule_of_forall_act_comm _ fun ψ => ?_
  rw [act_corestrictObj]
  change _ = act (ψ ∘ₗ F₀) M ∘ₗ (e M).toLinearMap
  rw [← hTF, ← hT]
  ext v
  simp

/-- A map of coalgebras is determined by corestriction along it. -/
theorem corestrict_coalgHom_injective {f g : A →ₗc[k] B}
    (h : ∀ M : FDComod k A,
      (LinearMap.id : M →ₗ[k] M) ∈ homSubmodule (corestrictObj f M) (corestrictObj g M)) :
    f = g := by
  have h0 : ∀ (ψ : B →ₗ[k] k) (M : FDComod k A) (m : corestrictObj f M ⟶ corestrictObj g M),
      (∀ x : M, Hom.toLinearMap m x = x) →
        ∀ x : M, act (ψ ∘ₗ f.toLinearMap) M x = act (ψ ∘ₗ g.toLinearMap) M x := by
    intro ψ M m hm x
    have h2 := LinearMap.congr_fun (act_comm ψ m) x
    rw [act_corestrictObj, act_corestrictObj] at h2
    exact (hm _).symm.trans (h2.trans (congrArg (fun y => act (ψ ∘ₗ g.toLinearMap) M y) (hm x)))
  have h1 : ∀ ψ : B →ₗ[k] k, ψ ∘ₗ f.toLinearMap = ψ ∘ₗ g.toLinearMap := fun ψ =>
    act_injective fun M => LinearMap.ext (h0 ψ M (ofHom _ (h M)) fun _ => rfl)
  refine DFunLike.ext _ _ fun a => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1
    fun ψ => ?_)
  rw [map_sub, sub_eq_zero]
  exact LinearMap.congr_fun (h1 ψ) a

/-- An endomorphism `f` of a coalgebra that a functional `g` conjugates to the identity: the
action of `g` is natural from the identity functor to corestriction along `f`. -/
def conjTrans (f : A →ₗc[k] A) (g : A →ₗ[k] k)
    (h : ∀ ψ : A →ₗ[k] k, toConv g * toConv ψ = toConv (ψ ∘ₗ f.toLinearMap) * toConv g) :
    𝟭 (FDComod k A) ⟶ corestrict f where
  app M := ofHom (M := M) (N := corestrictObj f M) (act g M) <| by
    refine mem_homSubmodule_of_forall_act_comm _ fun ψ => ?_
    rw [act_corestrictObj]
    have h1 := congrArg (fun x => act (ofConv x) M) (h ψ)
    simpa only [act_mul, ofConv_toConv] using h1
  naturality _ _ m := hom_ext (act_comm g m).symm

/-- Every natural map from the identity functor to corestriction along `f` is the action of a
functional that conjugates `f` to the identity. -/
theorem exists_point_of_natTrans (f : A →ₗc[k] A) (η : 𝟭 (FDComod k A) ⟶ corestrict f) :
    ∃ g : A →ₗ[k] k,
      (∀ ψ : A →ₗ[k] k, toConv g * toConv ψ = toConv (ψ ∘ₗ f.toLinearMap) * toConv g) ∧
        ∀ M, Hom.toLinearMap (M := M) (N := corestrictObj f M) (η.app M) = act g M := by
  obtain ⟨g, hg⟩ := exists_act_eq
    (fun M => show M →ₗ[k] M from
      Hom.toLinearMap (M := M) (N := corestrictObj f M) (η.app M)) fun {_ _} m =>
    (congrArg Hom.toLinearMap (η.naturality m)).symm
  refine ⟨g, fun ψ => WithConv.ofConv_injective (act_injective fun M => ?_), hg⟩
  rw [act_mul, act_mul, ofConv_toConv, ofConv_toConv, ofConv_toConv, ← act_corestrictObj]
  rw [← hg M]
  exact act_comm ψ (η.app M)

end Coalgebra

section Bialgebra

/-- The coefficient of a functional at the image of a vector under a map of comodules. -/
theorem coeffMap_hom {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A]
    [Coalgebra k A] {M N : FDComod k A} (g : M ⟶ N) (ξ : N →ₗ[k] k) (v : M) :
    coeffMap N ξ (Hom.toLinearMap g v) = coeffMap M (ξ ∘ₗ Hom.toLinearMap g) v := by
  rw [coeffMap_apply, coeffMap_apply, LinearMap.rTensor_comp, LinearMap.comp_apply,
    Hom.comm_apply]

variable {k : Type u} {A : Type v} {B : Type w} [Field k] [Ring A] [Bialgebra k A]
  [Ring B] [Bialgebra k B]

/-- A monoidal functor over the forgetful functors is corestriction along a map of bialgebras. -/
theorem exists_bialgHom_of_monoidal_functor (F : FDComod k A ⥤ FDComod k B) [F.Monoidal]
    (e : ∀ M, F.obj M ≃ₗ[k] M)
    (he : ∀ {M N : FDComod k A} (g : M ⟶ N),
      Hom.toLinearMap g ∘ₗ (e M).toLinearMap = (e N).toLinearMap ∘ₗ Hom.toLinearMap (F.map g))
    (hμ : ∀ M N : FDComod k A,
      (e (M ⊗ N)).toLinearMap ∘ₗ Hom.toLinearMap (Functor.LaxMonoidal.μ F M N) =
        TensorProduct.map (e M).toLinearMap (e N).toLinearMap)
    (hε : (e (𝟙_ (FDComod k A))).toLinearMap ∘ₗ Hom.toLinearMap (Functor.LaxMonoidal.ε F) =
      LinearMap.id) :
    ∃ f : A →ₐc[k] B,
      ∀ M, (e M).toLinearMap ∈ homSubmodule (F.obj M) (corestrictObj f.toCoalgHom M) := by
  obtain ⟨f, hf⟩ := exists_coalgHom_of_functor F e he
  have hcoeff : ∀ (M : FDComod k A) (ξ : M →ₗ[k] k) (v : F.obj M),
      coeffMap (F.obj M) (ξ ∘ₗ (e M).toLinearMap) v = f (coeffMap M ξ (e M v)) := by
    intro M ξ v
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_)
    rw [map_sub, sub_eq_zero, ← apply_act,
      show ψ (f (coeffMap M ξ (e M v))) = (ψ ∘ₗ f.toLinearMap) (coeffMap M ξ (e M v)) from rfl,
      ← apply_act, ← act_corestrictObj]
    exact congrArg ξ (LinearMap.congr_fun (act_comm ψ (ofHom (N := corestrictObj f M) _ (hf M))) v)
  have hone : f 1 = 1 := by
    let ι := Hom.toLinearMap (Functor.LaxMonoidal.ε F)
    have h1 : (e (𝟙_ (FDComod k A))) (ι (1 : k)) = (1 : k) := LinearMap.congr_fun hε (1 : k)
    have h2 : (F.obj (𝟙_ (FDComod k A))).coact (ι (1 : k)) = ι (1 : k) ⊗ₜ[k] (1 : B) :=
      Hom.comm_apply (Functor.LaxMonoidal.ε F) (1 : k)
    have h3 := LinearMap.congr_fun (hf (𝟙_ (FDComod k A))) (ι (1 : k))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h3
    rw [h2, h1, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, h1] at h3
    have h4 : (1 : k) ⊗ₜ[k] f 1 = (1 : k) ⊗ₜ[k] (1 : B) := h3
    simpa using congrArg (TensorProduct.lid k B) h4
  have hmul : ∀ a b : A, f (a * b) = f a * f b := by
    intro a b
    let Sa := regularSub (orbitSpan a) fun φ _ hw => regAct_mem_orbitSpan (k := k) a φ hw
    let Sb := regularSub (orbitSpan b) fun φ _ hw => regAct_mem_orbitSpan (k := k) b φ hw
    obtain ⟨x, hx⟩ : ∃ x : Sa, regularSubIncl _ _ x = a :=
      exists_regularSubIncl_eq _ _ (self_mem_orbitSpan a)
    obtain ⟨y, hy⟩ : ∃ y : Sb, regularSubIncl _ _ y = b :=
      exists_regularSubIncl_eq _ _ (self_mem_orbitSpan b)
    let ξ : Sa →ₗ[k] k := Coalgebra.counit ∘ₗ regularSubIncl _ _
    let ζ : Sb →ₗ[k] k := Coalgebra.counit ∘ₗ regularSubIncl _ _
    have ha : coeffMap Sa ξ x = a := (coeffMap_counit_comp _ _ x).trans hx
    have hb : coeffMap Sb ζ y = b := (coeffMap_counit_comp _ _ y).trans hy
    let μ := Functor.LaxMonoidal.μ F Sa Sb
    let θ : (Sa ⊗ Sb : FDComod k A) →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ
    let t : (F.obj Sa ⊗ F.obj Sb : FDComod k B) := (e Sa).symm x ⊗ₜ[k] (e Sb).symm y
    have h1 : (e (Sa ⊗ Sb)) (Hom.toLinearMap μ t) = x ⊗ₜ[k] y :=
      (LinearMap.congr_fun (hμ Sa Sb) t).trans ((TensorProduct.map_tmul _ _ _ _).trans
        (congrArg₂ (· ⊗ₜ[k] ·) ((e Sa).apply_symm_apply x) ((e Sb).apply_symm_apply y)))
    have h2 := hcoeff (Sa ⊗ Sb) θ (Hom.toLinearMap μ t)
    rw [h1] at h2
    have h3 : coeffMap (Sa ⊗ Sb) θ (x ⊗ₜ[k] y) = a * b := by
      rw [← ha, ← hb]
      exact coeffMap_tensor Sa Sb ξ ζ x y
    have h4 : coeffMap (F.obj (Sa ⊗ Sb)) (θ ∘ₗ (e (Sa ⊗ Sb)).toLinearMap)
        (Hom.toLinearMap μ t) = f a * f b := by
      have h5 : coeffMap (F.obj Sa ⊗ F.obj Sb)
          ((θ ∘ₗ (e (Sa ⊗ Sb)).toLinearMap) ∘ₗ Hom.toLinearMap μ) t = f a * f b := by
        rw [LinearMap.comp_assoc, hμ]
        have h6 : θ ∘ₗ TensorProduct.map (e Sa).toLinearMap (e Sb).toLinearMap =
            LinearMap.mul' k k ∘ₗ
              TensorProduct.map (ξ ∘ₗ (e Sa).toLinearMap) (ζ ∘ₗ (e Sb).toLinearMap) := by
          rw [TensorProduct.map_comp]
          rfl
        rw [h6]
        refine (coeffMap_tensor _ _ _ _ _ _).trans ?_
        rw [hcoeff, hcoeff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ha, hb]
      rw [← h5, coeffMap_hom]
    rw [h4, h3] at h2
    exact h2.symm
  refine ⟨{ toCoalgHom := f, map_one' := hone, map_mul' := hmul }, hf⟩

end Bialgebra

end FDComod
