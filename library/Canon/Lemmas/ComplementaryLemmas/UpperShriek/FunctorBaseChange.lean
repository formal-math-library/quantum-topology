import Canon.Lemmas.ComplementaryLemmas.UpperShriek.GermOf

/-!
# The base change law of exceptional inverse images

For a pushout square of a finite ring map `f` and an étale ring map `u`, the two composition
isomorphisms identify the extension of scalars of `Hom(B, M)` with the `Hom` of the extension of
scalars by base change of linear maps (`compIso_baseChange`).
-/

noncomputable section

universe u

open CategoryTheory Filter TensorProduct

namespace ComplementaryLemmas.UpperShriek

variable {A B A' B' : CommRingCat.{u}}

theorem eqToHom_germOf {f g : A ⟶ B} (h : f = g) (hq : f.hom.QuasiFinite)
    (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite) (ht' : g.hom.FiniteType) {M : ModuleCat.{u} A}
    (w : (functor f hq ht).obj M = (functor g hq' ht').obj M) (φ : B → M) :
    eqToHom w (germOf f hq ht φ) = germOf g hq' ht' φ := by
  subst h
  rfl

/-- Base change of a linear map along a pushout of rings. -/
theorem exists_baseChange {A S B T M : Type*} [CommRing A] [CommRing S] [CommRing B] [CommRing T]
    [Algebra A S] [Algebra A B] [Algebra A T] [Algebra S T] [Algebra B T] [IsScalarTower A S T]
    [IsScalarTower A B T] [Algebra.IsPushout A S B T] [AddCommGroup M] [Module A M]
    (φ : B →ₗ[A] M) : ∃ ψ : T →ₗ[S] S ⊗[A] M, ∀ b, ψ (algebraMap B T b) = 1 ⊗ₜ φ b :=
  ⟨φ.baseChange S ∘ₗ (Algebra.IsPushout.equiv A S B T).symm.toLinearMap, fun b => by
    have : (Algebra.IsPushout.equiv A S B T).symm (algebraMap B T b) = 1 ⊗ₜ b := by
      rw [AlgEquiv.symm_apply_eq, Algebra.IsPushout.equiv_tmul, map_one, one_mul]
    exact (congrArg (φ.baseChange S) this).trans (LinearMap.baseChange_tmul ..)⟩

section

variable {f : A ⟶ B} {u : A ⟶ A'} {u' : B ⟶ B'} {f' : A' ⟶ B'}

open ChangeOfRings in
/-- The first half of the base change law: `φ ∘ τ` is `1 ⊗ φ`. -/
theorem compIso_hom_app_baseChange_left [IsNoetherianRing A] [IsNoetherianRing B]
    (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (hqu' : u'.hom.QuasiFinite)
    (htu' : u'.hom.FiniteType) (hf : f.hom.Finite) (M : ModuleCat.{u} A)
    (φ : (ModuleCat.coextendScalars f.hom).obj M) {τ : B' → B} (h : IsTraceOf u' τ) :
    (compIso f u' hq ht hqu' htu').hom.app M (germOf (f ≫ u') (hqu'.comp hq) (htu'.comp ht)
      fun t => φ (τ t)) = extendMap u' hqu' htu' h _
        ((1 : B') ⊗ₜ[B, u'.hom] coextendMap f hq ht M φ) := by
  let := f.hom.toAlgebra
  let := u'.hom.toAlgebra
  let := (f ≫ u').hom.toAlgebra
  have : IsScalarTower A B B' := .of_algebraMap_eq' rfl
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  have : Algebra.QuasiFinite B B' := hqu'
  have : Algebra.FiniteType B B' := htu'
  have : Algebra.QuasiFinite A B' := hqu'.comp hq
  have : Algebra.FiniteType A B' := htu'.comp ht
  have : Module.Finite A B := hf
  refine (h.choose_spec.compMap_left (coextendLinear f φ)).trans
    (Eq.trans ?_ (h.choose_spec.tensorMap_tmul (M := Shriek A B M) 1
      (germ A (coextendLinear f φ))).symm)
  refine congrArg (germ B) (funext fun t => ?_)
  rw [smul_germ _ (linearMap_mem_nearlyLinear _), one_mul]
  exact congrArg (germ A) (funext fun b => congrArg φ (mul_comm b _))

open ChangeOfRings in
/-- The second half of the base change law: `φ ∘ τ'` is the base change of `φ`. -/
theorem compIso_hom_app_baseChange_right [IsNoetherianRing A] (h : IsPushout f u u' f')
    (hqu : u.hom.QuasiFinite) (htu : u.hom.FiniteType) (hqu' : u'.hom.QuasiFinite)
    (htu' : u'.hom.FiniteType) (hq' : f'.hom.QuasiFinite) (ht' : f'.hom.FiniteType)
    (hf : f.hom.Finite) (hu : u.hom.Etale) (hf' : f'.hom.Finite) (M : ModuleCat.{u} A)
    (φ : (ModuleCat.coextendScalars f.hom).obj M) {τ : A' → A} (hτ : IsTraceOf u τ) {τ' : B' → B}
    (hτ' : IsTraceOf u' τ') :
    ∃ ψ : (ModuleCat.coextendScalars f'.hom).obj ((functor u hqu htu).obj M),
      (compIso u f' hqu htu hq' ht').hom.app M (germOf (u ≫ f') (hq'.comp hqu) (ht'.comp htu)
        fun t => φ (τ' t)) = coextendMap f' hq' ht' _ ψ ∧
      ∀ b, ψ (u'.hom b) = extendMap u hqu htu hτ M ((1 : A') ⊗ₜ[A, u.hom] φ b) := by
  let := f.hom.toAlgebra
  let := u.hom.toAlgebra
  let := u'.hom.toAlgebra
  let := f'.hom.toAlgebra
  let := (u ≫ f').hom.toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq' rfl
  have : IsScalarTower A B B' := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w).symm
  have : Algebra.IsPushout A B A' B' := CommRingCat.isPushout_iff_isPushout.1 h
  have : Algebra.IsPushout A A' B B' := this.symm
  have : Algebra.QuasiFinite A A' := hqu
  have : Algebra.FiniteType A A' := htu
  have : Algebra.QuasiFinite B B' := hqu'
  have : Algebra.FiniteType B B' := htu'
  have : Algebra.QuasiFinite A' B' := hq'
  have : Algebra.FiniteType A' B' := ht'
  have : Algebra.QuasiFinite A B' := hq'.comp hqu
  have : Algebra.FiniteType A B' := ht'.comp htu
  have : Module.Finite A B := hf
  have : Module.Finite A' B' := hf'
  have : Algebra.Etale A A' := hu
  obtain ⟨ψ, hψ⟩ := exists_baseChange (S := A') (T := B') (coextendLinear f φ)
  let ψ' : B' →ₗ[A'] Shriek A A' M := (hτ.choose_spec.tensorMap M).comp ψ
  refine ⟨(ModuleCat.CoextendScalars.equiv f'.hom ((functor u hqu htu).obj M)).symm
    { toFun := fun b => ψ' b
      map_add' := fun x y => map_add ψ' x y
      map_smul' := fun a x => map_smul ψ' a x },
    hτ.choose_spec.compMap_right hτ'.choose_spec (coextendLinear f φ) ψ hψ, fun b => ?_⟩
  exact congrArg (hτ.choose_spec.tensorMap M) (hψ b)

open ChangeOfRings in
/-- For finite `f`, étale `u` and `B' = B ⊗ A'` the two composition isomorphisms send `1 ⊗ φ` to the
map `b ⊗ 1 ↦ 1 ⊗ φ b`. -/
theorem compIso_baseChange [IsNoetherianRing A] [IsNoetherianRing B] [IsNoetherianRing A']
    (h : IsPushout f u u' f') (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType)
    (hqu : u.hom.QuasiFinite) (htu : u.hom.FiniteType) (hqu' : u'.hom.QuasiFinite)
    (htu' : u'.hom.FiniteType) (hq' : f'.hom.QuasiFinite) (ht' : f'.hom.FiniteType)
    (hf : f.hom.Finite) (hu : u.hom.Etale) (hu' : u'.hom.Etale) (hf' : f'.hom.Finite)
    (M : ModuleCat.{u} A) (φ : (ModuleCat.coextendScalars f.hom).obj M) (b : B) :
    let e : (functor (f ≫ u') (hqu'.comp hq) (htu'.comp ht)).obj M ⟶
        (functor (u ≫ f') (hq'.comp hqu) (ht'.comp htu)).obj M := eqToHom (by simp only [h.w])
    let x := e ((compIso f u' hq ht hqu' htu').inv.app M ((etaleIso u' hqu' htu' hu').inv.app _
      ((1 : B') ⊗ₜ[B, u'.hom] (finiteIso f hq ht hf).inv.app M φ)))
    (etaleIso u hqu htu hu).hom.app M ((finiteIso f' hq' ht' hf').hom.app _
      ((compIso u f' hqu htu hq' ht').hom.app M x) (u'.hom b)) = (1 : A') ⊗ₜ[A, u.hom] φ b := by
  have hτ := (exists_isTraceOf u hqu hu).choose_spec
  have hτ' := (exists_isTraceOf u' hqu' hu').choose_spec
  obtain ⟨ψ, h1, h2⟩ := compIso_hom_app_baseChange_right h hqu htu hqu' htu' hq' ht' hf hu hf' M φ
    hτ hτ'
  intro e x
  have hx : x = germOf (u ≫ f') (hq'.comp hqu) (ht'.comp htu)
      fun t => φ ((exists_isTraceOf u' hqu' hu').choose t) := by
    refine Eq.trans (congrArg e ?_) (eqToHom_germOf h.w _ _ _ _ _ _)
    refine (congrArg ((compIso f u' hq ht hqu' htu').inv.app M)
      (compIso_hom_app_baseChange_left hq ht hqu' htu' hf M φ hτ').symm).trans ?_
    exact congr($((compIso f u' hq ht hqu' htu').hom_inv_id_app M) _)
  have h3 : (finiteIso f' hq' ht' hf').hom.app _ (coextendMap f' hq' ht' _ ψ) = ψ :=
    congr($(coextendMap_finiteIso_hom_app f' hq' ht' hf' _) ψ)
  rw [hx, h1, h3, h2]
  exact congr($(extendMap_etaleIso_hom_app u hqu htu hu M) _)

end

end ComplementaryLemmas.UpperShriek
