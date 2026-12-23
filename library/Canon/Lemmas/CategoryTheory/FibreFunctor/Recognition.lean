import Canon.Lemmas.CategoryTheory.FibreFunctor.Coalgebra
import Canon.Lemmas.CategoryTheory.FibreFunctor.Generator
import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.Comodule.CoeffSpan
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A category with an exact faithful functor to vector spaces is a category of comodules

For an exact, faithful, `k`-linear functor `F` from an abelian category to finite-dimensional
vector spaces the functor `toComodule F` to the comodules over the coend of `F` is an
equivalence (`toComodule_isEquivalence`). The key step is `exists_coendPairing`: if a minimal
vector `p` covers `Y`, the matrix coefficients of `Y` pair with the space of `p`, whatever
relations hold among them in the coend.
-/

universe w v u

open CategoryTheory Limits TensorProduct

namespace CategoryTheory.FibreFunctor

open scoped Classical DirectSum

attribute [local instance] Abelian.hasFiniteBiproducts coendSumAddCommGroup

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  {F : C ⥤ ModuleCat.{w} k} [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
  {P : C} {p : F.obj P}

/-- The morphism out of `P` with a prescribed value at a minimal vector, linearly in the
value. -/
noncomputable def coverHom (hp : IsMinimal F p) {Y : C} (hY : Covers F p Y) :
    F.obj Y →ₗ[k] (P ⟶ Y) where
  toFun y := (hY y).choose
  map_add' y y' := hp.hom_ext (by
    rw [F.map_add, ModuleCat.hom_add, LinearMap.add_apply, (hY y).choose_spec,
      (hY y').choose_spec, (hY (y + y')).choose_spec])
  map_smul' c y := hp.hom_ext (by
    rw [RingHom.id_apply, F.map_smul, ModuleCat.hom_smul, LinearMap.smul_apply,
      (hY y).choose_spec, (hY (c • y)).choose_spec])

theorem coverHom_map (hp : IsMinimal F p) {Y : C} (hY : Covers F p Y) (f : P ⟶ Y) :
    coverHom hp hY ((F.map f).hom p) = f :=
  hp.hom_ext (hY ((F.map f).hom p)).choose_spec

/-- On a covered object a coefficient `η ⊗ y` is the functional `a ↦ η (F f a)`, `f` taking the
minimal vector to `y`. -/
noncomputable def coverPairing (hp : IsMinimal F p) (Y : C) :
    Module.Dual k (F.obj Y) ⊗[k] F.obj Y →ₗ[k] Module.Dual k (F.obj P) :=
  if hY : Covers F p Y then
    TensorProduct.lift (LinearMap.mk₂ k (fun η y => η ∘ₗ (F.map (coverHom hp hY y)).hom)
      (fun η η' y => LinearMap.add_comp _ _ _) (fun c η y => LinearMap.smul_comp _ _ _)
      (fun η y y' => by rw [map_add, F.map_add, ModuleCat.hom_add, LinearMap.comp_add])
      (fun c η y => by rw [map_smul, F.map_smul, ModuleCat.hom_smul, LinearMap.comp_smul]))
  else 0

theorem coverPairing_tmul (hp : IsMinimal F p) {Y : C} (hY : Covers F p Y) (f : P ⟶ Y)
    (η : Module.Dual k (F.obj Y)) :
    coverPairing hp Y (η ⊗ₜ (F.map f).hom p) = η ∘ₗ (F.map f).hom := by
  rw [coverPairing, dif_pos hY, TensorProduct.lift.tmul, LinearMap.mk₂_apply, coverHom_map]

variable [∀ X, Module.Finite k (F.obj X)] [F.Faithful] [PreservesFiniteColimits F]

omit [Linear k C] [F.Linear k] [PreservesFiniteColimits F] [F.Additive] [PreservesFiniteLimits F]
  [∀ X, Module.Finite k (F.obj X)] [F.Faithful] in
/-- A minimal vector that covers a finite direct sum covers its members. -/
theorem Covers.component {I : Type} [Fintype I] {Y : I → C} (h : Covers F p (⨁ Y)) (i : I) :
    Covers F p (Y i) := by
  refine h.of_surjective (biproduct.π Y i) fun y => ⟨(F.map (biproduct.ι Y i)).hom y, ?_⟩
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, biproduct.ι_π_self, F.map_id]
  rfl

variable (F) in
omit [PreservesFiniteColimits F] in
/-- Finitely many objects are covered by one minimal vector, which covers its own object. -/
theorem exists_isMinimal_covers_finset (S : Finset C) :
    ∃ (P : C) (p : F.obj P), IsMinimal F p ∧ (∀ Y ∈ S, Covers F p Y) ∧ Covers F p P := by
  let e := S.equivFin
  obtain ⟨P, p, hp, hX, hP⟩ :=
    exists_isMinimal_covers F (⨁ fun i => (e.symm i : C))
  refine ⟨P, p, hp, fun Y hY => ?_, hP⟩
  have h := hX.component (e ⟨Y, hY⟩)
  rwa [Equiv.symm_apply_apply] at h

/-- The coefficients of covered objects pair with the space of the minimal vector, through a
linear map defined on the whole coend. -/
theorem exists_coendPairing (hp : IsMinimal F p) :
    ∃ β : CoendCoalgebra F →ₗ[k] Module.Dual k (F.obj P),
      ∀ (Y : C), Covers F p Y → ∀ (f : P ⟶ Y) (η : Module.Dual k (F.obj Y)),
        β (coendMk F Y (η ⊗ₜ (F.map f).hom p)) = η ∘ₗ (F.map f).hom := by
  let D := ⨁ X : C, Module.Dual k (F.obj X) ⊗[k] F.obj X
  let lof := fun Y : C => DirectSum.lof k C (fun X => Module.Dual k (F.obj X) ⊗[k] F.obj X) Y
  let G : ∀ {Q : C} {q : F.obj Q}, IsMinimal F q → D →ₗ[k] Module.Dual k (F.obj Q) :=
    fun hq => DirectSum.toModule k C _ fun X => coverPairing hq X
  have hG : ∀ {Q : C} {q : F.obj Q} (hq : IsMinimal F q) {Y : C}, Covers F q Y →
      ∀ (f : Q ⟶ Y) (η : Module.Dual k (F.obj Y)),
        G hq (lof Y (η ⊗ₜ (F.map f).hom q)) = η ∘ₗ (F.map f).hom := by
    intro Q q hq Y hY f η
    exact (DirectSum.toModule_lof k Y _).trans (coverPairing_tmul hq hY f η)
  have hrel : ∀ t ∈ coendRelations F, ∃ S : Finset C, ∀ {Q : C} {q : F.obj Q}
      (hq : IsMinimal F q), (∀ Y ∈ S, Covers F q Y) → G hq t = 0 := by
    intro t ht
    refine Submodule.span_induction (p := fun t _ => ∃ S : Finset C, ∀ {Q : C} {q : F.obj Q}
      (hq : IsMinimal F q), (∀ Y ∈ S, Covers F q Y) → G hq t = 0) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨X, Y, g, η, v, rfl⟩
      refine ⟨{X, Y}, fun {Q q} hq hS => ?_⟩
      have hX := hS X (Finset.mem_insert_self X {Y})
      have hY := hS Y (Finset.mem_insert_of_mem (Finset.mem_singleton_self Y))
      obtain ⟨f, rfl⟩ := hX v
      have h₂ : (F.map g).hom ((F.map f).hom q) = (F.map (f ≫ g)).hom q := by
        rw [F.map_comp]
        rfl
      rw [map_sub, hG hq hX, h₂, hG hq hY, F.map_comp, ModuleCat.hom_comp, LinearMap.comp_assoc,
        sub_self]
    · exact ⟨∅, fun hq _ => map_zero _⟩
    · rintro s t _ _ ⟨S, hS⟩ ⟨T, hT⟩
      exact ⟨S ∪ T, fun hq h => by
        rw [map_add, hS hq fun Y hY => h Y (Finset.mem_union_left _ hY),
          hT hq fun Y hY => h Y (Finset.mem_union_right _ hY), add_zero]⟩
    · rintro c t _ ⟨S, hS⟩
      exact ⟨S, fun hq h => by rw [map_smul, hS hq h, smul_zero]⟩
  let Dc : Submodule k D := ⨆ (Y : C) (_ : Covers F p Y), LinearMap.range (lof Y)
  have hcov : ∀ t ∈ Dc, ∃ S : Finset C, ∀ {Q : C} {q : F.obj Q} (hq : IsMinimal F q),
      (∀ Y ∈ S, Covers F q Y) → ∀ h : Q ⟶ P, (F.map h).hom q = p →
        G hq t = G hp t ∘ₗ (F.map h).hom := by
    intro t ht
    refine Submodule.iSup_induction (motive := fun t => ∃ S : Finset C, ∀ {Q : C} {q : F.obj Q}
      (hq : IsMinimal F q), (∀ Y ∈ S, Covers F q Y) → ∀ h : Q ⟶ P, (F.map h).hom q = p →
        G hq t = G hp t ∘ₗ (F.map h).hom) _ ht (fun Y s hs => ?_) ?_ ?_
    · by_cases hY : Covers F p Y
      · rw [iSup_pos hY] at hs
        obtain ⟨z, rfl⟩ := hs
        refine ⟨{Y}, fun {Q q} hq hS h hh => ?_⟩
        have hY' := hS Y (Finset.mem_singleton_self Y)
        induction z using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, map_zero, LinearMap.zero_comp]
        | tmul η y =>
          obtain ⟨f, rfl⟩ := hY y
          have h₂ : (F.map f).hom p = (F.map (h ≫ f)).hom q := by
            rw [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hh]
          rw [hG hp hY, h₂, hG hq hY', F.map_comp, ModuleCat.hom_comp, LinearMap.comp_assoc]
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, LinearMap.add_comp]
      · rw [iSup_neg hY, Submodule.mem_bot] at hs
        subst hs
        exact ⟨∅, fun hq _ h _ => by rw [map_zero, map_zero, LinearMap.zero_comp]⟩
    · exact ⟨∅, fun hq _ h _ => by rw [map_zero, map_zero, LinearMap.zero_comp]⟩
    · rintro s t ⟨S, hS⟩ ⟨T, hT⟩
      exact ⟨S ∪ T, fun hq hc h hh => by
        rw [map_add, map_add, hS hq (fun Y hY => hc Y (Finset.mem_union_left _ hY)) h hh,
          hT hq (fun Y hY => hc Y (Finset.mem_union_right _ hY)) h hh, LinearMap.add_comp]⟩
  let φ : Dc →ₗ[k] CoendCoalgebra F := (coendRelations F).mkQ ∘ₗ Dc.subtype
  have hker : LinearMap.ker φ ≤ LinearMap.ker (G hp ∘ₗ Dc.subtype) := by
    rintro ⟨t, ht⟩ ht'
    have htR : t ∈ coendRelations F := (Submodule.Quotient.mk_eq_zero _).1 ht'
    obtain ⟨S, hS⟩ := hrel t htR
    obtain ⟨T, hT⟩ := hcov t ht
    obtain ⟨Q, q, hq, hQ, -⟩ := exists_isMinimal_covers_finset F (insert P (S ∪ T))
    obtain ⟨h, hh⟩ := hQ P (Finset.mem_insert_self _ _) p
    have hsurj : Function.Surjective (F.map h).hom := by
      have hp' : p ∈ LinearMap.range (F.map (Abelian.image.ι h)).hom :=
        ⟨(F.map (Abelian.factorThruImage h)).hom q, by
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, Abelian.image.fac, hh]⟩
      have : IsIso (Abelian.image.ι h) := hp (Abelian.image.ι h) hp'
      have : Epi h := Abelian.image.fac h ▸ epi_comp _ _
      exact (ModuleCat.epi_iff_surjective _).1 inferInstance
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun a => ?_
    obtain ⟨b, rfl⟩ := hsurj a
    have h₁ := hT hq (fun Y hY => hQ Y (Finset.mem_insert_of_mem (Finset.mem_union_right _ hY)))
      h hh
    rw [hS hq fun Y hY => hQ Y (Finset.mem_insert_of_mem (Finset.mem_union_left _ hY))] at h₁
    exact (LinearMap.congr_fun h₁ b).symm
  obtain ⟨β, hβ⟩ := LinearMap.exists_extend
    (((LinearMap.ker φ).liftQ (G hp ∘ₗ Dc.subtype) hker) ∘ₗ φ.quotKerEquivRange.symm.toLinearMap)
  refine ⟨β, fun Y hY f η => ?_⟩
  have ht : lof Y (η ⊗ₜ (F.map f).hom p) ∈ Dc :=
    Submodule.mem_iSup_of_mem Y (Submodule.mem_iSup_of_mem hY (LinearMap.mem_range_self _ _))
  have h := LinearMap.congr_fun hβ ⟨φ ⟨_, ht⟩, LinearMap.mem_range_self φ _⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply] at h
  exact h.trans (hG hp hY f η)

variable (F)

omit [PreservesFiniteLimits F] [F.Faithful] [PreservesFiniteColimits F] [F.Linear k]
  [Linear k C] [Abelian C] [F.Additive] in
/-- The coefficients of the comodule `F Y` are the classes of the coend. -/
theorem coeffMap_toComodule (Y : C) (η : Module.Dual k (F.obj Y)) :
    FDComod.coeffMap ((toComodule F).obj Y) η = coendCoeff F Y η :=
  LinearMap.ext fun y => lid_rTensor_coendCoact F Y η y

variable {F}

omit [PreservesFiniteLimits F] [F.Faithful] [PreservesFiniteColimits F] [F.Linear k]
  [Linear k C] [Abelian C] [F.Additive] in
/-- The value at `a` of a pairing of coefficients acts as `F f a` on `F f p`. -/
theorem act_eq_map {β : CoendCoalgebra F →ₗ[k] Module.Dual k (F.obj P)}
    (hβ : ∀ (Y : C), Covers F p Y → ∀ (f : P ⟶ Y) (η : Module.Dual k (F.obj Y)),
      β (coendMk F Y (η ⊗ₜ (F.map f).hom p)) = η ∘ₗ (F.map f).hom)
    {Y : C} (hY : Covers F p Y) (f : P ⟶ Y) (a : F.obj P) :
    FDComod.act (LinearMap.applyₗ a ∘ₗ β) ((toComodule F).obj Y) ((F.map f).hom p) =
      (F.map f).hom a := by
  refine Module.eval_apply_injective k (V := F.obj Y) (LinearMap.ext fun η => ?_)
  refine (FDComod.apply_act ((toComodule F).obj Y) η _ _).trans ?_
  rw [coeffMap_toComodule]
  exact LinearMap.congr_fun (hβ Y hY f η) a

/-- A subspace of `F Y` stable under all functionals on the coend comes from a subobject. -/
theorem exists_range_eq_of_act_stable {Y : C} (Γ : Submodule k (F.obj Y))
    (hΓ : ∀ φ : CoendCoalgebra F →ₗ[k] k, ∀ x ∈ Γ, FDComod.act φ ((toComodule F).obj Y) x ∈ Γ) :
    ∃ (W : C) (i : W ⟶ Y), Mono i ∧ LinearMap.range (F.map i).hom = Γ := by
  obtain ⟨P, p, hp, hY, hP⟩ := exists_isMinimal_covers F Y
  obtain ⟨β, hβ⟩ := exists_coendPairing hp
  refine exists_range_eq_of_stable hY Γ fun f hf a => ?_
  rw [← act_eq_map hβ hY f a]
  exact hΓ _ _ hf

variable (F)

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Linear k] [Linear k C]
  [Abelian C] [F.Additive] in
instance toComodule_faithful : (toComodule F).Faithful where
  map_injective h := F.map_injective (ModuleCat.hom_ext (congrArg FDComod.Hom.toLinearMap h))

instance toComodule_full : (toComodule F).Full where
  map_surjective {Y Z} φ := by
    let φl : F.obj Y →ₗ[k] F.obj Z := FDComod.Hom.toLinearMap φ
    let Γ : Submodule k (F.obj (Y ⊞ Z)) := LinearMap.ker
      (φl ∘ₗ (F.map (biprod.fst : Y ⊞ Z ⟶ Y)).hom - (F.map biprod.snd).hom)
    have hmem : ∀ x, x ∈ Γ ↔ φl ((F.map (biprod.fst : Y ⊞ Z ⟶ Y)).hom x) =
        (F.map (biprod.snd : Y ⊞ Z ⟶ Z)).hom x := fun x => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply]
    have hstable : ∀ α : CoendCoalgebra F →ₗ[k] k, ∀ x ∈ Γ,
        FDComod.act α ((toComodule F).obj (Y ⊞ Z)) x ∈ Γ := by
      intro α x hx
      rw [hmem] at hx
      refine (hmem _).2 ?_
      have h₁ := LinearMap.congr_fun
        (FDComod.act_comm α ((toComodule F).map (biprod.fst : Y ⊞ Z ⟶ Y))) x
      have h₂ := LinearMap.congr_fun
        (FDComod.act_comm α ((toComodule F).map (biprod.snd : Y ⊞ Z ⟶ Z))) x
      have h₃ := LinearMap.congr_fun (FDComod.act_comm α φ)
        ((F.map (biprod.fst : Y ⊞ Z ⟶ Y)).hom x)
      exact ((congrArg φl h₁).trans h₃).trans
        ((congrArg (FDComod.act α ((toComodule F).obj Z)) hx).trans h₂.symm)
    obtain ⟨W, i, _, hWrange⟩ := exists_range_eq_of_act_stable Γ hstable
    have hinj : Function.Injective (F.map i).hom :=
      (ModuleCat.mono_iff_injective (F.map i)).1 inferInstance
    have htot : ∀ x : F.obj (Y ⊞ Z), x =
        (F.map biprod.inl).hom ((F.map (biprod.fst : Y ⊞ Z ⟶ Y)).hom x) +
          (F.map biprod.inr).hom ((F.map (biprod.snd : Y ⊞ Z ⟶ Z)).hom x) := by
      intro x
      have h := congrArg (fun f => (F.map f).hom x) (biprod.total (X := Y) (Y := Z))
      simp only [F.map_add, F.map_comp, ModuleCat.hom_add, ModuleCat.hom_comp,
        LinearMap.add_apply, LinearMap.comp_apply, F.map_id, ModuleCat.hom_id, LinearMap.id_coe,
        id_eq] at h
      exact h.symm
    have hbij : Function.Bijective (F.map (i ≫ biprod.fst)).hom := by
      constructor
      · refine (injective_iff_map_eq_zero _).2 fun x hx => hinj ?_
        rw [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hx
        have hΓ' : (F.map i).hom x ∈ Γ := hWrange ▸ LinearMap.mem_range_self _ x
        rw [hmem, hx, map_zero] at hΓ'
        rw [htot ((F.map i).hom x), hx, ← hΓ', map_zero, map_zero, map_zero, add_zero]
      · intro y
        have hcomp : ∀ {U V : C} (g : U ⟶ Y ⊞ Z) (h : Y ⊞ Z ⟶ V) (u : F.obj U),
            (F.map h).hom ((F.map g).hom u) = (F.map (g ≫ h)).hom u := fun g h u => by
          rw [F.map_comp]
          rfl
        have hy : (F.map biprod.inl).hom y + (F.map (biprod.inr : Z ⟶ Y ⊞ Z)).hom (φl y) ∈ Γ := by
          simp only [hmem, map_add, hcomp, biprod.inl_fst, biprod.inr_fst, biprod.inl_snd,
            biprod.inr_snd, F.map_id, F.map_zero]
          simp
        rw [← hWrange] at hy
        obtain ⟨x, hx⟩ := hy
        refine ⟨x, ?_⟩
        rw [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_add, hcomp, hcomp,
          biprod.inl_fst, biprod.inr_fst, F.map_id, F.map_zero]
        simp
    have : IsIso (F.map (i ≫ biprod.fst)) := (ConcreteCategory.isIso_iff_bijective _).2 hbij
    have : IsIso (i ≫ biprod.fst) := isIso_of_reflects_iso _ F
    refine ⟨inv (i ≫ biprod.fst) ≫ i ≫ biprod.snd, FDComod.hom_ext (LinearMap.ext fun y => ?_)⟩
    obtain ⟨x, rfl⟩ := hbij.2 y
    change (F.map (inv (i ≫ biprod.fst) ≫ i ≫ biprod.snd)).hom
      ((F.map (i ≫ biprod.fst)).hom x) = φl ((F.map (i ≫ biprod.fst)).hom x)
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, IsIso.hom_inv_id_assoc,
      F.map_comp, F.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearMap.comp_apply]
    exact ((hmem _).1 (hWrange ▸ LinearMap.mem_range_self _ x)).symm

instance toComodule_essSurj : (toComodule F).EssSurj where
  mem_essImage M := by
    let b := Module.finBasis k M
    have hsupp : ∀ c : CoendCoalgebra F, ∃ S : Finset C,
        c ∈ ⨆ Y ∈ S, LinearMap.range (coendMk F Y) := by
      intro c
      obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective (coendRelations F) c
      induction t using DirectSum.induction_on with
      | zero => exact ⟨∅, by rw [map_zero]; exact zero_mem _⟩
      | of Y z =>
        exact ⟨{Y}, Submodule.mem_iSup_of_mem Y
          (Submodule.mem_iSup_of_mem (Finset.mem_singleton_self Y) ⟨z, rfl⟩)⟩
      | add s t hs ht =>
        obtain ⟨S, hS⟩ := hs
        obtain ⟨T, hT⟩ := ht
        refine ⟨S ∪ T, ?_⟩
        rw [map_add, Finset.iSup_union]
        exact Submodule.add_mem_sup hS hT
    choose S hS using fun il : _ × _ =>
      hsupp (FDComod.coeffMap M (b.coord il.1) (b il.2))
    obtain ⟨P, p, hp, hcov, hP⟩ := exists_isMinimal_covers_finset F (Finset.univ.biUnion S)
    obtain ⟨β, hβ⟩ := exists_coendPairing hp
    let U : Submodule k (CoendCoalgebra F) :=
      ⨆ (Y : C) (_ : Covers F p Y), LinearMap.range (coendMk F Y)
    have hU : ∀ (ξ : Module.Dual k M) (m : M), FDComod.coeffMap M ξ m ∈ U := by
      intro ξ m
      have hbase : ∀ i l, FDComod.coeffMap M (b.coord i) (b l) ∈ U := fun i l =>
        (iSup₂_le fun Y hY => le_iSup₂_of_le Y
          (hcov Y (Finset.mem_biUnion.2 ⟨(i, l), Finset.mem_univ _, hY⟩)) le_rfl :
            (⨆ Y ∈ S (i, l), LinearMap.range (coendMk F Y)) ≤ U) (hS (i, l))
      have hξ : FDComod.coeffMap M ξ m =
          ∑ i, ξ (b i) • ∑ l, b.repr m l • FDComod.coeffMap M (b.coord i) (b l) := by
        simp only [← map_smul (FDComod.coeffMap M (b.coord _)), ← map_sum, b.sum_repr]
        let L : Module.Dual k M →ₗ[k] CoendCoalgebra F :=
          (TensorProduct.lid k (CoendCoalgebra F)).toLinearMap ∘ₗ
            LinearMap.applyₗ (M.coact m) ∘ₗ LinearMap.rTensorHom (CoendCoalgebra F)
        have hL : ∀ ζ, FDComod.coeffMap M ζ m = L ζ := fun ζ => rfl
        simp only [hL]
        conv_lhs => rw [← b.sum_dual_apply_smul_coord ξ]
        simp only [map_sum, map_smul]
        rfl
      rw [hξ]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hbase i l))
    have hUrule : ∀ c ∈ U, ∀ a,
        FDComod.regAct (LinearMap.applyₗ a ∘ₗ β) c = coendMk F P (β c ⊗ₜ a) ∧
          β c p = Coalgebra.counit c := by
      intro c hc
      refine Submodule.iSup_induction (motive := fun c => ∀ a,
        FDComod.regAct (LinearMap.applyₗ a ∘ₗ β) c = coendMk F P (β c ⊗ₜ a) ∧
          β c p = Coalgebra.counit c) _ hc (fun Y d hd => ?_) (fun a => ?_) (fun c d hc hd a => ?_)
      · by_cases hY : Covers F p Y
        · rw [iSup_pos hY] at hd
          obtain ⟨z, rfl⟩ := hd
          intro a
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul η y =>
            obtain ⟨f, rfl⟩ := hY y
            refine ⟨?_, ?_⟩
            · rw [hβ Y hY f η, coendMk_map]
              have h := FDComod.coeffMap_act ((toComodule F).obj Y) η
                (LinearMap.applyₗ a ∘ₗ β) ((F.map f).hom p)
              rw [act_eq_map hβ hY f a, coeffMap_toComodule] at h
              exact h.symm
            · rw [hβ Y hY f η]
              exact (coendCounit_coendMk F Y η _).symm
          | add u v hu hv =>
            simp only [map_add, LinearMap.add_apply, hu.1, hu.2, hv.1, hv.2,
              TensorProduct.add_tmul, and_self]
        · rw [iSup_neg hY, Submodule.mem_bot] at hd
          subst hd
          intro a
          simp
      · simp
      · simp only [map_add, LinearMap.add_apply, (hc a).1, (hc a).2, (hd a).1, (hd a).2,
          TensorProduct.add_tmul, and_self]
    let Φ : M → (F.obj P →ₗ[k] M) := fun m =>
      ∑ i, (β (FDComod.coeffMap M (b.coord i) m)).smulRight (b i)
    have hΦ : ∀ m a, Φ m a = FDComod.act (LinearMap.applyₗ a ∘ₗ β) M m := by
      intro m a
      conv_rhs => rw [← b.sum_repr (FDComod.act _ M m)]
      simp only [Φ, LinearMap.sum_apply, LinearMap.smulRight_apply, ← Module.Basis.coord_apply,
        FDComod.apply_act, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply]
    have hΦhom : ∀ m, ∀ a, M.coact (Φ m a) =
        (Φ m).rTensor _ (coendCoact F P a) := by
      intro m a
      refine tensor_ext_of_dual fun ξ => ?_
      rw [← FDComod.coeffMap_apply, hΦ, FDComod.coeffMap_act, (hUrule _ (hU ξ m) a).1,
        ← LinearMap.rTensor_comp_apply, lid_rTensor_coendCoact]
      congr 2
      refine LinearMap.ext fun a' => ?_
      rw [LinearMap.comp_apply, hΦ, FDComod.apply_act]
      rfl
    let PS : Fin (Module.finrank k M) → C := fun _ => P
    let πl : F.obj (⨁ PS) →ₗ[k] M := ∑ l, Φ (b l) ∘ₗ (F.map (biproduct.π PS l)).hom
    have hπ : ∀ x, πl x = ∑ l, Φ (b l) ((F.map (biproduct.π PS l)).hom x) := fun x => by
      simp only [πl, LinearMap.sum_apply, LinearMap.comp_apply]
    have hπhom : M.coact ∘ₗ πl = πl.rTensor _ ∘ₗ coendCoact F (⨁ PS) := by
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hπ, map_sum]
      change _ = LinearMap.rTensorHom (CoendCoalgebra F) πl (coendCoact F (⨁ PS) x)
      simp only [πl]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hΦhom, coendCoact_map, ← LinearMap.rTensor_comp_apply]
      rfl
    let π : (toComodule F).obj (⨁ PS) ⟶ M :=
      FDComod.ofHom (M := (toComodule F).obj (⨁ PS)) πl hπhom
    have hsurj : Function.Surjective πl := by
      intro m
      refine ⟨∑ l, b.repr m l • (F.map (biproduct.ι PS l)).hom p, ?_⟩
      have hone : ∀ l, πl ((F.map (biproduct.ι PS l)).hom p) = b l := by
        intro l
        have hι : ∀ j, (F.map (biproduct.π PS j)).hom ((F.map (biproduct.ι PS l)).hom p) =
            (F.map (biproduct.ι PS l ≫ biproduct.π PS j)).hom p := fun j => by
          rw [F.map_comp]
          rfl
        rw [hπ, Finset.sum_eq_single l]
        · rw [hι, biproduct.ι_π_self, F.map_id]
          refine (hΦ (b l) p).trans
            (Module.eval_apply_injective k (V := M) (LinearMap.ext fun ξ => ?_))
          rw [Module.Dual.eval_apply, Module.Dual.eval_apply, FDComod.apply_act,
            LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
            (hUrule _ (hU ξ (b l)) p).2, FDComod.counit_coeffMap]
        · intro j _ hj
          rw [hι, biproduct.ι_π_ne _ (Ne.symm hj), F.map_zero]
          exact map_zero _
        · intro h
          exact absurd (Finset.mem_univ l) h
      simp only [map_sum, map_smul, hone, b.sum_repr]
    obtain ⟨W, i, _, hWrange⟩ := exists_range_eq_of_act_stable (LinearMap.ker πl) fun α x hx => by
      rw [LinearMap.mem_ker] at hx
      change πl (FDComod.act α ((toComodule F).obj (⨁ PS)) x) = 0
      have h := FDComod.act_comm α π
      exact (congrArg (fun g => g x) h).trans
        ((congrArg (FDComod.act α M) hx).trans (map_zero _))
    let q : F.obj (⨁ PS) →ₗ[k] F.obj (cokernel i) := (F.map (cokernel.π i)).hom
    have hq : Function.Surjective q := (ModuleCat.epi_iff_surjective _).1 inferInstance
    have hkerq : LinearMap.ker q = LinearMap.ker πl := by
      rw [← hWrange]
      have h : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).map F |>.Exact :=
        (ShortComplex.exact_cokernel i).map_of_epi_of_preservesCokernel F inferInstance
          inferInstance
      exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 h).symm
    let ψ : F.obj (cokernel i) →ₗ[k] M :=
      (LinearMap.ker q).liftQ πl hkerq.le ∘ₗ
        (q.quotKerEquivOfSurjective hq).symm.toLinearMap
    have hψ : ∀ x, ψ (q x) = πl x := by
      intro x
      have h : (q.quotKerEquivOfSurjective hq).symm (q x) = Submodule.Quotient.mk x := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, h, Submodule.liftQ_apply]
    have hψcomm : M.coact ∘ₗ ψ = ψ.rTensor _ ∘ₗ coendCoact F (cokernel i) := by
      refine LinearMap.ext fun y => ?_
      obtain ⟨x, rfl⟩ := hq y
      have h : ψ ∘ₗ q = πl := LinearMap.ext hψ
      refine (congrArg M.coact (hψ x)).trans ?_
      refine (LinearMap.congr_fun hπhom x).trans ?_
      change _ = ψ.rTensor _ (coendCoact F (cokernel i) (q x))
      rw [coendCoact_map, ← LinearMap.rTensor_comp_apply]
      exact (congrArg (fun g => g.rTensor _ (coendCoact F (⨁ PS) x)) h).symm
    have hψbij : Function.Bijective ψ := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun m => ?_⟩
      · obtain ⟨x, rfl⟩ := hq y
        rw [hψ] at hy
        rw [← LinearMap.mem_ker, hkerq]
        exact hy
      · obtain ⟨x, rfl⟩ := hsurj m
        exact ⟨q x, hψ x⟩
    exact ⟨cokernel i, ⟨FDComod.isoOfBijective
      (FDComod.ofHom (M := (toComodule F).obj (cokernel i)) ψ hψcomm) hψbij⟩⟩

/-- An abelian linear category with an exact faithful linear functor to finite-dimensional vector
spaces is the category of finite-dimensional comodules over the coend of the functor. -/
theorem toComodule_isEquivalence : (toComodule F).IsEquivalence := { }

end CategoryTheory.FibreFunctor
