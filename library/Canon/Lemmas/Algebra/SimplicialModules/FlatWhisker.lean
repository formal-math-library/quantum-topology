import Canon.Lemmas.Algebra.SimplicialModules.WhiskerEquiv
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.RingHom.Flat

/-!
# Tensor products with modules that are semifree over a flat algebra

K-flat modules with a differential are closed under split extensions and under restriction along
flat maps of rings.  So a map of simplicial modules bijective on total homology, from a levelwise
semifree module to one that is levelwise semifree over a levelwise flat simplicial algebra, stays
so after tensoring with any simplicial module with a differential.

## Main results

* `SimplicialDifferential.IsKFlat.of_split`, `SimplicialDifferential.IsKFlat.restrict`.
* `SimplicialDifferential.IsTotalEquiv.whiskerRight_of_flat`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TensorProduct

namespace SimplicialDifferential

section Module

variable {R : Type u} [CommRing R] {C C₁ C₃ : ModuleCat.{u} R}

/-- K-flatness does not change when differential and sign are negated. -/
theorem IsKFlat.neg {d ε : C ⟶ C} (h : IsKFlat d ε) : IsKFlat (-d) (-ε) := by
  intro M t ht
  let D : C ⊗[R] M →ₗ[R] C ⊗[R] M := (d ▷ M + ε ⊗ₘ t : C ⊗ M ⟶ C ⊗ M).hom
  let D' : C ⊗[R] M →ₗ[R] C ⊗[R] M := ((-d) ▷ M + (-ε) ⊗ₘ t : C ⊗ M ⟶ C ⊗ M).hom
  have hD : D' = -D := TensorProduct.ext' fun c x => by
    change (-(d c)) ⊗ₜ[R] x + (-(ε c)) ⊗ₜ[R] t x = -(d c ⊗ₜ[R] x + ε c ⊗ₜ[R] t x)
    rw [TensorProduct.neg_tmul, TensorProduct.neg_tmul, neg_add]
  have h' : Function.Exact D D := h M t ht
  intro z
  change D' z = 0 ↔ z ∈ Set.range D'
  rw [hD, LinearMap.neg_apply, neg_eq_zero]
  refine (h' z).trans ⟨fun ⟨y, hy⟩ => ⟨-y, ?_⟩, fun ⟨y, hy⟩ => ⟨-y, ?_⟩⟩
  · rw [LinearMap.neg_apply, map_neg, neg_neg, hy]
  · rw [map_neg]
    exact hy

/-- A split extension of K-flat modules with differentials is K-flat. -/
theorem IsKFlat.of_split {d ε : C ⟶ C} {d₁ ε₁ : C₁ ⟶ C₁} {d₃ ε₃ : C₃ ⟶ C₃} (f : C₁ ⟶ C)
    (p : C ⟶ C₃) (r : C ⟶ C₁) (hr : f ≫ r = 𝟙 C₁) (hfp : Function.Exact f p)
    (hp : Function.Surjective p) (hd₂ : d ≫ d = 0) (hεd : ε ≫ d = -(d ≫ ε))
    (hfd : d₁ ≫ f = f ≫ d) (hfε : ε₁ ≫ f = f ≫ ε) (hpd : d ≫ p = p ≫ d₃)
    (hpε : ε ≫ p = p ≫ ε₃) (h₁ : IsKFlat d₁ ε₁) (h₃ : IsKFlat d₃ ε₃) : IsKFlat d ε := by
  intro M t ht
  let D : C ⊗[R] M →ₗ[R] C ⊗[R] M := (d ▷ M + ε ⊗ₘ t : C ⊗ M ⟶ C ⊗ M).hom
  let D₁ : C₁ ⊗[R] M →ₗ[R] C₁ ⊗[R] M := (d₁ ▷ M + ε₁ ⊗ₘ t : C₁ ⊗ M ⟶ C₁ ⊗ M).hom
  let D₃ : C₃ ⊗[R] M →ₗ[R] C₃ ⊗[R] M := (d₃ ▷ M + ε₃ ⊗ₘ t : C₃ ⊗ M ⟶ C₃ ⊗ M).hom
  let F : C₁ ⊗[R] M →ₗ[R] C ⊗[R] M := f.hom.rTensor M
  let P : C ⊗[R] M →ₗ[R] C₃ ⊗[R] M := p.hom.rTensor M
  have hinj : Function.Injective F := by
    refine Function.LeftInverse.injective (g := r.hom.rTensor M) fun z => ?_
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← ModuleCat.hom_comp, hr]
    simp
  have hF : F ∘ₗ D₁ = D ∘ₗ F := TensorProduct.ext' fun c x => by
    change F (d₁ c ⊗ₜ[R] x + ε₁ c ⊗ₜ[R] t x) = d (f c) ⊗ₜ[R] x + ε (f c) ⊗ₜ[R] t x
    rw [map_add]
    exact congrArg₂ (· + ·) (congrArg (· ⊗ₜ[R] x) (ConcreteCategory.congr_hom hfd c))
      (congrArg (· ⊗ₜ[R] t x) (ConcreteCategory.congr_hom hfε c))
  have hP : P ∘ₗ D = D₃ ∘ₗ P := TensorProduct.ext' fun c x => by
    change P (d c ⊗ₜ[R] x + ε c ⊗ₜ[R] t x) = d₃ (p c) ⊗ₜ[R] x + ε₃ (p c) ⊗ₜ[R] t x
    rw [map_add]
    exact congrArg₂ (· + ·) (congrArg (· ⊗ₜ[R] x) (ConcreteCategory.congr_hom hpd c))
      (congrArg (· ⊗ₜ[R] t x) (ConcreteCategory.congr_hom hpε c))
  exact exact_middle (D₁ := D₁.toAddMonoidHom) (D := D.toAddMonoidHom) (D₃ := D₃.toAddMonoidHom)
    F.toAddMonoidHom P.toAddMonoidHom hinj (rTensor_exact M hfp hp)
    (LinearMap.rTensor_surjective M hp) (fun a => LinearMap.congr_fun hF a)
    (fun a => LinearMap.congr_fun hP a) (h₁ M t ht) (h₃ M t ht)
    (tensorDifferential_comp_self d ε t hd₂ hεd ht.apply_apply_eq_zero)

/-- A product of two flat modules is flat. -/
theorem flat_prod (M M' : Type u) [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']
    [Module.Flat R M] [Module.Flat R M'] : Module.Flat R (M × M') := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ f hf
  have key : f.lTensor (M × M') = (TensorProduct.prodLeft R R M M' N').symm.toLinearMap ∘ₗ
      (f.lTensor M).prodMap (f.lTensor M') ∘ₗ (TensorProduct.prodLeft R R M M' N).toLinearMap :=
    TensorProduct.ext' fun x y => by
      obtain ⟨x, x'⟩ := x
      simp
  rw [key]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, LinearMap.coe_prodMap]
  exact (LinearEquiv.injective _).comp
    (((Module.Flat.lTensor_preserves_injective_linearMap f hf).prodMap
      (Module.Flat.lTensor_preserves_injective_linearMap f hf)).comp (LinearEquiv.injective _))

variable {S : Type u} [CommRing S] [Algebra R S] [Module.Flat R S] {N : Type u} [AddCommGroup N]
  [Module R N] [Module S N] [IsScalarTower R S N]

/-- K-flat modules with differentials over a flat algebra are K-flat over the base. -/
theorem IsKFlat.restrict (d ε : N →ₗ[S] N)
    (h : IsKFlat (R := S) (C := ModuleCat.of S N) (ModuleCat.ofHom d) (ModuleCat.ofHom ε)) :
    IsKFlat (R := R) (C := ModuleCat.of R N) (ModuleCat.ofHom (d.restrictScalars R))
      (ModuleCat.ofHom (ε.restrictScalars R)) := by
  intro M t ht
  let t' : S ⊗[R] M →ₗ[S] S ⊗[R] M := t.hom.baseChange S
  have ht' : Function.Exact t' t' := Module.Flat.lTensor_exact S ht
  let e : N ⊗[S] (S ⊗[R] M) ≃ₗ[R] N ⊗[R] M :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S N M).restrictScalars R
  let D : N ⊗[R] M →ₗ[R] N ⊗[R] M :=
    (d.restrictScalars R).rTensor M + TensorProduct.map (ε.restrictScalars R) t.hom
  let D' : N ⊗[S] (S ⊗[R] M) →ₗ[S] N ⊗[S] (S ⊗[R] M) :=
    d.rTensor _ + TensorProduct.map ε t'
  have hD' : Function.Exact D' D' := h (ModuleCat.of S (S ⊗[R] M)) (ModuleCat.ofHom t') ht'
  have hcomm : ∀ z, e (D' z) = D (e z) := by
    have : e.toAddMonoidHom.comp D'.toAddMonoidHom =
        D.toAddMonoidHom.comp e.toAddMonoidHom := by
      refine AddMonoidHom.ext fun z => ?_
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul x y =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
        | tmul s m => simp [e, D, D', t']
    exact fun z => DFunLike.congr_fun this z
  change Function.Exact D D
  intro z
  obtain ⟨z, rfl⟩ := e.surjective z
  rw [← hcomm]
  refine e.map_eq_zero_iff.trans ((hD' z).trans ?_)
  refine ⟨fun ⟨y, hy⟩ => ⟨e y, by rw [← hcomm, hy]⟩, fun ⟨y, hy⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective y
  exact ⟨y, e.injective (by rw [hcomm, hy])⟩

end Module

variable {A R : SimplicialObject CommRingCat.{u}}

/-- The second projection of pairs. -/
noncomputable def sndHom (K L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :
    prodModule K L ⟶ L :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom (AddMonoidHom.snd (K.obj n) (L.obj n))
      naturality := fun _ _ _ => AddCommGrpCat.ext fun _ => rfl }
    fun _ _ _ => rfl

variable {v : A ⋙ forget₂ CommRingCat RingCat ⟶ R ⋙ forget₂ CommRingCat RingCat}
  {T : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)} {dT εT : T ⟶ T}
  {K N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
  {d e : K ⟶ K} {δ : N ⟶ N}
  {g : K ⟶ (PresheafOfModules.restrictScalars v).obj T}

/-- A levelwise semifree module over a levelwise flat algebra is levelwise K-flat and flat. -/
theorem IsLevelwiseSemifree.isKFlat_restrictScalars (h : IsLevelwiseSemifree dT εT)
    (hv : ∀ n, (v.app n).hom.Flat) (n : SimplexCategoryᵒᵖ) :
    IsKFlat (R := A.obj n) (C := ((PresheafOfModules.restrictScalars v).obj T).obj n)
        (((PresheafOfModules.restrictScalars v).map dT).app n)
        (((PresheafOfModules.restrictScalars v).map εT).app n) ∧
      Module.Flat (A.obj n) (((PresheafOfModules.restrictScalars v).obj T).obj n) := by
  let algebraLevel : Algebra (A.obj n) (R.obj n) := (v.app n).hom.toAlgebra
  have : Module.Flat (A.obj n) (R.obj n) := hv n
  let moduleLevel : Module (A.obj n) (T.obj n) := Module.compHom _ (algebraMap (A.obj n) (R.obj n))
  have : IsScalarTower (A.obj n) (R.obj n) (T.obj n) := ⟨fun a s x => mul_smul _ _ _⟩
  obtain ⟨ι, b, rank, hb⟩ := h.exists_basis n
  refine ⟨IsKFlat.restrict (R := A.obj n) (S := R.obj n) (N := T.obj n) (dT.app n).hom
    (εT.app n).hom ?_, ?_⟩
  · exact isKFlat_of_basis (R := R.obj n) (C := T.obj n) _ _ b rank
      (congrArg (fun f : T ⟶ T => f.app n) h.d_d) (congrArg (fun f : T ⟶ T => f.app n) h.e_d)
      (fun i => (hb i).1) fun i => (hb i).2
  · have : Module.Free (R.obj n) (T.obj n) := Module.Free.of_basis b
    exact Module.Flat.trans (A.obj n) (R.obj n) (T.obj n)

/-- **Tensor products keep bijectivity on total homology for maps to modules that are semifree
over a flat algebra.** -/
theorem IsTotalEquiv.whiskerRight_of_flat (hK : IsLevelwiseSemifree d e)
    (hT : IsLevelwiseSemifree dT εT) (hv : ∀ n, (v.app n).hom.Flat)
    (hg : d ≫ g = g ≫ (PresheafOfModules.restrictScalars v).map dT)
    (hge : e ≫ g = g ≫ (PresheafOfModules.restrictScalars v).map εT) (hδ : δ ≫ δ = 0)
    (h : IsTotalEquiv g d ((PresheafOfModules.restrictScalars v).map dT)) :
    IsTotalEquiv (g ▷ N) (d ▷ N + e ⊗ₘ δ)
      ((PresheafOfModules.restrictScalars v).map dT ▷ N +
        (PresheafOfModules.restrictScalars v).map εT ⊗ₘ δ) := by
  let d' := (PresheafOfModules.restrictScalars v).map dT
  let e' := (PresheafOfModules.restrictScalars v).map εT
  have hd' : d' ≫ d' = 0 := by rw [← Functor.map_comp, hT.d_d, Functor.map_zero]
  have he' : e' ≫ d' = -(d' ≫ e') := by
    rw [← Functor.map_comp, ← Functor.map_comp, hT.e_d, Functor.map_neg]
  refine isTotalEquiv_whiskerRight_of_exact g d d' e e' δ (tensor_differential_comp_self hK hδ)
    (tensorDifferential_sq hd' he' hδ) (tensor_differential_comp_whiskerRight hg hge) ?_
  have hd := coneMap_comp_self g d d' hK.d_d hd' hg
  have hed := coneSign_comp_coneMap g d d' e e' hK.e_d he' hge
  refine exact_totalMap_tensor _ N _ _ δ hd hed hδ (fun n => ?_) (fun n => ?_)
    ((exact_totalMap_coneMap_iff g d d' hK.d_d hd' hg).2 h)
  · obtain ⟨ι, b, -, -⟩ := hK.exists_basis n
    have := Module.Free.of_basis b
    have := (hT.isKFlat_restrictScalars hv n).2
    exact flat_prod (K.obj n) (((PresheafOfModules.restrictScalars v).obj T).obj n)
  · obtain ⟨ι, b, rank, hb⟩ := hK.exists_basis n
    let L := (PresheafOfModules.restrictScalars v).obj T
    let p : (prodModule K L).obj n ⟶ K.obj n :=
      ModuleCat.ofHom { toFun := Prod.fst, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let r : (prodModule K L).obj n ⟶ L.obj n := (sndHom K L).app n
    refine IsKFlat.of_split (C := (prodModule K L).obj n) (C₁ := L.obj n) (C₃ := K.obj n)
      ((inrHom K L).app n) p r
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
      (fun x => ⟨fun hx => ⟨x.2, Prod.ext hx.symm rfl⟩, fun ⟨y, hy⟩ => hy ▸ rfl⟩)
      (fun x => ⟨(x, 0), rfl⟩)
      (congrArg (fun f : prodModule K L ⟶ _ => f.app n) hd)
      (congrArg (fun f : prodModule K L ⟶ _ => f.app n) hed) ?_ ?_ ?_ ?_
      (hT.isKFlat_restrictScalars hv n).1
      (IsKFlat.neg (isKFlat_of_basis (R := A.obj n) (C := K.obj n) _ _ b rank
        (congrArg (fun f : K ⟶ K => f.app n) hK.d_d) (congrArg (fun f : K ⟶ K => f.app n) hK.e_d)
        (fun i => (hb i).1) fun i => (hb i).2))
    · refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      exact Prod.ext ((congrArg Neg.neg (map_zero (d.app n).hom)).trans neg_zero).symm
        ((congrArg (· + d'.app n y) (map_zero (g.app n).hom)).trans (zero_add _)).symm
    · refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      exact Prod.ext ((congrArg Neg.neg (map_zero (e.app n).hom)).trans neg_zero).symm rfl
    · exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
    · exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

end SimplicialDifferential
