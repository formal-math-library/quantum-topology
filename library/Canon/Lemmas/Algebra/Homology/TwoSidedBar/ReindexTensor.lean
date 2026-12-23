/-
Tensor products with bimodules under a change of the linear categories.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Pairing
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Reindex
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.TensorValues

/-!
# Tensor products with bimodules under a change of the linear categories

Linear functors `e : C ⥤ C'` and `f : D ⥤ D'` and a map `κ` of bimodules from `K` to `K'` read
along them give a natural map from the tensor product with `K` of a restricted module to the
restriction of the tensor product with `K'`.  It is an isomorphism if `e` is full and bijective on
objects and `κ` is onto, with kernel made of images under morphisms that `e` kills: this is base
change along a quotient.

## Main definitions and results

* `CategoryTheory.Linear.RightModule.tensorReindex`, `isIso_tensorReindex`
* `CategoryTheory.Linear.RightModule.tensorValue_induction`
-/

universe v

open CategoryTheory Limits TensorProduct

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {C' : Type v} [SmallCategory C'] [Preadditive C'] [Linear k C']
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  {D' : Type v} [SmallCategory D'] [Preadditive D'] [Linear k D']

/-- The values of a tensor product are spanned by the tensors. -/
theorem tensorValue_induction {K : PreBimodule k C D} [IsLinearBimodule K] {M : RightModule k C}
    {B : D}
    {motive : ((tensorWith K).obj M).obj.obj B → Prop} (zero : motive 0)
    (add : ∀ t t', motive t → motive t' → motive (t + t'))
    (tmul : ∀ A x y, motive (tensorMk K M A B (x ⊗ₜ y)))
    (t : ((tensorWith K).obj M).obj.obj B) : motive t := by
  classical
  let π := ((valueAt k B).map ((tensorProj K).app M)).hom
  obtain ⟨s, rfl⟩ := tensorProj_app_surjective K t
  induction s using DirectSum.induction_on with
  | zero => exact (map_zero π).symm ▸ zero
  | add s s' hs hs' => exact (map_add π s s').symm ▸ add _ _ hs hs'
  | of A v =>
    induction v using TensorProduct.induction_on with
    | zero =>
      exact ((congrArg π (map_zero (incl (fun A => K.obj (Opposite.op A)) M A B))).trans (map_zero π)).symm ▸ zero
    | tmul x y => exact tmul A x y
    | add v v' hv hv' =>
      exact ((congrArg π (map_add (incl (fun A => K.obj (Opposite.op A)) M A B) v v')).trans (map_add π _ _)).symm ▸
        add _ _ hv hv'

/-- A morphism of the target acts on a tensor in the bimodule. -/
theorem obj_map_tensorMk (K : PreBimodule k C D) [IsLinearBimodule K] (M : RightModule k C) (A : C)
    {B B' : D} (g : B ⟶ B') (x : M.obj.obj A) (y : (K.obj (Opposite.op A)).obj.obj B) :
    ((tensorWith K).obj M).obj.map g (tensorMk K M A B (x ⊗ₜ y)) =
      tensorMk K M A B' (x ⊗ₜ (K.obj (Opposite.op A)).obj.map g y) :=
  (ConcreteCategory.congr_hom (((tensorProj K).app M).hom.naturality g)
    (incl (fun A => K.obj (Opposite.op A)) M A B (x ⊗ₜ y))).symm.trans
    (congrArg (((tensorProj K).app M).hom.app B')
      (familySum_map_incl (fun A => K.obj (Opposite.op A)) M A g x y))

variable (e : C ⥤ C') [e.Additive] [e.Linear k] (f : D ⥤ D') [f.Additive] [f.Linear k]
  {K : PreBimodule k C D} {K' : PreBimodule k C' D'} [IsLinearBimodule K] [IsLinearBimodule K']
  (κ : K ⟶ e.op ⋙ K' ⋙ restrict f)

/-- The map of values of the bimodules along `e` and `f`. -/
abbrev reindexValue (A : C) (B : D) : (K.obj (Opposite.op A)).obj.obj B →ₗ[k]
    (K'.obj (Opposite.op (e.obj A))).obj.obj (f.obj B) :=
  ((κ.app (Opposite.op A)).hom.app B).hom

/-- Tensors read along `e` and `f`. -/
def reindexPairing (M : RightModule k C') :
    Pairing K ((restrict e).obj M) ((restrict f).obj ((tensorWith K').obj M)) where
  app A B := ((TensorProduct.mk k _ _).compr₂
    (tensorMk K' M (e.obj A) (f.obj B))).compl₂ (reindexValue e f κ A B)
  naturality A {B B'} g x y := by
    show tensorMk K' M (e.obj A) (f.obj B')
        (x ⊗ₜ reindexValue e f κ A B' ((K.obj (Opposite.op A)).obj.map g y)) =
      ((tensorWith K').obj M).obj.map (f.map g)
        (tensorMk K' M (e.obj A) (f.obj B) (x ⊗ₜ reindexValue e f κ A B y))
    refine Eq.trans ?_ (obj_map_tensorMk K' M _ (f.map g) _ _).symm
    exact congrArg (fun z => tensorMk K' M (e.obj A) (f.obj B') (x ⊗ₜ z))
      (ConcreteCategory.congr_hom ((κ.app (Opposite.op A)).hom.naturality g) y)
  balanced {A' A} h B x y := by
    show tensorMk K' M (e.obj A) (f.obj B) (M.obj.map (e.map h) x ⊗ₜ reindexValue e f κ A B y) =
      tensorMk K' M (e.obj A') (f.obj B) (x ⊗ₜ reindexValue e f κ A' B ((K.map h.op).hom.app B y))
    refine (tensorMk_balanced K' M (e.map h) (f.obj B) x _).symm.trans ?_
    exact congrArg (fun z => tensorMk K' M (e.obj A') (f.obj B) (x ⊗ₜ z))
      (ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app B) (κ.naturality h.op)) y).symm

/-- **The map of tensor products along a change of the categories.** -/
def tensorReindex : restrict e ⋙ tensorWith K ⟶ tensorWith K' ⋙ restrict f where
  app M := (reindexPairing e f κ M).descTensor
  naturality {M N} φ := (reindexPairing e f κ M).map_comp_descTensor (reindexPairing e f κ N)
    ((restrict e).map φ) ((restrict f).map ((tensorWith K').map φ)) fun A B x y =>
      (tensorMk_map K' φ (e.obj A) (f.obj B) x (reindexValue e f κ A B y)).symm

theorem tensorReindex_tensorMk (M : RightModule k C') (A : C) (B : D)
    (x : M.obj.obj (e.obj A)) (y : (K.obj (Opposite.op A)).obj.obj B) :
    ((tensorReindex e f κ).app M).hom.app B
        (tensorMk K ((restrict e).obj M) A B (x ⊗ₜ y)) =
      tensorMk K' M (e.obj A) (f.obj B) (x ⊗ₜ reindexValue e f κ A B y) :=
  (ConcreteCategory.congr_hom
    (congrArg (fun g => g.hom.app B) (reindexPairing e f κ M).tensorProj_descTensor)
    (incl (fun A => K.obj (Opposite.op A)) ((restrict e).obj M) A B (x ⊗ₜ y))).trans
    ((reindexPairing e f κ M).desc_app_incl A B x y)

/-- **Base change along a quotient**: the map of tensor products is an isomorphism if `e` is full
and bijective on objects and `κ` is onto with kernel made of images under morphisms killed by
`e`. -/
theorem isIso_tensorReindex [e.Full] (he : Function.Bijective e.obj)
    (hsurj : ∀ A B, Function.Surjective (reindexValue e f κ A B))
    (hker : ∀ A B y, reindexValue e f κ A B y = 0 →
      ∃ (A' : C) (h : A ⟶ A') (z : (K.obj (Opposite.op A')).obj.obj B),
        e.map h = 0 ∧ (K.map h.op).hom.app B z = y) :
    IsIso (tensorReindex e f κ) := by
  have (M : RightModule k C') : IsIso ((tensorReindex e f κ).app M) := by
    rw [← isIso_iff_of_reflects_iso _ (IsLinearCopresheaf k D).ι, NatTrans.isIso_iff_isIso_app]
    intro B
    rw [ConcreteCategory.isIso_iff_bijective]
    let T := ((tensorWith K).obj ((restrict e).obj M)).obj.obj B
    let γ := (((tensorReindex e f κ).app M).hom.app B).hom
    -- tensors with the kernel of `κ` vanish
    have h₀ (A : C) (x : M.obj.obj (e.obj A)) (y : (K.obj (Opposite.op A)).obj.obj B)
        (hy : reindexValue e f κ A B y = 0) :
        tensorMk K ((restrict e).obj M) A B (x ⊗ₜ y) = 0 := by
      obtain ⟨A', h, z, hh, rfl⟩ := hker A B y hy
      rw [tensorMk_balanced K ((restrict e).obj M) h B x z]
      rw [show ((restrict e).obj M).obj.map h x = 0 from by
        have h0 := M.property (1 : k) (0 : e.obj A ⟶ e.obj A') 0
        simp only [smul_zero, add_zero, one_smul, left_eq_add] at h0
        show M.obj.map (e.map h) x = 0
        rw [hh, h0]
        rfl, TensorProduct.zero_tmul, map_zero]
    -- the inverse on the summands
    let lift (A : C) : (K'.obj (Opposite.op (e.obj A))).obj.obj (f.obj B) →ₗ[k]
        M.obj.obj (e.obj A) →ₗ[k] T :=
      ((LinearMap.ker (reindexValue e f κ A B)).liftQ
        ((TensorProduct.mk k _ _).compr₂ (tensorMk K ((restrict e).obj M) A B)).flip
        fun y hy => LinearMap.ext fun x => h₀ A x y hy).comp
          (LinearMap.quotKerEquivOfSurjective _ (hsurj A B)).symm.toLinearMap
    let back (A : C) : M.obj.obj (e.obj A) →ₗ[k]
        (K'.obj (Opposite.op (e.obj A))).obj.obj (f.obj B) →ₗ[k] T := (lift A).flip
    have hback (A : C) (x : M.obj.obj (e.obj A)) (y : (K.obj (Opposite.op A)).obj.obj B) :
        back A x (reindexValue e f κ A B y) = tensorMk K ((restrict e).obj M) A B (x ⊗ₜ y) := by
      have hy : (LinearMap.quotKerEquivOfSurjective _ (hsurj A B)).symm
          (reindexValue e f κ A B y) = Submodule.Quotient.mk y :=
        (LinearEquiv.symm_apply_eq _).2 rfl
      exact LinearMap.congr_fun ((congrArg ((LinearMap.ker (reindexValue e f κ A B)).liftQ
        ((TensorProduct.mk k _ _).compr₂ (tensorMk K ((restrict e).obj M) A B)).flip
        fun y hy => LinearMap.ext fun x => h₀ A x y hy) hy).trans
          (Submodule.liftQ_apply _ _ y)) x
    let P (A' : C') : Type v :=
      M.obj.obj A' →ₗ[k] (K'.obj (Opposite.op A')).obj.obj (f.obj B) →ₗ[k] T
    let all : ∀ A', P A' := (Equiv.ofBijective e.obj he).piCongrLeft P back
    have hall (A : C) : all (e.obj A) = back A :=
      Equiv.piCongrLeft_apply_apply P (Equiv.ofBijective e.obj he) back A
    let inv := descValue K' all fun {A' A} h x y => by
      obtain ⟨a', rfl⟩ := he.2 A'
      obtain ⟨a, rfl⟩ := he.2 A
      obtain ⟨h, rfl⟩ := e.map_surjective h
      obtain ⟨y, rfl⟩ := hsurj a B y
      have hn : (K'.map (e.map h).op).hom.app (f.obj B) (reindexValue e f κ a B y) =
          reindexValue e f κ a' B ((K.map h.op).hom.app B y) :=
        (ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app B) (κ.naturality h.op)) y).symm
      rw [hall, hall, hn, hback, hback]
      exact (tensorMk_balanced K ((restrict e).obj M) h B x y).symm
    have h₁ : inv ∘ₗ γ = LinearMap.id := tensorValue_ext K fun A x y => by
      refine (congrArg inv (tensorReindex_tensorMk e f κ M A B x y)).trans ?_
      refine (descValue_tensorMk K' all _ (e.obj A) x _).trans ?_
      exact (LinearMap.congr_fun (LinearMap.congr_fun (hall A) x) _).trans (hback A x y)
    have h₂ : γ ∘ₗ inv = LinearMap.id := tensorValue_ext K' fun A' x y => by
      obtain ⟨a, rfl⟩ := he.2 A'
      obtain ⟨y, rfl⟩ := hsurj a B y
      show γ (inv _) = _
      rw [descValue_tensorMk, hall, hback]
      exact tensorReindex_tensorMk e f κ M a B x y
    exact Function.bijective_iff_has_inverse.2
      ⟨inv, LinearMap.congr_fun h₁, LinearMap.congr_fun h₂⟩
  exact NatIso.isIso_of_isIso_app _

end CategoryTheory.Linear.RightModule

end
