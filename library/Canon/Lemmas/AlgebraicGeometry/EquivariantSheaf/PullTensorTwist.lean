/-
The pullback tensored with a module and twists.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.Thickening
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.GlobalAction
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorDirectImage

/-!
# The pullback tensored with a module and twists

Lowering the weights on both sides by `m` fixes the bimodule of `M ↦ φ⁺ M ⊗ P`, so this functor
commutes with the twist `{m}`, compatibly with base change along closed morphisms.  It carries
multiplication by a function of weight `m` to multiplication by its pullback, and two functions
that act alike on `P` act alike on its values.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.pullTensorTwistIso`
* `AlgebraicGeometry.GradedRingDiagram.pullTensor_map_mulTwist`
* `AlgebraicGeometry.GradedRingDiagram.mulTwist_pullTensor_eq`
* `AlgebraicGeometry.GradedRingDiagram.pullTensorTwistIso_comp_pullTensorImageIso`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule Opposite
  TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {Z : GradedRingDiagram P'}
  {X : GradedRingDiagram Q'}

namespace Map

variable (φ : Map Z X) (P : Z.Modules) (m : ℤ)

/-- Lowering both weights keeps their difference. -/
theorem shiftWeight_shiftWeight_obj (A : X.Site) (B : Z.Site) :
    (Site.shiftWeight A.wt).obj B =
      (Site.shiftWeight ((Site.shiftWeight m).obj A).wt).obj ((Site.shiftWeight m).obj B) :=
  congrArg (Site.mk B.pos) (show B.wt - A.wt = B.wt - m - (A.wt - m) by omega)

/-- The renaming of opens and weights. -/
abbrev shiftRename (A : X.Site) (B : Z.Site) :
    (Site.shiftWeight A.wt).obj B ⟶
      (Site.shiftWeight ((Site.shiftWeight m).obj A).wt).obj ((Site.shiftWeight m).obj B) :=
  eqToHom (shiftWeight_shiftWeight_obj m A B)

theorem shiftRename_coe (A : X.Site) (B : Z.Site) : (shiftRename m A B).1 = 1 := by
  have h := Site.eqToHom_comp_coe (shiftWeight_shiftWeight_obj m A B)
    (𝟙 ((Site.shiftWeight ((Site.shiftWeight m).obj A).wt).obj ((Site.shiftWeight m).obj B)))
  rw [Category.comp_id] at h
  exact h

/-- Renaming then a morphism has the function of the morphism. -/
theorem shiftRename_comp_coe (A : X.Site) (B : Z.Site) {D : Z.Site}
    (g : (Site.shiftWeight ((Site.shiftWeight m).obj A).wt).obj ((Site.shiftWeight m).obj B) ⟶ D) :
    (shiftRename m A B ≫ g).1 = g.1 :=
  Site.eqToHom_comp_coe (shiftWeight_shiftWeight_obj m A B) g

/-- A morphism then renaming has the function of the morphism. -/
theorem comp_shiftRename_coe (A : X.Site) (B : Z.Site) {D : Z.Site}
    (g : D ⟶ (Site.shiftWeight A.wt).obj B) : (g ≫ shiftRename m A B).1 = g.1 := by
  refine (Site.comp_coe_eq g (shiftRename m A B) le_rfl).trans ?_
  rw [shiftRename_coe, mul_one]
  exact Z.res_self _ g.1

theorem map_shiftRename_mem {A : X.Site} {B : Z.Site}
    {p : P.obj.obj ((Site.shiftWeight A.wt).obj B)} (hp : p ∈ φ.tensorSections P A B) :
    P.obj.map (shiftRename m A B) p ∈
      φ.tensorSections P ((Site.shiftWeight m).obj A) ((Site.shiftWeight m).obj B) := fun hn => by
  rw [hp hn, map_zero]

theorem inv_shiftRename_mem {A : X.Site} {B : Z.Site}
    {p : P.obj.obj
      ((Site.shiftWeight ((Site.shiftWeight m).obj A).wt).obj ((Site.shiftWeight m).obj B))}
    (hp : p ∈ φ.tensorSections P ((Site.shiftWeight m).obj A) ((Site.shiftWeight m).obj B)) :
    P.obj.map (eqToHom (shiftWeight_shiftWeight_obj m A B).symm) p ∈ φ.tensorSections P A B :=
  fun hn => by rw [hp hn, map_zero]

/-- The bimodule at lowered weights, on one open and weight of the source. -/
def tensorBimoduleTwistApp (A : X.Site) :
    φ.tensorBimoduleObj P A ⟶ (RightModule.restrict (Site.shiftWeight (X := Z) m)).obj
      (φ.tensorBimoduleObj P ((Site.shiftWeight m).obj A)) :=
  ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom
        ((P.obj.map (shiftRename m A B)).hom.restrict fun _ hp => φ.map_shiftRename_mem P m hp)
      naturality := fun B B' g => ModuleCat.hom_ext <| LinearMap.ext fun p => Subtype.ext <| by
        show P.obj.map (shiftRename m A B') (P.obj.map ((Site.shiftWeight A.wt).map g) p.1) =
          P.obj.map ((Site.shiftWeight ((Site.shiftWeight m).obj A).wt).map
            ((Site.shiftWeight m).map g)) (P.obj.map (shiftRename m A B) p.1)
        rw [map_comp_elem, map_comp_elem]
        refine congrArg (fun a => P.obj.map a p.1) (Subtype.ext ?_)
        rw [comp_shiftRename_coe, shiftRename_comp_coe, Site.shiftWeight_map_val,
          Site.shiftWeight_map_val, Site.shiftWeight_map_val] }

/-- **The bimodule of `M ↦ φ⁺ M ⊗ P` is fixed by lowering all weights.** -/
def tensorBimoduleTwist :
    φ.tensorBimodule P ⟶ (Site.shiftWeight (X := X) m).op ⋙ φ.tensorBimodule P ⋙
      RightModule.restrict (k := ℂ) (Site.shiftWeight (X := Z) m) where
  app A := φ.tensorBimoduleTwistApp P m A.unop
  naturality A A' h := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| LinearMap.ext fun p => Subtype.ext <| by
      show P.obj.map (shiftRename m A'.unop B) (P.obj.map (φ.pullArrow h.unop B) p.1) =
        P.obj.map (φ.pullArrow ((Site.shiftWeight m).map h.unop) ((Site.shiftWeight m).obj B))
          (P.obj.map (shiftRename m A.unop B) p.1)
      rw [map_comp_elem, map_comp_elem]
      refine congrArg (fun a => P.obj.map a p.1) (Subtype.ext ?_)
      rw [comp_shiftRename_coe, shiftRename_comp_coe, pullArrow_coe, pullArrow_coe]
      exact (φ.pullFun_shiftWeight m h.unop B.pos).symm

theorem isIso_tensorReindex_twist :
    IsIso (RightModule.tensorReindex (Site.shiftWeight (X := X) m) (Site.shiftWeight (X := Z) m)
      (φ.tensorBimoduleTwist P m)) := by
  refine RightModule.isIso_tensorReindex _ _ _ (Site.shiftWeight_bijective m)
    (fun A B y => ⟨⟨_, φ.inv_shiftRename_mem P m y.2⟩, Subtype.ext ?_⟩) fun A B x hx =>
      ⟨A, 0, 0, Functor.map_zero _ _ _, ?_⟩
  · show P.obj.map (shiftRename m A B) (P.obj.map (eqToHom _) y.1) = y.1
    rw [map_comp_elem, eqToHom_trans, eqToHom_refl, P.obj.map_id]
    rfl
  · rw [map_zero]
    refine (Subtype.ext ?_).symm
    have h := congrArg (P.obj.map (eqToHom (shiftWeight_shiftWeight_obj m A B).symm))
      (show P.obj.map (shiftRename m A B) x.1 = 0 from congrArg Subtype.val hx)
    rw [map_comp_elem, eqToHom_trans, eqToHom_refl, P.obj.map_id, map_zero] at h
    exact h

end Map

variable (φ : Map Z X) (P : Z.Modules) (m : ℤ)

/-- **`M ↦ φ⁺ M ⊗ P` commutes with the twist `{m}`.** -/
def pullTensorTwistIso : X.twist m ⋙ φ.pullTensor P ≅ φ.pullTensor P ⋙ Z.twist m :=
  @asIso _ _ _ _ (RightModule.tensorReindex (Site.shiftWeight (X := X) m)
    (Site.shiftWeight (X := Z) m) (φ.tensorBimoduleTwist P m)) (φ.isIso_tensorReindex_twist P m)

theorem pullTensorTwistIso_hom_tensorMk (M : X.Modules) (A : X.Site) (B : Z.Site)
    (x : M.obj.obj ((Site.shiftWeight m).obj A))
    (y : ((φ.tensorBimodule P).obj (op A)).obj.obj B) :
    ((pullTensorTwistIso φ P m).hom.app M).hom.app B
        (tensorMk (φ.tensorBimodule P) ((X.twist m).obj M) A B (x ⊗ₜ y)) =
      tensorMk (φ.tensorBimodule P) M ((Site.shiftWeight m).obj A) ((Site.shiftWeight m).obj B)
        (x ⊗ₜ ⟨P.obj.map (Map.shiftRename m A B) y.1, φ.map_shiftRename_mem P m y.2⟩) :=
  RightModule.tensorReindex_tensorMk _ _ (φ.tensorBimoduleTwist P m) M A B x y

section Mul

variable {m} {e : ∀ A, X.ring A} (hemem : ∀ A, e A ∈ X.piece A m)
  (heres : ∀ {A A' : Q'} (h : A ≤ A'), X.res h (e A) = e A')
  {η : ∀ U, Z.ring U} (hηmem : ∀ U, η U ∈ Z.piece U m)
  (hηres : ∀ {U V : P'} (h : U ≤ V), Z.res h (η U) = η V)

/-- **Multiplication by a function becomes multiplication by its pullback.** -/
theorem pullTensor_map_mulTwist (hφ : ∀ U, φ.app U (e (φ.base U)) = η U) (M : X.Modules) :
    (φ.pullTensor P).map ((mulTwist e hemem heres).app M) =
      (pullTensorTwistIso φ P m).hom.app M ≫
        (mulTwist η hηmem hηres).app ((φ.pullTensor P).obj M) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B => ModuleCat.hom_ext
    (tensorValue_ext _ fun A x y => ?_)))
  refine (tensorMk_map _ ((mulTwist e hemem heres).app M) A B x y).trans ?_
  refine Eq.trans (tensorMk_balanced _ M (globalMulHom e hemem A) B x y).symm ?_
  refine Eq.trans ?_ (congrArg (((φ.pullTensor P).obj M).obj.map (globalMulHom η hηmem B))
    (pullTensorTwistIso_hom_tensorMk φ P m M A B x y)).symm
  refine Eq.trans ?_ (obj_map_tensorMk _ M _ (globalMulHom η hηmem B) _ _).symm
  refine congrArg (fun z => tensorMk (φ.tensorBimodule P) M _ B (x ⊗ₜ z)) (Subtype.ext ?_)
  show P.obj.map (φ.pullArrow (globalMulHom e hemem A) B) y.1 =
    P.obj.map ((Site.shiftWeight ((Site.shiftWeight m).obj A).wt).map (globalMulHom η hηmem B))
      (P.obj.map (Map.shiftRename m A B) y.1)
  by_cases hA : A.pos ≤ φ.base B.pos
  · rw [map_comp_elem]
    refine congrArg (fun a => P.obj.map a y.1) (Subtype.ext ?_)
    rw [Map.shiftRename_comp_coe, Map.pullArrow_coe, Site.shiftWeight_map_val, globalMulHom_coe,
      φ.pullFun_of_le (globalMulHom e hemem A) hA, globalMulHom_coe, heres, hφ]
  · rw [y.2 hA, map_zero, map_zero, map_zero]

variable {η' : ∀ U, Z.ring U} (hη'mem : ∀ U, η' U ∈ Z.piece U m)
  (hη'res : ∀ {U V : P'} (h : U ≤ V), Z.res h (η' U) = η' V)

/-- **Functions that act alike on `P` act alike on `φ⁺ M ⊗ P`.** -/
theorem mulTwist_pullTensor_eq
    (hP : ∀ (B : Z.Site) (x : P.obj.obj ((Site.shiftWeight m).obj B)),
      P.obj.map (globalMulHom η hηmem B) x =
        P.obj.map (globalMulHom η' hη'mem B) x) (M : X.Modules) :
    (mulTwist η hηmem hηres).app ((φ.pullTensor P).obj M) =
      (mulTwist η' hη'mem hη'res).app ((φ.pullTensor P).obj M) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B => ModuleCat.hom_ext
    (tensorValue_ext _ fun A x y => ?_)))
  refine (obj_map_tensorMk _ M A (globalMulHom η hηmem B) x y).trans
    (Eq.trans ?_ (obj_map_tensorMk _ M A (globalMulHom η' hη'mem B) x y).symm)
  refine congrArg (fun z => tensorMk (φ.tensorBimodule P) M A B (x ⊗ₜ z)) (Subtype.ext ?_)
  show P.obj.map ((Site.shiftWeight A.wt).map (globalMulHom η hηmem B)) y.1 =
    P.obj.map ((Site.shiftWeight A.wt).map (globalMulHom η' hη'mem B)) y.1
  have he : (Site.shiftWeight A.wt).obj ((Site.shiftWeight m).obj B) =
      (Site.shiftWeight m).obj ((Site.shiftWeight A.wt).obj B) :=
    congrArg (Site.mk B.pos) (show B.wt - m - A.wt = B.wt - A.wt - m by omega)
  have hc {θ : ∀ U, Z.ring U} (hθ : ∀ U, θ U ∈ Z.piece U m) :
      P.obj.map ((Site.shiftWeight A.wt).map (globalMulHom θ hθ B)) y.1 =
        P.obj.map (globalMulHom θ hθ ((Site.shiftWeight A.wt).obj B))
          (P.obj.map (eqToHom he) y.1) := by
    rw [map_comp_elem]
    refine congrArg (fun a => P.obj.map a y.1) (Subtype.ext ?_)
    rw [Site.eqToHom_comp_coe, Site.shiftWeight_map_val]
    rfl
  exact (hc hηmem).trans ((hP _ _).trans (hc hη'mem).symm)

end Mul

section Image

variable {Q₂ P₂ : Type} [Preorder Q₂] [Preorder P₂] {Xt : GradedRingDiagram Q₂}
  {Zt : GradedRingDiagram P₂} (φt : Map Zt Xt) (ρ : Comorphism Xt X) (σ : Comorphism Zt Z)
  {P : Z.Modules} {Pt : Zt.Modules} (p : Pt ⟶ σ.directImage.obj P)
  (hle : ∀ A U, A ≤ φt.base U ↔ ρ.base A ≤ φ.base (σ.base U))
  (hcomm : ∀ (A : Q₂) (U : P₂) (h : A ≤ φt.base U) (f : Xt.ring A),
    σ.app U (φt.app U (Xt.res h f)) = φ.app (σ.base U) (X.res ((hle A U).1 h) (ρ.app A f)))
  (hbase : Function.Bijective ρ.base) (hemb : ∀ U V, ρ.base U ≤ ρ.base V → U ≤ V)
  (hsurj : ∀ U, Function.Surjective (ρ.app U))
  (hp : ∀ B, Function.Surjective (p.hom.app B))
  (e : ℤ) (eps : ∀ A, Xt.ring A) (heps : ∀ A, eps A ∈ Xt.piece A e)
  (hres : ∀ {A A' : Q₂} (h : A ≤ A'), Xt.res h (eps A) = eps A')
  (heps₀ : ∀ A, ρ.app A (eps A) = 0)
  (hker : ∀ (U : P₂) (j j' : ℤ) (hj : j' + e = j) (x : Pt.obj.obj (⟨U, j⟩ : Zt.Site)),
    p.hom.app ⟨U, j⟩ x = 0 → ∃ y : Pt.obj.obj (⟨U, j'⟩ : Zt.Site),
      Pt.obj.map (Site.homMk le_rfl (show φt.app U (eps (φt.base U)) ∈ Zt.piece U (j - j') by
        rw [← hj, add_sub_cancel_left]; exact φt.app_mem_piece (heps _))) y = x)

/-- The square of base change and the twist, for any morphisms with the values of those. -/
private theorem twist_image_square (M : X.Modules)
    (k : ∀ N : X.Modules,
      (φt.pullTensor Pt).obj (ρ.directImage.obj N) ⟶ σ.directImage.obj ((φ.pullTensor P).obj N))
    (hk : ∀ (N : X.Modules) (A : Xt.Site) (B : Zt.Site) (x : (ρ.directImage.obj N).obj.obj A)
      (y : ((φt.tensorBimodule Pt).obj (op A)).obj.obj B),
      (k N).hom.app B (tensorMk (φt.tensorBimodule Pt) (ρ.directImage.obj N) A B (x ⊗ₜ y)) =
        tensorMk (φ.tensorBimodule P) N (ρ.siteFunctor.obj A) (σ.siteFunctor.obj B)
          (x ⊗ₜ RightModule.reindexValue ρ.siteFunctor σ.siteFunctor
            (tensorBimoduleImage φ φt ρ σ p hle hcomm) A B y))
    (t : (φ.pullTensor P).obj ((X.twist m).obj M) ⟶ (Z.twist m).obj ((φ.pullTensor P).obj M))
    (ht : ∀ (A : X.Site) (B : Z.Site) (x : M.obj.obj ((Site.shiftWeight m).obj A))
      (y : ((φ.tensorBimodule P).obj (op A)).obj.obj B),
      t.hom.app B (tensorMk (φ.tensorBimodule P) ((X.twist m).obj M) A B (x ⊗ₜ y)) =
        tensorMk (φ.tensorBimodule P) M ((Site.shiftWeight m).obj A) ((Site.shiftWeight m).obj B)
          (x ⊗ₜ ⟨P.obj.map (Map.shiftRename m A B) y.1, φ.map_shiftRename_mem P m y.2⟩))
    (tt : (φt.pullTensor Pt).obj ((Xt.twist m).obj (ρ.directImage.obj M)) ⟶
      (Zt.twist m).obj ((φt.pullTensor Pt).obj (ρ.directImage.obj M)))
    (htt : ∀ (A : Xt.Site) (B : Zt.Site)
      (x : (ρ.directImage.obj M).obj.obj ((Site.shiftWeight m).obj A))
      (y : ((φt.tensorBimodule Pt).obj (op A)).obj.obj B),
      tt.hom.app B
          (tensorMk (φt.tensorBimodule Pt) ((Xt.twist m).obj (ρ.directImage.obj M)) A B (x ⊗ₜ y)) =
        tensorMk (φt.tensorBimodule Pt) (ρ.directImage.obj M) ((Site.shiftWeight m).obj A)
          ((Site.shiftWeight m).obj B)
          (x ⊗ₜ ⟨Pt.obj.map (Map.shiftRename m A B) y.1, φt.map_shiftRename_mem Pt m y.2⟩))
    (u : (Xt.twist m).obj (ρ.directImage.obj M) ⟶ ρ.directImage.obj ((X.twist m).obj M))
    (hu : ∀ (A : Xt.Site) (x), u.hom.app A x = x)
    (v : (Zt.twist m).obj (σ.directImage.obj ((φ.pullTensor P).obj M)) ⟶
      σ.directImage.obj ((Z.twist m).obj ((φ.pullTensor P).obj M)))
    (hv : ∀ (B : Zt.Site) (z), v.hom.app B z = z) :
    (φt.pullTensor Pt).map u ≫ k ((X.twist m).obj M) ≫ σ.directImage.map t =
      tt ≫ (Zt.twist m).map (k M) ≫ v := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B => ModuleCat.hom_ext
    (tensorValue_ext _ fun A x y => ?_)))
  have g₁ := (congrArg ((k ((X.twist m).obj M)).hom.app B)
    ((tensorMk_map (φt.tensorBimodule Pt) u A B x y).trans
      (congrArg (fun z => tensorMk (φt.tensorBimodule Pt) _ A B (z ⊗ₜ y)) (hu A x)))).trans
    (hk ((X.twist m).obj M) A B x y)
  have g₂ := (congrArg ((k M).hom.app ((Site.shiftWeight m).obj B)) (htt A B x y)).trans
    (hk M ((Site.shiftWeight m).obj A) ((Site.shiftWeight m).obj B) x
      ⟨Pt.obj.map (Map.shiftRename m A B) y.1, φt.map_shiftRename_mem Pt m y.2⟩)
  refine (congrArg (t.hom.app (σ.siteFunctor.obj B)) g₁).trans
    ((ht (ρ.siteFunctor.obj A) (σ.siteFunctor.obj B) x _).trans ?_)
  refine Eq.trans ?_ ((congrArg (v.hom.app B) g₂).trans (hv B _)).symm
  refine congrArg (fun z => tensorMk (φ.tensorBimodule P) M _ _ (x ⊗ₜ z)) (Subtype.ext ?_)
  refine Eq.trans ?_ (app_map p (Map.shiftRename m A B) y.1).symm
  exact congrArg (fun a => P.obj.map a (p.hom.app ((Site.shiftWeight A.wt).obj B) y.1))
    (eqToHom_map σ.siteFunctor (Map.shiftWeight_shiftWeight_obj m A B)).symm

/-- **The twist commutes with base change along closed morphisms.** -/
theorem pullTensorTwistIso_comp_pullTensorImageIso (M : X.Modules) :
    CategoryStruct.comp (X := (φt.pullTensor Pt).obj ((Xt.twist m).obj (ρ.directImage.obj M)))
        (Y := (φt.pullTensor Pt).obj (ρ.directImage.obj ((X.twist m).obj M)))
        (Z := σ.directImage.obj ((Z.twist m).obj ((φ.pullTensor P).obj M)))
        ((φt.pullTensor Pt).map ((ρ.twistImage m).hom.app M))
        (CategoryStruct.comp (Y := σ.directImage.obj ((φ.pullTensor P).obj ((X.twist m).obj M)))
          ((pullTensorImageIso φ φt ρ σ p hle hcomm hbase hemb hsurj hp e eps
            heps hres heps₀ hker).hom.app ((X.twist m).obj M))
          (σ.directImage.map ((pullTensorTwistIso φ P m).hom.app M))) =
      CategoryStruct.comp (Y := (Zt.twist m).obj ((φt.pullTensor Pt).obj (ρ.directImage.obj M)))
        ((pullTensorTwistIso φt Pt m).hom.app (ρ.directImage.obj M))
        (CategoryStruct.comp (Y := (Zt.twist m).obj (σ.directImage.obj ((φ.pullTensor P).obj M)))
          ((Zt.twist m).map ((pullTensorImageIso φ φt ρ σ p hle hcomm hbase hemb hsurj hp e eps
            heps hres heps₀ hker).hom.app M))
          ((σ.twistImage m).hom.app ((φ.pullTensor P).obj M))) :=
  twist_image_square φ m φt ρ σ p hle hcomm M
    (fun N => (pullTensorImageIso φ φt ρ σ p hle hcomm hbase hemb hsurj hp e eps heps hres heps₀
      hker).hom.app N)
    (fun N => RightModule.tensorReindex_tensorMk ρ.siteFunctor σ.siteFunctor
      (tensorBimoduleImage φ φt ρ σ p hle hcomm) N)
    ((pullTensorTwistIso φ P m).hom.app M) (pullTensorTwistIso_hom_tensorMk φ P m M)
    ((pullTensorTwistIso φt Pt m).hom.app (ρ.directImage.obj M))
    (pullTensorTwistIso_hom_tensorMk φt Pt m (ρ.directImage.obj M))
    ((ρ.twistImage m).hom.app M) (fun _ _ => rfl)
    ((σ.twistImage m).hom.app ((φ.pullTensor P).obj M)) (fun _ _ => rfl)

end Image

end AlgebraicGeometry.GradedRingDiagram

end
