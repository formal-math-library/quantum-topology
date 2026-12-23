import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Subfunctor.OfSection
import Mathlib.CategoryTheory.Subfunctor.Sieves

universe u

open CategoryTheory Limits Opposite MonoidalCategory

namespace AlgebraicGeometry.Scheme

variable {X Y S : Scheme.{u}}

/-- The ideal sheaf `ℐ ⊆ O_Y` of `I`, as an `O_Y`-module: the kernel of `O_Y → ι_* O_Z`, where
`ι : Z → Y` is the closed subscheme cut out by `I`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.25.
Catalogue: ht-def-conormal-sheaf. -/
noncomputable def IdealSheafData.idealModule (I : Y.IdealSheafData) : Y.Modules :=
  kernel (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)

/-- The conormal sheaf `ω_i = i^* ℐ` (`≅ i^*(ℐ/ℐ²)`) of a closed embedding `i : X → Y` with ideal
`ℐ = ker i`: a quasi-coherent `O_X`-module.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.25.
Catalogue: ht-def-conormal-sheaf. -/
noncomputable def Hom.conormalSheaf (i : X ⟶ Y) : X.Modules :=
  (Modules.pullback i).obj i.ker.idealModule

/-- The `n`-th infinitesimal neighbourhood `Inf^n_X(Y) ⊆ Y` of a closed embedding `i : X → Y`,
the closed subscheme cut out by `ℐ^{n+1}`, `ℐ = ker i`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.26.
Catalogue: ht-def-infinitesimal-neighborhood. -/
noncomputable def Hom.infinitesimalNeighborhood (i : X ⟶ Y) (n : ℕ) : Scheme.{u} :=
  (i.ker ^ (n + 1)).subscheme

/-- The closed embedding `Inf^n_X(Y) → Y`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.26.
Catalogue: ht-def-infinitesimal-neighborhood. -/
noncomputable def Hom.infinitesimalNeighborhoodι (i : X ⟶ Y) (n : ℕ) :
    i.infinitesimalNeighborhood n ⟶ Y :=
  (i.ker ^ (n + 1)).subschemeι

/-- The `k`-th graded piece `gr_k(Y) = i^*(ℐ^k) ≅ i^*(ℐ^k/ℐ^{k+1})` of the associated graded
`O_X`-algebra of a closed embedding `i : X → Y` with ideal `ℐ`; `gr_1(Y) = ω_i`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 24, prose.
Catalogue: ht-con-associated-graded-ring-of-an-ideal-sheaf-version. -/
noncomputable def Hom.gradedPiece (i : X ⟶ Y) (k : ℕ) : X.Modules :=
  (Modules.pullback i).obj (i.ker ^ k).idealModule

/-- For `I ≤ J`, the inclusion `ℐ_I → ℐ_J` of ideal sheaves (e.g. `ℐ^{k+1} ⊆ ℐ^k`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 24, prose.
Catalogue: ht-con-associated-graded-ring-of-an-ideal-sheaf-version. -/
noncomputable def IdealSheafData.idealModuleMap {I J : Y.IdealSheafData} (h : I ≤ J) :
    I.idealModule ⟶ J.idealModule :=
  kernel.lift _ (kernel.ι _) (by
    have key : ∀ (A : Y.IdealSheafData) (U : Y.Opens) (x : Γ(Y, U)), A.subschemeι.app U x = 0 ↔
        ∀ (V : Y.affineOpens) (h : (V : Y.Opens) ≤ U),
          Y.presheaf.map (homOfLE h).op x ∈ A.ideal V := fun A U x => by
      have e : ∀ {V : Y.Opens} (h : V ≤ U), A.subschemeι.app V (Y.presheaf.map (homOfLE h).op x) =
          A.subscheme.presheaf.map (homOfLE (A.subschemeι.preimage_mono h)).op
            (A.subschemeι.app U x) := fun h => by
        rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply]; rfl
      refine ⟨fun hx V h => by rw [← A.ker_subschemeι_app V, RingHom.mem_ker, e, hx, map_zero],
        fun hx => TopCat.Presheaf.section_ext A.subscheme.sheaf _ _ _ fun z hz => ?_⟩
      obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hz U.2
      replace hVU : V ≤ U := hVU
      have h0 : A.subschemeι.app V (Y.presheaf.map (homOfLE hVU).op x) = 0 := by
        rw [← RingHom.mem_ker, A.ker_subschemeι_app ⟨V, hV⟩]; exact hx ⟨V, hV⟩ hVU
      rw [e] at h0
      change A.subscheme.presheaf.germ _ z hz _ = A.subscheme.presheaf.germ _ z hz 0
      rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (A.subschemeι.preimage_mono hVU)) z hzV, h0]
      simp only [map_zero]
    apply SheafOfModules.hom_ext
    ext U s
    have hs := congrArg (fun g => g.val.app U s) (kernel.condition
      (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom))
    let x : Γ(Y, U.unop) := (kernel.ι _ : I.idealModule ⟶ _).val.app U s
    have hx : I.subschemeι.app U.unop x = 0 := hs
    exact (key J U.unop x).mpr fun V hV => h V ((key I U.unop x).mp hx V hV))

/-- The ideal sheaf `ℐ_I` as a presheaf of `O_Y`-modules (`R := Y.presheaf`), where Mathlib's
monoidal structure lives.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 24, prose.
Catalogue: ht-con-associated-graded-ring-of-an-ideal-sheaf-version. -/
noncomputable abbrev IdealSheafData.idealPresheaf (I : Y.IdealSheafData) :
    _root_.PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat) :=
  (SheafOfModules.forget _).obj I.idealModule

/-- The inclusion `ℐ_I ⊆ O_Y` of presheaves of `O_Y`-modules.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 24, prose.
Catalogue: ht-con-associated-graded-ring-of-an-ideal-sheaf-version. -/
noncomputable def IdealSheafData.idealPresheafι (I : Y.IdealSheafData) :
    I.idealPresheaf ⟶
      𝟙_ (_root_.PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat)) :=
  (SheafOfModules.forget _).map
    (kernel.ι (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom))

/-- For `I ≤ J`, the inclusion `ℐ_I → ℐ_J` of presheaves of `O_Y`-modules.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 24, prose.
Catalogue: ht-con-associated-graded-ring-of-an-ideal-sheaf-version. -/
noncomputable def IdealSheafData.idealPresheafMap {I J : Y.IdealSheafData} (h : I ≤ J) :
    I.idealPresheaf ⟶ J.idealPresheaf :=
  (SheafOfModules.forget _).map (IdealSheafData.idealModuleMap h)

/-- For `I * J ≤ K`, the multiplication `ℐ_I ⊗ ℐ_J → ℐ_K`, `a ⊗ b ↦ ab`, of presheaves of
`O_Y`-modules (`ℐ^j ⊗ ℐ^k → ℐ^{j+k}` for powers of one ideal).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 24, prose.
Catalogue: ht-con-associated-graded-ring-of-an-ideal-sheaf-version. -/
noncomputable def IdealSheafData.idealMul (I J K : Y.IdealSheafData) (h : I * J ≤ K) :
    I.idealPresheaf ⊗ J.idealPresheaf ⟶ K.idealPresheaf :=
  let C := _root_.PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat)
  let m : (I.idealPresheaf ⊗ J.idealPresheaf : C) ⟶ 𝟙_ C :=
    (I.idealPresheafι ⊗ₘ J.idealPresheafι) ≫ (λ_ _).hom
  kernel.lift (C := C) ((SheafOfModules.forget Y.ringCatSheaf).map
    (SheafOfModules.unitToPushforwardObjUnit K.subschemeι.toRingCatSheafHom)) m (by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    let x : Γ(Y, U.unop) := I.idealPresheafι.app U a
    let y : Γ(Y, U.unop) := J.idealPresheafι.app U b
    show K.subschemeι.app U.unop (x * y) = 0
    have key : ∀ (A : Y.IdealSheafData) (U : Y.Opens) (x : Γ(Y, U)), A.subschemeι.app U x = 0 ↔
        ∀ (V : Y.affineOpens) (h : (V : Y.Opens) ≤ U),
          Y.presheaf.map (homOfLE h).op x ∈ A.ideal V := fun A U x => by
      have e : ∀ {V : Y.Opens} (h : V ≤ U), A.subschemeι.app V (Y.presheaf.map (homOfLE h).op x) =
          A.subscheme.presheaf.map (homOfLE (A.subschemeι.preimage_mono h)).op
            (A.subschemeι.app U x) := fun h => by
        rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply]; rfl
      refine ⟨fun hx V h => by rw [← A.ker_subschemeι_app V, RingHom.mem_ker, e, hx, map_zero],
        fun hx => TopCat.Presheaf.section_ext A.subscheme.sheaf _ _ _ fun z hz => ?_⟩
      obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hz U.2
      replace hVU : V ≤ U := hVU
      have h0 : A.subschemeι.app V (Y.presheaf.map (homOfLE hVU).op x) = 0 := by
        rw [← RingHom.mem_ker, A.ker_subschemeι_app ⟨V, hV⟩]; exact hx ⟨V, hV⟩ hVU
      rw [e] at h0
      change A.subscheme.presheaf.germ _ z hz _ = A.subscheme.presheaf.germ _ z hz 0
      rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (A.subschemeι.preimage_mono hVU)) z hzV, h0]
      simp only [map_zero]
    have hx : I.subschemeι.app U.unop x = 0 := congrArg (fun g => g.val.app U a)
      (kernel.condition (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom))
    have hy : J.subschemeι.app U.unop y = 0 := congrArg (fun g => g.val.app U b)
      (kernel.condition (SheafOfModules.unitToPushforwardObjUnit J.subschemeι.toRingCatSheafHom))
    refine (key K U.unop (x * y)).mpr fun V hV => h V ?_
    rw [map_mul, ideal_mul, Pi.mul_apply]
    exact Ideal.mul_mem_mul ((key I U.unop x).mp hx V hV) ((key J U.unop y).mp hy V hV)) ≫
  (PreservesKernel.iso (SheafOfModules.forget Y.ringCatSheaf)
    (SheafOfModules.unitToPushforwardObjUnit K.subschemeι.toRingCatSheafHom)).inv

/-- For a subpresheaf `Z ⊆ Y` of presheaves on schemes over `S`, `Inf^n_Z(Y) ⊆ Y`: generated by
the sections `a ∈ Y(U)` such that, fpqc-locally on `U`, there is a closed subscheme `V'' ⊆ V`
with ideal `J`, `J^{n+1} = 0`, and `a|_{V''} ∈ Z(V'')`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.26.
Catalogue: ht-def-infinitesimal-neighborhood. -/
def _root_.CategoryTheory.Subfunctor.infinitesimalNeighborhood {Y : (Over S)ᵒᵖ ⥤ Type u}
    (Z : Subfunctor Y) (n : ℕ) : Subfunctor Y :=
  ⨆ (U : (Over S)ᵒᵖ) (a : Y.obj U) (_ : Sieve.generate (fun ⦃V : Over S⦄ (f : V ⟶ U.unop) =>
      ∃ J : V.left.IdealSheafData, J ^ (n + 1) = ⊥ ∧
        Y.map ((Over.homMk (U := Over.mk (J.subschemeι ≫ V.hom)) J.subschemeι rfl : _ ⟶ V) ≫ f).op
          a ∈ Z.obj (op (Over.mk (J.subschemeι ≫ V.hom)))) ∈ Scheme.fpqcTopology.over S U.unop),
    Subfunctor.ofSection a

/-- A sheaf `X` over `S` with a section `e : S → X` is ind-infinitesimal if
`colim_n Inf^n_S(X) → X` is an isomorphism: every section of `X` lies fpqc-locally in some
`Inf^n_S(X)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.28(1).
Catalogue: ht-def-ind-infinitesimal-sheaf. -/
def IsIndInfinitesimal {Y : (Over S)ᵒᵖ ⥤ Type u} (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) : Prop :=
  ∀ (U : (Over S)ᵒᵖ) (a : Y.obj U),
    (⨆ n, (Subfunctor.range e).infinitesimalNeighborhood n).sieveOfSection a ∈
      Scheme.fpqcTopology.over S U.unop

/-- The conormal sheaf `ω_e` of a section `e : S → X` of a sheaf over `S` with `X₁ = Inf^1_S(X)`
represented by `T`: the conormal sheaf of the closed embedding `s : S → T` corresponding to `e`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.28(2).
Catalogue: ht-def-conormal-sheaf-e-of-a-section-of-an-fpqc-sheaf. -/
noncomputable def conormalSheafOfSection {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) {T : Over S}
    (r : ((Subfunctor.range e).infinitesimalNeighborhood 1).toFunctor.RepresentableBy T)
    (s : Over.mk (𝟙 S) ⟶ T) (_hs : (r.homEquiv s).1 = e.app _ (𝟙 _)) : S.Modules :=
  s.left.conormalSheaf

/-- The `k`-th piece `gr_k(X) = lim_n gr_k(X_n)` of the associated graded ring of a sheaf `X`
over `S` with section `e`, each `X_n = Inf^n_S(X)` represented by `T n` with `s n ↔ e`; it is
the stable value `gr_k(X_k)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.28(3).
Catalogue: ht-con-associated-graded-ring-of-an-fpqc-sheaf-with-a-section. -/
noncomputable def gradedPieceOfSection {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) {T : ℕ → Over S}
    (r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n))
    (s : ∀ n, Over.mk (𝟙 S) ⟶ T n) (_hs : ∀ n, ((r n).homEquiv (s n)).1 = e.app _ (𝟙 _))
    (k : ℕ) : S.Modules :=
  (s k).left.gradedPiece k

/-- The total space `V(F) = Spec_X Sym(F) → X` of an `O_X`-module `F`: an affine morphism whose
`T`-points over `t : T → X` are the `O_X`-linear maps `F → t_* O_T` (i.e. `t^* F → O_T`),
naturally in `T`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 23, prose.
Catalogue: ht-con-total-space-of-a-quasi-coherent-sheaf. -/
structure Modules.TotalSpace (F : X.Modules) where
  /-- The scheme `V(F)`. -/
  scheme : Scheme.{u}
  /-- The projection `V(F) → X`. -/
  π : scheme ⟶ X
  /-- `V(F) → X` is affine. -/
  isAffineHom : IsAffineHom π
  /-- `V(F)(T) ≃ Hom(F, t_* O_T)` over each `t : T → X`. -/
  homEquiv {T : Scheme.{u}} (t : T ⟶ X) :
    {v : T ⟶ scheme // v ≫ π = t} ≃
      (F ⟶ (Modules.pushforward t).obj (SheafOfModules.unit T.ringCatSheaf))
  /-- Naturality of `homEquiv` in `T`. -/
  homEquiv_comp {T T' : Scheme.{u}} (g : T' ⟶ T) (t : T ⟶ X)
      (v : {v : T ⟶ scheme // v ≫ π = t}) :
    homEquiv (g ≫ t) ⟨g ≫ v.1, by rw [Category.assoc, v.2]⟩ =
      homEquiv t v ≫ (Modules.pushforward t).map
        (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) ≫
          (Modules.pushforwardComp g t).hom.app _

end AlgebraicGeometry.Scheme
