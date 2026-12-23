import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.ConcreteSheafification

noncomputable section

open CategoryTheory Opposite Limits

universe w w' u

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {𝒟 : Sheaf J RingCat.{u}}
  {k : Type u} [CommRing k] (κ : (Functor.const Cᵒᵖ).obj (RingCat.of k) ⟶ 𝒟.obj)
  (hκ : ∀ (U : Cᵒᵖ) (c : k) (r : 𝒟.obj.obj U), (κ.app U).hom c * r = r * (κ.app U).hom c)

/-- Multiplication by the central scalar `c : k` (through `κ`) on a `𝒟`-module `N`, a
`𝒟`-linear endomorphism since `κ c` is central.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def scalarEnd (N : SheafOfModules.{u} 𝒟) (c : k) : N ⟶ N where
  val :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun x => (κ.app U).hom c • x
          map_add' := fun _ _ => smul_add _ _ _
          map_smul' := fun r x => by
            simp only [RingHom.id_apply, smul_smul, hκ] }
      naturality := fun {U V} f => by
        have h : (𝒟.obj.map f).hom ((κ.app U).hom c) = (κ.app V).hom c :=
          (congrArg (fun g => g.hom c) (κ.naturality f)).symm
        ext x
        exact ((N.val.map_smul f _ x).trans (by rw [h]; rfl)).symm }

/-- The scalars `k` act on `N|_U` (over `U`) through `κ`: the ring map `c ↦ (c • -)|_U` into the
endomorphisms of `N|_U`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def scalarEndOver (N : SheafOfModules.{u} 𝒟) (U : C) : k →+* End (N.over U) where
  toFun c := (scalarEnd κ hκ N c).over U
  map_one' := hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext
    fun (x : N.val.obj (op W.unop.left)) =>
      (congrArg (· • x) (map_one (κ.app (op W.unop.left)).hom)).trans (one_smul _ x)))
  map_mul' c d := hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext
    fun (x : N.val.obj (op W.unop.left)) =>
      (congrArg (· • x) (map_mul (κ.app (op W.unop.left)).hom c d)).trans (mul_smul _ _ x)))
  map_zero' := hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext
    fun (x : N.val.obj (op W.unop.left)) =>
      (congrArg (· • x) (map_zero (κ.app (op W.unop.left)).hom)).trans (zero_smul _ x)))
  map_add' c d := hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext
    fun (x : N.val.obj (op W.unop.left)) =>
      (congrArg (· • x) (map_add (κ.app (op W.unop.left)).hom c d)).trans (add_smul _ _ x)))

/-- The `k`-module structure on `Hom_{𝒟|_U}(M|_U, N|_U)`: `c • φ = φ ≫ (c • -)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
abbrev homModule (M N : SheafOfModules.{u} 𝒟) (U : C) : Module k (M.over U ⟶ N.over U) :=
  Module.compHom _ (scalarEndOver κ hκ N U)

/-- The presheaf `𝓗om_𝒟(M, N) : U ↦ Hom_{𝒟|_U}(M|_U, N|_U)` of `k`-modules (for `N = 𝒪`: the
solutions of `M` in `𝒪` over `U`); for `V ⟶ U` a morphism `M|_U ⟶ N|_U` restricts along
`Over.map`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def homPresheaf (M N : SheafOfModules.{u} 𝒟) : Cᵒᵖ ⥤ ModuleCat.{u} k :=
  letI (U : C) : Module k (M.over U ⟶ N.over U) := homModule κ hκ M N U
  { obj := fun U => ModuleCat.of k (M.over U.unop ⟶ N.over U.unop)
    map := fun f => ModuleCat.ofHom
      { toFun := fun φ => (overFunctorMap 𝒟 f.unop).inv.app M ≫ (overMap 𝒟 f.unop).map φ ≫
          (overFunctorMap 𝒟 f.unop).hom.app N
        map_add' := fun _ _ => hom_ext (PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext
          (LinearMap.ext fun _ => rfl))
        map_smul' := fun _ _ => hom_ext (PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext
          (LinearMap.ext fun _ => rfl)) }
    map_id := fun _ => by
      have key : ∀ {U : C} (φ : M.over U ⟶ N.over U) {W : C} {h₁ h₂ : W ⟶ U} (_ : h₁ = h₂)
          (x : M.val.obj (op W)),
          (φ.val.app (op (Over.mk h₁))).hom x = (φ.val.app (op (Over.mk h₂))).hom x := by
        intros; subst_vars; rfl
      exact ModuleCat.hom_ext (LinearMap.ext fun φ => hom_ext (PresheafOfModules.hom_ext fun W =>
        ModuleCat.hom_ext (LinearMap.ext fun x => key φ (Category.comp_id _) x)))
    map_comp := fun _ _ => by
      have key : ∀ {U : C} (φ : M.over U ⟶ N.over U) {W : C} {h₁ h₂ : W ⟶ U} (_ : h₁ = h₂)
          (x : M.val.obj (op W)),
          (φ.val.app (op (Over.mk h₁))).hom x = (φ.val.app (op (Over.mk h₂))).hom x := by
        intros; subst_vars; rfl
      exact ModuleCat.hom_ext (LinearMap.ext fun φ => hom_ext (PresheafOfModules.hom_ext fun W =>
        ModuleCat.hom_ext (LinearMap.ext fun x => key φ (Category.assoc _ _ _).symm x))) }

/-- Postcomposition `𝓗om_𝒟(M, N) ⟶ 𝓗om_𝒟(M, N')`, `φ ↦ φ ≫ h|_U`, for `h : N ⟶ N'`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def homPresheafMapRight (M : SheafOfModules.{u} 𝒟) {N N' : SheafOfModules.{u} 𝒟} (h : N ⟶ N') :
    homPresheaf κ hκ M N ⟶ homPresheaf κ hκ M N' :=
  letI (N : SheafOfModules.{u} 𝒟) (U : C) : Module k (M.over U ⟶ N.over U) := homModule κ hκ M N U
  { app := fun U => ModuleCat.ofHom
      { toFun := fun φ => φ ≫ h.over U.unop
        map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
        map_smul' := fun _ _ => hom_ext (PresheafOfModules.hom_ext fun _ =>
          ModuleCat.hom_ext (LinearMap.ext fun _ => map_smul (h.val.app _).hom _ _)) }
    naturality := fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => hom_ext
      (PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))) }

/-- Precomposition `𝓗om_𝒟(M, N) ⟶ 𝓗om_𝒟(M', N)`, `φ ↦ g|_U ≫ φ`, for `g : M' ⟶ M`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def homPresheafMapLeft {M M' : SheafOfModules.{u} 𝒟} (g : M' ⟶ M) (N : SheafOfModules.{u} 𝒟) :
    homPresheaf κ hκ M N ⟶ homPresheaf κ hκ M' N :=
  letI (M : SheafOfModules.{u} 𝒟) (U : C) : Module k (M.over U ⟶ N.over U) := homModule κ hκ M N U
  { app := fun U => ModuleCat.ofHom
      { toFun := fun φ => g.over U.unop ≫ φ
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun _ _ => hom_ext (PresheafOfModules.hom_ext fun _ =>
          ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)) }
    naturality := fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => hom_ext
      (PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))) }

/-- The bifunctor `(M, N) ↦ 𝓗om_𝒟(M, N)` into presheaves of `k`-modules, contravariant in `M`
(precomposition `φ ↦ g|_U ≫ φ`) and covariant in `N` (postcomposition `φ ↦ φ ≫ h|_U`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def homPresheafBifunctor :
    (SheafOfModules.{u} 𝒟)ᵒᵖ ⥤ SheafOfModules.{u} 𝒟 ⥤ Cᵒᵖ ⥤ ModuleCat.{u} k where
  obj M :=
    { obj := fun N => homPresheaf κ hκ M.unop N
      map := fun h => homPresheafMapRight κ hκ M.unop h
      map_id := fun _ => NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
        hom_ext (PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
          rfl))))
      map_comp := fun _ _ => NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext
        fun _ => hom_ext (PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext
          (LinearMap.ext fun _ => rfl)))) }
  map g :=
    { app := fun N => homPresheafMapLeft κ hκ g.unop N
      naturality := fun _ _ _ => NatTrans.ext (funext fun _ => ModuleCat.hom_ext
        (LinearMap.ext fun _ => hom_ext (PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext
          (LinearMap.ext fun _ => rfl)))) }
  map_id _ := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => ModuleCat.hom_ext
    (LinearMap.ext fun _ => hom_ext (PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext
      (LinearMap.ext fun _ => rfl)))))
  map_comp _ _ := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => ModuleCat.hom_ext
    (LinearMap.ext fun _ => hom_ext (PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext
      (LinearMap.ext fun _ => rfl)))))

/-- The solution presheaf functor `M ↦ 𝓗om_𝒟(M, 𝒪)` into presheaves of `k`-modules,
contravariant in the `𝒟`-module `M`: `g : M' ⟶ M` acts on solutions by precomposition.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
abbrev solutionPresheaf (𝒪 : SheafOfModules.{u} 𝒟) :
    (SheafOfModules.{u} 𝒟)ᵒᵖ ⥤ Cᵒᵖ ⥤ ModuleCat.{u} k :=
  (homPresheafBifunctor κ hκ).flip.obj 𝒪

/-- `M ↦ 𝓗om_𝒟(M, 𝒪)` sends zero morphisms to zero (precomposition with `0`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
instance solutionPresheaf_preservesZeroMorphisms (𝒪 : SheafOfModules.{u} 𝒟) :
    (solutionPresheaf κ hκ 𝒪).PreservesZeroMorphisms where
  map_zero X _ := NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext
    fun (φ : X.unop.over U.unop ⟶ 𝒪.over U.unop) => hom_ext (PresheafOfModules.hom_ext
      fun W => ModuleCat.hom_ext (LinearMap.ext fun _ => map_zero (φ.val.app W).hom))))

/-- `N ↦ 𝓗om_𝒟(M, N)` sends zero morphisms to zero (postcomposition with `0`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
instance homPresheafBifunctor_obj_preservesZeroMorphisms (M : (SheafOfModules.{u} 𝒟)ᵒᵖ) :
    ((homPresheafBifunctor κ hκ).obj M).PreservesZeroMorphisms where
  map_zero _ _ := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
    hom_ext (PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
      rfl))))

/-- `N ↦ (M ↦ 𝓗om_𝒟(M, N))` sends zero morphisms to zero.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
instance homPresheafBifunctor_flip_preservesZeroMorphisms :
    (homPresheafBifunctor κ hκ).flip.PreservesZeroMorphisms where
  map_zero _ _ := NatTrans.ext (funext fun M =>
    ((homPresheafBifunctor κ hκ).obj M).map_zero _ _)

/-- The solution sheaf functor `M ↦ 𝓗om_𝒟(M, 𝒪)` into sheaves of `k`-modules (the presheaf
`homPresheaf κ hκ M 𝒪` followed by sheafification, which it does not change up to isomorphism).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
abbrev solutionSheaf (𝒪 : SheafOfModules.{u} 𝒟) :
    (SheafOfModules.{u} 𝒟)ᵒᵖ ⥤ Sheaf J (ModuleCat.{u} k) :=
  solutionPresheaf κ hκ 𝒪 ⋙ presheafToSheaf J (ModuleCat.{u} k)

/-- The underived solution complex: a complex `M•` of `𝒟`-modules goes to the complex with
`𝓗om_𝒟(M^{-n}, 𝒪)` in degree `n`, viewed in `D(Sh(C, k))`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def solutionComplex (𝒪 : SheafOfModules.{u} 𝒟)
    [HasDerivedCategory.{w'} (Sheaf J (ModuleCat.{u} k))] :
    (CochainComplex (SheafOfModules.{u} 𝒟) ℤ)ᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u} k)) :=
  (CochainComplex.opEquivalence _).functor ⋙
    (solutionSheaf κ hκ 𝒪).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- A `𝒟`-module as a sheaf of `k`-modules, `k` acting through `κ` (for `X`: `𝒪_X` as a sheaf of
`ℂ`-vector spaces).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def toModuleSheaf : SheafOfModules.{u} 𝒟 ⥤ Sheaf J (ModuleCat.{u} k) :=
  letI (N : SheafOfModules.{u} 𝒟) (U : Cᵒᵖ) : Module k (N.val.obj U) :=
    Module.compHom _ (κ.app U).hom
  { obj := fun N =>
      ⟨{ obj := fun U => ModuleCat.of k (N.val.obj U)
         map := fun {U V} f => ModuleCat.ofHom
          { toFun := N.val.map f
            map_add' := map_add _
            map_smul' := fun c x =>
              have h : (𝒟.obj.map f).hom ((κ.app U).hom c) = (κ.app V).hom c :=
                (congrArg (fun g => g.hom c) (κ.naturality f)).symm
              (N.val.map_smul f ((κ.app U).hom c) x).trans (congrArg (· • N.val.map f x) h) }
         map_id := fun U => ModuleCat.hom_ext (LinearMap.ext fun x =>
          congrArg (fun g => g.hom x) (N.val.map_id U))
         map_comp := fun f g => ModuleCat.hom_ext (LinearMap.ext fun x =>
          congrArg (fun g => g.hom x) (N.val.map_comp f g)) },
        (Presheaf.isSheaf_iff_isSheaf_comp J _ (forget₂ (ModuleCat.{u} k) AddCommGrpCat)).2
          N.isSheaf⟩
    map := fun {N N'} h => ObjectProperty.homMk
      { app := fun U => ModuleCat.ofHom
          { toFun := h.val.app U
            map_add' := map_add _
            map_smul' := fun _ _ => map_smul (h.val.app U).hom _ _ }
        naturality := fun _ _ f => ModuleCat.hom_ext (LinearMap.ext fun x =>
          congrArg (fun g => g.hom x) (h.val.naturality f)) } }

/-- The solution functor `Sol = RHom_𝒟(-, 𝒪) : (Mod 𝒟)ᵒᵖ ⥤ D(Sh(C, k))` computed from a
K-injective resolution `𝒪[0] ⟶ I` of `𝒪`: `M ↦ 𝓗om^•_𝒟(M, I)`, the complex with
`𝓗om_𝒟(M, I^n)` in degree `n`, so that `H^i(Sol(M)) = 𝓔xt^i_𝒟(M, 𝒪)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def solutionFunctor [HasDerivedCategory.{w'} (Sheaf J (ModuleCat.{u} k))]
    (I : CochainComplex (SheafOfModules.{u} 𝒟) ℤ) [I.IsKInjective] :
    (SheafOfModules.{u} 𝒟)ᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u} k)) :=
  HomologicalComplex.asFunctor
      (((homPresheafBifunctor κ hκ).flip.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⋙
    (presheafToSheaf J (ModuleCat.{u} k)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q

/-- The Riemann–Hilbert functor `M ↦ RHom_𝒟(M, 𝒪)[n]` on the `𝒟`-modules of the class `rh`,
for a K-injective resolution `𝒪[0] ⟶ I`: for `𝒟 = 𝒟_X`, `𝒪 = 𝒪_X`, `k = ℂ`, `rh` the regular
holonomic modules and `n = dim_ℂ X` this is the solution functor `Sol_X` onto perverse sheaves.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2, unnumbered (p. 20).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.1, unnumbered, p. 2.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 41, prose.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def riemannHilbert [HasDerivedCategory.{w'} (Sheaf J (ModuleCat.{u} k))]
    (I : CochainComplex (SheafOfModules.{u} 𝒟) ℤ) [I.IsKInjective]
    (rh : ObjectProperty (SheafOfModules.{u} 𝒟)) (n : ℤ) :
    rh.FullSubcategoryᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u} k)) :=
  rh.ι.op ⋙ solutionFunctor κ hκ I ⋙ shiftFunctor _ n

end SheafOfModules
