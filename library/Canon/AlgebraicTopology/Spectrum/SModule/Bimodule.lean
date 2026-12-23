/-
Bimodules as functors and change of scalars for S-algebras.
-/
import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule.Basic

/-!
# Bimodules and change of S-algebras

Throughout, `L` is a smash structure on the algebras of a monad on spectra, `R` and `R'` are
S-algebras for `L`, and `f : R → R'` is a map of S-algebras, given by a map of the underlying
objects together with the two equations saying that it respects units and products.

An `(R', R)`-bimodule `B` gives a functor `M ↦ B ∧_R M` from `R`-modules to `R'`-modules, since
`R' ∧ −` preserves the coequalizer defining `B ∧_R M`. Extension of scalars along `f` is this
functor for `B = R'`.

## Main definitions

* `SAlgebra.Bimod.relSmashFunctor`: the functor `B ∧_R −`.
* `SAlgebra.restrictScalars`, `SAlgebra.derivedRestrictScalars`: `f^*` on modules and on derived
  categories.
* `SAlgebra.rightModOfHom`, `SAlgebra.bimodOfHom`: `R'` acted on by `R` through `f`.
* `SAlgebra.ExtendScalars`, `SAlgebra.extendScalars`: the module `R' ∧_R M` and the functor `f_!`.

## Main results

* `SAlgebra.extendScalars_obj_act`: the action on `R' ∧_R M` is induced by the product of `R'`.
-/

universe u v w w'

open CategoryTheory Limits

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}

namespace LSmashStructure

/-- The functor `K ∧ −` preserves colimits: the symmetry identifies it with the left adjoint
`− ∧ K`. -/
theorem preservesColimitsOfSize_smash_obj (K : 𝕃.Algebra) :
    PreservesColimitsOfSize.{w', w} (L.smash.obj K) :=
  have := (L.adj K).leftAdjoint_preservesColimits
  preservesColimits_of_natIso (NatIso.ofComponents (F := L.smash.flip.obj K)
    (G := L.smash.obj K) (fun X => L.braid X K) fun g => L.braid_naturality_left g K)

/-- The associativity isomorphism is natural in the middle factor, for its inverse. -/
private theorem smash_assoc_inv_middle (A C : 𝕃.Algebra) {B B' : 𝕃.Algebra} (g : B ⟶ B') :
    (L.smash.obj A).map ((L.smash.map g).app C) ≫ (L.assoc A B' C).inv = (L.assoc A B C).inv ≫
      (L.smash.map ((L.smash.obj A).map g)).app C := by
  rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_middle, Iso.inv_hom_id_assoc]

/-- The associativity isomorphism is natural in the last factor, for its inverse. -/
private theorem smash_assoc_inv_right (A B : 𝕃.Algebra) {C C' : 𝕃.Algebra} (g : C ⟶ C') :
    (L.smash.obj A).map ((L.smash.obj B).map g) ≫ (L.assoc A B C').inv = (L.assoc A B C).inv ≫
      (L.smash.obj ((L.smash.obj A).obj B)).map g := by
  rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_right, Iso.inv_hom_id_assoc]

/-- The associativity isomorphism is natural in the first factor, for its inverse. -/
private theorem smash_assoc_inv_left (B C : 𝕃.Algebra) {A A' : 𝕃.Algebra} (g : A ⟶ A') :
    (L.smash.map g).app ((L.smash.obj B).obj C) ≫ (L.assoc A' B C).inv = (L.assoc A B C).inv ≫
      (L.smash.map ((L.smash.map g).app B)).app C := by
  rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_left, Iso.inv_hom_id_assoc]

/-- The pentagon, solved for moving an inverse associativity isomorphism past `A ∧ −`. -/
private theorem smash_pentagon_inv (A B C D : 𝕃.Algebra) :
    (L.smash.obj A).map ((L.assoc B C D).hom) ≫ (L.assoc A B ((L.smash.obj C).obj D)).inv =
      (L.assoc A ((L.smash.obj B).obj C) D).inv ≫ (L.smash.map (L.assoc A B C).inv).app D ≫
        (L.assoc ((L.smash.obj A).obj B) C D).hom := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← L.pentagon A B C D,
    Iso.map_inv_hom_id_app_assoc, Iso.inv_hom_id_assoc]

namespace SAlgebra

variable {R R' : L.SAlgebra}

section RelativeSmash

variable [HasCoequalizers 𝕃.Algebra]

/-- The functor `K ∧ −` keeps the quotient map `M ∧ N → M ∧_R N` a coequalizer. -/
private def smashRelSmashIsColimit (K : 𝕃.Algebra) (M : R.RightMod) (N : R.Mod) :
    IsColimit (Cofork.ofπ ((L.smash.obj K).map (relSmashπ M N)) (by
      rw [← Functor.map_comp, relSmashπ_condition, Functor.map_comp]) :
        Cofork ((L.smash.obj K).map ((L.smash.map M.ract).app N.obj.carrier))
          ((L.smash.obj K).map ((L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
            (L.smash.obj M.carrier).map N.obj.act))) :=
  have : PreservesColimitsOfSize.{0, 0} (L.smash.obj K) := L.preservesColimitsOfSize_smash_obj K
  isColimitOfHasCoequalizerOfPreservesColimit (L.smash.obj K) _ _

/-- Maps out of `K ∧ (M ∧_R N)` agree if they agree on `K ∧ (M ∧ N)`. -/
theorem epi_smash_relSmashπ (K : 𝕃.Algebra) (M : R.RightMod) (N : R.Mod) :
    Epi ((L.smash.obj K).map (relSmashπ M N)) :=
  Cofork.IsColimit.epi (smashRelSmashIsColimit K M N)

/-- The map `E ∧_R M → E ∧_R N` induced by a map of `R`-modules `M → N`. -/
def relSmashMap (E : R.RightMod) {M N : R.Mod} (g : M ⟶ N) : relSmash E M ⟶ relSmash E N :=
  coequalizer.desc ((L.smash.obj E.carrier).map g.hom.hom ≫ relSmashπ E N) (by
    rw [← (L.smash.map E.ract).naturality_assoc, relSmashπ_condition]
    simp only [Category.assoc]
    rw [reassoc_of% (L.assoc_naturality_right E.carrier R.carrier.obj g.hom.hom),
      ← Functor.map_comp_assoc, g.hom.comm, Functor.map_comp_assoc])

/-- The induced map commutes with the quotient maps. -/
@[reassoc (attr := simp)]
theorem relSmashπ_relSmashMap (E : R.RightMod) {M N : R.Mod} (g : M ⟶ N) :
    relSmashπ E M ≫ relSmashMap E g = (L.smash.obj E.carrier).map g.hom.hom ≫ relSmashπ E N :=
  coequalizer.π_desc _ _

namespace Bimod

variable (B : R'.Bimod R) (M : R.Mod)

/-- The left action of `R'` on `B ∧ M`, descended along the quotient map. -/
def relSmashAct : (L.smash.obj R'.carrier.obj).obj (relSmash B.toRightMod M) ⟶
  relSmash B.toRightMod M :=
  Cofork.IsColimit.desc (smashRelSmashIsColimit R'.carrier.obj B.toRightMod M)
    ((L.assoc _ _ _).inv ≫ (L.smash.map B.act).app M.obj.carrier ≫ relSmashπ B.toRightMod M) (by
      rw [reassoc_of% (L.smash_assoc_inv_middle R'.carrier.obj M.obj.carrier B.ract),
        ← NatTrans.comp_app_assoc, ← Functor.map_comp, (Iso.eq_inv_comp _).2 B.comm]
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rw [relSmashπ_condition B.toRightMod M, Category.assoc,
        reassoc_of% (L.assoc_naturality_left B.act R.carrier.obj M.obj.carrier),
        ← (L.smash.map B.act).naturality_assoc,
        reassoc_of% (L.smash_assoc_inv_right R'.carrier.obj B.carrier M.obj.act),
        reassoc_of% (L.smash_pentagon_inv R'.carrier.obj B.carrier R.carrier.obj M.obj.carrier)])

/-- The action on `B ∧_R M` is the action of `R'` on `B`, followed by the quotient map. -/
@[reassoc]
theorem relSmashAct_π :
    (L.smash.obj R'.carrier.obj).map (relSmashπ B.toRightMod M) ≫ B.relSmashAct M =
      (L.assoc _ _ _).inv ≫ (L.smash.map B.act).app M.obj.carrier ≫ relSmashπ B.toRightMod M :=
  Cofork.IsColimit.π_desc' (smashRelSmashIsColimit R'.carrier.obj B.toRightMod M) _ _

/-- The `R'`-module `B ∧_R M` of an `(R', R)`-bimodule `B` and an `R`-module `M`. -/
def relSmashMod : R'.Mod where
  obj :=
    { carrier := relSmash B.toRightMod M
      act := B.relSmashAct M
      act_assoc := by
        have := epi_smash_relSmashπ ((L.smash.obj R'.carrier.obj).obj R'.carrier.obj)
          B.toRightMod M
        rw [← cancel_epi ((L.smash.obj ((L.smash.obj R'.carrier.obj).obj R'.carrier.obj)).map
            (relSmashπ B.toRightMod M)),
          (L.smash.map R'.mul).naturality_assoc, relSmashAct_π,
          reassoc_of% (L.assoc_naturality_right R'.carrier.obj R'.carrier.obj
            (relSmashπ B.toRightMod M)),
          ← Functor.map_comp_assoc, relSmashAct_π]
        simp only [Functor.map_comp, Category.assoc]
        rw [relSmashAct_π,
          reassoc_of% (L.smash_assoc_inv_left B.carrier M.obj.carrier R'.mul),
          ← NatTrans.comp_app_assoc, ← Functor.map_comp, B.act_assoc,
          reassoc_of% (L.smash_assoc_inv_middle R'.carrier.obj M.obj.carrier B.act)]
        simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
        have hp : ∀ X Y Z W : 𝕃.Algebra,
            (L.assoc X Y ((L.smash.obj Z).obj W)).hom ≫
              (L.smash.obj X).map (L.assoc Y Z W).inv ≫
                (L.assoc X ((L.smash.obj Y).obj Z) W).inv =
            (L.assoc ((L.smash.obj X).obj Y) Z W).inv ≫
              (L.smash.map (L.assoc X Y Z).hom).app W := by
          intro X Y Z W
          rw [Iso.eq_inv_comp, ← Category.assoc, ← L.pentagon]
          simp only [Category.assoc, Iso.map_hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
        rw [reassoc_of% hp]
      act_unit := by
        have := epi_smash_relSmashπ L.sphere B.toRightMod M
        have n := L.unitMap.naturality (relSmashπ B.toRightMod M)
        dsimp only [Functor.id_obj, Functor.id_map] at n
        rw [← cancel_epi ((L.smash.obj L.sphere).map (relSmashπ B.toRightMod M)),
          (L.smash.map R'.unit).naturality_assoc, relSmashAct_π,
          reassoc_of% (L.smash_assoc_inv_left B.carrier M.obj.carrier R'.unit),
          ← NatTrans.comp_app_assoc, ← Functor.map_comp, B.act_unit, ← L.unitMap_assoc,
          Category.assoc, Iso.inv_hom_id_assoc]
        exact n.symm }
  property := isSModule_relSmash B.toRightMod M

/-- The functor `B ∧_R −` from `R`-modules to `R'`-modules of an `(R', R)`-bimodule `B`. -/
def relSmashFunctor : R.Mod ⥤ R'.Mod where
  obj M := B.relSmashMod M
  map {M N} g := ObjectProperty.homMk ⟨relSmashMap B.toRightMod g, by
    have := epi_smash_relSmashπ R'.carrier.obj B.toRightMod M
    change ((L.smash.obj R'.carrier.obj).map (relSmashMap B.toRightMod g)) ≫ B.relSmashAct N =
      B.relSmashAct M ≫ relSmashMap B.toRightMod g
    rw [← cancel_epi ((L.smash.obj R'.carrier.obj).map (relSmashπ B.toRightMod M)),
      ← Functor.map_comp_assoc,
      relSmashπ_relSmashMap, Functor.map_comp_assoc, relSmashAct_π, relSmashAct_π_assoc,
      relSmashπ_relSmashMap,
        reassoc_of% (L.smash_assoc_inv_right R'.carrier.obj B.carrier g.hom.hom),
      (L.smash.map B.act).naturality_assoc]⟩
  map_id M := ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext
    (relSmash_hom_ext (M := B.toRightMod) (N := M) (by
      change relSmashπ B.toRightMod M ≫ relSmashMap B.toRightMod (𝟙 M) =
        relSmashπ B.toRightMod M ≫ 𝟙 _
      rw [relSmashπ_relSmashMap, Category.comp_id]
      exact (congrArg (· ≫ relSmashπ B.toRightMod M) ((L.smash.obj _).map_id _)).trans
        (Category.id_comp _))))
  map_comp {M N P} g h := ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext
    (relSmash_hom_ext (M := B.toRightMod) (N := M) (by
      change relSmashπ B.toRightMod M ≫ relSmashMap B.toRightMod (g ≫ h) =
        relSmashπ B.toRightMod M ≫ relSmashMap B.toRightMod g ≫ relSmashMap B.toRightMod h
      rw [relSmashπ_relSmashMap, relSmashπ_relSmashMap_assoc, relSmashπ_relSmashMap,
        ← Functor.map_comp_assoc]
      rfl)))

end Bimod

end RelativeSmash

/-! ### Change of S-algebras along a map `f : R → R'` -/

variable (f : R.carrier.obj ⟶ R'.carrier.obj) (hfη : R.unit ≫ f = R'.unit)
  (hfφ : R.mul ≫ f = (L.smash.map f).app R.carrier.obj ≫ (L.smash.obj R'.carrier.obj).map f ≫
    R'.mul)

/-- *Restriction of scalars* `f^* : 𝓜_{R'} ⥤ 𝓜_R` along a map of S-algebras `f : R → R'`: an
`R'`-module `(M, μ)` goes to the same S-module with `R` acting by `μ ∘ (f ∧ 1)`, and a map of
`R'`-modules goes to the same underlying map. It is right adjoint to extension of scalars:
`CoordinateFree.LSmashStructure.SAlgebra.nonempty_extendScalars_adj_restrictScalars`.

Convention: `L` is any smash structure on the algebras of a monad on spectra, the usual case being that of the linear isometries monad; a map of S-algebras is a map `f` of the underlying objects with the two hypotheses saying that it respects the units and the products.
See more: standard textbooks
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.74.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §5, end
(restriction and extension of scalars) -/
def restrictScalars : R'.Mod ⥤ R.Mod where
  obj M :=
    { obj :=
        { carrier := M.obj.carrier
          act := (L.smash.map f).app M.obj.carrier ≫ M.obj.act
          act_assoc := by
            rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, hfφ]
            simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
            rw [M.obj.act_assoc,
              reassoc_of% (L.assoc_naturality_middle R'.carrier.obj f M.obj.carrier),
              reassoc_of% (L.assoc_naturality_left f R.carrier.obj M.obj.carrier)]
            simp only [NatTrans.naturality_assoc]
          act_unit := by
            rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, hfη, M.obj.act_unit] }
      property := M.property }
  map {M N} g := ObjectProperty.homMk ⟨g.hom.hom, by
    change ((L.smash.obj R.carrier.obj).map g.hom.hom) ≫ (L.smash.map f).app N.obj.carrier ≫
      N.obj.act =
      ((L.smash.map f).app M.obj.carrier ≫ M.obj.act) ≫ g.hom.hom
    rw [(L.smash.map f).naturality_assoc, g.hom.comm, Category.assoc]⟩
  map_id _ := ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext rfl)

/-- *Restriction of scalars on derived categories* `f^* : 𝒟_{R'} ⥤ 𝒟_R`: restriction of scalars
carries weak equivalences to weak equivalences, so it passes to the localizations at them.

Convention: `L` is any smash structure on the algebras of a monad on spectra, the usual case being that of the linear isometries monad; the derived category of `R`-modules is the localization of the category of `R`-modules at its weak equivalences.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §5, end
(restriction and extension of scalars)
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.74.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §5, end
(restriction and extension of scalars) -/
def derivedRestrictScalars : Mod.DerivedCategory R' ⥤ Mod.DerivedCategory R :=
  Localization.Construction.lift (restrictScalars f hfη hfφ ⋙ (Mod.weakEquivalences R).Q)
    fun _ _ g hg => (Mod.weakEquivalences R).Q_inverts ((restrictScalars f hfη hfφ).map g) hg

/-- `R'` as a right `R`-module along a map of S-algebras `f : R → R'`, through
`R' ∧ R → R' ∧ R' → R'`, the map `1 ∧ f` followed by the product of `R'`.

Convention: `L` is any smash structure on the algebras of a monad on spectra, the usual case being that of the linear isometries monad; a map of S-algebras is given as for restriction of scalars.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §5, end
(restriction and extension of scalars)
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.74.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §5, end
(restriction and extension of scalars) -/
def rightModOfHom : R.RightMod where
  carrier := R'.carrier.obj
  ract := (L.smash.obj R'.carrier.obj).map f ≫ R'.mul
  ract_assoc := by
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc,
      ← (L.smash.map R'.mul).naturality_assoc, R'.mul_assoc,
      reassoc_of% (L.assoc_naturality_right R'.carrier.obj R'.carrier.obj f),
      reassoc_of% (L.assoc_naturality_middle R'.carrier.obj f R.carrier.obj),
      ← Functor.map_comp_assoc (L.smash.obj R'.carrier.obj) R.mul f, hfφ]
    simp only [Functor.map_comp, Category.assoc]
  ract_unit := by rw [← Functor.map_comp_assoc, hfη, R'.mul_unit]
  isSModule := R'.carrier.property

/-- `R'` as an `(R', R)`-bimodule along a map of S-algebras `f : R → R'`: the product is the left
action of `R'`, and `R` acts on the right through `f` as in `rightModOfHom`.

Convention: `L` is any smash structure on the algebras of a monad on spectra, the usual case being that of the linear isometries monad; a map of S-algebras is given as for restriction of scalars.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §5, end
(restriction and extension of scalars)
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.74.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §5, end
(restriction and extension of scalars) -/
def bimodOfHom : R'.Bimod R where
  __ := rightModOfHom f hfη hfφ
  act := R'.mul
  act_assoc := R'.mul_assoc
  act_unit := R'.unit_mul
  comm := by
    change (L.assoc R'.carrier.obj R'.carrier.obj R.carrier.obj).hom ≫
        (L.smash.obj R'.carrier.obj).map ((L.smash.obj R'.carrier.obj).map f ≫ R'.mul) ≫ R'.mul =
      (L.smash.map R'.mul).app R.carrier.obj ≫ (L.smash.obj R'.carrier.obj).map f ≫ R'.mul
    rw [L.map_comp_mul_isLinear R' f]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

variable [HasCoequalizers 𝕃.Algebra]

/-- *Extension of scalars* `f_! : 𝓜_R ⥤ 𝓜_{R'}` along a map of S-algebras `f : R → R'`: an
`R`-module `M` goes to `R' ∧_R M`, formed with the `(R', R)`-bimodule `R'`, and a map `g` of
`R`-modules to the map `R' ∧_R g` induced by `1 ∧ g`. It is left adjoint to restriction of scalars:
`CoordinateFree.LSmashStructure.SAlgebra.nonempty_extendScalars_adj_restrictScalars`.

Convention: `L` is any smash structure on the algebras of a monad on spectra, the usual case being that of the linear isometries monad; coequalizers of algebras over the monad are assumed to exist; the functor is the one of modules, not its derived functor.
See more: standard textbooks
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.74.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §5, end
(restriction and extension of scalars) -/
def extendScalars : R.Mod ⥤ R'.Mod :=
  (bimodOfHom f hfη hfφ).relSmashFunctor

/-- The `R'`-module `f_! M = R' ∧_R M` of an `R`-module `M` along a map of S-algebras
`f : R → R'`: the smash product over `R` of `R'`, as a right `R`-module through `f`, with `M`,
acted on by `R'` through the left action on its first factor.

Convention: `L` is any smash structure on the algebras of a monad on spectra, the usual case being that of the linear isometries monad; coequalizers of algebras over the monad are assumed to exist.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §5, end
(restriction and extension of scalars)
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.74.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §5, end
(restriction and extension of scalars) -/
def ExtendScalars (M : R.Mod) : R'.Mod :=
  (extendScalars f hfη hfφ).obj M

/-- The action on `f_! M`: the product of `R'` on the first factor of `R' ∧ (R' ∧ M)`, followed by
the quotient map. -/
theorem extendScalars_obj_act (M : R.Mod) :
    (L.smash.obj R'.carrier.obj).map (relSmashπ (rightModOfHom f hfη hfφ) M) ≫
        ((extendScalars f hfη hfφ).obj M).obj.act =
      (L.assoc _ _ _).inv ≫ (L.smash.map R'.mul).app M.obj.carrier ≫
        relSmashπ (rightModOfHom f hfη hfφ) M :=
  Bimod.relSmashAct_π (bimodOfHom f hfη hfφ) M

/-- The value of `f_!` on a map `g`, on the quotient map: `1 ∧ g`. -/
theorem relSmashπ_extendScalars_map {M N : R.Mod} (g : M ⟶ N) :
    relSmashπ (rightModOfHom f hfη hfφ) M ≫ ((extendScalars f hfη hfφ).map g).hom.hom =
      (L.smash.obj R'.carrier.obj).map g.hom.hom ≫ relSmashπ (rightModOfHom f hfη hfφ) N :=
  relSmashπ_relSmashMap (rightModOfHom f hfη hfφ) g

end SAlgebra

end LSmashStructure

end CoordinateFree
