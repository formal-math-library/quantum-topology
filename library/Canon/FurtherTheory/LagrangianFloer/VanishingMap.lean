/-
Maps of vanishing cycles.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingCycles
import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective

/-!
# Maps of vanishing cycles

Let `G : U' → U` be a continuous map and `l` a logarithm of `f ∘ G` on the cover of `U'` by
logarithms of `f'`, for example the logarithm of `f'` if `f' = f ∘ G`.  A map from a complex `C` of
sheaves on `U` to the direct image of a complex `C'` on `U'` extends to the resolutions on the
covers, so it gives a map from the inverse image of the vanishing cycles of `C` to those of `C'`.

## Main definitions

* `FurtherTheory.LagrangianFloer.inverseImage k x K`: the inverse image of a complex of sheaves.
* `FurtherTheory.LagrangianFloer.vanishingCyclesMap k h hl c`: the map of vanishing cycles.
-/

open CategoryTheory Limits TopologicalSpace ZeroObject

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- A map to a K-injective complex of injective objects extends along a monomorphic
quasi-isomorphism. -/
theorem exists_extension {A : Type*} [Category A] [Abelian A] {K L I : CochainComplex A ℤ}
    (a : K ⟶ L) [hm : Mono a] [hq : QuasiIso a] [I.IsKInjective] (hI : ∀ n, Injective (I.X n))
    (g : K ⟶ I) : ∃ e, a ≫ e = g := by
  have := CochainComplex.rlp_of_isKInjective I hI a ⟨hm, hq⟩
  have sq : CommSq g a (0 : I ⟶ 0) 0 := ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- The inverse image of a complex of sheaves along a continuous map. -/
def inverseImage (k : Type) [Ring k] {X S : TopCat.{0}} (x : S ⟶ X)
    (K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ) :
    CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ :=
  ((TopCat.Sheaf.pullback (ModuleCat.{0} k) x).mapHomologicalComplex _).obj K

/-- Inverse images of sheaves along composable maps compose. -/
def sheafPullbackComp (k : Type) [Ring k] {U U' P : TopCat.{0}} (G : P ⟶ U') (H : U' ⟶ U) :
    TopCat.Sheaf.pullback (ModuleCat.{0} k) H ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} k) G ≅
      TopCat.Sheaf.pullback (ModuleCat.{0} k) (G ≫ H) :=
  Adjunction.leftAdjointUniq
    ((TopCat.Sheaf.pullbackPushforwardAdjunction _ H).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction _ G))
    (TopCat.Sheaf.pullbackPushforwardAdjunction _ (G ≫ H))

variable (k : Type) [CommRing k] {U U' P P' : TopCat.{0}}

/-- Inverse images of complexes of sheaves along the two sides of a commutative square. -/
def pullbackSquareIso {i : P ⟶ U} {G : U' ⟶ U} {j : P' ⟶ P} {i' : P' ⟶ U'}
    (h : j ≫ i = i' ≫ G) :
    inverseImageFunctor k i ⋙ inverseImageFunctor k j ≅
      inverseImageFunctor k G ⋙ inverseImageFunctor k i' :=
  NatIso.mapHomologicalComplex
    (sheafPullbackComp k j i ≪≫ eqToIso (by rw [h]) ≪≫ (sheafPullbackComp k i' G).symm) _

section Pullback

variable {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P} {G : U' ⟶ U} (h : j ≫ i = i' ≫ G)
  {f : U → ℂ} {f' : U' → ℂ}

/-- A map from a complex on `U` to the direct image of a complex on `U'` gives a map of inverse
images along a commutative square. -/
def restrictHom {C : SheafComplex k U} {C' : SheafComplex k U'}
    (c : C ⟶ (directImageFunctor k G).obj C') :
    inverseImage k j ((inverseImageFunctor k i).obj C) ⟶ (inverseImageFunctor k i').obj C' :=
  (pullbackSquareIso k h).hom.app C ≫
    (inverseImageFunctor k i').map (((imageAdjunction k G).homEquiv _ _).symm c)

variable {k} in
theorem map_comp_restrictHom {A B : SheafComplex k U} {B' : SheafComplex k U'} (a : A ⟶ B)
    (b : B ⟶ (directImageFunctor k G).obj B') :
    (inverseImageFunctor k j).map ((inverseImageFunctor k i).map a) ≫ restrictHom k h b =
      restrictHom k h (a ≫ b) := by
  refine ((pullbackSquareIso k h).hom.naturality_assoc a _).trans
    (congrArg ((pullbackSquareIso k h).hom.app A ≫ ·) ?_)
  exact ((inverseImageFunctor k i').map_comp _ _).symm.trans (congrArg _
    ((imageAdjunction k G).homEquiv_naturality_left_symm _ _).symm)

variable {k} in
theorem restrictHom_comp_map {A : SheafComplex k U} {A' B' : SheafComplex k U'}
    (a : A ⟶ (directImageFunctor k G).obj A') (b : A' ⟶ B') :
    restrictHom k h a ≫ (inverseImageFunctor k i').map b =
      restrictHom k h (a ≫ (directImageFunctor k G).map b) := by
  refine (Category.assoc _ _ _).trans (congrArg ((pullbackSquareIso k h).hom.app A ≫ ·) ?_)
  exact ((inverseImageFunctor k i').map_comp _ _).symm.trans (congrArg _
    ((imageAdjunction k G).homEquiv_naturality_right_symm _ _).symm)

variable {k} in
/-- A map from a map `a` of complexes on `U` to the direct image of a map `a'` on `U'` gives a map
of the cones of their inverse images along a commutative square. -/
def restrictCone {A B : SheafComplex k U} {a : A ⟶ B} {A' B' : SheafComplex k U'} {a' : A' ⟶ B'}
    (s : A ⟶ (directImageFunctor k G).obj A') (t : B ⟶ (directImageFunctor k G).obj B')
    (w : a ≫ t = s ≫ (directImageFunctor k G).map a') :
    inverseImage k j (CochainComplex.mappingCone ((inverseImageFunctor k i).map a)) ⟶
      CochainComplex.mappingCone ((inverseImageFunctor k i').map a') :=
  (CochainComplex.mappingCone.mapHomologicalComplexIso ((inverseImageFunctor k i).map a)
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)).hom ≫
    CochainComplex.mappingCone.map _ _ (restrictHom k h s) (restrictHom k h t)
      ((map_comp_restrictHom h a t).trans ((congrArg _ w).trans (restrictHom_comp_map h s a').symm))

/-- The logarithm of a function on its cover by logarithms. -/
def coverLog (f : U → ℂ) : C(expCover f, ℂ) :=
  ⟨fun y => y.1.2, by fun_prop⟩

theorem exp_coverLog (hf : ∀ u, f' u = f (G u)) (y : expCover f') :
    Complex.exp (coverLog f' y) = f (G y.1.1) :=
  y.2.trans (hf _)

variable {l : C(expCover f', ℂ)} (hl : ∀ y, Complex.exp (l y) = f (G y.1.1))

/-- The map of covers over `G` given by a logarithm `l` of `f ∘ G` on the cover of `U'`. -/
def expCoverMap : expCover f' ⟶ expCover f :=
  TopCat.ofHom ⟨fun y => ⟨(G y.1.1, l y), hl y⟩,
    ((G.hom.continuous.comp (expProjection f').hom.continuous).prodMk l.continuous).subtype_mk _⟩

/-- A map of complexes of sheaves extends to the resolutions on the covers. -/
theorem exists_resolution_map {C : SheafComplex k U} {C' : SheafComplex k U'}
    (c : C ⟶ (directImageFunctor k G).obj C') :
    ∃ e : (resolution k _).obj ((inverseImageFunctor k (expProjection f)).obj C) ⟶
        (directImageFunctor k (expCoverMap hl)).obj
          ((resolution k _).obj ((inverseImageFunctor k (expProjection f')).obj C')),
      (toCoverDirectImage k f).app C ≫ (directImageFunctor k (expProjection f)).map e =
        c ≫ (directImageFunctor k G).map ((toCoverDirectImage k f').app C') := by
  let I := (resolution k _).obj ((inverseImageFunctor k (expProjection f')).obj C')
  let J := (directImageFunctor k (expCoverMap hl)).obj I
  let a := imageAdjunction k (expProjection f)
  let D := (inverseImageFunctor k (expProjection f)).obj C
  obtain ⟨hm, hq, -⟩ := resolution_spec k D
  obtain ⟨-, -, hI, hX⟩ := resolution_spec k ((inverseImageFunctor k (expProjection f')).obj C')
  have b := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (expCoverMap hl)
  have hJ : J.IsKInjective := b.isKInjective_mapHomologicalComplex_obj I
  obtain ⟨e, he⟩ := exists_extension ((toResolution k _).app D) (fun n => b.map_injective _ (hX n))
    ((a.homEquiv C J).symm (c ≫ (directImageFunctor k G).map ((toCoverDirectImage k f').app C')))
  refine ⟨e, Eq.trans ?_ ((a.homEquiv C J).apply_symm_apply _)⟩
  refine Eq.trans ?_ ((a.homEquiv_unit C J _).symm.trans (congrArg (a.homEquiv C J) he))
  exact (Category.assoc _ _ _).trans (congrArg (a.unit.app C ≫ ·)
    ((directImageFunctor k (expProjection f)).map_comp ((toResolution k _).app D) e).symm)

/-- Pull back of vanishing cycles for a map from `C` to the direct image of `C'` and a logarithm of
`f ∘ G` on the cover of `U'`. -/
def vanishingCyclesMap {C : SheafComplex k U} {C' : SheafComplex k U'}
    (c : C ⟶ (directImageFunctor k G).obj C') :
    inverseImage k j ((vanishingCycleFunctor k f i).obj C) ⟶
      (vanishingCycleFunctor k f' i').obj C' :=
  restrictCone h c _ (exists_resolution_map k hl c).choose_spec

end Pullback

end FurtherTheory.LagrangianFloer

end
