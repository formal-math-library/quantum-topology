/-
Invertible families of twisted standard sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistedInverse

/-!
# Invertible families of twisted standard sectors

Suppose a defect is attached functorially to each defect, with isomorphisms of algebras that are
natural, and a sector between the two that is the standard space twisted by them. Isomorphisms of
defects act on these sectors by canonical unitaries, so the sectors form a functor to sectors. The
inverse sectors form another, and the units and counits are natural isomorphisms.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.Twisting`: such families.
* `FieldTheoryResults.ConformalNets.Operations.Twisting.functor`,
  `FieldTheoryResults.ConformalNets.Operations.Twisting.inverseFunctor`: the two functors.
* `FieldTheoryResults.ConformalNets.Operations.Twisting.unit`,
  `FieldTheoryResults.ConformalNets.Operations.Twisting.counit`: the isomorphisms to vacuum sectors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.Twisting.unit_natural`,
  `FieldTheoryResults.ConformalNets.Operations.Twisting.counit_natural`: they are natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable {O : Operations}

section Maps

variable {A B A' B' : FiniteNet} {X D : Defect A B} {X' D' : Defect A' B'}
  {α : NormalStarAlgHom (X.net.alg BiInterval.standard).alg (D.net.alg BiInterval.standard).alg}
  {α' : NormalStarAlgHom (X'.net.alg BiInterval.standard).alg
    (D'.net.alg BiInterval.standard).alg}
  (f : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', D'⟩) (κ : DefectIsoOver f.src f.tgt X.net X'.net)

/-- **An isomorphism of defects induces a morphism of standard spaces twisted above.** -/
theorem IsUpperTwist.exists_map {H : DefectSector X D} {H' : DefectSector X' D'}
    {u : (O.standard D).space ≃ₗᵢ[ℂ] H.sector.space}
    {u' : (O.standard D').space ≃ₗᵢ[ℂ] H'.sector.space} (hu : O.IsUpperTwist α H u)
    (hu' : O.IsUpperTwist α' H' u')
    (hκ : ∀ x, α' (κ.hom BiInterval.standard x) = f.iso.hom BiInterval.standard (α x)) :
    ∃ k : SectorHom ⟨A, B, X, D, H⟩ ⟨A', B', X', D', H'⟩,
      SectorObj.upperFunctor.map k = ⟨f.src, f.tgt, κ⟩ ∧ SectorObj.lowerFunctor.map k = f ∧
        IsTwistMap (f.iso.hom BiInterval.standard) u u' k.toCLM := by
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.standard D) (O.standard D')
    (f.iso.hom BiInterval.standard) (f.iso.bijective BiInterval.standard)
  let T : H.sector.space →L[ℂ] H'.sector.space :=
    ((u.symm.trans W).trans u').toContinuousLinearEquiv
  have hT : ∀ v, T (u v) = u' (W v) := fun v =>
    congrArg (fun z => u' (W z)) (u.symm_apply_apply v)
  obtain ⟨k, hs, ht, h₁, h₂, hk⟩ := exists_sectorHom_of_bimodule
    (H := ⟨A, B, X, D, H⟩) (K := ⟨A', B', X', D', H'⟩) κ f.iso T
    (fun x => ContinuousLinearMap.ext fun z => by
      obtain ⟨v, rfl⟩ := u.surjective z
      exact (congrArg T (hu.1 x v).symm).trans ((hT _).trans ((congrArg u' ((hW.1 _ v).trans
        (congrArg (fun n => (O.standard D').rep n (W v)) (hκ x).symm))).trans
          ((hu'.1 _ _).trans (congrArg _ (hT v).symm)))))
    fun y => ContinuousLinearMap.ext fun z => by
      obtain ⟨v, rfl⟩ := u.surjective z
      exact (congrArg T (hu.2 y v).symm).trans ((hT _).trans ((congrArg u' (hW.right y v)).trans
        ((hu'.2 _ _).trans (congrArg _ (hT v).symm))))
  refine ⟨k, DefectHom.ext hs ht h₁, DefectHom.ext hs ht h₂, fun {W'} hW' v => ?_⟩
  obtain rfl := hW.unique (f.iso.bijective BiInterval.standard) hW'
  rw [hk, hT]

/-- **An isomorphism of defects induces a morphism of standard spaces twisted below.** -/
theorem IsLowerTwist.exists_map {K : DefectSector D X} {K' : DefectSector D' X'}
    {w : (O.standard D).space ≃ₗᵢ[ℂ] K.sector.space}
    {w' : (O.standard D').space ≃ₗᵢ[ℂ] K'.sector.space} (hw : O.IsLowerTwist α K w)
    (hw' : O.IsLowerTwist α' K' w')
    (hκ : ∀ x, α' (κ.hom BiInterval.standard x) = f.iso.hom BiInterval.standard (α x)) :
    ∃ k : SectorHom ⟨A, B, D, X, K⟩ ⟨A', B', D', X', K'⟩,
      SectorObj.upperFunctor.map k = f ∧ SectorObj.lowerFunctor.map k = ⟨f.src, f.tgt, κ⟩ ∧
        IsTwistMap (f.iso.hom BiInterval.standard) w w' k.toCLM := by
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.standard D) (O.standard D')
    (f.iso.hom BiInterval.standard) (f.iso.bijective BiInterval.standard)
  let T : K.sector.space →L[ℂ] K'.sector.space :=
    ((w.symm.trans W).trans w').toContinuousLinearEquiv
  have hT : ∀ v, T (w v) = w' (W v) := fun v =>
    congrArg (fun z => w' (W z)) (w.symm_apply_apply v)
  obtain ⟨k, hs, ht, h₁, h₂, hk⟩ := exists_sectorHom_of_bimodule
    (H := ⟨A, B, D, X, K⟩) (K := ⟨A', B', D', X', K'⟩) f.iso κ T
    (fun x => ContinuousLinearMap.ext fun z => by
      obtain ⟨v, rfl⟩ := w.surjective z
      exact (congrArg T (hw.1 x v).symm).trans ((hT _).trans ((congrArg w' (hW.1 x v)).trans
        ((hw'.1 _ _).trans (congrArg _ (hT v).symm)))))
    fun y => ContinuousLinearMap.ext fun z => by
      obtain ⟨v, rfl⟩ := w.surjective z
      exact (congrArg T (hw.2 y v).symm).trans ((hT _).trans ((congrArg w' ((hW.right _ v).trans
        (congrArg (fun n => ((O.standard D').right n).unop (W v)) (hκ y).symm))).trans
          ((hw'.2 _ _).trans (congrArg _ (hT v).symm))))
  refine ⟨k, DefectHom.ext hs ht h₁, DefectHom.ext hs ht h₂, fun {W'} hW' v => ?_⟩
  obtain rfl := hW.unique (f.iso.bijective BiInterval.standard) hW'
  rw [hk, hT]

end Maps

/-- Morphisms of twisted standard spaces over the same morphisms of defects and with a map of
twists are equal. -/
theorem twistHom_unique {H K : SectorObj} {N N' : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}
    {S' : StandardForm N'.alg} {σ : NormalStarAlgHom N.alg N'.alg}
    {p : SectorObj.upperFunctor.obj H ⟶ SectorObj.upperFunctor.obj K}
    {q : SectorObj.lowerFunctor.obj H ⟶ SectorObj.lowerFunctor.obj K}
    (hσ : Function.Bijective σ.toStarAlgHom) {w : S.space ≃ₗᵢ[ℂ] H.sector.sector.space}
    {w' : S'.space ≃ₗᵢ[ℂ] K.sector.sector.space} {k k' : H ⟶ K}
    (h : SectorObj.upperFunctor.map k = p ∧ SectorObj.lowerFunctor.map k = q ∧
      IsTwistMap σ w w' (SectorHom.toCLM k))
    (h' : SectorObj.upperFunctor.map k' = p ∧ SectorObj.lowerFunctor.map k' = q ∧
      IsTwistMap σ w w' (SectorHom.toCLM k')) : k = k' :=
  sectorHom_eq (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm)
    (DFunLike.congr_fun (IsTwistMap.unique hσ h.2.2 h'.2.2))

/-- A defect attached functorially to each defect, natural isomorphisms of their algebras, and
sectors that are the standard spaces twisted above by them. -/
structure Twisting (O : Operations) where
  /-- The upper defect. -/
  pair {A B : FiniteNet} (D : Defect A B) : Defect A B
  /-- Its values on isomorphisms. -/
  pairMap {X Y : DefectObj} (f : X ⟶ Y) :
    DefectIsoOver f.src f.tgt (pair X.defect).net (pair Y.defect).net
  /-- It keeps identities. -/
  pairMap_id (X : DefectObj) (I : BiInterval) (x : ((pair X.defect).net.alg I).Elements) :
    (pairMap (𝟙 X)).hom I x = x
  /-- It keeps composites. -/
  pairMap_comp {X Y Z : DefectObj} (f : X ⟶ Y) (g : Y ⟶ Z) (I : BiInterval)
    (x : ((pair X.defect).net.alg I).Elements) :
    (pairMap (f ≫ g)).hom I x = (pairMap g).hom I ((pairMap f).hom I x)
  /-- The isomorphism of algebras. -/
  collapse {A B : FiniteNet} (D : Defect A B) :
    NormalStarAlgHom ((pair D).net.alg BiInterval.standard).alg
      (D.net.alg BiInterval.standard).alg
  /-- It is one. -/
  collapse_bijective {A B : FiniteNet} (D : Defect A B) :
    Function.Bijective (collapse D).toStarAlgHom
  /-- It is natural. -/
  collapse_natural {X Y : DefectObj} (f : X ⟶ Y)
    (x : ((pair X.defect).net.alg BiInterval.standard).Elements) :
    collapse Y.defect ((pairMap f).hom BiInterval.standard x) =
      f.iso.hom BiInterval.standard (collapse X.defect x)
  /-- The sector. -/
  sector {A B : FiniteNet} (D : Defect A B) : DefectSector (pair D) D
  /-- Its identification with the standard space. -/
  twist {A B : FiniteNet} (D : Defect A B) : (O.standard D).space ≃ₗᵢ[ℂ] (sector D).sector.space
  /-- It twists above by the isomorphism. -/
  isUpperTwist {A B : FiniteNet} (D : Defect A B) :
    O.IsUpperTwist (collapse D) (sector D) (twist D)

namespace Twisting

variable (T : O.Twisting) {X Y : DefectObj}

/-- The upper defects as a functor. -/
def pairFunctor : DefectObj ⥤ DefectObj where
  obj X := ⟨X.src, X.tgt, T.pair X.defect⟩
  map f := ⟨f.src, f.tgt, T.pairMap f⟩
  map_id X := DefectHom.ext rfl rfl (T.pairMap_id X)
  map_comp f g := DefectHom.ext rfl rfl (T.pairMap_comp f g)

/-- The sector of a defect as an object of the category of sectors. -/
abbrev obj (X : DefectObj) : SectorObj :=
  ⟨X.src, X.tgt, (T.pairFunctor.obj X).defect, X.defect, T.sector X.defect⟩

/-- An isomorphism of defects induces a morphism of their sectors. -/
theorem exists_map (f : X ⟶ Y) :
    ∃ k : T.obj X ⟶ T.obj Y, SectorObj.upperFunctor.map k = T.pairFunctor.map f ∧
      SectorObj.lowerFunctor.map k = f ∧
        IsTwistMap (f.iso.hom BiInterval.standard) (T.twist X.defect) (T.twist Y.defect)
          (SectorHom.toCLM k) :=
  (T.isUpperTwist X.defect).exists_map f (T.pairMap f) (T.isUpperTwist Y.defect)
    (T.collapse_natural f)

/-- **The sectors as a functor.** -/
def functor : DefectObj ⥤ SectorObj where
  obj := T.obj
  map f := (T.exists_map f).choose
  map_id X := twistHom_unique (k' := 𝟙 (T.obj X))
    ((𝟙 X : X ⟶ X).iso.bijective BiInterval.standard) (T.exists_map (𝟙 X)).choose_spec
    ⟨(T.pairFunctor.map_id X).symm, rfl, isTwistMap_id _⟩
  map_comp {X Y Z} f g := by
    obtain ⟨h₁, h₂, h₃⟩ := (T.exists_map f).choose_spec
    obtain ⟨k₁, k₂, k₃⟩ := (T.exists_map g).choose_spec
    refine twistHom_unique ((f ≫ g).iso.bijective BiInterval.standard)
      (T.exists_map (f ≫ g)).choose_spec
      ⟨?_, ?_, IsTwistMap.comp (f.iso.bijective _) (g.iso.bijective _) h₃ k₃⟩
    · exact (SectorObj.upperFunctor.map_comp _ _).trans
        ((congr_arg₂ (fun a b => a ≫ b) h₁ k₁).trans (T.pairFunctor.map_comp f g).symm)
    · exact (SectorObj.lowerFunctor.map_comp _ _).trans (congr_arg₂ (fun a b => a ≫ b) h₂ k₂)

/-- The values of the functor lie over the two isomorphisms and are canonical unitaries. -/
theorem functor_map_spec (f : X ⟶ Y) :
    SectorObj.upperFunctor.map (T.functor.map f) = T.pairFunctor.map f ∧
      SectorObj.lowerFunctor.map (T.functor.map f) = f ∧
        IsTwistMap (f.iso.hom BiInterval.standard) (T.twist X.defect) (T.twist Y.defect)
          (SectorHom.toCLM (T.functor.map f)) :=
  (T.exists_map f).choose_spec

/-- The upper defect of the functor. -/
theorem functor_upper : T.functor ⋙ SectorObj.upperFunctor = T.pairFunctor :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X _ f =>
    (T.functor_map_spec f).1.trans
      ((Category.id_comp _).symm.trans (congrArg (fun k => 𝟙 (T.pairFunctor.obj X) ≫ k)
        (Category.comp_id _).symm))

/-- The lower defect of the functor is the defect. -/
theorem functor_lower : T.functor ⋙ SectorObj.lowerFunctor = 𝟭 DefectObj :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X _ f =>
    (T.functor_map_spec f).2.1.trans
      ((Category.id_comp f).symm.trans (congrArg (fun k => 𝟙 X ≫ k) (Category.comp_id f).symm))

/-- The inverse sector of a defect. -/
def inverse {A B : FiniteNet} (D : Defect A B) : DefectSector D (T.pair D) :=
  (T.isUpperTwist D).exists_inverse.choose

/-- The identification of the inverse with the standard space. -/
def inverseTwist {A B : FiniteNet} (D : Defect A B) :
    (O.standard D).space ≃ₗᵢ[ℂ] (T.inverse D).sector.space :=
  (T.isUpperTwist D).exists_inverse.choose_spec.choose

/-- The inverse is twisted below. -/
theorem isLowerTwist {A B : FiniteNet} (D : Defect A B) :
    O.IsLowerTwist (T.collapse D) (T.inverse D) (T.inverseTwist D) :=
  (T.isUpperTwist D).exists_inverse.choose_spec.choose_spec

/-- The inverse sector as an object of the category of sectors. -/
abbrev inverseObj (X : DefectObj) : SectorObj :=
  ⟨X.src, X.tgt, X.defect, (T.pairFunctor.obj X).defect, T.inverse X.defect⟩

/-- An isomorphism of defects induces a morphism of the inverse sectors. -/
theorem exists_inverseMap (f : X ⟶ Y) :
    ∃ k : T.inverseObj X ⟶ T.inverseObj Y, SectorObj.upperFunctor.map k = f ∧
      SectorObj.lowerFunctor.map k = T.pairFunctor.map f ∧
        IsTwistMap (f.iso.hom BiInterval.standard) (T.inverseTwist X.defect)
          (T.inverseTwist Y.defect) (SectorHom.toCLM k) :=
  (T.isLowerTwist X.defect).exists_map f (T.pairMap f) (T.isLowerTwist Y.defect)
    (T.collapse_natural f)

/-- **The inverse sectors as a functor.** -/
def inverseFunctor : DefectObj ⥤ SectorObj where
  obj := T.inverseObj
  map f := (T.exists_inverseMap f).choose
  map_id X := twistHom_unique (k' := 𝟙 (T.inverseObj X))
    ((𝟙 X : X ⟶ X).iso.bijective BiInterval.standard) (T.exists_inverseMap (𝟙 X)).choose_spec
    ⟨rfl, (T.pairFunctor.map_id X).symm, isTwistMap_id _⟩
  map_comp {X Y Z} f g := by
    obtain ⟨h₁, h₂, h₃⟩ := (T.exists_inverseMap f).choose_spec
    obtain ⟨k₁, k₂, k₃⟩ := (T.exists_inverseMap g).choose_spec
    refine twistHom_unique ((f ≫ g).iso.bijective BiInterval.standard)
      (T.exists_inverseMap (f ≫ g)).choose_spec
      ⟨?_, ?_, IsTwistMap.comp (f.iso.bijective _) (g.iso.bijective _) h₃ k₃⟩
    · exact (SectorObj.upperFunctor.map_comp _ _).trans (congr_arg₂ (fun a b => a ≫ b) h₁ k₁)
    · exact (SectorObj.lowerFunctor.map_comp _ _).trans
        ((congr_arg₂ (fun a b => a ≫ b) h₂ k₂).trans (T.pairFunctor.map_comp f g).symm)

/-- The values of the inverse functor lie over the two isomorphisms and are canonical unitaries. -/
theorem inverseFunctor_map_spec (f : X ⟶ Y) :
    SectorObj.upperFunctor.map (T.inverseFunctor.map f) = f ∧
      SectorObj.lowerFunctor.map (T.inverseFunctor.map f) = T.pairFunctor.map f ∧
        IsTwistMap (f.iso.hom BiInterval.standard) (T.inverseTwist X.defect)
          (T.inverseTwist Y.defect) (SectorHom.toCLM (T.inverseFunctor.map f)) :=
  (T.exists_inverseMap f).choose_spec

/-- The upper defect of the inverse is the defect. -/
theorem inverseFunctor_upper : T.inverseFunctor ⋙ SectorObj.upperFunctor = 𝟭 DefectObj :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X _ f =>
    (T.inverseFunctor_map_spec f).1.trans
      ((Category.id_comp f).symm.trans (congrArg (fun k => 𝟙 X ≫ k) (Category.comp_id f).symm))

/-- The lower defect of the inverse. -/
theorem inverseFunctor_lower : T.inverseFunctor ⋙ SectorObj.lowerFunctor = T.pairFunctor :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X _ f =>
    (T.inverseFunctor_map_spec f).2.1.trans
      ((Category.id_comp _).symm.trans (congrArg (fun k => 𝟙 (T.pairFunctor.obj X) ≫ k)
        (Category.comp_id _).symm))

/-- The unit: the sector above its inverse is the vacuum sector of the upper defect. -/
def unit {A B : FiniteNet} (D : Defect A B) :
    (⟨A, B, T.pair D, T.pair D, O.vertical (T.sector D) (T.inverse D)⟩ : SectorObj) ≅
      ⟨A, B, T.pair D, T.pair D, O.vacuum (T.pair D)⟩ :=
  (exists_isTwistUnit (T.collapse_bijective D) (T.isUpperTwist D) (T.isLowerTwist D)).choose

/-- It is the unit of the twisted standard space. -/
theorem isTwistUnit {A B : FiniteNet} (D : Defect A B) :
    O.IsTwistUnit (T.collapse D) (T.twist D) (T.inverseTwist D) (T.unit D) :=
  (exists_isTwistUnit (T.collapse_bijective D) (T.isUpperTwist D) (T.isLowerTwist D)).choose_spec

/-- The counit: the inverse above the sector is the vacuum sector of the defect. -/
def counit {A B : FiniteNet} (D : Defect A B) :
    (⟨A, B, D, D, O.vertical (T.inverse D) (T.sector D)⟩ : SectorObj) ≅
      ⟨A, B, D, D, O.vacuum D⟩ :=
  (exists_isTwistCounit (T.collapse_bijective D) (T.isUpperTwist D) (T.isLowerTwist D)).choose

/-- It is the counit of the twisted standard space. -/
theorem isTwistCounit {A B : FiniteNet} (D : Defect A B) :
    O.IsTwistCounit (T.collapse D) (T.twist D) (T.inverseTwist D) (T.counit D) :=
  (exists_isTwistCounit (T.collapse_bijective D) (T.isUpperTwist D)
    (T.isLowerTwist D)).choose_spec

variable {A B A' B' : FiniteNet} {D : Defect A B} {D' : Defect A' B'}
  (f : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', D'⟩)

/-- **The unit is natural.** -/
theorem unit_natural
    {k : SectorHom ⟨A, B, T.pair D, T.pair D, O.vertical (T.sector D) (T.inverse D)⟩
      ⟨A', B', T.pair D', T.pair D', O.vertical (T.sector D') (T.inverse D')⟩}
    (hku : SectorObj.upperFunctor.map k = T.pairFunctor.map f)
    (hkl : SectorObj.lowerFunctor.map k = T.pairFunctor.map f)
    (hk : O.IsVerticalValue (T.functor.map f) (T.inverseFunctor.map f) k.toCLM) :
    k ≫ (T.unit D').hom = (T.unit D).hom ≫ O.vacuumFunctor.map (T.pairFunctor.map f) := by
  obtain ⟨hu, hl, hv⟩ := (O.exists_vacuumHom (T.pairFunctor.map f)).choose_spec
  exact IsTwistUnit.natural (f := f) (κ := T.pairFunctor.map f)
    (T.collapse_bijective D) (T.collapse_bijective D') (T.isUpperTwist D) (T.isLowerTwist D)
    (T.isUpperTwist D') (T.isTwistUnit D) (T.isTwistUnit D') (T.collapse_natural f)
    (T.functor_map_spec f).2.2 (T.inverseFunctor_map_spec f).2.2
    (fun x => congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard x)
      (T.inverseFunctor_map_spec f).1)
    hk hv (hku.trans hu.symm) (hkl.trans hl.symm)

/-- **The counit is natural.** -/
theorem counit_natural
    {k : SectorHom ⟨A, B, D, D, O.vertical (T.inverse D) (T.sector D)⟩
      ⟨A', B', D', D', O.vertical (T.inverse D') (T.sector D')⟩}
    (hku : SectorObj.upperFunctor.map k = f) (hkl : SectorObj.lowerFunctor.map k = f)
    (hk : O.IsVerticalValue (T.inverseFunctor.map f) (T.functor.map f) k.toCLM) :
    k ≫ (T.counit D').hom = (T.counit D).hom ≫ O.vacuumFunctor.map f := by
  obtain ⟨hu, hl, hv⟩ := (O.exists_vacuumHom f).choose_spec
  exact IsTwistCounit.natural (f := f) (κ := T.pairFunctor.map f)
    (T.collapse_bijective D) (T.collapse_bijective D') (T.isUpperTwist D) (T.isLowerTwist D)
    (T.isLowerTwist D') (T.isTwistCounit D) (T.isTwistCounit D') (T.collapse_natural f)
    (T.functor_map_spec f).2.2 (T.inverseFunctor_map_spec f).2.2
    (fun x => congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard x)
      (T.functor_map_spec f).1)
    hk hv (hku.trans hu.symm) (hkl.trans hl.symm)

end Twisting

end Operations

end FieldTheoryResults.ConformalNets

end
