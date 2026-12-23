import Canon.Lemmas.Algebra.Homology.ClassOfCocycle
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamHomStalk
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsIso
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkColimits

/-!
# The top cohomology of the homomorphisms out of a presented bimodule is a tensor product

Let a bimodule `T` over `X` be presented near every point by `d` commuting sections that are
regular on the right, and let `I` be a functorial injective resolution. The functor
`M ↦ H^d Hom(T, I M)` is on stalks the quotient by the images of the sections, a cokernel of
natural endomorphisms of the stalk. So it is additive, preserves small colimits and is local on
stalks, and by the theorem of Eilenberg and Watts it is the tensor product with a bimodule: the
identification of the transfer bimodules in the six operations.

## Main definitions

* `SheafRightQuotient.topFunctor`: the functor `M ↦ H^d Hom(T, I M)`.
* `SheafRightQuotient.topFunctorIso`: it is the tensor product with its bimodule.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

/-- Let the functor `Θ` be the cohomology `H^q G I M`. Where an exact functor `F` takes the
complexes `G I M` to complexes isomorphic to `L M`, natural maps `v` onto the cohomology of the
`L M` are maps onto `F Θ M`, which on cocycles are the classes. -/
theorem exists_homology_cover {A B : Type*} [Category* A] [Preadditive A] [Category* B]
    [Preadditive B] [CategoryWithHomology B] (I : A ⥤ CochainComplex A ℤ) (G : A ⥤ B) [G.Additive]
    (q : ℤ) {Θ : A ⥤ B}
    (hΘ : I ⋙ G.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor B _ q = Θ) :
    ∃ π : ∀ M, ((G.mapHomologicalComplex _).obj (I.obj M)).cycles q ⟶ Θ.obj M,
      ∀ (S : A ⥤ AddCommGrpCat.{u}) (F : B ⥤ AddCommGrpCat.{u}) [F.Additive] [F.PreservesHomology]
        {L : A → CochainComplex AddCommGrpCat.{u} ℤ}
        (θ : ∀ M, (F.mapHomologicalComplex _).obj
          ((G.mapHomologicalComplex _).obj (I.obj M)) ≅ L M)
        {l : ∀ ⦃M N⦄, (M ⟶ N) → (L M ⟶ L N)}
        (_ : ∀ ⦃M N⦄ (g : M ⟶ N), (F.mapHomologicalComplex _).map
          ((G.mapHomologicalComplex _).map (I.map g)) ≫ (θ N).hom = (θ M).hom ≫ l g)
        {v : ∀ M, S.obj M ⟶ (L M).homology q}
        (_ : ∀ ⦃M N⦄ (g : M ⟶ N),
          S.map g ≫ v N = v M ≫ HomologicalComplex.homologyMap (l g) q)
        (_ : ∀ M, Function.Surjective (v M)),
        ∃ p : ∀ M, S.obj M ⟶ F.obj (Θ.obj M),
          (∀ M, Function.Surjective (p M)) ∧ (∀ M, (p M).hom.ker = (v M).hom.ker) ∧
          (∀ ⦃M N⦄ (g : M ⟶ N), S.map g ≫ p N = p M ≫ F.map (Θ.map g)) ∧
          ∀ M t w, CochainComplex.IsClassOf (L M) q ((θ M).hom.f q (F.map
              (((G.mapHomologicalComplex _).obj (I.obj M)).iCycles q) w)) (v M t) →
            F.map (π M) w = p M t := by
  subst hΘ
  refine ⟨fun M ↦ ((G.mapHomologicalComplex _).obj (I.obj M)).homologyπ q,
    fun S F _ _ L θ l hθ v hv hs ↦ ?_⟩
  let e := fun M ↦ mapHomologyIsoOfIso F (θ M) q
  have he : ∀ M, Function.Bijective (e M).inv := fun M ↦ ConcreteCategory.bijective_of_isIso _
  refine ⟨fun M ↦ v M ≫ (e M).inv, fun M ↦ (he M).2.comp (hs M), fun M ↦ AddSubgroup.ext fun t ↦
    map_eq_zero_iff (e M).inv.hom (he M).1, fun M N g ↦ ?_, fun M t w h ↦ ?_⟩
  · have h := map_homologyMap_comp_mapHomologyIsoOfIso F
      ((G.mapHomologicalComplex _).map (I.map g)) (θ M) (θ N) (l g) (hθ g) q
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (e N).inv) (hv g)).trans
      ((Category.assoc _ _ _).trans ((congrArg (v M ≫ ·) h.symm).trans
        (Category.assoc _ _ _).symm)))
  · refine (ConcreteCategory.bijective_of_isIso (e M).hom).1 (Eq.trans ?_
      (Iso.inv_hom_id_apply (e M) (v M t)).symm)
    exact ((CochainComplex.isClassOf_mapHomologyIso_inv F _ q w).map (θ M).hom).unique h

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) R.obj R'.obj)
  (I : SheafOfModules.{u} R ⥤ CochainComplex (SheafOfModules.{u} R) ℤ) (d : ℕ)

/-- `M ↦ H^d Hom(T, I M)`. -/
def topFunctor : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R' :=
  I ⋙ T.sheafHom.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ (d : ℤ)

variable {T I d} (η : HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0 ⟶ I)
  [∀ M, QuasiIso (η.app M)] (hI : ∀ M q, Injective ((I.obj M).X q))
  (h : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → R.obj.obj (op U)),
    IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧ IsLocallyRightRegular R a)

include hI in
/-- Where `T` is presented, the stalk of `M` maps onto that of `H^d Hom(T, I M)`, with kernel the
images of the sections, naturally; cocycles with the class of a germ go to the image of the germ. -/
theorem exists_topStalkMap : ∃ π : ∀ M,
    ((T.sheafHom.mapHomologicalComplex _).obj (I.obj M)).cycles (d : ℤ) ⟶ (topFunctor T I d).obj M,
    ∀ {x : X} {U : Opens X} (hx : x ∈ U) {e : T.carrier.obj (op U)}
      {a : Fin d → R.obj.obj (op U)} (hT : IsPresentedBy T e a)
      (hc : ∀ i i', Commute (a i) (a i')) (hreg : IsLocallyRightRegular R a),
      ∃ p : ∀ M, (stalkAb R x).obj M ⟶ (stalkAb R' x).obj ((topFunctor T I d).obj M),
        (∀ M, Function.Surjective (p M)) ∧
        (∀ M, (p M).hom.ker = ⨆ l : {l : Fin d // l.1 < d}, (stalkSMul R a hx M l).range) ∧
        (∀ ⦃M N⦄ (g : M ⟶ N), (stalkAb R x).map g ≫ p N =
          p M ≫ (stalkAb R' x).map ((topFunctor T I d).map g)) ∧
        ∀ M t w, CochainComplex.IsClassOf (killedComplex R a hx (I.obj M) d) d
            ((hT.homStalkComplexIso hx (I.obj M)).hom.f d ((stalkAb R' x).map
              (((T.sheafHom.mapHomologicalComplex _).obj (I.obj M)).iCycles (d : ℤ)) w))
            (stalkTopMap R a hc hreg hx (I.obj M) (η.app M) (hI M) t) →
          (stalkAb R' x).map (π M) w = p M t := by
  obtain ⟨π, hπ⟩ := exists_homology_cover.{u} I T.sheafHom (d : ℤ) (Θ := topFunctor T I d) rfl
  refine ⟨π, fun {x U} hx {e a} hT hc hreg ↦ ?_⟩
  obtain ⟨p, hp, hker, hnat, hcls⟩ := hπ (stalkAb R x) (stalkAb R' x)
    (fun M ↦ hT.homStalkComplexIso hx (I.obj M))
    (fun M N g ↦ hT.homStalkComplexIso_natural hx (I.obj M) (I.map g))
    (v := fun M ↦ stalkTopMap R a hc hreg hx (I.obj M) (η.app M) (hI M))
    (fun M N g ↦ stalkTopMap_natural R hx hc hreg (I.map g) (η.app M) (η.app N) g
      (η.naturality g).symm (hI M) (hI N))
    fun M ↦ stalkTopMap_surjective R a hc hreg hx (I.obj M) (η.app M) (hI M)
  exact ⟨p, hp, fun M ↦ (hker M).trans
    (ker_stalkTopMap R a hc hreg hx (I.obj M) (η.app M) (hI M)), hnat, hcls⟩

include η hI h in
/-- On stalks `topFunctor` is the cokernel of natural endomorphisms of the stalk. -/
theorem exists_topFunctor_cokernel (x : X) :
    ∃ (p : stalkAb R x ⟶ topFunctor T I d ⋙ stalkAb R' x)
      (σ : {l : Fin d // l.1 < d} → (stalkAb R x ⟶ stalkAb R x)),
      (∀ M, Function.Surjective (p.app M)) ∧
        ∀ M, (p.app M).hom.ker = ⨆ l, ((σ l).app M).hom.range := by
  obtain ⟨U, hx, e, a, hT, hc, hreg⟩ := h x
  obtain ⟨_, hπ⟩ := exists_topStalkMap (T := T) (d := d) η hI
  obtain ⟨p, hp, hker, hnat, -⟩ := hπ hx hT hc hreg
  exact ⟨{ app := p, naturality := hnat }, fun l ↦ stalkSMulNat R a hx l, hp, hker⟩

include η hI h in
/-- `topFunctor` is additive. -/
theorem topFunctor_additive : (topFunctor T I d).Additive where
  map_add {M N g g'} := hom_ext_stalkAb fun x ↦ by
    obtain ⟨p, -, hp, -⟩ := exists_topFunctor_cokernel η hI h x
    have : Epi (p.app M) := (AddCommGrpCat.epi_iff_surjective _).2 (hp M)
    rw [Functor.map_add (F := stalkAb R' x), ← cancel_epi (p.app M), Preadditive.comp_add]
    refine (p.naturality (g + g')).symm.trans ?_
    rw [Functor.map_add, Preadditive.add_comp]
    exact congrArg₂ (· + ·) (p.naturality g) (p.naturality g')

include η hI h in
/-- `topFunctor` is local on stalks. -/
theorem isStalkLocalAlong_topFunctor : IsStalkLocalAlong (𝟙 X) (topFunctor T I d) :=
  fun M N φ x hφ ↦ by
    obtain ⟨p, σ, hp, hker⟩ := exists_topFunctor_cokernel η hI h x
    have : IsIso ((stalkAb R x).map φ) := (ConcreteCategory.isIso_iff_bijective _).2 hφ
    exact (ConcreteCategory.isIso_iff_bijective _).1 (isIso_map_of_cokernel p σ hp hker φ)

include η hI h in
/-- `topFunctor` preserves small colimits. -/
theorem topFunctor_preservesColimitsOfSize :
    PreservesColimitsOfSize.{u, u} (topFunctor T I d) :=
  ⟨⟨preservesColimit_of_stalkAb _ fun x ↦ by
    obtain ⟨p, σ, hp, hker⟩ := exists_topFunctor_cokernel η hI h x
    have := preservesColimitsOfSize_stalkAb (R := R) x
    exact preservesColimit_of_cokernel p σ hp hker⟩⟩

/-- The bimodule `H^d Hom(T, I R)`. -/
def topBimodule : RelativeBimodule (𝟙 X) R'.obj R.obj :=
  have := topFunctor_additive η hI h
  (isStalkLocalAlong_topFunctor η hI h).isLocalAlong.bimodule

/-- `H^d Hom(T, I M)` is the tensor product of `H^d Hom(T, I R)` with `M`, naturally. -/
def topFunctorIso :
    SheafOfModules.forget R ⋙ (topBimodule η hI h).sheafTensor ≅ topFunctor T I d :=
  have := topFunctor_additive η hI h
  have := topFunctor_preservesColimitsOfSize η hI h
  have : PreservesColimitsOfShape WalkingParallelPair (topFunctor T I d) :=
    have := preservesSmallestColimits_of_preservesColimits (topFunctor T I d)
    inferInstance
  have := (isStalkLocalAlong_topFunctor η hI h).isIso_comparison fun _ ↦ inferInstance
  @asIso _ _ _ _ (isStalkLocalAlong_topFunctor η hI h).comparison this

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
