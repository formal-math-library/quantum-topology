import Canon.AlgebraicGeometry.EtaleCohomology.ConstantSheaf

universe u u' v' v₁ u₁ w

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

set_option backward.isDefEq.respectTransparency.types false

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}

/-- Every sheaf of abelian groups is a sheaf of `ℤ/0ℤ = ℤ`-modules. Checks
`nt-not-sheaf-of-z-nz-modules`. -/
theorem isTorsionBy_zero (F : Sheaf J AddCommGrpCat.{w}) : IsTorsionBy 0 F :=
  zero_nsmul _

/-- A sheaf of `ℤ/1ℤ`-modules is the zero sheaf, and conversely. Checks
`nt-not-sheaf-of-z-nz-modules`. -/
theorem isTorsionBy_one_iff (F : Sheaf J AddCommGrpCat.{w}) : IsTorsionBy 1 F ↔ IsZero F := by
  rw [IsTorsionBy, one_smul, IsZero.iff_id_eq_zero]

/-- `nF = 0` holds exactly when `n s = 0` for every section `s ∈ F(U)` over every `U`. Checks
`nt-not-sheaf-of-z-nz-modules`. -/
theorem isTorsionBy_iff_forall_nsmul_eq_zero (n : ℕ) (F : Sheaf J AddCommGrpCat.{w}) :
    IsTorsionBy n F ↔ ∀ (U : Cᵒᵖ) (s : F.obj.obj U), n • s = 0 := by
  have key : ∀ (f : F ⟶ F) (U : Cᵒᵖ) (s : F.obj.obj U),
      ((sheafToPresheaf J _).map f).app U s = f.hom.app U s := fun _ _ _ => rfl
  constructor
  · intro h U s
    have := congr_arg (fun f : F ⟶ F => ((sheafToPresheaf J _).map f).app U s) h
    beta_reduce at this
    rw [Functor.map_nsmul, Functor.map_id, Functor.map_zero] at this
    simpa using this
  · intro h
    refine Sheaf.hom_ext (NatTrans.ext (funext fun U => AddCommGrpCat.ext fun s => ?_))
    rw [← key, ← key, Functor.map_nsmul, Functor.map_id, Functor.map_zero]
    simpa using h U s

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

/-- Over every étale `U → X`, the presheaf represented by `X` itself (the terminal `X`-scheme) has
exactly one section: `Hom_X(U, X)` is a point. Checks
`nt-con-representable-presheaf-yoneda-presheaf-of-an-x-scheme`. -/
theorem etaleRepresentedPresheaf_self_unique (X : Scheme.{u}) (U : X.Etale) :
    Nonempty (Unique ((X.etaleRepresentedPresheaf (Over.mk (𝟙 X))).obj (op U))) :=
  ⟨{ default := show (Etale.forget X).obj U ⟶ Over.mk (𝟙 X) from Over.mkIdTerminal.from _
     uniq := fun f => Over.mkIdTerminal.hom_ext
       (show (Etale.forget X).obj U ⟶ Over.mk (𝟙 X) from f) _ }⟩

/-- An `X`-scheme with no points has no sections over a nonempty étale `U → X`. Checks
`nt-con-representable-presheaf-yoneda-presheaf-of-an-x-scheme`. -/
theorem isEmpty_etaleRepresentedPresheaf_obj {X : Scheme.{u}} (Z : Over X) [IsEmpty Z.left]
    (U : X.Etale) [Nonempty U.left] : IsEmpty ((X.etaleRepresentedPresheaf Z).obj (op U)) :=
  ⟨fun f => IsEmpty.false
    ((show (Etale.forget X).obj U ⟶ Z from f).left (Classical.arbitrary U.left))⟩

/-- The presheaf of groups represented by a group scheme has the represented presheaf of sets as
underlying presheaf. Checks `nt-con-representable-presheaf-yoneda-presheaf-of-an-x-scheme`. -/
theorem etaleRepresentedGroupPresheaf_comp_forget {X : Scheme.{u}} (G : Over X) [GrpObj G] :
    X.etaleRepresentedGroupPresheaf G ⋙ CategoryTheory.forget GrpCat =
      X.etaleRepresentedPresheaf G :=
  rfl

/-- The product of two sections `f, g : U → G` of the presheaf of groups represented by a group
scheme `G` is `U → G ×_X G → G`, through the multiplication of `G`. Checks
`nt-con-representable-presheaf-yoneda-presheaf-of-an-x-scheme`. -/
theorem etaleRepresentedGroupPresheaf_mul {X : Scheme.{u}} (G : Over X) [GrpObj G] (U : X.Etale)
    (f g : (X.etaleRepresentedGroupPresheaf G).obj (op U)) :
    (show (Etale.forget X).obj U ⟶ G from f * g) =
      lift (show (Etale.forget X).obj U ⟶ G from f)
        (show (Etale.forget X).obj U ⟶ G from g) ≫ μ :=
  rfl

/-- A constant sheaf on `X_et` is locally constant (by the covering `{X → X}`). Checks
`nt-def-locally-constant-tale-sheaf`. -/
theorem isLocallyConstantEtale_constantSheaf (X : Scheme.{u}) {A : Type u'} [Category.{v'} A]
    [∀ Y : Scheme.{u}, HasWeakSheafify (smallEtaleTopology Y) A] (M : A) :
    IsLocallyConstantEtale ((constantSheaf (smallEtaleTopology X) A).obj M) :=
  ⟨.singleton (𝟙 (Etale.mk (𝟙 X))) (Precoverage.mem_coverings_of_isIso _), fun _ => ⟨M, ⟨
    Functor.isoWhiskerRight (NatIso.op (MorphismProperty.Over.mapId
      (P := @AlgebraicGeometry.Etale) (Q := ⊤) X)).symm _ ≪≫ Functor.leftUnitor _⟩⟩⟩

/-- On the empty scheme every sheaf is locally constant (by the empty covering). Checks
`nt-def-locally-constant-tale-sheaf`. -/
theorem isLocallyConstantEtale_of_isEmpty (X : Scheme.{u}) [IsEmpty X] {A : Type u'}
    [Category.{v'} A] [∀ Y : Scheme.{u}, HasWeakSheafify (smallEtaleTopology Y) A]
    (F : Sheaf (smallEtaleTopology X) A) : IsLocallyConstantEtale F :=
  ⟨{ I₀ := PEmpty
     X := PEmpty.elim
     f := fun i => i.elim
     mem₀ := (ofArrows_mem_smallEtaleTopology_iff (Z := PEmpty.elim)
        (W := Etale.mk (𝟙 X)) fun i => i.elim).2
        (Set.eq_univ_of_forall fun x => isEmptyElim (α := X) x) },
    fun i => i.elim⟩

/-- The stalk at a geometric point `x̄` of the constant sheaf on `M` is `M`, naturally
in `M` (the colimit of a constant diagram over the cofiltered category of étale neighbourhoods). -/
noncomputable def constantSheafStalkIso {X : Scheme.{u}} (x : X.GeometricPoint) :
    constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u} ⋙
      (pointSmallEtale x.hom).sheafFiber ≅ 𝟭 AddCommGrpCat.{u} :=
  haveI : IsConnected (pointSmallEtale x.hom).fiber.Elementsᵒᵖ := IsFiltered.isConnected _
  Functor.isoWhiskerLeft (Functor.const _)
      ((pointSmallEtale x.hom).presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}) ≪≫
    (Functor.associator (Functor.const _)
      ((Functor.whiskeringLeft _ _ _).obj (CategoryOfElements.π (pointSmallEtale x.hom).fiber).op)
      colim).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.constCompWhiskeringLeftIso _ (CategoryOfElements.π (pointSmallEtale x.hom).fiber).op)
      colim ≪≫
    asIso (colimConstAdj (J := (pointSmallEtale x.hom).fiber.Elementsᵒᵖ)
      (C := AddCommGrpCat.{u})).counit

/-- On every scheme (in particular on `Spec k`), the constant sheaf on a
finite abelian group `M` with `nM = 0` is finite locally constant for `n`. Checks
`nt-def-finite-locally-constant-sheaf`. -/
theorem isFiniteLocallyConstantEtale_constantSheaf (X : Scheme.{u}) (n : ℕ)
    (M : AddCommGrpCat.{u}) [Finite M] (hM : n • 𝟙 M = 0) :
    IsFiniteLocallyConstantEtale n ((constantSheaf (smallEtaleTopology X) _).obj M) := by
  refine ⟨isLocallyConstantEtale_constantSheaf X M, ?_, fun x => ?_⟩
  · change n • 𝟙 _ = 0
    rw [← (constantSheaf _ _).map_id, ← CategoryTheory.Functor.map_nsmul, hM,
      CategoryTheory.Functor.map_zero]
  · exact Finite.of_equiv M
      ((constantSheafStalkIso x).app M).addCommGroupIsoToAddEquiv.toEquiv.symm

/-- On a scheme with a geometric point, the constant sheaf `ℤ` is not finite locally constant
(its stalk is infinite), even for `n = 0`. Checks `nt-def-finite-locally-constant-sheaf`. -/
theorem not_isFiniteLocallyConstantEtale_constantSheaf_int {X : Scheme.{u}}
    (x : X.GeometricPoint) : ¬ IsFiniteLocallyConstantEtale 0
      ((constantSheaf (smallEtaleTopology X) _).obj (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  intro h
  have : Finite (ULift.{u} ℤ) := @Finite.of_equiv _ _ (h.2.2 x)
    ((constantSheafStalkIso x).app
      (AddCommGrpCat.of (ULift.{u} ℤ))).addCommGroupIsoToAddEquiv.toEquiv
  exact not_finite (ULift.{u} ℤ)

/-- If the constant sheaf on `M` is killed by `n` on a scheme with a geometric point, then
`nM = 0` (read on the stalk). -/
theorem nsmul_id_eq_zero_of_isTorsionBy_constantSheaf {X : Scheme.{u}} (x : X.GeometricPoint)
    (n : ℕ) (M : AddCommGrpCat.{u})
    (h : Sheaf.IsTorsionBy n ((constantSheaf (smallEtaleTopology X) _).obj M)) :
    n • 𝟙 M = 0 := by
  have h2 : (constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).map (n • 𝟙 M) =
      (constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).map 0 := by
    rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_zero]
    exact h
  have key : ∀ f : M ⟶ M, f = (constantSheafStalkIso x).inv.app M ≫
      (pointSmallEtale x.hom).sheafFiber.map
        ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).map f) ≫
      (constantSheafStalkIso x).hom.app M :=
    fun f => (NatIso.naturality_2 (constantSheafStalkIso x).symm f).symm
  rw [key (n • 𝟙 M), key 0, h2]

/-- On a scheme with a geometric point, the constant sheaf `ℤ/3ℤ` (finite stalks) is not finite
locally constant for `n = 2`: it is not killed by `2`. Checks
`nt-def-finite-locally-constant-sheaf`. -/
theorem not_isFiniteLocallyConstantEtale_two_constantSheaf_zmod_three {X : Scheme.{u}}
    (x : X.GeometricPoint) : ¬ IsFiniteLocallyConstantEtale 2
      ((constantSheaf (smallEtaleTopology X) _).obj (AddCommGrpCat.of (ULift.{u} (ZMod 3)))) := by
  intro h
  have h3 := nsmul_id_eq_zero_of_isTorsionBy_constantSheaf x 2 _ h.2.1
  have := congr_arg
    (fun f => (ConcreteCategory.hom f (ULift.up.{u} (1 : ZMod 3))).down) h3
  have h4 : (2 • (1 : ZMod 3)) ≠ 0 := by decide
  apply h4
  simpa using this

end AlgebraicGeometry.Scheme
