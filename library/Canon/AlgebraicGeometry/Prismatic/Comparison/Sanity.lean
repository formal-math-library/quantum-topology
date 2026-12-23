import Canon.AlgebraicGeometry.Prismatic.Comparison

open CategoryTheory Opposite Limits

universe u

variable {p : ℕ}

/-- Characterisation (Remark 2.2): the Frobenius of a prism lifts the `p`-th power map mod `p`.
Catalogue: nt-def-prismatic-structure-sheaf. -/
theorem Prism.frobenius_sub_pow_mem [Fact p.Prime] (Q : Prism.{u} p) (x : Q.carrier) :
    Q.frobenius x - x ^ p ∈ Ideal.span {(p : Q.carrier)} :=
  Ideal.mem_span_singleton'.2 ⟨Q.delta.delta x, by
    show Q.delta.delta x * p = (x ^ p + p * Q.delta.delta x) - x ^ p
    ring⟩

/-- Characterisation: maps of prisms commute with the Frobenius, `g ∘ φ_Q = φ_Q' ∘ g`.
Catalogue: nt-def-prismatic-structure-sheaf. -/
theorem Prism.frobenius_comm [Fact p.Prime] {Q Q' : Prism.{u} p} (g : Q ⟶ Q') (a : Q.carrier) :
    g.toRingHom (Q.frobenius a) = Q'.frobenius (g.toRingHom a) := by
  show g.toRingHom (a ^ p + p * Q.delta.delta a) =
      g.toRingHom a ^ p + p * Q'.delta.delta (g.toRingHom a)
  rw [map_add, map_mul, map_pow, map_natCast]
  exact congrArg (fun t => _ + _ * t) (g.map_delta' a)

namespace PrismaticSite

variable (P : Prism.{u} p) (R : Under ((Prism.reduction p).obj P))

/-- Characterisation: the Frobenius `φ` of `O_∆` lifts the `p`-th power map of `O_∆(B) = B` mod `p`.
Catalogue: nt-def-prismatic-structure-sheaf. -/
theorem frobenius_app_sub_pow_mem [Fact p.Prime] (x : (PrismaticSite P R)ᵒᵖ)
    (b : ((toPrism P R).obj x.unop.unop).carrier) :
    (show ((toPrism P R).obj x.unop.unop).carrier from ((frobenius P R).app x).right.hom b) -
        b ^ p ∈
      Ideal.span {(p : ((toPrism P R).obj x.unop.unop).carrier)} :=
  Prism.frobenius_sub_pow_mem ((toPrism P R).obj x.unop.unop) b

/-- Characterisation: the component `φ_B` of `φ` on `O_∆(B)` is bijective exactly when the prism
`(B, J)` is perfect (Bhatt–Scholze Definition 2.26).
Catalogue: nt-def-prismatic-structure-sheaf. -/
theorem frobenius_app_bijective_iff [Fact p.Prime] (x : (PrismaticSite P R)ᵒᵖ) :
    Function.Bijective ((frobenius P R).app x).right.hom ↔
      ((toPrism P R).obj x.unop.unop).IsPerfect :=
  Iff.rfl

/-- Characterisation: `A` acts on the `A`-module of an `A`-algebra `f : A → B` by `a • b = f(a) b`.
Catalogue: nt-def-prismatic-structure-sheaf. -/
theorem toModule_smul (B : Under (CommRingCat.of P.carrier)) (a : P.carrier) (b : B.right) :
    (a • (ULift.up b : (toModule P).obj B) : (toModule P).obj B) = ULift.up (B.hom.hom a * b) :=
  rfl

/-- Characterisation: `toModule` sends a map of `A`-algebras to the same map of `A`-modules.
Catalogue: nt-def-prismatic-structure-sheaf. -/
theorem toModule_map {B B' : Under (CommRingCat.of P.carrier)} (f : B ⟶ B') (b : B.right) :
    ((toModule P).map f).hom (ULift.up b : (toModule P).obj B) = ULift.up (f.right.hom b) :=
  rfl

/-- Characterisation: `O_∆(B) → O̅_∆(B)` has kernel `J`: it is the quotient `B → B/J`.
Catalogue: nt-def-sheaf-o-bar-on-the-prismatic-site. -/
theorem toReduced_ker (x : (PrismaticSite P R)ᵒᵖ) :
    RingHom.ker ((toReduced P R).app x).right.hom = ((toPrism P R).obj x.unop.unop).ideal := by
  exact Ideal.mk_ker (I := ((toPrism P R).obj x.unop.unop).ideal)

/-- Characterisation: `O_∆(B) → O̅_∆(B)` is surjective.
Catalogue: nt-def-sheaf-o-bar-on-the-prismatic-site. -/
theorem toReduced_surjective (x : (PrismaticSite P R)ᵒᵖ) :
    Function.Surjective ((toReduced P R).app x).right.hom :=
  fun b => Ideal.Quotient.mk_surjective (I := ((toPrism P R).obj x.unop.unop).ideal) b

section Sheaves

variable [HasSheafify (flatTopology P R) (ModuleCat.{u + 1} P.carrier)]

/-- Agreement: if the presheaf `O_∆` of `A`-modules is a sheaf, `structureSheaf` is `O_∆`.
Catalogue: nt-def-prismatic-structure-sheaf. -/
theorem nonempty_structureSheaf_iso
    (h : Presheaf.IsSheaf (flatTopology P R) (structurePresheaf P R ⋙ toModule P)) :
    Nonempty ((sheafToPresheaf _ _).obj (structureSheaf P R) ≅
      structurePresheaf P R ⋙ toModule P) := by
  have := isIso_toSheafify _ h
  exact ⟨(asIso (toSheafify _ (structurePresheaf P R ⋙ toModule P))).symm⟩

/-- Agreement: if the presheaf `O̅_∆ : (B, J) ↦ B/J` of `A`-modules is a sheaf,
`reducedStructureSheaf` is `O̅_∆`.
Catalogue: nt-def-sheaf-o-bar-on-the-prismatic-site. -/
theorem nonempty_reducedStructureSheaf_iso
    (h : Presheaf.IsSheaf (flatTopology P R) (reducedStructurePresheaf P R ⋙ Under.map R.hom ⋙
      Under.map (CommRingCat.ofHom (Ideal.Quotient.mk P.ideal) : CommRingCat.of P.carrier ⟶ _) ⋙
        toModule P)) :
    Nonempty ((sheafToPresheaf _ _).obj (reducedStructureSheaf P R) ≅
      reducedStructurePresheaf P R ⋙ Under.map R.hom ⋙
        Under.map (CommRingCat.ofHom (Ideal.Quotient.mk P.ideal) : CommRingCat.of P.carrier ⟶ _) ⋙
          toModule P) := by
  have := isIso_toSheafify _ h
  exact ⟨(asIso (toSheafify _ _)).symm⟩

/-- Characterisation: the sheafified quotient `O_∆ → O̅_∆` is an epimorphism of sheaves of
`A`-modules (objectwise it is `B → B/J`, surjective).
Catalogue: nt-def-sheaf-o-bar-on-the-prismatic-site. -/
theorem epi_sheafify_toReduced :
    Epi (show structureSheaf P R ⟶ reducedStructureSheaf P R from
      (presheafToSheaf _ _).map (Functor.whiskerRight (toReduced P R) (toModule P))) := by
  have h : ∀ x, Epi ((Functor.whiskerRight (toReduced P R) (toModule P)).app x) := fun x => by
    rw [ModuleCat.epi_iff_surjective]
    rintro ⟨b⟩
    obtain ⟨a, rfl⟩ := toReduced_surjective P R x b
    exact ⟨⟨a⟩, rfl⟩
  have : Epi (Functor.whiskerRight (toReduced P R) (toModule P)) := NatTrans.epi_of_epi_app _
  exact (presheafToSheaf _ _).map_epi _

variable [HasGlobalSectionsFunctor (flatTopology P R) (ModuleCat.{u + 1} P.carrier)]
  [HasInjectiveResolutions (Sheaf (flatTopology P R) (ModuleCat.{u + 1} P.carrier))]

/-- Global sections on `(X/A)_∆` are left exact (a right adjoint). -/
instance sheafΓ_preservesFiniteLimits :
    PreservesFiniteLimits (Sheaf.Γ (flatTopology P R) (ModuleCat.{u + 1} P.carrier)) :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

/-- Agreement: `H^0(RΓ_∆(X/A)) = Γ((X/A)_∆, O_∆)`.
Catalogue: nt-con-prismatic-cohomology. -/
theorem nonempty_homology_zero_prismaticCohomology :
    Nonempty ((HomotopyCategory.homologyFunctor _ _ 0).obj (prismaticCohomology P R) ≅
      (Sheaf.Γ (flatTopology P R) (ModuleCat.{u + 1} P.carrier)).obj (structureSheaf P R)) :=
  ⟨(Functor.rightDerivedZeroIsoSelf _).app _⟩

/-- Agreement: if the presheaf `O_∆` is a sheaf, `H^0(RΓ_∆(X/A))` is its module of global sections.
Catalogue: nt-con-prismatic-cohomology. -/
theorem nonempty_homology_zero_prismaticCohomology_of_isSheaf
    (h : Presheaf.IsSheaf (flatTopology P R) (structurePresheaf P R ⋙ toModule P)) :
    Nonempty ((HomotopyCategory.homologyFunctor _ _ 0).obj (prismaticCohomology P R) ≅
      (Sheaf.Γ (flatTopology P R) (ModuleCat.{u + 1} P.carrier)).obj ⟨_, h⟩) := by
  have := isIso_toSheafify _ h
  exact ⟨(Functor.rightDerivedZeroIsoSelf _).app _ ≪≫ (Sheaf.Γ _ _).mapIso
    ((fullyFaithfulSheafToPresheaf _ _).preimageIso (asIso (toSheafify _ _)).symm)⟩

/-- Agreement: on `H^0`, the Frobenius of `RΓ_∆(X/A)` is `Γ(φ) : Γ(O_∆) → Γ(φ_{A*} O_∆)`.
Catalogue: nt-con-prismatic-cohomology. -/
theorem homology_zero_prismaticCohomologyFrobenius [Fact p.Prime] :
    (HomotopyCategory.homologyFunctor _ _ 0).map (prismaticCohomologyFrobenius P R) ≫
        (Functor.rightDerivedZeroIsoSelf
          (Sheaf.Γ (flatTopology P R) (ModuleCat.{u + 1} P.carrier))).hom.app _ =
      (Functor.rightDerivedZeroIsoSelf
          (Sheaf.Γ (flatTopology P R) (ModuleCat.{u + 1} P.carrier))).hom.app _ ≫
        (Sheaf.Γ _ _).map ((presheafToSheaf _ _).map
          (Functor.whiskerRight (frobenius P R) (toModule P))) :=
  (Functor.rightDerivedZeroIsoSelf _).hom.naturality _

/-- Agreement: if the presheaves `O_∆` and `φ_{A*} O_∆` are sheaves, then on `H^0` the Frobenius of
`RΓ_∆(X/A)` is `Γ` of the Frobenius lift `φ` itself, with components `φ_B : B → B`.
Catalogue: nt-con-prismatic-cohomology. -/
theorem homology_zero_prismaticCohomologyFrobenius_of_isSheaf [Fact p.Prime]
    (h : Presheaf.IsSheaf (flatTopology P R) (structurePresheaf P R ⋙ toModule P))
    (h' : Presheaf.IsSheaf (flatTopology P R)
      (structurePresheaf P R ⋙ Under.map (CommRingCat.ofHom P.frobenius) ⋙ toModule P)) :
    (HomotopyCategory.homologyFunctor _ _ 0).map (prismaticCohomologyFrobenius P R) ≫
        (Functor.rightDerivedZeroIsoSelf
          (Sheaf.Γ (flatTopology P R) (ModuleCat.{u + 1} P.carrier))).hom.app _ ≫
        (Sheaf.Γ _ _).map (sheafificationIso ⟨_, h'⟩).inv =
      (Functor.rightDerivedZeroIsoSelf
          (Sheaf.Γ (flatTopology P R) (ModuleCat.{u + 1} P.carrier))).hom.app _ ≫
        (Sheaf.Γ _ _).map (sheafificationIso ⟨_, h⟩).inv ≫
        (Sheaf.Γ _ _).map ((fullyFaithfulSheafToPresheaf _ _).preimage
          (Functor.whiskerRight (frobenius P R) (toModule P)) :
            (⟨_, h⟩ : Sheaf (flatTopology P R) _) ⟶ ⟨_, h'⟩) := by
  have key : (presheafToSheaf _ _).map (Functor.whiskerRight (frobenius P R) (toModule P)) ≫
      (sheafificationIso ⟨_, h'⟩).inv =
      (sheafificationIso ⟨_, h⟩).inv ≫ ((fullyFaithfulSheafToPresheaf _ _).preimage
        (Functor.whiskerRight (frobenius P R) (toModule P)) :
          (⟨_, h⟩ : Sheaf (flatTopology P R) _) ⟶ ⟨_, h'⟩) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    apply (sheafToPresheaf _ _).map_injective
    simp [sheafificationIso, toSheafify_naturality]
  rw [← Functor.map_comp, ← key, Functor.map_comp]
  exact (Functor.rightDerivedZeroIsoSelf _).hom.naturality_assoc _ _

end Sheaves

end PrismaticSite
