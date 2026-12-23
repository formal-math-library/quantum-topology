import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Canon.AlgebraicGeometry.Sites.EtaleCohomology
import Canon.Topology.Sheaves.Classical.Cohomology
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.KrullDimension

universe u

open CategoryTheory Limits Opposite

open scoped TensorProduct

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- *Étale cohomology* `H^r(X_et, -)`: the `r`th right derived functor of the global-sections
functor `F ↦ F(X) = Γ(X, F)` from sheaves of abelian groups on `X_et` to abelian groups. For `F`
with injective resolution `0 → F → I⁰ → I¹ → ⋯`, `H^r(X_et, F)` is the `r`th cohomology group of
`I⁰(X) → I¹(X) → ⋯`.
Original citation: Milne, Lectures on Étale Cohomology, p. 12.
See more: Stacks Project, Tag 03NT; Ducros, Étale cohomology of schemes and analytic spaces,
arXiv:1101.0683; Anschütz, Lecture notes on étale cohomology, Definition 5.2.
Original citation: Milne, Lectures on Étale Cohomology, §9.
See more: Stacks Project, Tag 03NT; Ducros, Étale cohomology of schemes and analytic spaces,
arXiv:1101.0683; Anschütz, Lecture notes on étale cohomology, Definition 5.2.
Catalogue: nt-con-tale-cohomology, nt-con-sheaf-cohomology-as-a-derived-functor. -/
noncomputable def etaleCohomology (r : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
    (CategoryTheory.evaluation _ AddCommGrpCat.{u}).obj (op (Etale.mk (𝟙 X)))).rightDerived r

end AlgebraicGeometry.Scheme

namespace CategoryTheory

/-- Taking injective resolutions, `C ⥤ K(C)`, is an additive functor: a descent of `f + g` is
homotopic to the sum of descents of `f` and `g`.
See more: Stacks Project, Tags 013P, 013S, 014W and 05QY, the comparison theorem for injective
resolutions (general homological algebra, not stated in Milne); Sharifi, Abstract Algebra.
Catalogue: nt-not-standing-notational-convention-for-h-r-x-and-h-r-x-et. -/
instance injectiveResolutions_additive {C : Type*} [Category C] [Abelian C]
    [HasInjectiveResolutions C] : (injectiveResolutions C).Additive where
  map_add {X Y f g} :=
    (HomotopyCategory.eq_of_homotopy _ _ (InjectiveResolution.descHomotopy (f + g) _
      (InjectiveResolution.desc f _ _ + InjectiveResolution.desc g _ _)
      (by simp only [InjectiveResolution.desc_commutes])
      (by simp only [Preadditive.comp_add, InjectiveResolution.desc_commutes, Functor.map_add,
        Preadditive.add_comp]))).trans
      (Functor.map_add (HomotopyCategory.quotient _ _))

/-- The right derived functors `RⁿF` of an additive functor `F` are additive.
See more: Stacks Project, Tags 05TE and 010Q, right derived functors (general homological algebra, not
stated in Milne); Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868.
Catalogue: nt-not-standing-notational-convention-for-h-r-x-and-h-r-x-et. -/
instance Functor.rightDerived_additive {C D : Type*} [Category C] [Abelian C]
    [HasInjectiveResolutions C] [Category D] [Abelian D] (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (F.rightDerived n).Additive :=
  inferInstanceAs ((injectiveResolutions C ⋙ F.mapHomotopyCategory _) ⋙
    HomotopyCategory.homologyFunctor D _ n).Additive

end CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- `H^r(X_et, -)` is an additive functor.
Original citation: Milne, Lectures on Étale Cohomology, p. 12.
See more: Stacks Project, Tag 03NT; Ducros, Étale cohomology of schemes and analytic spaces,
arXiv:1101.0683; Anschütz, Lecture notes on étale cohomology, Definition 5.2.
Catalogue: nt-con-tale-cohomology. -/
instance (r : ℕ) : (X.etaleCohomology r).Additive := by
  unfold etaleCohomology; infer_instance

/-- The inverse system `n ↦ H^r(X_et, ℤ/ℓ^nℤ)` of étale cohomology groups of the constant sheaves
`ℤ/ℓ^nℤ`, with the maps induced by the reductions `ℤ/ℓ^{n+1}ℤ → ℤ/ℓ^nℤ`.
Original citation: Milne, Lectures on Étale Cohomology, p. 126.
See more: Stacks Project, Tag 03N9, where this inverse system is used.
Catalogue: nt-not-standing-notational-convention-for-h-r-x-and-h-r-x-et. -/
noncomputable def etaleCohomologyZModPow (ℓ r : ℕ) : ℕᵒᵖ ⥤ AddCommGrpCat.{u} :=
  Functor.ofOpSequence (X := fun n => AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ n)))) (fun n =>
    AddCommGrpCat.ofHom <| (AddEquiv.ulift.symm : ZMod (ℓ ^ n) ≃+ _).toAddMonoidHom.comp <|
      (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))).toAddMonoidHom.comp
        AddEquiv.ulift.toAddMonoidHom) ⋙
    constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙ X.etaleCohomology r

/-- The `ℤ_ℓ`-module structure on `H^r(X_et, ℤ/ℓ^nℤ)`, through `ℤ_ℓ → ℤ/ℓ^{n+1}ℤ`: `ℓ^{n+1}`
kills `H^r(X_et, ℤ/ℓ^nℤ)` (already `ℓ^n` does), because `H^r(X_et, -)` is additive and `ℓ^{n+1}`
kills the coefficients.
Original citation: Milne, Lectures on Étale Cohomology, p. 126.
See more: Stacks Project, Tag 03N9, where the system `H^r(X_et, ℤ/ℓ^nℤ)` is used.
Catalogue: nt-not-standing-notational-convention-for-h-r-x-and-h-r-x-et. -/
noncomputable abbrev etaleCohomologyZModPowObjModule (ℓ r : ℕ) [Fact ℓ.Prime] (n : ℕᵒᵖ) :
    Module ℤ_[ℓ] ((X.etaleCohomologyZModPow ℓ r).obj n) :=
  have hk : ∀ x : (X.etaleCohomologyZModPow ℓ r).obj n, ℓ ^ (n.unop + 1) • x = 0 := by
    intro x
    have key : ∀ (A : AddCommGrpCat.{u}) (k : ℕ), (∀ a : A, k • a = 0) →
        ∀ x : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙ X.etaleCohomology r).obj A,
          k • x = 0 := by
      intro A k hA x
      have h0 : k • 𝟙 A = 0 := by ext a; exact hA a
      have := congrArg (fun f => ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
        X.etaleCohomology r).map f).hom x) h0
      simpa only [Functor.comp_obj, Functor.comp_map, Functor.map_smul,
        CategoryTheory.Functor.map_id, AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id,
        AddMonoidHom.smul_apply, AddMonoidHom.id_apply, Functor.map_zero, AddCommGrpCat.hom_zero,
        AddMonoidHom.zero_apply] using this
    refine key _ _ (fun a => ?_) x
    obtain ⟨a⟩ := a
    apply ULift.ext
    change ℓ ^ (n.unop + 1) • a = 0
    rw [nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow,
      (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow ℓ (by omega)), zero_mul]
  letI := AddCommGroup.zmodModule hk
  Module.compHom _ (PadicInt.toZModPow (p := ℓ) (n.unop + 1))

attribute [local instance] etaleCohomologyZModPowObjModule

/-- The inverse system `n ↦ H^r(X_et, ℤ/ℓ^nℤ)` as a system of `ℤ_ℓ`-modules (`ℓ` prime). The
transition maps are `ℤ_ℓ`-linear because `c ∈ ℤ_ℓ` acts on `H^r(X_et, ℤ/ℓ^nℤ)` as any integer
congruent to it modulo `ℓ^{n+1}`.
Original citation: Milne, Lectures on Étale Cohomology, p. 126.
See more: Stacks Project, Tag 03N9, where this inverse system is used.
Catalogue: nt-not-standing-notational-convention-for-h-r-x-and-h-r-x-et. -/
noncomputable def etaleCohomologyZModPowModule (ℓ r : ℕ) [Fact ℓ.Prime] :
    ℕᵒᵖ ⥤ ModuleCat.{u} ℤ_[ℓ] :=
  have hk : ∀ (n : ℕᵒᵖ) (x : (X.etaleCohomologyZModPow ℓ r).obj n), ℓ ^ (n.unop + 1) • x = 0 := by
    intro n x
    have key : ∀ (A : AddCommGrpCat.{u}) (k : ℕ), (∀ a : A, k • a = 0) →
        ∀ x : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙ X.etaleCohomology r).obj A,
          k • x = 0 := by
      intro A k hA x
      have h0 : k • 𝟙 A = 0 := by ext a; exact hA a
      have := congrArg (fun f => ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
        X.etaleCohomology r).map f).hom x) h0
      simpa only [Functor.comp_obj, Functor.comp_map, Functor.map_smul,
        CategoryTheory.Functor.map_id, AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id,
        AddMonoidHom.smul_apply, AddMonoidHom.id_apply, Functor.map_zero, AddCommGrpCat.hom_zero,
        AddMonoidHom.zero_apply] using this
    refine key _ _ (fun a => ?_) x
    obtain ⟨a⟩ := a
    apply ULift.ext
    change ℓ ^ (n.unop + 1) • a = 0
    rw [nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow,
      (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow ℓ (by omega)), zero_mul]
  have hc : ∀ (n : ℕᵒᵖ) (c : ℤ_[ℓ]) (y : (X.etaleCohomologyZModPow ℓ r).obj n),
      c • y = (PadicInt.toZModPow (p := ℓ) (n.unop + 1) c).val • y := by
    intro n c y
    let _ := AddCommGroup.zmodModule (hk n)
    change (PadicInt.toZModPow (n.unop + 1) c) • y = _
    conv_lhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (n.unop + 1) c)]
    exact Nat.cast_smul_eq_nsmul _ _ _
  { obj := fun n => ModuleCat.of ℤ_[ℓ] ((X.etaleCohomologyZModPow ℓ r).obj n)
    map := fun {m n} f => ModuleCat.ofHom
      { toFun := (X.etaleCohomologyZModPow ℓ r).map f
        map_add' := map_add _
        map_smul' := fun c y => by
          change (X.etaleCohomologyZModPow ℓ r).map f (c • y) =
            c • (X.etaleCohomologyZModPow ℓ r).map f y
          rw [hc, hc, map_nsmul]
          let _ := AddCommGroup.zmodModule (hk n)
          have hmn : n.unop + 1 ≤ m.unop + 1 := by have := leOfHom f.unop; omega
          rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ (n.unop + 1))),
            ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ (n.unop + 1))), ZMod.natCast_zmod_val,
            ← ZMod.cast_eq_val, PadicInt.cast_toZModPow _ _ hmn] }
    map_id := fun n => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
      exact ConcreteCategory.congr_hom ((X.etaleCohomologyZModPow ℓ r).map_id n) y
    map_comp := fun f g => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
      exact ConcreteCategory.congr_hom ((X.etaleCohomologyZModPow ℓ r).map_comp f g) y }

/-- The notation `H^r(X, ℤ_ℓ) = lim_n H^r(X_et, ℤ/ℓ^nℤ)` for `ℓ` prime, the inverse limit of
`ℤ_ℓ`-modules.
Original citation: Milne, Lectures on Étale Cohomology, p. 126.
See more: Stacks Project, Tag 03N9; Stacks Project, Tag 03UT; Liedtke, Lectures on supersingular K3
surfaces and the crystalline Torelli theorem, arXiv:1403.2538; Colliot-Thélène and Skorobogatov, The
Brauer–Grothendieck group.
Catalogue: nt-not-standing-notational-convention-for-h-r-x-and-h-r-x-et. -/
noncomputable def etaleCohomologyEllAdic (ℓ r : ℕ) [Fact ℓ.Prime] : ModuleCat.{u} ℤ_[ℓ] :=
  limit (X.etaleCohomologyZModPowModule ℓ r)

/-- The notation `H^r(X_et, ℚ_ℓ) = H^r(X, ℤ_ℓ) ⊗_{ℤ_ℓ} ℚ_ℓ` for `ℓ` prime, the `ℚ_ℓ`-vector space
`ℚ_ℓ ⊗_{ℤ_ℓ} H^r(X, ℤ_ℓ)`.
Original citation: Milne, Lectures on Étale Cohomology, p. 126.
See more: Stacks Project, Tag 03N9; Stacks Project, Tag 03UT; Liedtke, Lectures on supersingular K3
surfaces and the crystalline Torelli theorem, arXiv:1403.2538; Colliot-Thélène and Skorobogatov, The
Brauer–Grothendieck group.
Catalogue: nt-not-standing-notational-convention-for-h-r-x-and-h-r-x-et. -/
noncomputable def etaleCohomologyEllAdicRat (ℓ r : ℕ) [Fact ℓ.Prime] : ModuleCat.{u} ℚ_[ℓ] :=
  ModuleCat.of ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] X.etaleCohomologyEllAdic ℓ r)

/-- An *étale covering* `𝒰 = (Uᵢ → X)_{i ∈ I}` of `X`: a family of étale morphisms whose sieve
covers the final object of `X_et`, equivalently `⋃ᵢ Im(Uᵢ → X) = X`.
Original citation: Milne, Lectures on Étale Cohomology, p. 70.
See more: Stacks Project, Tag 03F4; Stacks Project, Tag 00VT; Stacks Project, Tag 03PG;
Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group; Anschütz, Lecture notes on étale
cohomology.
Original citation: Milne, Lectures on Étale Cohomology, §10.
See more: Stacks Project, Tags 03OL and 03PG; Cohomology on Sites, Section 8; Anschütz, Lecture notes
on étale cohomology; Vistoli, Notes on Grothendieck topologies, fibered categories and descent
theory, arXiv:math/0412512.
Catalogue: nt-def-refinement-of-a-covering, nt-con-ech-cohomology-3. -/
abbrev EtaleCovering :=
  (smallEtaleTopology X).toPrecoverage.ZeroHypercover.{u} (Etale.mk (𝟙 X))

namespace EtaleCovering

variable {X}

/-- `𝒱 = (Vⱼ → X)_{j ∈ J}` is a *refinement* of `𝒰 = (Uᵢ → X)_{i ∈ I}`: there is `τ : J → I`
such that each `Vⱼ → X` factors through `U_{τ(j)} → X`.
Original citation: Milne, Lectures on Étale Cohomology, p. 70.
See more: Stacks Project, Tag 03F4; Stacks Project, Tag 00VT; Stacks Project, Tag 03PG;
Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group; Anschütz, Lecture notes on étale
cohomology.
Catalogue: nt-def-refinement-of-a-covering. -/
def Refines (𝒱 𝒰 : X.EtaleCovering) : Prop :=
  𝒱.toPreZeroHypercover.Refines 𝒰.toPreZeroHypercover

/-- The Čech complex `C^•(𝒰, P)` of an étale covering with coefficients in a presheaf `P` of
abelian groups on `X_et`: `C^r = ∏_{(i₀,…,iᵣ) ∈ I^{r+1}} P(U_{i₀} ×_X ⋯ ×_X U_{iᵣ})`, with
`(d^r s)_{i₀⋯i_{r+1}} = Σ_j (-1)^j res_j(s_{i₀⋯î_j⋯i_{r+1}})`.
Original citation: Milne, Lectures on Étale Cohomology, §10.
See more: Stacks Project, Tags 03OL and 03PG; Cohomology on Sites, Section 8; Anschütz, Lecture notes
on étale cohomology; Vistoli, Notes on Grothendieck topologies, fibered categories and descent
theory, arXiv:math/0412512.
Catalogue: nt-con-ech-cohomology-3. -/
noncomputable def cechComplex (𝒰 : X.EtaleCovering) (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    CochainComplex AddCommGrpCat.{u} ℕ :=
  𝒰.toPreZeroHypercover.cechComplex P

/-- The Čech cohomology `Ȟ^r(𝒰, P) = H^r(C^•(𝒰, P))` of a presheaf relative to an étale
covering.
Original citation: Milne, Lectures on Étale Cohomology, §10.
See more: Stacks Project, Tags 03OL and 03PG; Cohomology on Sites, Section 8; Anschütz, Lecture notes
on étale cohomology; Vistoli, Notes on Grothendieck topologies, fibered categories and descent
theory, arXiv:math/0412512.
Catalogue: nt-con-ech-cohomology-3. -/
noncomputable def cechCohomology (𝒰 : X.EtaleCovering) (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (r : ℕ) : AddCommGrpCat.{u} :=
  (𝒰.cechComplex P).homology r

/-- The map of Čech complexes `ρ : C^•(𝒰, P) → C^•(𝒱, P)`, `(ρ^r s)_{j₀⋯jᵣ} =
s_{τ(j₀)⋯τ(jᵣ)}|V_{j₀⋯jᵣ}`, of a refinement datum `φ` (the map `τ : J → I` and the `X`-morphisms
`φⱼ : Vⱼ → U_{τ(j)}`).
Original citation: Milne, Lectures on Étale Cohomology, p. 70.
See more: Stacks Project, Tag 03F4; Stacks Project, Tag 00VT; Stacks Project, Tag 03PG;
Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group; Anschütz, Lecture notes on étale
cohomology.
Catalogue: nt-con-map-of-ech-complexes-induced-by-a-refinement. -/
noncomputable def cechComplexMap {𝒱 𝒰 : X.EtaleCovering}
    (φ : 𝒱.toPreZeroHypercover.Hom 𝒰.toPreZeroHypercover) (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    𝒰.cechComplex P ⟶ 𝒱.cechComplex P :=
  (PreZeroHypercover.cechComplexDiagram _ P).map
    (show 𝒱.toPreZeroHypercover ⟶ 𝒰.toPreZeroHypercover from φ).op

/-- The map `ρ(𝒱, 𝒰) : Ȟ^r(𝒰, P) → Ȟ^r(𝒱, P)` induced on cohomology by a refinement datum `φ`
(an alias of `PreZeroHypercover.Hom.cechCohomologyMap`).
Original citation: Milne, Lectures on Étale Cohomology, p. 70.
See more: Stacks Project, Tag 03F4; Stacks Project, Tag 00VT; Stacks Project, Tag 03PG;
Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group; Anschütz, Lecture notes on étale
cohomology.
Catalogue: nt-con-map-of-ech-complexes-induced-by-a-refinement. -/
noncomputable def cechCohomologyMap {𝒱 𝒰 : X.EtaleCovering}
    (φ : 𝒱.toPreZeroHypercover.Hom 𝒰.toPreZeroHypercover) (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (r : ℕ) : 𝒰.cechCohomology P r ⟶ 𝒱.cechCohomology P r :=
  φ.cechCohomologyMap P r

end EtaleCovering

variable {X} {Y : Scheme.{u}}

/-- The *higher direct images* `R^r π_*` of `π : Y → X`: the right derived functors of the direct
image `π_* : Sh(Y_et) → Sh(X_et)`, `Γ(U, π_* F) = Γ(U ×_X Y, F)` (sheafified).
Original citation: Milne, Lectures on Étale Cohomology, §12.
See more: Stacks Project, Tag 04I2.
Catalogue: nt-con-higher-direct-image-sheaf. -/
noncomputable def Hom.etaleHigherDirectImage (π : Y ⟶ X) (r : ℕ) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj π.etaleBaseChange.op ⋙
    presheafToSheaf _ _).rightDerived r

/-- A sheaf `F` on `X_et` has *support in dimension `≤ d`* if it is the union of subsheaves
`i_{Z*} F_Z`, for closed subschemes `i_Z : Z ↪ X` of dimension `≤ d` and sheaves `F_Z` on `Z_et`:
every section of `F` lies locally in one of them.

Some treatments take the union over the irreducible `Z` alone. On two curves that cross, the constant
sheaf `ℤ/2` is no union of that kind, since the section `1` lives on both curves near the crossing
point, though it should count as a sheaf with support in dimension `≤ 1`. Here `Z` need not be
irreducible.
Original citation: Milne, Lectures on Étale Cohomology, §15.
See more: Stacks Project, chapter Brauer Groups; Mustaţă, Zeta functions in algebraic geometry.
Catalogue: nt-def-sheaf-with-support-in-dimension-d. -/
def IsSupportedInDimLE (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (d : ℕ) : Prop :=
  ∃ (ι : Type u) (Z : ι → Scheme.{u}) (i : ∀ k, Z k ⟶ X)
    (G : ∀ k, Sheaf (Z k).smallEtaleTopology AddCommGrpCat.{u})
    (c : ∀ k, (sheafToPresheaf _ _ ⋙ (i k).etaleDirectImage AddCommGrpCat.{u} ⋙
      presheafToSheaf _ _).obj (G k) ⟶ F),
    (∀ k, IsClosedImmersion (i k) ∧ topologicalKrullDim (Z k) ≤ (d : WithBot ℕ∞) ∧ Mono (c k)) ∧
    ∀ (U : X.Etale) (s : F.obj.obj (op U)), ∃ S ∈ X.smallEtaleTopology U,
      ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → ∃ k t, (c k).hom.app (op V) t = F.obj.map f.op s

end AlgebraicGeometry.Scheme
