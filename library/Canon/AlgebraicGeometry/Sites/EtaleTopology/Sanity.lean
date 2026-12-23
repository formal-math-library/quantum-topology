import Canon.AlgebraicGeometry.Sites.EtaleTopology
import Canon.AlgebraicGeometry.Sites.Fpqc
import Canon.Lemmas.AlgebraicGeometry.PointsOfBooleanProduct
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Data.ZMod.Basic
import Canon.CategoryTheory.Sites.ProfiniteGSet
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph

universe u v w

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- Every Zariski covering (jointly surjective open immersions) is a completely decomposed covering.
Catalogue: nt-con-completely-decomposed-topology. -/
theorem zariskiPrecoverage_le_nisnevichPrecoverage :
    zariskiPrecoverage.{u} ≤ nisnevichPrecoverage.{u} := by
  intro U R hR
  obtain ⟨hsurj, hP⟩ := hR
  refine ⟨fun V f hf ↦ ?_, fun u ↦ ?_⟩
  · have : IsOpenImmersion f := hP hf
    infer_instance
  · obtain ⟨V, f, hf, v, hv⟩ :=
      (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).1 hsurj u
    have : IsOpenImmersion f := hP hf
    exact ⟨V, f, hf, v, hv, inferInstance⟩

/-- Every completely decomposed covering is an étale covering.
Catalogue: nt-con-completely-decomposed-topology. -/
theorem nisnevichPrecoverage_le_etalePrecoverage :
    nisnevichPrecoverage.{u} ≤ etalePrecoverage.{u} := by
  intro U R hR
  obtain ⟨he, hres⟩ := hR
  refine ⟨?_, fun V f hf ↦ he f hf⟩
  rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
  intro u
  obtain ⟨V, f, hf, v, hv, -⟩ := hres u
  exact ⟨V, f, hf, v, hv⟩

/-- `Spec ℂ → Spec ℝ` is not a completely decomposed covering: the residue field extension
`ℝ → ℂ` at the only point is not an isomorphism (there is no ring map `ℂ → ℝ`).
Catalogue: nt-con-completely-decomposed-topology. -/
theorem singleton_specComplex_not_mem_nisnevichPrecoverage :
    Presieve.singleton (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) ∉
      nisnevichPrecoverage.{0} (Spec (.of ℝ)) := by
  rintro ⟨-, h⟩
  obtain ⟨x₀, φ⟩ := SpecToEquivOfField ℝ (Spec (.of ℝ)) (𝟙 _)
  obtain ⟨V, f, hf, v, hv, hiso⟩ := h x₀
  cases hf
  let ψ : ℂ →+* ℝ := φ.hom.comp <| ((Spec (.of ℝ)).residueFieldCongr hv).hom.hom.comp <|
    (inv (Hom.residueFieldMap (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) v)).hom.comp <|
      ((Spec (.of ℂ)).evaluation ⊤ v trivial).hom.comp (ΓSpecIso (.of ℂ)).inv.hom
  have h1 : ψ Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  linarith [sq_nonneg (ψ Complex.I)]

/-- In `X_cd`, a single étale `X`-morphism `f : V ⟶ U` such that every point of `U` has a preimage
with the same residue field generates a covering sieve of `U`.
Catalogue: nt-con-completely-decomposed-topology. -/
theorem generate_singleton_mem_smallNisnevichTopology {X : Scheme.{u}} {U V : X.Etale}
    (f : V ⟶ U) [Etale f.left]
    (h : ∀ u : U.left, ∃ v : V.left, f.left v = u ∧ IsIso (f.left.residueFieldMap v)) :
    Sieve.generate (Presieve.singleton f) ∈ smallNisnevichTopology X U := by
  apply Precoverage.generate_mem_toGrothendieck
  rw [Precoverage.mem_comap_iff, Presieve.map_singleton]
  refine ⟨fun W g hg ↦ ?_, fun u ↦ ?_⟩
  · cases hg
    exact ‹Etale f.left›
  · obtain ⟨v, hv, hiso⟩ := h u
    exact ⟨_, _, Presieve.singleton.mk, v, hv, hiso⟩

/-- Every Zariski covering is a finite-étale covering (an open immersion is an isomorphism onto
its image, which is finite étale).
Catalogue: nt-con-finite-tale-topology. -/
theorem zariskiPrecoverage_le_finiteEtalePrecoverage :
    zariskiPrecoverage.{u} ≤ finiteEtalePrecoverage.{u} :=
  precoverage_mono fun _ _ f (_ : IsOpenImmersion f) ↦
    ⟨f.opensRange, f.isoOpensRange.hom, f.isoOpensRange_hom_ι, inferInstance, inferInstance⟩

/-- Every finite-étale covering is an étale covering.
Catalogue: nt-con-finite-tale-topology. -/
theorem finiteEtalePrecoverage_le_etalePrecoverage :
    finiteEtalePrecoverage.{u} ≤ etalePrecoverage.{u} :=
  precoverage_mono fun _ _ _ ⟨V, g, hg, _, hge⟩ ↦ by
    subst hg
    infer_instance

/-- A single surjective finite étale morphism is a finite-étale covering.
Catalogue: nt-con-finite-tale-topology. -/
theorem singleton_mem_finiteEtalePrecoverage {U V : Scheme.{u}} (f : V ⟶ U) [IsFinite f]
    [Etale f] [Surjective f] : Presieve.singleton f ∈ finiteEtalePrecoverage U := by
  exact (singleton_mem_precoverage_iff _ f).2
    ⟨f.surjective, ⊤, f ≫ U.topIso.inv,
      by simp only [Category.assoc, toIso_inv_ι, Category.comp_id], inferInstance, inferInstance⟩

/-- In `X_fet`, a single surjective finite étale `X`-morphism generates a covering sieve.
Catalogue: nt-con-finite-tale-topology. -/
theorem generate_singleton_mem_smallFiniteEtaleTopology {X : Scheme.{u}} {U V : X.Etale}
    (f : V ⟶ U) [IsFinite f.left] [Etale f.left] [Surjective f.left] :
    Sieve.generate (Presieve.singleton f) ∈ smallFiniteEtaleTopology X U := by
  apply Precoverage.generate_mem_toGrothendieck
  rw [Precoverage.mem_comap_iff, Presieve.map_singleton]
  exact singleton_mem_finiteEtalePrecoverage f.left

/-- The empty family is a finite-étale covering exactly of the empty scheme.
Catalogue: nt-con-finite-tale-topology. -/
theorem bot_mem_finiteEtalePrecoverage_iff (X : Scheme.{u}) :
    (⊥ : Presieve X) ∈ finiteEtalePrecoverage X ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ bot_mem_precoverage _ X⟩
  obtain ⟨_, _, hf, -⟩ := (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).1 h.1 x
  exact hf

/-- The fold map `∐_ℕ Spec ℚ → Spec ℚ` is étale and surjective but not a finite-étale covering:
its source is not quasi-compact, so it is finite over no open of `Spec ℚ`.
Catalogue: nt-con-finite-tale-topology. -/
theorem singleton_sigmaDesc_not_mem_finiteEtalePrecoverage :
    Presieve.singleton (Limits.Sigma.desc fun _ : ℕ ↦ 𝟙 (Spec (.of ℚ))) ∉
      finiteEtalePrecoverage.{0} (Spec (.of ℚ)) := by
  rintro ⟨-, h⟩
  obtain ⟨V, g, -, hg, -⟩ := h Presieve.singleton.mk
  have : CompactSpace V :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have := QuasiCompact.compactSpace_of_compactSpace g
  have := (sigmaMk fun _ : ℕ ↦ Spec (.of ℚ)).symm.compactSpace
  let W : ℕ → Set (Σ _ : ℕ, Spec (.of ℚ)) := fun i ↦ Set.range (Sigma.mk i)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W (fun i ↦ isOpen_range_sigmaMk)
    fun x _ ↦ Set.mem_iUnion.2 ⟨x.1, x.2, rfl⟩
  obtain ⟨x₀⟩ : Nonempty (Spec (.of ℚ)) := inferInstance
  obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ ⟨t.sup id + 1, x₀⟩))
  cases hy
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) hi)

/-- The members of a flat covering are quasi-compact: Milne's maps are of finite type, not only
locally so.
Catalogue: nt-con-flat-site. -/
theorem flatPrecoverage_le_precoverage_quasiCompact :
    flatPrecoverage.{u} ≤ precoverage @QuasiCompact :=
  precoverage_mono fun _ _ _ h ↦ h.2

/-- Every jointly surjective family of quasi-compact étale morphisms is a flat covering.
Catalogue: nt-con-flat-site. -/
theorem precoverage_etale_inf_quasiCompact_le_flatPrecoverage :
    precoverage (@Etale ⊓ @QuasiCompact) ≤ flatPrecoverage.{u} :=
  precoverage_mono fun _ _ f ⟨he, hq⟩ ↦ by
    have : Etale f := he
    exact ⟨⟨inferInstance, inferInstance⟩, hq⟩

/-- Over a locally Noetherian scheme the flat coverings are the jointly surjective families of
flat maps of finite type, as in the source.
Catalogue: nt-con-flat-site. -/
theorem mem_flatPrecoverage_iff {U : Scheme.{u}} [IsLocallyNoetherian U] (R : Presieve U) :
    R ∈ flatPrecoverage U ↔
      R ∈ precoverage (@Flat ⊓ @LocallyOfFiniteType ⊓ @QuasiCompact) U := by
  refine and_congr Iff.rfl ⟨fun h V f hf ↦ ?_, fun h V f hf ↦ ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h hf
    exact ⟨⟨h₁, LocallyOfFinitePresentation.iff_locallyOfFiniteType.1 h₂⟩, h₃⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h hf
    exact ⟨⟨h₁, LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 h₂⟩, h₃⟩

/-- In `X_Fl`, a single surjective flat `X`-morphism of finite type onto a locally Noetherian
scheme generates a covering sieve.
Catalogue: nt-con-flat-site. -/
theorem generate_singleton_mem_bigFlatTopology {X : Scheme.{u}} {U V : Over X} (f : V ⟶ U)
    [IsLocallyNoetherian U.left] [Flat f.left] [LocallyOfFiniteType f.left] [QuasiCompact f.left]
    [Surjective f.left] : Sieve.generate (Presieve.singleton f) ∈ bigFlatTopology X U := by
  apply Precoverage.generate_mem_toGrothendieck
  rw [Precoverage.mem_comap_iff, Presieve.map_singleton, Over.forget_map]
  exact (mem_flatPrecoverage_iff (U := U.left) _).2 <| (singleton_mem_precoverage_iff _ _).2
    ⟨f.left.surjective,
      ⟨⟨‹Flat f.left›, ‹LocallyOfFiniteType f.left›⟩, ‹QuasiCompact f.left›⟩⟩

/-- Functions glue along flat coverings: `U ↦ Γ(U, 𝒪_U)` is a sheaf on the flat site.
Catalogue: nt-con-flat-site. -/
theorem isSheaf_bigFlatTopology (X : Scheme.{u}) :
    Presieve.IsSheaf (bigFlatTopology X) (X.bigStructurePresheaf ⋙ CategoryTheory.forget CommRingCat) := by
  have hG : (Scheme.Γ ⋙ CategoryTheory.forget CommRingCat.{u}).RepresentableBy
      (Spec (.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)))) :=
    { homEquiv := (AffineSpace.toSpecMvPolyIntEquiv PUnit).trans (Equiv.funUnique PUnit _)
      homEquiv_comp := fun f g ↦ AffineSpace.toSpecMvPolyIntEquiv_comp PUnit f g ⟨⟩ }
  have := hG.isRepresentable
  have h : Presieve.IsSheaf fppfTopology (Scheme.Γ ⋙ CategoryTheory.forget CommRingCat.{u}) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  refine Presieve.isSheaf_of_le _ (le_trans (Precoverage.toGrothendieck_mono
      (Precoverage.comap_monotone (precoverage_mono fun _ _ _ h ↦ h.1)))
    (over_toGrothendieck_eq_toGrothendieck_comap_forget fppfPrecoverage X).ge)
    ((Over.forget X).op_comp_isSheaf_of_isSheaf_type (fppfTopology.over X) h)

open PointsOfBooleanProduct in
/-- Finite type does not suffice over other schemes: the points of `Spec (∏_ℕ 𝔽₂)` are a jointly
surjective family of flat closed immersions, but no flat covering, since functions do not glue
along them.
Catalogue: nt-con-flat-site. -/
theorem points_notMem_flatPrecoverage :
    Presieve.ofArrows _ PointsOfBooleanProduct.incl ∉ flatPrecoverage space := by
  intro h
  let f (i : Point) : Over.mk (incl i) ⟶ Over.mk (𝟙 space) := Over.homMk (incl i)
  have hcov : Sieve.generate (Presieve.ofArrows _ f) ∈
      bigFlatTopology space (Over.mk (𝟙 space)) := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    exact h
  have hs := (Presieve.isSheafFor_iff_generate _).2 (isSheaf_bigFlatTopology space _ hcov)
  rw [Presieve.isSheafFor_arrows_iff] at hs
  obtain ⟨t, ht, -⟩ := hs (fun i ↦ germ i Γ(Spec (.of (Local i)), ⊤)) fun i j Z a b hab ↦
    (map_germ i a.left.appTop).trans
      ((germ_eq i j a.left b.left (congrArg CommaMorphism.left hab)).trans
        (map_germ j b.left.appTop).symm)
  exact not_forall_appTop_eq_germ t ht

/-- The empty family is a flat covering exactly of the empty scheme.
Catalogue: nt-con-flat-site. -/
theorem bot_mem_flatPrecoverage_iff (X : Scheme.{u}) :
    (⊥ : Presieve X) ∈ flatPrecoverage X ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ bot_mem_precoverage _ X⟩
  obtain ⟨_, _, hf, -⟩ := (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).1 h.1 x
  exact hf

/-- The family `{Spec ℚ → Spec ℤ, 𝟙 (Spec ℤ)}` is flat, quasi-compact and jointly surjective, but
not a flat covering: `ℚ` is not of finite type over `ℤ` (Zariski's lemma, `ℤ` being Jacobson,
would make it finite, hence integral, over `ℤ`).
Catalogue: nt-con-flat-site. -/
theorem specRat_sup_id_not_mem_flatPrecoverage :
    Presieve.singleton (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) ⊔
        Presieve.singleton (𝟙 (Spec (.of ℤ))) ∉ flatPrecoverage.{0} (Spec (.of ℤ)) := by
  rintro ⟨-, h⟩
  have hfp : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) :=
    (h (Or.inl Presieve.singleton.mk)).1.2
  have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) := inferInstance
  have : IsJacobsonRing ℤ := by
    rw [isJacobsonRing_iff_prime_eq]
    intro P hP
    by_cases hb : P = ⊥
    · subst hb
      refine le_antisymm (fun x hx ↦ ?_) Ideal.le_jacobson
      rcases Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 hx 3) with h | h <;>
        · rw [Ideal.mem_bot]; omega
    · have := hP.isMaximal hb
      exact Ideal.jacobson_eq_self_of_isMaximal
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hft
  replace hft : (algebraMap ℤ ℚ).Finite :=
    RingHom.finite_iff_finiteType_of_isJacobsonRing.2 hft
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hft.to_isIntegral (1 / 2 : ℚ))
  simp only [algebraMap_int_eq, eq_intCast, one_div] at hy
  have : (2 * y : ℚ) = 1 := by rw [hy]; norm_num
  norm_cast at this
  omega

/-- The family `{Spec (ℤ/2) → Spec ℤ, 𝟙 (Spec ℤ)}` is of finite type, quasi-compact and jointly
surjective, but not a flat covering: `ℤ/2` is not flat over `ℤ` (multiplication by the
non-zero-divisor `2` kills it).
Catalogue: nt-con-flat-site. -/
theorem specZModTwo_sup_id_not_mem_flatPrecoverage :
    Presieve.singleton (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))) ⊔
        Presieve.singleton (𝟙 (Spec (.of ℤ))) ∉ flatPrecoverage.{0} (Spec (.of ℤ)) := by
  rintro ⟨-, h⟩
  have hfl : Flat (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))) :=
    (h (Or.inl Presieve.singleton.mk)).1.1
  rw [HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom] at hfl
  have hr := @Module.Flat.isSMulRegular_of_nonZeroDivisors ℤ (ZMod 2) _ _
    (Int.castRingHom (ZMod 2)).toAlgebra.toModule 2
    (mem_nonZeroDivisors_of_ne_zero (by norm_num)) hfl
  exact one_ne_zero (α := ZMod 2) (hr (a₁ := 1) (a₂ := 0) (by
    change Int.castRingHom (ZMod 2) 2 * 1 = Int.castRingHom (ZMod 2) 2 * 0
    decide))

end AlgebraicGeometry.Scheme

namespace ComplexEtaleOver

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type w} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]

/-- The structure map `U → X` of every object of `X_ecx` is an open map (it is étale).
Catalogue: nt-def-the-complex-tale-site-of-a-complex-manifold. -/
theorem isOpenMap_proj (U : ComplexEtaleOver I X) : IsOpenMap U.proj :=
  U.isLocalDiffeomorph_proj.isOpenMap

/-- In `X_ecx`, the empty sieve covers a manifold with no points.
Catalogue: nt-def-the-complex-tale-site-of-a-complex-manifold. -/
theorem bot_mem_grothendieckTopology (U : ComplexEtaleOver I X) [IsEmpty U.carrier] :
    (⊥ : Sieve U) ∈ grothendieckTopology I X U := by
  have hR : (⊥ : Presieve U) ∈ precoverage I X U := fun x ↦ isEmptyElim x
  have h := Precoverage.generate_mem_toGrothendieck hR
  rw [Sieve.generate_bot] at h
  exact h

/-- The empty family does not cover a manifold `U` étale over `X` that has a point.
Catalogue: nt-def-the-complex-tale-site-of-a-complex-manifold. -/
theorem bot_not_mem_precoverage (U : ComplexEtaleOver I X) (x : U.carrier) :
    (⊥ : Presieve U) ∉ precoverage I X U := by
  intro h
  obtain ⟨_, _, hf, _⟩ := h x
  exact hf

/-- The identity of `U` alone covers `U`.
Catalogue: nt-def-the-complex-tale-site-of-a-complex-manifold. -/
theorem singleton_id_mem_precoverage (U : ComplexEtaleOver I X) :
    Presieve.singleton (𝟙 U) ∈ precoverage I X U :=
  fun x ↦ ⟨U, 𝟙 U, Presieve.singleton.mk, x, rfl⟩

/-- If the structure map of `U` is injective (`U` is an open submanifold of `X`), there is at most
one morphism `V ⟶ U` in `X_ecx`: morphisms are maps over `X`.
Catalogue: nt-def-the-complex-tale-site-of-a-complex-manifold. -/
theorem hom_subsingleton_of_injective {U V : ComplexEtaleOver I X}
    (hU : Function.Injective U.proj) (f g : V ⟶ U) : f = g := by
  apply Hom.ext
  funext y
  apply hU
  have hf := congrFun (Hom.proj_comp f) y
  have hg := congrFun (Hom.proj_comp g) y
  exact hf.trans hg.symm

end ComplexEtaleOver

namespace EtaleTopologySanity

open Opposite

/-- Mathlib's `Subfunctor.sheafify J P` is Milne's subsheaf generated by `P` (p. 55, after
Lemma 7.13): its sections over `U` are the sections `s` of `F` that lie locally in `P`, i.e. such
that `s` restricts into `P` along every arrow of some covering sieve of `U`.
Catalogue: nt-con-subsheaf-generated-by-a-subpresheaf. -/
theorem mem_sheafify_iff_locally_mem {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {F : Cᵒᵖ ⥤ Type w} (P : Subfunctor F) {U : Cᵒᵖ} (s : F.obj U) :
    s ∈ (P.sheafify J).obj U ↔
      ∃ S ∈ J (unop U), ∀ ⦃V : C⦄ (f : V ⟶ unop U), S f → F.map f.op s ∈ P.obj (op V) := by
  refine ⟨fun h ↦ ⟨_, h, fun _ _ hf ↦ hf⟩, fun ⟨S, hS, h⟩ ↦ ?_⟩
  exact J.superset_covering (fun _ f hf ↦ h f hf) hS

open FintypeCatDiscrete in
/-- Milne's site `T_G` (p. 40) is `ContAction.fsetsTopology G`: a family of `G`-equivariant maps
`fᵢ : Tᵢ → S` of finite discrete `G`-sets is a covering of `ContAction.fsetsPrecoverage G` exactly
when it is surjective, every point of `S` being `fᵢ(y)` for some `i` and some `y ∈ Tᵢ`.
Catalogue: nt-con-the-site-t-g-of-finite-discrete-g-sets-for-a-profinite-group. -/
theorem mem_fsetsPrecoverage_iff_surjective (G : Type w) [Group G] [TopologicalSpace G]
    {S : ContAction FintypeCat.{u} G} (R : Presieve S) :
    R ∈ ContAction.fsetsPrecoverage G S ↔
      ∀ x : S.obj.V, ∃ (T : ContAction FintypeCat.{u} G) (f : T ⟶ S), R f ∧
        ∃ y : T.obj.V, (forget _).map f y = x := by
  rw [ContAction.fsetsPrecoverage, Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
  rfl

end EtaleTopologySanity

namespace ComplexEtaleOver

open Complex Manifold Set
open scoped ContDiff Real

noncomputable section

namespace PrepWitness

/-- The branch of the inverse of `exp` near `z`: `exp` on the strip `|Im (u - z)| < π`, inverted by
`w ↦ log (w / exp z) + z`. -/
def expChart (z : ℂ) : OpenPartialHomeomorph ℂ ℂ :=
  ((Homeomorph.addRight (-z)).toOpenPartialHomeomorph.trans expOpenPartialHomeomorph).trans
    (Homeomorph.mulLeft₀ (Complex.exp z) (exp_ne_zero z)).toOpenPartialHomeomorph

theorem mem_expChart_source (z : ℂ) : z ∈ (expChart z).source := by
  simp [expChart, expOpenPartialHomeomorph, Real.pi_pos]

theorem expChart_apply (z u : ℂ) : expChart z u = Complex.exp u := by
  simp [expChart, expOpenPartialHomeomorph, ← Complex.exp_add]

/-- The branch `expChart z` as a holomorphic partial diffeomorphism. -/
def expPartialDiffeomorph (z : ℂ) : PartialDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ℂ ℂ ω where
  toPartialEquiv := (expChart z).toPartialEquiv
  open_source := (expChart z).open_source
  open_target := (expChart z).open_target
  contMDiffOn_toFun := by
    rw [contMDiffOn_iff_contDiffOn]
    have : (expChart z).toPartialEquiv.toFun = Complex.exp := funext (expChart_apply z)
    rw [this]
    exact contDiff_exp.contDiffOn
  contMDiffOn_invFun := by
    rw [contMDiffOn_iff_contDiffOn]
    intro w hw
    simp only [expChart, expOpenPartialHomeomorph] at hw ⊢
    simp at hw ⊢
    have hs : ContDiff ℂ ω ⇑(Homeomorph.addRight (-z)).symm := by
      have : ⇑(Homeomorph.addRight (-z)).symm = fun x ↦ x + z :=
        funext fun x ↦ (Homeomorph.addRight (-z)).symm_apply_eq.2 (by simp)
      rw [this]
      exact contDiff_id.add contDiff_const
    exact ((hs.contDiffAt.comp _ (contDiffAt_log hw)).comp _
      (contDiff_const.mul contDiff_id).contDiffAt).contDiffWithinAt

/-- The exponential `exp : ℂ → ℂ` is a local biholomorphism. -/
theorem isLocalDiffeomorph_exp : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Complex.exp := fun z ↦
  ⟨expPartialDiffeomorph z, mem_expChart_source z, fun u _ ↦ (expChart_apply z u).symm⟩

/-- Translation by `2πi` as a biholomorphism of `ℂ`. -/
def deckDiffeomorph : Diffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ℂ ℂ ω where
  toEquiv := Equiv.addRight (2 * π * Complex.I)
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.add contDiff_const
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.sub contDiff_const

end PrepWitness

open PrepWitness

/-- The object `exp : ℂ → ℂ` of the complex-étale site `ℂ_ecx` of the complex line: the
universal covering of `ℂˣ`, étale over `ℂ` but not an open submanifold of it.
Catalogue: nt-def-the-complex-tale-site-of-a-complex-manifold. -/
def exp_prepWitness : ComplexEtaleOver 𝓘(ℂ, ℂ) ℂ where
  carrier := ℂ
  proj := Complex.exp
  isLocalDiffeomorph_proj := isLocalDiffeomorph_exp

/-- The structure map of `exp_prepWitness` is not injective: `exp 0 = exp (2πi)`, so the object is
not an open submanifold of `ℂ`.
Catalogue: nt-def-the-complex-tale-site-of-a-complex-manifold. -/
theorem not_injective_proj_exp_prepWitness : ¬ Function.Injective exp_prepWitness.proj :=
  fun h ↦ by
    have : (2 * π * Complex.I : ℂ) = 0 := h (exp_two_pi_mul_I.trans Complex.exp_zero.symm)
    simp [Real.pi_ne_zero, I_ne_zero] at this

/-- The deck transformation `z ↦ z + 2πi` of `exp_prepWitness`, a morphism of `ℂ_ecx` from that
object to itself other than the identity.
Catalogue: nt-def-the-complex-tale-site-of-a-complex-manifold. -/
def deckHom_prepWitness : Hom exp_prepWitness exp_prepWitness where
  toFun := (deckDiffeomorph : ℂ → ℂ)
  isLocalDiffeomorph := deckDiffeomorph.isLocalDiffeomorph
  proj_comp := funext fun (z : ℂ) ↦ show Complex.exp (z + 2 * π * Complex.I) = Complex.exp z by
    rw [Complex.exp_add, exp_two_pi_mul_I, mul_one]

/-- The deck transformation `deckHom_prepWitness` is not the identity.
Catalogue: nt-def-the-complex-tale-site-of-a-complex-manifold. -/
theorem deckHom_prepWitness_toFun_ne_id : deckHom_prepWitness.toFun ≠ id := fun h ↦ by
  have : (0 : ℂ) + 2 * π * Complex.I = 0 :=
    congrFun h (show exp_prepWitness.carrier from (0 : ℂ))
  simp [Real.pi_ne_zero, I_ne_zero] at this

end

end ComplexEtaleOver
