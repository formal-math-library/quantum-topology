import Canon.AlgebraicGeometry.Group.Torsor.Associated
import Canon.AlgebraicGeometry.Variety.WeilRestriction
import Canon.Lemmas.ComplementaryLemmas.Torsor.Groupoid
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Etale.Field

universe u v

open CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open TensorProduct Opposite

namespace AlgebraicGeometry.Prestack
namespace QuotientStack.Sanity

variable {k : Type u} [CommRing k]

/-- The total space `G × Y` of the split `G`-torsor over `Y`. -/
abbrev splitTot (H : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (T : CommAlgCat.{u} k ⥤ Type u) : CommAlgCat.{u} k ⥤ Type u where
  obj B := H.obj B × T.obj B
  map f := TypeCat.ofHom fun w => ((H.map f).hom w.1, T.map f w.2)
  map_id B := by ext w <;> simp
  map_comp f g := by ext w <;> simp

variable (H : CommAlgCat.{u} k ⥤ GrpCat.{u}) (T : CommAlgCat.{u} k ⥤ Type u)

/-- `G` acts on `G × Y` by left multiplication on the first factor. -/
instance splitTotMulAction (B : CommAlgCat.{u} k) :
    MulAction (H.obj B) (H.obj B × T.obj B) where
  smul h w := (h * w.1, w.2)
  one_smul w := Prod.ext (one_mul w.1) rfl
  mul_smul h h' w := Prod.ext (mul_assoc h h' w.1) rfl

/-- The projection `G × Y → Y`. -/
def splitProj : splitTot H T ⟶ T where
  app _ := TypeCat.ofHom Prod.snd
  naturality _ _ _ := by ext; rfl

theorem isTorsor_splitProj : IsTorsor H (splitProj H T) where
  map_smul f h w := Prod.ext (map_mul (H.map f).hom h w.1) rfl
  app_smul _ _ := rfl
  locallyTrivial B t := by
    -- the section `(1, t)` is a trivialisation over `B` itself, so the cover is the identity
    refine ⟨B, 𝟙 B, ?_, (1, t), ?_, ?_⟩
    · change (algebraMap B B).FaithfullyFlat
      refine RingHom.faithfullyFlat_algebraMap_iff.mpr ?_
      infer_instance
    · change t = T.map (𝟙 B) t
      simp
    · intro C g w hw
      have hfst : w.1 * (H.map g).hom 1 = w.1 := by simp
      have hsnd : w.2 = T.map g t := by
        rw [Category.id_comp] at hw
        exact hw
      refine ⟨w.1, ?_, ?_⟩
      · exact Prod.ext hfst hsnd.symm
      · intro h hh
        have hmul := congrArg Prod.fst hh
        change h * (H.map g).hom 1 = w.1 at hmul
        simpa using hmul

/-- The multiplicative group `𝔾_m : R ↦ Rˣ` over `ℚ`. -/
abbrev gmQ :
    CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj B := GrpCat.of Bˣ
  map f := GrpCat.ofHom (Units.map f.hom.toMonoidHom)
  map_id := fun _ => GrpCat.ext (fun _ => Units.ext rfl)
  map_comp := fun _ _ => GrpCat.ext (fun _ => Units.ext rfl)

/-- The `R`-point `(G × Spec R, id)` of `[(G × Spec R)/G]`. -/
def splitPoint (B : CommAlgCat.{u} k) :
    QuotientStack H (splitTot H (coyoneda.obj (op B))) B where
  tot := splitTot H (coyoneda.obj (op B))
  proj := splitProj H _
  isTorsor := isTorsor_splitProj H _
  map := 𝟙 _
  map_smul _ _ _ := rfl

variable {H T} in
/-- Degenerate case: every point of `[X/G](R)` has a nonempty total space after some base change
(the empty family over `Spec R` is not a torsor). Catches a definition whose `E` is only a
`G`-space over `Spec R` (invariant projection, no local triviality).
Catalogue: rt-def-quotient-stack. -/
theorem exists_nonempty_tot [∀ C, MulAction (H.obj C) (T.obj C)]
    {B : CommAlgCat.{u} k} (x : QuotientStack H T B) :
    ∃ C : CommAlgCat.{u} k, Nonempty (x.tot.obj C) := by
  obtain ⟨C, _, _, e, _⟩ := x.isTorsor.locallyTrivial B (𝟙 B)
  exact ⟨C, Nonempty.intro e⟩

/-- Test (the trivial torsor with the identity map): `[(𝔾_m × Spec ℚ)/𝔾_m](ℚ)` has a point.
Catches a definition whose torsor condition the split torsor fails (a trivialisation demanded
without base change, the action on the wrong side).
Catalogue: rt-def-quotient-stack. -/
theorem nonempty_quotientStack_gm : Nonempty
    (@QuotientStack ℚ _ gmQ
      (splitTot gmQ (coyoneda.obj (op (CommAlgCat.of ℚ ℚ))))
      (fun B => splitTotMulAction gmQ _ B)
      (CommAlgCat.of ℚ ℚ)) :=
  ⟨splitPoint gmQ _⟩

/-- `Spec ℚ` as a functor on `ℚ`-algebras, the base point of `B𝔾_m = [Spec ℚ/𝔾_m]`. -/
abbrev ptQ : CommAlgCat.{0} ℚ ⥤ Type :=
  coyoneda.obj (op (CommAlgCat.of ℚ ℚ))

/-- `𝔾_m` acts trivially on `Spec ℚ`. -/
instance trivialMulAction (B : CommAlgCat.{0} ℚ) :
    MulAction (gmQ.obj B) (ptQ.obj B) where
  smul _ t := t
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The trivial `𝔾_m`-torsor over `Spec ℚ`, a `ℚ`-point of `B𝔾_m = [Spec ℚ/𝔾_m]`. -/
def bgmPoint :
    QuotientStack gmQ ptQ (CommAlgCat.of ℚ ℚ) where
  tot := splitTot gmQ ptQ
  proj := splitProj gmQ ptQ
  isTorsor := isTorsor_splitProj (H := gmQ) (T := ptQ)
  map := splitProj gmQ ptQ
  map_smul _ _ _ := rfl

/-- Right translation `(g, x) ↦ (g · x(c), x)` by a unit `c ∈ ℚˣ`, an automorphism of
the trivial `𝔾_m`-torsor over `Spec ℚ` in `B𝔾_m(ℚ)`. -/
def translateHom (q : ℚˣ) :
    QuotientStack.Hom bgmPoint bgmPoint where
  hom :=
    { app _ := TypeCat.ofHom fun w => (w.1 * (gmQ.map w.2).hom q, w.2)
      naturality _ _ f := by
        ext w
        refine Prod.ext ?_ rfl
        change (gmQ.map f).hom w.1 * (gmQ.map (w.2 ≫ f)).hom q =
          (gmQ.map f).hom (w.1 * (gmQ.map w.2).hom q)
        rw [map_mul, Functor.map_comp]
        rfl }
  hom_proj := by ext; rfl
  hom_map := by ext; rfl
  app_smul _ h w := Prod.ext (mul_assoc h w.1 _) rfl

/-- Test (the automorphism group of the trivial torsor is `𝔾_m(ℚ) = ℚˣ`): right translation by
`2` is a morphism of `ℚ`-points of `B𝔾_m = [Spec ℚ/𝔾_m]` from the trivial torsor to itself.
Catalogue: rt-def-quotient-stack. -/
def translationByTwo :
    QuotientStack.Hom bgmPoint bgmPoint :=
  translateHom <| Units.mk0 2 two_ne_zero

/-- Characterisation: right translation by `2` is not the identity morphism of the trivial
torsor, so `[Spec ℚ/𝔾_m](ℚ)` is not a discrete category. Catches a definition of morphisms that
forces them to be the identity (e.g. demanding `hom ≫ b.proj = a.proj` on total spaces `≅ X`).
Catalogue: rt-def-quotient-stack. -/
theorem translationByTwo_ne_id :
    translationByTwo.hom ≠ 𝟙 (splitTot gmQ ptQ) := by
  intro hid
  -- compare the group coordinates of the images of `(1, id)`
  have hval := congrArg (fun F => ((F.app (CommAlgCat.of ℚ ℚ) (1, 𝟙 _)).1 : ℚ)) hid
  change (1 : ℚ) * 2 = 1 at hval
  norm_num at hval

/-- Squaring `(g, x) ↦ (g², x)` on the trivial `𝔾_m`-torsor over `Spec ℚ`, a natural map
over `Spec ℚ` and over the point that is not `𝔾_m`-equivariant. -/
def squareNat :
    splitTot gmQ ptQ ⟶ splitTot gmQ ptQ where
  app _ := TypeCat.ofHom fun w => (w.1 ^ 2, w.2)
  naturality _ _ f := by
    ext w
    · exact congrArg Units.val (map_pow (gmQ.map f).hom w.1 2).symm
    · rfl

/-- Non-instance: squaring `(g, x) ↦ (g², x)` on the trivial `𝔾_m`-torsor over `Spec ℚ` is natural,
lies over `Spec ℚ` and commutes with the map to the point, but it is the map of total spaces of no
morphism `bgmPoint ⟶ bgmPoint` of `B𝔾_m(ℚ)`: it is not equivariant (`(2 · 1)² = 4`, while
`2 · 1² = 2`). Catches a definition of morphisms without equivariance.
Catalogue: rt-def-quotient-stack. -/
theorem not_exists_hom_eq_squareNat : ¬ ∃ F : QuotientStack.Hom bgmPoint bgmPoint,
    F.hom = squareNat := by
  rintro ⟨F, hF⟩
  have hsmul := F.app_smul (CommAlgCat.of ℚ ℚ) (Units.mk0 2 two_ne_zero) (1, 𝟙 _)
  rw [hF] at hsmul
  have hval := congrArg (fun w => ((w.1 : ℚˣ) : ℚ)) hsmul
  change ((Units.mk0 (2 : ℚ) two_ne_zero * 1) ^ 2 : ℚˣ).val =
    (Units.mk0 (2 : ℚ) two_ne_zero * 1 ^ 2 : ℚˣ).val at hval
  norm_num at hval

/-- Characterisation: `[X/G](R)` is a groupoid if the points of `G` glue, as those of a `k`-group
do. Catches a definition whose torsors need not be sheaves (a map of torsors is then not invertible).
Catalogue: rt-def-quotient-stack. -/
theorem isIso_hom {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {X : CommAlgCat.{u} k ⥤ Type u}
    [∀ R, MulAction (G.obj R) (X.obj R)] (hG : ComplementaryLemmas.Torsor.GluesPoints (G ⋙ forget GrpCat))
    {R : CommAlgCat.{u} k} {a b : QuotientStack G X R} (f : a ⟶ b) : IsIso f :=
  ComplementaryLemmas.Torsor.isIso_quotientStack_hom hG f

/-- The trivial group over `ℚ`. -/
abbrev oneQ : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

/-- The trivial group acts trivially on `Spec ℚ`. -/
local instance oneMulAction (S : CommAlgCat.{0} ℚ) : MulAction (oneQ.obj S) (ptQ.obj S) where
  smul _ y := y
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Characterisation: the quotient `[Spec ℚ/1]` of a point by the trivial group is a point: between
any two of its points over `R` there is exactly one map. Catches a definition whose torsors need not
be sheaves. Catalogue: rt-def-quotient-stack. -/
theorem nonempty_unique_hom {R : CommAlgCat.{0} ℚ} (a b : QuotientStack oneQ ptQ R) :
    Nonempty (Unique (a ⟶ b)) := by
  have (S : CommAlgCat.{0} ℚ) : Subsingleton (oneQ.obj S) := inferInstanceAs (Subsingleton PUnit)
  have (S : CommAlgCat.{0} ℚ) : Subsingleton (ptQ.obj S) :=
    ⟨fun f g => CommAlgCat.hom_ext (Subsingleton.elim (α := ℚ →ₐ[ℚ] S) _ _)⟩
  have := b.isTorsor
  have hb (S) := ComplementaryLemmas.Torsor.bijective_app_of_subsingleton oneQ (π := b.proj) S
  have (S : CommAlgCat.{0} ℚ) : IsIso (b.proj.app S) := (isIso_iff_bijective _).2 (hb S)
  have : IsIso b.proj := NatIso.isIso_of_isIso_app _
  have hone (c : QuotientStack oneQ ptQ R) (S) (g : oneQ.obj S) (e : c.tot.obj S) : g • e = e := by
    rw [Subsingleton.elim g 1, one_smul]
  refine ⟨⟨⟨⟨a.proj ≫ inv b.proj, by simp, ?_, fun S g e => ?_⟩⟩, fun f => ?_⟩⟩
  · ext S e
    exact Subsingleton.elim _ _
  · rw [hone, hone]
  · refine QuotientStack.Hom.ext ((IsIso.eq_comp_inv _).2 ?_)
    exact f.hom_proj

end QuotientStack.Sanity
end AlgebraicGeometry.Prestack

namespace Torsor.Sanity

/-- A group is a right torsor over itself, `Gᵐᵒᵖ` acting by right multiplication
`op g • h = h * g`, with `h₁ /ₛ h₂ = op (h₂⁻¹ * h₁)`. -/
abbrev rightRegular (H : Type*) [Group H] :
    Torsor Hᵐᵒᵖ H where
  toMulAction := inferInstance
  sdiv x y := MulOpposite.op (y⁻¹ * x)
  sdiv_smul' x y := by simp [MulOpposite.smul_eq_mul_unop]
  smul_sdiv' x y := by simp [MulOpposite.smul_eq_mul_unop]

/-- Example (`G` acting on itself by right multiplication is a `G`-torsor): for
Mathlib's `Torsor`, the isomorphism `G ≅ S` chosen by `s₀ = h` is `g ↦ h g`.
Catalogue: rt-def-torsor. -/
theorem rightRegular_smulConst {H : Type*} [Group H] (x y : H) :
    @Equiv.smulConst Hᵐᵒᵖ H _ (rightRegular H) x (MulOpposite.op y) = x * y := by
  rfl

end Torsor.Sanity

namespace AlgebraicGeometry.Scheme
namespace Hom.Sanity

/-- `Spec ℚ`. -/
noncomputable abbrev specQ : Scheme.{0} :=
  Spec (CommRingCat.of ℚ)

/-- Characterisation: a morphism with a global section (a trivial bundle) has Zariski-local
sections. Catches a definition asking for more than one neighbourhood per point.
Catalogue: rt-def-principal-bundle. -/
theorem hasZariskiLocalSections_of_section {E B : Scheme.{u}} (p : E ⟶ B) (t : B ⟶ E)
    (ht : t ≫ p = 𝟙 B) : p.HasZariskiLocalSections := by
  intro b
  refine ⟨⊤, by simp, (⊤ : B.Opens).ι ≫ t, ?_⟩
  rw [Category.assoc, ht, Category.comp_id]

/-- Non-instance: `∅ → Y` has no Zariski-local sections when `Y` has a point. Catches a
definition that does not ask the open to contain the point (`U = ∅` would then do).
Catalogue: rt-def-principal-bundle. -/
theorem not_hasZariskiLocalSections_of_empty {B : Scheme.{u}}
    (p : (∅ : Scheme.{u}) ⟶ B) (b : B) : ¬ p.HasZariskiLocalSections := by
  intro hloc
  obtain ⟨U, hb, t, -⟩ := hloc b
  exact isEmptyElim (t.base ⟨b, hb⟩)

/-- Test, concrete: `∅ → Spec ℚ` is not Zariski-locally sectioned, while `𝟙 : Spec ℚ → Spec ℚ`
is. Catches the same definitions as the two general propositions, at a concrete base.
Catalogue: rt-def-principal-bundle. -/
theorem hasZariskiLocalSections_specQ
    (p : (∅ : Scheme.{0}) ⟶ specQ) :
    ¬ p.HasZariskiLocalSections ∧ Scheme.Hom.HasZariskiLocalSections (𝟙 specQ) :=
  ⟨not_hasZariskiLocalSections_of_empty p (inferInstance : Nonempty (PrimeSpectrum ℚ)).some,
    hasZariskiLocalSections_of_section _ (𝟙 _) (Category.id_comp _)⟩

/-- Characterisation: a morphism with a global section (a trivial bundle `X × G`) has
étale-local sections. Catches a definition demanding a nontrivial cover.
Catalogue: rt-def-principal-g-bundle. -/
theorem hasEtaleLocalSections_of_section {E B : Scheme.{u}} (p : E ⟶ B) (t : B ⟶ E)
    (ht : t ≫ p = 𝟙 B) : p.HasEtaleLocalSections :=
  ⟨B, 𝟙 B, t, inferInstance, inferInstance, ht⟩

/-- Non-instance: `∅ → Y` has no étale-local sections when `Y` has a point. Catches a definition
without surjectivity of the étale cover (the empty cover would then do).
Catalogue: rt-def-principal-g-bundle. -/
theorem not_hasEtaleLocalSections_of_empty {B : Scheme.{u}}
    (p : (∅ : Scheme.{u}) ⟶ B) (b : B) : ¬ p.HasEtaleLocalSections := by
  rintro ⟨_, _, t, _, honto, _⟩
  obtain ⟨c, -⟩ := honto.surj b
  exact isEmptyElim (t.base c)

/-- Test, concrete: `∅ → Spec ℚ` is not étale-locally sectioned, while `𝟙 : Spec ℚ → Spec ℚ` is.
Catalogue: rt-def-principal-g-bundle. -/
theorem hasEtaleLocalSections_specQ
    (p : (∅ : Scheme.{0}) ⟶ specQ) :
    ¬ p.HasEtaleLocalSections ∧ Scheme.Hom.HasEtaleLocalSections (𝟙 specQ) :=
  ⟨not_hasEtaleLocalSections_of_empty p (inferInstance : Nonempty (PrimeSpectrum ℚ)).some,
    hasEtaleLocalSections_of_section _ (𝟙 _) (Category.id_comp _)⟩

/-- `X² + 1` over `ℚ`. -/
noncomputable abbrev polyI : Polynomial ℚ :=
  Polynomial.X ^ 2 + 1

/-- `X² + 1` is irreducible over `ℚ` (degree `2`, no rational root). -/
theorem irreducible_polyI :
    Irreducible polyI := by
  have htwo : polyI.natDegree = 2 := by
    unfold polyI
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [htwo]) ?_
  intro r hr
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hr
  have hsq := sq_nonneg r
  nlinarith [hsq, hr]

/-- `X² + 1` is irreducible over `ℚ`, as an instance (so `ℚ[X]/(X² + 1)` is a field). -/
instance fact_irreducible_polyI : Fact (Irreducible polyI) where
  out := irreducible_polyI

/-- `ℚ(i) = ℚ[X]/(X² + 1)`. -/
abbrev gaussQ : Type :=
  AdjoinRoot polyI

/-- `ℚ(i)` is finite over `ℚ`. -/
instance finite_gaussQ :
    Module.Finite ℚ gaussQ :=
  AdjoinRoot.powerBasis (K := ℚ) irreducible_polyI.ne_zero |>.finite

/-- `ℚ(i)` is étale over `ℚ` (a finite separable extension in characteristic zero). -/
instance etale_gaussQ :
    Algebra.Etale ℚ gaussQ where
  formallyEtale := .of_isSeparable ℚ gaussQ
  finitePresentation := Algebra.FinitePresentation.of_finiteType.1 inferInstance

/-- There is no ring map `ℚ(i) → ℚ` (it would send `i` to a square root of `-1`). -/
theorem false_of_ringHom_gaussQ (φ : gaussQ →+* ℚ) : False := by
  have hi : AdjoinRoot.root polyI ^ 2 + 1 = 0 := by
    have heval := AdjoinRoot.eval₂_root polyI
    simpa [polyI] using heval
  have hφ := congrArg φ hi
  rw [map_add, map_pow, map_one, map_zero] at hφ
  nlinarith [sq_nonneg (φ (AdjoinRoot.root polyI)), hφ]

/-- `Spec ℚ(i) → Spec ℚ`. -/
noncomputable abbrev gaussMap :
    Spec (CommRingCat.of gaussQ) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ gaussQ

/-- Characterisation (locality): the sum `∐ U_j → Y` of an open cover has Zariski-local sections
(over `U_j` the inclusion of the summand `U_j`), although it has in general no global section.
Catches a definition demanding a global section `s : Y ⟶ X` with `s ≫ f = 𝟙 Y`.
Catalogue: rt-def-principal-bundle. -/
theorem hasZariskiLocalSections_sigmaDesc {B : Scheme.{u}} (𝒱 : B.OpenCover) :
    (Sigma.desc 𝒱.f).HasZariskiLocalSections := by
  intro b
  refine ⟨(𝒱.f (𝒱.idx b)).opensRange, 𝒱.covers b,
    (𝒱.f (𝒱.idx b)).isoOpensRange.inv ≫ Sigma.ι 𝒱.X (𝒱.idx b), ?_⟩
  rw [Category.assoc, Sigma.ι_desc, Scheme.Hom.isoOpensRange_inv_comp]

/-- Test, separating (a principal `ℤ/2`-bundle, étale-locally but not Zariski-locally trivial):
`Spec ℚ(i) → Spec ℚ`, `ℚ(i) = ℚ[X]/(X² + 1)`, has étale-local sections (the étale cover is the map
itself) and no Zariski-local sections (the only neighbourhood of the point is `Spec ℚ`, and a
section would be a ring map `ℚ(i) → ℚ`). Catches `HasZariskiLocalSections := HasEtaleLocalSections`,
`HasEtaleLocalSections := HasZariskiLocalSections`, and a global-section `HasEtaleLocalSections`.
Catalogue: rt-def-principal-bundle, rt-def-principal-g-bundle. -/
theorem hasEtaleLocalSections_and_not_hasZariskiLocalSections_gaussMap
    : gaussMap.HasEtaleLocalSections ∧
      ¬ gaussMap.HasZariskiLocalSections := by
  have hetale : Etale gaussMap := by
    rewrite [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr etale_gaussQ
  have honto : AlgebraicGeometry.Surjective gaussMap := by
    obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum gaussQ))
    exact ⟨fun _ => ⟨q, Subsingleton.elim _ _⟩⟩
  refine ⟨⟨_, gaussMap, 𝟙 _, hetale, honto, Category.id_comp _⟩, fun hloc => ?_⟩
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum ℚ))
  obtain ⟨V, hq, t, -⟩ := hloc q
  -- the open `V` contains the only point, so it is everything
  have hall : AlgebraicGeometry.Surjective V.ι :=
    ⟨fun _ => ⟨⟨_, hq⟩, Subsingleton.elim _ _⟩⟩
  have hinv : IsIso V.ι := by
    rw [isIso_iff_isOpenImmersion_and_surjective]; exact ⟨inferInstance, hall⟩
  have ψ := Spec.preimage (inv V.ι ≫ t)
  exact false_of_ringHom_gaussQ ψ.hom

end Hom.Sanity
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Prestack
namespace QuotientStack.Sanity

open Scheme.Hom.Sanity (gaussQ)

/-- `ℚ → ℚ(i)` as a morphism of `ℚ`-algebras (`Spec ℚ(i) → Spec ℚ`). -/
noncomputable abbrev toGaussQ :
    CommAlgCat.of ℚ ℚ ⟶ CommAlgCat.of ℚ gaussQ :=
  CommAlgCat.ofHom <| Algebra.ofId ℚ gaussQ

/-- Test (base change keeps the automorphisms): pulled back along `ℚ → ℚ(i)`, right translation
by `2` of the trivial `𝔾_m`-torsor is still not the identity; at the `ℚ(i)`-point
`((1, ℚ → ℚ(i)), id)` it multiplies by `2 ≠ 1`. Catches a base change that drops the morphisms'
action on total spaces, or that restricts along the wrong map.
Catalogue: rt-def-quotient-stack. -/
theorem pullback_translationByTwo_ne_id : ((pullback toGaussQ).map translationByTwo).hom ≠
    𝟙 _ := by
  intro hid
  have hval := congrArg
    (fun F => ((F.app (CommAlgCat.of ℚ gaussQ) ⟨((1, toGaussQ), 𝟙 _),
      (Category.comp_id _).symm⟩).1.1.1 : gaussQ)) hid
  change (1 : gaussQ) * algebraMap ℚ gaussQ 2 = 1 at hval
  have htwo : (2 : ℚ) = 1 := by
    refine (algebraMap ℚ gaussQ).injective ?_
    calc algebraMap ℚ gaussQ 2 = 1 * algebraMap ℚ gaussQ 2 := (one_mul _).symm
      _ = 1 := hval
      _ = algebraMap ℚ gaussQ 1 := (map_one (algebraMap ℚ gaussQ)).symm
  norm_num at htwo

/-- Characterisation: the pseudofunctor `quotientStack` restricts along `Spec ℚ(i) → Spec ℚ` by
`pullback`, so its value on right translation by `2` is not the identity. Catches a pseudofunctor
whose restriction functors collapse morphisms.
Catalogue: rt-def-quotient-stack. -/
theorem quotientStack_map_translationByTwo_ne_id : (((quotientStack gmQ ptQ).map
    toGaussQ.toLoc).toFunctor.map translationByTwo).hom ≠ 𝟙 _ :=
  pullback_translationByTwo_ne_id

end QuotientStack.Sanity
end AlgebraicGeometry.Prestack

namespace AlgebraicGeometry.PrincipalBundle
namespace Sanity

/-- Degenerate case: for trivial actions, `P ×^G F = P ×_C F` (every function is invariant).
Catches a definition taking invariants of something other than `σ g ⊗ τ g`.
Catalogue: rt-con-associated-bundle-construction. -/
theorem associatedAlgebra_one {K R S L : Type u} [Group K] [CommRing R] [CommRing S]
    [Algebra R S] [CommRing L] [Algebra R L] :
    associatedAlgebra (1 : K →* (S ≃ₐ[R] S)) (1 : K →* (L ≃ₐ[R] L)) = ⊤ := by
  refine eq_top_iff.mpr fun w hw κ => ?_
  clear hw
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul s l => simp
  | add y z hy hz => rw [map_add, hy, hz]

/-- Non-instance: with `G = Aut_A(D)` acting on `P = Spec D` and on `F = Spec D` through the
identity, `1 ⊗ d` is not a function on `P ×^G F` as soon as some `g` moves `d`. Catches a definition
that uses only the action on `P` (invariants of `σ g ⊗ id`, which fix `1 ⊗ d`).
Catalogue: rt-con-associated-bundle-construction. -/
theorem one_tmul_not_mem_associatedAlgebra {R L : Type u} [CommRing R] [CommRing L]
    [Algebra R L] (φ : L ≃ₐ[R] L) (l : L) (hl : φ l ≠ l) :
    (1 : L) ⊗ₜ[R] l ∉
      associatedAlgebra (MonoidHom.id (L ≃ₐ[R] L)) (MonoidHom.id (L ≃ₐ[R] L)) := by
  intro hinv
  -- multiply the two tensor factors together
  have hprod := congrArg
    (Algebra.TensorProduct.productMap (AlgHom.id R L) (AlgHom.id R L)) (hinv φ)
  exact hl (by simpa using hprod)

/-- Test, concrete: `G = Aut_ℚ(ℚ[X])` acting diagonally on `Spec ℚ[X] ×_ℚ Spec ℚ[X]`; the
translation `X ↦ X + 1` moves `X`, so `1 ⊗ X` is not invariant.
Catalogue: rt-con-associated-bundle-construction. -/
theorem one_tmul_X_not_mem_associatedAlgebra : (1 : Polynomial ℚ) ⊗ₜ[ℚ]
    (Polynomial.X : Polynomial ℚ) ∉ associatedAlgebra
      (MonoidHom.id (Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ))
      (MonoidHom.id (Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ)) :=
  one_tmul_not_mem_associatedAlgebra (Polynomial.algEquivAevalXAddC 1) Polynomial.X (by simp)

/-- Twist of the trivial algebra (`k_F = O_X`): `b ⊗ 1` lies in the twist of `D = A` by
`P = Spec B` exactly when `b` is `G`-invariant, so the twist is `B^G`, not `B`. Catches a twist
that ignores the torsor (invariants of `id ⊗ τ g`), which fixes every `b ⊗ 1`.
Catalogue: rt-con-twist-construction. -/
theorem tmul_one_mem_associatedAlgebra_one_iff {K R S : Type u} [Group K] [CommRing R]
    [CommRing S] [Algebra R S] (θ : K →* (S ≃ₐ[R] S)) (s : S) :
    s ⊗ₜ[R] (1 : R) ∈ associatedAlgebra θ (1 : K →* (R ≃ₐ[R] R)) ↔ ∀ κ, θ κ s = s := by
  refine forall_congr' fun κ => ?_
  rw [Algebra.TensorProduct.map_tmul, iff_comm]
  refine ⟨fun hκ => ?_, fun hκ => ?_⟩
  · simp [hκ]
  · simpa using congrArg (Algebra.TensorProduct.rid R R S) hκ

/-- Test, concrete (twist of the trivial algebra over `ℚ[X]`): with `G = Aut_ℚ(ℚ[X])` acting on
`P = Spec ℚ[X]` and trivially on `D = ℚ`, `X ⊗ 1` is not in the twist `ℚ[X]^G`, since `X ↦ X + 1`
moves `X`. Catches the same twist as `tmul_one_mem_associatedAlgebra_one_iff`.
Catalogue: rt-con-twist-construction. -/
theorem X_tmul_one_not_mem_associatedAlgebra_one : (Polynomial.X : Polynomial ℚ) ⊗ₜ[ℚ]
    (1 : ℚ) ∉ associatedAlgebra (MonoidHom.id (Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ))
      (1 : (Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ) →* (ℚ ≃ₐ[ℚ] ℚ)) := by
  intro hinv
  have hall := (tmul_one_mem_associatedAlgebra_one_iff _ _).mp hinv
  have hX := hall (Polynomial.algEquivAevalXAddC 1)
  simp at hX

/-- `ℤ` (written multiplicatively) acting on `ℚ[X]` by translation, `n ↦ (X ↦ X + n)`. -/
noncomputable def translate : Multiplicative ℤ →* (Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ) where
  toFun m := Polynomial.algEquivAevalXAddC ((m.toAdd : ℤ) : ℚ)
  map_one' := by
    refine AlgEquiv.coe_toAlgHom_injective ?_
    refine Polynomial.algHom_ext ?_
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.one_apply, AlgHom.coe_id, id_eq, toAdd_one,
      Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X_left, Int.cast_zero, map_zero,
      add_zero]
  map_mul' m n := by
    refine AlgEquiv.coe_toAlgHom_injective ?_
    refine Polynomial.algHom_ext ?_
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.mul_apply, toAdd_mul, Int.cast_add,
      Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X, map_add, map_intCast, add_assoc]

/-- Translation by `n` sends `X` to `X + n`. -/
theorem translate_X (m : Multiplicative ℤ) : translate m Polynomial.X =
    Polynomial.X + Polynomial.C ((m.toAdd : ℤ) : ℚ) := by
  simp [translate]

/-- Characterisation (the diagonal action): with `G = ℤ` translating both factors of
`Spec ℚ[X] ×_ℚ Spec ℚ[X]` (`X ↦ X + n`), the difference `X ⊗ 1 − 1 ⊗ X` is invariant under the
simultaneous translation, so it is a function on `P ×^G F`. Catches the anti-diagonal action
`σ g ⊗ τ g⁻¹`, under which translation by `1` moves it by `2`.
Catalogue: rt-con-associated-bundle-construction. -/
theorem tmul_sub_tmul_mem_associatedAlgebra_translate : (Polynomial.X : Polynomial ℚ) ⊗ₜ[ℚ]
      (1 : Polynomial ℚ) - (1 : Polynomial ℚ) ⊗ₜ[ℚ] (Polynomial.X : Polynomial ℚ) ∈
    associatedAlgebra translate translate := by
  refine fun m => ?_
  rw [map_sub]
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
  change translate m Polynomial.X ⊗ₜ[ℚ] (translate m) 1 -
    (translate m) 1 ⊗ₜ[ℚ] translate m Polynomial.X = _
  rw [map_one, translate_X, ← Polynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one,
    add_tmul, tmul_add, smul_tmul]
  abel

end Sanity
end AlgebraicGeometry.PrincipalBundle

namespace AlgebraicGeometry
namespace NiceCovering.Sanity

section Trivial

open scoped MonObj

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]
variable (N V : D) [GrpObj N]

/-- `G` acts on `G ⊗ Y` by left multiplication on the first factor. -/
abbrev leftModObj : ModObj N (N ⊗ V) where
  smul := (α_ N N V).inv ≫ μ ▷ V
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_eq_mul, MonObj.comp_mul,
      MonObj.one_eq_one, MonObj.comp_one, leftUnitor_hom]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

attribute [local instance] leftModObj

/-- The left action, unfolded. -/
theorem left_smul :
    ModObj.smul (M := N) (X := N ⊗ V) = (α_ N N V).inv ≫ μ ▷ V :=
  rfl

/-- The left action preserves the projection to `Y`. -/
theorem left_smul_snd : ModObj.smul (M := N) (X := N ⊗ V) ≫ snd N V =
    snd N (N ⊗ V) ≫ snd N V := by
  simp [left_smul]

/-- The shear map `(g, h, y) ↦ ((g h, y), (h, y))` is an isomorphism. -/
theorem isIso_left_shear [HasPullbacks D] : IsIso (pullback.lift
    (ModObj.smul (M := N) (X := N ⊗ V)) (snd N (N ⊗ V)) (left_smul_snd N V)) := by
  -- the inverse sends `((g, y), (h, y))` to `(g h⁻¹, h, y)`
  refine ⟨lift ((pullback.fst (snd N V) (snd N V) ≫ fst N V) * (pullback.snd (snd N V)
    (snd N V) ≫ fst N V)⁻¹) (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.id_comp, Category.assoc, MonObj.comp_mul, GrpObj.comp_inv, lift_fst,
        lift_snd, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
  · apply pullback.hom_ext <;>
      simp only [Category.id_comp, Category.assoc, lift_snd, pullback.lift_fst,
        pullback.lift_snd]
    apply CartesianMonoidalCategory.hom_ext <;> simp only [left_smul]
    · simp [MonObj.mul_eq_mul, MonObj.comp_mul]
    · simp [pullback.condition]

variable {T : Scheme.{0}} (M X : Over T) [GrpObj M]

/-- `𝒢 ×_Z W → W` is surjective (it has the unit section). -/
theorem surjective_snd : Surjective (snd M X).left := by
  rw [Over.snd_left]
  let s : X.left ⟶ pullback M.hom X.hom :=
    pullback.lift (X.hom ≫ (η[M]).left) (𝟙 X.left) (by simp)
  have hs : s ≫ pullback.snd M.hom X.hom = 𝟙 X.left := by
    rw [pullback.lift_snd]
  have honto : Surjective (s ≫ pullback.snd M.hom X.hom) := by
    rw [hs]
    infer_instance
  exact Surjective.of_comp s _

/-- The structure map of a group scheme is surjective (it has the unit section). -/
theorem surjective_hom : Surjective M.hom := by
  have hsec : (η[M]).left ≫ M.hom = 𝟙 T := Over.w η[M]
  have honto : Surjective ((η[M]).left ≫ M.hom) := by
    rw [hsec]
    exact ⟨fun t => ⟨t, rfl⟩⟩
  exact Surjective.of_comp (η[M]).left M.hom

end Trivial

/-- `ℚ` as a commutative ring. -/
abbrev ringQ : CommRingCat.{0} :=
  CommRingCat.of ℚ

/-- The Hopf algebra `ℚ[t, t⁻¹]` of `𝔾_m`. -/
noncomputable abbrev ringGm : CommRingCat.{0} :=
  CommRingCat.of (LaurentPolynomial ℚ)

/-- `𝔾_m` over `Spec ℚ`. -/
noncomputable abbrev gmQ : Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

/-- `𝔾_m → Spec ℚ` is flat. -/
instance flat_gmQ :
    Flat gmQ.hom := by
  have hflat : Flat (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ)) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  exact hflat

/-- `𝔾_m → Spec ℚ` is quasi-compact (affine). -/
instance quasiCompact_gmQ :
    QuasiCompact gmQ.hom := by
  have hqc : QuasiCompact
      (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ)) := inferInstance
  exact hqc

/-- The affine line `𝔸¹_ℚ = Spec ℚ[x]` over `Spec ℚ`. -/
noncomputable abbrev affineLine :
    Over (Spec ringQ) :=
  Over.mk <| Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- `𝔸¹_ℚ → Spec ℚ` is smooth. -/
theorem smooth_affineLine :
    Smooth affineLine.hom := by
  have hsm : Smooth (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)) := by
    rewrite [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  exact hsm

attribute [local instance] leftModObj

/-- The regular `𝔾_m`-space `𝔾_m × 𝔸¹` over `Spec ℚ`. -/
noncomputable abbrev gmTimesLine :
    Over (Spec ringQ) :=
  gmQ ⊗ affineLine

variable {Z : Scheme.{u}} {K S : Over Z}
variable [GrpObj K] [ModObj K S]

/-- Characterisation: the `U_i` cover `S`. Catches a definition without the covering condition.
Catalogue: rt-def-nice-covering-condition-affine-group-scheme-action. -/
theorem exists_mem_U (cov : NiceCovering K S) (p : S.left) :
    ∃ j, p ∈ cov.U j := by
  have hp : p ∈ ⨆ j, cov.U j := by
    rw [cov.iSup_eq_top]
    simp
  exact TopologicalSpace.Opens.mem_iSup.mp hp

/-- Degenerate case: a nice covering of a nonempty `S` has a nonempty index set (the empty family
covers only the empty scheme). Catches the same definitions as `exists_mem_U`.
Catalogue: rt-def-nice-covering-condition-affine-group-scheme-action. -/
theorem nonempty_ι (cov : NiceCovering K S) (p : S.left) : Nonempty cov.ι :=
  let ⟨j, _⟩ := exists_mem_U cov p
  ⟨j⟩

/-- Kernel data: the inclusion `K_i → K` is a monomorphism (`K_i` is a subgroup scheme), as the
pullback of the unit section of `K/K_i`. Catches a definition without the kernel condition, where
`K_i → K` could be any monoid map (e.g. `K × K → K`, the multiplication).
Catalogue: rt-def-nice-covering-condition-affine-group-scheme-action. -/
theorem mono_incl (cov : NiceCovering K S) (j : cov.ι) : Mono (cov.incl j) := by
  -- any two maps into the terminal object agree
  have hone : Mono (MonObj.one : 𝟙_ (Over Z) ⟶ cov.quot j) :=
    ⟨fun a b _ => toUnit_unique a b⟩
  exact PullbackCone.mono_fst_of_is_pullback_of_mono (cov.isKernel j).isLimit

/-- The trivial fpqc `𝒢`-torsor `𝒢 ×_Z W → W`, for `𝒢` flat and quasi-compact. -/
noncomputable abbrev trivialFpqcTorsor {B : Scheme.{0}} (M X : Over B)
    [GrpObj M] [Flat M.hom] [QuasiCompact M.hom] :
    Scheme.FpqcTorsor M X where
  tot := M ⊗ X
  proj := snd M X
  smul_proj := left_smul_snd M X
  isIso_act := isIso_left_shear M X
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd M X
  quasiCompact := by
    rw [Over.snd_left]
    infer_instance

/-- The trivial fpqc `𝔾_m`-torsor `𝔾_m × 𝔸¹ → 𝔸¹` over `Spec ℚ`.
Catalogue: rt-def-nice-covering-condition-affine-group-scheme-action. -/
noncomputable def fpqcTorsorGmLine :
    Scheme.FpqcTorsor gmQ affineLine :=
  trivialFpqcTorsor gmQ affineLine

/-- Condition (16) for `𝔾_m` acting by left translation on `𝔾_m × 𝔸¹` over `Spec ℚ`: a single
`𝔾_m`-invariant open (all of `S`), `K₁ = 𝔾_m` (so `K/K₁` is the base `Spec ℚ`), and the trivial
`𝔾_m`-torsor `𝔾_m × 𝔸¹ → 𝔸¹` over the smooth curve `𝔸¹_ℚ`, embedded by the identity.
Catalogue: rt-def-nice-covering-condition-affine-group-scheme-action. -/
noncomputable def niceCoveringGmLine :
    NiceCovering gmQ gmTimesLine where
  ι := PUnit
  U _ := ⊤
  iSup_eq_top := iSup_const
  smul_preimage _ := by simp
  quot _ := 𝟙_ (Over (Spec ringQ))
  toQuot := fun _ => CartesianMonoidalCategory.toUnit gmQ
  flat_toQuot _ := by
    rw [Over.toUnit_left]
    infer_instance
  surjective_toQuot _ := by
    rw [Over.toUnit_left]
    exact surjective_hom gmQ
  locallyOfFiniteType_quot _ := by
    dsimp
    infer_instance
  quasiCompact_quot _ := by
    dsimp
    infer_instance
  sub _ := gmQ
  incl _ := 𝟙 gmQ
  isKernel _ := by
    have hunit : (MonObj.one : 𝟙_ (Over (Spec ringQ)) ⟶ 𝟙_ (Over (Spec ringQ))) = 𝟙 _ :=
      toUnit_unique _ _
    rw [hunit]
    exact IsPullback.of_id_fst
  base _ := affineLine
  smooth_base _ := smooth_affineLine
  torsor := fun _ => trivialFpqcTorsor gmQ affineLine
  emb _ := 𝟙 _
  isOpenImmersion_emb := fun _ =>
    inferInstanceAs (IsOpenImmersion (𝟙 gmTimesLine.left))
  opensRange_emb := fun _ => by
    simp [Scheme.Hom.opensRange_of_isIso]
  smul_emb _ := by
    rewrite [Category.comp_id, id_tensorHom_id]
    rw [Category.id_comp]

/-- Test (`K` of finite type, `K₁ = K`): the principal `𝔾_m`-bundle `𝔾_m × 𝔸¹ → 𝔸¹` over the
smooth curve `𝔸¹_ℚ` satisfies condition (16) with one open `U = S`. Catches a definition whose
torsor field forces `K_i` trivial, or forbids `K/K_i` to be the point.
Catalogue: rt-def-nice-covering-condition-affine-group-scheme-action. -/
theorem nonempty_niceCovering_gm :
    Nonempty (NiceCovering gmQ gmTimesLine) :=
  Nonempty.intro niceCoveringGmLine

/-- Degenerate case: an fpqc torsor over a base with a point has a point (its projection is
surjective), so the empty scheme is a torsor over no nonempty base. Catches a definition without
surjectivity of the projection.
Catalogue: rt-def-nice-covering-condition-affine-group-scheme-action. -/
theorem nonempty_fpqcTorsor_tot {B : Scheme.{u}} {M X : Over B}
    [GrpObj M] (Q : Scheme.FpqcTorsor M X) (x : X.left) :
    Nonempty Q.tot.left := by
  obtain ⟨q, -⟩ := Q.surjective.surj x
  exact ⟨q⟩

/-- Characterisation (the action map `𝒢 ×_Z P → P ×_Y P` is an isomorphism): under the trivial
group `𝟙_ (Over Z)` the projection of an fpqc torsor is a monomorphism (`P ×_Y P ≅ P`), so e.g.
`Y ⊔ Y → Y` is no torsor under the trivial group. Catches a definition without `isIso_act`.
Catalogue: rt-def-nice-covering-condition-affine-group-scheme-action. -/
theorem mono_fpqcTorsor_proj {B : Scheme.{u}} {X : Over B}
    (Q : Scheme.FpqcTorsor (𝟙_ (Over B)) X) :
    Mono Q.proj := by
  -- the trivial group acts through the second projection
  have hact : ModObj.smul (M := 𝟙_ (Over B)) (X := Q.tot) =
      snd _ _ := by
    have hu := ModObj.one_smul
      (M := 𝟙_ (Over B)) (X := Q.tot)
    simp at hu
    rw [hu, leftUnitor_hom]
  have hshear := Q.isIso_act
  -- hence the two projections of `Q ×_X Q` agree after the shear isomorphism
  have hproj : pullback.fst Q.proj Q.proj = pullback.snd Q.proj Q.proj := by
    refine (cancel_epi (pullback.lift _ _ Q.smul_proj)).1 ?_
    rw [pullback.lift_fst, pullback.lift_snd]
    exact hact
  refine ⟨fun a b hab => ?_⟩
  calc
    a = pullback.lift a b hab ≫ pullback.fst Q.proj Q.proj := (pullback.lift_fst a b hab).symm
    _ = pullback.lift a b hab ≫ pullback.snd Q.proj Q.proj := by rw [hproj]
    _ = b := pullback.lift_snd a b hab

end NiceCovering.Sanity
end AlgebraicGeometry

namespace CategoryTheory.MonoidalCategory
namespace MonoidalLeftAction.Sanity

/-- A monoidal category is a torsor over itself (left multiplication), witnessed by
`c = 𝟙`, `a ↦ a ⊗ 𝟙 ≅ a`. Catches a definition asking the equivalence for every `c` (false for
`ℕ` acting on itself, `a ↦ a + 1`), and one with a missing `∃`.
Catalogue: rt-def-torsor-picard-category. -/
theorem isTorsor_self (A : Type*) [Category A] [MonoidalCategory A] : IsTorsor A A := by
  refine ⟨𝟙_ A, ?_⟩
  exact Functor.isEquivalence_of_iso (rightUnitorNatIso A).symm

/-- Test, concrete: `Type` is a torsor over itself under `×`.
Catalogue: rt-def-torsor-picard-category. -/
theorem isTorsor_types :
    IsTorsor (Type u) (Type u) :=
  isTorsor_self (Type u)

/-- Degenerate case: the empty category is not a torsor (a torsor has an object `c`). Catches a
definition quantifying over all `c` (vacuous on the empty category).
Catalogue: rt-def-torsor-picard-category. -/
theorem not_isTorsor_of_isEmpty (V D : Type*)
    [Category V] [MonoidalCategory V] [Category D]
    [MonoidalLeftAction V D] [IsEmpty D] : ¬ IsTorsor V D := by
  rintro ⟨d, -⟩
  exact IsEmpty.false d

/-- The trivial action of `Discrete PUnit` on `Discrete Bool` (`_ ⊙ₗ d = d`). -/
instance trivialActionDiscreteBool :
    MonoidalLeftAction (Discrete PUnit) (Discrete Bool) where
  actionObj _ x := x
  actionHomLeft _ x := 𝟙 x
  actionHomRight _ _ _ φ := φ
  actionAssocIso _ _ x := Iso.refl x
  actionUnitIso x := Iso.refl x

/-- Non-instance: under the trivial action of `Discrete PUnit` on `Discrete Bool`, each
`actionRight _ c` is constant at `c`, so it misses `!c` and is not essentially surjective:
`Discrete Bool` is a nonempty module category that is not a torsor. Catches
`IsTorsor A C := Nonempty C`, and a definition asking `actionRight` only to be full and
faithful (it is both here).
Catalogue: rt-def-torsor-picard-category. -/
theorem not_isTorsor_discreteBool :
    ¬ IsTorsor (Discrete PUnit) (Discrete Bool) := by
  rintro ⟨c, hc⟩
  have i := (actionRight (Discrete PUnit) c).objObjPreimageIso ⟨!c.as⟩
  have key : c.as = !c.as := Discrete.eq_of_hom i.hom
  exact absurd key.symm (Bool.not_ne_self c.as)

end MonoidalLeftAction.Sanity
end CategoryTheory.MonoidalCategory

namespace CategoryTheory
namespace Over.Sanity

variable {D : Type u} [Category.{v} D] [HasPullbacks D]

/-- The map `∅ → pt` of types. -/
abbrev emptyToUnit :
    (PEmpty.{1} : Type) ⟶ (PUnit.{1} : Type) :=
  TypeCat.ofHom PEmpty.elim

/-- Agreement with `Over.pullback`: `Res(Z)(S)` is the set of maps `S ×_{X₂} X₁ → Z` over `X₁`.
Catches a restriction computed by pushing `Z` forward (`Over.map`) instead of pulling `S` back.
Catalogue: rt-con-weil-restriction-scalars. -/
theorem weilRestriction_obj_eq {A B : D} (g : A ⟶ B) (W : Over A) (T : Over B) :
    (weilRestriction g W).obj (op T) = ((Over.pullback g).obj T ⟶ W) := by
  rfl

/-- Characterisation: restriction along the identity is the functor of points of `Z`.
Catalogue: rt-con-weil-restriction-scalars. -/
theorem weilRestriction_id {A : D} (W T : Over A) :
    Nonempty ((weilRestriction (𝟙 A) W).obj (op T) ≃ (T ⟶ W)) :=
  ⟨Iso.homCongr (Over.pullbackId.app T) (Iso.refl W)⟩

/-- Degenerate case: restriction along `∅ → pt` has exactly one point over `pt`, whatever `Z`
(`S ×_{pt} ∅ = ∅`). Catches the pushforward `Hom_{pt}(S, f_! Z)`, which is empty here.
Catalogue: rt-con-weil-restriction-scalars. -/
theorem card_weilRestriction_empty : Nat.card ((weilRestriction emptyToUnit
    (Over.mk (𝟙 (PEmpty.{1} : Type)))).obj (op <| Over.mk <| 𝟙 (PUnit.{1} : Type))) = 1 := by
  let F := (Over.pullback emptyToUnit).obj
    (Over.mk (𝟙 (PUnit.{1} : Type)))
  change Nat.card (F ⟶ Over.mk (𝟙 (PEmpty.{1} : Type))) = 1
  have hne : Nonempty (F ⟶ Over.mk (𝟙 (PEmpty.{1} : Type))) :=
    ⟨Over.homMk (TypeCat.ofHom fun x => PEmpty.elim (F.hom x))
      (by ext x; exact PEmpty.elim (F.hom x))⟩
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun φ ψ => ?_⟩, hne⟩
  ext x
  exact PEmpty.elim (F.hom x)

/-- Agreement with the scheme-level carrier `AlgebraicGeometry.Scheme.weilRestriction`
(nt-con-weil-restriction-of-scalars-2, a variant of this construction): at `C = Scheme` it is this
construction, by definition. Catches a drift between the two carriers (the pushforward `Over.map` fails it).
Catalogue: rt-con-weil-restriction-scalars. -/
theorem scheme_weilRestriction_eq {T T' : AlgebraicGeometry.Scheme.{u}}
    (g : T' ⟶ T) (W : Over T') :
    AlgebraicGeometry.Scheme.weilRestriction g W = weilRestriction g W := by
  rfl

attribute [local instance]
  Over.cartesianMonoidalCategory

/-- Agreement with `Over.pullback`: the underlying set of the induced group at `S` is
`G₀(S ×_{X₂} X₁)`. Catches a carrier forgetting `G₀` (a constant group).
Catalogue: rt-con-induced-group-scheme-via-weil-restriction. -/
theorem weilRestrictionGrp_obj {A B : D} (g : A ⟶ B) (M : Over A) [GrpObj M] (T : Over B) :
    ((weilRestrictionGrp g M).obj (op T) : Type v) = ((Over.pullback g).obj T ⟶ M) := by
  rfl

/-- Test, concrete: for `G₀ = 𝟙` over `∅` (the trivial group), the induced group at `pt` along
`∅ → pt` is `G₀(∅)`, a single element: the product over an empty fibre.
Catalogue: rt-con-induced-group-scheme-via-weil-restriction. -/
theorem card_weilRestrictionGrp_empty : Nat.card ((weilRestrictionGrp emptyToUnit
    (𝟙_ (Over (PEmpty.{1} : Type)))).obj (op <| Over.mk <| 𝟙 (PUnit.{1} : Type))) = 1 := by
  let F := (Over.pullback emptyToUnit).obj
    (Over.mk (𝟙 (PUnit.{1} : Type)))
  change Nat.card (F ⟶ 𝟙_ (Over (PEmpty.{1} : Type))) = 1
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun φ ψ => ?_⟩, ⟨toUnit F⟩⟩
  ext x
  exact PEmpty.elim (F.hom x)

/-- The group `ℤ/2` (multiplicatively) as a group object in `Type`. -/
noncomputable abbrev grpZModTwo :
    Grp (Type) :=
  grpTypeEquivalenceGrp.inverse.obj <| GrpCat.of <| Multiplicative (ZMod 2)

/-- `Over.star Bool : Type ⥤ Over Bool` preserves finite products, hence is monoidal. -/
noncomputable instance monoidalStarBool :
    (Over.star Bool).Monoidal :=
  .ofChosenFiniteProducts _

/-- The constant group `Bool × ℤ/2 → Bool` over `Bool`. -/
noncomputable abbrev constZModTwo :
    Grp (Over Bool) :=
  (Over.star Bool).mapGrp.obj grpZModTwo

/-- The map `Bool → pt` of types. -/
abbrev boolToUnit :
    Bool ⟶ (PUnit.{1} : Type) :=
  TypeCat.ofHom fun _ => PUnit.unit

/-- Test, concrete: for the constant group `ℤ/2` over `Bool` and `f : Bool → pt`, the induced
group at `pt` is `G₀(Bool) = (ℤ/2)²`, of order `4`: the product over the two-point fibre. Catches
a constant trivial group (order `1`) and a restriction that ignores the fibre (order `2`).
Catalogue: rt-con-induced-group-scheme-via-weil-restriction. -/
theorem card_weilRestrictionGrp_bool : Nat.card ((weilRestrictionGrp boolToUnit
    constZModTwo.X).obj (op <| Over.mk <| 𝟙 (PUnit.{1} : Type))) = 4 := by
  let F := (Over.pullback boolToUnit).obj
    (Over.mk (𝟙 (PUnit.{1} : Type)))
  change Nat.card (F ⟶ (Over.star Bool).obj (Multiplicative (ZMod 2))) = 4
  -- the fibre product `pt ×_{pt} Bool` is `Bool`
  have fibre : F.left ≃ Bool := (Types.pullbackIsoPullback _ _).toEquiv.trans
    { toFun q := q.1.2
      invFun b := ⟨(PUnit.unit, b), rfl⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  -- maps over `Bool` into the constant group are plain maps into `ℤ/2`
  have hadj := Nat.card_congr
    ((Over.forgetAdjStar Bool).homEquiv F (Multiplicative (ZMod 2)))
  refine hadj.symm.trans ?_
  change Nat.card (F.left ⟶ Multiplicative (ZMod 2)) = 4
  rw [Nat.card_congr (TypeCat.homEquiv.trans (fibre.arrowCongr (Equiv.refl _)))]
  simp

/-- Characterisation (the group structure): along the identity, the induced group is the
group-valued functor of points `yonedaGrpObj G₀` of `G₀`, as presheaves of groups, so its
multiplication is that of `G₀`. Catches a constant group, and a carrier with a different law.
Catalogue: rt-con-induced-group-scheme-via-weil-restriction. -/
theorem weilRestrictionGrp_id {A : D} (M : Over A) [GrpObj M] :
    Nonempty (weilRestrictionGrp (𝟙 A) M ≅ yonedaGrpObj M) :=
  ⟨Functor.isoWhiskerRight (NatIso.op Over.pullbackId).symm (yonedaGrpObj M)⟩

end Over.Sanity
end CategoryTheory
