/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.LoopQuotientSheaf
import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.DiscModuli
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.ClassicalLanglands.FppfPoints
import Canon.Lemmas.ClassicalLanglands.LoopExamples
import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.EtaleLocal
import Canon.Lemmas.ClassicalLanglands.TorusGrassmannian.SheafCocharacter
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.FormallySmooth
import Mathlib.Algebra.DualNumber

/-!
# Tests for the quotient sheaf `LG/L⁺G`

The class map is natural, locally onto, and the universal map out of the loops; at every algebra
its fibres are simply transitive orbits of the arcs, so it is an `L⁺G`-torsor, and its classes are
separated for all faithfully flat maps.  For a smooth group, and so for every group of finite type
in characteristic zero, the quotient is also the quotient for the fpqc topology; for a smooth group
over an infinite field its points lift to loops étale locally.  Loops are triples of a torsor on the
disc and its two trivialisations, and for a connected reductive group the quotient is the moduli of
the pairs without the second one, and it is formally smooth.  The loops act on the quotient; for a
torus its points at reduced algebras are the cocharacters, and for `𝔾ₘ` it is not reduced.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  HopfAlgebra

namespace AlgebraicGeometry.LoopQuotientSheafTests

/-- The quotient is a sheaf for the fppf topology. -/
theorem isSheaf (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    Presheaf.IsSheaf (affineFppfTopology (CommRingCat.of k)) (loopQuotientSheaf k H).obj :=
  (loopQuotientSheaf k H).property

/-- The class of a loop does not change under right multiplication by an arc. -/
theorem point_mul_arc (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    (R : CommAlgCat.{u} k) (g : LoopGroup k H R) (h : ArcGroup k H R) :
    loopQuotientPoint k H R (g * ArcGroup.toLoopGroup k H R h) = loopQuotientPoint k H R g := by
  simp only [loopQuotientPoint, AffineGrassmannian.ofLoop]
  rw [QuotientGroup.mk_mul_of_mem g (MonoidHom.mem_range.2 ⟨h, rfl⟩)]

/-- The classes of loops are natural in the algebra. -/
theorem point_map (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (g : LoopGroup k H R) :
    (loopQuotient k H).map φ (loopQuotientPoint k H R g) =
      loopQuotientPoint k H R' ((loopGroupPresheaf k H).map φ g) :=
  (NatTrans.naturality_apply (toSheafify (affineFppfTopology (CommRingCat.of k))
    (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})) φ.op.op
      (ULift.up (AffineGrassmannian.ofLoop k H R g) :
        ULift.{u + 1} (AffineGrassmannian k H R))).symm

/-- Every point is, on an fppf covering, the class of a loop. -/
theorem locally_exists_point (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    (R : CommAlgCat.{u} k) (x : (loopQuotient k H).obj R) :
    ∃ S ∈ affineFppfTopology (CommRingCat.of k) (op R),
      ∀ ⦃R' : CommAlgCat.{u} k⦄ (φ : R ⟶ R'), S φ.op →
        ∃ g, loopQuotientPoint k H R' g = (loopQuotient k H).map φ x := by
  refine ⟨_, Presheaf.imageSieve_mem (affineFppfTopology (CommRingCat.of k))
    (toSheafify _ (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})) x,
    fun R' φ h => ?_⟩
  obtain ⟨⟨c⟩, hc⟩ := h
  induction c using QuotientGroup.induction_on with
  | H g => exact ⟨g, hc⟩

/-- Natural functions of loops that do not see arcs on the right extend in exactly one way to
the quotient, for values in an fppf sheaf. -/
theorem existsUnique_lift (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    (F : Sheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1)))
    (η : ∀ R : CommAlgCat.{u} k, LoopGroup k H R → F.obj.obj (op (op R)))
    (hnat : ∀ {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (g : LoopGroup k H R),
      F.obj.map φ.op.op (η R g) = η R' ((loopGroupPresheaf k H).map φ g))
    (hinv : ∀ (R : CommAlgCat.{u} k) (g : LoopGroup k H R) (h : ArcGroup k H R),
      η R (g * ArcGroup.toLoopGroup k H R h) = η R g) :
    ∃! θ : (loopQuotientSheaf k H).obj ⟶ F.obj,
      ∀ R g, θ.app (op (op R)) (loopQuotientPoint k H R g) = η R g := by
  let η' : (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1}) ⟶ F.obj :=
    { app := fun T => TypeCat.ofHom fun c : ULift (AffineGrassmannian k H
          (T.unop.unop : CommAlgCat k)) => Quotient.liftOn' c.down (η T.unop.unop)
        fun g g' hg => by
          obtain ⟨h, hh⟩ := QuotientGroup.leftRel_apply.1 hg
          rw [← hinv T.unop.unop g h, hh, mul_inv_cancel_left]
      naturality := fun T T' f => by
        ext c
        obtain ⟨c⟩ := c
        induction c using Quotient.inductionOn' with
        | h g => exact (hnat f.unop.unop g).symm }
  have key := fun R g => congrArg
    (fun q : (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1}) ⟶ F.obj =>
      q.app (op (op R)) (ULift.up (AffineGrassmannian.ofLoop k H R g)))
    (toSheafify_sheafifyLift (affineFppfTopology (CommRingCat.of k)) η' F.property)
  refine ⟨sheafifyLift _ η' F.property, key, fun θ hθ => ?_⟩
  refine sheafifyLift_unique _ η' F.property θ ?_
  ext T c
  obtain ⟨c⟩ := c
  induction c using Quotient.inductionOn' with
  | h g => exact hθ T.unop.unop g

/-- **The torsor `LG → LG/L⁺G`**: at every algebra two loops with one class differ by exactly one
arc, and every point has a lift on an fppf covering. -/
theorem arcs_torsor (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    (R : CommAlgCat.{u} k) :
    (∀ g g' : LoopGroup k H R, loopQuotientPoint k H R g = loopQuotientPoint k H R g' ↔
      ∃! a : ArcGroup k H R, g * ArcGroup.toLoopGroup k H R a = g') ∧
    ∀ x : (loopQuotient k H).obj R, ∃ S ∈ affineFppfTopology (CommRingCat.of k) (op R),
      ∀ ⦃R' : CommAlgCat.{u} k⦄ (φ : R ⟶ R'), S φ.op →
        ∃ g, loopQuotientPoint k H R' g = (loopQuotient k H).map φ x := by
  refine ⟨fun g g' => ⟨fun h => existsUnique_arc_of_loopQuotientPoint_eq k H R h, ?_⟩,
    locally_exists_point k H R⟩
  rintro ⟨a, rfl, -⟩
  exact (point_mul_arc k H R g a).symm

/-- **Étale local sections**: for a smooth group over an infinite field every point of the quotient
is the class of a loop after an étale covering. -/
theorem exists_etale_point (k H : Type u) [Field k] [Infinite k] [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] (R : CommAlgCat.{u} k) (x : (loopQuotient k H).obj R) :
    ∃ (R' : CommAlgCat.{u} k) (φ : R ⟶ R') (g : LoopGroup k H R'),
      φ.hom.toRingHom.Etale ∧ φ.hom.toRingHom.FaithfullyFlat ∧
        (loopQuotient k H).map φ x = loopQuotientPoint k H R' g :=
  exists_etale_map_eq_loopQuotientPoint x

/-- Classes of loops that agree after any faithfully flat extension, of finite presentation or
not, agree, as they do in the fpqc quotient. -/
theorem point_fpqc_separated (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    {R T : CommAlgCat.{u} k} (φ : R ⟶ T) (hφ : φ.hom.toRingHom.FaithfullyFlat)
    (g g' : LoopGroup k H R)
    (h : (loopQuotient k H).map φ (loopQuotientPoint k H R g) =
      (loopQuotient k H).map φ (loopQuotientPoint k H R g')) :
    loopQuotientPoint k H R g = loopQuotientPoint k H R g' :=
  loopQuotientPoint_injective_of_faithfullyFlat k H R φ hφ h

/-- **The fpqc quotient**: for a smooth group the quotient is a sheaf for the fpqc topology, and
natural functions of loops that do not see arcs on the right extend in exactly one way to it, for
values in any fpqc sheaf. -/
theorem isFpqcQuotient (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] :
    Presheaf.IsSheaf (affineFpqcTopology (CommRingCat.of k)) (loopQuotientSheaf k H).obj ∧
    ∀ (F : Sheaf (affineFpqcTopology (CommRingCat.of k)) (Type (u + 1)))
      (η : ∀ R : CommAlgCat.{u} k, LoopGroup k H R → F.obj.obj (op (op R))),
      (∀ {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (g : LoopGroup k H R),
        F.obj.map φ.op.op (η R g) = η R' ((loopGroupPresheaf k H).map φ g)) →
      (∀ (R : CommAlgCat.{u} k) (g : LoopGroup k H R) (h : ArcGroup k H R),
        η R (g * ArcGroup.toLoopGroup k H R h) = η R g) →
      ∃! θ : (loopQuotientSheaf k H).obj ⟶ F.obj,
        ∀ R g, θ.app (op (op R)) (loopQuotientPoint k H R g) = η R g :=
  ⟨(isSheaf_iff_isSheaf_of_type _ _).2 isSheaf_affineFpqcTopology_loopQuotientSheaf,
    fun F η hnat hinv => existsUnique_lift k H
      ⟨F.obj, (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _
        affineFppfTopology_le_affineFpqcTopology ((isSheaf_iff_isSheaf_of_type _ _).1 F.property))⟩
      η hnat hinv⟩

/-- **Characteristic zero**: an affine group of finite type over a field of characteristic zero is
smooth, so its quotient is a sheaf for the fpqc topology. -/
theorem isSheaf_fpqc_of_charZero (k H : Type u) [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] :
    Presheaf.IsSheaf (affineFpqcTopology (CommRingCat.of k)) (loopQuotientSheaf k H).obj :=
  have := smooth_of_finiteType_of_charZero k H
  (isFpqcQuotient k H).1

/-- **Loops as triples** `(E, β, ε)`: for a torsor `E` on the disc with a trivialisation `β` on the
punctured disc and a trivialisation `ε` on the disc there is exactly one loop that changes `ε` into
`β`, and `(E, β)` is the trivial torsor with this loop as its trivialisation. -/
theorem existsUnique_loop (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    (R : CommAlgCat.{u} k)
    (E : TrivialisedTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (puncturedDiscInclusion k R))
    (ε : discOver k R ⟶ E.torsor.tot) (hε : ε ≫ E.torsor.proj = 𝟙 _) :
    ∃! A : LoopGroup k H R,
      lift (puncturedDiscInclusion k R ≫ ε) (loopSection k H R A⁻¹) ≫ E.torsor.act = E.triv ∧
        loopTorsorClass k H R A = E.toClass := by
  obtain ⟨γ, hγ, huniq⟩ := FurtherNotions.LoopTests.existsUnique_act E.torsor
    (puncturedDiscInclusion k R ≫ ε) E.triv (by
      rw [Category.assoc, hε, E.triv_proj, Category.comp_id])
  have hsec : ∀ A : LoopGroup k H R, lift (puncturedDiscInclusion k R ≫ ε) (loopSection k H R A⁻¹) ≫
      E.torsor.act = E.triv → loopTorsorClass k H R A = E.toClass := fun A hA => by
    refine ((FurtherNotions.LoopTests.pullback_eq_ofSection_iff E (𝟙 _) (𝟙 _) (by simp) _).2
      ⟨ε, hε, hA.trans (Category.id_comp _).symm⟩).symm.trans (E.toClass.pullback_id _)
  let A : LoopGroup k H R := (Points.ofAlgHom k H (algHomEquivSpec.symm γ))⁻¹
  have hA : loopSection k H R A⁻¹ = γ := by
    rw [inv_inv]
    exact algHomEquivSpec.apply_symm_apply γ
  refine ⟨A, ⟨by rw [hA]; exact hγ, hsec A (by rw [hA]; exact hγ)⟩, fun A' hA' => ?_⟩
  have h := (huniq _ hA'.1).trans hA.symm
  exact inv_injective (Units.ext (WithConv.ofConv_injective (algHomEquivSpec.injective h)))

/-- **The projection `(E, β, ε) ↦ (E, β)`**: for a connected reductive group the quotient is the
moduli of torsors on the disc trivialised on the punctured disc, so that the class of a loop `A` is
the trivial torsor with the trivialisation `A`. -/
theorem exists_iso_torsorGrassmannian (k H : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    (hH : IsReductive k H) :
    ∃ θ : loopQuotient k H ≅
        torsorGrassmannian ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))),
      ∀ R A, θ.hom.app R (loopQuotientPoint k H R A) = loopTorsorClass k H R A := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨M⟩ := hH.nonempty_matrixModel
  obtain ⟨e, he⟩ := M.exists_loopQuotient_iso
  refine ⟨e ≪≫ M.torsorGrassmannianIso.symm, fun R A => ?_⟩
  have h : M.torsorGrassmannianIso.hom.app R (loopTorsorClass k H R A) =
      e.hom.app R (loopQuotientPoint k H R A) :=
    (congrArg (fun f : loopCosetFunctor k H ⋙ uliftFunctor.{u + 1} ⟶ _ =>
      f.app R (ULift.up (AffineGrassmannian.ofLoop k H R A)))
      M.cosetToTorsorGrassmannian_comp_iso).trans (he R A).symm
  refine (congrArg (M.torsorGrassmannianIso.inv.app R) h.symm).trans ?_
  exact (M.torsorGrassmannianIso.app R).hom_inv_id_apply _

/-- **Formal smoothness**: for a connected reductive group the points of the quotient lift along
nilpotent thickenings. -/
theorem map_surjective_of_isNilpotent (k H : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {R R₀ : CommAlgCat.{u} k} (φ : R ⟶ R₀) (hφ : Function.Surjective φ.hom)
    (hn : IsNilpotent (RingHom.ker φ.hom.toRingHom)) :
    Function.Surjective ((loopQuotient k H).map φ) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ν, hν⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨θ, -⟩ := exists_iso_torsorGrassmannian k H hH
  intro x₀
  obtain ⟨c, hc⟩ := torsorGrassmannian_map_surjective hν φ hφ hn (θ.hom.app R₀ x₀)
  refine ⟨θ.inv.app R c, ?_⟩
  rw [← NatTrans.naturality_apply, hc]
  exact (θ.app R₀).hom_inv_id_apply x₀

/-- **The action `LG × Gr → Gr`**: the loops act on the quotient in exactly one way that is
natural in the algebra and is left multiplication on classes. -/
theorem existsUnique_action (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    ∃! act : ∀ R : CommAlgCat.{u} k,
        LoopGroup k H R → (loopQuotient k H).obj R → (loopQuotient k H).obj R,
      (∀ R g x, act R g (loopQuotientPoint k H R x) = loopQuotientPoint k H R (g * x)) ∧
      (∀ (R T : CommAlgCat.{u} k) (φ : R ⟶ T) (g : LoopGroup k H R)
        (y : (loopQuotient k H).obj R), (loopQuotient k H).map φ (act R g y) =
          act T (loopBaseChange φ g) ((loopQuotient k H).map φ y)) ∧
      (∀ R g g' y, act R g (act R g' y) = act R (g * g') y) ∧ ∀ R y, act R 1 y = y := by
  refine ⟨fun R g y => loopSMul g y, ⟨fun R g x => loopSMul_point g x,
    fun R T φ g y => loopSMul_baseChange φ g y, fun R g g' y => loopSMul_mul g g' y,
    fun R y => loopSMul_one y⟩, ?_⟩
  rintro act ⟨hpt, hnat, -, -⟩
  funext R g y
  obtain ⟨S, hS, h⟩ := exists_cover_loopQuotientPoint y
  refine loopQuotient_ext_of_cover hS fun T φ hφ => ?_
  obtain ⟨x, hx⟩ := h T φ hφ
  rw [hnat, loopSMul_baseChange, hx, hpt, loopSMul_point]

open scoped DualNumber in
/-- For `𝔾ₘ` the loop `1 + ε t⁻¹` over the dual numbers has a class other than the base point, so
the quotient is not reduced. -/
theorem gm_exists_nilpotent_point (F : Type u) [Field F] : ∃ u : (LaurentSeries F[ε])ˣ,
    (u : LaurentSeries F[ε]) = 1 + HahnSeries.single (-1) ε ∧
      loopQuotientPoint F (LaurentPolynomial F) (CommAlgCat.of F F[ε])
          (gmPointOfUnit F (LaurentSeries F[ε]) u) ≠
        loopQuotientPoint F (LaurentPolynomial F) (CommAlgCat.of F F[ε]) 1 := by
  have hε : (HahnSeries.single (-1) ε * HahnSeries.single (-1) ε : LaurentSeries F[ε]) = 0 := by
    rw [HahnSeries.single_mul_single, DualNumber.eps_mul_eps, map_zero]
  refine ⟨⟨1 + HahnSeries.single (-1) ε, 1 - HahnSeries.single (-1) ε, by linear_combination -hε,
    by linear_combination -hε⟩, rfl, fun h => ?_⟩
  obtain ⟨a, ha⟩ := (loopQuotientPoint_eq_iff F (LaurentPolynomial F) _ _ _).1 h.symm
  rw [inv_one, one_mul] at ha
  have h2 := congrArg (fun g => (gmPointValue F (LaurentSeries F[ε]) g :
    LaurentSeries F[ε]).coeff (-1)) ha
  simp only [gmPointValue_gmPointOfUnit] at h2
  change (HahnSeries.ofPowerSeries ℤ F[ε]
    (gmPointValue F (PowerSeries F[ε]) a : PowerSeries F[ε])).coeff (-1) =
      (1 + HahnSeries.single (-1) ε : LaurentSeries F[ε]).coeff (-1) at h2
  rw [PowerSeries.coeff_coe, if_pos (by omega), HahnSeries.coeff_add, HahnSeries.coeff_single_same,
    HahnSeries.coeff_one, if_neg (by omega), zero_add] at h2
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h2.symm)

/-- For a torus, at every algebra, loops have one class exactly when they differ by an arc. -/
theorem torus_point_eq_iff (k X : Type u) [CommRing k] [AddCommGroup X] (R : CommAlgCat.{u} k)
    (g g' : LoopGroup k (AddMonoidAlgebra k X) R) :
    loopQuotientPoint k _ R g = loopQuotientPoint k _ R g' ↔
      g⁻¹ * g' ∈ (ArcGroup.toLoopGroup k (AddMonoidAlgebra k X) R).range :=
  loopQuotientPoint_torus_eq_iff k X R

/-- For a torus the points at a reduced algebra are the locally constant functions on its spectrum
with values in the cocharacters, and the class of the loop `t^λ` is the constant function `λ`. -/
theorem torus_exists_equiv (k X : Type u) [CommRing k] [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (R : CommAlgCat.{u} k) [_root_.IsReduced R] :
    ∃ e : (loopQuotient k (AddMonoidAlgebra k X)).obj R ≃
        LocallyConstant (PrimeSpectrum R) (X →+ ℤ),
      ∀ lam, e (loopQuotientPoint k _ R (tPowLoop k R lam)) = LocallyConstant.const _ lam :=
  ⟨torusQuotientEquiv k X R, torusQuotientEquiv_tPow k R⟩

variable (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]

/-- Over an algebraically closed field the quotient has the cosets as its points. -/
theorem point_eq_iff (g g' : LoopGroup k H k) :
    loopQuotientPoint k H (CommAlgCat.of k k) g = loopQuotientPoint k H (CommAlgCat.of k k) g' ↔
      g⁻¹ * g' ∈ (ArcGroup.toLoopGroup k H k).range := by
  rw [← QuotientGroup.eq]
  refine ⟨fun h => congrArg ULift.down ((bijective_toSheafify_app_point _).1 h), fun h => ?_⟩
  exact congrArg (fun x : AffineGrassmannian k H k =>
    (toSheafify (affineFppfTopology (CommRingCat.of k))
      (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})).app
      (op (op (CommAlgCat.of k k))) (ULift.up x)) h

/-- Every point over an algebraically closed field is the class of a loop. -/
theorem exists_point (x : (loopQuotient k H).obj (CommAlgCat.of k k)) :
    ∃ g, loopQuotientPoint k H (CommAlgCat.of k k) g = x := by
  obtain ⟨⟨c⟩, rfl⟩ := (bijective_toSheafify_app_point _).2 x
  induction c using QuotientGroup.induction_on with
  | H g => exact ⟨g, rfl⟩

/-- For `𝔾ₘ` the class of the loop `t` is not the base point. -/
theorem gm_point_ne :
    loopQuotientPoint k (LaurentPolynomial k) (CommAlgCat.of k k) (gmLoop k) ≠
      loopQuotientPoint k (LaurentPolynomial k) (CommAlgCat.of k k) 1 := fun h =>
  gmLoop_notMem_range k (by simpa using (point_eq_iff k _ _ _).1 h.symm)

end AlgebraicGeometry.LoopQuotientSheafTests

end
