import Canon.ClassicalLanglands.BunBorel
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelRetraction
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Cocycle
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PointsHom
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The Borel group scheme as torus times unipotent radical

The retraction of the functions gives a homomorphism `π : B → T` of group schemes that is the
identity on `T` and trivial on `N`, with kernel `N` on points with values in every scheme. A map
from a `B`-torsor to a `T`-torsor induces it exactly when it is equivariant along `π`.

## Main definitions

* `HopfAlgebra.BorelTorus.borelProjection`: the map `B → T` of a retraction of the functions.

## Main results

* `HopfAlgebra.BorelTorus.existsUnique_radical_point`: its kernel is `N`.
* `HopfAlgebra.BorelTorus.exists_torus_mul_radical`: `B = T N` on points.
* `HopfAlgebra.BorelTorus.inducesTorusTorsor_iff`: induced torsors are equivariant maps.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj TensorProduct
open PositiveGradedBialgebra PositiveGradedBialgebra.Generators

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}

instance isMonHom_torusInclusion : IsMonHom P.torusInclusion :=
  isMonHom_algHomEquivSpec P.torusRestriction

instance isMonHom_radicalInclusion : IsMonHom P.radicalInclusion :=
  isMonHom_algHomEquivSpec P.radicalRestriction

/-- The morphism `B → T` of a map of the functions of `T` to those of `B`. -/
def borelProjection (r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel) :
    P.borelGroup ⟶ P.torusGroup :=
  algHomEquivSpec (r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel)

variable {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel}

instance isMonHom_borelProjection : IsMonHom (borelProjection r) :=
  isMonHom_algHomEquivSpec r

/-- The projection is the identity on the torus. -/
theorem torusInclusion_borelProjection (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) :
    P.torusInclusion ≫ borelProjection r = 𝟙 P.torusGroup := by
  let t : Multiplicative X →* AddMonoidAlgebra k X := AddMonoidAlgebra.of k X
  have hb : subgroupPoints P.borel (Points.ofAlgHom k _
      (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k X)) =
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t *
        subgroupPoints P.radical (1 : Points k (H ⧸ P.radical) (AddMonoidAlgebra k X)) := by
    rw [map_one, mul_one]
    refine Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))
    have : AddMonoidAlgebra.lift k (AddMonoidAlgebra k X) X t = AlgHom.id k _ :=
      algHom_ext_single fun x => by simp [t]
    change (P.torus : H →ₐ[k] AddMonoidAlgebra k X) a =
      AddMonoidAlgebra.lift k (AddMonoidAlgebra k X) X t
        ((P.torus : H →ₐ[k] AddMonoidAlgebra k X) a)
    rw [this]
    rfl
  refine (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec ?_).trans
    algHomEquivSpec_id)
  refine algHom_ext_single fun x => ?_
  exact (P.pointHom_eq_lift (r := (r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel)) hr hb _).trans
    (by simp [t])

/-- The projection is trivial on the unipotent radical. -/
theorem radicalInclusion_borelProjection (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) :
    P.radicalInclusion ≫ borelProjection r = 1 := by
  have hb : subgroupPoints P.borel (Points.ofAlgHom k _
      (P.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical)) =
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
          (1 : Multiplicative X →* H ⧸ P.radical) *
        subgroupPoints P.radical (universalPoint k (H ⧸ P.radical)) := by
    rw [torusPoint_one, one_mul]
    exact Units.ext (WithConv.ext (AlgHom.ext fun a => rfl))
  refine (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec ?_).trans
    algHomEquivSpec_one)
  refine algHom_ext_single fun x => ?_
  exact (P.pointHom_eq_lift (r := (r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel)) hr hb _).trans
    (by simp)

/-- The inclusion of the radical is a monomorphism. -/
theorem radicalInclusion_cancel {D : Over (Spec (CommRingCat.of k))}
    {n n' : D ⟶ P.radicalGroup} (h : n ≫ P.radicalInclusion = n' ≫ P.radicalInclusion) :
    n = n' := by
  have : IsClosedImmersion P.radicalInclusion.left :=
    IsClosedImmersion.spec_of_surjective _ fun a => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨Ideal.Quotient.mk P.borel b, rfl⟩
  exact Over.OverMorphism.ext ((cancel_mono P.radicalInclusion.left).1
    (congrArg CommaMorphism.left h))

/-- The Borel group is the torus times the radical, universally. -/
theorem exists_radical_universal (hinj : Function.Injective P.productHom)
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) :
    ∃ ν : P.borelGroup ⟶ P.radicalGroup,
      𝟙 P.borelGroup = (borelProjection r ≫ P.torusInclusion) * (ν ≫ P.radicalInclusion) := by
  obtain ⟨n, hn⟩ := P.exists_subgroupPoints_mul_eq hinj
    (r := (r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel)) hr (universalPoint k (H ⧸ P.borel))
  refine ⟨algHomEquivSpec (pointHom n), ?_⟩
  rw [borelProjection]
  refine algHomEquivSpec_id.symm.trans ((congrArg algHomEquivSpec ?_).trans
    ((algHomEquivSpec_mul
      (WithConv.toConv ((r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel).comp
        (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k X)))
      (WithConv.toConv ((pointHom n).comp
        (P.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical)))).trans
      (congrArg₂ (· * ·) (algHomEquivSpec_comp _ _) (algHomEquivSpec_comp _ _))))
  refine AlgHom.ext fun a => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have e := congrArg (fun q : Points k H (H ⧸ P.borel) => pointHom q a) hn
  refine e.trans ?_
  rw [pointHom_mul]
  refine (Eq.trans ?_ (AlgHom.convMul_apply _ _ _).symm)
  rw [show Coalgebra.comul (R := k) (Ideal.Quotient.mk P.borel a) = TensorProduct.map
    (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom.toLinearMap
    (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom.toLinearMap (Coalgebra.comul a) from
      (CoalgHomClass.map_comp_comul_apply (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) a).symm]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    have ht : AddMonoidAlgebra.lift k (H ⧸ P.borel) X
        ((((pointHom (universalPoint k (H ⧸ P.borel))).comp
          (r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel)) : AddMonoidAlgebra k X →* H ⧸ P.borel).comp
            (AddMonoidAlgebra.of k X)) = (r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel) :=
      algHom_ext_single fun z => by simp [pointHom, universalPoint]
    change AddMonoidAlgebra.lift k (H ⧸ P.borel) X _ ((P.torus : H →ₐ[k] _) x) * _ = _
    rw [ht]
    rfl

variable (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
include hinj hr

/-- The points of the kernel of the projection are those of the radical. -/
theorem existsUnique_radical_point {D : Over (Spec (CommRingCat.of k))} (b : D ⟶ P.borelGroup)
    (hb : b ≫ borelProjection r = 1) :
    ∃! n : D ⟶ P.radicalGroup, n ≫ P.radicalInclusion = b := by
  obtain ⟨ν, hν⟩ := exists_radical_universal hinj hr
  have h : (b ≫ ν) ≫ P.radicalInclusion = b := by
    have := congrArg (b ≫ ·) hν
    simp only [Category.comp_id, MonObj.comp_mul, reassoc_of% hb, MonObj.one_comp, one_mul] at this
    rw [Category.assoc]
    exact this.symm
  exact ⟨b ≫ ν, h, fun n hn => radicalInclusion_cancel (hn.trans h.symm)⟩

/-- `B = T N` on points. -/
theorem exists_torus_mul_radical {D : Over (Spec (CommRingCat.of k))} (b : D ⟶ P.borelGroup) :
    ∃ (τ : D ⟶ P.torusGroup) (n : D ⟶ P.radicalGroup),
      b = (τ ≫ P.torusInclusion) * (n ≫ P.radicalInclusion) := by
  obtain ⟨ν, hν⟩ := exists_radical_universal hinj hr
  refine ⟨b ≫ borelProjection r, b ≫ ν, ?_⟩
  have := congrArg (b ≫ ·) hν
  simp only [Category.comp_id, MonObj.comp_mul] at this
  rw [Category.assoc, Category.assoc]
  exact this

/-- A map to a `T`-torsor induces it exactly when it is equivariant along the projection. -/
theorem inducesTorusTorsor_iff {Y Y' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y}
    {E : SchemeTorsor P.borelGroup Y'} {F : SchemeTorsor P.torusGroup Y} {h : E.tot ⟶ F.tot} :
    InducesTorusTorsor q E F h ↔ h ≫ F.proj = E.proj ≫ q ∧
      E.act ≫ h =
        lift (fst E.tot P.borelGroup ≫ h) (snd E.tot P.borelGroup ≫ borelProjection r) ≫ F.act := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    have hT : ∀ {S : Over (Spec (CommRingCat.of k))} (x : S ⟶ E.tot) (τ : S ⟶ P.torusGroup),
        lift x (τ ≫ P.torusInclusion) ≫ E.act ≫ h = lift (x ≫ h) τ ≫ F.act := fun x τ => by
      have := lift x τ ≫= h2
      simpa [comp_lift_assoc] using this
    have hN : ∀ {S : Over (Spec (CommRingCat.of k))} (x : S ⟶ E.tot) (n : S ⟶ P.radicalGroup),
        lift x (n ≫ P.radicalInclusion) ≫ E.act ≫ h = x ≫ h := fun x n => by
      have := lift x n ≫= h3
      simpa [comp_lift_assoc] using this
    obtain ⟨τ, n, hb⟩ := exists_torus_mul_radical hinj hr (snd E.tot P.borelGroup)
    have hτ : snd E.tot P.borelGroup ≫ borelProjection r = τ := by
      rw [hb, MonObj.mul_comp, Category.assoc, Category.assoc, torusInclusion_borelProjection hr,
        radicalInclusion_borelProjection hr, Category.comp_id, MonObj.comp_one, mul_one]
    rw [hτ]
    conv_lhs => rw [← Category.id_comp (E.act ≫ h), ← lift_fst_snd, hb,
      ← Category.assoc, E.action.act_mul, Category.assoc]
    rw [hN, Category.assoc, hT]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_⟩
    · rw [h2, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc,
        torusInclusion_borelProjection hr, Category.comp_id]
    · rw [h2, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc,
        radicalInclusion_borelProjection hr, MonObj.comp_one, F.action.act_one_point]

end HopfAlgebra.BorelTorus
