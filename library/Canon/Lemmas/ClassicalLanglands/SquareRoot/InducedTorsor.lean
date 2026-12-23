/-
Associated bundles along the torsors induced from a Borel subgroup.
-/
import Canon.ClassicalLanglands.AdjointComodule
import Canon.ClassicalLanglands.BunBorel
import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusProduct
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedIdentity
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorVectorBundle
import Canon.Lemmas.Comodule.Inflation

/-!
# Associated bundles along torsors induced from a Borel subgroup

Let `h : E → F` exhibit the `G`-torsor, or the `T`-torsor, induced from a `B`-torsor. It is
equivariant through `B → G`, respectively through `T × N → B` and `T × N → T`, so it satisfies
the hypothesis of the comparison of bundles along induced maps. Here `T × N` stands for its
algebra of functions, and the representations of `B` trivial on `N` are those it can compare.

## Main results

* `HopfAlgebra.BorelTorus.InducesGroupTorsor.changeFactor_comp`
* `HopfAlgebra.BorelTorus.InducesTorusTorsor.changeFactor_comp`
* `HopfAlgebra.BorelTorus.lTensor_torusRadical_coact`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands WithConv
open scoped TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H H' C : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing C] [Algebra k C] {Y Y' : Over (Spec (CommRingCat.of k))}
  (E : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y')
  (F : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)
  (q : Y' ⟶ Y) (h : E.tot ⟶ F.tot) (hq : h ≫ F.proj = E.proj ≫ q)
  (μ : H' →ₐ[k] C) (ν : H →ₐ[k] C)

/-- An equivariance of a map of torsors through `μ` and `ν`, on the actions as morphisms of
schemes. -/
theorem changeFactor_comp_schemeAct
    (he : lift (fst E.tot _) (snd E.tot _ ≫ algHomEquivSpec μ) ≫ E.act ≫ h =
      lift (fst E.tot _ ≫ h) (snd E.tot _ ≫ algHomEquivSpec ν) ≫ F.act) :
    changeFactor (E.proj.left ≫ Y'.hom) μ ≫ E.schemeAct ≫ h.left =
      inducedProductMap Y.hom Y'.hom F.proj.left E.proj.left q.left (Over.w q) h.left
        (congrArg CommaMorphism.left hq) ν ≫ F.schemeAct := by
  let e := (Limits.pullback.congrHom (Over.w E.proj)
    (rfl : Spec.map (CommRingCat.ofHom (algebraMap k C)) = _)).hom
  have h' : e ≫ (lift (fst E.tot _) (snd E.tot _ ≫ algHomEquivSpec μ)).left ≫ E.act.left ≫ h.left =
      e ≫ (lift (fst E.tot _ ≫ h) (snd E.tot _ ≫ algHomEquivSpec ν)).left ≫ F.act.left :=
    congrArg (e ≫ ·) ((congrArg CommaMorphism.left he : _))
  let e₁ := (Limits.pullback.congrHom (Over.w E.proj)
    (rfl : Spec.map (CommRingCat.ofHom (algebraMap k H')) = _)).hom
  let e₂ := (Limits.pullback.congrHom (Over.w F.proj)
    (rfl : Spec.map (CommRingCat.ofHom (algebraMap k H)) = _)).hom
  have hl : changeFactor (E.proj.left ≫ Y'.hom) μ ≫ e₁ =
      e ≫ (lift (fst E.tot _) (snd E.tot _ ≫ algHomEquivSpec μ)).left := by
    apply Limits.pullback.hom_ext
    · refine ((Category.assoc _ _ _).trans ((congrArg _ ((pullback.lift_fst _ _ _).trans
        (Category.comp_id _))).trans (changeFactor_fst _ μ))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (e ≫ ·) (congrArg (·.left) (lift_fst (fst E.tot ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k)))) (snd E.tot ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k))) ≫ algHomEquivSpec μ))))).symm
      exact ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm
    · refine ((Category.assoc _ _ _).trans ((congrArg _ ((pullback.lift_snd _ _ _).trans
        (Category.comp_id _))).trans (changeFactor_snd _ μ))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (e ≫ ·) (congrArg (·.left) (lift_snd (fst E.tot ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k)))) (snd E.tot ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k))) ≫ algHomEquivSpec μ))))).symm
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))).symm
  have hr : inducedProductMap Y.hom Y'.hom F.proj.left E.proj.left q.left (Over.w q) h.left
        (congrArg CommaMorphism.left hq) ν ≫ e₂ =
      e ≫ (lift (fst E.tot _ ≫ h) (snd E.tot _ ≫ algHomEquivSpec ν)).left := by
    apply Limits.pullback.hom_ext
    · refine ((Category.assoc _ _ _).trans ((congrArg _ ((pullback.lift_fst _ _ _).trans
        (Category.comp_id _))).trans (pullback.lift_fst _ _ _))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (e ≫ ·) (congrArg (·.left) (lift_fst (fst E.tot ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k))) ≫ h) (snd E.tot ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k))) ≫ algHomEquivSpec ν))))).symm
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))).symm
    · refine ((Category.assoc _ _ _).trans ((congrArg _ ((pullback.lift_snd _ _ _).trans
        (Category.comp_id _))).trans (pullback.lift_snd _ _ _))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (e ≫ ·) (congrArg (·.left) (lift_snd (fst E.tot ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k))) ≫ h) (snd E.tot ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k))) ≫ algHomEquivSpec ν))))).symm
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))).symm
  exact (congrArg (changeFactor (E.proj.left ≫ Y'.hom) μ ≫ ·) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E.act.left ≫ h.left) hl).trans
      ((Category.assoc _ _ _).trans (h'.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ F.act.left) hr.symm).trans (Category.assoc _ _ _)))))))

end AlgebraicGeometry.SchemeTorsor

namespace HopfAlgebra.BorelTorus

open scoped MonObj

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {Y Y' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y}

/-- The action through `B → G` of a map that exhibits the induced `G`-torsor. -/
theorem InducesGroupTorsor.changeFactor_comp {E : SchemeTorsor P.borelGroup Y'}
    {F : SchemeTorsor P.ambientGroup Y} {h : E.tot ⟶ F.tot} (hh : InducesGroupTorsor q E F h) :
    changeFactor (E.proj.left ≫ Y'.hom) (AlgHom.id k (H ⧸ P.borel)) ≫ E.schemeAct ≫ h.left =
      inducedProductMap Y.hom Y'.hom F.proj.left E.proj.left q.left (Over.w q) h.left
        (congrArg CommaMorphism.left hh.comp_proj) (Ideal.Quotient.mkₐ k P.borel) ≫ F.schemeAct := by
  refine E.changeFactor_comp_schemeAct F q h hh.comp_proj _ _ ?_
  rw [algHomEquivSpec_id, Category.comp_id, lift_fst_snd, Category.id_comp]
  exact hh.equivariant

variable (P)

/-- Functions on `B` restricted along the product `T × N → B`. -/
def torusRadical : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k X ⊗[k] (H ⧸ P.radical) :=
  (Algebra.TensorProduct.map (P.torusRestriction : _ →ₐ[k] AddMonoidAlgebra k X)
    (P.radicalRestriction : _ →ₐ[k] H ⧸ P.radical)).comp (Bialgebra.comulAlgHom k (H ⧸ P.borel))

/-- It is the product of the two inclusions in the group of points. -/
theorem toConv_torusRadical :
    toConv P.torusRadical =
      toConv (Algebra.TensorProduct.includeLeft.comp
          (P.torusRestriction : _ →ₐ[k] AddMonoidAlgebra k X)) *
        toConv ((Algebra.TensorProduct.includeRight (R := k) (A := AddMonoidAlgebra k X)).comp
          (P.radicalRestriction : _ →ₐ[k] H ⧸ P.radical)) := by
  refine WithConv.ofConv_injective (AlgHom.ext fun b ↦ ?_)
  rw [AlgHom.convMul_apply]
  simp only [torusRadical, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  induction Coalgebra.comul (R := k) b using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A representation of `B` trivial on `N` is, on `T × N`, its restriction to `T`. -/
theorem lTensor_torusRadical_coact (W : FDComod k (H ⧸ P.borel))
    (hW : ∀ w, P.radicalRestriction.toCoalgHom.toLinearMap.lTensor W (W.coact w) = w ⊗ₜ[k] 1)
    (w : W) :
    P.torusRadical.toLinearMap.lTensor W (W.coact w) =
      (Algebra.TensorProduct.includeLeft (R := k) (S := k)
          (B := H ⧸ P.radical)).toLinearMap.lTensor W
        ((W.restrict P.torusRestriction.toCoalgHom).coact w) :=
  (FDComod.map_comp_comul_coact P.torusRestriction P.radicalRestriction W hW w)

variable {P}

/-- The action through `T × N` of a map that exhibits the induced `T`-torsor. -/
theorem InducesTorusTorsor.changeFactor_comp {E : SchemeTorsor P.borelGroup Y'}
    {F : SchemeTorsor P.torusGroup Y} {h : E.tot ⟶ F.tot} (hh : InducesTorusTorsor q E F h) :
    changeFactor (E.proj.left ≫ Y'.hom) P.torusRadical ≫ E.schemeAct ≫ h.left =
      inducedProductMap Y.hom Y'.hom F.proj.left E.proj.left q.left (Over.w q) h.left
        (congrArg CommaMorphism.left hh.comp_proj)
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := H ⧸ P.radical)) ≫
          F.schemeAct := by
  refine E.changeFactor_comp_schemeAct F q h hh.comp_proj _ _ ?_
  let Q := (Spec (.of (AddMonoidAlgebra k X ⊗[k] (H ⧸ P.radical)))).asOver (Spec (.of k))
  let x : E.tot ⊗ Q ⟶ E.tot := fst _ _
  let t : E.tot ⊗ Q ⟶ P.torusGroup := snd _ _ ≫
    algHomEquivSpec (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := H ⧸ P.radical))
  let n : E.tot ⊗ Q ⟶ P.radicalGroup := snd _ _ ≫
    algHomEquivSpec (Algebra.TensorProduct.includeRight (R := k) (A := AddMonoidAlgebra k X))
  have hμ : snd E.tot Q ≫ algHomEquivSpec P.torusRadical =
      (t ≫ P.torusInclusion) * (n ≫ P.radicalInclusion) := by
    have e := algHomEquivSpec_mul
      (toConv (Algebra.TensorProduct.includeLeft.comp
        (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k X)))
      (toConv ((Algebra.TensorProduct.includeRight (R := k) (A := AddMonoidAlgebra k X)).comp
        (P.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical)))
    rw [← toConv_torusRadical] at e
    refine (congrArg (snd E.tot Q ≫ ·) e).trans ((MonObj.comp_mul _ _ _).trans ?_)
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp]
    simp only [t, n, Category.assoc]
    rfl
  rw [hμ]
  have h₁ := lift x t ≫= hh.torus_equivariant
  have h₂ := lift (lift x (t ≫ P.torusInclusion) ≫ E.act) n ≫= hh.radical_invariant
  simp only [comp_lift_assoc, lift_fst, lift_fst_assoc, lift_snd, lift_snd_assoc] at h₁ h₂
  rw [← Category.assoc, E.action.act_mul, Category.assoc, h₂, Category.assoc]
  exact h₁

end HopfAlgebra.BorelTorus
