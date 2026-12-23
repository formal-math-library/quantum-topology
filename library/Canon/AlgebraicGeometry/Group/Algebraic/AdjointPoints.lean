import Canon.AlgebraicGeometry.Group.Algebraic.Basic
import Canon.AlgebraicGeometry.Group.Reductive.RegularCentralizer

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace AlgebraicGroup

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The adjoint action on `R`-points, `Ad_R : G(R) → Aut(𝔤(R))`: `Ad_R(g)` is conjugation by the
image of `g` under `R → k[ε] ⊗ R`, `r ↦ 1 ⊗ r`, on the normal subgroup `𝔤(R)` of `G(k[ε] ⊗ R)`.
At `R = k`, `k` a field, it is the standing `adjoint` (`adjointAt_unit`); it is natural in `R`
(`adjointAt_naturality`).
Not claimed: `R`-linearity, or `Ad` as a morphism `G ⟶ GL_{Lie G}` (that needs
`𝔤(R) ≃ R ⊗_k 𝔤(k)`).
Wider than the print: `k` any commutative ring, `G` any group functor.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2, Lemma 8.2.1 to Remark 8.2.4
and following; Wernli, Lecture Notes on Spin Geometry, arXiv:1911.09766.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def adjointAt (R : CommAlgCat.{u} k) : G.obj R →* MulAut (lieAlgebraPoints G R) :=
  (@MulAut.conjNormal _ _ (lieAlgebraPoints G R) (MonoidHom.normal_ker _)).comp
    (G.map ((λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k k) ▷ R))).hom

/-- `Ad_R(g) x = g x g⁻¹` in `G(k[ε] ⊗ R)`, `g` read through `R → k[ε] ⊗ R`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2, Lemma 8.2.1 to Remark 8.2.4
and following; Wernli, Lecture Notes on Spin Geometry, arXiv:1911.09766.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointAt_val (R : CommAlgCat.{u} k) (g : G.obj R) (x : lieAlgebraPoints G R) :
    (adjointAt G R g x).1 =
      (G.map ((λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k k) ▷ R))).hom g *
        x.1 * ((G.map ((λ_ R).inv ≫
          (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k k) ▷ R))).hom g)⁻¹ :=
  rfl

/-- `Ad` commutes with base change: `f_*(Ad_R(g) x) = Ad_S(f(g)) (f_* x)` for `f : R → S`,
`f_*` the map of the standing functor `R ↦ 𝔤(R)`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2, Lemma 8.2.1 to Remark 8.2.4
and following; Wernli, Lecture Notes on Spin Geometry, arXiv:1911.09766.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointAt_naturality {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : G.obj R)
    (x : lieAlgebraPoints G R) :
    ((lieAlgebraFunctor G).map f).hom (adjointAt G R g x) =
      adjointAt G S ((G.map f).hom g) (((lieAlgebraFunctor G).map f).hom x) := by
  have hι : f ≫ (λ_ S).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k k) ▷ S) =
      ((λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k k) ▷ R)) ≫
        CommAlgCat.of k (DualNumber k) ◁ f := by
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whisker_exchange,
      Category.assoc]
  have hg := congrArg (fun φ => (G.map φ).hom g) hι
  simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at hg
  refine Subtype.ext ?_
  change (G.map (CommAlgCat.of k (DualNumber k) ◁ f)).hom (adjointAt G R g x).1 =
    (G.map ((λ_ S).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k k) ▷ S))).hom
        ((G.map f).hom g) * (G.map (CommAlgCat.of k (DualNumber k) ◁ f)).hom x.1 *
      ((G.map ((λ_ S).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k k) ▷ S))).hom
        ((G.map f).hom g))⁻¹
  rw [adjointAt_val, map_mul, map_mul, map_inv]
  simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply]
  rw [hg]

section Field

variable {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})

/-- At `R = K`, `K[ε] ⊗ K ≅ K[ε]` carries `𝔤(K)` into the standing `Lie(G) ⊆ G(K[ε])`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem map_rightUnitor_mem (x : lieAlgebraPoints G (𝟙_ (CommAlgCat.{u} K))) :
    (G.map (ρ_ (CommAlgCat.of K (DualNumber K))).hom).hom x.1 ∈
      AlgebraicGeometry.AffineGroupScheme.lieAlgebra G := by
  have h : (ρ_ (CommAlgCat.of K (DualNumber K))).hom ≫
      CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) =
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ 𝟙_ (CommAlgCat.{u} K)) ≫
        (λ_ (𝟙_ (CommAlgCat.{u} K))).hom := by
    rw [unitors_equal, rightUnitor_naturality]
  have hx := congrArg (fun φ => (G.map φ).hom x.1) h
  simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at hx
  refine MonoidHom.mem_ker.mpr (hx.trans ?_)
  have h1 := MonoidHom.mem_ker.mp x.2
  simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at h1
  exact h1

/-- At `R = K`, `Ad_K` is the standing `adjoint G`, read through `K[ε] ⊗ K ≅ K[ε]`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointAt_unit (g : G.obj (𝟙_ (CommAlgCat.{u} K)))
    (x : lieAlgebraPoints G (𝟙_ (CommAlgCat.{u} K))) :
    (G.map (ρ_ (CommAlgCat.of K (DualNumber K))).hom).hom (adjointAt G _ g x).1 =
      (AlgebraicGeometry.AffineGroupScheme.adjoint G g ⟨_, map_rightUnitor_mem G x⟩).1 := by
  have h : ((λ_ (𝟙_ (CommAlgCat.{u} K))).inv ≫
      (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom K K K) ▷ 𝟙_ (CommAlgCat.{u} K))) ≫
        (ρ_ (CommAlgCat.of K (DualNumber K))).hom =
      CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have hg := congrArg (fun φ => (G.map φ).hom g) h
  simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at hg
  rw [adjointAt_val, map_mul, map_mul, map_inv]
  simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply]
  rw [hg]
  rfl

end Field

end AlgebraicGroup
