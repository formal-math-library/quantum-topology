import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.Postcompose
import Canon.HigherCat.SingularGroup
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The orthogonal group acting on framed bordisms

An `n`-framing of a bordism identifies every stabilised tangent space with `ℝ^n`; an orthogonal
matrix `g` changes a framing by following these identifications with the rotation `v ↦ g v` of
`ℝ^n`, and a family of orthogonal matrices parametrised by the extended simplex changes a family
of framed bordisms parameter by parameter. This makes every simplicial set of tuples of disjoint
framed bordisms a module object over the simplicial group of `O(n)`, the simplicial set
`ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop O(n)` of continuous maps from the extended
simplices to `O(n)`, compatibly with the simplicial structure maps and with the maps induced by
pointed maps of finite pointed sets: the `Γ`-object of framed bordisms lifts to a functor with
values in module objects. The underlying bordisms are not changed.

## Main definitions

* `HigherBord.orthogonalLinearEquiv g`: the linear automorphism `v ↦ g v` of `ℝ^n`.
* `HigherBord.rotateTotal γ`: the family of automorphisms of the trivial bundle over a point
  given by a family `γ` of orthogonal matrices.
* `HigherBord.StableStrTuple.rotate γ p`: the simplex `p` of tuples of framed bordisms with its
  framings rotated by the simplex `γ` of the orthogonal group.
* `HigherBord.PBordFrGamma.mod n d`: the `Γ`-object of framed bordisms with the action of
  the simplicial group of `O(n)`, a functor to module objects.
* `HigherBord.PBordFrGamma.modObj n d m K`: the instance of the action on the simplicial set of
  `K`-simplices of `m`-tuples of disjoint `n`-framed bordisms.
-/

open CategoryTheory MonoidalCategory Opposite Bundle

namespace HigherBord

variable {n d l l' m m' : ℕ} {k k' : Fin d → ℕ}

/-- The linear automorphism of `ℝ^n` given by an orthogonal matrix `g`: a vector `v` goes to the
product of `g` with the column vector `v`. -/
noncomputable def orthogonalLinearEquiv (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.ofLinearMap (Matrix.toLpLin 2 2 (g : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.toLpLin 2 2 ((g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
    (by rw [← Matrix.toLpLin_mul_same, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one,
      Matrix.toLpLin_one])
    (by rw [← Matrix.toLpLin_mul_same, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
      Matrix.toLpLin_one])

/-- The automorphism of an orthogonal matrix is the product with column vectors. -/
theorem orthogonalLinearEquiv_apply (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    orthogonalLinearEquiv g v =
      WithLp.toLp 2 (Matrix.mulVec (g : Matrix (Fin n) (Fin n) ℝ) (WithLp.ofLp v)) :=
  rfl

/-- The unit matrix gives the identity. -/
theorem orthogonalLinearEquiv_one (v : EuclideanSpace ℝ (Fin n)) :
    orthogonalLinearEquiv (1 : Matrix.orthogonalGroup (Fin n) ℝ) v = v := by
  rw [orthogonalLinearEquiv_apply, Submonoid.coe_one, Matrix.one_mulVec]

/-- A product of matrices gives the composite of the automorphisms. -/
theorem orthogonalLinearEquiv_mul (g h : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    orthogonalLinearEquiv (g * h) v = orthogonalLinearEquiv g (orthogonalLinearEquiv h v) := by
  simp only [orthogonalLinearEquiv_apply, Submonoid.coe_mul, Matrix.mulVec_mulVec]

/-- The family of linear automorphisms of the trivial bundle with fibre `ℝ^n` over a point given
by a family `γ` of orthogonal matrices parametrised by the extended simplex: over the parameter
`s` a vector `v` goes to `γ s v`. -/
noncomputable def rotateTotal (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin n) ℝ)
    (p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2.proj (orthogonalLinearEquiv (γ p.1) p.2.snd)

/-- A continuous family of orthogonal matrices gives a continuous family of fibrewise linear
isomorphisms. -/
theorem isFibrewiseIso_rotateTotal (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ)) :
    IsFibrewiseIso (rotateTotal γ) := by
  refine ⟨?_, fun _ x => x, fun s _ => orthogonalLinearEquiv (γ s), continuous_snd,
    fun _ => rfl⟩
  rw [(Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_const (y := PUnit.unit)).congr fun _ => rfl
  · have h1 : Continuous fun p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) =>
        ((γ p.1 : Matrix (Fin n) (Fin n) ℝ)) :=
      continuous_subtype_val.comp (γ.continuous.comp continuous_fst)
    have h2 : Continuous fun p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) => WithLp.ofLp p.2.snd :=
      (PiLp.continuous_ofLp 2 _).comp
        ((continuous_snd.comp (Bundle.Trivial.isInducing_toProd PUnit.{1}
          (EuclideanSpace ℝ (Fin n))).continuous).comp continuous_snd)
    exact (PiLp.continuous_toLp 2 _).comp (h1.matrix_mulVec h2)

/-- The constant family at the unit matrix changes nothing. -/
theorem rotateTotal_one :
    rotateTotal (fun _ : ExtSimplex l => (1 : Matrix.orthogonalGroup (Fin n) ℝ)) =
      fun p => p.2 := by
  funext p
  unfold rotateTotal
  rw [orthogonalLinearEquiv_one]

/-- The family of a pointwise product is the composite of the two families. -/
theorem rotateTotal_mul (γ γ' : ExtSimplex l → Matrix.orthogonalGroup (Fin n) ℝ) :
    rotateTotal (fun s => γ s * γ' s) = fun p => rotateTotal γ (p.1, rotateTotal γ' p) := by
  funext p
  unfold rotateTotal
  rw [orthogonalLinearEquiv_mul]

namespace StableStrTuple

/-- The simplex of tuples of disjoint framed bordisms obtained from `p` by rotating the framings
with a simplex `γ` of the orthogonal group: the bordisms are kept, and the framing of the
bordism over the parameter `s` is followed by the rotation `v ↦ γ s v` of `ℝ^n`. -/
noncomputable def rotate (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l :=
  p.postcomp (rotateTotal γ) (isFibrewiseIso_rotateTotal γ)

/-- Rotating by the constant simplex at the unit matrix changes nothing. -/
theorem rotate_one (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    p.rotate (ContinuousMap.const (ExtSimplex l) 1) = p :=
  (postcomp_congr rotateTotal_one _ isFibrewiseIso_snd p).trans (postcomp_snd p)

/-- Rotating by a pointwise product is rotating twice. -/
theorem rotate_mul (γ γ' : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    p.rotate (HigherCat.extSing.mulSimplex (n := op (SimplexCategory.mk l)) _ γ γ') =
      (p.rotate γ').rotate γ :=
  (postcomp_congr (rotateTotal_mul γ γ') _
    ((isFibrewiseIso_rotateTotal γ').comp (isFibrewiseIso_rotateTotal γ)) p).trans
    (postcomp_postcomp _ _ p).symm

/-- Rotating commutes with the spatial structure maps, the simplex of the orthogonal group
being reparametrised along the map of extended simplices. -/
theorem rotate_spatial (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (f : Fin (l' + 1) →o Fin (l + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.rotate γ).spatial f =
      (p.spatial f).rotate (γ.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) :=
  postcomp_spatial (isFibrewiseIso_rotateTotal γ) f p

/-- Rotating commutes with the simplicial structure maps. -/
theorem rotate_reindex (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.rotate γ).reindex g = (p.reindex g).rotate γ :=
  postcomp_reindex (isFibrewiseIso_rotateTotal γ) g p

/-- Rotating commutes with the action of pointed maps. -/
theorem rotate_gamma (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (f : Fin (m + 1) → Fin (m' + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.rotate γ).gamma f = (p.gamma f).rotate γ :=
  postcomp_gamma (isFibrewiseIso_rotateTotal γ) f p

/-- Rotating the framings does not change the underlying bordisms. -/
theorem forget_rotate (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.rotate γ).forget = p.forget :=
  forget_postcomp (isFibrewiseIso_rotateTotal γ) p

end StableStrTuple

/-- The action of the orthogonal group `O(n)` on the `Γ`-object of `n`-framed bordisms: the
`Γ`-object of framed bordisms as a functor to module objects over the simplicial group of
`O(n)`.  Its value at `⟨m⟩` and at a multi-index `K` is the simplicial set of `K`-simplices of
`m`-tuples of disjoint framed bordisms with the following action: an `l`-simplex of `O(n)`, a
continuous family `γ` of orthogonal matrices parametrised by the extended simplex, sends an
`l`-simplex of tuples of framed bordisms to the tuple of the same bordisms, the framing of the
bordism over the parameter `s` being followed by the rotation `v ↦ γ s v` of `ℝ^n`.  Its values
on the maps of multi-indices and on the maps of finite pointed sets are the structure maps of the
`Γ`-object of framed bordisms, which commute with the action; so the orthogonal group acts on the
whole symmetric monoidal `d`-uple simplicial space of framed bordisms.

See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: a matrix g acts on a framing, an identification of stabilised tangent spaces with ℝ^n, by following it with v ↦ g v (on frames: precomposing with g⁻¹), simplices of O(n) acting parameter by parameter; the action on field theories is HigherBord.PBordFrGamma.symmMonoidalFunModObj. -/
noncomputable def PBordFrGamma.mod (n d : ℕ) :
    HigherCat.SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤
      Mod SSet.{0} (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ)) where
  obj m :=
    { obj := fun K =>
        { X := ((PBordFrGamma n d).obj m).obj K
          mod :=
            { smul :=
                { app := fun L => ↾fun p => StableStrTuple.rotate p.1 p.2
                  naturality := fun L L' θ => by
                    ext p
                    exact (StableStrTuple.rotate_spatial p.1 θ.unop.toOrderHom p.2).symm }
              one_smul := by
                ext L p
                exact StableStrTuple.rotate_one p.2
              mul_smul := by
                ext L p
                exact StableStrTuple.rotate_mul p.1.1 p.1.2 p.2 } }
      map := fun g => Mod.Hom.mk' (((PBordFrGamma n d).obj m).map g) (by
        ext L p
        exact StableStrTuple.rotate_reindex p.1 (fun i => (g.unop i).toOrderHom) p.2)
      map_id := fun K => Mod.hom_ext _ _ (((PBordFrGamma n d).obj m).map_id K)
      map_comp := fun g h => Mod.hom_ext _ _ (((PBordFrGamma n d).obj m).map_comp g h) }
  map f :=
    { app := fun K => Mod.Hom.mk' (((PBordFrGamma n d).map f).app K) (by
        ext L p
        exact StableStrTuple.rotate_gamma p.1 f.hom.toFun p.2)
      naturality := fun K K' g => Mod.hom_ext _ _ (((PBordFrGamma n d).map f).naturality g) }
  map_id m := by
    ext K : 3
    exact congrArg (fun φ => φ.app K) ((PBordFrGamma n d).map_id m)
  map_comp f g := by
    ext K : 3
    exact congrArg (fun φ => φ.app K) ((PBordFrGamma n d).map_comp f g)

/-- The action of the simplicial group of the orthogonal group `O(n)` on the simplicial set of
`K`-simplices of `m`-tuples of disjoint `n`-framed bordisms, by rotating the framings. -/
noncomputable instance PBordFrGamma.modObj (n d : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ModObj (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (((PBordFrGamma n d).obj m).obj K) :=
  (((PBordFrGamma.mod n d).obj m).obj K).mod

/-- The simplicial structure maps of tuples of framed bordisms commute with the action of the
orthogonal group. -/
instance PBordFrGamma.isModHom_map (n d : ℕ) (m : HigherCat.SegalGamma)
    {K K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    IsModHom (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ))
      (((PBordFrGamma n d).obj m).map g) :=
  (((PBordFrGamma.mod n d).obj m).map g).isModHom

/-- The maps of tuples of framed bordisms induced by pointed maps commute with the action of the
orthogonal group. -/
instance PBordFrGamma.isModHom_app (n d : ℕ) {m m' : HigherCat.SegalGamma} (f : m ⟶ m')
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsModHom (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ))
      (((PBordFrGamma n d).map f).app K) :=
  (((PBordFrGamma.mod n d).map f).app K).isModHom

end HigherBord
