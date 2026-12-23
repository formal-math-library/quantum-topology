/-
The general linear group acting on framed bordisms and on framed field theories.
-/
import Canon.Bordism.Higher.FramedAction
import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.HigherCat.SingularGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The general linear group acting on framed bordisms

An `n`-framing of a bordism identifies every stabilised tangent space with `ℝ^n`, by a linear
isomorphism that need not preserve any inner product. So not only the orthogonal matrices but
all invertible matrices change framings: a matrix `g` follows the identifications with the
automorphism `v ↦ g v` of `ℝ^n`, and a family of invertible matrices parametrised by the
extended simplex does so parameter by parameter. This makes every simplicial set of tuples of
disjoint framed bordisms a module object over the simplicial group of `GL(n, ℝ)`, compatibly
with all the structure maps, and the simplicial group therefore acts on the space of framed
field theories with values in any target. Along the inclusion of the orthogonal matrices these
are the actions of the orthogonal group.

## Main definitions

* `HigherBord.orthogonalToGL n`: the map of simplicial groups from the singular simplices of
  `O(n)` to those of `GL(n, ℝ)` induced by the inclusion.
* `HigherBord.PBordFrGamma.glMod n d`: the `Γ`-object of framed bordisms with the action of the
  simplicial group of `GL(n, ℝ)`, a functor to module objects.
* `HigherBord.PBordFrGamma.glSymmMonoidalFunModObj n C`: the action of `GL(n, ℝ)` on the space
  of framed field theories with values in `C`.

The helpers are `HigherBord.generalLinearEquiv g`, the automorphism `v ↦ g v` of `ℝ^n`,
`HigherBord.reframeTotal γ`, the family of automorphisms of the trivial bundle over a point
given by a family `γ` of invertible matrices, `HigherBord.StableStrTuple.reframe γ p`, the
simplex `p` of tuples of framed bordisms with its framings changed by `γ`, and
`HigherBord.orthogonalToGLHom n`, the inclusion of the orthogonal group as a continuous
homomorphism.
-/

open CategoryTheory MonoidalCategory Opposite Bundle

namespace HigherBord

variable {n d l l' m m' : ℕ} {k k' : Fin d → ℕ}

/-- The linear automorphism of `ℝ^n` given by an invertible matrix `g`: a vector `v` goes to the
product of `g` with the column vector `v`. -/
noncomputable def generalLinearEquiv (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.ofLinearMap (Matrix.toLpLin 2 2 (g : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.toLpLin 2 2 ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
    (by rw [← Matrix.toLpLin_mul_same, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.toLpLin_one])
    (by rw [← Matrix.toLpLin_mul_same, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.toLpLin_one])

/-- The automorphism of an invertible matrix is the product with column vectors. -/
theorem generalLinearEquiv_apply (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    generalLinearEquiv g v =
      WithLp.toLp 2 (Matrix.mulVec (g : Matrix (Fin n) (Fin n) ℝ) (WithLp.ofLp v)) :=
  rfl

/-- The unit matrix gives the identity. -/
theorem generalLinearEquiv_one (v : EuclideanSpace ℝ (Fin n)) :
    generalLinearEquiv (1 : Matrix.GeneralLinearGroup (Fin n) ℝ) v = v := by
  rw [generalLinearEquiv_apply, Units.val_one, Matrix.one_mulVec]

/-- A product of matrices gives the composite of the automorphisms. -/
theorem generalLinearEquiv_mul (g h : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    generalLinearEquiv (g * h) v = generalLinearEquiv g (generalLinearEquiv h v) := by
  simp only [generalLinearEquiv_apply, Units.val_mul, Matrix.mulVec_mulVec]

/-- The inclusion of the orthogonal group `O(n)` into the general linear group `GL(n, ℝ)`, as a
continuous homomorphism: an orthogonal matrix is invertible, with its inverse in the orthogonal
group as inverse. -/
noncomputable def orthogonalToGLHom (n : ℕ) :
    Matrix.orthogonalGroup (Fin n) ℝ →ₜ* Matrix.GeneralLinearGroup (Fin n) ℝ where
  toFun g :=
    ⟨(g : Matrix (Fin n) (Fin n) ℝ), ((g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ),
      by rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one],
      by rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl
  continuous_toFun := Units.continuous_iff.2
    ⟨continuous_subtype_val, continuous_subtype_val.comp continuous_inv⟩

/-- The map from the simplicial group of the orthogonal group `O(n)` to the simplicial group of
the general linear group `GL(n, ℝ)` induced by the inclusion: both are the simplicial sets of
continuous maps from the extended simplices to the group, and a simplex of orthogonal matrices,
a continuous family parametrised by the extended simplex, goes to the same family regarded as
a family of invertible matrices. It is a homomorphism of simplicial groups.

See more: grady-pavlov-geometric-cobordism-hypothesis p.31
See more: grady-pavlov-geometric-cobordism-hypothesis p.30
Convention: the simplicial groups of O(n) and GL(n, ℝ) are their simplicial sets of singular simplices on extended simplices, with pointwise multiplication. -/
noncomputable def orthogonalToGL (n : ℕ) :
    ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ) ⟶
      ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  HigherCat.extSing.map (orthogonalToGLHom n : C(Matrix.orthogonalGroup (Fin n) ℝ,
    Matrix.GeneralLinearGroup (Fin n) ℝ))

/-- The map induced by the inclusion of the orthogonal group is a homomorphism of simplicial
groups. -/
instance orthogonalToGL.instIsMonHom (n : ℕ) : IsMonHom (orthogonalToGL n) :=
  HigherCat.extSing.isMonHom_map (orthogonalToGLHom n)

/-- The family of linear automorphisms of the trivial bundle with fibre `ℝ^n` over a point given
by a family `γ` of invertible matrices parametrised by the extended simplex: over the parameter
`s` a vector `v` goes to `γ s v`. -/
noncomputable def reframeTotal (γ : ExtSimplex l → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2.proj (generalLinearEquiv (γ p.1) p.2.snd)

/-- A continuous family of invertible matrices gives a continuous family of fibrewise linear
isomorphisms. -/
theorem isFibrewiseIso_reframeTotal
    (γ : C(ExtSimplex l, Matrix.GeneralLinearGroup (Fin n) ℝ)) :
    IsFibrewiseIso (reframeTotal γ) := by
  refine ⟨?_, fun _ x => x, fun s _ => generalLinearEquiv (γ s), continuous_snd,
    fun _ => rfl⟩
  rw [(Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_const (y := PUnit.unit)).congr fun _ => rfl
  · have h1 : Continuous fun p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) =>
        ((γ p.1 : Matrix (Fin n) (Fin n) ℝ)) :=
      Units.continuous_val.comp (γ.continuous.comp continuous_fst)
    have h2 : Continuous fun p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) => WithLp.ofLp p.2.snd :=
      (PiLp.continuous_ofLp 2 _).comp
        ((continuous_snd.comp (Bundle.Trivial.isInducing_toProd PUnit.{1}
          (EuclideanSpace ℝ (Fin n))).continuous).comp continuous_snd)
    exact (PiLp.continuous_toLp 2 _).comp (h1.matrix_mulVec h2)

/-- The constant family at the unit matrix changes nothing. -/
theorem reframeTotal_one :
    reframeTotal (fun _ : ExtSimplex l => (1 : Matrix.GeneralLinearGroup (Fin n) ℝ)) =
      fun p => p.2 := by
  funext p
  unfold reframeTotal
  rw [generalLinearEquiv_one]

/-- The family of a pointwise product is the composite of the two families. -/
theorem reframeTotal_mul (γ γ' : ExtSimplex l → Matrix.GeneralLinearGroup (Fin n) ℝ) :
    reframeTotal (fun s => γ s * γ' s) = fun p => reframeTotal γ (p.1, reframeTotal γ' p) := by
  funext p
  unfold reframeTotal
  rw [generalLinearEquiv_mul]

namespace StableStrTuple

/-- The simplex of tuples of disjoint framed bordisms obtained from `p` by changing the framings
with a simplex `γ` of the general linear group: the bordisms are kept, and the framing of the
bordism over the parameter `s` is followed by the automorphism `v ↦ γ s v` of `ℝ^n`. -/
noncomputable def reframe (γ : C(ExtSimplex l, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l :=
  p.postcomp (reframeTotal γ) (isFibrewiseIso_reframeTotal γ)

/-- Changing the framings by the constant simplex at the unit matrix changes nothing. -/
theorem reframe_one (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    p.reframe (ContinuousMap.const (ExtSimplex l) 1) = p :=
  (postcomp_congr reframeTotal_one _ isFibrewiseIso_snd p).trans (postcomp_snd p)

/-- Changing the framings by a pointwise product is changing them twice. -/
theorem reframe_mul (γ γ' : C(ExtSimplex l, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    p.reframe (HigherCat.extSing.mulSimplex (n := op (SimplexCategory.mk l)) _ γ γ') =
      (p.reframe γ').reframe γ :=
  (postcomp_congr (reframeTotal_mul γ γ') _
    ((isFibrewiseIso_reframeTotal γ').comp (isFibrewiseIso_reframeTotal γ)) p).trans
    (postcomp_postcomp _ _ p).symm

/-- Changing the framings commutes with the spatial structure maps, the simplex of the general
linear group being reparametrised along the map of extended simplices. -/
theorem reframe_spatial (γ : C(ExtSimplex l, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (f : Fin (l' + 1) →o Fin (l + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.reframe γ).spatial f =
      (p.spatial f).reframe (γ.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) :=
  postcomp_spatial (isFibrewiseIso_reframeTotal γ) f p

/-- Changing the framings commutes with the simplicial structure maps. -/
theorem reframe_reindex (γ : C(ExtSimplex l, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.reframe γ).reindex g = (p.reindex g).reframe γ :=
  postcomp_reindex (isFibrewiseIso_reframeTotal γ) g p

/-- Changing the framings commutes with the action of pointed maps. -/
theorem reframe_gamma (γ : C(ExtSimplex l, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (f : Fin (m + 1) → Fin (m' + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.reframe γ).gamma f = (p.gamma f).reframe γ :=
  postcomp_gamma (isFibrewiseIso_reframeTotal γ) f p

end StableStrTuple

/-- The action of the general linear group `GL(n, ℝ)` on the `Γ`-object of `n`-framed
bordisms: the `Γ`-object of framed bordisms as a functor to module objects over the simplicial
group of `GL(n, ℝ)`. Its value at `⟨m⟩` and at a multi-index `K` is the simplicial set of
`K`-simplices of `m`-tuples of disjoint framed bordisms with the following action: an
`l`-simplex of `GL(n, ℝ)`, a continuous family `γ` of invertible matrices parametrised by the
extended simplex, sends an `l`-simplex of tuples of framed bordisms to the tuple of the same
bordisms, the framing of the bordism over the parameter `s` being followed by the automorphism
`v ↦ γ s v` of `ℝ^n`. Its values on the maps of multi-indices and on the maps of finite pointed
sets are the structure maps of the `Γ`-object of framed bordisms, which commute with the
action. On the orthogonal matrices this is the action `HigherBord.PBordFrGamma.mod` of the
orthogonal group.

See more: freed-cobordism-hypothesis p.27
See more: grady-pavlov-geometric-cobordism-hypothesis p.30
Convention: a framing is any linear identification of the stabilised tangent spaces with ℝ^n, so all of GL(n, ℝ) acts and not only O(n) (Freed, footnote 9); a matrix g acts on the left by following the framing with v ↦ g v (on frames: precomposing with g⁻¹), simplices of GL(n, ℝ) acting parameter by parameter. -/
noncomputable def PBordFrGamma.glMod (n d : ℕ) :
    HigherCat.SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤
      Mod SSet.{0} (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
          (Matrix.GeneralLinearGroup (Fin n) ℝ)) where
  obj m :=
    { obj := fun K =>
        { X := ((PBordFrGamma n d).obj m).obj K
          mod :=
            { smul :=
                { app := fun L => ↾fun p => StableStrTuple.reframe p.1 p.2
                  naturality := fun L L' θ => by
                    ext p
                    exact (StableStrTuple.reframe_spatial p.1 θ.unop.toOrderHom p.2).symm }
              one_smul := by
                ext L p
                exact StableStrTuple.reframe_one p.2
              mul_smul := by
                ext L p
                exact StableStrTuple.reframe_mul p.1.1 p.1.2 p.2 } }
      map := fun g => Mod.Hom.mk' (((PBordFrGamma n d).obj m).map g) (by
        ext L p
        exact StableStrTuple.reframe_reindex p.1 (fun i => (g.unop i).toOrderHom) p.2)
      map_id := fun K => Mod.hom_ext _ _ (((PBordFrGamma n d).obj m).map_id K)
      map_comp := fun g h => Mod.hom_ext _ _ (((PBordFrGamma n d).obj m).map_comp g h) }
  map f :=
    { app := fun K => Mod.Hom.mk' (((PBordFrGamma n d).map f).app K) (by
        ext L p
        exact StableStrTuple.reframe_gamma p.1 f.hom.toFun p.2)
      naturality := fun K K' g => Mod.hom_ext _ _ (((PBordFrGamma n d).map f).naturality g) }
  map_id m := by
    ext K : 3
    exact congrArg (fun φ => φ.app K) ((PBordFrGamma n d).map_id m)
  map_comp f g := by
    ext K : 3
    exact congrArg (fun φ => φ.app K) ((PBordFrGamma n d).map_comp f g)

/-- The action of the simplicial group of the general linear group `GL(n, ℝ)` on the simplicial
set of `K`-simplices of `m`-tuples of disjoint `n`-framed bordisms, by changing the framings. -/
noncomputable instance PBordFrGamma.glModObj (n d : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ModObj (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ))
      (((PBordFrGamma n d).obj m).obj K) :=
  (((PBordFrGamma.glMod n d).obj m).obj K).mod

/-- The simplicial structure maps of tuples of framed bordisms commute with the action of the
general linear group. -/
instance PBordFrGamma.isModHom_glMap (n d : ℕ) (m : HigherCat.SegalGamma)
    {K K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    IsModHom (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ))
      (((PBordFrGamma n d).obj m).map g) :=
  (((PBordFrGamma.glMod n d).obj m).map g).isModHom

/-- The maps of tuples of framed bordisms induced by pointed maps commute with the action of the
general linear group. -/
instance PBordFrGamma.isModHom_glApp (n d : ℕ) {m m' : HigherCat.SegalGamma} (f : m ⟶ m')
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsModHom (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ))
      (((PBordFrGamma n d).map f).app K) :=
  (((PBordFrGamma.glMod n d).map f).app K).isModHom

open HigherCat

/-- The action of the general linear group `GL(n, ℝ)` on the space of framed field theories of
dimension `n` with values in `C`, the space of symmetric monoidal functors from the framed
bordisms to `C`: the action of the simplicial group of `GL(n, ℝ)` that is induced by its action
`HigherBord.PBordFrGamma.glMod` on the framed bordisms, which changes the framings. A simplex
`g` of the group sends a functor `Z` to `x ↦ Z (g⁻¹ • x)`. Along the inclusion of the
orthogonal group it is the action `HigherBord.PBordFrGamma.symmMonoidalFunModObj` of the
orthogonal group.

See more: grady-pavlov-geometric-cobordism-hypothesis p.31
See more: grady-pavlov-geometric-cobordism-hypothesis p.30
See more: freed-cobordism-hypothesis p.27
Convention: GL(n, ℝ) in place of O(n) (Freed, footnote 9), as the simplicial group of its extended singular simplices, acting on the left: g sends Z to Z composed with the change of framings by g⁻¹; the ∞-groupoid of framed field theories is the space of objects (level zero) of the n-uple simplicial space of symmetric monoidal functors; C is any functor from Segal's category. -/
noncomputable abbrev PBordFrGamma.glSymmMonoidalFunModObj (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
      (symmMonoidalFun (PBordFrGamma n n) C).core :=
  symmMonoidalFun.modObj
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
      (PBordFrGamma n n) C (op (zeroIndex n))

/-- The general linear group acts on the space of framed field theories. -/
noncomputable instance PBordFrGamma.glSymmMonoidalFunModObj.instCore (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
      (symmMonoidalFun (PBordFrGamma n n) C).core :=
  PBordFrGamma.glSymmMonoidalFunModObj n C

end HigherBord
