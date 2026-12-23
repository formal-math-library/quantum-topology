import Canon.KLR.CupCap
import Canon.Lemmas.GradedModule.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The categories `𝒱^λ` and their functors

For a sequence `λ` of dominant weights the category `𝒱^λ` of Webster is the derived category of
the complexes in `C↑` of finite-dimensional graded modules over `T^λ`, with degrees measured in
units of `1 / D`. It is the product over the blocks `ν` of the categories
`KLR.CupCap.ScaledDerivedCategory`.

## Main definitions

* `FoamCat.Webster.Cat`: the category `𝒱^λ`.
* `FoamCat.Webster.IsLeftDerived`: left derived functors on `C↑`.
* `FoamCat.Webster.shiftAll`, `FoamCat.Webster.IsExactTriangle`: the shifts and the exact
  triangles.
* `FoamCat.Webster.IsExactGraded`: exact functors that commute with the shifts of the grading.
* `FoamCat.Webster.cohomology`: the graded pieces of the cohomology, cut by an idempotent.
-/

universe u v

open CategoryTheory Limits

namespace GradedModuleCatB

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜]

/-- Finite-dimensional graded modules have binary biproducts, their products. -/
instance instHasBinaryBiproductsFiniteDimensional :
    HasBinaryBiproducts (isFiniteDimensional k 𝒜).FullSubcategory where
  has_binary_biproduct M N := by
    have : Module.Finite k (RestrictScalars k A M.obj) := M.property
    have : Module.Finite k (RestrictScalars k A N.obj) := N.property
    have hfin : isFiniteDimensional k 𝒜 (M.obj.prod N.obj) :=
      Module.Finite.of_surjective
        ({ toFun := fun x => (show M.obj.carrier × N.obj.carrier from (x.1, x.2))
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          RestrictScalars k A M.obj × RestrictScalars k A N.obj →ₗ[k]
            RestrictScalars k A (M.obj.prod N.obj))
        fun x => ⟨x, rfl⟩
    exact hasBinaryBiproduct_of_total
      { pt := ⟨M.obj.prod N.obj, hfin⟩
        fst := ObjectProperty.homMk (prodBicone M.obj N.obj).fst
        snd := ObjectProperty.homMk (prodBicone M.obj N.obj).snd
        inl := ObjectProperty.homMk (prodBicone M.obj N.obj).inl
        inr := ObjectProperty.homMk (prodBicone M.obj N.obj).inr
        inl_fst := ObjectProperty.hom_ext _ (prodBicone M.obj N.obj).inl_fst
        inl_snd := ObjectProperty.hom_ext _ (prodBicone M.obj N.obj).inl_snd
        inr_fst := ObjectProperty.hom_ext _ (prodBicone M.obj N.obj).inr_fst
        inr_snd := ObjectProperty.hom_ext _ (prodBicone M.obj N.obj).inr_snd }
      (ObjectProperty.hom_ext _ (IsBilimit.binary_total (prodBiconeIsBilimit M.obj N.obj)))

/-- A scalar commutes with the action of the algebra on a graded module. -/
theorem smul_algebraMap_smul (M : GradedModuleCatB 𝒜) (r : k) (a : A) (x : M) :
    a • algebraMap k A r • x = algebraMap k A r • a • x := by
  rw [← mul_smul, ← Algebra.commutes, mul_smul]

/-- An idempotent of the algebra acts on a graded module as an idempotent. -/
theorem smul_smul_of_isIdempotentElem (M : GradedModuleCatB 𝒜) {e : A} (he : IsIdempotentElem e)
    (x : M) : e • e • x = e • x := by
  rw [← mul_smul, he.eq]

end GradedModuleCatB

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]

/-- The graded finite-dimensional modules over the block `T^λ_ν`, with degrees in units of
`1 / D`. -/
abbrev Mod {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I) : Type _ :=
  TensorProductAlgebra.FMod (form C D) (symmetrizer C D) Q ls ν

/-- The category `𝒱^λ_{1/D}` of a sequence `λ` of dominant weights, for the weights `α` of all
blocks together: the product over the multisets `ν` of black labels, `α = λ - ∑_{i ∈ ν} α_i`, of
the derived categories of the complexes in `C↑` of finite-dimensional graded modules over the
blocks `T^λ_ν`, with degrees in units of `1 / D`. An object is a family of such complexes, one for
each block, and a morphism is a family of morphisms of the blocks. The objects that are zero in all
blocks but one form the category `𝒱^λ_α` of Definition 4.8. For a Lie algebra of finite dimension
only the blocks of the finitely many weights of `V_λ` are not zero and the product is the direct sum
of these categories. In other types the product is a default and larger than the direct sum:
infinitely many components may be nonzero.

See more: webster-knot-invariants-higher-rep p.70
See more: webster-knot-invariants-higher-rep p.32
See more: webster-knot-invariants-higher-rep p.33
Convention: all α at once (Def. 4.8: one α), blockwise: the sum in finite type (§7), else the product as a default; degree j is j/D of the source: D = 1 is Def. 4.8, D the determinant §7's, other D a generalisation, D = 0 unused; C↑: zero for i ≥ N or D i + j ≤ M, cochain complexes; left modules by reflection. -/
abbrev Cat {l : ℕ} (ls : Fin l → I → ℕ) : Type _ :=
  ∀ ν : Multiset I, ScaledDerivedCategory C Q D ls ν

/-- The morphisms of `𝒱^λ` are the families of morphisms of its blocks. -/
noncomputable instance Cat.category {l : ℕ} (ls : Fin l → I → ℕ) : Category (Cat C Q D ls) :=
  CategoryTheory.pi _

/-- The complexes of `C↑` over a block. -/
abbrev Cplx {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I) : Type _ :=
  (scaledComplexes C Q D ls ν).FullSubcategory

section Termwise

variable {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

/-- A functor of modules lowers degrees by a bounded amount: the degree `j` of a value is zero
when the degrees up to `j + r` of the module are. -/
def IsDegreeBounded (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') : Prop :=
  ∃ r : ℤ, ∀ (M : Mod C Q D ls ν) (j : ℤ),
    (∀ i, i ≤ j + r → M.obj.deg i = ⊥) → (F.obj M).obj.deg j = ⊥

variable {C Q D} in
/-- An additive functor of modules with bounded degrees, applied to each term of a complex. -/
noncomputable def termwise (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive]
    (hF : IsDegreeBounded C Q D F) : Cplx C Q D ls ν ⥤ Cplx C Q D ls' ν' :=
  ObjectProperty.lift _
    ((scaledComplexes C Q D ls ν).ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) fun K => by
    obtain ⟨M, N, h⟩ := K.property
    obtain ⟨r, hr⟩ := hF
    refine ⟨M - r, N, fun i j hij => hr (K.obj.X i) j fun i' hi' => h i i' ?_⟩
    omega

variable {C Q D} in
/-- The functor `Φ` on derived categories is the left derived functor of the termwise
application of `F` to the complexes of `C↑`: there is a natural transformation
`Φ ∘ Q ⟶ Q ∘ F` with the universal property of a left derived functor for the
quasi-isomorphisms. Such a functor is unique up to a unique isomorphism compatible with the
transformation.

See more: standard textbooks
Convention: the left derived functor, by its universal property, for the localization of the complexes of C↑ at the quasi-isomorphisms; F is asked to have bounded degrees, so that it keeps C↑. -/
def IsLeftDerived (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive]
    (hF : IsDegreeBounded C Q D F)
    (Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν') : Prop :=
  ∃ α : (scaledQuasiIso C Q D ls ν).Q ⋙ Φ ⟶
      termwise F hF ⋙ (scaledQuasiIso C Q D ls' ν').Q,
    Φ.IsLeftDerivedFunctor α (scaledQuasiIso C Q D ls ν)

end Termwise

section Shifts

variable {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I)

/-- The shift `M{a}` of the grading, in which the degree `j` is the degree `j - a` of `M`. -/
noncomputable abbrev gradingShift (a : ℤ) : Mod C Q D ls ν ⥤ Mod C Q D ls ν :=
  GradedModuleCatB.finiteShift a

instance gradingShift_additive (a : ℤ) : (gradingShift C Q D ls ν a).Additive where
  map_add := rfl

/-- The complex `K(a)[t]`: its term of degree `i` is `K^(i + t)` with the degree `j` equal to the
degree `j + a`. -/
noncomputable def shiftComplex (a t : ℤ) : Cplx C Q D ls ν ⥤ Cplx C Q D ls ν :=
  ObjectProperty.lift _
    ((scaledComplexes C Q D ls ν).ι ⋙ shiftFunctor (CochainComplex (Mod C Q D ls ν) ℤ) t ⋙
      (gradingShift C Q D ls ν (-a)).mapHomologicalComplex (ComplexShape.up ℤ)) fun K => by
    obtain ⟨M, N, h⟩ := K.property
    refine ⟨M - D * t - a, N - t, fun i j hij => ?_⟩
    show (K.obj.X (i + t)).obj.deg (j - -a) = ⊥
    refine h _ _ ?_
    rw [mul_add]
    omega

/-- The shifts send quasi-isomorphisms to quasi-isomorphisms. -/
theorem shiftComplex_map_mem_scaledQuasiIso (a t : ℤ) {K L : Cplx C Q D ls ν} (f : K ⟶ L)
    (hf : scaledQuasiIso C Q D ls ν f) :
    scaledQuasiIso C Q D ls ν ((shiftComplex C Q D ls ν a t).map f) := by
  let φ := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν
  have h0 : HomologicalComplex.quasiIso _ _
      ((shiftFunctor _ t).map ((φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)) :=
    (MorphismProperty.IsCompatibleWithShift.iff (HomologicalComplex.quasiIso _ _) _ _).2 hf
  exact ((HomologicalComplex.quasiIso _ _).arrow_mk_iso_iff (Arrow.isoOfNatIso
    ((φ.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso _) (Arrow.mk f.hom))).2 h0

/-- The functor `X ↦ X(a)[t]` of a block: degrees are lowered by `a` and the complex is shifted
by `t`, as cochain complexes are. -/
noncomputable def shift (a t : ℤ) :
    ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls ν :=
  Localization.Construction.lift (shiftComplex C Q D ls ν a t ⋙ (scaledQuasiIso C Q D ls ν).Q)
    fun _ _ f hf => Localization.inverts (scaledQuasiIso C Q D ls ν).Q _ _
      (shiftComplex_map_mem_scaledQuasiIso C Q D ls ν a t f hf)

/-- The functor `X ↦ X(a)[t]` on `𝒱^λ`, block by block: internal degrees are lowered by `a` and
complexes are shifted by `t`.

See more: webster-knot-invariants-higher-rep p.6
See more: webster-knot-invariants-higher-rep p.72
Convention: a in units of 1/D, so (a) here is the source's (a/D), with M(a)_j = M_(j+a); [t] shifts cochain complexes. -/
noncomputable def shiftAll (a t : ℤ) : Cat C Q D ls ⥤ Cat C Q D ls :=
  Functor.pi fun ν => shift C Q D ls ν a t

end Shifts

section Cones

variable {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- An element killed by a map is killed by its composite with a second map. -/
private theorem comp_apply_eq_zero {X Y Z : Mod C Q D ls ν} (p : X ⟶ Y) (q : Y ⟶ Z)
    {x : X.obj} (h : p.hom.1 x = 0) : (p ≫ q).hom.1 x = 0 := by
  show q.hom.1 (p.hom.1 x) = 0
  rw [h, map_zero]

/-- An element killed by two maps is killed by their sum. -/
private theorem add_apply_eq_zero {X Y : Mod C Q D ls ν} (p q : X ⟶ Y) {x : X.obj}
    (hp : p.hom.1 x = 0) (hq : q.hom.1 x = 0) : (p + q).hom.1 x = 0 := by
  show p.hom.1 x + q.hom.1 x = 0
  rw [hp, hq, add_zero]

/-- The mapping cone of a morphism of `C↑` lies in `C↑`. -/
theorem scaledComplexes_mappingCone {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    scaledComplexes C Q D ls ν (CochainComplex.mappingCone f.hom) := by
  obtain ⟨M, N, hK⟩ := K.property
  obtain ⟨M', N', hL⟩ := L.property
  refine ⟨min (M - D) M', max N N', fun i j hij => (AddSubgroup.eq_bot_iff_forall _).2
    fun x hx => ?_⟩
  have h1 : ((CochainComplex.mappingCone.fst f.hom).1.v i (i + 1) rfl).hom.1 x = 0 := by
    have h := ((CochainComplex.mappingCone.fst f.hom).1.v i (i + 1) rfl).hom.2 j x hx
    rw [hK (i + 1) j (by rw [mul_add, mul_one]; omega), AddSubgroup.mem_bot] at h
    exact h
  have h2 : ((CochainComplex.mappingCone.snd f.hom).v i i (add_zero i)).hom.1 x = 0 := by
    have h := ((CochainComplex.mappingCone.snd f.hom).v i i (add_zero i)).hom.2 j x hx
    rw [hL i j (by omega), AddSubgroup.mem_bot] at h
    exact h
  have h3 := add_apply_eq_zero C Q D _ _
    (comp_apply_eq_zero C Q D _ ((CochainComplex.mappingCone.inl f.hom).v (i + 1) i (by omega)) h1)
    (comp_apply_eq_zero C Q D _ ((CochainComplex.mappingCone.inr f.hom).f i) h2)
  rw [CochainComplex.mappingCone.id_X] at h3
  exact h3

/-- The mapping cone of a morphism of `C↑`, as an object of `C↑`. -/
noncomputable def cone {K L : Cplx C Q D ls ν} (f : K ⟶ L) : Cplx C Q D ls ν :=
  ⟨CochainComplex.mappingCone f.hom, scaledComplexes_mappingCone C Q D f⟩

/-- The inclusion of the target into the cone. -/
noncomputable def coneInr {K L : Cplx C Q D ls ν} (f : K ⟶ L) : L ⟶ cone C Q D f :=
  ObjectProperty.homMk (CochainComplex.mappingCone.inr f.hom)

/-- A module maps to itself with the grading shifted by `-0`. -/
noncomputable def toGradingShiftZero :
    𝟭 (Mod C Q D ls ν) ⟶ gradingShift C Q D ls ν (-0) where
  app M := ObjectProperty.homMk ⟨LinearMap.id, fun n x hx => by
    show x ∈ M.obj.deg (n - -0)
    rw [neg_zero, sub_zero]
    exact hx⟩
  naturality _ _ _ := rfl

/-- The projection of the cone onto the shifted source, the third map of the standard
triangle. -/
noncomputable def coneToShift {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    cone C Q D f ⟶ (shiftComplex C Q D ls ν 0 1).obj K :=
  ObjectProperty.homMk ((CochainComplex.mappingCone.triangle f.hom).mor₃ ≫
    (NatTrans.mapHomologicalComplex (toGradingShiftZero C Q D) (ComplexShape.up ℤ)).app
      (K.obj⟦(1 : ℤ)⟧))

end Cones

section Exact

variable {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}

/-- In `𝒱^λ` the three morphisms form an exact triangle: there are morphisms `f` of complexes in
`C↑`, one for each block, with the triangle isomorphic to that of `f`, of the inclusion into
the cone of `f` and of the projection of the cone onto the shifted source.

See more: standard textbooks
Convention: isomorphic, block by block, to the triangle of the mapping cone of a morphism of complexes in C↑. -/
def IsExactTriangle {X Y Z : Cat C Q D ls} (u : X ⟶ Y) (v : Y ⟶ Z)
    (w : Z ⟶ (shiftAll C Q D ls 0 1).obj X) : Prop :=
  ∃ (K L : ∀ ν, Cplx C Q D ls ν) (f : ∀ ν, K ν ⟶ L ν)
    (eX : X ≅ fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (K ν))
    (eY : Y ≅ fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (L ν))
    (eZ : Z ≅ fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (cone C Q D (f ν))),
    ∀ ν, u ν ≫ eY.hom ν = eX.hom ν ≫ (scaledQuasiIso C Q D ls ν).Q.map (f ν) ∧
      v ν ≫ eZ.hom ν = eY.hom ν ≫ (scaledQuasiIso C Q D ls ν).Q.map (coneInr C Q D (f ν)) ∧
      w ν ≫ (shift C Q D ls ν 0 1).map (eX.hom ν) =
        eZ.hom ν ≫ (scaledQuasiIso C Q D ls ν).Q.map (coneToShift C Q D (f ν))

/-- A functor `Φ : 𝒱^λ ⥤ 𝒱^μ` of graded triangulated categories is an exact graded functor when
it is exact — it commutes with the shift `[1]` of complexes by an isomorphism for which it sends
exact triangles to exact triangles — and graded, that is, it commutes up to isomorphism with
every shift `(a)` of the grading.

See more: standard textbooks
See more: webster-knot-invariants-higher-rep p.6
Convention: both words are defined here: exact is the standard notion with the isomorphism asserted to exist, graded is commuting with the shifts M(a)_j = M_(j+a), which exactness alone does not ask; exact triangles are those of mapping cones in C↑, block by block, up to isomorphism. -/
def IsExactGraded (Φ : Cat C Q D ls ⥤ Cat C Q D ls') : Prop :=
  (∃ e : shiftAll C Q D ls 0 1 ⋙ Φ ≅ Φ ⋙ shiftAll C Q D ls' 0 1,
    ∀ (X Y Z : Cat C Q D ls) (u : X ⟶ Y) (v : Y ⟶ Z) (w : Z ⟶ (shiftAll C Q D ls 0 1).obj X),
      IsExactTriangle C Q D u v w →
        IsExactTriangle C Q D (Φ.map u) (Φ.map v) (Φ.map w ≫ e.hom.app X)) ∧
  ∀ a : ℤ, Nonempty (shiftAll C Q D ls a 0 ⋙ Φ ≅ Φ ⋙ shiftAll C Q D ls' a 0)

end Exact

section Cohomology

variable {l : ℕ} (ls : Fin l → I → ℕ) {ν : Multiset I}

/-- A module with its structure of a vector space. -/
noncomputable abbrev toVector : Mod C Q D ls ν ⥤ ModuleCat.{max u v} k :=
  TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν ⋙
    ModuleCat.restrictScalars (algebraMap k (TensorProductAlgebra Q ls ν))

variable {C Q D ls} in
/-- The underlying element. -/
abbrev ofVector {M : Mod C Q D ls ν} (x : (toVector C Q D ls).obj M) : M.obj.carrier := x

/-- The degree `j` part of `e(s) M`, as a subspace of a module `M`. -/
noncomputable def pieceSubspace (s : StendhalTriple ls ν) (j : ℤ) (M : Mod C Q D ls ν) :
    Submodule k ((toVector C Q D ls).obj M) where
  carrier := {x | ofVector x ∈ M.obj.deg j ∧
    TensorProductAlgebra.idem Q ls s • ofVector x = ofVector x}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · exact (M.obj.deg j).zero_mem
    · exact smul_zero (A := M.obj.carrier) _
  add_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · exact (M.obj.deg j).add_mem hx.1 hy.1
    · exact (smul_add (A := M.obj.carrier) _ _ _).trans (congrArg₂ (· + ·) hx.2 hy.2)
  smul_mem' r x hx := by
    refine ⟨?_, ?_⟩
    · have h := M.obj.smul_mem (SetLike.algebraMap_mem_graded
        (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν) r) hx.1
      rw [zero_add] at h
      exact h
    · show TensorProductAlgebra.idem Q ls s •
          (algebraMap k (TensorProductAlgebra Q ls ν) r • ofVector x) =
        algebraMap k (TensorProductAlgebra Q ls ν) r • ofVector x
      rw [GradedModuleCatB.smul_algebraMap_smul, hx.2]

/-- The functor `M ↦ (e(s) M)_j` from graded modules to vector spaces. -/
noncomputable def piece (s : StendhalTriple ls ν) (j : ℤ) :
    Mod C Q D ls ν ⥤ ModuleCat.{max u v} k where
  obj M := ModuleCat.of k (pieceSubspace C Q D ls s j M)
  map f := ModuleCat.ofHom (((toVector C Q D ls).map f).hom.restrict fun _ hx =>
    ⟨f.hom.2 j _ hx.1, (map_smul f.hom.1 _ _).symm.trans (congrArg f.hom.1 hx.2)⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

instance piece_additive (s : StendhalTriple ls ν) (j : ℤ) :
    (piece C Q D ls s j).Additive where
  map_add := rfl

/-- The inclusion of `(e(s) M)_j` into `M`. -/
noncomputable def pieceι (s : StendhalTriple ls ν) (j : ℤ) :
    piece C Q D ls s j ⟶ toVector C Q D ls where
  app M := ModuleCat.ofHom (X := pieceSubspace C Q D ls s j M)
    (Y := ((toVector C Q D ls).obj M : Type _)) (pieceSubspace C Q D ls s j M).subtype
  naturality _ _ _ := rfl

/-- The projection of `M` onto `(e(s) M)_j`. -/
noncomputable def pieceπ (s : StendhalTriple ls ν) (j : ℤ) :
    toVector C Q D ls ⟶ piece C Q D ls s j where
  app M := ModuleCat.ofHom (X := ((toVector C Q D ls).obj M : Type _))
    (Y := pieceSubspace C Q D ls s j M)
    { toFun := fun x => ⟨(TensorProductAlgebra.idem Q ls s •
          GradedModule.component M.obj.isInternal j (ofVector x) : M.obj.carrier), by
        refine ⟨?_, ?_⟩
        · have h := M.obj.smul_mem (Submodule.mem_map_of_mem (f := (TensorProductAlgebra.mk Q
            ls).toLinearMap) (StendhalAlgebra.idem_mem_grading Q ls (form C D) (symmetrizer C D) s))
            (GradedModule.component_mem M.obj.isInternal j (ofVector x))
          rw [zero_add] at h
          exact h
        · exact GradedModuleCatB.smul_smul_of_isIdempotentElem M.obj
            (TensorProductAlgebra.idem_mul_idem Q ls s) _⟩
      map_add' := fun x y => Subtype.ext (by
        show TensorProductAlgebra.idem Q ls s • GradedModule.component M.obj.isInternal j
          (ofVector x + ofVector y) = _
        rw [map_add, smul_add]
        rfl)
      map_smul' := fun r x => Subtype.ext (by
        show TensorProductAlgebra.idem Q ls s • GradedModule.component M.obj.isInternal j
          (algebraMap k (TensorProductAlgebra Q ls ν) r • ofVector x) = _
        rw [GradedModuleCatB.component_algebraMap_smul, GradedModuleCatB.smul_algebraMap_smul]
        rfl) }
  naturality M N f := by
    ext x
    refine Subtype.ext ?_
    show TensorProductAlgebra.idem Q ls s • GradedModule.component N.obj.isInternal j
      (f.hom.1 (ofVector x)) = f.hom.1 (TensorProductAlgebra.idem Q ls s •
        GradedModule.component M.obj.isInternal j (ofVector x))
    rw [map_smul, GradedModuleCatB.map_component]

/-- The inclusion followed by the projection is the identity. -/
theorem pieceι_pieceπ (s : StendhalTriple ls ν) (j : ℤ) :
    pieceι C Q D ls s j ≫ pieceπ C Q D ls s j = 𝟙 _ := by
  ext M x
  refine Subtype.ext ?_
  show TensorProductAlgebra.idem Q ls s • GradedModule.component M.obj.isInternal j
    (ofVector x.1) = x.1
  rw [GradedModule.component_of_mem M.obj.isInternal x.2.1]
  exact x.2.2

/-- The functor of `(e(s) -)_j` sends quasi-isomorphisms to quasi-isomorphisms. -/
theorem quasiIso_map_piece (s : StendhalTriple ls ν) (j : ℤ) {K L : Cplx C Q D ls ν} (f : K ⟶ L)
    (hf : scaledQuasiIso C Q D ls ν f) :
    QuasiIso (((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) := by
  let ι := NatTrans.mapHomologicalComplex (pieceι C Q D ls s j) (ComplexShape.up ℤ)
  let π := NatTrans.mapHomologicalComplex (pieceπ C Q D ls s j) (ComplexShape.up ℤ)
  have hιπ : ∀ X, ι.app X ≫ π.app X = 𝟙 _ := fun X => HomologicalComplex.hom_ext _ _ fun i =>
    congr_arg (fun η => NatTrans.app η (X.X i)) (pieceι_pieceπ C Q D ls s j)
  have : (ModuleCat.restrictScalars.{max u v}
      (algebraMap k (TensorProductAlgebra Q ls ν))).PreservesHomology :=
    ((Functor.exact_tfae (ModuleCat.restrictScalars.{max u v}
      (algebraMap k (TensorProductAlgebra Q ls ν)))).out 1 2).1 fun S hS => by
      rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
      exact hS
  have h : HomologicalComplex.quasiIso _ _
      (((toVector C Q D ls).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology
      (((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls
        ν).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)
      (ModuleCat.restrictScalars.{max u v} (algebraMap k (TensorProductAlgebra Q ls ν)))
      (hφ := hf)
  have : QuasiIso (((toVector C Q D ls).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) := h
  exact quasiIso_of_retractArrow
    (f' := ((toVector C Q D ls).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)
    { i := Arrow.homMk (ι.app K.obj) (ι.app L.obj) (ι.naturality f.hom).symm
      r := Arrow.homMk (π.app K.obj) (π.app L.obj) (π.naturality f.hom).symm
      retract := Arrow.hom_ext _ _ (hιπ K.obj) (hιπ L.obj) }

/-- The space `(e(s) H^i X)_j` of an object `X` of a block of `𝒱^λ`: the cohomology in degree
`i` of the internal degree `j` part, cut by the idempotent of the triple `s`, of a complex that
represents `X`, as a functor on the derived category.

See more: webster-knot-invariants-higher-rep p.84
Convention: internal degrees in units of 1/D; the piece cut by e(s) is computed before cohomology, which is the same. -/
noncomputable def cohomology (s : StendhalTriple ls ν) (i j : ℤ) :
    ScaledDerivedCategory C Q D ls ν ⥤ ModuleCat.{max u v} k :=
  Localization.Construction.lift
    ((scaledComplexes C Q D ls ν).ι ⋙
      (piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{max u v} k) (ComplexShape.up ℤ) i)
    fun K L f hf => by
      have := quasiIso_map_piece C Q D ls s j f hf
      exact (inferInstance : IsIso (HomologicalComplex.homologyMap
        (((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) i))

end Cohomology

end FoamCat.Webster
