import Canon.AlgebraicGeometry.Group.Torsor.Connection
import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Canon.AlgebraicGeometry.Hitchin.Cameral
import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.AlgebraicGeometry.AffineGrassmannian.SemiInfiniteOrbit
import Canon.LinearAlgebra.RootSystem.WeightLattice
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Sites.InducedTopology
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Flat.TorsionFree

noncomputable section
universe u w v₁ v₂ v₃ v₄ u₁ u₂

open Matrix MatrixGroups

namespace Matrix.SpecialLinearGroup
variable (R : Type*) [CommRing R]

/-- The upper unipotent `!![1, x; 0, 1]`, the image of `u_α(x)` in `G^α ≅ SL₂`: Mathlib's
transvection `1 + x E₀₁`.
See more: donagi-pantev-langlands-hitchin, §A.1.3, pp. 69-70, prose.
Catalogue: rt-con-root-sl2-subgroup. -/
abbrev rootUpperUnipotent (x : R) : SL(2, R) := transvection (show (0 : Fin 2) ≠ 1 by decide) x

/-- The lower unipotent `!![1, 0; x, 1]`, the image of `u_{-α}(x)` in `G^α ≅ SL₂`: Mathlib's
transvection `1 + x E₁₀`.
See more: donagi-pantev-langlands-hitchin, §A.1.3, pp. 69-70, prose.
Catalogue: rt-con-root-sl2-subgroup. -/
abbrev rootLowerUnipotent (x : R) : SL(2, R) := transvection (show (1 : Fin 2) ≠ 0 by decide) x

/-- The lifted coroot `α^∨ : 𝔾_m ≅ T^α`, `t ↦ diag(t, t⁻¹)`.
See more: donagi-pantev-langlands-hitchin, §A.1.3, pp. 69-70, prose.
Catalogue: rt-con-root-sl2-subgroup. -/
def corootHom : Rˣ →* SL(2, R) where
  toFun t := ⟨!![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)], by
    simp only [det_fin_two_of, Units.mul_inv, mul_zero, sub_zero]⟩
  map_one' := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' s t := Subtype.ext <| by
    change !![((s * t : Rˣ) : R), 0; 0, (((s * t)⁻¹ : Rˣ) : R)] =
      !![(s : R), 0; 0, ((s⁻¹ : Rˣ) : R)] * !![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)]
    rw [mul_fin_two]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_mul, mul_inv, mul_zero, zero_mul, add_zero, zero_add, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        cons_val_fin_one]

/-- The matrix of `u_α(x)` is `!![1, x; 0, 1]`.
See more: donagi-pantev-langlands-hitchin, §A.1.3, pp. 69-70, prose.
Catalogue: rt-con-root-sl2-subgroup. -/
@[simp] lemma rootUpperUnipotent_coe (x : R) :
    ((rootUpperUnipotent R x : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = !![1, x; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [transvection_coe, add_apply, one_apply, single_apply, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, if_true, if_false, and_true, and_false, add_zero, zero_add, one_ne_zero,
      zero_ne_one]

/-- The matrix of `u_{-α}(x)` is `!![1, 0; x, 1]`.
See more: donagi-pantev-langlands-hitchin, §A.1.3, pp. 69-70, prose.
Catalogue: rt-con-root-sl2-subgroup. -/
@[simp] lemma rootLowerUnipotent_coe (x : R) :
    ((rootLowerUnipotent R x : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = !![1, 0; x, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [transvection_coe, add_apply, one_apply, single_apply, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, if_true, if_false, and_true, and_false, add_zero, zero_add, one_ne_zero,
      zero_ne_one]

/-- The matrix of `α^∨(t)` is `diag(t, t⁻¹)`.
See more: donagi-pantev-langlands-hitchin, §A.1.3, pp. 69-70, prose.
Catalogue: rt-con-root-sl2-subgroup. -/
@[simp] lemma corootHom_apply (t : Rˣ) :
    ((corootHom R t : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      !![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)] := rfl

/-- The maximal torus `T^α ⊆ G^α ≅ SL₂`, the image of `α^∨`.
See more: donagi-pantev-langlands-hitchin, §A.1.3, pp. 69-70, prose.
Catalogue: rt-con-root-sl2-subgroup. -/
def diagonalTorus : Subgroup SL(2, R) := (corootHom R).range

/-- `L^α = N(T^α) ∖ T^α ⊆ SL₂`, the antidiagonal matrices `!![0, b; -b⁻¹, 0]`.
See more: donagi-pantev-langlands-hitchin, §A.1.3, p. 70, prose.
Catalogue: rt-def-c-torsor-l-normalizer-root-sl2-s-torus. -/
def antidiagonal : Set SL(2, R) := {g | g 0 0 = 0 ∧ g 1 1 = 0}

/-- `L^α` as a `𝔾_m`-torsor: `t • n = n · α^∨(t)`, the `T^α`-action through `α^∨`.
See more: donagi-pantev-langlands-hitchin, §A.1.3, p. 70, prose.
Catalogue: rt-def-c-torsor-l-normalizer-root-sl2-s-torus. -/
instance instMulActionUnitsAntidiagonal : MulAction Rˣ (antidiagonal R) where
  smul t n := ⟨n * corootHom R t, by
    have h := n.2; simp only [antidiagonal, Set.mem_ofPred_eq] at h ⊢
    simp only [coe_mul, corootHom_apply, mul_apply, Fin.sum_univ_two, Fin.isValue, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, h, zero_mul,
      mul_zero, add_zero, and_self]⟩
  one_smul n := Subtype.ext (by change (n : SL(2, R)) * corootHom R 1 = n; rw [map_one, mul_one])
  mul_smul s t n := Subtype.ext (by
    change (n : SL(2, R)) * corootHom R (s * t) = n * corootHom R t * corootHom R s
    rw [mul_comm s t, map_mul, mul_assoc])

end Matrix.SpecialLinearGroup

namespace HopfAlgebra.SplitReductiveGroup
variable {k : Type u₁} [CommRing k] {H : Type u₂} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]

open Matrix.SpecialLinearGroup in
/-- The root `SL₂` of `α = root i`: natural `SL₂(R) → G(R)`, `u_{±α}` and `α^∨` on `SL₂`'s. The
`k`-algebras `R` range over a universe containing those of `k` and `H`, so `k` and `k[SL₂]`
themselves are among them and the laws hold at the universal point.
See more: donagi-pantev-langlands-hitchin, §A.1.3, pp. 69-70, prose.
Catalogue: rt-con-root-sl2-subgroup. -/
structure RootSL2 (G : SplitReductiveGroup k H ι X Y) (i : ι) where
  /-- `G^α(R) = SL₂(R) → G(R)`. -/
  toHom (R : Type (max u₁ u₂ w)) [CommRing R] [Algebra k R] : SL(2, R) →* Points k H R
  toHom_map {R S : Type (max u₁ u₂ w)} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (g : SL(2, R)) :
    pointsMap k H f (toHom R g) = toHom S (map (f : R →+* S) g)
  /-- `u_α : 𝔾_a → G`. -/
  rootHom : H →ₐ[k] Polynomial k
  /-- `u_{-α} : 𝔾_a → G`. -/
  negRootHom : H →ₐ[k] Polynomial k
  isRootHom : IsRootHom (G.torus : H →ₐ[k] _) (G.rootDatum.root i) rootHom
  isRootHom_neg : IsRootHom (G.torus : H →ₐ[k] _) (-G.rootDatum.root i) negRootHom
  toHom_upper (R : Type (max u₁ u₂ w)) [CommRing R] [Algebra k R] (x : R) :
    toHom R (rootUpperUnipotent R x) = rootPoint rootHom x
  toHom_lower (R : Type (max u₁ u₂ w)) [CommRing R] [Algebra k R] (x : R) :
    toHom R (rootLowerUnipotent R x) = rootPoint negRootHom x
  toHom_coroot (R : Type (max u₁ u₂ w)) [CommRing R] [Algebra k R] (t : Rˣ) :
    toHom R (corootHom R t) = torusPoint (G.torus : H →ₐ[k] _)
      (cocharacterPoint (G.rootDatum.coroot' i) t)

end HopfAlgebra.SplitReductiveGroup

/-- The local equations of `I`: nonzerodivisors `f` with `I = (f)`.
See more: donagi-pantev-langlands-hitchin, §A.1.1, p. 68, prose.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
def Ideal.localEquations {A : Type*} [CommRing A] (I : Ideal A) : Set A :=
  {f | f ∈ nonZeroDivisors A ∧ I = Ideal.span {f}}

/-- Units act on local equations by `v • f = v⁻¹ f`: the frames `1/f` of `O(D)`, scaled by `v`.
See more: donagi-pantev-langlands-hitchin, §A.1.1, p. 68, prose.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
instance Ideal.localEquations.instMulAction {A : Type*} [CommRing A] (I : Ideal A) :
    MulAction Aˣ I.localEquations where
  smul v f := ⟨((v⁻¹ : Aˣ) : A) * f, Submonoid.mul_mem _ (Units.isUnit _).mem_nonZeroDivisors f.2.1,
    f.2.2.trans (Ideal.span_singleton_mul_left_unit (Units.isUnit _) _).symm⟩
  one_smul f := Subtype.ext (by
    change ((1⁻¹ : Aˣ) : A) * f = f; simp only [inv_one, Units.val_one, one_mul])
  mul_smul s t f := Subtype.ext (by
    change (((s * t)⁻¹ : Aˣ) : A) * f = ((s⁻¹ : Aˣ) : A) * (((t⁻¹ : Aˣ) : A) * f)
    rw [_root_.mul_inv_rev, Units.val_mul]; ring)

namespace AlgebraicGeometry
open CategoryTheory Opposite
variable {C : Scheme.{u}} {W : Type v₁} [Group W] (X : Action (Over C) W) {ι : Type v₂} (s : ι → W)

/-- `R^α = O_{C̃}(D^α)^×` as a presheaf on affine opens: `U ↦` the local equations of
`D^α = C̃^{s_α}` on `U`, restricted along `V ≤ U` (restriction between affine opens is flat, so
local equations restrict to local equations).
See more: donagi-pantev-langlands-hitchin, §A.1.1, p. 68, prose.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
def rootBundle (i : ι) : X.V.left.affineOpensᵒᵖ ⥤ Type u where
  obj U := ((Scheme.Hom.ker (fixedLocusι X (s i))).ideal U.unop).localEquations
  map {U V} h := TypeCat.ofHom fun f =>
    ⟨X.V.left.presheaf.map (homOfLE (X := X.V.left.Opens) h.unop.le).op f.1, by
      have hfl : RingHom.Flat (X.V.left.presheaf.map
          (homOfLE (X := X.V.left.Opens) h.unop.le).op).hom := by
        have e : (𝟙 X.V.left : X.V.left ⟶ _).appLE U.unop V.unop h.unop.le =
            X.V.left.presheaf.map (homOfLE (X := X.V.left.Opens) h.unop.le).op := by
          unfold Scheme.Hom.appLE
          simp only [Scheme.Hom.id_base, Scheme.Hom.id_app, homOfLE_leOfHom]
          exact Category.id_comp _
        rw [← e]
        exact HasRingHomProperty.appLE (P := @Flat) (𝟙 X.V.left) inferInstance U.unop V.unop _
      algebraize [(X.V.left.presheaf.map (homOfLE (X := X.V.left.Opens) h.unop.le).op).hom]
      have hr := Module.Flat.isSMulRegular_of_nonZeroDivisors
        (M := Γ(X.V.left, V.unop)) f.2.1
      exact mem_nonZeroDivisors_iff_right.mpr fun x hx => hr (by
        change _ * x = _ * 0
        rw [mul_zero, mul_comm]; exact hx),
    (((Scheme.Hom.ker (fixedLocusι X (s i))).map_ideal h.unop.le).symm.trans
      (congrArg (Ideal.map _) f.2.2)).trans (by rw [Ideal.map_span, Set.image_singleton]; rfl)⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (by
    change X.V.left.presheaf.map (𝟙 _) f.1 = f.1
    rw [CategoryTheory.Functor.map_id]; rfl)
  map_comp {U V U'} h h' := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (by
    change X.V.left.presheaf.map ((homOfLE (X := X.V.left.Opens) h.unop.le).op ≫
      (homOfLE (X := X.V.left.Opens) h'.unop.le).op) f.1 = _
    rw [CategoryTheory.Functor.map_comp]; rfl)

/-- The `Γ(U)^×`-action on `R^α(U)`, `v • f = v⁻¹ f`; it commutes with restriction.
See more: donagi-pantev-langlands-hitchin, §A.1.1, p. 68, prose.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
instance rootBundle.instMulAction (i : ι) (U : X.V.left.affineOpensᵒᵖ) :
    MulAction Γ(X.V.left, U.unop)ˣ ((rootBundle X s i).obj U) :=
  Ideal.localEquations.instMulAction _

/-- The presheaf contracted product on affine opens, `U ↦ R^α(U) ×^{Γ(U)^×} T(U)`,
`[v • f, t] = [f, α^∨(v) t]`, with `T(U) = Hom(X^*(T), Γ(U))` as in `torusPoint`; not a sheaf.
`R^{ρ_α} = α^∨(R^α)` is its sheafification `rootTorusSheaf`.
See more: donagi-pantev-langlands-hitchin, §A.1.1, p. 68, prose.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
def rootTorusBundle {M : Type v₃} {N : Type v₄} [AddCommGroup M] [AddCommGroup N]
    (P : RootDatum ι M N) (i : ι) : X.V.left.affineOpensᵒᵖ ⥤ Type (max u v₃) where
  obj U := Quot fun p q : (rootBundle X s i).obj U × (Multiplicative M →* Γ(X.V.left, U.unop)) =>
    ∃ v : Γ(X.V.left, U.unop)ˣ, p.1 = v • q.1 ∧
      q.2 = HopfAlgebra.cocharacterPoint (P.coroot' i) v * p.2
  map {U V} h := TypeCat.ofHom <| Quot.map
    (fun p => ((rootBundle X s i).map h p.1,
      (X.V.left.presheaf.map (homOfLE (X := X.V.left.Opens) h.unop.le).op).hom.toMonoidHom.comp
        p.2))
    (by
      rintro p q ⟨v, h1, h2⟩
      refine ⟨Units.map (X.V.left.presheaf.map
        (homOfLE (X := X.V.left.Opens) h.unop.le).op).hom.toMonoidHom v, ?_, ?_⟩
      · refine Subtype.ext ?_
        change _ = _ * X.V.left.presheaf.map _ q.1.1
        rw [h1]
        exact map_mul _ _ _
      · refine MonoidHom.ext fun χ => ?_
        simp only [h2, MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul,
          HopfAlgebra.cocharacterPoint, Units.coeHom_apply, zpowersHom_apply,
          RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
        rw [← map_zpow]; rfl)
  map_id U := ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with
    | mk p =>
      refine congrArg (Quot.mk _) (Prod.ext ?_ (MonoidHom.ext fun χ => ?_))
      · exact ConcreteCategory.congr_hom ((rootBundle X s i).map_id U) p.1
      · change X.V.left.presheaf.map (𝟙 _) (p.2 χ) = p.2 χ
        rw [CategoryTheory.Functor.map_id]; rfl
  map_comp {U V U'} h h' := ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with
    | mk p =>
      refine congrArg (Quot.mk _) (Prod.ext ?_ (MonoidHom.ext fun χ => ?_))
      · exact ConcreteCategory.congr_hom ((rootBundle X s i).map_comp h h') p.1
      · change X.V.left.presheaf.map ((homOfLE (X := X.V.left.Opens) h.unop.le).op ≫
          (homOfLE (X := X.V.left.Opens) h'.unop.le).op) (p.2 χ) = _
        rw [CategoryTheory.Functor.map_comp]; rfl

/-- The `T(U)`-action on `R^{ρ_α}(U)`, `t • [f, s] = [f, t s]`.
See more: donagi-pantev-langlands-hitchin, §A.1.1, p. 68, prose.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
instance rootTorusBundle.instMulAction {M : Type v₃} {N : Type v₄} [AddCommGroup M]
    [AddCommGroup N] (P : RootDatum ι M N) (i : ι) (U : X.V.left.affineOpensᵒᵖ) :
    MulAction (Multiplicative M →* Γ(X.V.left, U.unop)) ((rootTorusBundle X s P i).obj U) where
  smul t := Quot.map (fun p => (p.1, t * p.2)) (by
    rintro p q ⟨v, h1, h2⟩
    exact ⟨v, h1, by rw [h2, mul_left_comm]⟩)
  one_smul q := by
    induction q using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (Prod.ext rfl (one_mul p.2))
  mul_smul t t' q := by
    induction q using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (Prod.ext rfl (mul_assoc t t' p.2))

/-- The inclusion of the affine opens of `Y` into its opens (a basis, so cover-dense).
See more: donagi-pantev-langlands-hitchin, §A.1.1, p. 68, prose.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
def Scheme.affineOpensInclusion (Y : Scheme.{u}) : Y.affineOpens ⥤ Y.Opens :=
  Monotone.functor (f := ((↑) : Y.affineOpens → Y.Opens)) fun _ _ h => h

/-- The site of affine opens of `Y`: the topology induced from the Zariski topology of `Y` along
`affineOpensInclusion`.
See more: donagi-pantev-langlands-hitchin, §A.1.1, p. 68, prose.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
def Scheme.affineOpensTopology (Y : Scheme.{u}) : GrothendieckTopology Y.affineOpens :=
  Y.affineOpensInclusion.inducedTopology (Opens.grothendieckTopology Y)

/-- The torus `T` on affine opens, `U ↦ T(U) = Hom(X^*(T), Γ(U))` as in `torusPoint`.
See more: donagi-pantev-langlands-hitchin, §A.1.1, p. 68, prose.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
def Scheme.torusPresheaf (Y : Scheme.{u}) (M : Type v₃) [AddCommGroup M] :
    Y.affineOpensᵒᵖ ⥤ Type (max u v₃) where
  obj U := Multiplicative M →* Γ(Y, U.unop)
  map h := TypeCat.ofHom fun t =>
    (Y.presheaf.map (homOfLE (X := Y.Opens) h.unop.le).op).hom.toMonoidHom.comp t
  map_id U := ConcreteCategory.hom_ext _ _ fun t => MonoidHom.ext fun χ => by
    change Y.presheaf.map (𝟙 _) (t χ) = t χ
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp h h' := ConcreteCategory.hom_ext _ _ fun t => MonoidHom.ext fun χ => by
    change Y.presheaf.map ((homOfLE (X := Y.Opens) h.unop.le).op ≫
      (homOfLE (X := Y.Opens) h'.unop.le).op) (t χ) = _
    rw [CategoryTheory.Functor.map_comp]; rfl

/-- The action `T × R^{ρ_α} → R^{ρ_α}` of presheaves, `(t, [f, s]) ↦ [f, t s]`.
See more: donagi-pantev-langlands-hitchin, §A.1.1, p. 68, prose.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
def rootTorusBundle.act {M : Type v₃} {N : Type v₄} [AddCommGroup M] [AddCommGroup N]
    (P : RootDatum ι M N) (i : ι) :
    FunctorToTypes.prod (X.V.left.torusPresheaf M) (rootTorusBundle X s P i) ⟶
      rootTorusBundle X s P i where
  app U := TypeCat.ofHom fun p =>
    (show Multiplicative M →* Γ(X.V.left, U.unop) from p.1) • p.2
  naturality U V h := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨t, q⟩ := p
    induction q using Quot.ind with
    | mk p =>
      refine congrArg (Quot.mk _) (Prod.ext rfl (MonoidHom.ext fun χ => ?_))
      exact (map_mul (X.V.left.presheaf.map (homOfLE (X := X.V.left.Opens) h.unop.le).op).hom
        _ _).symm

/-- `R^{ρ_α} = α^∨(R^α) ∈ Bun_{C̃, T}`: the sheafification of the presheaf contracted product
`rootTorusBundle` on the site of affine opens of `C̃`.
See more: donagi-pantev-langlands-hitchin, §A.1.1, p. 68, prose.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
def rootTorusSheaf {M : Type v₃} {N : Type v₄} [AddCommGroup M] [AddCommGroup N]
    (P : RootDatum ι M N) (i : ι) : Sheaf X.V.left.affineOpensTopology (Type (max u v₃)) :=
  (presheafToSheaf _ _).obj (rootTorusBundle X s P i)

/-- The `T`-action on `R^{ρ_α}`: the sheafification of `rootTorusBundle.act`, an action of the
sheafified `T` (sheafification preserves binary products).
See more: donagi-pantev-langlands-hitchin, §A.1.1, p. 68, prose.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
def rootTorusSheaf.act {M : Type v₃} {N : Type v₄} [AddCommGroup M] [AddCommGroup N]
    (P : RootDatum ι M N) (i : ι) :
    (presheafToSheaf _ _).obj (X.V.left.torusPresheaf M) ⨯ rootTorusSheaf X s P i ⟶
      rootTorusSheaf X s P i :=
  (Limits.PreservesLimitPair.iso (presheafToSheaf _ _) _ _).inv ≫
    (presheafToSheaf _ _).map
      ((FunctorToTypes.binaryProductIso _ _).hom ≫ rootTorusBundle.act X s P i)

end AlgebraicGeometry

namespace RootPairing.Base
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N} (b : P.Base)

/-- `μ` is quasi-minuscule: the short dominant coroot of a simple factor, that is, `μ` is dominant
and the coroot of some `β > 0`, with `⟨α, μ⟩ ≤ 1` for every other `α > 0`. So `μ ≠ 0`, `μ` is not
minuscule and `⟨α, μ⟩ ≤ 2` for `α > 0`. The source defines it by these three clauses and then says
that `μ` is the short dominant coroot; the clauses alone also admit `2ω₁^∨` in type `A₂`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-quasi-minuscule-coweight. -/
def IsQuasiMinuscule (μ : N) : Prop :=
  μ ∈ b.dominantCoweights ∧
    ∃ i, b.IsPos i ∧ P.coroot i = μ ∧ ∀ j, b.IsPos j → j ≠ i → P.toLinearMap (P.root j) μ ≤ 1

/-- `λ : 𝔾_m → H_ad` as `ρ̌ ∈ X_*(T_ad) = Hom(ℤΦ, ℤ)`: the value `1` at every simple root.
See more: beilinson-drinfeld-hitchin, §3.4.1, unnumbered (eq. 54).
Catalogue: rt-con-cocharacters-lambda-gm-h-ad-lambda-gm-h-lifting-f-had-isomor. -/
def rhoCheckAdjoint : Module.Dual ℤ (P.rootSpan ℤ) := b.toWeightBasisInt.sumCoords

/-- The map `X_*(T) → X_*(T_ad) = Hom(ℤΦ, ℤ)` of `T → T_ad = T/Z`.
See more: beilinson-drinfeld-hitchin, §3.4.1, unnumbered (eq. 54).
Catalogue: rt-con-cocharacters-lambda-gm-h-ad-lambda-gm-h-lifting-f-had-isomor. -/
def _root_.RootPairing.toAdjointCocharacter (Q : RootDatum ι M N) :
    N →ₗ[ℤ] Module.Dual ℤ (Q.rootSpan ℤ) :=
  Q.toLinearMap.flip.compl₂ (Q.rootSpan ℤ).subtype

open Classical in
/-- `λ# : 𝔾_m → H` as `2ρ̌ ∈ X_*(T)`, the sum of the positive coroots.
See more: beilinson-drinfeld-hitchin, §3.4.1, unnumbered (eq. 54).
Catalogue: rt-con-cocharacters-lambda-gm-h-ad-lambda-gm-h-lifting-f-had-isomor. -/
def twoRhoCheck [Fintype ι] : N := ∑ i ∈ Finset.univ.filter b.IsPos, P.coroot i

end RootPairing.Base

namespace LieAlgebra
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] (b : Module.Basis ι k L)

/-- `ad x` on `S(𝔤) = k[X_j]`, `X_j = b j`: the derivation with `X_j ↦ [x, b j]`.
See more: fgkv-geometric-whittaker, §6.5, prose, p.29.
Catalogue: rt-def-harmonic-polynomials. -/
def symmetricAdjointField (x : L) : Derivation k (MvPolynomial ι k) (MvPolynomial ι k) :=
  MvPolynomial.mkDerivation k fun j => Finsupp.linearCombination k MvPolynomial.X (b.repr ⁅x, b j⁆)

/-- The apolar pairing `⟨u, f⟩ = (∂(u) f)(0) = Σ_a a! u_a f_a` of `S(𝔤)` with `R(𝔤)`.
See more: fgkv-geometric-whittaker, §6.5, prose, p.29.
Catalogue: rt-def-harmonic-polynomials. -/
def apolarPairing (u : MvPolynomial ι k) : MvPolynomial ι k →ₗ[k] k :=
  ∑ a ∈ u.support, (u.coeff a * a.prod fun _ n => (n.factorial : k)) • MvPolynomial.lcoeff k a

/-- Kostant's harmonics `H(𝔤) ⊆ R(𝔤)` in characteristic `0`: `∂(u) f = 0` for `u ∈ J₊`, i.e.
`f ⊥ J₊ S(𝔤)` apolarly (in characteristic `p` the pairing degenerates: `X_j^p` is orthogonal to
everything).
See more: fgkv-geometric-whittaker, §6.5, prose, p.29.
Catalogue: rt-def-harmonic-polynomials. -/
def harmonicPolynomials [CharZero k] : Submodule k (MvPolynomial ι k) :=
  ⨅ u ∈ Ideal.span {v | MvPolynomial.constantCoeff v = 0 ∧ ∀ x, symmetricAdjointField b x v = 0},
    LinearMap.ker (apolarPairing u)

end LieAlgebra
