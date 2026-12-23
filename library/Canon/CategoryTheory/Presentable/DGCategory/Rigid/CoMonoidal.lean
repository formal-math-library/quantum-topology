import Canon.CategoryTheory.Presentable.DGCategory.Rigid.Algebra
import Canon.CategoryTheory.Presentable.DGCategory.Rigid.Coalgebra
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic

universe w u

open CategoryTheory Simplicial InfinityCat ComplementaryLemmas

noncomputable section

namespace SSet

variable {R : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}

/-- A *co-monoidal DG category* over `R`: a coalgebra in `R-mod` with its tensor product over `R`. So
its comultiplication `K ⟶ K ⊗ K` and its counit `K ⟶ R` are `R`-linear and preserve colimits, and they
are coassociative and counital up to all higher homotopies.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §D.3.2, unnumbered.
Catalogue: rt-con-co-monoidal-category-o-co. -/
def CoMonoidalDGCatCont (R : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌) : Type (u + 1) :=
  {K // IsCoalgebraObject (linearCategories.{w} R) K}

/-- An object of `K-comod`, for a co-monoidal DG category `K` over `R`: a left comodule over `K` in
`R-mod`. So it is an `R`-linear infinity-category `M` with an `R`-linear coaction `M ⟶ K ⊗ M` that
preserves colimits and is coassociative and counital up to all higher homotopies.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §D.3.2, (D.7).
Catalogue: rt-con-functor-o-mod-o-co-comod-via-right-adjoint-action. -/
def CoMonoidalDGCatCont.Comodule (K : CoMonoidalDGCatCont R) : Type (u + 1) :=
  {N : _ ⟶ (selfTensored (linearCategories.{w} R) : SSet) //
    IsLeftComodule (linearCategories R) (selfTensored.toOperad _) N ∧
      N ≫ selfTensored.toOperad _ = K.1}

end SSet

end

namespace UniversalEnvelopingAlgebra

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The principal anti-involution of `U(𝔤)`, `x ↦ -x` on `𝔤`, as an algebra map `U → Uᵐᵒᵖ`: the
lift of `antipodeLieHom`, so that its `unop` is the antipode.
See more: Frenkel–Gaitsgory, Local geometric Langlands and affine Kac–Moody algebras, §7.6, prose.
Catalogue: rt-con-involution-z. -/
noncomputable def negAntiHom :
    UniversalEnvelopingAlgebra R L →ₐ[R] (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ :=
  lift R (antipodeLieHom R L)

/-- The involution `τ` of the centre `Z(U(𝔤))` that the principal anti-involution of `U(𝔤)` induces.
See more: Frenkel–Gaitsgory, Local geometric Langlands and affine Kac–Moody algebras, §7.6, prose.
Catalogue: rt-con-involution-z. -/
noncomputable def centerInvolution :
    Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R]
      Subalgebra.center R (UniversalEnvelopingAlgebra R L) :=
  have inv (a) : (negAntiHom R L (negAntiHom R L a).unop).unop = a := by
    have key : (AlgEquiv.opOp R _).symm.toAlgHom.comp
        ((AlgHom.op (negAntiHom R L)).comp (negAntiHom R L)) = AlgHom.id R _ := by
      apply hom_ext; apply LieHom.ext; intro x
      simp only [negAntiHom, antipodeLieHom, ι_apply, MulOpposite.op_neg, AlgHom.toLieHom_comp,
        LieHom.coe_comp, AlgHom.coe_toLieHom, AlgEquiv.coe_toAlgHom, Function.comp_apply,
        lift_ι_apply', LieHom.coe_mk, AlgHom.op_apply_apply, MulOpposite.unop_op, map_neg, neg_neg,
        AlgEquiv.opOp_symm_apply, AlgHom.toLieHom_id, LieHom.id_comp]
    exact DFunLike.congr_fun key a
  have mem (z : Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
      (negAntiHom R L z).unop ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L) :=
    Subalgebra.mem_center_iff.2 fun b => by
      rw [← inv b, ← MulOpposite.unop_mul, ← map_mul, ← MulOpposite.unop_mul, ← map_mul,
        Subalgebra.mem_center_iff.1 z.2]
  { toFun := fun z => ⟨(negAntiHom R L z).unop, mem z⟩
    map_one' := by ext; simp only [OneMemClass.coe_one, map_one, MulOpposite.unop_one]
    map_mul' := fun z z' => by
      ext
      simp only [MulMemClass.coe_mul, map_mul, MulOpposite.unop_mul,
        Subalgebra.mem_center_iff.1 (mem z), MulMemClass.mk_mul_mk]
    map_zero' := by ext; simp only [ZeroMemClass.coe_zero, map_zero, MulOpposite.unop_zero]
    map_add' := fun z z' => by
      ext; simp only [AddMemClass.coe_add, map_add, MulOpposite.unop_add, AddMemClass.mk_add_mk]
    commutes' := fun t => by
      ext
      simp only [SubalgebraClass.coe_algebraMap, AlgHom.commutes, MulOpposite.algebraMap_apply,
        MulOpposite.unop_op] }

end UniversalEnvelopingAlgebra
