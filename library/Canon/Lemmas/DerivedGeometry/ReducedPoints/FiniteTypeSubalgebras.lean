import Canon.Lemmas.DerivedGeometry.ReducedPoints.Algebra
import Mathlib.Algebra.Algebra.Subalgebra.Directed
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# An algebra is the filtered colimit of its subalgebras of finite type

The finitely generated subalgebras of an algebra are directed by inclusion, their colimit in
commutative algebras is the algebra, and when the algebra is reduced they are all reduced. So a
functor preserving filtered colimits of discrete algebras is determined on reduced algebras by its
values on reduced algebras of finite type.

## Main results

* `ReducedPoints.diagram`, `ReducedPoints.cocone`: the diagram of finitely generated subalgebras.
* `ReducedPoints.isColimitCocone`: the algebra is its colimit.
-/

universe u

open CategoryTheory Limits

namespace ReducedPoints

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The finitely generated subalgebras of `A`. -/
abbrev FGSubalgebra : Type u := {S : Subalgebra k A // S.FG}

instance : IsDirectedOrder (FGSubalgebra A) :=
  ⟨fun S T => ⟨⟨S.1 ⊔ T.1, S.2.sup T.2⟩, (le_sup_left : S.1 ≤ S.1 ⊔ T.1),
    (le_sup_right : T.1 ≤ S.1 ⊔ T.1)⟩⟩

instance : Nonempty (FGSubalgebra A) := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩

/-- The diagram of finitely generated subalgebras. -/
def diagram : FGSubalgebra A ⥤ CommAlgCat.{u} k where
  obj S := CommAlgCat.of k S.1
  map h := CommAlgCat.ofHom (Subalgebra.inclusion (Subtype.coe_le_coe.mpr h.le))

/-- The cocone of inclusions of finitely generated subalgebras. -/
def cocone : Cocone (diagram A) where
  pt := A
  ι := { app := fun S => CommAlgCat.ofHom S.1.val }

/-- Each member of the diagram is of finite type. -/
theorem finiteType_diagram (S : FGSubalgebra A) : Algebra.FiniteType k ((diagram A).obj S) :=
  (Subalgebra.fg_iff_finiteType _).mp S.2

/-- Each member of the diagram of a reduced algebra is reduced. -/
theorem isReduced_diagram [IsReduced A] (S : FGSubalgebra A) : IsReduced ((diagram A).obj S) :=
  isReduced_of_injective S.1.val Subtype.val_injective

/-- Every element lies in a finitely generated subalgebra. -/
theorem iSup_fgSubalgebra : ⨆ S : FGSubalgebra A, S.1 = ⊤ :=
  eq_top_iff.mpr fun a _ =>
    le_iSup (fun S : FGSubalgebra A => S.1)
      ⟨Algebra.adjoin k {a}, ⟨{a}, by simp⟩⟩ (Algebra.self_mem_adjoin_singleton k a)

/-- The finitely generated subalgebras are directed. -/
theorem directed_fgSubalgebra : Directed (· ≤ ·) fun S : FGSubalgebra A => S.1 := fun S T =>
  let ⟨U, hS, hT⟩ := exists_ge_ge S T
  ⟨U, hS, hT⟩

variable {A}

/-- The component of a cocone at a finitely generated subalgebra, as a map of algebras. -/
def component (c : Cocone (diagram A)) (S : FGSubalgebra A) : S.1 →ₐ[k] c.pt :=
  (c.ι.app S).hom

/-- The components of a cocone are compatible with inclusions. -/
theorem component_inclusion (c : Cocone (diagram A)) (S T : FGSubalgebra A) (h : S.1 ≤ T.1) :
    component c S = (component c T).comp (Subalgebra.inclusion h) :=
  congr(($(c.w (homOfLE (Subtype.coe_le_coe.mp h)))).hom).symm

/-- The map out of the algebra given by a cocone on its finitely generated subalgebras. -/
noncomputable def descHom (c : Cocone (diagram A)) : (A : Type u) →ₐ[k] c.pt :=
  (Subalgebra.iSupLift (fun S : FGSubalgebra A => S.1) (directed_fgSubalgebra A) (component c)
    (component_inclusion c) ⊤
    (iSup_fgSubalgebra A).ge).comp Subalgebra.topEquiv.symm.toAlgHom

/-- The map given by a cocone restricts to its components. -/
theorem descHom_coe (c : Cocone (diagram A)) (S : FGSubalgebra A) (x : S.1) :
    descHom c (x : A) = component c S x :=
  Subalgebra.iSupLift_mk (fun S : FGSubalgebra A => S.1) (dir := directed_fgSubalgebra A)
    (hf := component_inclusion c) x _

variable (A)

/-- An algebra is the colimit of its finitely generated subalgebras. -/
noncomputable def isColimitCocone : IsColimit (cocone A) where
  desc c := CommAlgCat.ofHom (descHom c)
  fac c S := CommAlgCat.hom_ext (AlgHom.ext (descHom_coe c S))
  uniq c m hm := CommAlgCat.hom_ext <| AlgHom.ext fun (a : A) => by
    let S : FGSubalgebra A := ⟨Algebra.adjoin k {a}, ⟨{a}, by simp⟩⟩
    exact (congr(($(hm S)).hom ⟨a, Algebra.self_mem_adjoin_singleton k a⟩) : _).trans
      (descHom_coe c S ⟨a, Algebra.self_mem_adjoin_singleton k a⟩).symm

end ReducedPoints
