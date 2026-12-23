/-
The points of the quotient of an affine group by conjugation.
-/
import Canon.DerivedGeometry.QuotientPrestack
import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Points of the quotient of an affine group by conjugation

For a homomorphism `ι : H ⟶ G` of affine groups the quotient `H/H` of `H` by conjugation is a stack
over the classifying stack of `G`. Its points over the trivial `G`-torsors are the pairs of an
element of `G` and one of `H`, up to the action of `H`.

## Main definitions

All names are in `ComplementaryLemmas.ConjugationPoints`.

* `translation a g`, `ofAlgebra f`: the morphisms of trivial torsors that belong to an element of
  `G` and to a homomorphism of algebras.
* `points ι`, `point ι`: the functor, and the point that belongs to an element of `H`.
* `kernel ι π`: the points that come from the kernel of a homomorphism to a commutative group.
* `completion Q P`: the points whose restrictions to objects with a property lie in a subfunctor.
-/

universe w v u

noncomputable section

open CategoryTheory Opposite DerivedGeometry.ActedFunctor

namespace ComplementaryLemmas.ConjugationPoints

section Subfunctor

variable {D : Type u} [Category.{v} D] {F : D ⥤ Type v} {a : D}

/-- A point factors through a subfunctor if it lies in it. -/
theorem exists_comp_ι_iff (P : Subfunctor F) (x : coyoneda.obj (op a) ⟶ F) :
    (∃ y, y ≫ P.ι = x) ↔ coyonedaEquiv x ∈ P.obj a := by
  refine ⟨?_, fun h => ⟨Subfunctor.lift x ?_, Subfunctor.lift_ι _ _⟩⟩
  · rintro ⟨y, rfl⟩
    exact (coyonedaEquiv y).2
  · rintro b _ ⟨f, rfl⟩
    rw [← map_coyonedaEquiv]
    exact P.map f h

/-- The points whose restrictions to the objects with the property `Q` lie in `P`. -/
def completion (Q : ObjectProperty D) (P : Subfunctor F) : Subfunctor F where
  obj a := {c | ∀ (b : D) (f : a ⟶ b), Q b → F.map f c ∈ P.obj b}
  map f c h b g hb := by
    have := h b (f ≫ g) hb
    rwa [F.map_comp] at this

theorem le_completion (Q : ObjectProperty D) (P : Subfunctor F) : P ≤ completion Q P :=
  fun _ _ h _ f _ => P.map f h

/-- A point factors through the completion if its restrictions to the objects with the property `Q`
factor through `P`. -/
theorem exists_comp_completion_iff (Q : ObjectProperty D) (P : Subfunctor F)
    (x : coyoneda.obj (op a) ⟶ F) : (∃ y, y ≫ (completion Q P).ι = x) ↔
      ∀ (b : D) (f : a ⟶ b), Q b → ∃ y, y ≫ P.ι = coyoneda.map f.op ≫ x := by
  rw [exists_comp_ι_iff]
  refine forall₃_congr fun b f _ => ?_
  rw [exists_comp_ι_iff, coyonedaEquiv_naturality]

end Subfunctor

variable {k : Type u} [CommRing k] {G H : CommAlgCat.{u} k ⥤ GrpCat.{u}}

section Torsor

variable {a b : QuotientPoint (point G)}

/-- The automorphism of a trivial torsor that belongs to an element of `G`. -/
def translation (a : QuotientPoint (point G)) (g : G.obj a.base) : a ⟶ a :=
  ⟨𝟙 _, g, rfl⟩

/-- The morphism of trivial torsors that belongs to a homomorphism of algebras. -/
def ofAlgebra (f : a.base ⟶ b.base) : a ⟶ b :=
  ⟨f, 1, rfl⟩

theorem ofAlgebra_comp_translation (f : a ⟶ b) : ofAlgebra f.base ≫ translation b f.elem = f :=
  QuotientPoint.Hom.ext (Category.comp_id _)
    ((congrArg (f.elem * ·) (map_one (G.map (𝟙 b.base)).hom)).trans (mul_one _))

theorem translation_comp_translation (g g' : G.obj a.base) :
    translation a g ≫ translation a g' = translation a (g' * g) :=
  QuotientPoint.Hom.ext (Category.comp_id _)
    (congrArg (g' * ·) (congrArg (fun φ => GrpCat.Hom.hom φ g) (G.map_id a.base)))

end Torsor

variable (ι : H ⟶ G)

/-- Two pairs of an element of `G` and one of `H` give the same point if an element of `H` takes one
to the other. -/
def setoid (R : CommAlgCat.{u} k) : Setoid (G.obj R × H.obj R) where
  r p q := ∃ y, (p.1 * ((ι.app R).hom y)⁻¹, y * p.2 * y⁻¹) = q
  iseqv :=
    { refl p := ⟨1, by simp⟩
      symm := by
        rintro ⟨x, h⟩ _ ⟨y, rfl⟩
        exact ⟨y⁻¹, by simp [mul_assoc]⟩
      trans := by
        rintro ⟨x, h⟩ _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
        exact ⟨z * y, by simp [mul_assoc]⟩ }

/-- The points of `H/H` over the trivial `G`-torsors. -/
def points : QuotientPoint (point G) ⥤ Type u where
  obj a := Quotient (setoid ι a.base)
  map {a b} f := ↾(Quotient.map
    (fun p => (f.elem * (G.map f.base).hom p.1, (H.map f.base).hom p.2)) (by
      rintro ⟨x, h⟩ _ ⟨y, rfl⟩
      refine ⟨(H.map f.base).hom y, ?_⟩
      have := congrArg (fun φ => GrpCat.Hom.hom φ y) (ι.naturality f.base)
      simp_all [mul_assoc]))
  map_id a := by
    ext x
    obtain ⟨⟨x, h⟩, rfl⟩ := Quotient.exists_rep x
    refine congrArg (Quotient.mk _) (Prod.ext ((one_mul _).trans ?_) ?_)
    · exact congrArg (fun φ => GrpCat.Hom.hom φ x) (G.map_id a.base)
    · exact congrArg (fun φ => GrpCat.Hom.hom φ h) (H.map_id a.base)
  map_comp f g := by
    ext x
    obtain ⟨⟨x, h⟩, rfl⟩ := Quotient.exists_rep x
    refine congrArg (Quotient.mk _) (Prod.ext ?_ ?_)
    · change g.elem * (G.map g.base).hom f.elem * (G.map (f.base ≫ g.base)).hom x =
        g.elem * (G.map g.base).hom (f.elem * (G.map f.base).hom x)
      simp [mul_assoc]
    · exact congrArg (fun φ => GrpCat.Hom.hom φ h) (H.map_comp f.base g.base)

variable {a b : QuotientPoint (DerivedGeometry.ActedFunctor.point G)}

/-- The point that belongs to an element of `G` and one of `H`. -/
def mk (a : QuotientPoint (DerivedGeometry.ActedFunctor.point G)) (x : G.obj a.base)
    (h : H.obj a.base) : (points ι).obj a :=
  Quotient.mk (setoid ι a.base) (x, h)

theorem exists_mk_eq (c : (points ι).obj a) : ∃ x h, mk ι a x h = c :=
  Prod.exists.1 (Quotient.exists_rep c)

theorem mk_eq_mk_iff {x x' : G.obj a.base} {h h' : H.obj a.base} : mk ι a x h = mk ι a x' h' ↔
    ∃ y, x * ((ι.app a.base).hom y)⁻¹ = x' ∧ y * h * y⁻¹ = h' :=
  Quotient.eq.trans (exists_congr fun _ => Prod.mk_inj)

theorem map_mk (f : a ⟶ b) (x : G.obj a.base) (h : H.obj a.base) : (points ι).map f (mk ι a x h) =
    mk ι b (f.elem * (G.map f.base).hom x) ((H.map f.base).hom h) :=
  rfl

/-- The point that belongs to an element of `H`. -/
def point (a : QuotientPoint (DerivedGeometry.ActedFunctor.point G)) (h : H.obj a.base) :
    coyoneda.obj (op a) ⟶ points ι :=
  coyonedaEquiv.symm (mk ι a 1 h)

theorem coyonedaEquiv_point (h : H.obj a.base) : coyonedaEquiv (point ι a h) = mk ι a 1 h :=
  coyonedaEquiv.apply_symm_apply _

theorem coyonedaEquiv_map_comp_point (f : a ⟶ b) (h : H.obj a.base) :
    coyonedaEquiv (coyoneda.map f.op ≫ point ι a h) = mk ι b f.elem ((H.map f.base).hom h) := by
  rw [← coyonedaEquiv_naturality, coyonedaEquiv_point, map_mk, map_one, mul_one]

theorem map_comp_point_eq_iff (f : a ⟶ b) (h : H.obj a.base) (h' : H.obj b.base) :
    coyoneda.map f.op ≫ point ι a h = point ι b h' ↔
      ∃ y, (ι.app b.base).hom y = f.elem ∧ y * (H.map f.base).hom h * y⁻¹ = h' := by
  rw [← coyonedaEquiv.injective.eq_iff, coyonedaEquiv_map_comp_point, coyonedaEquiv_point,
    mk_eq_mk_iff]
  exact exists_congr fun y => and_congr_left' (mul_inv_eq_one.trans eq_comm)

/-- Every point comes from an element of `H`, up to an automorphism of the trivial torsor. -/
theorem map_translation_comp_eq_point {x : coyoneda.obj (op a) ⟶ points ι} {g : G.obj a.base}
    {h : H.obj a.base} (hx : mk ι a g h = coyonedaEquiv x) :
    coyoneda.map (translation a g⁻¹).op ≫ x = point ι a h := by
  refine coyonedaEquiv.injective ?_
  rw [← coyonedaEquiv_naturality, ← hx, coyonedaEquiv_point, map_mk]
  congr 1
  · exact (congrArg (g⁻¹ * ·) (congrArg (fun φ => GrpCat.Hom.hom φ g) (G.map_id a.base))).trans
      (inv_mul_cancel g)
  · exact congrArg (fun φ => GrpCat.Hom.hom φ h) (H.map_id a.base)

section Map

variable {ι} {H' : CommAlgCat.{u} k ⥤ GrpCat.{u}} {φ : H ⟶ H'} {ι' : H' ⟶ G} (w : φ ≫ ι' = ι)

/-- The map `H/H ⟶ H'/H'` of a homomorphism. -/
def map : points ι ⟶ points ι' where
  app a := ↾(Quotient.map (fun p => (p.1, (φ.app a.base).hom p.2)) (by
    rintro ⟨x, h⟩ _ ⟨y, rfl⟩
    exact ⟨(φ.app a.base).hom y, by simp [← w]⟩))
  naturality a b f := by
    ext c
    obtain ⟨x, h, rfl⟩ := exists_mk_eq ι c
    exact congrArg (mk ι' b _) (congrArg (fun ψ => GrpCat.Hom.hom ψ h) (φ.naturality f.base))

theorem point_comp_map (h : H.obj a.base) :
    point ι a h ≫ map w = point ι' a ((φ.app a.base).hom h) := by
  refine coyonedaEquiv.injective ((coyonedaEquiv_comp _ _).trans ?_)
  rw [coyonedaEquiv_point, coyonedaEquiv_point]
  rfl

end Map

variable {D : CommAlgCat.{u} k ⥤ CommGrpCat.{u}} (π : H ⟶ D ⋙ forget₂ CommGrpCat GrpCat)

/-- Conjugate elements have the same image in a commutative group. -/
theorem app_conj {R : CommAlgCat.{u} k} (y h : H.obj R) :
    (π.app R).hom (y * h * y⁻¹) = (π.app R).hom h := by
  rw [map_mul, map_mul, map_inv]
  exact mul_inv_cancel_comm (G := D.obj R) _ _

theorem app_map_eq_one {R S : CommAlgCat.{u} k} (f : R ⟶ S) {h : H.obj R}
    (hh : (π.app R).hom h = 1) : (π.app S).hom ((H.map f).hom h) = 1 :=
  (congrArg (fun φ => GrpCat.Hom.hom φ h) (π.naturality f)).trans
    ((congrArg _ hh).trans (map_one (D.map f).hom))

/-- The points that come from elements of the kernel of a homomorphism to a commutative group. -/
def kernel : Subfunctor (points ι) where
  obj a := {c | ∀ x h, mk ι a x h = c → (π.app a.base).hom h = 1}
  map {a b} f c hc x h hh := by
    obtain ⟨x₀, h₀, rfl⟩ := exists_mk_eq ι c
    rw [map_mk, mk_eq_mk_iff] at hh
    obtain ⟨y, -, hy⟩ := hh
    rw [← app_conj π y, hy]
    exact app_map_eq_one π f.base (hc x₀ h₀ rfl)

/-- A point factors through the kernel if the elements from which it comes lie in it. -/
theorem exists_comp_kernel_iff (x : coyoneda.obj (op a) ⟶ points ι) :
    (∃ y, y ≫ (kernel ι π).ι = x) ↔
      ∀ (b : QuotientPoint (DerivedGeometry.ActedFunctor.point G)) (f : a ⟶ b) h,
        coyoneda.map f.op ≫ x = point ι b h → (π.app b.base).hom h = 1 := by
  rw [exists_comp_ι_iff]
  refine ⟨fun hc b f h hh => ?_, fun hc g h hh => ?_⟩
  · refine (kernel ι π).map f hc 1 h ?_
    rw [coyonedaEquiv_naturality, hh, coyonedaEquiv_point]
  · exact hc a _ h (map_translation_comp_eq_point ι hh)

end ComplementaryLemmas.ConjugationPoints
