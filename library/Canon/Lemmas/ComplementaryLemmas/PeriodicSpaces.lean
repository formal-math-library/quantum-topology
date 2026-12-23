/-
Vector spaces with the trivial shift as a triangulated category.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Vector spaces with the trivial shift

The vector spaces over a field `k`, with the identity as shift and the exact triangles
`A → B → C → A` as distinguished ones, are a triangulated category `ComplementaryLemmas.PeriodicSpace k`:
it is the stable category of `k[ε]/ε²`.  Its triangles stay distinguished when one of their three
maps is multiplied by a unit `c` of `k`.  So the identity functor, with the multiplications by the
powers of `c` as comparisons with the shifts, is a triangulated functor for every `c`, and for
`c ≠ 1` the identity transformation to the plain identity functor does not commute with the
shifts.
-/

universe u

open CategoryTheory Limits Pretriangulated Triangulated
open scoped ZeroObject

noncomputable section

namespace ComplementaryLemmas

section Linear

variable {k A B C A' B' C' : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B]
  [Module k B] [AddCommGroup C] [Module k C] [AddCommGroup A'] [Module k A'] [AddCommGroup B']
  [Module k B'] [AddCommGroup C'] [Module k C']

/-- The triangle `A → B → C → A` of linear maps is exact at its three vertices. -/
def IsExactTriangle (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : C →ₗ[k] A) : Prop :=
  Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f

/-- The cone `B ⧸ f(A) ⊕ ker f` of a linear map completes it to an exact triangle. -/
theorem isExactTriangle_cone (f : A →ₗ[k] B) :
    IsExactTriangle f ((LinearMap.range f).mkQ.prod (0 : B →ₗ[k] LinearMap.ker f))
      ((LinearMap.ker f).subtype ∘ₗ LinearMap.snd k (B ⧸ LinearMap.range f) _) := by
  refine ⟨fun b => ?_, fun ⟨q, x⟩ => ?_, fun a => ?_⟩
  · simp
  · obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q
    simp [eq_comm]
  · simp

/-- A triangle of linear maps stays exact when its last map is multiplied by a unit. -/
theorem isExactTriangle_smul {f : A →ₗ[k] B} {g : B →ₗ[k] C} {h : C →ₗ[k] A} {c : k}
    (hc : c ≠ 0) : IsExactTriangle f g (c • h) ↔ IsExactTriangle f g h := by
  refine and_congr_right fun _ => and_congr (forall_congr' fun z => ?_) (forall_congr' fun x => ?_)
  · simp [hc]
  · refine iff_congr Iff.rfl ⟨fun ⟨z, hz⟩ => ⟨c • z, by simpa using hz⟩,
      fun ⟨z, hz⟩ => ⟨c⁻¹ • z, by simpa [hc] using hz⟩⟩

/-- A triangle of linear maps is exact if it is so after a rotation. -/
theorem isExactTriangle_rotate {f : A →ₗ[k] B} {g : B →ₗ[k] C} {h : C →ₗ[k] A} :
    IsExactTriangle f g h ↔ IsExactTriangle g h f :=
  ⟨fun H => ⟨H.2.1, H.2.2, H.1⟩, fun H => ⟨H.2.2, H.1, H.2.1⟩⟩

/-- Every linear map `f` has a generalised inverse `s`, with `f s f = f`. -/
theorem exists_generalisedInverse (f : A →ₗ[k] B) : ∃ s : B →ₗ[k] A, ∀ a, f (s (f a)) = f a := by
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s, hs⟩ := r.exists_extend
  exact ⟨s, fun a => (congrArg f (LinearMap.congr_fun hs ⟨f a, a, rfl⟩)).trans
    (congrArg Subtype.val (LinearMap.congr_fun hr ⟨f a, a, rfl⟩))⟩

/-- A map of exact triangles on two vertices extends to the third one. -/
theorem IsExactTriangle.exists_map {f : A →ₗ[k] B} {g : B →ₗ[k] C} {h : C →ₗ[k] A}
    {f' : A' →ₗ[k] B'} {g' : B' →ₗ[k] C'} {h' : C' →ₗ[k] A'} (H : IsExactTriangle f g h)
    (H' : IsExactTriangle f' g' h') (a : A →ₗ[k] A') (b : B →ₗ[k] B')
    (hab : ∀ x, b (f x) = f' (a x)) :
    ∃ c : C →ₗ[k] C', (∀ y, c (g y) = g' (b y)) ∧ ∀ z, a (h z) = h' (c z) := by
  obtain ⟨s, hs⟩ := exists_generalisedInverse g
  obtain ⟨s', hs'⟩ := exists_generalisedInverse h'
  have h₁ (y : B) : g' (b (s (g y))) = g' (b y) := by
    obtain ⟨x, hx⟩ := (H.1 (s (g y) - y)).1 (by rw [map_sub, hs, sub_self])
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hx, hab]
    exact H'.1.apply_apply_eq_zero _
  have h₂ (z : C) : h' (s' (a (h z))) = a (h z) := by
    obtain ⟨w, hw⟩ := (H'.2.2 (a (h z))).1 (by rw [← hab, H.2.2.apply_apply_eq_zero, map_zero])
    rw [← hw, hs']
  refine ⟨g' ∘ₗ b ∘ₗ s + s' ∘ₗ a ∘ₗ h, fun y => ?_, fun z => ?_⟩
  · simp [h₁, H.2.1.apply_apply_eq_zero]
  · simp [h₂, H'.2.1.apply_apply_eq_zero]

/-- The map of the cone of `f` to the cone of `g ∘ f` that `g` induces. -/
def coneMap₁ (f : A →ₗ[k] B) (g : B →ₗ[k] C) :
    (B ⧸ LinearMap.range f) × LinearMap.ker f →ₗ[k]
      (C ⧸ LinearMap.range (g ∘ₗ f)) × LinearMap.ker (g ∘ₗ f) :=
  (Submodule.mapQ _ _ g (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)).prodMap
    (Submodule.inclusion (LinearMap.ker_le_ker_comp f g))

/-- The map of the cone of `g ∘ f` to the cone of `g` that `f` induces. -/
def coneMap₂ (f : A →ₗ[k] B) (g : B →ₗ[k] C) :
    (C ⧸ LinearMap.range (g ∘ₗ f)) × LinearMap.ker (g ∘ₗ f) →ₗ[k]
      (C ⧸ LinearMap.range g) × LinearMap.ker g :=
  (Submodule.factor (LinearMap.range_comp_le_range f g)).prodMap
    (f.restrict (q := LinearMap.ker g) fun _ hx => hx)

/-- The cones of `f`, `g ∘ f` and `g` form an exact triangle. -/
theorem isExactTriangle_octahedron (f : A →ₗ[k] B) (g : B →ₗ[k] C) :
    IsExactTriangle (coneMap₁ f g) (coneMap₂ f g)
      ((LinearMap.range f).mkQ.prod (0 : B →ₗ[k] LinearMap.ker f) ∘ₗ
        (LinearMap.ker g).subtype ∘ₗ LinearMap.snd k (C ⧸ LinearMap.range g) _) := by
  refine ⟨fun ⟨q, a, ha⟩ => ?_, fun ⟨q, b, hb⟩ => ?_, fun ⟨q, a, ha⟩ => ?_⟩ <;>
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ q
  · constructor
    · intro h
      obtain ⟨b, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst h)
      exact ⟨(Submodule.Quotient.mk b, ⟨a, show f a = 0 from congrArg (fun z => (z.2 : B)) h⟩), rfl⟩
    · rintro ⟨⟨x, ⟨a', h'⟩⟩, e⟩
      obtain rfl : a' = a := congrArg (fun z => (z.2 : A)) e
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨a'', e'⟩ := (Submodule.Quotient.eq _).1 (congrArg Prod.fst e)
      refine Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨b - f a'', ?_⟩) (Subtype.ext h')
      exact (map_sub g b (f a'')).trans (by
        rw [show g (f a'') = g b - c from e', sub_sub_cancel]
        rfl)
  · constructor
    · intro h
      obtain ⟨a, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst h)
      exact ⟨(Submodule.Quotient.mk c, ⟨a, hb⟩), rfl⟩
    · rintro ⟨⟨x, ⟨a, h⟩⟩, e⟩
      obtain rfl : f a = b := congrArg (fun z => (z.2 : B)) e
      exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩) rfl
  · constructor
    · intro h
      obtain ⟨a', e⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst h)
      obtain rfl : a = 0 := congrArg (fun z => (z.2 : A)) h
      exact ⟨(0, ⟨c - f a', by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact e.symm⟩),
        Prod.ext ((Submodule.Quotient.eq _).2 ⟨-a', by simp⟩) rfl⟩
    · rintro ⟨⟨x, ⟨b, h⟩⟩, e⟩
      obtain rfl : 0 = a := congrArg (fun z => (z.2 : A)) e
      obtain ⟨a', e'⟩ := (Submodule.Quotient.eq _).1 (congrArg Prod.fst e)
      refine Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨-a', ?_⟩) rfl
      rw [map_neg, LinearMap.comp_apply, show f a' = b - c from e', map_sub, h, zero_sub, neg_neg]

end Linear

namespace PeriodicSpaces

variable {k : Type u} [Field k]

/-- The trivial shift on the category of vector spaces. -/
@[reducible] def hasShift : HasShift (ModuleCat.{u} k) ℤ :=
  hasShiftMk _ _ { F _ := 𝟭 _, zero := Iso.refl _, add _ _ := Iso.refl _ }

attribute [local instance] hasShift

theorem shiftFunctor_additive (n : ℤ) : (shiftFunctor (ModuleCat.{u} k) n).Additive :=
  inferInstanceAs (𝟭 (ModuleCat.{u} k)).Additive

attribute [local instance] shiftFunctor_additive

/-- The exact triangles `A → B → C → A` make the vector spaces with the trivial shift a
pretriangulated category. -/
@[reducible] def pretriangulated : Pretriangulated (ModuleCat.{u} k) where
  distinguishedTriangles := {T | IsExactTriangle T.mor₁.hom T.mor₂.hom T.mor₃.hom}
  isomorphic_distinguished T₁ h T₂ e := by
    have ex {X Y Z X' Y' Z' : ModuleCat.{u} k} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'}
        {g' : Y' ⟶ Z'} (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') (h₁ : f ≫ b.hom = a.hom ≫ f')
        (h₂ : g ≫ c.hom = b.hom ≫ g') (h : Function.Exact f'.hom g'.hom) :
        Function.Exact f.hom g.hom :=
      (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _ a.hom.hom b.hom.hom
        c.hom.hom (congrArg ModuleCat.Hom.hom h₁).symm (congrArg ModuleCat.Hom.hom h₂).symm
        a.toLinearEquiv.surjective b.toLinearEquiv.bijective c.toLinearEquiv.injective).2 h
    exact ⟨ex (Triangle.π₁.mapIso e) (Triangle.π₂.mapIso e) (Triangle.π₃.mapIso e) e.hom.comm₁
      e.hom.comm₂ h.1, ex (Triangle.π₂.mapIso e) (Triangle.π₃.mapIso e) (Triangle.π₁.mapIso e)
      e.hom.comm₂ e.hom.comm₃ h.2.1, ex (Triangle.π₃.mapIso e) (Triangle.π₁.mapIso e)
      (Triangle.π₂.mapIso e) e.hom.comm₃ e.hom.comm₁ h.2.2⟩
  contractible_distinguished X := by
    have h₀ (z : (0 : ModuleCat.{u} k)) : z = 0 :=
      (ModuleCat.isZero_iff_subsingleton.1 (isZero_zero _)).elim _ _
    refine ⟨fun x => ?_, fun z => ?_, fun x => ?_⟩
    · exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
    · exact ⟨fun _ => ⟨0, (h₀ _).symm⟩, fun _ => rfl⟩
    · exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  distinguished_cocone_triangle f :=
    ⟨_, ModuleCat.ofHom _, ModuleCat.ofHom _, isExactTriangle_cone f.hom⟩
  rotate_distinguished_triangle T := by
    refine isExactTriangle_rotate.trans ((isExactTriangle_smul (c := -1) (by simp)).symm.trans ?_)
    rw [neg_one_smul]
    rfl
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b comm := by
    obtain ⟨c, hc, hc'⟩ := h₁.exists_map h₂ a.hom b.hom
      fun x => congrArg (fun φ => ModuleCat.Hom.hom φ x) comm
    exact ⟨ModuleCat.ofHom c, ModuleCat.hom_ext (LinearMap.ext hc),
      ModuleCat.hom_ext (LinearMap.ext hc')⟩

attribute [local instance] pretriangulated

/-- The map of `B` to the cone of `f : A ⟶ B`. -/
def toCone {A B : ModuleCat.{u} k} (f : A ⟶ B) :
    B ⟶ .of k ((B ⧸ LinearMap.range f.hom) × LinearMap.ker f.hom) :=
  ModuleCat.ofHom ((LinearMap.range f.hom).mkQ.prod 0)

/-- The map of the cone of `f : A ⟶ B` to the shift of `A`, which is `A`. -/
def fromCone {A B : ModuleCat.{u} k} (f : A ⟶ B) :
    .of k ((B ⧸ LinearMap.range f.hom) × LinearMap.ker f.hom) ⟶ A⟦(1 : ℤ)⟧ :=
  ModuleCat.ofHom ((LinearMap.ker f.hom).subtype ∘ₗ LinearMap.snd k (B ⧸ LinearMap.range f.hom) _)

theorem cone_distinguished {A B : ModuleCat.{u} k} (f : A ⟶ B) :
    Triangle.mk f (toCone f) (fromCone f) ∈ distTriang (ModuleCat.{u} k) :=
  isExactTriangle_cone f.hom

/-- The vector spaces with the trivial shift and the exact triangles satisfy the octahedral
axiom. -/
theorem isTriangulated : IsTriangulated (ModuleCat.{u} k) :=
  IsTriangulated.mk' fun _ _ _ f g => ⟨_, _, _, _, _, _, f, g, Iso.refl _, Iso.refl _, Iso.refl _,
    by simp, by simp, _, _, cone_distinguished f, _, _, cone_distinguished g, _, _,
    cone_distinguished (f ≫ g), ⟨{
      m₁ := ModuleCat.ofHom (coneMap₁ f.hom g.hom)
      m₃ := ModuleCat.ofHom (coneMap₂ f.hom g.hom)
      comm₁ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      comm₂ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      comm₃ := ModuleCat.hom_ext (LinearMap.ext fun _ =>
        Prod.ext rfl (Subtype.ext (map_zero f.hom)))
      comm₄ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      mem := isExactTriangle_octahedron f.hom g.hom }⟩⟩

/-- The multiplication by a unit as an automorphism of the identity functor. -/
def scale (c : kˣ) : 𝟭 (ModuleCat.{u} k) ≅ 𝟭 (ModuleCat.{u} k) where
  hom := { app A := (c : k) • 𝟙 A }
  inv := { app A := (c⁻¹ : k) • 𝟙 A }
  hom_inv_id := by ext; simp [smul_smul]
  inv_hom_id := by ext; simp [smul_smul]

/-- The identity functor with the multiplication by `c ^ n` as comparison with the `n`-th shift. -/
@[reducible] def twist (c : kˣ) : (𝟭 (ModuleCat.{u} k)).CommShift ℤ where
  commShiftIso n := scale (c ^ n)
  commShiftIso_zero := by
    ext A x
    have h : ((c ^ (0 : ℤ) : kˣ) : k) • x = x := by rw [zpow_zero, Units.val_one, one_smul]
    refine Eq.trans h ?_
    rw [Functor.CommShift.isoZero_hom_app]
    rfl
  commShiftIso_add a b := by
    ext A x
    refine Eq.trans (b := ((c ^ a : kˣ) : k) • ((c ^ b : kˣ) : k) • x) ?_ ?_
    · rw [smul_smul, ← Units.val_mul, ← zpow_add]
      rfl
    · rw [Functor.CommShift.isoAdd_hom_app]
      rfl

/-- The identity with the multiplications by the powers of `c` as comparisons with the shifts is a
triangulated functor: it multiplies the last map of every triangle by `c`. -/
theorem isTriangulated_twist (c : kˣ) :
    letI := twist c
    (𝟭 (ModuleCat.{u} k)).IsTriangulated :=
  letI := twist c
  { map_distinguished := fun T hT => by
      have h : (c : k) • ModuleCat.Hom.hom T.mor₃ =
          ModuleCat.Hom.hom (T.mor₃ ≫ (scale (c ^ (1 : ℤ))).hom.app T.obj₁) := by
        simp only [scale, zpow_one, Linear.comp_smul, ModuleCat.hom_smul]
        rfl
      have := (isExactTriangle_smul c.ne_zero).2 hT
      rw [h] at this
      exact this }

/-- The comparison of the twisted identity functor with the shift is the multiplication by `c`, so
for `c ≠ 1` it is not that of the identity functor. -/
theorem twist_commShiftIso_one (c : kˣ) (A : ModuleCat.{u} k) :
    ((twist c).commShiftIso (1 : ℤ)).hom.app A = (c : k) • 𝟙 A :=
  congrArg (fun d : kˣ => (d : k) • 𝟙 A) (zpow_one c)

end PeriodicSpaces

end ComplementaryLemmas
