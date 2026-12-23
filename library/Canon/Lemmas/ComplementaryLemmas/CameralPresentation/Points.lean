import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Points of affine schemes over a ring

A point of `Spec R` with values in a scheme `T` over `Spec k` is a ring map `R → Γ(T, 𝒪_T)` over
`k`, its comorphism.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace ComplementaryLemmas.CameralPresentation

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]

/-- The elements of `k` as functions on a scheme over `Spec k`. -/
def scalars (T : Over (Spec (.of k))) : k →+* Γ(T.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appTop).hom

/-- The functions on `T` as functions on `T'`, for `t : T' ⟶ T`. -/
def pullFunctions {T T' : Over (Spec (.of k))} (t : T' ⟶ T) : Γ(T.left, ⊤) →+* Γ(T'.left, ⊤) :=
  t.left.appTop.hom

variable (k R) in
/-- The spectrum of a `k`-algebra, as a scheme over `Spec k`. -/
abbrev specOver : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

variable {T T' T'' : Over (Spec (.of k))}

@[simp]
theorem pullFunctions_id : pullFunctions (𝟙 T) = RingHom.id _ := rfl

theorem pullFunctions_comp (s : T'' ⟶ T') (t : T' ⟶ T) :
    pullFunctions (s ≫ t) = (pullFunctions s).comp (pullFunctions t) :=
  congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_appTop s.left t.left)

/-- The comorphism `R → Γ(T, 𝒪_T)` of a `T`-point of `Spec R`. -/
def comorphism (f : T ⟶ specOver k R) : R →+* Γ(T.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ f.left.appTop).hom

theorem comorphism_comp_algebraMap (f : T ⟶ specOver k R) :
    (comorphism f).comp (algebraMap k R) = scalars T := by
  have h : CommRingCat.ofHom (algebraMap k R) ≫ (Scheme.ΓSpecIso (.of R)).inv ≫ f.left.appTop =
      (Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Scheme.Hom.comp_appTop]
    exact congrArg (fun g : T.left ⟶ Spec (.of k) => (Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop)
      (Over.w f)
  exact congrArg CommRingCat.Hom.hom h

theorem comorphism_algebraMap (f : T ⟶ specOver k R) (a : k) :
    comorphism f (algebraMap k R a) = scalars T a :=
  congrArg (fun φ => φ a) (comorphism_comp_algebraMap f)

theorem comorphism_comp (t : T' ⟶ T) (f : T ⟶ specOver k R) :
    comorphism (t ≫ f) = (pullFunctions t).comp (comorphism f) :=
  congrArg (fun g => ((Scheme.ΓSpecIso (.of R)).inv ≫ g).hom)
    (Scheme.Hom.comp_appTop t.left f.left)

theorem comorphism_injective : Function.Injective (comorphism (T := T) (k := k) (R := R)) := by
  intro f g h
  have e : (Scheme.ΓSpecIso (.of R)).inv ≫ f.left.appTop =
      (Scheme.ΓSpecIso (.of R)).inv ≫ g.left.appTop := CommRingCat.hom_ext h
  have : IsAffine (specOver k R).left := inferInstanceAs (IsAffine (Spec (.of R)))
  exact Over.OverMorphism.ext (ext_of_isAffine ((cancel_epi _).1 e))

/-- The `T`-point of `Spec R` with a given comorphism. -/
def ofComorphism (φ : R →+* Γ(T.left, ⊤)) (h : φ.comp (algebraMap k R) = scalars T) :
    T ⟶ specOver k R :=
  Over.homMk (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) (by
    change (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R)) = T.hom
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
    change T.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appTop) = T.hom
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    exact (congrArg (T.hom ≫ ·) (toSpecΓ_SpecMap_ΓSpecIso_inv _)).trans (Category.comp_id _))

@[simp]
theorem comorphism_ofComorphism (φ : R →+* Γ(T.left, ⊤))
    (h : φ.comp (algebraMap k R) = scalars T) : comorphism (ofComorphism φ h) = φ := by
  have e : (Scheme.ΓSpecIso (.of R)).inv ≫
      (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appTop = CommRingCat.ofHom φ := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
  exact congrArg CommRingCat.Hom.hom e

end ComplementaryLemmas.CameralPresentation
