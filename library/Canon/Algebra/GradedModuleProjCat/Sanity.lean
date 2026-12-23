/-
Tests for graded modules and their homogeneous linear maps up to units.
-/
import Canon.Algebra.GradedModuleProjCat
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Tests for graded modules and homogeneous maps up to units

* Homogeneous maps: the identity is of degree `0`, degrees add under composition, a homogeneous
  map of degree `d` is the same as a family of linear maps from the part of degree `i` to the part
  of degree `i + d`, and a nonzero map has at most one degree.
* The category: identities and composition are those of linear maps; two homogeneous maps give
  the same morphism exactly when they differ by a unit; over the integers the identity and its
  double are different morphisms, over the rationals they are the same.
* Degrees of morphisms: well defined on classes, additive, unique for nonzero morphisms; a
  constant family is isomorphic to itself by a shift of any degree, and the shift by `(0, 1)` is
  neither of degree `(0, -1)` nor of degree `(0, 0)`.
* Isomorphisms of degree `0`: they restrict to linear equivalences between the parts of each
  degree, and every family of such equivalences assembles to one.
* Bigraded rational vector spaces: degree `(0, s)` means linear maps from the parts of degree
  `(i, j)` to those of degree `(i, j + s)`.  For modules with an internal grading, over a graded
  ring too, the degree is that of the map itself; on `ℤ[c]` with `c` in degree `2`, multiplication
  by `c` is of degree `2` alone.
-/

namespace GradedModule

open CategoryTheory DirectSum

universe w u

section Homogeneous

variable {R : Type u} [CommRing R] {ι : Type} [AddCommMonoid ι] [DecidableEq ι]
  {M N P : ι → ModuleCat.{w} R}

/-- The identity map is homogeneous of degree `0`. -/
theorem isHomogeneous_id : IsHomogeneous (LinearMap.id : (⨁ i, M i) →ₗ[R] ⨁ i, M i) 0 := by
  intro i x
  rw [add_zero]
  exact ⟨x, rfl⟩

/-- Degrees add under composition. -/
theorem IsHomogeneous.comp {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i} {g : (⨁ i, N i) →ₗ[R] ⨁ i, P i}
    {d e : ι} (hf : IsHomogeneous f d) (hg : IsHomogeneous g e) :
    IsHomogeneous (g ∘ₗ f) (d + e) := by
  intro i x
  obtain ⟨y, hy⟩ := hf i x
  obtain ⟨z, hz⟩ := hg (i + d) y
  rw [← add_assoc]
  exact ⟨z, by rw [LinearMap.comp_apply, hy, hz]⟩

/-- The zero map is homogeneous of every degree. -/
theorem isHomogeneous_zero (d : ι) : IsHomogeneous (0 : (⨁ i, M i) →ₗ[R] ⨁ i, N i) d :=
  fun i _ => ⟨0, by rw [LinearMap.zero_apply, map_zero]⟩

/-- A scalar multiple of a homogeneous map is homogeneous of the same degree. -/
theorem IsHomogeneous.smul {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i} {d : ι} (c : R)
    (hf : IsHomogeneous f d) : IsHomogeneous (c • f) d := by
  intro i x
  obtain ⟨y, hy⟩ := hf i x
  exact ⟨c • y, by rw [LinearMap.smul_apply, hy, map_smul]⟩

/-- The map of direct sums made of linear maps from the part of degree `i` to the part of degree
`i + d` is homogeneous of degree `d`. -/
theorem isHomogeneous_toModule (d : ι) (g : ∀ i, M i →ₗ[R] N (i + d)) :
    IsHomogeneous (toModule R ι (⨁ i, N i) fun i => lof R ι (fun i => N i) (i + d) ∘ₗ g i) d :=
  fun i x => ⟨g i x, by rw [toModule_lof, LinearMap.comp_apply]⟩

/-- A homogeneous map of degree `d` is the same as a family of linear maps from the part of
degree `i` to the part of degree `i + d`: the graded maps of degree `d` in the usual sense. -/
theorem isHomogeneous_iff_exists_family {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i} {d : ι} :
    IsHomogeneous f d ↔ ∃ g : ∀ i, M i →ₗ[R] N (i + d),
      f = toModule R ι (⨁ i, N i) fun i => lof R ι (fun i => N i) (i + d) ∘ₗ g i := by
  constructor
  · intro hf
    refine ⟨fun i => component R ι (fun i => N i) (i + d) ∘ₗ f ∘ₗ lof R ι (fun i => M i) i, ?_⟩
    refine linearMap_ext R fun i => LinearMap.ext fun x => ?_
    obtain ⟨y, hy⟩ := hf i x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, toModule_lof, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, hy, component.lof_self]
  · rintro ⟨g, rfl⟩
    exact isHomogeneous_toModule d g

/-- A nonzero map is homogeneous of at most one degree, when degrees can be cancelled. -/
theorem IsHomogeneous.degree_unique [IsCancelAdd ι] {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i} {d e : ι}
    (hd : IsHomogeneous f d) (he : IsHomogeneous f e) (hf : f ≠ 0) : d = e := by
  by_contra hne
  refine hf (linearMap_ext R fun i => LinearMap.ext fun x => ?_)
  obtain ⟨y, hy⟩ := hd i x
  obtain ⟨z, hz⟩ := he i x
  have hne' : i + e ≠ i + d := fun h => hne (add_left_cancel h).symm
  have hy0 : y = 0 := by
    have h := congrArg (component R ι (fun i => N i) (i + d)) (hy.symm.trans hz)
    rwa [component.lof_self, component.of, dif_neg hne'] at h
  rw [LinearMap.comp_apply, hy, hy0, map_zero, LinearMap.comp_apply, LinearMap.zero_apply]

end Homogeneous

section Category

variable {R : Type u} [CommRing R] {ι : Type} [AddCommMonoid ι] [DecidableEq ι]
  {M N P : ι → ModuleCat.{w} R}

/-- The identity of an object is the class of the identity map. -/
theorem ProjCat.id_eq_mk (f : {f : (⨁ i, M i) →ₗ[R] ⨁ i, M i // ∃ d, IsHomogeneous f d})
    (hf : f.1 = LinearMap.id) :
    (𝟙 _ : @Quiver.Hom (ProjCat.{w, u} R ι) _ M M) = Quot.mk _ f := by
  obtain ⟨f, hf'⟩ := f
  cases hf
  rfl

/-- The composite of two classes is the class of the composite map. -/
theorem ProjCat.comp_eq_mk (f : {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i // ∃ d, IsHomogeneous f d})
    (g : {g : (⨁ i, N i) →ₗ[R] ⨁ i, P i // ∃ d, IsHomogeneous g d})
    (h : {h : (⨁ i, M i) →ₗ[R] ⨁ i, P i // ∃ d, IsHomogeneous h d}) (hh : h.1 = g.1 ∘ₗ f.1)
    (φ : @Quiver.Hom (ProjCat.{w, u} R ι) _ M N) (ψ : @Quiver.Hom (ProjCat.{w, u} R ι) _ N P)
    (hφ : φ = Quot.mk _ f) (hψ : ψ = Quot.mk _ g) : φ ≫ ψ = Quot.mk _ h := by
  obtain ⟨h, hh'⟩ := h
  cases hh
  subst hφ hψ
  rfl

/-- Every morphism is the class of a homogeneous map. -/
theorem ProjCat.exists_eq_mk (φ : @Quiver.Hom (ProjCat.{w, u} R ι) _ M N) :
    ∃ f : {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i // ∃ d, IsHomogeneous f d}, φ = Quot.mk _ f := by
  obtain ⟨f⟩ := φ
  exact ⟨f, rfl⟩

/-- Two homogeneous maps give the same morphism exactly when one is a unit multiple of the
other. -/
theorem ProjCat.mk_eq_mk_iff
    (f g : {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i // ∃ d, IsHomogeneous f d}) :
    (Quot.mk _ f : @Quiver.Hom (ProjCat.{w, u} R ι) _ M N) = Quot.mk _ g ↔
      ∃ u : Rˣ, g.1 = u • f.1 := by
  constructor
  · intro h
    have key : ∀ f g : {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i // ∃ d, IsHomogeneous f d},
        Relation.EqvGen (fun f g => ∃ u : Rˣ, g.1 = u • f.1) f g → ∃ u : Rˣ, g.1 = u • f.1 := by
      intro f g h'
      induction h' with
      | rel f g h => exact h
      | refl f => exact ⟨1, (one_smul _ _).symm⟩
      | symm f g _ ih =>
        obtain ⟨u, hu⟩ := ih
        exact ⟨u⁻¹, by rw [hu, inv_smul_smul]⟩
      | trans f g k _ _ ih₁ ih₂ =>
        obtain ⟨u, hu⟩ := ih₁
        obtain ⟨v, hv⟩ := ih₂
        exact ⟨v * u, by rw [hv, hu, mul_smul]⟩
    exact key f g (Quot.eq.1 h)
  · exact fun h => Quot.sound h

/-- Over a field, two homogeneous maps give the same morphism exactly when one is a nonzero
multiple of the other: the identification of `f` with `λ f` for nonzero `λ` of the source. -/
theorem ProjCat.mk_eq_mk_iff_exists_ne_zero {K : Type u} [Field K] {M N : ι → ModuleCat.{w} K}
    (f g : {f : (⨁ i, M i) →ₗ[K] ⨁ i, N i // ∃ d, IsHomogeneous f d}) :
    (Quot.mk _ f : @Quiver.Hom (ProjCat.{w, u} K ι) _ M N) = Quot.mk _ g ↔
      ∃ c : K, c ≠ 0 ∧ g.1 = c • f.1 := by
  rw [ProjCat.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, u.ne_zero, hu⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨Units.mk0 c hc, h⟩

/-- Over the integers the identity and its double are different morphisms: only units are divided
out. -/
theorem ProjCat.mk_id_ne_mk_two_smul_int
    (f g : {f : (⨁ _ : ℤ × ℤ, ModuleCat.of ℤ ℤ) →ₗ[ℤ] ⨁ _ : ℤ × ℤ, ModuleCat.of ℤ ℤ //
      ∃ d, IsHomogeneous (M := fun _ => ModuleCat.of ℤ ℤ) (N := fun _ => ModuleCat.of ℤ ℤ) f d})
    (hf : f.1 = LinearMap.id) (hg : g.1 = (2 : ℤ) • LinearMap.id) :
    (Quot.mk _ f : @Quiver.Hom (ProjCat.{0, 0} ℤ (ℤ × ℤ)) _ (fun _ => ModuleCat.of ℤ ℤ)
      fun _ => ModuleCat.of ℤ ℤ) ≠ Quot.mk _ g := by
  intro h
  obtain ⟨u, hu⟩ := (ProjCat.mk_eq_mk_iff f g).1 h
  rw [hf, hg] at hu
  have h1 := congrArg (fun φ : (⨁ _ : ℤ × ℤ, ModuleCat.of ℤ ℤ) →ₗ[ℤ] ⨁ _ : ℤ × ℤ, ModuleCat.of ℤ ℤ =>
    component ℤ (ℤ × ℤ) (fun _ => ModuleCat.of ℤ ℤ) 0
      (φ (lof ℤ (ℤ × ℤ) (fun _ => ModuleCat.of ℤ ℤ) 0 (1 : ℤ)))) hu
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, component.lof_self] at h1
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- Over the rationals the identity and its double are the same morphism. -/
theorem ProjCat.mk_id_eq_mk_two_smul_rat
    (f g : {f : (⨁ _ : ℤ × ℤ, ModuleCat.of ℚ ℚ) →ₗ[ℚ] ⨁ _ : ℤ × ℤ, ModuleCat.of ℚ ℚ //
      ∃ d, IsHomogeneous (M := fun _ => ModuleCat.of ℚ ℚ) (N := fun _ => ModuleCat.of ℚ ℚ) f d})
    (hf : f.1 = LinearMap.id) (hg : g.1 = (2 : ℚ) • LinearMap.id) :
    (Quot.mk _ f : @Quiver.Hom (ProjCat.{0, 0} ℚ (ℤ × ℤ)) _ (fun _ => ModuleCat.of ℚ ℚ)
      fun _ => ModuleCat.of ℚ ℚ) = Quot.mk _ g :=
  (ProjCat.mk_eq_mk_iff_exists_ne_zero f g).2 ⟨2, two_ne_zero, by rw [hf, hg]⟩

/-- Over the integers, with the trivial grading, the class of multiplication by `2` on `ℤ` is not
idempotent: its square is multiplication by `4`, and only the units `1` and `-1` are divided
out. -/
theorem ProjCat.exists_comp_self_ne_int :
    ∃ φ : @Quiver.Hom (ProjCat.{0, 0} ℤ Unit) _ (fun _ => ModuleCat.of ℤ ℤ)
      fun _ => ModuleCat.of ℤ ℤ, φ ≫ φ ≠ φ := by
  have h2 : IsHomogeneous (M := fun _ : Unit => ModuleCat.of ℤ ℤ)
      (N := fun _ => ModuleCat.of ℤ ℤ) ((2 : ℤ) • LinearMap.id) () :=
    isHomogeneous_id.smul 2
  refine ⟨Quot.mk _ ⟨_, (), h2⟩, fun h => ?_⟩
  obtain ⟨u, hu⟩ := (ProjCat.mk_eq_mk_iff ⟨_, (), h2.comp h2⟩ ⟨_, (), h2⟩).1 h
  have h1 := congrArg (fun φ : (⨁ _ : Unit, ModuleCat.of ℤ ℤ) →ₗ[ℤ] ⨁ _ : Unit, ModuleCat.of ℤ ℤ =>
    component ℤ Unit (fun _ => ModuleCat.of ℤ ℤ) ()
      (φ (lof ℤ Unit (fun _ => ModuleCat.of ℤ ℤ) () (1 : ℤ)))) hu
  simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, map_smul,
    component.lof_self] at h1
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- Over the rationals, with the trivial grading, every automorphism of the one-dimensional space
is the identity morphism: a linear map is identified with its nonzero multiples. -/
theorem ProjCat.iso_hom_eq_id_rat
    (e : @Iso (ProjCat.{0, 0} ℚ Unit) _ (fun _ => ModuleCat.of ℚ ℚ) fun _ => ModuleCat.of ℚ ℚ) :
    e.hom = 𝟙 _ := by
  have key : ∀ y : ⨁ _ : Unit, ModuleCat.of ℚ ℚ,
      y = lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) ()
        (component ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) () y) := by
    intro y
    refine DFinsupp.ext fun i => ?_
    cases i
    exact (lof_apply ℚ (M := fun _ : Unit => ModuleCat.of ℚ ℚ) () _).symm
  have scalar : ∀ f : (⨁ _ : Unit, ModuleCat.of ℚ ℚ) →ₗ[ℚ] ⨁ _ : Unit, ModuleCat.of ℚ ℚ,
      f = component ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) ()
        (f (lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) () (1 : ℚ))) • LinearMap.id := by
    intro f
    refine linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
    cases i
    have hx : lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) () x =
        x • lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) () (1 : ℚ) := by
      rw [← map_smul]
      exact congrArg _ (mul_one x).symm
    have he := key (f (lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) () (1 : ℚ)))
    calc f (lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) () x)
        = x • f (lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) () (1 : ℚ)) := by rw [hx, map_smul]
      _ = lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) ()
            (x • component ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) ()
              (f (lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) () (1 : ℚ)))) := by
          rw [map_smul, ← he]
      _ = lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) ()
            (component ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) ()
              (f (lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) () (1 : ℚ))) • x) :=
          congrArg _ (mul_comm _ _)
      _ = _ := by rw [map_smul]; rfl
  obtain ⟨f, hf⟩ := ProjCat.exists_eq_mk e.hom
  obtain ⟨g, hg⟩ := ProjCat.exists_eq_mk e.inv
  have hid : IsHomogeneous (M := fun _ : Unit => ModuleCat.of ℚ ℚ)
      (N := fun _ => ModuleCat.of ℚ ℚ) LinearMap.id () := isHomogeneous_id
  obtain ⟨u, hu⟩ := (ProjCat.mk_eq_mk_iff _ _).1
    ((ProjCat.comp_eq_mk f g ⟨g.1 ∘ₗ f.1, (), fun i x => ⟨_, (key _)⟩⟩ rfl e.hom e.inv hf
      hg).symm.trans (e.hom_inv_id.trans (ProjCat.id_eq_mk ⟨_, (), hid⟩ rfl)))
  have hc : component ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) ()
      (f.1 (lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) () (1 : ℚ))) ≠ 0 := by
    intro h0
    have hf0 : f.1 = 0 := by rw [scalar f.1, h0, zero_smul]
    have h1 : (LinearMap.id : (⨁ _ : Unit, ModuleCat.of ℚ ℚ) →ₗ[ℚ] ⨁ _ : Unit, ModuleCat.of ℚ ℚ) =
        0 := by
      have hu' : (LinearMap.id : (⨁ _ : Unit, ModuleCat.of ℚ ℚ) →ₗ[ℚ] _) = u • (g.1 ∘ₗ f.1) := hu
      rw [hu', hf0, LinearMap.comp_zero, smul_zero]
    have h2 := congrArg (fun φ : (⨁ _ : Unit, ModuleCat.of ℚ ℚ) →ₗ[ℚ] ⨁ _ : Unit, ModuleCat.of ℚ ℚ =>
      component ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) ()
        (φ (lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) () (1 : ℚ)))) h1
    simp only [LinearMap.id_apply, LinearMap.zero_apply, component.lof_self, map_zero] at h2
    exact one_ne_zero h2
  refine hf.trans (((ProjCat.mk_eq_mk_iff_exists_ne_zero f ⟨_, (), hid⟩).2
    ⟨_, inv_ne_zero hc, ?_⟩).trans (ProjCat.id_eq_mk ⟨_, (), hid⟩ rfl).symm)
  refine Eq.trans ?_ (congrArg (fun φ : (⨁ _ : Unit, ModuleCat.of ℚ ℚ) →ₗ[ℚ]
    ⨁ _ : Unit, ModuleCat.of ℚ ℚ => (component ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) ()
      (f.1 (lof ℚ Unit (fun _ => ModuleCat.of ℚ ℚ) () (1 : ℚ))))⁻¹ • φ) (scalar f.1).symm)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

end Category

section Degree

variable {R : Type u} [CommRing R] {ι : Type} [AddCommMonoid ι] [DecidableEq ι]
  {M N P : ι → ModuleCat.{w} R}

/-- The class of a homogeneous map is of degree `d` exactly when the map is: the degree does not
depend on the representative. -/
theorem ProjCat.hasDegree_mk_iff
    (f : {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i // ∃ d, IsHomogeneous f d}) (d : ι) :
    HasDegree (Quot.mk _ f : @Quiver.Hom (ProjCat.{w, u} R ι) _ M N) d ↔
      IsHomogeneous f.1 d := by
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨u, hu⟩ := (ProjCat.mk_eq_mk_iff g f).1 h.symm
    rw [hu]
    exact hg.smul _
  · exact fun h => ⟨f, h, rfl⟩

/-- Identities are of degree `0`. -/
theorem ProjCat.hasDegree_id :
    HasDegree (𝟙 _ : @Quiver.Hom (ProjCat.{w, u} R ι) _ M M) 0 :=
  ⟨⟨LinearMap.id, 0, isHomogeneous_id⟩, isHomogeneous_id, rfl⟩

/-- Degrees add under composition. -/
theorem ProjCat.HasDegree.comp {φ : @Quiver.Hom (ProjCat.{w, u} R ι) _ M N}
    {ψ : @Quiver.Hom (ProjCat.{w, u} R ι) _ N P} {d e : ι} (hφ : HasDegree φ d)
    (hψ : HasDegree ψ e) : HasDegree (φ ≫ ψ) (d + e) := by
  obtain ⟨f, hf, rfl⟩ := hφ
  obtain ⟨g, hg, rfl⟩ := hψ
  exact ⟨⟨g.1 ∘ₗ f.1, d + e, hf.comp hg⟩, hf.comp hg, rfl⟩

/-- Every morphism is of some degree. -/
theorem ProjCat.exists_hasDegree (φ : @Quiver.Hom (ProjCat.{w, u} R ι) _ M N) :
    ∃ d, HasDegree φ d := by
  obtain ⟨f⟩ := φ
  obtain ⟨d, hd⟩ := f.2
  exact ⟨d, f, hd, rfl⟩

/-- The class of the zero map is of every degree. -/
theorem ProjCat.hasDegree_of_eq_zero
    (f : {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i // ∃ d, IsHomogeneous f d}) (hf : f.1 = 0) (d : ι) :
    HasDegree (Quot.mk _ f : @Quiver.Hom (ProjCat.{w, u} R ι) _ M N) d :=
  ⟨f, hf ▸ isHomogeneous_zero d, rfl⟩

/-- A morphism that is not the class of the zero map is of at most one degree, when degrees can be
cancelled. -/
theorem ProjCat.HasDegree.unique [IsCancelAdd ι]
    {f : {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i // ∃ d, IsHomogeneous f d}} {d e : ι}
    (hd : HasDegree (Quot.mk _ f : @Quiver.Hom (ProjCat.{w, u} R ι) _ M N) d)
    (he : HasDegree (Quot.mk _ f : @Quiver.Hom (ProjCat.{w, u} R ι) _ M N) e) (hf : f.1 ≠ 0) :
    d = e :=
  ((ProjCat.hasDegree_mk_iff f d).1 hd).degree_unique ((ProjCat.hasDegree_mk_iff f e).1 he) hf

/-- On a constant family with a nonzero value, the shift by `d`, which maps the part of degree `i`
identically onto the part of degree `i + d`, is of degree `d` and of no other degree. -/
theorem ProjCat.hasDegree_shift_iff [IsCancelAdd ι] {A : ModuleCat.{w} R} [Nontrivial A] (d e : ι)
    (f : {f : (⨁ _ : ι, A) →ₗ[R] ⨁ _ : ι, A //
      ∃ d, IsHomogeneous (M := fun _ => A) (N := fun _ => A) f d})
    (hf : ∀ i x, f.1 (lof R ι (fun _ => A) i x) = lof R ι (fun _ => A) (i + d) x) :
    HasDegree (Quot.mk _ f : @Quiver.Hom (ProjCat.{w, u} R ι) _ (fun _ => A) fun _ => A) e ↔
      e = d := by
  have hd : IsHomogeneous (M := fun _ => A) (N := fun _ => A) f.1 d := fun i x => ⟨x, hf i x⟩
  have h0 : f.1 ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    have h1 := hf 0 x
    rw [h, LinearMap.zero_apply] at h1
    have h2 := congrArg (component R ι (fun _ => A) (0 + d)) h1
    rw [component.lof_self, map_zero] at h2
    exact hx h2.symm
  rw [ProjCat.hasDegree_mk_iff]
  constructor
  · exact fun he => he.degree_unique hd h0
  · rintro rfl
    exact hd

/-- A constant family over a group of degrees is isomorphic to itself by an isomorphism of any
given degree: in this category an object is isomorphic to each of its shifts. -/
theorem ProjCat.exists_iso_hasDegree {ι : Type} [AddCommGroup ι] [DecidableEq ι]
    (A : ModuleCat.{w} R) (d : ι) :
    ∃ e : @Iso (ProjCat.{w, u} R ι) _ (fun _ => A) fun _ => A,
      HasDegree e.hom d ∧ HasDegree e.inv (-d) := by
  have hs : ∀ c : ι, IsHomogeneous (M := fun _ => A) (N := fun _ => A)
      (toModule R ι (⨁ _ : ι, A) fun i => lof R ι (fun _ => A) (i + c)) c :=
    fun c i x => ⟨x, by rw [toModule_lof]⟩
  have hc : ∀ c c' : ι, c + c' = 0 →
      (toModule R ι (⨁ _ : ι, A) fun i => lof R ι (fun _ => A) (i + c')) ∘ₗ
        (toModule R ι (⨁ _ : ι, A) fun i => lof R ι (fun _ => A) (i + c)) = LinearMap.id := by
    intro c c' h
    refine linearMap_ext R fun i => LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, toModule_lof, toModule_lof, add_assoc, h,
      add_zero, LinearMap.id_comp]
  refine ⟨⟨Quot.mk _ ⟨_, d, hs d⟩, Quot.mk _ ⟨_, -d, hs (-d)⟩, ?_, ?_⟩,
    ⟨⟨_, d, hs d⟩, hs d, rfl⟩, ⟨⟨_, -d, hs (-d)⟩, hs (-d), rfl⟩⟩
  · exact congrArg (Quot.mk _) (Subtype.ext (hc d (-d) (add_neg_cancel d)))
  · exact congrArg (Quot.mk _) (Subtype.ext (hc (-d) d (neg_add_cancel d)))

/-- The sum of the identity and the shift by `(0, 1)` on the constant family of value `ℚ` is not
homogeneous of any degree: it is no representative of a morphism. -/
theorem not_isHomogeneous_id_add_shift
    (σ : (⨁ _ : ℤ × ℤ, ModuleCat.of ℚ ℚ) →ₗ[ℚ] ⨁ _ : ℤ × ℤ, ModuleCat.of ℚ ℚ)
    (hσ : ∀ i x, σ (lof ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) i x) =
      lof ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) (i + (0, 1)) x) (d : ℤ × ℤ) :
    ¬ IsHomogeneous (M := fun _ => ModuleCat.of ℚ ℚ) (N := fun _ => ModuleCat.of ℚ ℚ)
      (LinearMap.id + σ) d := by
  intro h
  obtain ⟨y, hy⟩ := h 0 (1 : ℚ)
  rw [LinearMap.add_apply, LinearMap.id_apply, hσ] at hy
  have h1 := congrArg (component ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) 0) hy
  have h2 := congrArg (component ℚ (ℤ × ℤ) (fun _ => ModuleCat.of ℚ ℚ) (0 + (0, 1))) hy
  rw [map_add, component.lof_self, component.of, component.of] at h1 h2
  by_cases hd : (0 : ℤ × ℤ) + d = 0
  · rw [dif_neg (show ¬(0 : ℤ × ℤ) = 0 + (0, 1) by decide),
      dif_neg (show ¬(0 : ℤ × ℤ) + d = 0 + (0, 1) by rw [hd]; decide)] at h2
    exact one_ne_zero ((zero_add (1 : ℚ)).symm.trans h2)
  · rw [dif_neg (show ¬(0 : ℤ × ℤ) + (0, 1) = 0 by decide), dif_neg hd] at h1
    exact one_ne_zero ((add_zero (1 : ℚ)).symm.trans h1)

/-- A map is homogeneous of degree `0` exactly when it carries the part of each degree into the
part of the same degree. -/
theorem isHomogeneous_zero_iff {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i} :
    IsHomogeneous f 0 ↔ ∀ (i : ι) (x : M i), ∃ y : N i,
      f (lof R ι (fun i => M i) i x) = lof R ι (fun i => N i) i y := by
  have key : ∀ (i : ι) (x : M i) (j : ι), j = i →
      ((∃ y : N j, f (lof R ι (fun i => M i) i x) = lof R ι (fun i => N i) j y) ↔
        ∃ y : N i, f (lof R ι (fun i => M i) i x) = lof R ι (fun i => N i) i y) := by
    rintro i x j rfl
    rfl
  exact forall_congr' fun i => forall_congr' fun x => key i x (i + 0) (add_zero i)

/-- A map homogeneous of degree `0` is the direct sum of its restrictions to the parts of each
degree. -/
theorem IsHomogeneous.eq_lmap {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i} (hf : IsHomogeneous f 0) :
    f = lmap fun i => component R ι (fun i => N i) i ∘ₗ f ∘ₗ lof R ι (fun i => M i) i := by
  refine linearMap_ext R fun i => LinearMap.ext fun x => ?_
  obtain ⟨y, hy⟩ := isHomogeneous_zero_iff.1 hf i x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lmap_lof, LinearMap.comp_apply,
    LinearMap.comp_apply, hy, component.lof_self]

/-- An isomorphism of degree `0` restricts to a linear equivalence between the parts of each
degree: two objects isomorphic by an isomorphism of degree `0` are isomorphic graded modules. -/
theorem ProjCat.nonempty_linearEquiv_of_iso (e : @Iso (ProjCat.{w, u} R ι) _ M N)
    (he : HasDegree e.hom 0) (i : ι) : Nonempty (M i ≃ₗ[R] N i) := by
  obtain ⟨f, hf, hfe⟩ := he
  obtain ⟨g, hge⟩ := ProjCat.exists_eq_mk e.inv
  obtain ⟨c, hg⟩ := g.2
  obtain ⟨u, hu⟩ := (ProjCat.mk_eq_mk_iff ⟨g.1 ∘ₗ f.1, _, hf.comp hg⟩
    ⟨LinearMap.id, 0, isHomogeneous_id⟩).1
    ((ProjCat.comp_eq_mk f g ⟨g.1 ∘ₗ f.1, _, hf.comp hg⟩ rfl e.hom e.inv hfe hge).symm.trans
      (e.hom_inv_id.trans (ProjCat.id_eq_mk ⟨LinearMap.id, 0, isHomogeneous_id⟩ rfl)))
  obtain ⟨v, hv⟩ := (ProjCat.mk_eq_mk_iff ⟨f.1 ∘ₗ g.1, _, hg.comp hf⟩
    ⟨LinearMap.id, 0, isHomogeneous_id⟩).1
    ((ProjCat.comp_eq_mk g f ⟨f.1 ∘ₗ g.1, _, hg.comp hf⟩ rfl e.inv e.hom hge hfe).symm.trans
      (e.inv_hom_id.trans (ProjCat.id_eq_mk ⟨LinearMap.id, 0, isHomogeneous_id⟩ rfl)))
  have hu' : (LinearMap.id : (⨁ i, M i) →ₗ[R] ⨁ i, M i) = u • (g.1 ∘ₗ f.1) := hu
  have hv' : (LinearMap.id : (⨁ i, N i) →ₗ[R] ⨁ i, N i) = v • (f.1 ∘ₗ g.1) := hv
  have hinj : Function.Injective f.1 := by
    intro x y hxy
    have hx := LinearMap.congr_fun hu' x
    have hy := LinearMap.congr_fun hu' y
    rw [LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply] at hx hy
    rw [hx, hy, hxy]
  have hsurj : Function.Surjective f.1 := by
    intro y
    refine ⟨(v : R) • g.1 y, ?_⟩
    have hy := LinearMap.congr_fun hv' y
    rw [LinearMap.id_apply, Units.smul_def, LinearMap.smul_apply, LinearMap.comp_apply,
      ← map_smul] at hy
    exact hy.symm
  rw [hf.eq_lmap] at hinj hsurj
  exact ⟨LinearEquiv.ofBijective _ ⟨(lmap_injective _).1 hinj i, (lmap_surjective _).1 hsurj i⟩⟩

/-- Conversely, linear equivalences between the parts of each degree assemble to an isomorphism
of degree `0`, whose inverse is of degree `0` too. -/
theorem ProjCat.exists_iso_of_linearEquiv (ε : ∀ i, M i ≃ₗ[R] N i) :
    ∃ e : @Iso (ProjCat.{w, u} R ι) _ M N, HasDegree e.hom 0 ∧ HasDegree e.inv 0 := by
  have h1 : IsHomogeneous (M := M) (N := N) (lmap fun i => (ε i).toLinearMap) 0 :=
    isHomogeneous_zero_iff.2 fun i x => ⟨ε i x, by rw [lmap_lof]; rfl⟩
  have h2 : IsHomogeneous (M := N) (N := M) (lmap fun i => (ε i).symm.toLinearMap) 0 :=
    isHomogeneous_zero_iff.2 fun i x => ⟨(ε i).symm x, by rw [lmap_lof]; rfl⟩
  refine ⟨⟨Quot.mk _ ⟨_, 0, h1⟩, Quot.mk _ ⟨_, 0, h2⟩, ?_, ?_⟩,
    ⟨⟨_, 0, h1⟩, h1, rfl⟩, ⟨⟨_, 0, h2⟩, h2, rfl⟩⟩
  · refine congrArg (Quot.mk _) (Subtype.ext ?_)
    show (lmap fun i => (ε i).symm.toLinearMap) ∘ₗ (lmap fun i => (ε i).toLinearMap) =
      LinearMap.id
    rw [← lmap_comp]
    simp
  · refine congrArg (Quot.mk _) (Subtype.ext ?_)
    show (lmap fun i => (ε i).toLinearMap) ∘ₗ (lmap fun i => (ε i).symm.toLinearMap) =
      LinearMap.id
    rw [← lmap_comp]
    simp

end Degree

section Internal

variable {R : Type u} [CommRing R] {ι : Type} [AddCommMonoid ι] [DecidableEq ι]

/-- Bigraded rational vector spaces, as for link homology: the class of a map `f` is of degree
`(0, s)` exactly when `f` restricts, for all `i` and `j`, to a linear map from the part of degree
`(i, j)` to the part of degree `(i, j + s)`. -/
theorem ProjCat.hasDegree_rat_iff {M N : ℤ × ℤ → ModuleCat.{w} ℚ}
    (f : {f : (⨁ p, M p) →ₗ[ℚ] ⨁ p, N p // ∃ d, IsHomogeneous f d}) (s : ℤ) :
    HasDegree (Quot.mk _ f : @Quiver.Hom (ProjCat.{w, 0} ℚ (ℤ × ℤ)) _ M N) (0, s) ↔
      ∀ i j, ∃ g : M (i, j) →ₗ[ℚ] N (i, j + s), ∀ x,
        f.1 (lof ℚ _ (fun p => M p) (i, j) x) = lof ℚ _ (fun p => N p) (i, j + s) (g x) := by
  have key : ∀ (p q : ℤ × ℤ) (g : M p →ₗ[ℚ] N q) (q' : ℤ × ℤ), q = q' → ∃ g' : M p →ₗ[ℚ] N q',
      ∀ x, lof ℚ _ (fun p => N p) q (g x) = lof ℚ _ (fun p => N p) q' (g' x) := by
    rintro p q g _ rfl
    exact ⟨g, fun _ => rfl⟩
  rw [hasDegree_mk_iff]
  constructor
  · intro h i j
    obtain ⟨g, hg⟩ := isHomogeneous_iff_exists_family.1 h
    obtain ⟨g', hg'⟩ := key _ _ (g (i, j)) (i, j + s) (by simp)
    exact ⟨g', fun x => by rw [hg, toModule_lof, LinearMap.comp_apply, hg']⟩
  · rintro h ⟨i, j⟩ x
    obtain ⟨g, hg⟩ := h i j
    obtain ⟨g', hg'⟩ := key _ _ g ((i, j) + (0, s)) (by simp)
    exact ⟨g' x, by rw [hg, hg']⟩

/-- Modules with an internal grading over an `R`-algebra `A`, such as a graded ring: an `A`-linear
map `f` becomes a map homogeneous of degree `d` between the direct sums of the parts exactly when
`f` takes the part of each degree `i` into the part of degree `i + d`. -/
theorem isHomogeneous_decompose_iff {A : Type*} [Ring A] [Algebra R A] {V W : Type w}
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V] [AddCommGroup W] [Module R W]
    [Module A W] [IsScalarTower R A W] (𝒱 : ι → Submodule R V) (𝒲 : ι → Submodule R W)
    [Decomposition 𝒱] [Decomposition 𝒲] (f : V →ₗ[A] W) (d : ι) :
    IsHomogeneous (M := fun i => ModuleCat.of R (𝒱 i)) (N := fun i => ModuleCat.of R (𝒲 i))
        ((decomposeLinearEquiv 𝒲).toLinearMap ∘ₗ f.restrictScalars R ∘ₗ
          (decomposeLinearEquiv 𝒱).symm.toLinearMap) d ↔
      ∀ i, ∀ x ∈ 𝒱 i, f x ∈ 𝒲 (i + d) := by
  have key : ∀ (i : ι) (x : 𝒱 i), ((decomposeLinearEquiv 𝒲).toLinearMap ∘ₗ f.restrictScalars R ∘ₗ
      (decomposeLinearEquiv 𝒱).symm.toLinearMap) (lof R ι (fun i => 𝒱 i) i x) =
        decompose 𝒲 (f x) := fun i x => by simp [decomposeLinearEquiv_apply]
  refine forall_congr' fun i => ⟨fun h x hx => ?_, fun h x => ⟨⟨f x, h x x.2⟩, ?_⟩⟩
  · obtain ⟨y, hy⟩ := h ⟨x, hx⟩
    have e : decompose 𝒲 (f x) = decompose 𝒲 (y : W) :=
      (key i ⟨x, hx⟩).symm.trans (hy.trans (decompose_coe 𝒲 y).symm)
    rw [(decompose 𝒲).injective e]
    exact y.2
  · exact (key i x).trans (decompose_of_mem 𝒲 (h x x.2))

open MvPolynomial in
/-- The ring `ℤ[c]`, graded with `c` in degree `2`: multiplication by `c` gives a morphism of degree
`2` and of no other degree. -/
theorem ProjCat.exists_hasDegree_mul_X :
    letI := weightedGradedAlgebra ℤ fun _ : Unit => 2
    let 𝒜 := weightedHomogeneousSubmodule ℤ fun _ : Unit => 2
    ∃ f : {f : (⨁ i, 𝒜 i) →ₗ[ℤ] ⨁ i, 𝒜 i // ∃ d, IsHomogeneous (M := fun i => ModuleCat.of ℤ (𝒜 i))
        (N := fun i => ModuleCat.of ℤ (𝒜 i)) f d},
      (∀ x, f.1 (decompose 𝒜 x) = decompose 𝒜 (X () * x)) ∧
        ∀ d, HasDegree (Quot.mk _ f : @Quiver.Hom (ProjCat.{0, 0} ℤ ℕ) _
          (fun i => ModuleCat.of ℤ (𝒜 i)) fun i => ModuleCat.of ℤ (𝒜 i)) d ↔ d = 2 := by
  intro 𝒜
  let := weightedGradedAlgebra ℤ fun _ : Unit => 2
  have key := isHomogeneous_decompose_iff 𝒜 𝒜 (LinearMap.mulLeft (MvPolynomial Unit ℤ) (X ()))
  have h2 : ∀ i, ∀ x ∈ 𝒜 i, X () * x ∈ 𝒜 (i + 2) := fun i x hx => by
    rw [add_comm]
    exact (isWeightedHomogeneous_X ℤ _ ()).mul hx
  refine ⟨⟨_, 2, (key 2).2 h2⟩, fun x => ?_, fun d => ?_⟩
  · rw [← decomposeLinearEquiv_apply 𝒜 x, ← decomposeLinearEquiv_apply 𝒜 (X () * x)]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.restrictScalars_apply, LinearMap.mulLeft_apply]
  · rw [hasDegree_mk_iff, key]
    refine ⟨fun h => ?_, fun h => h ▸ h2⟩
    have h1 := h 0 1 (isWeightedHomogeneous_one ℤ _)
    rw [LinearMap.mulLeft_apply, mul_one, zero_add] at h1
    exact IsWeightedHomogeneous.inj_right (X_ne_zero ()) h1 (isWeightedHomogeneous_X ℤ _ ())

end Internal

end GradedModule
