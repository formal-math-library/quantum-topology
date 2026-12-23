/-
Tests for the hat Heegaard Floer homology of a pointed Heegaard diagram.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface.Sanity
import Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity
import Canon.HeegaardFloer.Hat.Sanity
import Canon.Lemmas.HeegaardFloer.BigonDifferential
import Canon.Lemmas.HeegaardFloer.CapCount
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.GenusZero
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.Positivity
import Canon.Lemmas.HeegaardFloer.ShearedBigon
import Canon.Lemmas.HeegaardFloer.SphereComplex
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.HeegaardFloer.TorusSlopes
import Canon.Lemmas.Homology.DifferentialModule
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Tests for `HeegaardFloer.hatFloerHomology`

* The homology of an endomorphism.  With the zero endomorphism it is the whole space; it
  vanishes exactly when every cycle is a boundary; for a differential on a space of finite
  dimension its dimension plus twice the rank of the differential is the dimension of the space.
  For the endomorphism `(x, y) ↦ (0, x)` it vanishes, for `(x, y, z) ↦ (0, x, 0)` it has
  dimension one, and for the projection `(x, y) ↦ (x, 0)`, which is not a differential, it is
  the kernel.
* The hat homology.  It is the homology of the hat differential of the complex of a link whose
  two families of basepoints coincide, and it depends on the basepoints through their set only.
  When no class of Maslov index one avoids the basepoints, it is the space spanned by the
  generators; it vanishes when the two tori are disjoint.  With finitely many generators its
  dimension is at most their number and, when the differential squares to zero, has the parity
  of their number.
* The three-sphere.  For the diagram of genus zero the hat homology has dimension one, as the
  homology of the combinatorial complex of that diagram.
* Curves in the plane, which is its own first symmetric product.  For the real and the imaginary
  axis there is one generator and no class of Maslov index one, and the hat homology has
  dimension one.  For the unit circle and the imaginary axis there are two generators; the bigon
  on the side of `1` has Maslov index one, multiplicity one at the points inside it and zero at
  the points outside, so it is counted exactly when no basepoint lies inside it.
* A count.  The real axis and the unit circle without `-i` meet at `-1` and `1`, and for the
  standard complex structure the half disc above the axis is, up to translation, the one
  holomorphic disk of Maslov index one.  When no basepoint lies in it the two generators
  cancel and the hat homology vanishes; with a basepoint in it no disk is counted and the hat
  homology has dimension two, also when a second basepoint lies outside.  In this model the
  Maslov index of a class and its multiplicity at a point off the two curves do not depend on
  the representative from which they are read off.
* The symmetric product itself.  For a diagram of genus zero on any Riemann surface, with the
  hat homology taken in the zero-fold symmetric product of the surface, a one-point space, the
  hat homology is the field with two elements, whatever the basepoints and the path: the hat
  Heegaard Floer homology of the three-sphere.  It is isomorphic to the homology of the
  combinatorial complex of the diagram.
* The first symmetric product of the plane itself, with its complex structure.  It is
  biholomorphic to the plane, by the map that sends a complex number to its class, so the hat
  homology of two curves in it is the hat homology computed in the plane.  For the real axis
  and the unit circle without `-i` the bigon is counted: the hat homology vanishes when no
  basepoint lies in the bigon, and has dimension two with a basepoint in it.
* A bigon with unequal corners.  The shear `x + i y ↦ x + i (y + x² / 2)` carries the real axis
  and the punctured circle to a parabola and a curve that meet at the angles `3π / 4` and
  `π / 4`.  The classes between the two corners have Maslov index one through the corner term
  of the index, the sheared half disc is the one holomorphic disk for the sheared complex
  structure, and the hat homology vanishes.
* A closed surface.  The torus of two angles with its meridian and its longitude is the
  Heegaard diagram of genus one of the three-sphere, with a complex structure on its Heegaard
  surface.  In the first symmetric product of the torus there is one generator and every class
  of Whitney disks has Maslov index zero; so the hat homology is the field with two elements,
  for every family of basepoints and every path of almost complex structures: the hat Heegaard
  Floer homology of the three-sphere.
-/

namespace HeegaardFloer
namespace HatComplexSanity

open scoped Manifold ContDiff

/-! ### The homology of an endomorphism -/

section Homology

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The homology of the zero endomorphism is the whole space. -/
theorem differentialHomology_zero :
    Nonempty (differentialHomology (0 : V →ₗ[ZMod 2] V) ≃ₗ[ZMod 2] V) := by
  have h : (LinearMap.range (0 : V →ₗ[ZMod 2] V)).comap
      (LinearMap.ker (0 : V →ₗ[ZMod 2] V)).subtype = ⊥ := by
    rw [LinearMap.range_zero, Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact Subtype.val_injective
  exact ⟨(Submodule.quotEquivOfEqBot _ h).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)⟩

/-- The homology of the zero endomorphism of the field with two elements is that field. -/
theorem differentialHomology_zero_zmod :
    Nonempty (differentialHomology (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] ZMod 2) :=
  differentialHomology_zero

/-- The homology vanishes exactly when every cycle is a boundary. -/
theorem subsingleton_differentialHomology_iff (δ : V →ₗ[ZMod 2] V) :
    Subsingleton (differentialHomology δ) ↔ LinearMap.ker δ ≤ LinearMap.range δ := by
  change Subsingleton (↥(LinearMap.ker δ) ⧸
    (LinearMap.range δ).comap (LinearMap.ker δ).subtype) ↔ _
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]

/-- A cycle that is not a boundary gives a non-zero homology. -/
theorem nontrivial_differentialHomology (δ : V →ₗ[ZMod 2] V) (c : V) (hc : δ c = 0)
    (hb : c ∉ LinearMap.range δ) : Nontrivial (differentialHomology δ) := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_differentialHomology_iff]
  exact fun h => hb (h hc)

/-- For a differential on a space of finite dimension, the dimension of the homology plus
twice the rank of the differential is the dimension of the space. -/
theorem finrank_differentialHomology_add [Module.Finite (ZMod 2) V] (δ : V →ₗ[ZMod 2] V)
    (h : δ ∘ₗ δ = 0) :
    Module.finrank (ZMod 2) (differentialHomology δ) +
      2 * Module.finrank (ZMod 2) (LinearMap.range δ) = Module.finrank (ZMod 2) V :=
  DifferentialModule.finrank_homology_add δ h

/-- On a space of finite dimension the homology has at most the dimension of the space. -/
theorem finrank_differentialHomology_le [Module.Finite (ZMod 2) V] (δ : V →ₗ[ZMod 2] V) :
    Module.finrank (ZMod 2) (differentialHomology δ) ≤ Module.finrank (ZMod 2) V := by
  change Module.finrank (ZMod 2) (↥(LinearMap.ker δ) ⧸
    (LinearMap.range δ).comap (LinearMap.ker δ).subtype) ≤ _
  exact (Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _)

/-- The endomorphism `(x, y) ↦ (0, x)` of the plane over the field with two elements. -/
def step : ZMod 2 × ZMod 2 →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  (LinearMap.inr (ZMod 2) (ZMod 2) (ZMod 2)).comp (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))

/-- The homology of `(x, y) ↦ (0, x)` vanishes: the cycles `(0, y)` are the boundaries. -/
theorem subsingleton_differentialHomology_step : Subsingleton (differentialHomology step) := by
  rw [subsingleton_differentialHomology_iff]
  rintro ⟨x, y⟩ hxy
  have hx : x = 0 := by simpa [step] using hxy
  exact ⟨(y, 0), by simp [step, hx]⟩

/-- The projection `(x, y) ↦ (x, 0)` of the plane over the field with two elements; it is not a
differential. -/
def proj : ZMod 2 × ZMod 2 →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  (LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2)).comp (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))

/-- The homology of the projection `(x, y) ↦ (x, 0)` is not zero: the cycle `(0, 1)` is not a
boundary.  Here the boundary `(1, 0)` is not a cycle, and it is not divided out. -/
theorem nontrivial_differentialHomology_proj : Nontrivial (differentialHomology proj) := by
  refine nontrivial_differentialHomology proj (0, 1) (by simp [proj]) ?_
  rintro ⟨⟨x, y⟩, h⟩
  simp [proj] at h

/-- The matrix of the endomorphism `(x, y, z) ↦ (0, x, 0)`. -/
def stepMatrix : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![0, 0, 0; 1, 0, 0; 0, 0, 0]

/-- The homology of `(x, y, z) ↦ (0, x, 0)` has dimension one: it is spanned by the class of
`(0, 0, 1)`. -/
theorem finrank_differentialHomology_stepMatrix :
    Module.finrank (ZMod 2) (differentialHomology stepMatrix.mulVecLin) = 1 :=
  DifferentialModule.finrank_homology_mulVecLin (K := ZMod 2) (p := Fin 1) stepMatrix
    (by decide) !![0; 1; 0] !![1, 0, 0] !![0, 1, 0] !![1; 0; 0] (by decide) (by decide)
    (by decide)

end Homology

/-! ### The hat homology -/

section Hat

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d k k' : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  (q : (Fin d → S) → X) (a b : Fin d → Set S) (w : Fin k → S)
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The hat homology is the homology of the hat differential of the complex of a link, taken
with both families of basepoints equal to `w`: in both, a class is counted exactly when one is
its only Maslov index and zero its only multiplicity at every basepoint. -/
theorem hatFloerHomology_eq_differentialHomology :
    hatFloerHomology.model q a b w J = differentialHomology (hatFloerDifferential q a b w w J) := by
  unfold hatFloerHomology.model hatFloerDifferential diskCount
  congr 2
  funext x
  congr 1
  funext y
  congr 1
  refine finsum_congr fun φ => ?_
  congr 1
  refine propext (and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h i => ⟨h _ ⟨i, rfl⟩, h _ ⟨i, rfl⟩⟩, ?_⟩)
  rintro h p ⟨i, rfl⟩
  exact (h i).1

/-- The hat homology depends on the basepoints through their set only: two families of
basepoints with the same points give the same homology. -/
theorem hatFloerHomology_eq_of_range_eq (w' : Fin k' → S) (h : Set.range w = Set.range w') :
    hatFloerHomology.model q a b w J = hatFloerHomology.model q a b w' J := by
  unfold hatFloerHomology.model
  rw [h]

/-- When the differential vanishes, the hat homology is the space spanned by the generators. -/
theorem hatFloerHomology_of_differential_eq_zero (h : hatFloerDifferential q a b w w J = 0) :
    Nonempty (hatFloerHomology.model q a b w J ≃ₗ[ZMod 2]
      (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2)) := by
  rw [hatFloerHomology_eq_differentialHomology q a b w J, h]
  exact differentialHomology_zero

/-- When no class of Whitney disks of Maslov index one between two generators has multiplicity
zero at every basepoint, no disk is counted, and the hat homology is the space spanned by the
generators. -/
theorem hatFloerHomology_of_forall_not
    (h : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)),
      HasClassMaslovIndex q a b φ 1 → ¬ ∀ p ∈ Set.range w, HasClassMultiplicity q a b p φ 0) :
    Nonempty (hatFloerHomology.model q a b w J ≃ₗ[ZMod 2]
      (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2)) := by
  have key : ∀ δ : (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2), δ = 0 →
      Nonempty (differentialHomology δ ≃ₗ[ZMod 2]
        (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2)) :=
    fun δ hδ => hδ ▸ differentialHomology_zero
  unfold hatFloerHomology.model
  refine key _ (Finsupp.lhom_ext fun x c => ?_)
  rw [Finsupp.linearCombination_single, LinearMap.zero_apply,
    finsum_eq_zero_of_forall_eq_zero, smul_zero]
  intro y
  unfold diskCount
  rw [finsum_eq_zero_of_forall_eq_zero, Finsupp.single_zero]
  exact fun φ => if_neg fun hφ => h x y φ hφ.1 fun p hp => (hφ.2.2 p hp 0).2 rfl

/-- When no class of Whitney disks between two generators has Maslov index one, the hat
homology is the space spanned by the generators. -/
theorem hatFloerHomology_of_forall_not_hasClassMaslovIndex
    (h : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)),
      ¬ HasClassMaslovIndex q a b φ 1) :
    Nonempty (hatFloerHomology.model q a b w J ≃ₗ[ZMod 2]
      (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2)) :=
  hatFloerHomology_of_forall_not q a b w J fun x y φ hφ => absurd hφ (h x y φ)

/-- When the two tori are disjoint there is no generator and the hat homology vanishes. -/
theorem subsingleton_hatFloerHomology_of_disjoint
    (h : Disjoint (torus.model q a) (torus.model q b)) :
    Subsingleton (hatFloerHomology.model q a b w J) := by
  have : IsEmpty ↥(torus.model q a ∩ torus.model q b) :=
    ⟨fun x => Set.disjoint_left.mp h x.2.1 x.2.2⟩
  unfold hatFloerHomology.model
  rw [subsingleton_differentialHomology_iff]
  intro c _
  rw [Subsingleton.elim c 0]
  exact Submodule.zero_mem _

/-- With finitely many generators, the dimension of the hat homology is at most their
number. -/
theorem finrank_hatFloerHomology_le [Finite ↥(torus.model q a ∩ torus.model q b)] :
    Module.finrank (ZMod 2) (hatFloerHomology.model q a b w J) ≤
      Nat.card ↥(torus.model q a ∩ torus.model q b) := by
  have := Fintype.ofFinite ↥(torus.model q a ∩ torus.model q b)
  rw [Nat.card_eq_fintype_card, ← Module.finrank_finsupp_self (R := ZMod 2)]
  unfold hatFloerHomology.model
  exact finrank_differentialHomology_le _

/-- With finitely many generators and a differential that squares to zero, the dimension of the
hat homology plus twice the rank of the differential is the number of generators; so the
dimension has the parity of the number of generators. -/
theorem finrank_hatFloerHomology_add [Finite ↥(torus.model q a ∩ torus.model q b)]
    (h : hatFloerDifferential q a b w w J ∘ₗ hatFloerDifferential q a b w w J = 0) :
    Module.finrank (ZMod 2) (hatFloerHomology.model q a b w J) +
      2 * Module.finrank (ZMod 2) (LinearMap.range (hatFloerDifferential q a b w w J)) =
      Nat.card ↥(torus.model q a ∩ torus.model q b) := by
  have := Fintype.ofFinite ↥(torus.model q a ∩ torus.model q b)
  rw [Nat.card_eq_fintype_card, ← Module.finrank_finsupp_self (R := ZMod 2),
    hatFloerHomology_eq_differentialHomology q a b w J]
  exact finrank_differentialHomology_add _ h

end Hat

/-! ### The diagram of genus zero of the three-sphere -/

section GenusZero

open GenusZero

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {k : ℕ} (a b : Fin 0 → Set S)
  (w : Fin k → S)
  (J : ℝ → ∀ x : Fin 0 → ℂ, TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)

/-- The hat homology of the diagram of genus zero is the field with two elements: the
symmetric product is a point, which is the only generator, and the only class of Whitney disks
has Maslov index zero, so no disk is counted. -/
theorem hatFloerHomology_q₀ :
    Nonempty (hatFloerHomology.model (q₀ S) a b w J ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨e⟩ := hatFloerHomology_of_forall_not_hasClassMaslovIndex (q₀ S) a b w J
    fun x y φ hφ => absurd ((hasClassMaslovIndex_iff a b φ 1).mp hφ) one_ne_zero
  obtain ⟨hU⟩ := nonempty_unique_generator a b
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default)⟩

/-- The hat homology of the diagram of genus zero on the complex line with one basepoint, for
the zero family of endomorphisms, is the field with two elements. -/
theorem hatFloerHomology_q₀_complex :
    Nonempty (hatFloerHomology.model (q₀ ℂ) (fun i => i.elim0) (fun i => i.elim0)
      (fun _ : Fin 1 => (0 : ℂ)) (fun _ _ => 0) ≃ₗ[ZMod 2] ZMod 2) :=
  hatFloerHomology_q₀ _ _ _ _

/-- The hat homology of the diagram of genus zero has dimension one. -/
theorem finrank_hatFloerHomology_q₀ :
    Module.finrank (ZMod 2) (hatFloerHomology.model (q₀ S) a b w J) = 1 := by
  obtain ⟨e⟩ := hatFloerHomology_q₀ a b w J
  rw [e.finrank_eq, Module.finrank_self]

/-- The hat homology of the diagram of genus zero is not zero. -/
theorem nontrivial_hatFloerHomology_q₀ : Nontrivial (hatFloerHomology.model (q₀ S) a b w J) := by
  obtain ⟨e⟩ := hatFloerHomology_q₀ a b w J
  exact e.toEquiv.nontrivial

/-- The two models agree on the diagram of genus zero: the homology of the complex that counts
holomorphic disks is isomorphic to the homology of the combinatorial complex of the code of the
diagram, the code without crossings. -/
theorem hatFloerHomology_q₀_equiv_hatHomology :
    Nonempty (hatFloerHomology.model (q₀ S) a b w J ≃ₗ[ZMod 2]
      hatHomology (fun d : Fin 0 × ZMod 4 => d) (fun q : Fin 0 × Bool => q.1) ∅) := by
  obtain ⟨e⟩ := hatFloerHomology_q₀ a b w J
  have := finite_hatHomology (fun d : Fin 0 × ZMod 4 => d) (fun q : Fin 0 × Bool => q.1) ∅
  obtain ⟨f⟩ : Nonempty (ZMod 2 ≃ₗ[ZMod 2]
      hatHomology (fun d : Fin 0 × ZMod 4 => d) (fun q : Fin 0 × Bool => q.1) ∅) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (by rw [finrank_hatHomology_empty, Module.finrank_self])
  exact ⟨e.trans f⟩

end GenusZero

/-! ### Curves in the plane -/

section Plane

open LinkComplexSanity

variable {k : ℕ} (w : Fin k → ℂ)
  (J : ℝ → ∀ x : Fin 1 → ℂ, TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)

/-- The plane is its own first symmetric product.  For the real and the imaginary axis there is
one generator, the origin, and every class of Whitney disks has Maslov index zero; so the hat
homology is the field with two elements, wherever the basepoints lie. -/
theorem hatFloerHomology_axes :
    Nonempty (hatFloerHomology.model q₁ realAxis imagAxis w J ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨e⟩ := hatFloerHomology_of_forall_not_hasClassMaslovIndex q₁ realAxis imagAxis w J
    fun x y φ hφ => absurd ((hasClassMaslovIndex_axes_iff x.2 y.2 φ 1).mp hφ) one_ne_zero
  obtain ⟨hU⟩ := generators_axes_unique
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default)⟩

/-- For the unit circle and the imaginary axis there are two generators, `i` and `-i`, so the
hat homology has dimension at most two. -/
theorem finrank_hatFloerHomology_circle_le :
    Module.finrank (ZMod 2) (hatFloerHomology.model q₁ unitCircle imagAxis w J) ≤ 2 := by
  have hfin : (torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis).Finite := by
    rw [torus_circle_inter]
    exact Set.toFinite _
  have := hfin.to_subtype
  refine (finrank_hatFloerHomology_le q₁ unitCircle imagAxis w J).trans ?_
  rw [Nat.card_coe_set_eq, torus_circle_inter]
  exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])

/-- The condition on the Maslov index, on a bigon: the class of the bigon between the unit
circle and the imaginary axis on the side of `1`, which runs from `-i` to `i`, has Maslov index
one.  So it is among the classes that the differential counts. -/
theorem hasClassMaslovIndex_bigon : HasClassMaslovIndex q₁ unitCircle imagAxis rightClass 1 :=
  hasClassMaslovIndex_rightClass

/-- The condition on the basepoints, on a bigon: the class of the bigon on the side of `1` has
multiplicity one at a point inside the bigon. -/
theorem hasClassMultiplicity_bigon_one {p : ℂ} (hp : 0 < p.re) (hn : ‖p‖ < 1) :
    HasClassMultiplicity q₁ unitCircle imagAxis p rightClass 1 :=
  hasClassMultiplicity_rightClass_one hp hn

/-- The class of the bigon on the side of `1` has multiplicity zero at the points on the other
side of the line and at the points outside the circle: basepoints there do not exclude it from
the differential. -/
theorem hasClassMultiplicity_bigon_zero {p : ℂ} (hp : p.re < 0 ∨ 1 < ‖p‖) :
    HasClassMultiplicity q₁ unitCircle imagAxis p rightClass 0 :=
  hasClassMultiplicity_rightClass_zero hp

/-- The reflected bigon, which runs through the bigon on the side of `-1` backwards, has Maslov
index minus one: it is not counted. -/
theorem hasClassMaslovIndex_reflectedBigon :
    HasClassMaslovIndex q₁ unitCircle imagAxis leftClass (-1) :=
  hasClassMaslovIndex_leftClass

end Plane

/-! ### The real axis and a punctured circle: the bigon is counted -/

section Bigon

open LinkComplexSanity Complex

variable {k : ℕ} (w : Fin k → ℂ)

/-- For the real axis, the unit circle without `-i` and the standard complex structure, the
hat homology is the homology of the map that counts the holomorphic disks in the classes whose
one Maslov index is one and whose one multiplicity at every basepoint is zero. -/
theorem hatFloerHomology_bigon_eq :
    hatFloerHomology.model q₁ realAxis puncturedCircle w PlaneModel.standardStructure =
      differentialHomology (PlaneModel.countingMap fun _ _ φ =>
        (∀ μ, HasClassMaslovIndex q₁ realAxis puncturedCircle φ μ → μ = 1) ∧
        ∀ p ∈ Set.range w, ∀ n, HasClassMultiplicity q₁ realAxis puncturedCircle p φ n ↔ n = 0) :=
  rfl

/-- The Maslov index of a class is that of a representative, and in this model it does not
depend on the representative: a class of Whitney disks between the real axis and the unit
circle without `-i` has at most one Maslov index. -/
theorem hasClassMaslovIndex_bigon_unique {x y : ℂ}
    (φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => x)
      (fun _ => y))
    {μ μ' : ℤ} (h : HasClassMaslovIndex q₁ realAxis puncturedCircle φ μ)
    (h' : HasClassMaslovIndex q₁ realAxis puncturedCircle φ μ') : μ = μ' := by
  obtain ⟨U, hU, -, hμ⟩ := h
  obtain ⟨V, hV, -, hμ'⟩ := h'
  rw [← PlaneModel.planeDisk_eval U] at hU hμ
  rw [← PlaneModel.planeDisk_eval V] at hV hμ'
  have e := (PlaneModel.hasMaslovIndex_real_puncturedCircle_iff
    (PlaneModel.isWhitneyDisk_planeDisk_iff.1 hU)).1 hμ
  have e' := (PlaneModel.hasMaslovIndex_real_puncturedCircle_iff
    (PlaneModel.isWhitneyDisk_planeDisk_iff.1 hV)).1 hμ'
  have h0 : Real.pi * ((μ : ℝ) - μ') = 0 := by linarith
  have h1 := (mul_eq_zero.1 h0).resolve_left Real.pi_ne_zero
  exact_mod_cast sub_eq_zero.1 h1

/-- The multiplicity of a class at a point is that of a representative transverse to the
divisor of the point, and in this model it does not depend on the representative: at a point
off the unit circle and off the real axis, a class of Whitney disks between the real axis and
the unit circle without `-i` has at most one multiplicity. -/
theorem hasClassMultiplicity_bigon_unique {x y : ℂ}
    (φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => x)
      (fun _ => y))
    {p : ℂ} (hp : ‖p‖ ≠ 1) (him : p.im ≠ 0) {n n' : ℤ}
    (h : HasClassMultiplicity q₁ realAxis puncturedCircle p φ n)
    (h' : HasClassMultiplicity q₁ realAxis puncturedCircle p φ n') : n = n' := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · rcases lt_or_gt_of_ne him with hneg | hpos
    · rw [PlaneModel.eq_zero_of_hasClassMultiplicity_of_off (Or.inl ⟨hlt, hneg⟩) h,
        PlaneModel.eq_zero_of_hasClassMultiplicity_of_off (Or.inl ⟨hlt, hneg⟩) h']
    · have ⟨U, hU, _, _⟩ := h
      rw [← PlaneModel.planeDisk_eval U] at hU
      obtain ⟨hx, hy⟩ := PlaneModel.eq_one_or_eq_neg_one_of_isWhitneyDisk
        (PlaneModel.isWhitneyDisk_planeDisk_iff.1 hU)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rw [PlaneModel.eq_zero_of_hasClassMultiplicity_of_im_pos hlt hpos h,
          PlaneModel.eq_zero_of_hasClassMultiplicity_of_im_pos hlt hpos h']
      · rw [PlaneModel.eq_neg_one_of_hasClassMultiplicity_of_im_pos hlt hpos h,
          PlaneModel.eq_neg_one_of_hasClassMultiplicity_of_im_pos hlt hpos h']
      · rw [PlaneModel.eq_one_of_hasClassMultiplicity_of_im_pos hlt hpos h,
          PlaneModel.eq_one_of_hasClassMultiplicity_of_im_pos hlt hpos h']
      · rw [PlaneModel.eq_zero_of_hasClassMultiplicity_of_im_pos hlt hpos h,
          PlaneModel.eq_zero_of_hasClassMultiplicity_of_im_pos hlt hpos h']
  · rw [PlaneModel.eq_zero_of_hasClassMultiplicity_of_off (Or.inr ⟨hgt, him⟩) h,
      PlaneModel.eq_zero_of_hasClassMultiplicity_of_off (Or.inr ⟨hgt, him⟩) h']

/-- The bigon is counted when no basepoint lies in it.  The real axis and the unit circle
without `-i` meet at `-1` and `1`, and the half disc above the axis is, up to translation, the
one holomorphic disk of Maslov index one.  When every basepoint lies in the open lower half
disc, or outside the closed unit disc and off the axis, the differential sends `-1` to `1`,
and the hat homology vanishes. -/
theorem subsingleton_hatFloerHomology_bigon_of_off
    (hw : ∀ i, ‖w i‖ < 1 ∧ (w i).im < 0 ∨ 1 < ‖w i‖ ∧ (w i).im ≠ 0) :
    Subsingleton
      (hatFloerHomology.model q₁ realAxis puncturedCircle w PlaneModel.standardStructure) := by
  rw [hatFloerHomology_bigon_eq, subsingleton_differentialHomology_iff]
  refine PlaneModel.ker_countingMap_le_range_of_pos
    ⟨fun μ hμ => (PlaneModel.hasClassMaslovIndex_bigon_iff _ μ).1 hμ, ?_⟩
  rintro p ⟨i, rfl⟩ n
  exact PlaneModel.hasClassMultiplicity_bigonClass_iff_of_off (hw i)

/-- The bigon is not counted when a basepoint lies in it.  Every class of Whitney disks of
Maslov index one between the real axis and the unit circle without `-i` runs from `-1` to `1`
or back, and has multiplicity `1` or `-1` at each point of the open upper half disc.  So with
a basepoint there no disk is counted, for any path of almost complex structures, and the hat
homology is the space spanned by the two generators. -/
theorem hatFloerHomology_bigon_of_inside
    (J : ℝ → ∀ x : Fin 1 → ℂ,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)
    {i : Fin k} (hn : ‖w i‖ < 1) (him : 0 < (w i).im) :
    Nonempty (hatFloerHomology.model q₁ realAxis puncturedCircle w J ≃ₗ[ZMod 2]
      (↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ ZMod 2)) := by
  refine hatFloerHomology_of_forall_not q₁ realAxis puncturedCircle w J fun x y φ hφ h => ?_
  have h0 := h (w i) ⟨i, rfl⟩
  rcases PlaneModel.eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
    rcases PlaneModel.eq_genMinus_or_eq_genPlus y with rfl | rfl
  · exact one_ne_zero ((PlaneModel.hasClassMaslovIndex_same_iff (-1) φ 1).1 hφ)
  · exact zero_ne_one (PlaneModel.eq_one_of_hasClassMultiplicity_of_im_pos hn him h0)
  · have := PlaneModel.eq_neg_one_of_hasClassMultiplicity_of_im_pos hn him h0
    omega
  · exact one_ne_zero ((PlaneModel.hasClassMaslovIndex_same_iff 1 φ 1).1 hφ)

/-- With a basepoint in the bigon the hat homology has dimension two, the number of
generators. -/
theorem finrank_hatFloerHomology_bigon_of_inside
    (J : ℝ → ∀ x : Fin 1 → ℂ,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)
    {i : Fin k} (hn : ‖w i‖ < 1) (him : 0 < (w i).im) :
    Module.finrank (ZMod 2) (hatFloerHomology.model q₁ realAxis puncturedCircle w J) = 2 := by
  obtain ⟨e⟩ := hatFloerHomology_bigon_of_inside w J hn him
  have := Nat.finite_of_card_ne_zero (PlaneModel.card_generators ▸ two_ne_zero)
  have := Fintype.ofFinite ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle)
  rw [e.finrank_eq, Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card]
  exact PlaneModel.card_generators

/-- Without basepoints the two generators cancel, and the hat homology vanishes. -/
theorem subsingleton_hatFloerHomology_bigon_empty :
    Subsingleton (hatFloerHomology.model (fun p : Fin 1 → ℂ => p) (fun _ => {z : ℂ | z.im = 0})
      (fun _ => {z : ℂ | ‖z‖ = 1 ∧ z ≠ -I}) (fun i : Fin 0 => i.elim0)
      PlaneModel.standardStructure) :=
  subsingleton_hatFloerHomology_bigon_of_off _ fun i => i.elim0

/-- With the basepoint `-i/2`, below the axis, the bigon is counted and the hat homology
vanishes. -/
theorem subsingleton_hatFloerHomology_bigon_below :
    Subsingleton (hatFloerHomology.model (fun p : Fin 1 → ℂ => p) (fun _ => {z : ℂ | z.im = 0})
      (fun _ => {z : ℂ | ‖z‖ = 1 ∧ z ≠ -I}) (fun _ : Fin 1 => -I / 2)
      PlaneModel.standardStructure) :=
  subsingleton_hatFloerHomology_bigon_of_off _ fun _ => Or.inl
    ⟨by rw [norm_div, norm_neg, norm_I]; norm_num, by simp; norm_num⟩

/-- With the basepoint `i/2`, in the bigon, the hat homology has dimension two. -/
theorem finrank_hatFloerHomology_bigon_inside :
    Module.finrank (ZMod 2) (hatFloerHomology.model (fun p : Fin 1 → ℂ => p)
      (fun _ => {z : ℂ | z.im = 0}) (fun _ => {z : ℂ | ‖z‖ = 1 ∧ z ≠ -I})
      (fun _ : Fin 1 => I / 2) PlaneModel.standardStructure) = 2 :=
  finrank_hatFloerHomology_bigon_of_inside _ _ (i := 0)
    (by rw [norm_div, norm_I]; norm_num) (by simp)

/-- With the two basepoints `i/2` and `-i/2` the hat homology has dimension two: the bigon is
excluded as soon as one basepoint lies in it. -/
theorem finrank_hatFloerHomology_bigon_two :
    Module.finrank (ZMod 2) (hatFloerHomology.model (fun p : Fin 1 → ℂ => p)
      (fun _ => {z : ℂ | z.im = 0}) (fun _ => {z : ℂ | ‖z‖ = 1 ∧ z ≠ -I})
      ![I / 2, -I / 2] PlaneModel.standardStructure) = 2 :=
  finrank_hatFloerHomology_bigon_of_inside _ _ (i := 0)
    (by rw [Matrix.cons_val_zero, norm_div, norm_I]; norm_num) (by simp)

end Bigon

end HatComplexSanity
end HeegaardFloer

namespace HeegaardFloer
namespace HatComplexSanity

open scoped Manifold ContDiff

/-! ### The symmetric square of the plane: one generator

In `ℂ²`, the symmetric square of the plane by the sum and the product of a pair, take the lines
`Im w = 0` and `Im w = 2` as the first family of curves and the line `Re w = 2` and the open
right half of the unit circle as the second.  The half circle meets the first line at `1` only
and does not meet the second, so the two tori meet in the single unordered pair `{1, 2 + 2i}`.
Every Whitney disk from this point to itself has Maslov index zero: the determinant of the images
of two tangent vectors under the derivative of the quotient map and the sum of two corner angles
enter this index.  So no disk is counted and the hat homology has dimension one, wherever the
basepoints lie and whatever the path of almost complex structures.
-/

section SymmetricSquare

open LinkComplexSanity Complex

open VietaModel (vieta)

variable {k : ℕ} (w : Fin k → ℂ)
  (J : ℝ → ∀ x : Fin 2 → ℂ, TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x)

/-- The line `Re w = 2` of the plane and the open right half of the unit circle. -/
abbrev lineAndHalfCircle : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.re = 2}, {w : ℂ | ‖w‖ = 1 ∧ 0 < w.re}]

/-- Each of these two curves is a part of the curve of the same index among the line `Re w = 2`
and the unit circle without the point `-i`. -/
theorem lineAndHalfCircle_subset (j : Fin 2) : lineAndHalfCircle j ⊆ lineAndCircle j := by
  fin_cases j
  · exact subset_rfl
  · rintro z ⟨hz, hre⟩
    refine ⟨hz, fun h => ?_⟩
    rw [h] at hre
    simp at hre

/-- The two tori meet in exactly one point of the symmetric square: the unordered pair
`{1, 2 + 2i}`. -/
theorem torus_twoLines_inter_torus_lineAndHalfCircle :
    torus.model vieta twoLines ∩ torus.model vieta lineAndHalfCircle = {vieta ![1, 2 + 2 * I]} := by
  have hsub : torus.model vieta lineAndHalfCircle ⊆ torus.model vieta lineAndCircle :=
    Set.image_mono fun p hp j => lineAndHalfCircle_subset j (hp j)
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hxa, hxb⟩
    have hx : x ∈ torus.model vieta twoLines ∩ torus.model vieta lineAndCircle := ⟨hxa, hsub hxb⟩
    rw [torus_twoLines_inter_torus_lineAndCircle] at hx
    rcases hx with rfl | hx
    · rfl
    · exfalso
      obtain ⟨p, hp, hpx⟩ := hxb
      rw [Set.mem_singleton_iff.1 hx] at hpx
      have h0 : (p 0).re = 2 := hp 0
      have h1 : 0 < (p 1).re := (hp 1).2
      rcases VietaModel.eq_or_eq_of_vieta_eq hpx with ⟨e0, -⟩ | ⟨-, e1⟩
      · rw [e0] at h0
        norm_num at h0
      · rw [e1] at h1
        norm_num at h1
  · rintro x rfl
    have hx : vieta ![1, 2 + 2 * I] ∈
        torus.model vieta twoLines ∩ torus.model vieta lineAndCircle := by
      rw [torus_twoLines_inter_torus_lineAndCircle]
      exact Set.mem_insert _ _
    refine ⟨hx.1, ![2 + 2 * I, 1], fun j => ?_, VietaModel.vieta_swap _ _⟩
    fin_cases j
    · simp
    · simp

/-- A class of Whitney disks between points of the two tori has no Maslov index other than zero.
Its disks are Whitney disks from `{1, 2 + 2i}` to itself for the tori of the two lines and of
the line and the punctured circle, with the same boundary angles and corner angles, and there
every disk from this point to itself has Maslov index zero. -/
theorem eq_zero_of_hasClassMaslovIndex_halfCircle {x y : Fin 2 → ℂ}
    (hx : x ∈ torus.model vieta twoLines ∩ torus.model vieta lineAndHalfCircle)
    (hy : y ∈ torus.model vieta twoLines ∩ torus.model vieta lineAndHalfCircle)
    (φ : WhitneyClass (torus.model vieta twoLines) (torus.model vieta lineAndHalfCircle) x y)
    {μ : ℤ}
    (h : HasClassMaslovIndex vieta twoLines lineAndHalfCircle φ μ) : μ = 0 := by
  rw [torus_twoLines_inter_torus_lineAndHalfCircle, Set.mem_singleton_iff] at hx hy
  subst hx hy
  obtain ⟨U, hU, -, hμ⟩ := h
  have hsub : torus.model vieta lineAndHalfCircle ⊆ torus.model vieta lineAndCircle :=
    Set.image_mono fun p hp j => lineAndHalfCircle_subset j (hp j)
  have hU' : IsWhitneyDisk (torus.model vieta twoLines) (torus.model vieta lineAndCircle)
      (vieta ![1, 2 + 2 * I]) (vieta ![1, 2 + 2 * I]) U :=
    ⟨hU.1, hU.2.1, hU.2.2.1, fun z hz hre => hsub (hU.2.2.2 z hz hre)⟩
  refine (VietaModel.hasMaslovIndex_iff_zero_of_isWhitneyDisk (Or.inl rfl) hU').1 ?_
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hcx, hcy, hμ⟩ := hμ
  have hcorner : ∀ {x : Fin 2 → ℂ} {Θ : ℝ},
      IsCornerAngle vieta twoLines lineAndHalfCircle x Θ →
        IsCornerAngle vieta twoLines lineAndCircle x Θ := by
    rintro x Θ ⟨p, ta, tb, hq, hk, hΘ⟩
    exact ⟨p, ta, tb, hq, fun j => ⟨(hk j).1, (hk j).2.1, (hk j).2.2.1,
      MaslovUnique.isTangentVector_of_subset (Set.iUnion_mono lineAndHalfCircle_subset)
        (hk j).2.2.2.1, (hk j).2.2.2.2⟩, hΘ⟩
  refine ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, ?_, hcorner hcx, hcorner hcy, hμ⟩
  obtain ⟨hc, P, τ, D, hP⟩ := hβ
  exact ⟨hc, P, τ, D, fun t ht => ⟨(hP t ht).1, fun j =>
    ⟨lineAndHalfCircle_subset j ((hP t ht).2.1 j).1,
      MaslovUnique.isTangentVector_of_subset (lineAndHalfCircle_subset j) ((hP t ht).2.1 j).2⟩,
    (hP t ht).2.2⟩⟩

/-- In the symmetric square of the plane, for the two lines against the line and the half
circle, there is one generator and no class of Whitney disks of Maslov index one; so the hat
homology is the field with two elements, wherever the basepoints lie and whatever the path of
almost complex structures. -/
theorem hatFloerHomology_halfCircle :
    Nonempty (hatFloerHomology.model vieta twoLines lineAndHalfCircle w J ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨e⟩ := hatFloerHomology_of_forall_not_hasClassMaslovIndex vieta twoLines
    lineAndHalfCircle w J fun x y φ hφ =>
      one_ne_zero (eq_zero_of_hasClassMaslovIndex_halfCircle x.2 y.2 φ hφ)
  have hU : Unique ↥(torus.model vieta twoLines ∩ torus.model vieta lineAndHalfCircle) := by
    rw [torus_twoLines_inter_torus_lineAndHalfCircle]
    exact Set.uniqueSingleton _
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default)⟩

/-- Its dimension is one. -/
theorem finrank_hatFloerHomology_halfCircle :
    Module.finrank (ZMod 2) (hatFloerHomology.model vieta twoLines lineAndHalfCircle w J) = 1 := by
  obtain ⟨e⟩ := hatFloerHomology_halfCircle w J
  rw [e.finrank_eq, Module.finrank_self]

end SymmetricSquare

/-! ### The symmetric product itself: the diagram of genus zero of the three-sphere -/

section GenusZeroDiagram

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {k : ℕ} (a b : Fin 0 → Set S) (w : Fin k → S)
  (J : ℝ → ∀ x : SymmetricProductSpace S 0,
    TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)

/-- The hat Heegaard Floer homology of the three-sphere, from its diagram of genus zero on any
Riemann surface, is the field with two elements: the zero-fold symmetric product of the surface
is a point, which is the only generator, and its only class of Whitney disks has Maslov index
zero, so no disk is counted, whatever the basepoints and the path of almost complex
structures. -/
theorem hatFloerHomology_genus_zero :
    Nonempty (hatFloerHomology a b w J ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨e⟩ := hatFloerHomology_of_forall_not_hasClassMaslovIndex
    (SymmetricProductSpace.mk : (Fin 0 → S) → SymmetricProductSpace S 0) a b w J
    fun x y φ hφ => absurd ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp hφ) one_ne_zero
  obtain ⟨hU⟩ := PointModel.nonempty_unique_generator
    (SymmetricProductSpace.mk : (Fin 0 → S) → SymmetricProductSpace S 0) a b
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default)⟩

/-- The hat Heegaard Floer homology of the diagram of genus zero on the complex line with the
basepoint `0`, for the zero family of endomorphisms, is the field with two elements. -/
theorem hatFloerHomology_genus_zero_complex :
    Nonempty (hatFloerHomology (S := ℂ) (fun i => i.elim0) (fun i => i.elim0)
      (fun _ : Fin 1 => (0 : ℂ)) (fun _ _ => 0) ≃ₗ[ZMod 2] ZMod 2) :=
  hatFloerHomology_genus_zero _ _ _ _

/-- The hat Heegaard Floer homology of a diagram of genus zero has dimension one. -/
theorem finrank_hatFloerHomology_genus_zero :
    Module.finrank (ZMod 2) (hatFloerHomology a b w J) = 1 := by
  obtain ⟨e⟩ := hatFloerHomology_genus_zero a b w J
  rw [e.finrank_eq, Module.finrank_self]

/-- On the symmetric product itself the two models agree for a diagram of genus zero: the
homology of the complex that counts holomorphic disks is isomorphic to the homology of the
combinatorial complex of the code of the diagram, the code without crossings. -/
theorem hatFloerHomology_genus_zero_equiv_hatHomology :
    Nonempty (hatFloerHomology a b w J ≃ₗ[ZMod 2]
      hatHomology (fun d : Fin 0 × ZMod 4 => d) (fun q : Fin 0 × Bool => q.1) ∅) := by
  obtain ⟨e⟩ := hatFloerHomology_genus_zero a b w J
  have := finite_hatHomology (fun d : Fin 0 × ZMod 4 => d) (fun q : Fin 0 × Bool => q.1) ∅
  obtain ⟨f⟩ : Nonempty (ZMod 2 ≃ₗ[ZMod 2]
      hatHomology (fun d : Fin 0 × ZMod 4 => d) (fun q : Fin 0 × Bool => q.1) ∅) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (by rw [finrank_hatHomology_empty, Module.finrank_self])
  exact ⟨e.trans f⟩

end GenusZeroDiagram

/-! ### The first symmetric product of the plane itself: the bigon is counted -/

section SymmetricProductOfPlane

open LinkComplexSanity Complex ModuliTransport ComplexTransport

variable {k : ℕ} (w : Fin k → ℂ)

/-- The hat homology of two families of curves in the plane, taken in the first symmetric
product of the plane itself with its complex structure, is the hat homology in the model `ℂ^1`
with the standard complex structure: the symmetric product is biholomorphic to the model, by
the map that sends a complex number to its class, and a biholomorphism of models matches the
generators, the classes of Whitney disks with their Maslov indices and multiplicities, and the
holomorphic disks. -/
theorem hatFloerHomology_plane_equiv (a b : Fin 1 → Set ℂ) :
    Nonempty (hatFloerHomology.model q₁ a b w PlaneModel.standardStructure ≃ₗ[ZMod 2]
      hatFloerHomology a b w (complexStructurePath (SymmetricProductSpace ℂ 1))) :=
  nonempty_hatFloerHomology_model_equiv (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) a b (intertwines_smul_I _) w

/-- In the first symmetric product of the plane, for the real axis, the unit circle without
`-i` and the complex structure, the bigon is counted when no basepoint lies in it: the
differential sends the class of `-1` to the class of `1`, and the hat homology vanishes. -/
theorem subsingleton_hatFloerHomology_plane_of_off
    (hw : ∀ i, ‖w i‖ < 1 ∧ (w i).im < 0 ∨ 1 < ‖w i‖ ∧ (w i).im ≠ 0) :
    Subsingleton (hatFloerHomology realAxis puncturedCircle w
      (complexStructurePath (SymmetricProductSpace ℂ 1))) := by
  have := subsingleton_hatFloerHomology_bigon_of_off w hw
  exact (hatFloerHomology_plane_equiv w realAxis puncturedCircle).some.symm.toEquiv.subsingleton

/-- In the first symmetric product of the plane, with a basepoint in the bigon no disk is
counted and the hat homology has dimension two, the number of generators. -/
theorem finrank_hatFloerHomology_plane_of_inside {i : Fin k} (hn : ‖w i‖ < 1)
    (him : 0 < (w i).im) :
    Module.finrank (ZMod 2) (hatFloerHomology realAxis puncturedCircle w
      (complexStructurePath (SymmetricProductSpace ℂ 1))) = 2 := by
  rw [← (hatFloerHomology_plane_equiv w realAxis puncturedCircle).some.finrank_eq]
  exact finrank_hatFloerHomology_bigon_of_inside w _ hn him

/-- Without basepoints the hat homology of the real axis and the unit circle without `-i`, in
the first symmetric product of the plane, vanishes: the two generators cancel. -/
theorem subsingleton_hatFloerHomology_plane_empty :
    Subsingleton (hatFloerHomology (fun _ : Fin 1 => {z : ℂ | z.im = 0})
      (fun _ => {z : ℂ | ‖z‖ = 1 ∧ z ≠ -I}) (fun i : Fin 0 => i.elim0)
      (complexStructurePath (SymmetricProductSpace ℂ 1))) :=
  subsingleton_hatFloerHomology_plane_of_off _ fun i => i.elim0

/-- With the basepoint `-i/2`, below the axis, the bigon is counted and the hat homology in the
first symmetric product of the plane vanishes. -/
theorem subsingleton_hatFloerHomology_plane_below :
    Subsingleton (hatFloerHomology (fun _ : Fin 1 => {z : ℂ | z.im = 0})
      (fun _ => {z : ℂ | ‖z‖ = 1 ∧ z ≠ -I}) (fun _ : Fin 1 => -I / 2)
      (complexStructurePath (SymmetricProductSpace ℂ 1))) :=
  subsingleton_hatFloerHomology_plane_of_off _ fun _ => Or.inl
    ⟨by rw [norm_div, norm_neg, norm_I]; norm_num, by simp; norm_num⟩

/-- With the basepoint `i/2`, in the bigon, the hat homology in the first symmetric product of
the plane has dimension two. -/
theorem finrank_hatFloerHomology_plane_inside :
    Module.finrank (ZMod 2) (hatFloerHomology (fun _ : Fin 1 => {z : ℂ | z.im = 0})
      (fun _ => {z : ℂ | ‖z‖ = 1 ∧ z ≠ -I}) (fun _ : Fin 1 => I / 2)
      (complexStructurePath (SymmetricProductSpace ℂ 1))) = 2 :=
  finrank_hatFloerHomology_plane_of_inside _ (i := 0)
    (by rw [norm_div, norm_I]; norm_num) (by simp)

/-- With the two basepoints `i/2` and `-i/2` the hat homology in the first symmetric product of
the plane has dimension two: the bigon is excluded as soon as one basepoint lies in it. -/
theorem finrank_hatFloerHomology_plane_two :
    Module.finrank (ZMod 2) (hatFloerHomology (fun _ : Fin 1 => {z : ℂ | z.im = 0})
      (fun _ => {z : ℂ | ‖z‖ = 1 ∧ z ≠ -I}) ![I / 2, -I / 2]
      (complexStructurePath (SymmetricProductSpace ℂ 1))) = 2 :=
  finrank_hatFloerHomology_plane_of_inside _ (i := 0)
    (by rw [Matrix.cons_val_zero, norm_div, norm_I]; norm_num) (by simp)

end SymmetricProductOfPlane

/-! ### The cap: the corner term of the index is needed

The line `Im z = 1 / 2` and the unit circle without `-i` meet at the angles `π / 3` and
`2π / 3`.  The tangent lines turn by `4π / 3` along the boundary of the cap, and only with the
corner term is its index the integer one.  So for the structure of the cap the two generators
cancel. -/

section Cap

open LinkComplexSanity Complex PlaneModel

/-- Value: without basepoints the hat homology of the line `Im z = 1 / 2` and the unit circle
without `-i`, for the structure of the cap, vanishes: the disk of the cap is counted. -/
theorem subsingleton_hatFloerHomology_cap :
    Subsingleton (hatFloerHomology.model (fun p : Fin 1 → ℂ => p)
      (fun _ => {z : ℂ | z.im = 1 / 2}) (fun _ => {z : ℂ | ‖z‖ = 1 ∧ z ≠ -I})
      (fun i : Fin 0 => i.elim0) PlaneModel.capStructure) := by
  let g : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) ≃
      ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) := capGeneratorEquiv
  have key : ∀ v, hatFloerDifferential q₁ chordLine puncturedCircle (fun i : Fin 0 => i.elim0)
      (fun i : Fin 0 => i.elim0) PlaneModel.capStructure
        (Finsupp.domLCongr (R := ZMod 2) g v) =
      Finsupp.domLCongr (R := ZMod 2) g (hatFloerDifferential q₁ realAxis puncturedCircle
        (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) PlaneModel.standardStructure v) :=
    fun v => ComplexTransport.hatFloerDifferential_domLCongr_of_matchesDisks matchesDisks_cap
      (fun i => i.elim0) (fun i => i.elim0) v
  obtain ⟨e⟩ : Nonempty (differentialHomology (hatFloerDifferential q₁ realAxis puncturedCircle
      (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) PlaneModel.standardStructure)
        ≃ₗ[ZMod 2] differentialHomology (hatFloerDifferential q₁ chordLine puncturedCircle
      (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) PlaneModel.capStructure)) := by
    refine ComplexTransport.nonempty_differentialHomology_equiv
      (Finsupp.domLCongr (R := ZMod 2) g) fun v => ?_
    exact key v
  have hb : Subsingleton (differentialHomology (hatFloerDifferential q₁ realAxis puncturedCircle
      (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) PlaneModel.standardStructure)) :=
    (congrArg (fun M : ModuleCat (ZMod 2) => Subsingleton M)
      (hatFloerHomology_eq_differentialHomology q₁ realAxis puncturedCircle
        (fun i : Fin 0 => i.elim0) PlaneModel.standardStructure)).mp
      subsingleton_hatFloerHomology_bigon_empty
  exact (congrArg (fun M : ModuleCat (ZMod 2) => Subsingleton M)
    (hatFloerHomology_eq_differentialHomology q₁ chordLine puncturedCircle
      (fun i : Fin 0 => i.elim0) PlaneModel.capStructure)).mpr e.symm.toEquiv.subsingleton

end Cap

/-! ### A bigon with unequal corners: the corner angles enter the count

The shear `x + i y ↦ x + i (y + x² / 2)` of the plane carries the real axis to the parabola
`y = x² / 2` and the unit circle to a closed curve that meets the parabola at `-1 + i/2` and
`1 + i/2`, at the angles `3π / 4` and `π / 4`.  Along the boundary of a disk from the first point
to the second the tangent line of the parabola turns by `π` and that of the other curve by `2π`;
the corner term `2 (Θ_y - Θ_x)` of the Maslov index takes `π` back, and the index is one.  The
shear carries the complex structure of the plane to an almost complex structure for which the
sheared half disc is, up to translation, the one holomorphic disk in these classes.  So the
differential sends the first generator to the second and the hat homology vanishes.  Were the
corner term left out, `2π μ = 3π` would have no integer solution, no class would have Maslov
index one and the hat homology would have dimension two; with the opposite sign the index would
be two, with the same result.
-/

section ShearedBigon

open LinkComplexSanity Complex ModuliTransport

/-- The parabola `y = x² / 2`, as a family of one curve in the plane. -/
abbrev parabola : Fin 1 → Set ℂ := fun _ => {z : ℂ | z.im = z.re ^ 2 / 2}

/-- The image of the unit circle without the point `-i` under the shear
`x + i y ↦ x + i (y + x² / 2)`, as a family of one curve in the plane. -/
abbrev shearedCircle : Fin 1 → Set ℂ :=
  fun _ => {z : ℂ | z.re ^ 2 + (z.im - z.re ^ 2 / 2) ^ 2 = 1 ∧ z ≠ -I}

/-- The parabola and the sheared circle, as tori in the first symmetric product of the plane,
meet in the points `-1 + i/2` and `1 + i/2`: there are two generators. -/
theorem torus_parabola_inter_torus_shearedCircle :
    torus.model q₁ parabola ∩ torus.model q₁ shearedCircle =
      {fun _ => -1 + I / 2, fun _ => 1 + I / 2} := by
  ext p
  have hfun : ∀ c : ℂ, p = (fun _ => c) ↔ p 0 = c := fun c =>
    ⟨fun h => by rw [h], fun h => funext fun k => by rw [Subsingleton.elim k 0, h]⟩
  rw [PlaneModel.torus_eq, PlaneModel.torus_eq]
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hfun]
  exact ShearedBigon.mem_parabola_inter_shearedCircle_iff (p 0)

/-- At the point `-1 + i/2` the parabola and the sheared circle meet at the angle `3π / 4`. -/
theorem isCornerAngle_sheared_left_iff {Θ : ℝ} :
    IsCornerAngle q₁ parabola shearedCircle (fun _ => -1 + I / 2) Θ ↔ Θ = 3 * Real.pi / 4 :=
  ShearedBigon.isCornerAngle_cornerLeft_iff

/-- At the point `1 + i/2` the parabola and the sheared circle meet at the angle `π / 4`. -/
theorem isCornerAngle_sheared_right_iff {Θ : ℝ} :
    IsCornerAngle q₁ parabola shearedCircle (fun _ => 1 + I / 2) Θ ↔ Θ = Real.pi / 4 :=
  ShearedBigon.isCornerAngle_cornerRight_iff

/-- Every class of Whitney disks from `-1 + i/2` to `1 + i/2` between the parabola and the
sheared circle has Maslov index one, and no other Maslov index.  The two boundary arcs turn by
`3π` in all, and the two corners, of angles `3π / 4` and `π / 4`, contribute
`2 (π / 4 - 3π / 4) = -π`: the corner term is what makes the index an integer. -/
theorem hasClassMaslovIndex_sheared_iff
    (φ : WhitneyClass (torus.model q₁ parabola) (torus.model q₁ shearedCircle)
      (fun _ => -1 + I / 2) (fun _ => 1 + I / 2)) (μ : ℤ) :
    HasClassMaslovIndex q₁ parabola shearedCircle φ μ ↔ μ = 1 := by
  rw [ShearedBigon.hasClassMaslovIndex_sheared_iff]
  simp only [add_re, neg_re, one_re, div_ofNat_re, I_re, zero_div, add_zero]
  constructor
  · intro h
    have h1 : (μ : ℝ) = 1 := by linarith
    exact_mod_cast h1
  · rintro rfl
    norm_num

/-- Every class of Whitney disks back from `1 + i/2` to `-1 + i/2` has Maslov index minus one,
and no other Maslov index. -/
theorem hasClassMaslovIndex_sheared_reversed_iff
    (φ : WhitneyClass (torus.model q₁ parabola) (torus.model q₁ shearedCircle)
      (fun _ => 1 + I / 2) (fun _ => -1 + I / 2)) (μ : ℤ) :
    HasClassMaslovIndex q₁ parabola shearedCircle φ μ ↔ μ = -1 := by
  rw [ShearedBigon.hasClassMaslovIndex_sheared_iff]
  simp only [add_re, neg_re, one_re, div_ofNat_re, I_re, zero_div, add_zero]
  constructor
  · intro h
    have h1 : (μ : ℝ) = -1 := by linarith
    exact_mod_cast h1
  · rintro rfl
    norm_num

/-- The almost complex structure of the plane to which the shear
`x + i y ↦ x + i (y + x² / 2)` carries multiplication by `i`, as a path that is constant in
time: at the point `x`, with `a = Re x`, it sends `v` to
`Re v (a + (1 + a²) i) - Im v (1 + a i)`. -/
noncomputable abbrev shearedStructure : ℝ → (Fin 1 → ℂ) → ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) :=
  fun _ x => ContinuousLinearMap.pi fun _ =>
    (reCLM.smulRight (((x 0).re : ℂ) + ((1 + (x 0).re ^ 2 : ℝ) : ℂ) * I) -
      imCLM.smulRight (1 + ((x 0).re : ℂ) * I)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0)

/-- The sheared structure is the derivative of the shear, after multiplication by `i`, after
the derivative of the inverse of the shear. -/
theorem shearedStructure_eq : shearedStructure = ShearedBigon.shearedStructure := by
  funext s x
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  rw [ShearedBigon.shearedStructure_apply_eq]
  apply Complex.ext <;> simp <;> ring

/-- The sheared structure is a smooth path of almost complex structures. -/
theorem isAlmostComplexPath_shearedStructure :
    IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) (X := Fin 1 → ℂ) shearedStructure := by
  rw [shearedStructure_eq]
  exact (isAlmostComplexPath_iff ShearedBigon.intertwines_shearDiffeo).2
    PlaneModel.isAlmostComplexPath_standardStructure

/-- At the point `1` the sheared structure is not multiplication by `i`: it sends `1` to
`1 + 2i`. -/
theorem shearedStructure_one :
    shearedStructure 0 (fun _ => 1) (fun _ => 1) 0 = 1 + 2 * I := by
  apply Complex.ext <;> simp
  norm_num

/-- The bigon with unequal corners is counted.  For the parabola, the sheared circle and the
sheared almost complex structure, without basepoints, the differential sends `-1 + i/2` to
`1 + i/2` and the hat homology vanishes: the classes from the first point to the second have
Maslov index one, through the corner term, and contain one holomorphic disk up to
translation. -/
theorem subsingleton_hatFloerHomology_sheared :
    Subsingleton (hatFloerHomology.model (fun p : Fin 1 → ℂ => p)
      (fun _ => {z : ℂ | z.im = z.re ^ 2 / 2})
      (fun _ => {z : ℂ | z.re ^ 2 + (z.im - z.re ^ 2 / 2) ^ 2 = 1 ∧ z ≠ -I})
      (fun i : Fin 0 => i.elim0) shearedStructure) := by
  rw [shearedStructure_eq]
  have := subsingleton_hatFloerHomology_bigon_empty
  exact ShearedBigon.nonempty_hatFloerHomology_sheared_equiv.some.symm.toEquiv.subsingleton

/-- The two corners of the counted bigon have the angles `3π / 4` and `π / 4`: the hat homology
of the parabola and the sheared circle vanishes, and the corner term of the Maslov index of the
classes between the two corners is not zero. -/
theorem isCornerAngle_sheared_and_subsingleton_hatFloerHomology :
    (∀ Θ : ℝ, IsCornerAngle q₁ parabola shearedCircle (fun _ => -1 + I / 2) Θ ↔
        Θ = 3 * Real.pi / 4) ∧
      (∀ Θ : ℝ, IsCornerAngle q₁ parabola shearedCircle (fun _ => 1 + I / 2) Θ ↔
        Θ = Real.pi / 4) ∧
      Subsingleton (hatFloerHomology.model q₁ parabola shearedCircle (fun i : Fin 0 => i.elim0)
        shearedStructure) :=
  ⟨fun _ => isCornerAngle_sheared_left_iff, fun _ => isCornerAngle_sheared_right_iff,
    subsingleton_hatFloerHomology_sheared⟩

end ShearedBigon

/-! ### A closed surface: the Heegaard diagram of genus one of the three-sphere

The torus of two angles is a closed Riemann surface of genus one.  Its meridian `u ↦ (u, -1)` and
its longitude `u ↦ (-1, u)` cross once, at a right angle; embedded in the unit sphere of `ℝ⁴` as
the Clifford torus, they are the two circles of the Heegaard diagram of genus one of the
three-sphere, with a complex structure on its Heegaard surface.  In the first symmetric product
of the torus there is one generator, and every class of Whitney disks has Maslov index zero: in
the coordinate `x + i y` of the two angles the tangent lines of the two circles do not turn,
and the two corners cancel.  So no disk is counted, and the hat homology is the field with two
elements, for every family of basepoints and every path of almost complex structures: the hat
Heegaard Floer homology of the three-sphere.
-/

section Torus

/-- The meridian of the torus of two angles, the closed curve `u ↦ (u, -1)`, as a family of one
curve. -/
noncomputable abbrev meridian : Fin 1 → Circle → AngleTorus :=
  fun _ u => AngleTorus.mk u (Circle.exp Real.pi)

/-- The longitude of the torus of two angles, the closed curve `u ↦ (-1, u)`, as a family of
one curve. -/
noncomputable abbrev longitude : Fin 1 → Circle → AngleTorus :=
  fun _ u => AngleTorus.mk (Circle.exp Real.pi) u

/-- The meridian is the circle of the points whose second angle is `π`, and the longitude the
circle of the points whose first angle is `π`. -/
theorem range_meridian_and_range_longitude :
    (Set.range ∘ meridian = fun _ => {p : AngleTorus | p.2 = Circle.exp Real.pi}) ∧
      Set.range ∘ longitude = fun _ => {p : AngleTorus | p.1 = Circle.exp Real.pi} := by
  refine ⟨funext fun _ => Set.ext fun p => ⟨?_, fun h => ⟨p.1, Prod.ext rfl h.symm⟩⟩,
    funext fun _ => Set.ext fun p => ⟨?_, fun h => ⟨p.2, Prod.ext h.symm rfl⟩⟩⟩
  · rintro ⟨u, rfl⟩
    rfl
  · rintro ⟨u, rfl⟩
    rfl

/-- On the torus, a closed surface, the tori of the meridian and of the longitude meet at one
point of the first symmetric product, the crossing point `(-1, -1)` of the two circles: the
diagram of genus one of the three-sphere has one generator. -/
theorem torus_meridian_inter_torus_longitude :
    torus (Set.range ∘ meridian) ∩ torus (Set.range ∘ longitude) =
      {SymmetricProductSpace.mk fun _ : Fin 1 =>
        AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi)} := by
  rw [range_meridian_and_range_longitude.1, range_meridian_and_range_longitude.2]
  exact TorusModel.torus_inter_torus

/-- On the torus, every class of Whitney disks between the tori of the meridian and of the
longitude, in the first symmetric product, has Maslov index zero and no other Maslov index. -/
theorem isMaslovIndex_torus_iff {x y : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (Set.range ∘ meridian) ∩ torus (Set.range ∘ longitude))
    (hy : y ∈ torus (Set.range ∘ meridian) ∩ torus (Set.range ∘ longitude))
    (φ : WhitneyClass (torus (Set.range ∘ meridian)) (torus (Set.range ∘ longitude)) x y)
    (μ : ℤ) : IsMaslovIndex (Set.range ∘ meridian) (Set.range ∘ longitude) φ μ ↔ μ = 0 := by
  obtain ⟨h1, h2⟩ := range_meridian_and_range_longitude
  revert hx hy φ
  rw [h1, h2]
  intro hx hy φ
  exact TorusModel.isMaslovIndex_iff hx hy φ μ

variable {k : ℕ} (w : Fin k → AngleTorus)
  (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)

/-- Value, on a closed surface: the hat Heegaard Floer homology of the three-sphere, from its
Heegaard diagram of genus one.  For the meridian and the longitude of the torus of two angles,
in the first symmetric product of the torus, the hat homology is the field with two elements,
for every family of basepoints and every path of almost complex structures: there is one
generator, and no class of Whitney disks has Maslov index one. -/
theorem hatFloerHomology_torus :
    Nonempty (hatFloerHomology (Set.range ∘ meridian) (Set.range ∘ longitude) w J
      ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨e⟩ := hatFloerHomology_of_forall_not_hasClassMaslovIndex SymmetricProductSpace.mk
    (Set.range ∘ meridian) (Set.range ∘ longitude) w J
    fun x y φ hφ => one_ne_zero ((isMaslovIndex_torus_iff x.2 y.2 φ 1).1 hφ)
  have hU : Nonempty (Unique ↥(torus.model
      (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1)
      (Set.range ∘ meridian) ∩ torus.model SymmetricProductSpace.mk (Set.range ∘ longitude))) := by
    change Nonempty (Unique ↥(torus (Set.range ∘ meridian) ∩ torus (Set.range ∘ longitude)))
    rw [torus_meridian_inter_torus_longitude]
    exact ⟨Set.uniqueSingleton _⟩
  obtain ⟨hU⟩ := hU
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default)⟩

/-- The hat homology of the diagram of genus one of the three-sphere has dimension one. -/
theorem finrank_hatFloerHomology_torus :
    Module.finrank (ZMod 2)
      (hatFloerHomology (Set.range ∘ meridian) (Set.range ∘ longitude) w J) = 1 := by
  rw [(hatFloerHomology_torus w J).some.finrank_eq, Module.finrank_self]

/-- The source's kind: a pointed Heegaard diagram of a closed three-manifold with a complex
structure on its Heegaard surface.  The unit sphere of `ℝ⁴`, with its standard orientation, has
a pointed Heegaard diagram of genus one with one basepoint for which the torus of two angles,
with its meridian and its longitude, is a complex structure on the Heegaard surface; and the
hat homology of these curves is the field with two elements, whatever the basepoint on the
torus and the path of almost complex structures on its first symmetric product. -/
theorem exists_isComplexHeegaardDiagram_and_hatFloerHomology_torus :
    ∃ (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 H₁ H₂ α β ![w] ι ∧
      (∀ i u, ι (meridian i u) = α i u ∧ ι (longitude i u) = β i u) ∧
      ∀ (w' : Fin 1 → AngleTorus)
        (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
          TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x),
        Nonempty (hatFloerHomology (Set.range ∘ meridian) (Set.range ∘ longitude) w' J
          ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨ι, α, β, w, hι, hα, hβ, -, h⟩ := exists_isComplexHeegaardDiagram_clifford
  exact ⟨_, _, α, β, w, ι, h, fun i u => clifford_curves hι hα hβ i u,
    fun w' J => hatFloerHomology_torus w' J⟩

end Torus

/-! ### Pointed Heegaard diagrams: index and multiplicities are those of the class

In the symmetric product of the surface of a pointed Heegaard diagram with a complex structure
every class of Whitney disks has exactly one Maslov index, and at a basepoint, which lies off
the curves, at most one multiplicity: a homotopy of Whitney disks changes neither.  So there the
complex counts, as in the source, the classes `φ` with `μ(φ) = 1` and `n_w(φ) = 0`, read from any
representative.  A class with a holomorphic disk has no negative multiplicity at a point off the
curves, if the structures are the complex structure near the divisor of the point. -/

section Diagrams

open Set

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M} {ι : S → M}
  {a b : Fin (g + k - 1) → Circle → S}

/-- On a Heegaard diagram with a complex structure every class of Whitney disks has exactly one
Maslov index. -/
theorem existsUnique_isMaslovIndex_of_diagram
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    {x y : SymmetricProductSpace S (g + k - 1)}
    (φ : WhitneyClass (torus fun i => range (a i)) (torus fun i => range (b i)) x y) :
    ∃! μ, IsMaslovIndex (fun i => range (a i)) (fun i => range (b i)) φ μ := by
  obtain ⟨ha, hb, hcross⟩ := DiagramClasses.isCurveFamily_and_crosses h hab
  exact DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hcross φ

omit [Nonempty S] [FiniteDimensional ℝ E] in
/-- On a Heegaard diagram with a complex structure a class of Whitney disks has at most one
multiplicity at a basepoint. -/
theorem hasClassMultiplicity_unique_of_diagram
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) {w' : Fin k → S}
    (hw : ∀ i, ι (w' i) = w i) {x y : SymmetricProductSpace S (g + k - 1)}
    {φ : WhitneyClass (torus fun i => range (a i)) (torus fun i => range (b i)) x y} (i : Fin k)
    {n n' : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (fun i => range (a i))
      (fun i => range (b i)) (w' i) φ n)
    (hn' : HasClassMultiplicity SymmetricProductSpace.mk (fun i => range (a i))
      (fun i => range (b i)) (w' i) φ n') : n = n' :=
  DiagramClasses.hasClassMultiplicity_unique
    (fun j => (DiagramClasses.basepoint_notMem h hab hw i j).1)
    (fun j => (DiagramClasses.basepoint_notMem h hab hw i j).2) hn hn'

/-- The source's notion is given back on its diagrams: for a pointed Heegaard diagram with a
complex structure the hat homology is the homology of the map that counts, for every path `J`,
the disks in the classes that have Maslov index one and multiplicity zero at every basepoint,
both read from some representative, with no clause about the other representatives. -/
theorem hatFloerHomology_eq_of_diagram
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) {w' : Fin k → S}
    (hw : ∀ i, ι (w' i) = w i)
    (J : ℝ → ∀ x : SymmetricProductSpace S (g + k - 1),
      TangentSpace 𝓘(ℝ, Fin (g + k - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (g + k - 1) → ℂ) x) :
    hatFloerHomology (fun i => range (a i)) (fun i => range (b i)) w' J =
      differentialHomology (Finsupp.linearCombination (ZMod 2)
        fun x : ↥(torus (fun i => range (a i)) ∩ torus (fun i => range (b i))) =>
          ∑ᶠ y : ↥(torus (fun i => range (a i)) ∩ torus (fun i => range (b i))), Finsupp.single y
            (diskCount SymmetricProductSpace.mk (fun i => range (a i)) (fun i => range (b i)) J
              (x : SymmetricProductSpace S (g + k - 1)) (y : SymmetricProductSpace S (g + k - 1))
              fun φ => ∀ i, HasClassMultiplicity SymmetricProductSpace.mk (fun i => range (a i))
                (fun i => range (b i)) (w' i) φ 0)) := by
  unfold hatFloerHomology hatFloerHomology.model diskCount
  congr 2
  funext x
  congr 1
  funext y
  congr 1
  refine finsum_congr fun φ => ?_
  congr 1
  refine propext (and_congr_right fun h1 => ⟨fun hφ i => (hφ.2 _ ⟨i, rfl⟩ 0).2 rfl, fun hφ => ?_⟩)
  refine ⟨fun μ hμ => (existsUnique_isMaslovIndex_of_diagram h hab φ).unique hμ h1, ?_⟩
  rintro p ⟨i, rfl⟩ n
  exact ⟨fun hn => hasClassMultiplicity_unique_of_diagram h hab hw i hn (hφ i), fun hn => hn ▸ hφ i⟩

/-- Positivity, as in Proposition 2.4 of the source: if the structures `J_s` are the complex
structure on an open set that contains the divisor of the point `p` off the curves, then a class
with a holomorphic disk has no negative multiplicity at `p`, from whichever representative this
multiplicity is read. -/
theorem nonneg_of_holomorphic_representative {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T]
    [RiemannSurface T] [Nonempty T] {d : ℕ} {A B : Fin d → Set T} {p : T}
    (hpA : ∀ i, p ∉ A i) (hpB : ∀ i, p ∉ B i)
    {J : ℝ → ∀ x : SymmetricProductSpace T d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {V : Set (SymmetricProductSpace T d)} (hV : IsOpen V)
    (hpV : SymmetricProductSpace.mk '' {q | ∃ i, q i = p} ⊆ V)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    {x y : SymmetricProductSpace T d} {φ : WhitneyClass (torus A) (torus B) x y}
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus A) (torus B) x y φ).Nonempty)
    {n : ℤ} (hn : HasClassMultiplicity SymmetricProductSpace.mk A B p φ n) : 0 ≤ n :=
  Positivity.nonneg_of_nonempty_unparametrizedModuli hpA hpB hV hpV hJ hne hn

/-- Positivity for the nearly symmetric paths of the source: a class with a holomorphic disk,
for a path that is nearly symmetric with respect to marked points `B'` off the curves, has no
negative multiplicity at a marked point. -/
theorem nonneg_of_isNearlySymmetricPathFor {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T]
    [RiemannSurface T] [Nonempty T] [IsManifold 𝓘(ℝ, ℂ) ∞ T] {d : ℕ} {A B : Fin d → Set T}
    {B' : Set T}
    {V : Set (SymmetricProductSpace T d)}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun q : T => TangentSpace 𝓘(ℝ, ℂ) q}
    (hdata : IsNearlySymmetric.Data SymmetricProductSpace.mk A B B' V g')
    {J : ℝ → ∀ x : SymmetricProductSpace T d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g' J) {p : T} (hp : p ∈ B')
    {x y : SymmetricProductSpace T d} {φ : WhitneyClass (torus A) (torus B) x y}
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus A) (torus B) x y φ).Nonempty)
    {n : ℤ} (hn : HasClassMultiplicity SymmetricProductSpace.mk A B p φ n) : 0 ≤ n :=
  have hsub : {q : Fin d → T | ∃ i, q i = p} ⊆ {q | ∃ i, q i ∈ B'} := by
    rintro q ⟨i, hi⟩
    exact ⟨i, hi ▸ hp⟩
  nonneg_of_holomorphic_representative
    (fun i hi => disjoint_left.1 hdata.2.1 hp (mem_iUnion.2 ⟨i, Or.inl hi⟩))
    (fun i hi => disjoint_left.1 hdata.2.1 hp (mem_iUnion.2 ⟨i, Or.inr hi⟩)) hdata.2.2.1
    ((image_mono hsub).trans hdata.2.2.2.2.1) hJ.2.1 hne hn

/-- Proposition 2.4 of the source, on the hat homology: for a pointed diagram with a complex
structure and a nearly symmetric path with marked points `B'`, only positive classes enter.  The
homology is the same when the count is restricted to the classes that avoid the basepoints and
have no negative multiplicity at a marked point, `B'` meeting every region. -/
theorem hatFloerHomology_eq_positive_of_diagram [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) {w' : Fin k → S}
    (hw : ∀ i, ι (w' i) = w i) {B' : Set S} {V : Set (SymmetricProductSpace S (g + k - 1))}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun q : S => TangentSpace 𝓘(ℝ, ℂ) q}
    (hdata : IsNearlySymmetric.Data SymmetricProductSpace.mk (fun i => range (a i))
      (fun i => range (b i)) B' V g')
    {J : ℝ → ∀ x : SymmetricProductSpace S (g + k - 1),
      TangentSpace 𝓘(ℝ, Fin (g + k - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (g + k - 1) → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g' J) :
    hatFloerHomology (fun i => range (a i)) (fun i => range (b i)) w' J =
      differentialHomology (Finsupp.linearCombination (ZMod 2)
        fun x : ↥(torus (fun i => range (a i)) ∩ torus (fun i => range (b i))) =>
          ∑ᶠ y : ↥(torus (fun i => range (a i)) ∩ torus (fun i => range (b i))), Finsupp.single y
            (diskCount SymmetricProductSpace.mk (fun i => range (a i)) (fun i => range (b i)) J
              (x : SymmetricProductSpace S (g + k - 1)) (y : SymmetricProductSpace S (g + k - 1))
              fun φ => (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (fun i => range (a i))
                (fun i => range (b i)) (w' i) φ 0) ∧
                ∀ p ∈ B', ∀ n, HasClassMultiplicity SymmetricProductSpace.mk
                  (fun i => range (a i)) (fun i => range (b i)) p φ n → 0 ≤ n)) := by
  rw [hatFloerHomology_eq_of_diagram h hab hw J]
  unfold diskCount
  congr 2
  funext x
  congr 1
  funext y
  congr 1
  refine finsum_congr fun φ => ?_
  by_cases h0 : (unparametrizedModuli 𝓘(ℝ, Fin (g + k - 1) → ℂ) J
      (torus.model SymmetricProductSpace.mk fun i => range (a i))
      (torus.model SymmetricProductSpace.mk fun i => range (b i))
      (x : SymmetricProductSpace S (g + k - 1)) (y : SymmetricProductSpace S (g + k - 1)) φ).ncard
        = 0
  · simp only [h0, Nat.cast_zero, ite_self]
  · congr 1
    exact propext (and_congr_right fun _ => ⟨fun hφ => ⟨hφ, fun p hp n hn =>
      nonneg_of_isNearlySymmetricPathFor hdata hJ hp (Set.nonempty_of_ncard_ne_zero h0) hn⟩,
      And.left⟩)

end Diagrams

/-! ### A differential: the homology of Mathlib -/

/-- When the endomorphism squares to zero, as the differential of the hat complex does for an
admissible diagram and a generic path, its homology is Mathlib's homology of `V → V → V`. -/
theorem differentialHomology_iso_homology {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (δ : V →ₗ[ZMod 2] V) (h : δ ∘ₗ δ = 0) :
    Nonempty (differentialHomology δ ≅
      (CategoryTheory.ShortComplex.moduleCatMk δ δ h).homology) := by
  refine ⟨?_ ≪≫
    (CategoryTheory.ShortComplex.moduleCatHomologyIso
      (CategoryTheory.ShortComplex.moduleCatMk δ δ h)).symm⟩
  refine LinearEquiv.toModuleIso (Submodule.quotEquivOfEq _ _ ?_)
  ext c
  exact ⟨fun ⟨e, he⟩ => ⟨e, Subtype.ext he⟩, fun ⟨e, he⟩ => ⟨e, congrArg Subtype.val he⟩⟩

/-- When the differential squares to zero, the hat homology is Mathlib's homology of the complex
`CF̂ → CF̂ → CF̂`. -/
theorem hatFloerHomology_iso_homology {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} (a b : Fin d → Set S) (w : Fin k → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (h : hatFloerDifferential SymmetricProductSpace.mk a b w w J ∘ₗ
      hatFloerDifferential SymmetricProductSpace.mk a b w w J = 0) :
    Nonempty (hatFloerHomology a b w J ≅
      (CategoryTheory.ShortComplex.moduleCatMk _ _ h).homology) := by
  rw [hatFloerHomology, hatFloerHomology_eq_differentialHomology]
  exact differentialHomology_iso_homology _ h

/-! ### The genus one diagrams of lens spaces -/

section LensSpace

open Set

/-- Value: the hat homology of the lens space `L(p, 1)`.  On the torus, for the circle
`u ↦ (u, 1)` and the circle `u ↦ (u, u ^ p)`, there are `p` generators and no class of Maslov
index one, so the hat homology has dimension `p`, for every path and all basepoints. -/
theorem finrank_hatFloerHomology_lensSpace {p : ℕ} (hp : p ≠ 0) {k : ℕ} (w : Fin k → AngleTorus)
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) :
    Module.finrank (ZMod 2) (hatFloerHomology (fun i => range (TorusSlopes.flat i))
      (fun i => range (TorusSlopes.sloped p i)) w J) = p := by
  obtain ⟨e⟩ := hatFloerHomology_of_forall_not_hasClassMaslovIndex SymmetricProductSpace.mk
    (fun i => range (TorusSlopes.flat i)) (fun i => range (TorusSlopes.sloped p i)) w J
    fun x y φ hφ => one_ne_zero ((TorusSlopes.hasClassMaslovIndex_iff hp φ 1).1 hφ)
  have hc : Nat.card ↥((torus.model SymmetricProductSpace.mk fun i => range (TorusSlopes.flat i)) ∩
      torus.model SymmetricProductSpace.mk fun i => range (TorusSlopes.sloped p i)) = p :=
    TorusSlopes.card_inter hp
  have := Nat.finite_of_card_ne_zero (hc ▸ hp)
  have := Fintype.ofFinite ↥((torus.model SymmetricProductSpace.mk fun i =>
    range (TorusSlopes.flat i)) ∩
      torus.model SymmetricProductSpace.mk fun i => range (TorusSlopes.sloped p i))
  refine e.finrank_eq.trans ?_
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card]
  exact hc

end LensSpace

/-! ### The sphere: two classes are summed modulo two

The real circle and the unit circle bound four bigons on the sphere.  With the basepoints
`i / 2` and `-2 i` in two of them, each of the other two gives one disk from `1` to `-1`, and
`1 + 1 = 0`: the diagram of the three-sphere with two basepoints has hat homology of dimension
two, the homology of the circle, as Theorem 2.1 of the source asks.  With a third basepoint in
one of these two bigons a single disk is left and the homology vanishes. -/

section Sphere

open SphereMaslov LinkComplexSanity ComplexTransport ModuliTransport

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface
  SphereMaslov.powerCharted SphereMaslov.power_isManifold SphereMaslov.power_isManifold_real

/-- The hat homology in the power model of the sphere is that in its first symmetric product. -/
theorem hatFloerHomology_sphere_equiv {k : ℕ} (w : Fin k → OnePoint ℂ) :
    Nonempty (hatFloerHomology.model qS realCircle SphereMaslov.unitCircle w sphereJ
      ≃ₗ[ZMod 2] hatFloerHomology realCircle SphereMaslov.unitCircle w
        (complexStructurePath (SymmetricProductSpace (OnePoint ℂ) 1))) :=
  nonempty_hatFloerHomology_model_equiv (FirstPower.symmDiffeomorph (OnePoint ℂ))
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ (intertwines_smul_I _) w

/-- Value: with one basepoint in each of the bigons `0` and `3` the hat homology of the two
circles in the power model of the sphere has dimension two. -/
theorem finrank_hatFloerHomology_sphere_model {w : Fin 2 → ℂ} (hw₀ : InBigon 0 (w 0))
    (hw₁ : InBigon 3 (w 1)) :
    Module.finrank (ZMod 2) (hatFloerHomology.model qS realCircle SphereMaslov.unitCircle
      (onSphere w) sphereJ) = 2 := by
  obtain ⟨f⟩ := hatFloerHomology_of_differential_eq_zero qS realCircle SphereMaslov.unitCircle
    (onSphere w) sphereJ (hatFloerDifferential_sphere hw₀ hw₁ (Or.inr ⟨hw₀, hw₁⟩))
  have hc : Nat.card ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) = 2 :=
    Nat.card_eq_two_iff.2 ⟨sphMinus, sphPlus, sphMinus_ne_sphPlus, Set.eq_univ_of_forall fun x => by
      rcases eq_sphMinus_or_eq_sphPlus x with rfl | rfl <;> simp⟩
  have := Nat.finite_of_card_ne_zero (hc ▸ two_ne_zero)
  have := Fintype.ofFinite
    ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle)
  refine f.finrank_eq.trans ?_
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card]
  exact hc

/-- Value: with the basepoints `i / 2` and `-2 i` the hat homology of the two circles has
dimension two: the two disks from `1` to `-1` cancel modulo two. -/
theorem finrank_hatFloerHomology_sphere_two :
    Module.finrank (ZMod 2) (hatFloerHomology.model qS realCircle SphereMaslov.unitCircle
      (fun i => ((![regionPoint 0, regionPoint 3] : Fin 2 → ℂ) i : OnePoint ℂ)) sphereJ) = 2 :=
  finrank_hatFloerHomology_sphere_model (w := ![regionPoint 0, regionPoint 3])
    ⟨im_regionPoint_ne_zero 0, norm_regionPoint_ne_one 0, sameRegion_regionPoint_iff.2 rfl⟩
    ⟨im_regionPoint_ne_zero 3, norm_regionPoint_ne_one 3, sameRegion_regionPoint_iff.2 rfl⟩

/-- Value: with one basepoint in each of the bigons `0` and `3` the hat homology on the sphere,
in its first symmetric product, has dimension two. -/
theorem finrank_hatFloerHomology_sphere {w : Fin 2 → ℂ} (hw₀ : InBigon 0 (w 0))
    (hw₁ : InBigon 3 (w 1)) :
    Module.finrank (ZMod 2) (hatFloerHomology realCircle SphereMaslov.unitCircle (onSphere w)
      (complexStructurePath (SymmetricProductSpace (OnePoint ℂ) 1))) = 2 :=
  (hatFloerHomology_sphere_equiv (onSphere w)).some.finrank_eq.symm.trans
    (finrank_hatFloerHomology_sphere_model hw₀ hw₁)

/-- Value: with a third basepoint in the bigon `2` one disk from `1` to `-1` is left, and the hat
homology on the sphere vanishes. -/
theorem subsingleton_hatFloerHomology_sphere {w : Fin 3 → ℂ} (hw₀ : InBigon 0 (w 0))
    (hw₁ : InBigon 3 (w 1)) (hw₂ : InBigon 2 (w 2)) :
    Subsingleton (hatFloerHomology realCircle SphereMaslov.unitCircle (onSphere w)
      (complexStructurePath (SymmetricProductSpace (OnePoint ℂ) 1))) := by
  classical
  obtain ⟨e⟩ := hatFloerHomology_sphere_equiv (onSphere w)
  suffices h : Subsingleton (hatFloerHomology.model qS realCircle SphereMaslov.unitCircle
      (onSphere w) sphereJ) from e.symm.toEquiv.subsingleton
  rw [hatFloerHomology_eq_differentialHomology, subsingleton_differentialHomology_iff]
  set δ := hatFloerDifferential qS realCircle SphereMaslov.unitCircle (onSphere w) (onSphere w)
    sphereJ with hδ
  have hval : ∀ x c, δ (Finsupp.single x c) =
      if x = sphPlus then Finsupp.single sphMinus c else 0 := by
    intro x c
    rw [hδ, hatFloerDifferential, Finsupp.linearCombination_single,
      finsum_eq_sum_of_support_subset _ (s := {sphMinus, sphPlus})
        (fun y _ => by rcases eq_sphMinus_or_eq_sphPlus y with rfl | rfl <;> simp),
      Finset.sum_pair sphMinus_ne_sphPlus]
    rcases eq_sphMinus_or_eq_sphPlus x with rfl | rfl
    · rw [if_neg sphMinus_ne_sphPlus, diskCount_self,
        diskCount_eq_add (i := 0) (j := 3) (by decide) isWhitneyDisk_bigon_zero
          isWhitneyDisk_bigon_three (fun i hi => eq_or_eq_of_pt_corner hi.symm), if_neg, if_neg]
      · simp
      · exact fun h => (hatFloerPredicate_bigonClass_iff _ hw₁).1 (h.2 1).1 rfl
      · exact fun h => (hatFloerPredicate_bigonClass_iff _ hw₀).1 (h.2 0).1 rfl
    · rw [if_pos rfl, diskCount_self,
        diskCount_eq_add (i := 1) (j := 2) (by decide) isWhitneyDisk_bigon_one
          isWhitneyDisk_bigon_two (fun i hi => eq_or_eq_of_pt_corner_one hi.symm), if_pos, if_neg]
      · simp
      · exact fun h => (hatFloerPredicate_bigonClass_iff _ hw₂).1 (h.2 2).1 rfl
      · refine ⟨fun μ hμ => (SphereMaslov.hasClassMaslovIndex_bigonClass_iff _ μ).1 hμ,
          fun i => ?_⟩
        fin_cases i
        · exact ⟨(hatFloerPredicate_bigonClass_iff _ hw₀).2 (by decide),
            (hatFloerPredicate_bigonClass_iff _ hw₀).2 (by decide)⟩
        · exact ⟨(hatFloerPredicate_bigonClass_iff _ hw₁).2 (by decide),
            (hatFloerPredicate_bigonClass_iff _ hw₁).2 (by decide)⟩
        · exact ⟨(hatFloerPredicate_bigonClass_iff _ hw₂).2 (by decide),
            (hatFloerPredicate_bigonClass_iff _ hw₂).2 (by decide)⟩
  intro c hc
  rw [LinearMap.mem_ker, eq_sphMinus_add_sphPlus c, map_add, hval, hval,
    if_neg sphMinus_ne_sphPlus, if_pos rfl, zero_add, Finsupp.single_eq_zero] at hc
  refine ⟨Finsupp.single sphPlus (c sphMinus), ?_⟩
  rw [hval, if_pos rfl]
  conv_rhs => rw [eq_sphMinus_add_sphPlus c, hc, Finsupp.single_zero, add_zero]

/-- The two values at points: `i / 2` and `-2 i` give dimension two, and `2 i` as well makes the
homology vanish. -/
theorem hatFloerHomology_sphere_values :
    Module.finrank (ZMod 2) (hatFloerHomology realCircle SphereMaslov.unitCircle
      (onSphere ![Complex.I / 2, -(2 * Complex.I)])
      (complexStructurePath (SymmetricProductSpace (OnePoint ℂ) 1))) = 2 ∧
    Subsingleton (hatFloerHomology realCircle SphereMaslov.unitCircle
      (onSphere ![Complex.I / 2, -(2 * Complex.I), 2 * Complex.I])
      (complexStructurePath (SymmetricProductSpace (OnePoint ℂ) 1))) :=
  have h : ∀ i : Fin 4, InBigon i (regionPoint i) := fun i =>
    ⟨im_regionPoint_ne_zero i, norm_regionPoint_ne_one i, sameRegion_regionPoint_iff.2 rfl⟩
  ⟨finrank_hatFloerHomology_sphere (w := ![regionPoint 0, regionPoint 3]) (h 0) (h 3),
    subsingleton_hatFloerHomology_sphere (w := ![regionPoint 0, regionPoint 3, regionPoint 2])
      (h 0) (h 3) (h 2)⟩

end Sphere

end HatComplexSanity
end HeegaardFloer
