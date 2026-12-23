/-
Change of coefficients for chord diagrams on circles along a ring homomorphism.
-/
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.ChordDiagram.Product
import Canon.Lemmas.ChordDiagram.LinesWord

/-!
# Change of coefficients for chord diagrams on circles

A ring homomorphism `f : R →+* S` induces additive maps from the spaces of chord diagrams on
`k` circles over `R`, framed and unframed, to the spaces over `S` that fix the classes of the
diagrams and are semilinear with respect to `f`. They keep the degree, commute with the projection
onto unframed diagrams and with connected sums, and act term by term on the completed spaces.
When `R` has a `ℚ`-linear form with the value `1` at `1`, the maps of the unframed spaces from `ℚ`
to `R` are injective.

## Main definitions

* `ChordDiagram.Space.mapCoeff f`, `ChordDiagram.ReducedSpace.mapCoeff f`: the change of
  coefficients of the spaces of chord diagrams.
* `ChordDiagram.Space.Completed.mapCoeff f`, `ChordDiagram.Completed.mapCoeff f`: the same on the
  completed spaces.

## Main statements

* `ChordDiagram.Space.Completed.mapCoeff_connectedSum`,
  `ChordDiagram.Space.Completed.mapCoeff_ringInverse`: compatibility with the normalisations.
* `ChordDiagram.Space.Completed.toReduced_mapCoeff`: compatibility with the projection.
* `ChordDiagram.Completed.mapCoeff_algebraMap_injective`: injectivity from `ℚ`.
-/

noncomputable section

namespace ChordDiagram

variable {R S : Type*} [CommRing R] [CommRing S] {k : ℕ}

open Finsupp

/-! ### Relations -/

/-- Applying `f` to the coefficients is semilinear with respect to `f`. -/
theorem mapRange_smul_ringHom (f : R →+* S) (r : R) (x : OnCircles k →₀ R) :
    Finsupp.mapRange.addMonoidHom f.toAddMonoidHom (r • x) =
      f r • Finsupp.mapRange.addMonoidHom f.toAddMonoidHom x := by
  ext D
  simp

/-- The four-term relations over `R` go to four-term relations over `S` when the coefficients
are changed along a ring homomorphism. -/
theorem mapRange_mem_fourTerm (f : R →+* S) {x : OnCircles k →₀ R} (hx : x ∈ fourTerm R k) :
    Finsupp.mapRange.addMonoidHom f.toAddMonoidHom x ∈ fourTerm S k := by
  unfold fourTerm at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩ := hx
    refine Submodule.subset_span ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, ?_⟩
    simp only [map_add, map_sub, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mapRange_smul_ringHom]; exact Submodule.smul_mem _ _ hx

/-- The one-term relations over `R` go to one-term relations over `S` when the coefficients are
changed along a ring homomorphism. -/
theorem mapRange_mem_oneTerm (f : R →+* S) {x : OnCircles k →₀ R} (hx : x ∈ oneTerm R k) :
    Finsupp.mapRange.addMonoidHom f.toAddMonoidHom x ∈ oneTerm S k := by
  unfold oneTerm at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    refine Submodule.subset_span ⟨D, hD, ?_⟩
    simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mapRange_smul_ringHom]; exact Submodule.smul_mem _ _ hx

/-- A `ℚ`-linear form applied to the coefficients carries four-term relations to four-term
relations with rational coefficients. -/
theorem mapRange_linearForm_mem_fourTerm [Algebra ℚ R] (ρ : R →ₗ[ℚ] ℚ) {x : OnCircles k →₀ R}
    (hx : x ∈ fourTerm R k) :
    Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom x ∈ fourTerm ℚ k := by
  suffices h : ∀ r : R, Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom (r • x) ∈ fourTerm ℚ k by
    simpa using h 1
  unfold fourTerm at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    intro r
    obtain ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩ := hx
    have e : Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom
        (r • (Finsupp.single (OnCircles.mk _ h₁) 1 - Finsupp.single (OnCircles.mk _ h₂) 1
          + Finsupp.single (OnCircles.mk _ h₃) 1 - Finsupp.single (OnCircles.mk _ h₄) 1)) =
        ρ r • (Finsupp.single (OnCircles.mk _ h₁) (1 : ℚ) - Finsupp.single (OnCircles.mk _ h₂) 1
          + Finsupp.single (OnCircles.mk _ h₃) 1 - Finsupp.single (OnCircles.mk _ h₄) 1) := by
      simp only [smul_sub, smul_add, Finsupp.smul_single_one, map_add, map_sub,
        Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
        LinearMap.toAddMonoidHom_coe]
    rw [e]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩)
  | zero => intro r; rw [smul_zero, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => intro r; rw [smul_add, map_add]; exact add_mem (hx r) (hy r)
  | smul s x _ hx => intro r; rw [smul_smul]; exact hx _

/-- A `ℚ`-linear form applied to the coefficients carries one-term relations to one-term
relations with rational coefficients. -/
theorem mapRange_linearForm_mem_oneTerm [Algebra ℚ R] (ρ : R →ₗ[ℚ] ℚ) {x : OnCircles k →₀ R}
    (hx : x ∈ oneTerm R k) :
    Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom x ∈ oneTerm ℚ k := by
  suffices h : ∀ r : R, Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom (r • x) ∈ oneTerm ℚ k by
    simpa using h 1
  unfold oneTerm at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    intro r
    obtain ⟨D, hD, rfl⟩ := hx
    have e : Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom (r • Finsupp.single D 1) =
        ρ r • Finsupp.single D (1 : ℚ) := by
      simp only [Finsupp.smul_single_one, Finsupp.mapRange.addMonoidHom_apply,
        Finsupp.mapRange_single, LinearMap.toAddMonoidHom_coe]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hD, rfl⟩)
  | zero => intro r; rw [smul_zero, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => intro r; rw [smul_add, map_add]; exact add_mem (hx r) (hy r)
  | smul s x _ hx => intro r; rw [smul_smul]; exact hx _

/-- Applying a `ℚ`-linear form with the value `1` at `1` to the coefficients after including
rational coefficients gives back the combination. -/
theorem mapRange_linearForm_mapRange_algebraMap [Algebra ℚ R] (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1)
    (x : OnCircles k →₀ ℚ) :
    Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom
      (Finsupp.mapRange.addMonoidHom (algebraMap ℚ R).toAddMonoidHom x) = x := by
  ext D
  simp [Algebra.algebraMap_eq_smul_one, hρ]

/-! ### The spaces -/

/-- The change of coefficients of the space of chord diagrams along a ring homomorphism
`f : R →+* S`: the additive map that sends `r` times the class of a diagram to `f r` times the
class of the same diagram. -/
def Space.mapCoeff (f : R →+* S) : Space R k →+ Space S k :=
  QuotientAddGroup.lift (fourTerm R k).toAddSubgroup
    ((fourTerm S k).mkQ.toAddMonoidHom.comp (Finsupp.mapRange.addMonoidHom f.toAddMonoidHom))
    fun _ hx => (Submodule.Quotient.mk_eq_zero _).mpr (mapRange_mem_fourTerm f hx)

/-- The change of coefficients of the space of unframed chord diagrams along a ring homomorphism
`f : R →+* S`. -/
def ReducedSpace.mapCoeff (f : R →+* S) : ReducedSpace R k →+ ReducedSpace S k :=
  QuotientAddGroup.lift (fourTerm R k ⊔ oneTerm R k).toAddSubgroup
    ((fourTerm S k ⊔ oneTerm S k).mkQ.toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom f.toAddMonoidHom))
    fun _ hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      rw [map_add]
      exact Submodule.add_mem_sup (mapRange_mem_fourTerm f ha) (mapRange_mem_oneTerm f hb)

/-- The change of coefficients of the class of a combination of diagrams. -/
theorem Space.mapCoeff_mk (f : R →+* S) (x : OnCircles k →₀ R) :
    Space.mapCoeff f (Submodule.Quotient.mk x : Space R k) =
      Submodule.Quotient.mk (Finsupp.mapRange.addMonoidHom f.toAddMonoidHom x) :=
  rfl

/-- The change of coefficients of the unframed class of a combination of diagrams. -/
theorem ReducedSpace.mapCoeff_mk (f : R →+* S) (x : OnCircles k →₀ R) :
    ReducedSpace.mapCoeff f (Submodule.Quotient.mk x : ReducedSpace R k) =
      Submodule.Quotient.mk (Finsupp.mapRange.addMonoidHom f.toAddMonoidHom x) :=
  rfl

/-- The change of coefficients fixes the classes of the diagrams. -/
@[simp]
theorem Space.mapCoeff_of (f : R →+* S) (D : OnCircles k) :
    Space.mapCoeff f (Space.of R D) = Space.of S D := by
  unfold Space.of
  rw [Space.mapCoeff_mk]
  simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one]
  rfl

/-- The change of coefficients fixes the unframed classes of the diagrams. -/
@[simp]
theorem ReducedSpace.mapCoeff_of (f : R →+* S) (D : OnCircles k) :
    ReducedSpace.mapCoeff f (ReducedSpace.of R D) = ReducedSpace.of S D := by
  unfold ReducedSpace.of
  rw [ReducedSpace.mapCoeff_mk]
  simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one]
  rfl

/-- The change of coefficients along `f` is semilinear with respect to `f`. -/
theorem Space.mapCoeff_smul (f : R →+* S) (r : R) (x : Space R k) :
    Space.mapCoeff f (r • x) = f r • Space.mapCoeff f x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (fourTerm R k) x
  show Space.mapCoeff f (Submodule.Quotient.mk (r • x) : Space R k) = _
  rw [Space.mapCoeff_mk, Space.mapCoeff_mk, mapRange_smul_ringHom]
  rfl

/-- The change of coefficients of unframed diagrams along `f` is semilinear with respect to
`f`. -/
theorem ReducedSpace.mapCoeff_smul (f : R →+* S) (r : R) (x : ReducedSpace R k) :
    ReducedSpace.mapCoeff f (r • x) = f r • ReducedSpace.mapCoeff f x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (fourTerm R k ⊔ oneTerm R k) x
  show ReducedSpace.mapCoeff f (Submodule.Quotient.mk (r • x) : ReducedSpace R k) = _
  rw [ReducedSpace.mapCoeff_mk, ReducedSpace.mapCoeff_mk, mapRange_smul_ringHom]
  rfl

/-- The change of coefficients fixes the classes of families of words. -/
@[simp]
theorem Space.mapCoeff_ofWords (f : R →+* S) (w : Fin k → List ℕ) :
    Space.mapCoeff f (Space.ofWords R w) = Space.ofWords S w := by
  unfold Space.ofWords
  split_ifs
  · exact Space.mapCoeff_of f _
  · exact map_zero _

/-- The change of coefficients keeps the degree. -/
theorem Space.mapCoeff_mem_degree (f : R →+* S) {d : ℕ} {x : Space R k}
    (hx : x ∈ Space.degree R k d) : Space.mapCoeff f x ∈ Space.degree S k d := by
  unfold Space.degree at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [Space.mapCoeff_of]
    exact Submodule.subset_span ⟨D, hD, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [Space.mapCoeff_smul]; exact Submodule.smul_mem _ _ hx

/-- The change of coefficients of unframed diagrams keeps the degree. -/
theorem ReducedSpace.mapCoeff_mem_degree (f : R →+* S) {d : ℕ} {x : ReducedSpace R k}
    (hx : x ∈ ReducedSpace.degree R k d) :
    ReducedSpace.mapCoeff f x ∈ ReducedSpace.degree S k d := by
  unfold ReducedSpace.degree at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [ReducedSpace.mapCoeff_of]
    exact Submodule.subset_span ⟨D, hD, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [ReducedSpace.mapCoeff_smul]; exact Submodule.smul_mem _ _ hx

/-- Two additive maps on the space of chord diagrams that agree on the multiples of the classes
of the diagrams are equal. -/
theorem Space.addHom_ext {N : Type*} [AddCommMonoid N] {φ ψ : Space R k →+ N}
    (h : ∀ (r : R) D, φ (r • Space.of R D) = ψ (r • Space.of R D)) : φ = ψ := by
  ext x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (fourTerm R k) x
  induction x using Finsupp.induction_linear with
  | zero => exact (map_zero φ).trans (map_zero ψ).symm
  | add a b ha hb =>
    exact (map_add φ _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add ψ _ _).symm)
  | single D r =>
    have e : (Submodule.Quotient.mk (Finsupp.single D r) : Space R k) = r • Space.of R D := by
      unfold Space.of
      rw [← Finsupp.smul_single_one D r]
      rfl
    rw [e]
    exact h r D

/-- The projection onto unframed diagrams commutes with the change of coefficients. -/
theorem Space.toReduced_mapCoeff (f : R →+* S) (x : Space R k) :
    Space.toReduced S k (Space.mapCoeff f x) =
      ReducedSpace.mapCoeff f (Space.toReduced R k x) := by
  have h : (Space.toReduced S k).toAddMonoidHom.comp (Space.mapCoeff f) =
      (ReducedSpace.mapCoeff f).comp (Space.toReduced R k).toAddMonoidHom := by
    refine Space.addHom_ext fun r D => ?_
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul,
      Space.mapCoeff_smul, ReducedSpace.mapCoeff_smul, Space.mapCoeff_of, Space.toReduced_of,
      ReducedSpace.mapCoeff_of]
  exact DFunLike.congr_fun h x

/-- The change of coefficients commutes with connected sums. -/
theorem Space.mapCoeff_connectedSum (f : R →+* S) (i : Fin k) (a : Space R 1) (x : Space R k) :
    Space.mapCoeff f (Space.connectedSum i a x) =
      Space.connectedSum i (Space.mapCoeff f a) (Space.mapCoeff f x) := by
  have h1 : ∀ A : OnCircles 1,
      (Space.mapCoeff f).comp (Space.connectedSum i (Space.of R A)).toAddMonoidHom =
      (Space.connectedSum i (Space.of S A)).toAddMonoidHom.comp (Space.mapCoeff (k := k) f) := by
    refine fun A => Space.addHom_ext fun r D => ?_
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul,
      Space.mapCoeff_smul, Space.mapCoeff_of, Space.connectedSum_of_mk_eq_of]
  have h2 : (Space.mapCoeff f).comp ((Space.connectedSum i).flip x).toAddMonoidHom =
      ((Space.connectedSum i).flip (Space.mapCoeff f x)).toAddMonoidHom.comp
        (Space.mapCoeff f) := by
    refine Space.addHom_ext fun r A => ?_
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply,
      map_smul, Space.mapCoeff_smul, Space.mapCoeff_of]
    exact congrArg (f r • ·) (DFunLike.congr_fun (h1 A) x)
  exact DFunLike.congr_fun h2 a

/-- The change of coefficients fixes the diagram without chords. -/
@[simp]
theorem Space.mapCoeff_one (f : R →+* S) : Space.mapCoeff f (1 : Space R 1) = 1 :=
  Space.mapCoeff_of f _

/-- The change of coefficients of unframed diagrams commutes with connected sums. -/
theorem ReducedSpace.mapCoeff_connectedSum (f : R →+* S) (i : Fin k) (a : ReducedSpace R 1)
    (x : ReducedSpace R k) :
    ReducedSpace.mapCoeff f (ReducedSpace.connectedSum i a x) =
      ReducedSpace.connectedSum i (ReducedSpace.mapCoeff f a) (ReducedSpace.mapCoeff f x) := by
  obtain ⟨a, rfl⟩ := Space.toReduced_surjective R a
  obtain ⟨x, rfl⟩ := Space.toReduced_surjective R x
  rw [← Space.toReduced_connectedSum, ← Space.toReduced_mapCoeff, Space.mapCoeff_connectedSum,
    Space.toReduced_connectedSum, Space.toReduced_mapCoeff, Space.toReduced_mapCoeff]

/-- When `R` has a `ℚ`-linear form with the value `1` at `1`, the change of coefficients of
unframed diagrams from `ℚ` to `R` is injective. -/
theorem ReducedSpace.mapCoeff_algebraMap_injective [Algebra ℚ R] (ρ : R →ₗ[ℚ] ℚ)
    (hρ : ρ 1 = 1) : Function.Injective (ReducedSpace.mapCoeff (k := k) (algebraMap ℚ R)) := by
  intro x y h
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (fourTerm ℚ k ⊔ oneTerm ℚ k) x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (fourTerm ℚ k ⊔ oneTerm ℚ k) y
  rw [ReducedSpace.mapCoeff_mk, ReducedSpace.mapCoeff_mk] at h
  refine (Submodule.Quotient.eq _).mpr ?_
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.eq _).mp h)
  rw [← mapRange_linearForm_mapRange_algebraMap ρ hρ (x - y), map_sub (Finsupp.mapRange.addMonoidHom
    (algebraMap ℚ R).toAddMonoidHom), ← hab, map_add]
  exact Submodule.add_mem_sup (mapRange_linearForm_mem_fourTerm ρ ha)
    (mapRange_linearForm_mem_oneTerm ρ hb)

/-! ### The completed spaces -/

/-- The change of coefficients of the completed space of chord diagrams along a ring
homomorphism: the change of coefficients of each term. -/
def Space.Completed.mapCoeff (f : R →+* S) : Space.Completed R k →+ Space.Completed S k where
  toFun x d := ⟨Space.mapCoeff f (x d : Space R k), Space.mapCoeff_mem_degree f (x d).2⟩
  map_zero' := funext fun _ => Subtype.ext (map_zero (Space.mapCoeff (k := k) f))
  map_add' x y := funext fun d => Subtype.ext
    (map_add (Space.mapCoeff f) (x d : Space R k) (y d : Space R k))

/-- The change of coefficients of the completed space of unframed chord diagrams along a ring
homomorphism: the change of coefficients of each term. -/
def Completed.mapCoeff (f : R →+* S) : Completed R k →+ Completed S k where
  toFun x d := ⟨ReducedSpace.mapCoeff f (x d : ReducedSpace R k),
    ReducedSpace.mapCoeff_mem_degree f (x d).2⟩
  map_zero' := funext fun _ => Subtype.ext (map_zero (ReducedSpace.mapCoeff (k := k) f))
  map_add' x y := funext fun d => Subtype.ext
    (map_add (ReducedSpace.mapCoeff f) (x d : ReducedSpace R k) (y d : ReducedSpace R k))

/-- The terms of the change of coefficients of a series. -/
@[simp]
theorem Space.Completed.mapCoeff_apply (f : R →+* S) (x : Space.Completed R k) (d : ℕ) :
    (Space.Completed.mapCoeff f x d : Space S k) = Space.mapCoeff f (x d : Space R k) :=
  rfl

/-- The projection onto unframed series commutes with the change of coefficients. -/
theorem Space.Completed.toReduced_mapCoeff (f : R →+* S) (x : Space.Completed R k) :
    Space.Completed.toReduced S k (Space.Completed.mapCoeff f x) =
      ChordDiagram.Completed.mapCoeff f (Space.Completed.toReduced R k x) :=
  funext fun d => Subtype.ext (Space.toReduced_mapCoeff f (x d : Space R k))

/-- The change of coefficients commutes with connected sums of series. -/
theorem Space.Completed.mapCoeff_connectedSum (f : R →+* S) (i : Fin k) (a : Space.Completed R 1)
    (x : Space.Completed R k) :
    Space.Completed.mapCoeff f (Space.Completed.connectedSum i a x) =
      Space.Completed.connectedSum i (Space.Completed.mapCoeff f a)
        (Space.Completed.mapCoeff f x) := by
  funext d
  refine Subtype.ext ?_
  simp only [Space.Completed.mapCoeff_apply, Space.Completed.connectedSum_apply, map_sum,
    Space.mapCoeff_connectedSum]

/-- The change of coefficients is multiplicative on the series of diagrams on one circle. -/
theorem Space.Completed.mapCoeff_mul (f : R →+* S) (x y : Space.Completed R 1) :
    Space.Completed.mapCoeff f (x * y) =
      Space.Completed.mapCoeff f x * Space.Completed.mapCoeff f y := by
  rw [Space.Completed.mul_eq_connectedSum, Space.Completed.mul_eq_connectedSum,
    Space.Completed.mapCoeff_connectedSum]

/-- The change of coefficients fixes the unit series. -/
@[simp]
theorem Space.Completed.mapCoeff_one (f : R →+* S) :
    Space.Completed.mapCoeff f (1 : Space.Completed R 1) = 1 := by
  funext d
  refine Subtype.ext ?_
  rw [Space.Completed.mapCoeff_apply, Space.Completed.one_apply, Space.Completed.one_apply]
  split_ifs
  · exact Space.mapCoeff_one f
  · exact map_zero _

/-- The change of coefficients commutes with powers. -/
theorem Space.Completed.mapCoeff_pow (f : R →+* S) (x : Space.Completed R 1) (m : ℕ) :
    Space.Completed.mapCoeff f (x ^ m) = Space.Completed.mapCoeff f x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Space.Completed.mapCoeff_one]
  | succ m ih => rw [pow_succ, pow_succ, Space.Completed.mapCoeff_mul, ih]

/-- The change of coefficients commutes with the inverse of a series that starts with the
diagram without chords. -/
theorem Space.Completed.mapCoeff_ringInverse (f : R →+* S) (x : Space.Completed R 1)
    (h0 : (x 0 : Space R 1) = 1) :
    Space.Completed.mapCoeff f (Ring.inverse x) =
      Ring.inverse (Space.Completed.mapCoeff f x) := by
  have hx : IsUnit (Space.Completed.mapCoeff f x) :=
    Space.Completed.isUnit_of_apply_zero _ (by
      rw [Space.Completed.mapCoeff_apply, h0, Space.mapCoeff_one])
  refine hx.mul_left_cancel ?_
  rw [← Space.Completed.mapCoeff_mul,
    Ring.mul_inverse_cancel x (Space.Completed.isUnit_of_apply_zero x h0),
    Space.Completed.mapCoeff_one, Ring.mul_inverse_cancel _ hx]

/-- When `R` has a `ℚ`-linear form with the value `1` at `1`, the change of coefficients of
series of unframed diagrams from `ℚ` to `R` is injective. -/
theorem Completed.mapCoeff_algebraMap_injective [Algebra ℚ R] (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1) :
    Function.Injective (Completed.mapCoeff (k := k) (algebraMap ℚ R)) := fun _ _ h =>
  funext fun d => Subtype.ext (ReducedSpace.mapCoeff_algebraMap_injective ρ hρ
    (congrArg (fun z : Completed R k => (z d : ReducedSpace R k)) h))

end ChordDiagram

end
