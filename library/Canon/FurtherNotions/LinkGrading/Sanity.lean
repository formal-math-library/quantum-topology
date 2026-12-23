/-
Tests for the relative gradings and the hat homology of a Heegaard diagram of a link.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered.Sanity
import Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity
import Canon.Lemmas.ComparisonTheorems.LinkGrading.HatHomology
import Canon.Lemmas.ComparisonTheorems.LinkGrading.KnotPolynomial
import Canon.Lemmas.ComparisonTheorems.LinkGrading.PlaneBigon
import Canon.Lemmas.ComparisonTheorems.LinkGrading.TwoCircles
import Canon.Lemmas.FloerAnalysis.LINK.GridDiagramBridge
import Canon.Lemmas.FloerAnalysis.MINUS.DifferentialLaws
import Canon.Lemmas.Grid.EulerCharacteristicHat
import Canon.Lemmas.Grid.HopfFour
import Canon.Lemmas.LinkPoly.SymmetrizedAlexanderKnot
import Canon.Lemmas.Links2.LinkFloer.Basepoints
import Canon.Lemmas.FurtherNotions.KnotFloer.EulerSum
import Canon.FurtherNotions.LinkGrading
import Canon.Published2.LinkFloer.Grading

/-!
# Tests for the relative gradings and the hat homology of a diagram of a link

* `IsRelativeGrading`: unique up to constants (`exists_eq_add_const`).  The gradings normalised by
  symmetry are an example (`isRelativeGrading_of_isGrading`), and the relative gradings of the
  library for knots and for diagrams on abstract surfaces are the same notion
  (`isRelativeGrading_iff_knotFiltered`, `isRelativeGrading_iff_linkDiagram`).  They make the minus
  complex a filtered complex (`isFilteredComplex_minusDifferential`).  On every grid diagram of
  every link they are the combinatorial gradings up to constants: `isRelativeGrading_grid_iff`.
* `hatHomology`: for the gradings normalised by symmetry it is the link Floer homology of the
  library (`hatHomology_eq_hatLinkHomology`).  Its Euler characteristic is the signed sum over the
  generators (`gradedEulerChar_eq_sum_generators`), and on grid diagrams it is given by the
  Alexander polynomial (`exists_gradedEulerChar_grid_knot`, `gradedEulerChar_grid_hopf`).
* Both on diagrams of the unknot and the unlink with two great circles on the Riemann sphere
  (`isRelativeGrading_sphere_unknot_iff`, `finrank_hatHomology_sphere`), and for one bigon in the
  plane with any basepoints (`isRelativeGrading_bigon_iff`, `finrank_hatHomology_bigon`).
-/

namespace ComparisonTheorems.LinkGrading

namespace LinkGradingSanity

open HeegaardFloer

open scoped Manifold ContDiff

/-! ### Relative gradings in general -/

section General

open FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k r : ℕ} {a b : Fin d → Set S} {w z : Fin k → S} {comp : Fin k → Fin r}
  {M M' : ↥(torus a ∩ torus b) → ℤ} {A A' : ↥(torus a ∩ torus b) → Fin r → ℚ}

/-- Property. Relative gradings stay relative gradings when constants are added. -/
theorem isRelativeGrading_add_const (h : IsRelativeGrading a b w z comp M A) (m : ℤ)
    (c : Fin r → ℚ) : IsRelativeGrading a b w z comp (fun x => M x + m) fun x => A x + c := by
  intro x y φ μ nw nz h1 h2 h3
  obtain ⟨h4, h5⟩ := h x y φ μ nw nz h1 h2 h3
  exact ⟨(add_sub_add_right_eq_sub _ _ _).trans h4,
    fun j => (add_sub_add_right_eq_sub _ _ _).trans (h5 j)⟩

/-- Property. When every two generators are joined by a class of Whitney disks that has a Maslov
index and multiplicities, relative gradings are unique up to constants. -/
theorem exists_eq_add_const (hφ : ∀ x y : ↥(torus a ∩ torus b),
      ∃ φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y,
        (∃ μ, IsMaslovIndex a b φ μ) ∧ ∀ i, (∃ n, IsClassMultiplicity a b (w i) φ n) ∧
          ∃ n, IsClassMultiplicity a b (z i) φ n)
    (h : IsRelativeGrading a b w z comp M A) (h' : IsRelativeGrading a b w z comp M' A') :
    ∃ (m : ℤ) (c : Fin r → ℚ), M' = (fun x => M x + m) ∧ A' = fun x => A x + c := by
  rcases isEmpty_or_nonempty ↥(torus a ∩ torus b) with h0 | ⟨⟨x⟩⟩
  · exact ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · refine ⟨M' x - M x, A' x - A x, funext fun y => ?_, funext fun y => funext fun j => ?_⟩
    all_goals
      obtain ⟨φ, ⟨μ, hμ⟩, hn⟩ := hφ y x
      choose hw hz using hn
      choose nw hw using hw
      choose nz hz using hz
      obtain ⟨h1, h2⟩ := h y x φ μ nw nz hμ hw hz
      obtain ⟨h3, h4⟩ := h' y x φ μ nw nz hμ hw hz
    · linarith
    · have h5 := h2 j
      have h6 := h4 j
      rw [Pi.add_apply, Pi.sub_apply]
      linarith

/-- Link. The gradings normalised by symmetry are relative gradings. -/
theorem isRelativeGrading_of_isGrading
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (h : IsGrading a b w z J comp M A) : IsRelativeGrading a b w z comp M A :=
  fun x y φ μ nw nz h1 h2 h3 => ⟨h.1 x y φ μ nw h1 h2,
    fun j => h.2.1 x y φ j nw nz (fun i _ => h2 i) fun i _ => h3 i⟩

end General

/-! ### The hat homology in general -/

section Hat

open FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k r : ℕ} {a b : Fin d → Set S} {w z : Fin k → S} {comp : Fin k → Fin r}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin r → ℚ}

/-- Link.  For gradings normalised by symmetry the hat homology is the link Floer homology of the
library. -/
theorem hatHomology_eq_hatLinkHomology (h : IsGrading a b w z J comp M A) (e : ℤ)
    (s : Fin r → ℚ) :
    hatHomology J (isRelativeGrading_of_isGrading h) e s = hatLinkHomology a b w z J h e s :=
  hatHomology_eq_model J _ e s

/-- Property. Constants added to the gradings shift the bidegree of the homology. -/
theorem hatHomology_add_const (h : IsRelativeGrading a b w z comp M A) (m e : ℤ)
    (c s : Fin r → ℚ) :
    hatHomology J (isRelativeGrading_add_const h m c) (e + m) (s + c) = hatHomology J h e s := by
  set δ := hatDifferential a b w z J
  have h' : ∀ e' e'' : ℤ, e' = e'' + m →
      Finsupp.supported (ZMod 2) (ZMod 2) {x | M x + m = e' ∧ A x + c = s + c} =
        Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e'' ∧ A x = s} := fun e' e'' he => by
    simp only [he, add_left_inj]
  let H (P Q : Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ ZMod 2)) : ModuleCat (ZMod 2) :=
    let Z := P ⊓ LinearMap.ker δ
    let B : Submodule (ZMod 2) ↥Z := (Q.map δ).submoduleOf Z
    ModuleCat.of (ZMod 2) (↥Z ⧸ B)
  exact congrArg₂ H (h' _ _ rfl) (h' _ _ (add_right_comm e m 1))

/-- Value (a differential that vanishes).  The dimension of the homology is then the number of the
generators in each bidegree. -/
theorem finrank_hatHomology_of_eq_zero [Finite ↥(torus a ∩ torus b)]
    (h0 : hatDifferential a b w z J = 0) (h : IsRelativeGrading a b w z comp M A) (e : ℤ)
    (s : Fin r → ℚ) :
    Module.finrank (ZMod 2) (hatHomology J h e s) = Nat.card {x // M x = e ∧ A x = s} := by
  let C (e : ℤ) : Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ ZMod 2) :=
    Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e ∧ A x = s}
  have h1 : C e ⊓ LinearMap.ker (hatDifferential a b w z J) = C e := by
    rw [h0, LinearMap.ker_zero, inf_top_eq]
  have h2 : ((C (e + 1)).map (hatDifferential a b w z J)).submoduleOf
      (C e ⊓ LinearMap.ker (hatDifferential a b w z J)) = ⊥ := by
    rw [h0, Submodule.map_zero]
    exact Submodule.ker_subtype _
  refine (Submodule.quotEquivOfEqBot _ h2).finrank_eq.trans ((congrArg (fun P : Submodule (ZMod 2)
    (↥(torus a ∩ torus b) →₀ ZMod 2) => Module.finrank (ZMod 2) ↥P) h1).trans ?_)
  have := Fintype.ofFinite {x // M x = e ∧ A x = s}
  rw [Nat.card_eq_fintype_card, ← Module.finrank_finsupp_self (ZMod 2)]
  exact (Finsupp.supportedEquivFinsupp _).finrank_eq

end Hat

/-! ### The Euler characteristic of the hat homology -/

section Generators

open FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k r : ℕ} {a b : Fin d → Set S} {w z : Fin k → S} {comp : Fin k → Fin r}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin r → ℚ}
  [Finite ↥(torus a ∩ torus b)]

/-- Property. The hat differential lowers the Maslov grading by one and keeps the Alexander
multi-grading. -/
theorem hatDifferential_mem_supported (h : IsRelativeGrading a b w z comp M A) (e : ℤ)
    (s : Fin r → ℚ) {c : ↥(torus a ∩ torus b) →₀ ZMod 2}
    (hc : c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e + 1 ∧ A x = s}) :
    hatDifferential a b w z J c ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e ∧ A x = s} := by
  rw [Finsupp.supported_eq_span_single] at hc
  refine Submodule.span_induction (p := fun c _ => hatDifferential a b w z J c ∈
    Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e ∧ A x = s}) ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨x, ⟨hxe, rfl⟩, rfl⟩
    refine (Finsupp.mem_supported _ _).2 fun y hy => ?_
    have hy0 := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hy)
    have hy1 := (BrokenCount.linearCombination_single_apply _ x y).symm.trans_ne hy0
    obtain ⟨φ, hφ⟩ : ∃ φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y,
        (∀ μ, IsMaslovIndex a b φ μ ↔ μ = 1) ∧ IsWFree a b w φ ∧ IsWFree a b z φ := by
      by_contra hne
      exact hy1 (finsum_mem_eq_zero_of_forall_eq_zero fun φ hφ => (hne ⟨φ, hφ⟩).elim)
    obtain ⟨h1, h2⟩ := h x y φ 1 (fun _ => 0) (fun _ => 0) ((hφ.1 1).2 rfl)
      (fun i => (hφ.2.1 i 0).2 rfl) fun i => (hφ.2.2 i 0).2 rfl
    refine ⟨?_, funext fun j => ?_⟩
    · simp only [Finset.sum_const_zero, mul_zero, sub_zero] at h1
      omega
    · have h3 := h2 j
      simp only [Int.cast_zero, sub_self, Finset.sum_const_zero] at h3
      linarith
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro c c' _ _ hc hc'
    rw [map_add]
    exact Submodule.add_mem _ hc hc'
  · intro r c _ hc
    rw [map_smul]
    exact Submodule.smul_mem _ _ hc

/-- Value. When the hat complex is a complex with finitely many generators, the Euler characteristic
of its homology is the signed sum `∑ (-1)^M(x) t^A(x)` over the generators `x`. -/
theorem gradedEulerChar_eq_sum_generators (h : IsRelativeGrading a b w z comp M A)
    (hsq : hatDifferential a b w z J ∘ₗ hatDifferential a b w z J = 0) :
    (Module.gradedEulerChar (ZMod 2) fun e s => hatHomology J h e s) =
      ∑ᶠ x, AddMonoidAlgebra.single (A x) ((M x).negOnePow : ℤ) := by
  have key := FurtherNotions.KnotFloer.finsum_finrank_cyclesModBoundaries (R := ZMod 2) (M := M)
    (A := A) hsq (fun m s c hc => hatDifferential_mem_supported h m s hc)
    fun s : Fin r → ℚ => (AddMonoidAlgebra.single s 1 : AddMonoidAlgebra ℤ (Fin r → ℚ))
  simp only [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one] at key
  rw [← key]
  have e : ∀ {P P' : Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ ZMod 2)}
      (Q : Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ ZMod 2)), P = P' →
      Module.finrank (ZMod 2) (↥P ⧸ (Q.comap P.subtype : Submodule (ZMod 2) ↥P)) =
        Module.finrank (ZMod 2) (↥P' ⧸ (Q.comap P'.subtype : Submodule (ZMod 2) ↥P')) := by
    rintro P _ Q rfl
    rfl
  refine finsum_congr fun p => ?_
  congr 3
  exact e _ (inf_comm _ _)

end Generators

/-! ### The minus complex -/

section Minus

open FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k r : ℕ} {a b : Fin d → Set S} {w z : Fin k → S} {comp : Fin k → Fin r}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin r → ℚ}

/-- Property. Relative gradings make the minus complex, whose disks may meet the basepoints, a
filtered complex: the differential lowers the Maslov grading by one and does not raise the Alexander
multi-grading, and `U_i` lowers the first by two and the second by one at the component of
`(w_i, z_i)`.  The path `J` has finitely many disks of index one, with multiplicities of at least
zero at the `z_i`, and the differential has square zero. -/
theorem isFilteredComplex_minusDifferential [Finite ↥(torus a ∩ torus b)]
    (h : IsRelativeGrading a b w z comp M A)
    (hfin : ∀ x y : ↥(torus a ∩ torus b), Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y))
    (hz : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y),
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).Nonempty →
        ∀ i, ∃ n, 0 ≤ n ∧ IsClassMultiplicity a b (z i) φ n)
    (hsq : minusDifferential a b w J ∘ₗ minusDifferential a b w J = 0) :
    Grid.IsFilteredComplex (fun i => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) (minusDifferential a b w J) := by
  have := Fintype.ofFinite ↥(torus a ∩ torus b)
  have hG : Finite ↥(torus.model SymmetricProductSpace.mk a ∩
    torus.model SymmetricProductSpace.mk b) := ‹Finite ↥(torus a ∩ torus b)›
  have key : ∀ (x y : ↥(torus a ∩ torus b)) (m : Fin k →₀ ℕ),
      m ∈ (minusDifferential a b w J (Finsupp.single x 1) y).support →
        M y - 2 * ∑ i, (m i : ℤ) = M x - 1 ∧
          ∀ j, A y j - ∑ i with comp i = j, (m i : ℚ) ≤ A x j := by
    intro x y m hm
    obtain ⟨φ, h1, hw, hne⟩ := MinusDifferential.exists_class_of_mem_support (hfin x y) hm
    choose nz hnz hφ using hz x y φ hne
    obtain ⟨h2, h3⟩ := h x y φ 1 (fun i => m i) nz h1 hw hφ
    refine ⟨by linarith, fun j => ?_⟩
    have h4 := h3 j
    rw [Finset.sum_sub_distrib] at h4
    have h5 : (0 : ℚ) ≤ ∑ i with comp i = j, (nz i : ℚ) :=
      Finset.sum_nonneg fun i _ => Int.cast_nonneg (hnz i)
    simp only [Int.cast_natCast] at h4
    linarith
  exact MinusLaws.isFilteredComplex M comp A _ (fun x y m hm => (key x y m hm).1)
    (fun x y m hm => (key x y m hm).2) hsq

end Minus

/-! ### The knot-filtered complex -/

section KnotFiltered

open FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Link. On a diagram of a knot with one pair of basepoints the relative gradings are those of the
knot-filtered complex. -/
theorem isRelativeGrading_iff_knotFiltered (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    (M A : ↥(torus a ∩ torus b) → ℤ) :
    IsRelativeGrading a b (fun _ : Fin 1 => w) (fun _ => z) (fun _ => (0 : Fin 1)) M
        (fun x _ => (A x : ℚ)) ↔
      IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M A := by
  have hA : ∀ (x y : ↥(torus a ∩ torus b)) (nw nz : Fin 1 → ℤ),
      (∀ j : Fin 1, (A x : ℚ) - A y = ∑ i with (0 : Fin 1) = j, ((nz i : ℚ) - nw i)) ↔
        A x - A y = nz 0 - nw 0 := fun x y nw nz => by
    refine ⟨fun h1 => ?_, fun h1 j => ?_⟩
    · have h2 := h1 0
      rw [Finset.filter_true_of_mem fun _ _ => rfl, Fin.sum_univ_one] at h2
      exact_mod_cast h2
    · rw [Subsingleton.elim j 0, Finset.filter_true_of_mem fun _ _ => rfl, Fin.sum_univ_one]
      exact_mod_cast h1
  constructor
  · intro h1
    refine ⟨fun x y φ μ n hμ hn => ?_, fun x y φ nw nz hw hz => ?_⟩
    · obtain ⟨n', hn', -⟩ :=
        (KnotFilteredSanity.IsDiagramOf.existsUnique_hasClassMultiplicity h φ).2
      simpa using (h1 x y φ μ (fun _ => n) (fun _ => n') hμ (fun _ => hn) fun _ => hn').1
    · obtain ⟨μ, hμ, -⟩ := KnotFilteredSanity.IsDiagramOf.existsUnique_hasClassMaslovIndex h φ
      exact (hA x y (fun _ => nw) fun _ => nz).1
        (h1 x y φ μ (fun _ => nw) (fun _ => nz) hμ (fun _ => hw) fun _ => hz).2
  · intro h1 x y φ μ nw nz hμ hw hz
    exact ⟨(h1.1 x y φ μ _ hμ (hw 0)).trans (by rw [Fin.sum_univ_one]),
      (hA x y nw nz).2 (h1.2 x y φ _ _ (hw 0) (hz 0))⟩

/-- Value. The Euler characteristic of the hat homology of a knot-filtered complex of the knot `K`
is a symmetrised Alexander polynomial of `K`, when the hat complex is a complex with finitely many
generators. -/
theorem isSymmetrizedAlexanderPolynomial_gradedEulerChar [Finite ↥(torus a ∩ torus b)]
    {M A : ↥(torus a ∩ torus b) → ℤ}
    {δ : (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1)
      (ZMod 2)] (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {C : ℤ → AddSubgroup (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {F : ℤ → Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
    (h : IsKnotFilteredComplex a b w z J K M A δ C F)
    (hsq : hatDifferential a b (fun _ : Fin 1 => w) (fun _ => z) J ∘ₗ
      hatDifferential a b (fun _ : Fin 1 => w) (fun _ => z) J = 0) :
    K.IsSymmetrizedAlexanderPolynomial (Module.gradedEulerChar (ZMod 2) fun e s =>
      hatHomology J ((isRelativeGrading_iff_knotFiltered h.diagram M A).2 h.relative) e s) := by
  let f : ℤ →+ (Fin 1 → ℚ) := ⟨⟨fun j _ => (j : ℚ), by ext; simp⟩, fun i j => by ext; simp⟩
  rw [gradedEulerChar_eq_sum_generators _ hsq]
  refine (congrArg K.IsSymmetrizedAlexanderPolynomial (Eq.trans ?_ (AddMonoidHom.map_finsum
    (AddMonoidAlgebra.mapDomainRingHom ℤ f).toAddMonoidHom (Set.toFinite _)).symm)).mpr
    (isSymmetrizedAlexanderPolynomial_mapDomain_normalized h.euler)
  refine finsum_congr fun x => ?_
  change _ = AddMonoidAlgebra.mapDomain f
    (((M x).negOnePow : ℤ) • AddMonoidAlgebra.single (A x) (1 : ℤ))
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, AddMonoidAlgebra.mapDomain_single]
  rfl

end KnotFiltered

/-! ### Relative gradings of diagrams on abstract surfaces -/

section Abstract

open Published2.LinkFloer

variable {r : ℕ}

/-- Link.  For a Heegaard diagram of a link on an abstract surface whose basepoints are numbered in
pairs, with the components of the link numbered by `e`, the relative gradings are those of
`Published2.LinkFloer.LinkDiagram.IsRelativeGrading`. -/
theorem isRelativeGrading_iff_linkDiagram (D : LinkDiagram) (e : D.Component ≃ Fin r)
    (comp : Fin D.k → Fin r) (hw : ∀ i, e (D.componentOfW i) = comp i)
    (hz : ∀ i, e (D.componentOfZ i) = comp i) (M : D.Generator → ℤ) (A : D.Generator → Fin r → ℚ) :
    IsRelativeGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w D.z comp M A ↔
      D.IsRelativeGrading M fun x κ => A x (e κ) := by
  classical
  have hsum : ∀ (nw nz : Fin D.k → ℤ) (κ : D.Component),
      ((D.alexanderDifference nw nz κ : ℤ) : ℚ) = ∑ i with comp i = e κ, ((nz i : ℚ) - nw i) := by
    intro nw nz κ
    have h1 : ∀ i, D.componentOfW i = κ ↔ comp i = e κ := fun i => by
      rw [← hw i, e.apply_eq_iff_eq]
    have h2 : ∀ i, D.componentOfZ i = κ ↔ comp i = e κ := fun i => by
      rw [← hz i, e.apply_eq_iff_eq]
    simp [LinkDiagram.alexanderDifference, h1, h2, Finset.sum_sub_distrib]
  constructor
  · refine fun h => ⟨?_, fun x y φ nw nz h1 h2 κ => ?_⟩
    · rintro x y m ⟨φ, μ, nw, h1, h2, rfl⟩
      obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain φ
      exact (h x y φ μ nw _ h1 h2 fun i => (hf _ (D.z_notMem i) _).2 rfl).1
    · obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses φ).exists
      rw [hsum]
      exact (h x y φ μ nw nz hμ h1 h2).2 (e κ)
  · refine fun h x y φ μ nw nz h1 h2 h3 => ⟨h.maslov_sub x y _ ⟨φ, μ, nw, h1, h2, rfl⟩, fun j => ?_⟩
    obtain ⟨κ, rfl⟩ := e.surjective j
    rw [← hsum]
    exact h.alexander_sub x y φ nw nz h2 h3 κ

end Abstract

/-! ### Grid diagrams -/

section Grid

open FloerAnalysis FloerAnalysis.Link

variable {n r : ℕ}

/-- Value (every grid diagram of every link).  On the torus diagram of a grid diagram, with one
pair of basepoints in every column, the Maslov and Alexander functions of Manolescu, Ozsváth,
Szabó and Thurston are relative gradings. -/
theorem isRelativeGrading_grid (G : Grid.Diagram n) (hn : n ≠ 0) (e : G.Component ≃ Fin r) :
    IsRelativeGrading (Set.range ∘ Grid.horizontal n) (Set.range ∘ Grid.vertical n)
      (Grid.whitePoint G) (fun i => Grid.squareCentre n i (G.X i)) (fun i => e (G.comp i))
      (gridMaslov G) (gridAlexander G e) := by
  have h := isRelativeGrading_gridPointed G hn (fun x y φ μ f hμ hf =>
    (Grid.torusDiagram G hn).maslovIndex_eq_measures (Grid.gridGenerators n x)
      (Grid.gridGenerators n y) hμ hf) e
  exact fun x y φ μ nw nz h1 h2 h3 => ⟨h.1 x y φ μ nw h1 h2,
    fun j => h.2 x y φ j nw nz (fun i _ => h2 i) fun i _ => h3 i⟩

/-- Value (every grid diagram of every link).  On the torus diagram of a grid diagram the relative
gradings are exactly the Maslov and Alexander functions of Manolescu, Ozsváth, Szabó and Thurston
up to one constant for `M` and one for every component for `A`. -/
theorem isRelativeGrading_grid_iff (G : Grid.Diagram n) (hn : n ≠ 0) (e : G.Component ≃ Fin r)
    (M : ↥(torus (Set.range ∘ Grid.horizontal n) ∩ torus (Set.range ∘ Grid.vertical n)) → ℤ)
    (A : ↥(torus (Set.range ∘ Grid.horizontal n) ∩ torus (Set.range ∘ Grid.vertical n)) →
      Fin r → ℚ) :
    IsRelativeGrading (Set.range ∘ Grid.horizontal n) (Set.range ∘ Grid.vertical n)
        (Grid.whitePoint G) (fun i => Grid.squareCentre n i (G.X i)) (fun i => e (G.comp i)) M A ↔
      ∃ (m : ℤ) (c : Fin r → ℚ), M = (fun x => gridMaslov G x + m) ∧
        A = fun x => gridAlexander G e x + c := by
  have h0 := isRelativeGrading_grid G hn e
  constructor
  · intro h
    have key : ∀ x y : Grid.State n,
        M (Grid.gridGenerators n x) - gridMaslov G (Grid.gridGenerators n x) =
          M (Grid.gridGenerators n y) - gridMaslov G (Grid.gridGenerators n y) ∧
        A (Grid.gridGenerators n x) - gridAlexander G e (Grid.gridGenerators n x) =
          A (Grid.gridGenerators n y) - gridAlexander G e (Grid.gridGenerators n y) := by
      intro x y
      have := Grid.eq_of_forall_emptyRect (fun x : Equiv.Perm (Fin n) =>
        (M (Grid.gridGenerators n x) - gridMaslov G (Grid.gridGenerators n x),
          A (Grid.gridGenerators n x) - gridAlexander G e (Grid.gridGenerators n x)))
        (fun ρ => ?_) x y
      · exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
      · obtain ⟨φ, -⟩ := Grid.exists_class_vanishing_outside ρ
        obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex
          (Grid.torusDiagram G hn).isCurveFamily_lower (Grid.torusDiagram G hn).isCurveFamily_upper
          (Grid.torusDiagram G hn).crosses φ).exists
        obtain ⟨f, hf⟩ := exists_isDomain φ
        have hw := fun i => (hf _ (Grid.squareCentre_notMem i (G.O i)) _).2 rfl
        have hz := fun i => (hf _ (Grid.squareCentre_notMem i (G.X i)) _).2 rfl
        obtain ⟨h1, h2⟩ := h _ _ φ μ _ _ hμ hw hz
        obtain ⟨h3, h4⟩ := h0 _ _ φ μ _ _ hμ hw hz
        refine Prod.ext ?_ (funext fun j => ?_)
        · change M (Grid.gridGenerators n ρ.src) - gridMaslov G (Grid.gridGenerators n ρ.src) =
            M (Grid.gridGenerators n ρ.tgt) - gridMaslov G (Grid.gridGenerators n ρ.tgt)
          linarith
        · change A (Grid.gridGenerators n ρ.src) j -
              gridAlexander G e (Grid.gridGenerators n ρ.src) j =
            A (Grid.gridGenerators n ρ.tgt) j - gridAlexander G e (Grid.gridGenerators n ρ.tgt) j
          linarith [h2 j, h4 j]
    refine ⟨M (Grid.gridGenerators n 1) - gridMaslov G (Grid.gridGenerators n 1),
      A (Grid.gridGenerators n 1) - gridAlexander G e (Grid.gridGenerators n 1),
      funext fun p => ?_, funext fun p => ?_⟩
    · obtain ⟨x, rfl⟩ := (Grid.gridGenerators n).surjective p
      rw [← (key x 1).1, add_sub_cancel]
    · obtain ⟨x, rfl⟩ := (Grid.gridGenerators n).surjective p
      rw [← (key x 1).2, add_sub_cancel]
  · rintro ⟨m, c, rfl, rfl⟩
    exact isRelativeGrading_add_const h0 m c

end Grid

/-! ### The hat homology of grid diagrams -/

section GridEuler

open AddMonoidAlgebra FloerAnalysis.Link
open FloerAnalysis.Grid (horizontal vertical whitePoint squareCentre gridGenerators)

variable {n : ℕ} {J : ℝ → ∀ p : SymmetricProductSpace AngleTorus n,
  TangentSpace 𝓘(ℝ, Fin n → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) p}

/-- On the torus diagram of a grid diagram the Euler characteristic of the hat homology is the
signed count of the states. -/
theorem gradedEulerChar_grid {r : ℕ} (G : Grid.Diagram n) (hn : n ≠ 0) (e : G.Component ≃ Fin r)
    (hsq : hatDifferential (Set.range ∘ horizontal n) (Set.range ∘ vertical n) (whitePoint G)
          (fun i => squareCentre n i (G.X i)) J ∘ₗ
        hatDifferential (Set.range ∘ horizontal n) (Set.range ∘ vertical n) (whitePoint G)
          (fun i => squareCentre n i (G.X i)) J = 0) :
    Module.gradedEulerChar (ZMod 2)
        (fun m s => hatHomology J (isRelativeGrading_grid G hn e) m s) =
      ∑ x : Grid.State n, single (fun j => G.alexander x (e.symm j))
        ((G.maslov x).negOnePow : ℤ) := by
  have : Fintype ↥(torus (Set.range ∘ horizontal n) ∩ torus (Set.range ∘ vertical n)) :=
    Fintype.ofEquiv _ (gridGenerators n)
  rw [gradedEulerChar_eq_sum_generators (isRelativeGrading_grid G hn e) hsq,
    finsum_eq_sum_of_fintype, ← (gridGenerators n).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show gridAlexander G e (gridGenerators n x) = fun j => G.alexander x (e.symm j) from
    funext fun j => by simp only [gridAlexander, Equiv.symm_apply_apply]]
  simp only [gridMaslov, Equiv.symm_apply_apply]

/-- Value (every grid diagram of every knot).  On the torus diagram of a grid diagram with `n`
columns of a knot with Alexander polynomial `Δ`, the Euler characteristic of the hat homology is
`(1 - t⁻¹)^(n - 1) · Δ` up to sign, whenever the hat differential has square zero, as it does for a
generic path. -/
theorem exists_gradedEulerChar_grid_knot {G : Grid.Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hG : G.Presents K)
    (hn : n ≠ 0) (e : G.Component ≃ Fin 1) {Δ : AddMonoidAlgebra ℤ (Fin 1 → ℚ)}
    (hΔ : K.IsSymmetrizedAlexanderPolynomial Δ)
    (hsq : hatDifferential (Set.range ∘ horizontal n) (Set.range ∘ vertical n) (whitePoint G)
          (fun i => squareCentre n i (G.X i)) J ∘ₗ
        hatDifferential (Set.range ∘ horizontal n) (Set.range ∘ vertical n) (whitePoint G)
          (fun i => squareCentre n i (G.X i)) J = 0) :
    ∃ ε : ℤˣ, Module.gradedEulerChar (ZMod 2)
        (fun m s => hatHomology J (isRelativeGrading_grid G hn e) m s) =
      (ε : ℤ) • ((1 - single (fun _ => -1) 1) ^ (n - 1) * Δ) := by
  have hcomp : ∀ a b, G.comp a = G.comp b := fun a b =>
    (Fintype.card_le_one_iff_subsingleton.1 hG.card_eq.le).elim _ _
  obtain ⟨i, -⟩ := Quotient.exists_rep (e.symm 0)
  obtain ⟨Δ₁, hΔ₁, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  obtain ⟨D, o, hD⟩ := _root_.Diagram.PD.exists_isDiagramOfSphere_link K
  have hS : Grid.IsSignFunction (ZMod 2) (fun _ : Grid.EmptyRectB n => (1 : ℤˣ)) := Or.inl rfl
  obtain ⟨ε, hε⟩ := Grid.Diagram.exists_mapDomain_gradedEulerChar_eq_symmetrizedAlexander K G hG i D
    o hD (ZMod 2) hS
  obtain ⟨ε', hε'⟩ := exists_eq_smul_mapDomain_normalized hΔ₁ hΔ
  rw [LinkPoly.symmetrizedAlexander_eq_mapDomain_of_isDiagramOfSphere hD hΔ₁] at hε
  have h1 : (Module.gradedEulerChar (ZMod 2) fun d s : ℤ =>
      G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (s : ℚ)) = (ε : ℤ) • Δ₁ := by
    refine mapDomain_injective (fun a b h => by simpa using h) (hε.trans ?_)
    change (ε : ℤ) • mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ)) Δ₁ =
      mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ)) _
    rw [map_zsmul]
  have h2 := G.gradedEulerChar_gridHomology_singleton_mul hcomp i (ZMod 2) hS
  let ψ : ℤ →+ (Fin 1 → ℚ) :=
    { toFun := fun s _ => (s : ℚ)
      map_zero' := by funext _; simp
      map_add' := fun a b => by funext _; simp }
  have hT : ∀ m : ℤ, mapDomainRingHom ℤ ψ (LaurentPolynomial.T m) = single (ψ m) 1 := fun m =>
    mapDomain_single
  replace hε' : mapDomainRingHom ℤ ψ Δ₁ = (ε' : ℤ) • Δ := hε'
  replace h2 := congrArg (mapDomainRingHom ℤ ψ) h2
  rw [h1, map_mul, map_pow, map_sub, map_one, map_zsmul, hε', hT, Grid.Diagram.stateSum,
    map_sum] at h2
  rw [gradedEulerChar_grid G hn e hsq]
  refine ⟨ε * ε', Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (h2.symm.trans ?_)⟩
  · rw [map_zsmul, hT, smul_single, smul_eq_mul, mul_one]
    congr 1
    exact funext fun j => G.alexander_eq_totalAlexander hcomp x _
  · have h4 : ψ (-1) = fun _ => -1 := funext fun j => by simp [ψ]
    rw [h4, smul_smul, ← Units.val_mul, smul_mul_assoc, mul_comm Δ]

end GridEuler

/-! ### The grid diagram of the Hopf link -/

section GridHopf

open AddMonoidAlgebra FloerAnalysis.Link Grid.Diagram
open FloerAnalysis.Grid (horizontal vertical whitePoint squareCentre gridGenerators)

/-- The Alexander multi-grading of a state of the grid diagram of the Hopf link with four columns,
the components being numbered by the columns `0` and `1`. -/
def hopfAlexander (x : Equiv.Perm (Fin 4)) (j : Fin 2) : ℚ :=
  hopfFour.alexander x (hopfFour.comp (![0, 1] j))

set_option maxRecDepth 100000 in
/-- The multi-gradings that occur. -/
theorem exists_hopfAlexander_eq : ∀ x : Equiv.Perm (Fin 4), ∃ p : Fin 3 × Fin 3,
    hopfAlexander x = ![(1 / 2 : ℚ) - p.1, (1 / 2 : ℚ) - p.2] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The signed numbers of states in these multi-gradings. -/
theorem sum_negOnePow_hopfFour : ∀ p : Fin 3 × Fin 3,
    (∑ x : Equiv.Perm (Fin 4) with hopfAlexander x = ![(1 / 2 : ℚ) - p.1, (1 / 2 : ℚ) - p.2],
      ((hopfFour.maslov x).negOnePow : ℤ)) = -(![1, -2, 1] p.1 * ![1, -2, 1] p.2) := by
  decide +kernel

/-- The signed count of the states of the grid diagram of the Hopf link. -/
theorem sum_single_hopfAlexander :
    ∑ x : Equiv.Perm (Fin 4), single (hopfAlexander x) ((hopfFour.maslov x).negOnePow : ℤ) =
      -∏ j : Fin 2, ((1 - single (Pi.single j (-1)) 1) *
        (single (Pi.single j (1 / 2)) 1 - single (Pi.single j (-1 / 2)) 1)) := by
  have h1 : ∀ j : Fin 2, ((1 - single (Pi.single j (-1)) 1) *
      (single (Pi.single j (1 / 2)) 1 - single (Pi.single j (-1 / 2)) 1) :
        AddMonoidAlgebra ℤ (Fin 2 → ℚ)) =
      ∑ i : Fin 3, single (Pi.single j (1 / 2 - (i : ℚ))) (![1, -2, 1] i) := fun j => by
    have h2 : ∀ v : Fin 2 → ℚ, (single v (-2) : AddMonoidAlgebra ℤ (Fin 2 → ℚ)) =
        -single v 1 - single v 1 := fun v => by rw [← single_neg, ← single_sub]; rfl
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, single_mul_single, single_mul_single,
      ← Pi.single_add, ← Pi.single_add, mul_one, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, h2]
    norm_num
    abel
  have h2 : ∀ p : Fin 3 × Fin 3,
      (Pi.single 0 ((1 / 2 : ℚ) - p.1) + Pi.single 1 ((1 / 2 : ℚ) - p.2) : Fin 2 → ℚ) =
        ![(1 / 2 : ℚ) - p.1, (1 / 2 : ℚ) - p.2] := fun p => by
    ext j
    fin_cases j <;> simp
  rw [Fin.prod_univ_two, h1, h1, Finset.sum_mul_sum, ← Finset.sum_product',
    Finset.univ_product_univ, ← Finset.sum_neg_distrib]
  choose q hq using exists_hopfAlexander_eq
  rw [← Finset.sum_fiberwise Finset.univ q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [single_mul_single, h2, ← single_neg, ← sum_negOnePow_hopfFour]
  have h3 : ∀ x, q x = p ↔ hopfAlexander x = ![(1 / 2 : ℚ) - p.1, (1 / 2 : ℚ) - p.2] := fun x => by
    refine ⟨fun h => h ▸ hq x, fun h => ?_⟩
    have h4 := (hq x).symm.trans h
    have h5 := congrFun h4 0
    have h6 := congrFun h4 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_right_inj, Nat.cast_inj] at h5 h6
    exact Prod.ext (Fin.ext h5) (Fin.ext h6)
  simp only [h3]
  refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_)
    (map_sum (singleAddHom ![(1 / 2 : ℚ) - p.1, (1 / 2 : ℚ) - p.2]) _ _).symm
  rw [(Finset.mem_filter.1 hx).2]
  rfl

/-- Value (a link with two components and two pairs of basepoints on each).  The grid diagram with
four columns whose `O`s and `X`s lie in the rows `i` and `i + 2` presents the Hopf link, whose
Alexander polynomial is `1`.  On its torus diagram the Euler characteristic of the hat homology is
minus the product over the two components of `(1 - t_j⁻¹) (t_j^(1/2) - t_j^(-1/2))`, for a path as
in `exists_gradedEulerChar_grid_knot`. -/
theorem gradedEulerChar_grid_hopf (e : hopfFour.Component ≃ Fin 2)
    (he : ∀ j, e (hopfFour.comp (![0, 1] j)) = j)
    {J : ℝ → ∀ p : SymmetricProductSpace AngleTorus 4,
      TangentSpace 𝓘(ℝ, Fin 4 → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℂ) p}
    (hsq : hatDifferential (Set.range ∘ horizontal 4) (Set.range ∘ vertical 4) (whitePoint hopfFour)
          (fun i => squareCentre 4 i (hopfFour.X i)) J ∘ₗ
        hatDifferential (Set.range ∘ horizontal 4) (Set.range ∘ vertical 4) (whitePoint hopfFour)
          (fun i => squareCentre 4 i (hopfFour.X i)) J = 0) :
    Module.gradedEulerChar (ZMod 2)
        (fun m s => hatHomology J (isRelativeGrading_grid hopfFour four_ne_zero e) m s) =
      -∏ j : Fin 2, ((1 - single (Pi.single j (-1)) 1) *
        (single (Pi.single j (1 / 2)) 1 - single (Pi.single j (-1 / 2)) 1)) := by
  have h1 : ∀ j, e.symm j = hopfFour.comp (![0, 1] j) := fun j => by
    rw [← he j, e.symm_apply_apply, he]
  rw [gradedEulerChar_grid hopfFour four_ne_zero e hsq]
  simp only [h1]
  exact sum_single_hopfAlexander

end GridHopf

/-! ### A diagram without curves -/

section NoCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {k r : ℕ} {a b : Fin 0 → Set S} {w z : Fin k → S} {comp : Fin k → Fin r}

/-- Value (the smallest diagram).  With no curves there is one generator, and all functions are
relative gradings. -/
theorem isRelativeGrading_genus_zero (M : ↥(torus a ∩ torus b) → ℤ)
    (A : ↥(torus a ∩ torus b) → Fin r → ℚ) : IsRelativeGrading a b w z comp M A := by
  obtain ⟨hU⟩ := PointModel.nonempty_unique_torus_inter a b
  intro x y φ μ nw nz h1 h2 h3
  rw [Subsingleton.elim x y, sub_self, (PointModel.hasClassMaslovIndex_iff _ a b φ μ).1 h1]
  simp [fun i => (PointModel.hasClassMultiplicity_iff _ a b (w i) φ (nw i)).1 (h2 i),
    fun i => (PointModel.hasClassMultiplicity_iff _ a b (z i) φ (nz i)).1 (h3 i)]

/-- Value (the smallest diagram).  With no curves the hat homology has dimension one in the bidegree
of the generator and is zero in all others. -/
theorem finrank_hatHomology_genus_zero (J : ℝ → ∀ x : SymmetricProductSpace S 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)
    {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin r → ℚ}
    (h : IsRelativeGrading a b w z comp M A) (x : ↥(torus a ∩ torus b)) (e : ℤ) (s : Fin r → ℚ) :
    Module.finrank (ZMod 2) (hatHomology J h e s) = if M x = e ∧ A x = s then 1 else 0 := by
  obtain ⟨hU⟩ := LinkComplexSanity.generators_genus_zero_unique a b
  have h0 : hatDifferential a b w z J = 0 :=
    (hatDifferential_eq_hatFloerDifferential a b w z J).trans
      (LinkComplexSanity.hatFloerDifferential_of_subsingleton _ a b w z J)
  rw [finrank_hatHomology_of_eq_zero h0]
  split_ifs with h
  · have : Unique {y // M y = e ∧ A y = s} :=
      ⟨⟨⟨x, h⟩⟩, fun y => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Nat.card_unique
  · have : IsEmpty {y // M y = e ∧ A y = s} :=
      ⟨fun y => h (Subsingleton.elim x y.1 ▸ y.2)⟩
    exact Nat.card_of_isEmpty

end NoCurves

/-! ### Two great circles on the Riemann sphere -/

section Sphere

open SphereMaslov TwoCircles

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface
  SphereMaslov.powerCharted SphereMaslov.power_isManifold SphereMaslov.power_isManifold_real

variable {w z : Fin 2 → ℂ}

/-- Value (a knot with two pairs of basepoints).  On the diagram of the unknot the relative
gradings are the functions that at `-1` are one less than at `1`. -/
theorem isRelativeGrading_sphere_unknot_iff (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (hz₀ : InBigon 2 (z 0)) (hz₁ : InBigon 1 (z 1))
    (M : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → ℤ)
    (A : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → Fin 1 → ℚ) :
    IsRelativeGrading realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z)
        (fun _ => (0 : Fin 1)) M A ↔
      M left = M right - 1 ∧ A left 0 = A right 0 - 1 := by
  constructor
  · intro h
    obtain ⟨φ, hμ, hn⟩ := exists_bigon (Or.inl rfl)
    obtain ⟨h1, h2⟩ := h _ _ φ 1 ![1, 0] ![0, 0] hμ
      (Fin.forall_fin_two.2 ⟨hn _ _ hw₀, hn _ _ hw₁⟩)
      (Fin.forall_fin_two.2 ⟨hn _ _ hz₀, hn _ _ hz₁⟩)
    have h2 := h2 0
    simp at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hM, hA⟩ x y φ μ nw nz hμ hw hz
    obtain ⟨n, h1, h2, h3⟩ := exists_numbers x y φ
    have hA' : ∀ x, A x 0 = A right 0 + (M x - M right : ℤ) := fun x => by
      rcases eq_left_or_eq_right x with rfl | rfl
      · rw [hA, hM]
        push_cast
        ring
      · simp
    have h4 := h3 M hM
    have h5 := h1 μ hμ
    have h6 := h2 _ _ hw₀ _ (hw 0)
    have h7 := h2 _ _ hw₁ _ (hw 1)
    have h8 := h2 _ _ hz₀ _ (hz 0)
    have h9 := h2 _ _ hz₁ _ (hz 1)
    rw [Fin.sum_univ_four] at h5
    refine ⟨by rw [Fin.sum_univ_two]; omega, fun j => ?_⟩
    rw [Subsingleton.elim j 0, hA' x, hA' y, Finset.filter_true_of_mem fun _ _ => rfl,
      Fin.sum_univ_two]
    have h10 : M x - M right - (M y - M right) = nz 0 - nw 0 + (nz 1 - nw 1) := by omega
    rw [add_sub_add_left_eq_sub]
    exact_mod_cast h10

/-- Non-example. With the four basepoints in the four bigons the two circles are a diagram of a
knot, and no multi-grading exists when the two pairs of basepoints are numbered as two
components. -/
theorem not_isRelativeGrading_id (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (hz₀ : InBigon 2 (z 0)) (hz₁ : InBigon 1 (z 1))
    (M : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → ℤ)
    (A : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → Fin 2 → ℚ) :
    ¬ IsRelativeGrading realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) id M A := by
  intro h
  obtain ⟨φ, hφ, hn⟩ := exists_bigon (i := 0) (Or.inl rfl)
  obtain ⟨ψ, hψ, hm⟩ := exists_bigon (i := 3) (Or.inr rfl)
  have h0 := (h _ _ φ 1 ![1, 0] ![0, 0] hφ (Fin.forall_fin_two.2 ⟨hn 0 _ hw₀, hn 3 _ hw₁⟩)
    (Fin.forall_fin_two.2 ⟨hn 2 _ hz₀, hn 1 _ hz₁⟩)).2 0
  have h1 := (h _ _ ψ 1 ![0, 1] ![0, 0] hψ (Fin.forall_fin_two.2 ⟨hm 0 _ hw₀, hm 3 _ hw₁⟩)
    (Fin.forall_fin_two.2 ⟨hm 2 _ hz₀, hm 1 _ hz₁⟩)).2 0
  rw [h0] at h1
  simp [Finset.sum_filter] at h1

/-- Value (a link with two components).  On the diagram of the unlink the relative gradings are
the functions `M` that at `-1` are one less than at `1` and the constant functions `A`. -/
theorem isRelativeGrading_sphere_unlink_iff (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (hz₀ : InBigon 0 (z 0)) (hz₁ : InBigon 3 (z 1))
    (M : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → ℤ)
    (A : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → Fin 2 → ℚ) :
    IsRelativeGrading realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) id M A ↔
      M left = M right - 1 ∧ A left = A right := by
  constructor
  · intro h
    obtain ⟨φ, hμ, hn⟩ := exists_bigon (Or.inl rfl)
    obtain ⟨h1, h2⟩ := h _ _ φ 1 ![1, 0] ![1, 0] hμ
      (Fin.forall_fin_two.2 ⟨hn _ _ hw₀, hn _ _ hw₁⟩)
      (Fin.forall_fin_two.2 ⟨hn _ _ hz₀, hn _ _ hz₁⟩)
    refine ⟨by simp at h1; linarith, funext fun j => sub_eq_zero.1 ?_⟩
    rw [h2 j]
    simp
  · rintro ⟨hM, hA⟩ x y φ μ nw nz hμ hw hz
    obtain ⟨n, h1, h2, h3⟩ := exists_numbers x y φ
    have hA' : ∀ x, A x = A right := fun x => (eq_left_or_eq_right x).elim (· ▸ hA) (· ▸ rfl)
    have h4 := h3 M hM
    have h5 := h1 μ hμ
    have h6 := h2 _ _ hw₀ _ (hw 0)
    have h7 := h2 _ _ hw₁ _ (hw 1)
    have h8 := h2 _ _ hz₀ _ (hz 0)
    have h9 := h2 _ _ hz₁ _ (hz 1)
    rw [Fin.sum_univ_four] at h5
    refine ⟨by rw [Fin.sum_univ_two]; omega, fun j => ?_⟩
    rw [hA' x, hA' y, sub_self, Finset.sum_eq_zero]
    intro i _
    fin_cases i
    exacts [by simp [h6, h8], by simp [h7, h9]]

/-- Value (any basepoints off the circles).  The disks of index one from `1` to `-1` are the bigons
`1` and `2`: the hat differential counts those that contain no `w_m` and no `z_m`. -/
theorem hatDifferential_right {k : ℕ} {w z : Fin k → ℂ} {f g : Fin k → Fin 4}
    (hw : ∀ m, InBigon (f m) (w m)) (hz : ∀ m, InBigon (g m) (z m)) :
    hatDifferential realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) symJ
        (Finsupp.single right 1) =
      Finsupp.single left ((if ∀ m, f m ≠ 1 ∧ g m ≠ 1 then 1 else 0) +
        if ∀ m, f m ≠ 2 ∧ g m ≠ 2 then 1 else 0) := by
  unfold hatDifferential
  rw [Finsupp.linearCombination_single, one_smul, finsum_eq_single _ left]
  · exact congrArg _ (hatCount_right_left hw hz)
  · intro y hy
    obtain rfl := (eq_left_or_eq_right y).resolve_left hy
    rw [Finsupp.single_eq_zero]
    exact hatCount_self (w := w) (z := z) right

/-- Value (any basepoints off the circles).  The disks of index one from `-1` to `1` are the bigons
`0` and `3`. -/
theorem hatDifferential_left {k : ℕ} {w z : Fin k → ℂ} {f g : Fin k → Fin 4}
    (hw : ∀ m, InBigon (f m) (w m)) (hz : ∀ m, InBigon (g m) (z m)) :
    hatDifferential realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) symJ
        (Finsupp.single left 1) =
      Finsupp.single right ((if ∀ m, f m ≠ 0 ∧ g m ≠ 0 then 1 else 0) +
        if ∀ m, f m ≠ 3 ∧ g m ≠ 3 then 1 else 0) := by
  unfold hatDifferential
  rw [Finsupp.linearCombination_single, one_smul, finsum_eq_single _ right]
  · exact congrArg _ (hatCount_left_right hw hz)
  · intro y hy
    obtain rfl := (eq_left_or_eq_right y).resolve_right hy
    rw [Finsupp.single_eq_zero]
    exact hatCount_self (w := w) (z := z) left

/-- Value. On the diagrams of the unknot and of the unlink the hat differential is zero: of the two
disks from one generator to the other both meet a basepoint, or none does and they cancel. -/
theorem hatDifferential_sphere (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (hz : InBigon 2 (z 0) ∧ InBigon 1 (z 1) ∨ InBigon 0 (z 0) ∧ InBigon 3 (z 1)) :
    hatDifferential realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) symJ = 0 := by
  have hw : ∀ m, InBigon (![0, 3] m) (w m) := Fin.forall_fin_two.2 ⟨hw₀, hw₁⟩
  obtain ⟨g, hg, hz⟩ : ∃ g : Fin 2 → Fin 4, (g = ![2, 1] ∨ g = ![0, 3]) ∧
      ∀ m, InBigon (g m) (z m) := hz.elim
    (fun h => ⟨_, Or.inl rfl, Fin.forall_fin_two.2 h⟩)
    fun h => ⟨_, Or.inr rfl, Fin.forall_fin_two.2 h⟩
  refine Finsupp.lhom_ext fun x c => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.zero_apply]
  refine smul_eq_zero_of_right c ?_
  rcases eq_left_or_eq_right x with rfl | rfl
  · rw [hatDifferential_left hw hz, Finsupp.single_eq_zero]
    rcases hg with rfl | rfl <;> decide
  · rw [hatDifferential_right hw hz, Finsupp.single_eq_zero]
    rcases hg with rfl | rfl <;> decide

/-- Value (the unknot and the unlink).  The hat homology of the two circles has one dimension for
each of the two generators. -/
theorem finrank_hatHomology_sphere {r : ℕ} {comp : Fin 2 → Fin r} (hw₀ : InBigon 0 (w 0))
    (hw₁ : InBigon 3 (w 1))
    (hz : InBigon 2 (z 0) ∧ InBigon 1 (z 1) ∨ InBigon 0 (z 0) ∧ InBigon 3 (z 1))
    {M : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → ℤ}
    {A : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → Fin r → ℚ}
    (h : IsRelativeGrading realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) comp M A)
    (e : ℤ) (s : Fin r → ℚ) :
    Module.finrank (ZMod 2) (hatHomology symJ h e s) =
      (if M right = e ∧ A right = s then 1 else 0) + if M left = e ∧ A left = s then 1 else 0 := by
  classical
  let _ : Fintype ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) :=
    ⟨{right, left}, fun x => by simpa [or_comm] using eq_left_or_eq_right x⟩
  rw [finrank_hatHomology_of_eq_zero (hatDifferential_sphere hw₀ hw₁ hz), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  change (Finset.filter _ {right, left}).card = _
  rw [Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp [left_ne_right.symm]

end Sphere

/-! ### The bigon of a line and a circle in the plane -/

section Bigon

open PlaneBigon

variable {k r : ℕ} {w z : Fin k → ℂ} {comp : Fin k → Fin r}

open Classical in
/-- Value (one bigon and any basepoints).  The real axis and the unit circle without `-i` bound one
bigon in the plane.  From the corner `-1` to the corner `1` the Maslov grading drops by one, less
two for every `w_i` in the bigon, and the Alexander grading of a component by the number of its
`z_i` in the bigon less that of its `w_i`. -/
theorem isRelativeGrading_bigon_iff (hw : ∀ i, OffCurves (w i)) (hz : ∀ i, OffCurves (z i))
    (M : ↥(torus line ∩ torus arc) → ℤ) (A : ↥(torus line ∩ torus arc) → Fin r → ℚ) :
    IsRelativeGrading line arc w z comp M A ↔
      M left - M right = 1 - 2 * (∑ i, if InBigon (w i) then 1 else 0) ∧
        ∀ j, A left j - A right j = ∑ i with comp i = j,
          ((if InBigon (z i) then 1 else 0) - if InBigon (w i) then 1 else 0) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h left right bigon 1 _ _ ((isMaslovIndex_bigon_iff 1).2 rfl)
      (fun i => (isClassMultiplicity_bigon_iff (hw i) _).2 rfl)
      fun i => (isClassMultiplicity_bigon_iff (hz i) _).2 rfl
    exact ⟨h1, fun j => (h2 j).trans (by push_cast; rfl)⟩
  · rintro ⟨hM, hA⟩ x y φ μ nw nz h1 h2 h3
    obtain ⟨hμ, hn⟩ := eq_grade_sub_grade x y φ
    have h5 : ∀ i, nw i = (grade x - grade y) * if InBigon (w i) then 1 else 0 := fun i => by
      rw [hn _ (hw i) _ (h2 i), mul_ite, mul_one, mul_zero]
    have h6 : ∀ i, nz i = (grade x - grade y) * if InBigon (z i) then 1 else 0 := fun i => by
      rw [hn _ (hz i) _ (h3 i), mul_ite, mul_one, mul_zero]
    have hx : ∀ x, M x = M right + grade x * (M left - M right) ∧
        ∀ j, A x j = A right j + grade x * (A left j - A right j) := fun x => by
      rcases eq_left_or_eq_right x with rfl | rfl <;> simp [grade_left, grade_right]
    refine ⟨?_, fun j => ?_⟩
    · rw [(hx x).1, (hx y).1, hM, hμ μ h1]
      simp only [h5, ← Finset.mul_sum]
      ring
    · rw [(hx x).2, (hx y).2, hA]
      simp only [h5, h6, Int.cast_mul, ← mul_sub, ← Finset.mul_sum]
      push_cast
      ring

open Classical in
/-- Value (one bigon and any basepoints).  When the bigon contains no basepoint, its corner `1` is
the boundary of the corner `-1`, one grading higher, and the hat homology is zero.  When it contains
some `w_i` or some `z_i`, the hat homology has one dimension for each of the two corners. -/
theorem finrank_hatHomology_bigon (hw : ∀ i, OffCurves (w i)) (hz : ∀ i, OffCurves (z i))
    {M : ↥(torus line ∩ torus arc) → ℤ} {A : ↥(torus line ∩ torus arc) → Fin r → ℚ}
    (h : IsRelativeGrading line arc w z comp M A) (e : ℤ) (s : Fin r → ℚ) :
    Module.finrank (ZMod 2) (hatHomology symJ h e s) =
      if ∃ i, InBigon (w i) ∨ InBigon (z i) then Nat.card {x // M x = e ∧ A x = s} else 0 := by
  have hl : hatDifferential line arc w z symJ (Finsupp.single left 1) =
      Finsupp.single right (if ∃ i, InBigon (w i) ∨ InBigon (z i) then 0 else 1) := by
    unfold hatDifferential
    rw [Finsupp.linearCombination_single, one_smul]
    refine (finsum_single_left fun y φ => FloerAnalysis.IsWFree line arc w φ ∧
      FloerAnalysis.IsWFree line arc z φ).trans ?_
    simp only [isWFree_bigon_iff hw, isWFree_bigon_iff hz, ← not_exists, ← not_or, ← exists_or,
      ite_not]
  have hr : hatDifferential line arc w z symJ (Finsupp.single right 1) = 0 := by
    unfold hatDifferential
    rw [Finsupp.linearCombination_single, one_smul]
    exact finsum_single_right fun y φ => FloerAnalysis.IsWFree line arc w φ ∧
      FloerAnalysis.IsWFree line arc z φ
  have hd : ∀ c, hatDifferential line arc w z symJ c =
      Finsupp.single right (if ∃ i, InBigon (w i) ∨ InBigon (z i) then 0 else c left) := fun c => by
    conv_lhs => rw [eq_smul_add_smul c, map_add, map_smul, map_smul, hl, hr, smul_zero, add_zero,
      Finsupp.smul_single, smul_eq_mul, mul_ite, mul_zero, mul_one]
  split_ifs with h0
  · exact finrank_hatHomology_of_eq_zero (LinearMap.ext fun c => by simp [hd, h0]) h e s
  · obtain ⟨hM, hA⟩ := (isRelativeGrading_bigon_iff hw hz M A).1 h
    simp only [not_exists, not_or] at h0
    simp only [h0, if_false, sub_zero, Finset.sum_const_zero, mul_zero, sub_eq_zero] at hM hA
    refine @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ ?_
    unfold hatHomology
    refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 ?_)
    rintro ⟨c, hc, hc0⟩ -
    have h1 : c left = 0 := by simpa [hd, h0] using hc0
    refine ⟨c right • Finsupp.single left 1, ?_, ?_⟩
    · by_cases h2 : c right = 0
      · rw [h2, zero_smul]
        exact Submodule.zero_mem _
      · obtain ⟨h3, h4⟩ := hc (Finsupp.mem_support_iff.2 h2)
        exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _
          ⟨(eq_add_of_sub_eq' hM).trans (by rw [h3]), (funext hA).trans h4⟩)
    · rw [map_smul, hl, if_neg (by simpa using h0)]
      exact ((eq_smul_add_smul c).trans (by rw [h1, zero_smul, zero_add])).symm

end Bigon

end LinkGradingSanity

end ComparisonTheorems.LinkGrading
