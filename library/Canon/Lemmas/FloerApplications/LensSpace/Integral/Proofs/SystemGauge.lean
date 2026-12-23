/-
Lemmas only: two systems of orientations of a rigid diagram with one basepoint differ by signs of
the generators over every class.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters
import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching

/-!
# The gauge of a system at one basepoint

On a rigid diagram with one basepoint and no further points a class from a generator to itself has
a constant domain, so two systems of orientations agree over it.  The ratio of two systems
multiplies under juxtaposition, so it is a product of signs of the generators over every class,
whatever its multiplicity at the basepoint, and every signed count changes by these signs.

## Main results

* `FarFloer.LensSpace.exists_signs_forall_hasSignRatio`: the signs.
* `FarFloer.LensSpace.exists_signs_diskSign_eq`: the signs of the discs.
* `FarFloer.LensSpace.exists_signs_signedCount_eq_of_one`: the signed counts.
* `FarFloer.LensSpace.exists_equiv_of_signs`: an isomorphism with one complex gives one with the
  other.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Orientation
open FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

variable {D : PointedDiagram} {A : AnalyticData D}

/-- On a rigid diagram with one basepoint two systems agree over every class from a generator to
itself. -/
theorem hasSignRatio_one_of_loop (hk : D.k = 1) (hR : IsRigid D ∅)
    (o o' : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)))
    {x : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) x) :
    HasSignRatio o o' φ 1 := by
  rcases Nat.eq_zero_or_pos D.d with hd | hd
  · have : IsEmpty (Fin D.d) := by rw [hd]; infer_instance
    have : Subsingleton (SymmetricProductSpace D.Surface D.d) :=
      SymmetricProductSpace.mk_surjective.subsingleton
    have hself : FloerAnalysis.juxtapose φ φ = φ := by
      induction FloerAnalysis.juxtapose φ φ using Quot.ind with
      | mk a =>
        induction φ using Quot.ind with
        | mk b => exact congrArg (Quot.mk _) (Subsingleton.elim a b)
    obtain ⟨ε, hε⟩ := exists_pointedSignRatio o o' φ
    have hεε := pointedSignRatio_juxtapose o o' hε hε
    rw [hself] at hεε
    rwa [pointedSignRatio_unique o o' hε hεε, Int.units_mul_self] at hε
  have := NeZero.mk hd.ne'
  have := compactSpace_symmetricProduct D
  obtain ⟨χ, hχ, -, hloop⟩ := exists_ratio_character D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper (fun _ hJ => isTamedPath_of_isPath hJ)
    (fun J₀ h₀ J₁ h₁ => by
      obtain ⟨K, hK, hK0, hK1, hKs⟩ := A.toNearlySymmetricData.exists_joiningFamily h₀ h₁
      exact ⟨fun τ => K (2 * τ - 1), fun τ _ => hK _,
        (continuousOn_smoothFamily isOpen_univ hKs).comp (by fun_prop) (mapsTo_univ _ _),
        hK0 _ (by norm_num), hK1 _ (by norm_num)⟩)
    A.toNearlySymmetricData.isPath_complexStructurePath (fun _ _ _ => rfl) o o'
  obtain ⟨f, hf⟩ := exists_isDomain φ
  set n := f (D.w ⟨0, by omega⟩)
  have hw : ∀ p ∈ range D.w, f p = n := by
    rintro _ ⟨i, rfl⟩
    exact congrArg (fun j => f (D.w j)) (Fin.ext (by omega))
  have hconst : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = n := fun p hp => by
    have := hR.eq_zero _ (hf.isPeriodicDomain_sub_const (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) hw) (fun q hq => absurd hq (Finset.notMem_empty q)) p hp
    exact sub_eq_zero.1 this
  exact hloop x φ f n hf hconst ▸ hχ φ

variable (hk : D.k = 1) (hR : IsRigid D ∅)
  (o o' : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))

include hk hR in
/-- **Two systems** on a rigid diagram with one basepoint differ by signs of the generators. -/
theorem exists_signs_forall_hasSignRatio :
    ∃ s : D.Generator → ℤˣ, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y), HasSignRatio o o' φ (s x * s y) := by
  let st := joinedSetoid (range ∘ D.lower) (range ∘ D.upper)
  let root : D.Generator → D.Generator := fun x => (Quotient.mk st x).out
  have hroot : ∀ x : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (root x : SymmetricProductSpace D.Surface D.d) x) := fun x =>
    Quotient.mk_out (s := st) x
  choose s hs using fun x : D.Generator => exists_pointedSignRatio o o' ((hroot x).some)
  refine ⟨s, fun x y φ => ?_⟩
  -- classes with the same ends have the same ratio
  have hsame : ∀ {u v : D.Generator}
      (ρ ρ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (u : SymmetricProductSpace D.Surface D.d) v) {e e' : ℤˣ},
      HasSignRatio o o' ρ e → HasSignRatio o o' ρ' e' → e = e' := fun {u v} ρ ρ' e e' he he' => by
    obtain ⟨η, -, -, -, -⟩ := exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses u.2 v.2 ρ
    obtain ⟨c, hc⟩ := exists_pointedSignRatio o o' η
    have h1 := pointedSignRatio_unique o o' (pointedSignRatio_juxtapose o o' he hc)
      (hasSignRatio_one_of_loop hk hR o o' _)
    have h2 := pointedSignRatio_unique o o' (pointedSignRatio_juxtapose o o' he' hc)
      (hasSignRatio_one_of_loop hk hR o o' _)
    exact mul_right_cancel (h1.trans h2.symm)
  obtain ⟨e, he⟩ := exists_pointedSignRatio o o' φ
  have hxy : root x = root y := congrArg Quotient.out (Quotient.sound (s := st) ⟨φ⟩)
  have key : ∀ (z : D.Generator), z = root y →
      ∀ ρ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (z : SymmetricProductSpace D.Surface D.d) y, ∀ {e' : ℤˣ},
        HasSignRatio (x := z) (y := y) o o' ρ e' → e' = s y := by
    rintro z rfl ρ e' he'
    exact hsame ρ _ he' (hs y)
  have hy := key (root x) hxy _ (pointedSignRatio_juxtapose o o' (hs x) he)
  rw [← hy, ← mul_assoc, Int.units_mul_self, one_mul]
  exact he

include hk hR in
/-- **The signs of the discs** of two systems on a rigid diagram with one basepoint. -/
theorem exists_signs_diskSign_eq :
    ∃ s : D.Generator → ℤˣ, ∀ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)) (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y)
      (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      o'.diskSign J φ O = ((s x * s y : ℤˣ) : ℤ) * o.diskSign J φ O := by
  obtain ⟨s, hs⟩ := exists_signs_forall_hasSignRatio hk hR o o'
  exact ⟨s, fun J x y φ O => diskSign_eq_mul_of_hasSignRatio (hs x y φ) J O⟩

include hk hR in
/-- **The signed counts** of two systems on a rigid diagram with one basepoint, over any set of
classes. -/
theorem exists_signs_signedCount_eq_of_one :
    ∃ s : D.Generator → ℤˣ, ∀ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)) (x y : D.Generator)
      (P : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y → Prop),
      o'.signedCount J x y P = ((s x * s y : ℤˣ) : ℤ) * o.signedCount J x y P := by
  obtain ⟨s, hs⟩ := exists_signs_diskSign_eq hk hR o o'
  refine ⟨s, fun J x y P => ?_⟩
  simp only [CoherentOrientation.signedCount]
  rw [mul_finsum]
  refine finsum_congr fun φ => ?_
  split_ifs with h
  · exact (finsum_congr fun O => finsum_congr fun _ => hs J x y φ O).trans
      (mul_finsum_mem _ _).symm
  · rw [mul_zero]

/-- An isomorphism with one complex gives one with a complex whose entries differ by signs of the
basis elements. -/
theorem exists_equiv_of_signs {R ι G : Type*} [CommRing R] {δ : (ι →₀ R) →ₗ[R] (ι →₀ R)}
    {H H' : (G →₀ R) →ₗ[R] (G →₀ R)} (s : G → ℤˣ)
    (hH : ∀ x y, H' (single x 1) y = (((s x * s y : ℤˣ) : ℤ) : R) * H (single x 1) y)
    (E : (ι →₀ R) ≃ₗ[R] (G →₀ R)) (hE : ∀ v, E (δ v) = H (E v)) :
    ∃ E' : (ι →₀ R) ≃ₗ[R] (G →₀ R), ∀ v, E' (δ v) = H' (E' v) := by
  let S : (G →₀ R) →ₗ[R] (G →₀ R) := linearCombination R fun x => single x ((s x : ℤ) : R)
  have hS : ∀ v y, S v y = ((s y : ℤ) : R) * v y := fun v y => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv, mul_add]
    | single x c =>
      rcases eq_or_ne x y with rfl | h
      · simp [S, mul_comm]
      · simp [S, h]
  have hsq : ∀ y, ((s y : ℤ) : R) * ((s y : ℤ) : R) = 1 := fun y => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hSS : S ∘ₗ S = LinearMap.id := LinearMap.ext fun v => Finsupp.ext fun y => by
    rw [LinearMap.comp_apply, hS, hS, ← mul_assoc, hsq, one_mul, LinearMap.id_apply]
  have hSH : S ∘ₗ H = H' ∘ₗ S := Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
      Finsupp.ext fun y => by
    simp only [LinearMap.comp_apply, lsingle_apply, hS]
    rw [show S (single x 1) = ((s x : ℤ) : R) • single x 1 by simp [S], map_smul,
      Finsupp.smul_apply, hH, smul_eq_mul]
    push_cast
    linear_combination (-(((s y : ℤ) : R) * H (single x 1) y)) * hsq x
  refine ⟨E ≪≫ₗ LinearEquiv.ofLinearMap S S hSS hSS, fun v => ?_⟩
  show S (E (δ v)) = H' (S (E v))
  rw [hE]
  exact LinearMap.congr_fun hSH (E v)

end FarFloer.LensSpace

end
