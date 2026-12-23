/-
Tests for the quasi-Hamiltonian space of a surface.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Moduli
import Canon.Geometry.Manifold.QuasiHamiltonian.FusionProduct.Sanity
import Canon.Geometry.Orbifold.SymplecticAtlas.Sanity
import Canon.Lemmas.SharedLemmasB.SurfaceMoment
import Canon.Lemmas.FurtherTheory.SurfaceMoment.Reduction
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.OrbifoldReduction
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.SpecialUnitaryClass
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.SurfaceStructure
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.TwoHandleValue
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.TwoSheets
import Canon.Lemmas.Manifold.EuclideanTransfer
import Canon.Lemmas.FurtherNotions.LineChart
import Canon.Lemmas.FurtherNotions.ReducedDouble
import Canon.Lemmas.FurtherNotions.ReducedFactor
import Canon.Surface.StandardGenerators
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Fintype.Perm

/-!
# Tests for the quasi-Hamiltonian space of a surface

The moment map gives the holonomies round the boundary circles. For an annulus it is that of the
double, for one boundary circle that of the character variety of a closed surface, and dividing by
the frames on all circles gives the reduced space of handles and classes. For one handle the form is
that of the fused double, and two factors are fused in the order of the indices, handles first, with
a value on two handles of quaternion units. The plane reduced by the trivial group has its area
form, the double reduced along one factor is a conjugacy class, also at a non-central element, and a
space of two groups reduces to one of the second. The symmetries that the charts give a point of the
orbifold are the stabiliser of a point over it.
-/

namespace LieGroup.ModuliSanity

open FusionProductSanity
open scoped Manifold ContDiff commutatorElement

universe u w

noncomputable section

section MomentMap

variable {G : Type} [Group G] {k r : ℕ}

/-- For an annulus, in the coordinates `u = a` and `v = b a`, it is the moment map
`(a b, a⁻¹ b⁻¹)` of the double. -/
theorem surfaceMomentMap_double (a b : G) :
    surfaceMomentMap (k := 0) (fun i => i.elim0, fun _ : Fin 1 => (a, b * a)) =
      ![a * b, a⁻¹ * b⁻¹] := by
  refine funext fun j => ?_
  fin_cases j <;> simp [surfaceMomentMap, mul_assoc]

/-- For a surface with one handle and one boundary circle it is the commutator, the moment map of
the fused double. -/
theorem surfaceMomentMap_handle (a b : G) :
    surfaceMomentMap (fun _ : Fin 1 => (a, b), fun j : Fin 0 => j.elim0) =
      ![a * b * a⁻¹ * b⁻¹] := by
  refine funext fun j => ?_
  fin_cases j
  simp [surfaceMomentMap, commutatorElement_def]

/-- A change `g j` of the frame on the `j`-th circle conjugates the component with this number: the
moment map is equivariant. -/
theorem surfaceMomentMap_equivariant (g : Fin (r + 1) → G) (p : (Fin k → G × G) × (Fin r → G × G))
    (j : Fin (r + 1)) :
    surfaceMomentMap
        (fun i => (g 0 * (p.1 i).1 * (g 0)⁻¹, g 0 * (p.1 i).2 * (g 0)⁻¹),
          fun i => (g 0 * (p.2 i).1 * (g i.succ)⁻¹, g i.succ * (p.2 i).2 * (g i.succ)⁻¹)) j =
      g j * surfaceMomentMap p j * (g j)⁻¹ :=
  FurtherTheory.SurfaceMoment.surfaceMomentMap_changeFraming g p j

/-- In an abelian group the product of the components is `1`: the boundary circles together bound
the surface. -/
theorem prod_surfaceMomentMap {A : Type} [CommGroup A] (p : (Fin k → A × A) × (Fin r → A × A)) :
    ∏ j, surfaceMomentMap p j = 1 := by
  rw [Fin.prod_univ_succ]
  simp [surfaceMomentMap, commutatorElement_def, List.prod_ofFn, mul_comm]

end MomentMap

/-- The boundary circles come before the handles: a value at permutations of three letters. -/
theorem surfaceMomentMap_perm :
    surfaceMomentMap
      (fun _ : Fin 1 => (Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2),
        fun _ : Fin 1 => (1, Equiv.swap (0 : Fin 3) 1)) 0 =
      Equiv.swap (0 : Fin 3) 2 := by
  simp [surfaceMomentMap, commutatorElement_def]
  decide

section FusionForm

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G)
  {F K : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}

/-- For one handle the form is the form of the fused double. -/
theorem isSurfaceFusionForm_handle {κ : Fin 0 → G}
    [ChartedSpace K ((Fin 1 → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (κ j)))]
    [IsManifold J ∞ ((Fin 1 → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (κ j)))]
    {ν : (p : (Fin 1 → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (κ j))) →
      TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ}
    (h : m.IsSurfaceFusionForm J ν) :
    ν = Manifold.pullback J (I.prod I) (fun p => p.1 0) m.fusedDoubleForm := by
  obtain ⟨τ, -, rfl⟩ := h.exists_classForms
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
  exact fusionProductForm_singleton m J _ _

/-- Without handles and with one class the form is that of the class. -/
theorem isSurfaceFusionForm_class {κ : Fin 1 → G}
    [ChartedSpace K ((Fin 0 → G × G) × ((j : Fin 1) → MulAction.orbit (ConjAct G) (κ j)))]
    [IsManifold J ∞ ((Fin 0 → G × G) × ((j : Fin 1) → MulAction.orbit (ConjAct G) (κ j)))]
    {ν : (p : (Fin 0 → G × G) × ((j : Fin 1) → MulAction.orbit (ConjAct G) (κ j))) →
      TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ}
    (h : m.IsSurfaceFusionForm J ν) :
    m.IsConjugacyClassForm J (fun p => (p.2 0).1) ν := by
  obtain ⟨τ, hτ, rfl⟩ := h.exists_classForms
  simp only [List.ofFn_succ, List.ofFn_zero, List.nil_append]
  rw [fusionProductForm_singleton]
  exact hτ 0

/-- For one handle the manifold is `G × G`: the coordinates are smooth with injective
derivatives. -/
theorem isSurfaceFusionForm_coordinates {κ : Fin 0 → G}
    [ChartedSpace K ((Fin 1 → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (κ j)))]
    [IsManifold J ∞ ((Fin 1 → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (κ j)))]
    {ν : (p : (Fin 1 → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (κ j))) →
      TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ}
    (h : m.IsSurfaceFusionForm J ν) :
    ContMDiff J (I.prod I) ∞
        (fun p : (Fin 1 → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (κ j)) => p.1 0) ∧
      ∀ p v, mfderiv J (I.prod I)
        (fun p : (Fin 1 → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (κ j)) => p.1 0) p v =
          0 → v = 0 :=
  ⟨h.isImmersion.1 0, fun p v hv => h.isImmersion.2.2 p v
    (fun i => by rw [Subsingleton.elim i 0]; exact hv) fun j => j.elim0⟩

/-- The letters of a surface with one handle and one boundary circle, with holonomy in the class
of `κ 0`. -/
abbrev HandleClass (κ : Fin 1 → G) : Type _ :=
  (Fin 1 → G × G) × ((j : Fin 1) → MulAction.orbit (ConjAct G) (κ j))

/-- With one handle and one class the handle is fused first. -/
theorem isSurfaceFusionForm_handle_class {κ : Fin 1 → G} [ChartedSpace K (HandleClass κ)]
    [IsManifold J ∞ (HandleClass κ)]
    {ν : (p : HandleClass κ) → TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ}
    (h : m.IsSurfaceFusionForm J ν) :
    ∃ τ, m.IsConjugacyClassForm J (fun p => (p.2 0).1) τ ∧
      ν = m.fusionForm J (Manifold.pullback J (I.prod I) (fun p => p.1 0) m.fusedDoubleForm + τ)
        (fun p => ⁅(p.1 0).1, (p.1 0).2⁆) fun p => (p.2 0).1 := by
  obtain ⟨τ, hτ, rfl⟩ := h.exists_classForms
  refine ⟨τ 0, hτ 0, ?_⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
  rw [OrthogonalStructure.fusionProductForm, fusionProductForm_singleton]
  simp

/-- One handle is a space of that kind. -/
theorem exists_isSurfaceFusionForm_handle [I.Boundaryless] (κ : Fin 0 → G) :
    ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k))
        ((Fin 1 → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (κ j))))
      (_ : IsManifold (𝓡 k) ∞ ((Fin 1 → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (κ j))))
      (ν : (p : (Fin 1 → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (κ j))) →
        TangentSpace (𝓡 k) p [⋀^Fin 2]→L[ℝ] ℝ),
      m.IsSurfaceFusionForm (𝓡 k) ν := by
  let e : (Fin 1 → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (κ j)) ≃ₜ G × G :=
    { toFun := fun p => p.1 0
      invFun := fun q => (fun _ => q, fun j => j.elim0)
      left_inv := fun p => Prod.ext (funext fun i => by rw [Subsingleton.elim i 0])
        (funext fun j => j.elim0)
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_apply 0).comp continuous_fst
      continuous_invFun := (continuous_pi fun _ => continuous_id).prodMk
        (continuous_pi fun j => j.elim0) }
  obtain ⟨k, cs, hk, he, he'⟩ := e.exists_euclidean_chartedSpace (I.prod I)
  refine ⟨k, cs, hk, _, ⟨⟨fun i => by rw [Subsingleton.elim i 0]; exact he, fun j => j.elim0,
    fun p v hv _ => ?_⟩, ⟨fun j => j.elim0, fun j => j.elim0, rfl⟩⟩⟩
  have hc := mfderiv_comp p ((he'.mdifferentiable (n := ∞) (by simp)) (e p))
    ((he.mdifferentiable (n := ∞) (by simp)) p)
  rw [show e.symm ∘ e = id from funext e.symm_apply_apply, mfderiv_id] at hc
  refine (DFunLike.congr_fun hc v).trans ?_
  show (mfderiv (I.prod I) (𝓡 k) e.symm (e p)) (mfderiv (𝓡 k) (I.prod I) e p v) = _
  rw [show mfderiv (𝓡 k) (I.prod I) e p v = 0 from hv 0, map_zero]
  rfl

end FusionForm

/-! ### Two handles of quaternion units -/

section TwoHandles

open TwoHandle
open scoped Quaternion

/-- Two handles are fused in the order of their indices: over `(i, 1)` twice the value on a vector
moving the second letter of the first handle along `j` and one moving that of the second is `-2`. -/
theorem isSurfaceFusionForm_twoHandles_value :
    ∀ (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ), (∀ X Y : ℍ[ℝ], m.form X Y = (X * Y).re) →
    ∀ (κ : Fin 0 → ℍ[ℝ]ˣ) (k : ℕ),
      let S := (Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j))
      ∀ [ChartedSpace (EuclideanSpace ℝ (Fin k)) S] [IsManifold (𝓡 k) ∞ S]
        (ν : (p : S) → TangentSpace (𝓡 k) p [⋀^Fin 2]→L[ℝ] ℝ), m.IsSurfaceFusionForm (𝓡 k) ν →
      let D (i : Fin 2) (p : S) (v : TangentSpace (𝓡 k) p) : ℍ[ℝ] × ℍ[ℝ] :=
        mfderiv (𝓡 k) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (fun q : S => q.1 i) p v
      ∀ (p : S) (v w : TangentSpace (𝓡 k) p), p.1 0 = (handleUnit, 1) → p.1 1 = (handleUnit, 1) →
        D 0 p v = (0, handleVector) → D 1 p v = 0 → D 0 p w = 0 → D 1 p w = (0, handleVector) →
        ν p ![v, w] = -2 := by
  intro m hm κ k S _ _ ν h D p v w h0 h1 hv0 hv1 hw0 hw1
  obtain ⟨τ, -, rfl⟩ := h.exists_classForms
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
    Fin.succ_zero_eq_one]
  exact fusionProductForm_value m hm
    ((h.isImmersion.1 0).mdifferentiable (by simp))
    ((h.isImmersion.1 1).mdifferentiable (by simp)) h0 h1 hv0 hv1 hw0 hw1

/-- Two handles of quaternion units are a space of that kind, whose form is not zero. -/
theorem exists_isSurfaceFusionForm_twoHandles (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ)
    (hm : ∀ X Y : ℍ[ℝ], m.form X Y = (X * Y).re) (κ : Fin 0 → ℍ[ℝ]ˣ) :
    ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k))
        ((Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j))))
      (_ : IsManifold (𝓡 k) ∞
        ((Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j))))
      (ν : (p : (Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j))) →
        TangentSpace (𝓡 k) p [⋀^Fin 2]→L[ℝ] ℝ),
      m.IsSurfaceFusionForm (𝓡 k) ν ∧ ν ≠ 0 := by
  obtain ⟨k, cs, hk, hs, hi, p, v, w, h0, h1, hv0, hv1, hw0, hw1⟩ := exists_point κ
  have H : ∀ ν, m.IsSurfaceFusionForm (𝓡 k) (κ := κ) ν → ν ≠ 0 := fun ν h e => by
    have := isSurfaceFusionForm_twoHandles_value m hm κ k ν h p v w h0 h1 hv0 hv1 hw0 hw1
    simp [e] at this
  have hν : m.IsSurfaceFusionForm (𝓡 k) (κ := κ) _ :=
    ⟨⟨hs, fun j => j.elim0, fun q u hu _ => hi q u hu⟩, fun j => j.elim0, fun j => j.elim0, rfl⟩
  exact ⟨k, cs, hk, _, hν, H _ hν⟩

/-- On two handles of quaternion units, with the manifold structure of the product, the zero form
is not the form of the fusion product. -/
theorem not_isSurfaceFusionForm_zero (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ)
    (hm : ∀ X Y : ℍ[ℝ], m.form X Y = (X * Y).re) (κ : Fin 0 → ℍ[ℝ]ˣ) :
    ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k))
        ((Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j))))
      (_ : IsManifold (𝓡 k) ∞
        ((Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j)))),
      (∃ ν, m.IsSurfaceFusionForm (𝓡 k) (κ := κ) (g := 2) ν) ∧
        ¬ m.IsSurfaceFusionForm (𝓡 k) (κ := κ) (g := 2) 0 := by
  obtain ⟨k, cs, hk, hs, hi, p, v, w, h0, h1, hv0, hv1, hw0, hw1⟩ := exists_point κ
  refine ⟨k, cs, hk, ⟨_, ⟨hs, fun j => j.elim0, fun q u hu _ => hi q u hu⟩, fun j => j.elim0,
    fun j => j.elim0, rfl⟩, fun h => ?_⟩
  have := isSurfaceFusionForm_twoHandles_value m hm κ k 0 h p v w h0 h1 hv0 hv1 hw0 hw1
  simp at this

end TwoHandles

/-! ### The plane reduced by the trivial group -/

open TopologicalSpace TopologicalOrbifold TopologicalOrbifoldSanity SymplecticAtlasSanity

attribute [local instance] rotationAction rotationTopAction

/-- The trivial group. -/
abbrev Gr : Type := rootsOfUnity 1 ℂ

/-- The moment map `1`. -/
abbrev trivialMoment : (⊤ : Opens Plane) → Gr := fun _ => 1

/-- The reduced space is the plane. -/
def reducedPlane : ConeSpace 1 ≃ₜ reducedSpace trivialMoment 1 where
  toFun := Quotient.map (fun v => (⟨v, rfl⟩ : {x // trivialMoment x = 1})) fun v w h => by
    obtain ⟨ζ, hζ⟩ := h
    exact ⟨⟨1, one_mem _⟩, by rw [← hζ, Subsingleton.elim ζ 1]; rfl⟩
  invFun := Quotient.map Subtype.val fun v w h => by
    obtain ⟨ζ, hζ⟩ := h
    exact ⟨ζ.1, hζ⟩
  left_inv q := Quotient.inductionOn q fun _ => rfl
  right_inv q := Quotient.inductionOn q fun _ => rfl
  continuous_toFun := continuous_quot_lift _
    (continuous_quotient_mk'.comp (Continuous.subtype_mk continuous_id _))
  continuous_invFun := continuous_quot_lift _ (continuous_quotient_mk'.comp continuous_subtype_val)

/-- The chart of the reduced plane. -/
def reducedChart : Chart 2 (reducedSpace trivialMoment 1) :=
  haveI := continuousConstSMul_rotationTop 1
  { domain := ⊤
    Γ := Gr
    cover := ⊤
    φ :=
      { toFun := fun y => reducedPlane.symm y.1
        invFun := fun q => ⟨reducedPlane q, trivial⟩
        left_inv := fun y => Subtype.ext (reducedPlane.apply_symm_apply y.1)
        right_inv := fun q => reducedPlane.symm_apply_apply q
        continuous_toFun := reducedPlane.symm.continuous.comp continuous_subtype_val
        continuous_invFun := reducedPlane.continuous.subtype_mk _ } }

/-- The reduced plane with its area form. -/
def reducedAtlas : SymplecticOrbifoldAtlas 2 (reducedSpace trivialMoment 1) where
  t2Space := haveI := (coneAtlas 1).t2Space; reducedPlane.t2Space
  charts := {reducedChart}
  exists_mem_domain _ := ⟨reducedChart, rfl, trivial⟩
  form c hc :=
    (show c = reducedChart from hc) ▸
      (SymplecticAtlasSanity.planeForm : SymplecticForm (𝓡 2) reducedChart.cover)
  contMDiff_smul := by
    rintro c rfl γ
    exact contMDiff_rotation 1 γ
  pullback_smul := by
    rintro c rfl γ
    exact (coneAtlas 1).pullback_smul (cone 1) rfl γ
  compatible := by
    rintro c rfl d rfl x hx -
    refine ⟨reducedChart, rfl, hx, Transition.refl _, Transition.refl _, ?_, ?_⟩ <;>
      refine ⟨contMDiff_id, fun v => ?_, ?_⟩
    · show Function.Bijective (mfderiv (𝓡 2) (𝓡 2) id v)
      rw [mfderiv_id]
      exact Function.bijective_id
    · funext u
      ext z
      rw [Manifold.pullback_apply]
      show _ = _
      refine congrArg _ (funext fun i => ?_)
      show mfderiv (𝓡 2) (𝓡 2) id u (z i) = z i
      rw [mfderiv_id]
      rfl
    · show Function.Bijective (mfderiv (𝓡 2) (𝓡 2) id v)
      rw [mfderiv_id]
      exact Function.bijective_id
    · funext u
      ext z
      rw [Manifold.pullback_apply]
      show _ = _
      refine congrArg _ (funext fun i => ?_)
      show mfderiv (𝓡 2) (𝓡 2) id u (z i) = z i
      rw [mfderiv_id]
      rfl

/-- A lift of the chart of the reduced plane is the identity. -/
theorem lift_eq_id (f : reducedChart.cover → {x : (⊤ : Opens Plane) // trivialMoment x = 1})
    (hf : ∀ w, Quotient.mk _ (f w) = reducedChart.proj w) : (fun w => (f w).1) = id := by
  funext w
  obtain ⟨ζ, hζ⟩ := Quotient.exact (hf w)
  refine hζ.symm.trans ?_
  rw [Subsingleton.elim ζ 1]
  exact one_smul _ _

/-- The reduced plane has the form induced from the area form. -/
theorem isReducedAtlas_plane :
    IsReducedAtlas (𝓡 2) trivialMoment 1
      (SymplecticAtlasSanity.planeForm : SymplecticForm (𝓡 2) (⊤ : Opens Plane)).toFun
      reducedAtlas := by
  refine ⟨reducedAtlas.t2Space, reducedAtlas.exists_mem_domain, reducedAtlas.contMDiff_smul,
    reducedAtlas.compatible, ?_, ?_, ?_⟩
  · rintro c (rfl : c = reducedChart) z -
    exact ⟨Set.univ, Filter.univ_mem, id, contMDiffOn_id, fun p _ => rfl⟩
  · rintro c (rfl : c = reducedChart)
    have : Subsingleton reducedChart.Γ := inferInstanceAs (Subsingleton Gr)
    refine ⟨fun w => ⟨w, rfl⟩, contMDiff_id, fun w => rfl, 1, fun _ _ _ => Subsingleton.elim _ _,
      fun w w' g => ⟨fun h => ⟨1, Subsingleton.elim _ _, ?_⟩, ?_⟩⟩
    · rw [Subsingleton.elim g 1, one_smul] at h
      exact (one_smul _ w).trans h
    · rintro ⟨γ, -, rfl⟩
      rw [Subsingleton.elim g 1, Subsingleton.elim γ 1, one_smul, one_smul]
  · rintro ⟨c, rfl : c = reducedChart⟩ f _ hf
    funext u
    ext z
    rw [Manifold.pullback_apply, lift_eq_id f hf]
    show SymplecticAtlasSanity.planeArea z = SymplecticAtlasSanity.planeArea _
    refine congrArg SymplecticAtlasSanity.planeArea (funext fun i => ?_)
    show z i = mfderiv (𝓡 2) (𝓡 2) id u (z i)
    rw [mfderiv_id]
    rfl

/-- It is not induced from the opposite form. -/
theorem not_isReducedAtlas_neg :
    ¬ IsReducedAtlas (𝓡 2) trivialMoment 1 (fun _ => -SymplecticAtlasSanity.planeArea)
      reducedAtlas := fun h => by
  obtain ⟨f, hs, hf, -⟩ := h.exists_lift reducedChart rfl
  have h2 := congrArg (fun β : Plane [⋀^Fin 2]→L[ℝ] ℝ =>
      β ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1])
    (congrFun (h.eq_pullback ⟨reducedChart, rfl⟩ f hs hf) ⟨0, trivial⟩)
  rw [lift_eq_id f hf] at h2
  have h3 :
      SymplecticAtlasSanity.planeArea ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] =
      -SymplecticAtlasSanity.planeArea ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] := by
    refine h2.trans (congrArg (fun t => -SymplecticAtlasSanity.planeArea t) (funext fun i => ?_))
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 2) (M := (⊤ : Opens Plane))) _
  rw [SymplecticAtlasSanity.planeArea_apply] at h3
  norm_num at h3

/-- A nonempty symplectic orbifold of dimension two never has its form induced from zero. -/
theorem not_isReducedAtlas_zero :
    ∀ {M G : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
      [IsManifold (𝓡 2) ∞ M] [Group G] [MulAction G M] (Φ : M → G) (μ : G)
      [Nonempty (reducedSpace Φ μ)]
      (A : SymplecticOrbifoldAtlas 2 (reducedSpace Φ μ)),
      ¬ IsReducedAtlas (𝓡 2) Φ μ 0 A := by
  intro M G _ _ _ _ _ Φ μ _ A h
  obtain ⟨q⟩ := ‹Nonempty (reducedSpace Φ μ)›
  obtain ⟨c, hc, hq⟩ := A.exists_mem_domain q
  obtain ⟨w, -⟩ := (range_proj c).ge hq
  obtain ⟨f, hf, hπ, -⟩ := h.exists_lift c hc
  have h0 := (A.form c hc).nondegenerate w (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) fun u =>
    congrArg (fun β => β w ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ), u])
      (h.eq_pullback ⟨c, hc⟩ f hf hπ)
  have h2 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 := h0
  simp at h2

section Line

open Filter
open scoped Topology
open FurtherNotions.ReducedAtlas (exists_homeomorph_cube exists_lineChart)

/-- The line reduced by the trivial group has the cube `x ↦ x³` as a chart in the topological sense,
but it is no reduced atlas: in this chart the projection of the line is the cube root. -/
theorem not_isReducedAtlas_cube :
    ∃ c : Chart 1 (reducedSpace (fun _ : ℝ => PUnit.unit) 1), c.domain = ⊤ ∧ Subsingleton c.Γ ∧
      (∀ w, c.proj w = Quotient.mk _ ⟨w.1 0 ^ 3, rfl⟩) ∧
      ∀ τ, ¬ IsReducedAtlas 𝓘(ℝ) (fun _ : ℝ => PUnit.unit) 1 0 (𝒜 := {c}) τ := by
  obtain ⟨e, he⟩ := exists_homeomorph_cube
  obtain ⟨c, hc, ⟨φ⟩, hπ⟩ := exists_lineChart e PUnit
  refine ⟨c, hc, φ.toEquiv.subsingleton,
    fun w => (hπ w).trans (congrArg (Quotient.mk _) (Subtype.ext (he _))), fun τ h => ?_⟩
  obtain ⟨U, hU, s, hs, hsp⟩ := h.exists_proj c rfl ⟨0, rfl⟩ (by rw [hc]; trivial)
  have hd : DifferentiableAt ℝ (fun x => (s x).1 0) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.comp 0 (((contMDiff_subtype_val
      _).comp 0 (hs.contMDiffAt hU)).contDiffAt.differentiableAt (by simp)) :)
  have hroot : (fun x => (s x).1 0 ^ 3) =ᶠ[𝓝 0] fun x => x := by
    filter_upwards [hU] with x hx
    obtain ⟨g, hg⟩ := Quotient.exact ((hsp ⟨x, rfl⟩ hx).trans (hπ _))
    exact (he _).symm.trans hg
  have h0 : (s 0).1 0 = 0 := by simpa using hroot.self_of_nhds
  have h1 := ((hd.hasDerivAt.pow 3).congr_of_eventuallyEq hroot.symm).unique (hasDerivAt_id 0)
  simp [h0] at h1

/-- The cube root is no reduced atlas either: the chart does not lift smoothly to the line. -/
theorem not_isReducedAtlas_cubeRoot :
    ∃ c : Chart 1 (reducedSpace (fun _ : ℝ => PUnit.unit) 1), c.domain = ⊤ ∧ Subsingleton c.Γ ∧
      (∀ w p, c.proj w = Quotient.mk _ p ↔ w.1 0 = p.1 ^ 3) ∧
      ∀ τ, ¬ IsReducedAtlas 𝓘(ℝ) (fun _ : ℝ => PUnit.unit) 1 0 (𝒜 := {c}) τ := by
  obtain ⟨e, he⟩ := exists_homeomorph_cube
  obtain ⟨c, hc, ⟨φ⟩, hπ⟩ := exists_lineChart e.symm PUnit
  have hc' : ∀ w p, c.proj w = Quotient.mk _ p ↔ w.1 0 = p.1 ^ 3 := fun w p => by
    rw [hπ, ← he, ← e.symm_apply_eq]
    refine ⟨fun h => ?_, fun h => congrArg (Quotient.mk _) (Subtype.ext h)⟩
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact hg.symm
  refine ⟨c, hc, φ.toEquiv.subsingleton, hc', fun τ h => ?_⟩
  obtain ⟨w, hw⟩ := (range_proj c).ge (show Quotient.mk _ ⟨0, rfl⟩ ∈ c.domain by rw [hc]; trivial)
  obtain ⟨f, hf, hfπ, -⟩ := h.exists_lift c rfl
  have hcube : (fun w => (f w).1 ^ 3) = fun w : c.cover => w.1 0 :=
    funext fun w => ((hc' w _).1 (hfπ w).symm).symm
  have hf0 : (f w).1 = 0 := by
    have h0 := (congrFun hcube w).trans ((hc' w _).1 hw)
    simpa using h0
  have hd : HasFDerivAt (𝕜 := ℝ) (fun x : ℝ => x ^ 3) 0 (f w).1 := by
    simpa [hf0] using ((hasFDerivAt_id (𝕜 := ℝ) (f w).1).pow 3)
  have h1 := mfderiv_comp_apply (g := fun x : ℝ => x ^ 3) w hd.differentiableAt.mdifferentiableAt
    (hf.mdifferentiable (by simp) w) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [mfderiv_eq_fderiv, hd.fderiv, show (fun x : ℝ => x ^ 3) ∘ (fun w => (f w).1) = _ from hcube]
    at h1
  have hp : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) => v 0) _ w.1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have h2 := Manifold.mfderiv_comp_opens_val (v := w) hp.differentiableAt.mdifferentiableAt
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [mfderiv_eq_fderiv, hp.fderiv] at h2
  have h3 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 = 0 := h2.symm.trans h1
  simp at h3

/-- The line reduced by the trivial group is the line, with no symmetries: in the charts of a
reduced atlas an element of the group that fixes a point is `1`. A group of order two that acts
trivially is no group of a chart. -/
theorem isReducedAtlas_line_symmetry :
    ∀ (𝒜 : Set (Chart 1 (reducedSpace (fun _ : ℝ => PUnit.unit) 1)))
      (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 1) w [⋀^Fin 2]→L[ℝ] ℝ),
      IsReducedAtlas 𝓘(ℝ) (fun _ : ℝ => PUnit.unit) 1 0 τ →
        ∀ c ∈ 𝒜, ∀ (w : c.cover) (γ : c.Γ), γ • w = w → γ = 1 := by
  intro 𝒜 τ h c hc w γ _
  obtain ⟨-, -, -, ρ, hρ, -⟩ := h.exists_lift c hc
  exact hρ (Subsingleton.elim _ _)

end Line

/-! ### Laws of the moment map, and reductions by nontrivial groups -/

section MomentMapLaws

/-- The commutators are `a b a⁻¹ b⁻¹`: a three-cycle and a transposition give the square of the
three-cycle. -/
theorem surfaceMomentMap_cycle :
    surfaceMomentMap (fun _ : Fin 1 => (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2,
        Equiv.swap (0 : Fin 3) 1), fun j : Fin 0 => j.elim0) 0 =
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) ^ 2 := by
  simp [surfaceMomentMap, commutatorElement_def, pow_two]
  decide

/-- For one boundary circle it is the product of the commutators, the moment map on the
representations of the group of a closed surface with a disc removed: for two handles, eight
letters. -/
theorem surfaceMomentMap_twoHandles {G : Type} [Group G] (x₁ y₁ x₂ y₂ : G) :
    surfaceMomentMap (![(x₁, y₁), (x₂, y₂)], fun j : Fin 0 => j.elim0) 0 =
      x₁ * y₁ * x₁⁻¹ * y₁⁻¹ * x₂ * y₂ * x₂⁻¹ * y₂⁻¹ := by
  simp [surfaceMomentMap, List.ofFn_succ, commutatorElement_def, mul_assoc]

/-- The handles come in the order of their indices: a value at permutations of four letters. -/
theorem surfaceMomentMap_twoHandles_order :
    surfaceMomentMap (![(Equiv.swap (0 : Fin 4) 1, Equiv.swap (1 : Fin 4) 2),
          (Equiv.swap (1 : Fin 4) 2, Equiv.swap (2 : Fin 4) 3)], fun j : Fin 0 => j.elim0) 0 =
      Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 := by
  simp [surfaceMomentMap, List.ofFn_succ, commutatorElement_def]
  decide

/-- The boundary circles come in the order of their indices: a value on the sphere with three
holes. -/
theorem surfaceMomentMap_pants :
    surfaceMomentMap (fun i : Fin 0 => i.elim0,
        ![(1, Equiv.swap (0 : Fin 3) 1), (Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2)]) 0 =
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by
  simp [surfaceMomentMap, List.ofFn_succ]
  decide

/-- The fibre over `1` consists of the flat connections on the closed surface, with discs glued
into all circles. -/
theorem surfaceMomentMap_eq_one_iff {G : Type} [Group G] {k r : ℕ}
    (p : (Fin k → G × G) × (Fin r → G × G)) :
    surfaceMomentMap p = 1 ↔
      (∀ j, (p.2 j).2 = 1) ∧ (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod = 1 := by
  rw [funext_iff, Fin.forall_fin_succ, and_comm]
  simp only [surfaceMomentMap, Fin.cons_zero, Fin.cons_succ, Pi.one_apply, inv_eq_one]
  refine and_congr_right fun h => ?_
  simp [h]

/-- Over `1` the handle of the symmetric group on three letters has the 18 commuting pairs, the
order of the group times the number of its classes. -/
theorem card_surfaceMomentMap_eq_one :
    (Finset.univ.filter fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
      surfaceMomentMap (fun _ : Fin 1 => p, fun j : Fin 0 => j.elim0) 0 = 1).card = 18 := by
  simp only [surfaceMomentMap, Fin.cons_zero, List.ofFn_zero, List.prod_nil, one_mul,
    List.ofFn_succ, List.prod_cons, mul_one, commutatorElement_eq_one_iff_mul_comm]
  decide

end MomentMapLaws

section Centraliser

open Metric Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

/-- The group of unit quaternions. -/
abbrev UnitQuaternion : Type := sphere (0 : ℍ[ℝ]) 1

/-- The second component of the moment map of the double of the unit quaternions. -/
abbrev doubleMoment (p : UnitQuaternion × UnitQuaternion) : UnitQuaternion := p.1⁻¹ * p.2⁻¹

/-- The double of the unit quaternions, reduced along its second factor at an element `f` whose
centraliser is not the whole group: the reduced space is the class of `f⁻¹` and has an atlas with
the form induced from that of the double. -/
theorem exists_isReducedAtlas_noncentral :
    ∃ (m : OrthogonalStructure (𝓡 3) UnitQuaternion) (f g : UnitQuaternion)
      (act : MulAction UnitQuaternion (UnitQuaternion × UnitQuaternion)) (n : ℕ)
      (𝒜 : Set (Chart n (reducedSpace doubleMoment f)))
      (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ X, X ≠ 0 → 0 < m.form X X) ∧ g * f ≠ f * g ∧
      (∀ (h : UnitQuaternion) (p : UnitQuaternion × UnitQuaternion),
        act.toSMul.smul h p = (p.1 * h⁻¹, h * p.2)) ∧
      IsReducedAtlas ((𝓡 3).prod (𝓡 3)) doubleMoment f m.doubleForm τ ∧
      ∃ e : reducedSpace doubleMoment f ≃ₜ MulAction.orbit (ConjAct UnitQuaternion) f⁻¹,
        ∀ p, (e (Quotient.mk _ p) : UnitQuaternion) = p.1.1 * p.1.2 := by
  obtain ⟨m, hm⟩ := exists_orthogonalStructure_unitQuaternions
  obtain ⟨_, _, M, _, _, _, g, p, _, hgp⟩ := exists_quasiHamiltonianSpace_unitQuaternions
  let act : MulAction UnitQuaternion (UnitQuaternion × UnitQuaternion) :=
    { smul := fun h p => (p.1 * h⁻¹, h * p.2)
      one_smul := fun p => Prod.ext (by show p.1 * 1⁻¹ = p.1; simp) (one_mul p.2)
      mul_smul := fun h k p => Prod.ext
        (by show p.1 * (h * k)⁻¹ = p.1 * k⁻¹ * h⁻¹; simp [mul_assoc]) (mul_assoc h k p.2) }
  obtain ⟨n, 𝒜, τ, e, hA, he, -⟩ :=
    FurtherNotions.ReducedAtlas.exists_isReducedAtlas_double m hm (act := act) (fun _ _ => rfl)
      (M.momentMap p)
  exact ⟨m, _, g, act, n, 𝒜, τ, hm, hgp, fun _ _ => rfl, hA, e, he⟩

end Centraliser

section ConjugacyClassPoint

/-- A one-point orbifold, with a finite group of symmetries. -/
def pointAtlas (X : Type) [TopologicalSpace X] [Subsingleton X] (x : X) (Γ : Type) [Group Γ]
    [Finite Γ] : SymplecticOrbifoldAtlas 0 X :=
  let act : MulAction Γ (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) :=
    { smul := fun _ v => v, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hsub : Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) := inferInstance
  let c : Chart 0 X :=
    { domain := ⊤
      Γ := Γ
      cover := ⊤
      mulAction := act
      continuousConstSMul := @ContinuousConstSMul.mk _ _ _ act.toSMul fun _ => continuous_id
      φ :=
        { toFun := fun _ => Quotient.mk _ ⟨0, trivial⟩
          invFun := fun _ => ⟨x, trivial⟩
          left_inv := fun y => Subtype.ext (Subsingleton.elim _ _)
          right_inv := fun q => Quotient.inductionOn q fun v =>
            congrArg _ (Subsingleton.elim _ _)
          continuous_toFun := continuous_const
          continuous_invFun := continuous_const } }
  { t2Space := ⟨fun a b h => absurd (Subsingleton.elim a b) h⟩
    charts := {c}
    exists_mem_domain := fun _ => ⟨c, rfl, trivial⟩
    form := fun d _ =>
      { toFun := fun _ => 0
        contDiffWithinAt := fun v => by
          have h : Manifold.localTwoForm (𝓡 0) d.cover (fun _ => 0) v = fun _ => 0 :=
            funext fun y => ContinuousAlternatingMap.ext fun z => rfl
          rw [h]
          exact contDiffWithinAt_const
        closed := fun v => by
          have h : Manifold.localTwoForm (𝓡 0) d.cover (fun _ => 0) v = fun _ => 0 :=
            funext fun y => ContinuousAlternatingMap.ext fun z => rfl
          rw [h]
          simp only [extDerivWithin, fderivWithin_const_apply]
          rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
        nondegenerate := fun v u _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) u 0 }
    contMDiff_smul := by rintro d rfl γ; exact contMDiff_id
    pullback_smul := by
      rintro d rfl γ
      funext v; ext z; rfl
    compatible := by
      rintro d rfl d' rfl y hy -
      refine ⟨c, rfl, hy, Transition.refl _, Transition.refl _, ?_, ?_⟩ <;>
        exact ⟨contMDiff_id, fun v =>
          ⟨fun a b _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a b,
          fun a => ⟨0, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩⟩,
          funext fun v => by ext z; rfl⟩ }

variable {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G]

/-- A conjugacy class reduced at one of its elements `f` is a point: the centraliser of `f` is
divided out. If it is finite, it is the group of symmetries of this point, and the form induced from
any two-form is that of the point. -/
theorem exists_isReducedAtlas_conjugacyClass (f : G) [Finite (Subgroup.centralizer ({f} : Set G))]
    [ChartedSpace H (MulAction.orbit (ConjAct G) f)]
    [IsManifold J ∞ (MulAction.orbit (ConjAct G) f)]
    (ν : (p : MulAction.orbit (ConjAct G) f) → TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ) :
    letI : MulAction G (MulAction.orbit (ConjAct G) f) :=
      MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
    ∃ A : SymplecticOrbifoldAtlas 0 (reducedSpace (fun p : MulAction.orbit (ConjAct G) f => p.1) f),
      IsReducedAtlas J (fun p : MulAction.orbit (ConjAct G) f => p.1) f ν A ∧
        Nat.card (reducedSpace (fun p : MulAction.orbit (ConjAct G) f => p.1) f) = 1 := by
  let _ : MulAction G (MulAction.orbit (ConjAct G) f) :=
    MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  let x₀ : {p : MulAction.orbit (ConjAct G) f // p.1 = f} := ⟨⟨f, MulAction.mem_orbit_self _⟩, rfl⟩
  have hsub : Subsingleton (reducedSpace (fun p : MulAction.orbit (ConjAct G) f => p.1) f) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y =>
      congrArg _ (Subtype.ext (Subtype.ext (x.2.trans y.2.symm)))⟩
  have := hsub
  let A := pointAtlas (reducedSpace (fun p : MulAction.orbit (ConjAct G) f => p.1) f)
    (Quotient.mk _ x₀) (Subgroup.centralizer ({f} : Set G))
  have hfix : ∀ g : Subgroup.centralizer ({f} : Set G), g • x₀.1 = x₀.1 := fun g => Subtype.ext <| by
    show g.1 * f * g.1⁻¹ = f
    rw [Subgroup.mem_centralizer_singleton_iff.1 g.2, mul_inv_cancel_right]
  refine ⟨A, ⟨A.t2Space, A.exists_mem_domain, A.contMDiff_smul, A.compatible, fun c _ z hz => ?_,
    ?_, fun c g _ _ => ?_⟩, Nat.card_eq_one_iff_unique.2 ⟨hsub, ⟨Quotient.mk _ x₀⟩⟩⟩
  · obtain ⟨w, -⟩ := (range_proj c).ge hz
    exact ⟨Set.univ, Filter.univ_mem, fun _ => w, contMDiffOn_const, fun _ _ => hsub.elim _ _⟩
  · rintro c rfl
    exact ⟨fun _ => x₀, contMDiff_const, fun w => hsub.elim _ _, MonoidHom.id _,
      Function.injective_id, fun w w' g => ⟨fun _ => ⟨g, rfl,
        Subtype.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)⟩, fun _ => hfix g⟩⟩
  funext v
  ext z
  rw [show z = ![0, 0] from funext fun i => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
    Manifold.pullback_apply]
  refine Eq.trans ?_ (((ν (g v).1).map_coord_zero (0 : Fin 2) ?_).symm)
  · exact (A.form c c.2).toFun v |>.map_coord_zero (0 : Fin 2) rfl
  · exact map_zero (mfderiv (𝓡 0) J (fun w => (g w).1) v)

end ConjugacyClassPoint

section SignPlane

/-- `±1` act on the plane by `v ↦ ± v`. -/
@[reducible] def signAction : MulAction ℤˣ (⊤ : Opens Plane) where
  smul g v := ⟨((g : ℤ) : ℝ) • v.1, trivial⟩
  one_smul v := Subtype.ext (show (((1 : ℤˣ) : ℤ) : ℝ) • v.1 = v.1 by simp)
  mul_smul g h v := Subtype.ext (show (((g * h : ℤˣ) : ℤ) : ℝ) • v.1 = _ by
    rw [Units.val_mul, Int.cast_mul, mul_smul]; rfl)

attribute [local instance] signAction

theorem signAction_continuous : ContinuousConstSMul ℤˣ (⊤ : Opens Plane) :=
  ⟨fun g => Continuous.subtype_mk ((continuous_subtype_val).const_smul (((g : ℤ) : ℝ))) _⟩

theorem contMDiff_sign (g : ℤˣ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ fun v : (⊤ : Opens Plane) => g • v :=
  fun v => (ContMDiffAt.subtypeVal_comp_iff _ _ v).1
    (((((g : ℤ) : ℝ) • ContinuousLinearMap.id ℝ Plane).contMDiff.comp contMDiff_subtype_val) v)

theorem mfderiv_sign (g : ℤˣ) (v : (⊤ : Opens Plane)) :
    mfderiv (𝓡 2) (𝓡 2) (fun v : (⊤ : Opens Plane) => g • v) v =
      ((g : ℤ) : ℝ) • ContinuousLinearMap.id ℝ Plane := by
  let L : Plane →L[ℝ] Plane := ((g : ℤ) : ℝ) • ContinuousLinearMap.id ℝ Plane
  have h := mfderiv_comp v
    ((contMDiff_subtype_val (n := ∞) (U := (⊤ : Opens Plane))).mdifferentiableAt (by simp))
    ((contMDiff_sign g).mdifferentiableAt (by simp))
  rw [show (Subtype.val ∘ fun v : (⊤ : Opens Plane) => g • v) = L ∘ Subtype.val from rfl,
    mfderiv_comp v L.mdifferentiableAt
      ((contMDiff_subtype_val (n := ∞) (U := (⊤ : Opens Plane))).mdifferentiableAt (by simp)),
    ContinuousLinearMap.mfderiv_eq, Manifold.mfderiv_opens_subtype_val,
    Manifold.mfderiv_opens_subtype_val] at h
  exact ((ContinuousLinearMap.id_comp _).symm.trans h.symm).trans
    (ContinuousLinearMap.comp_id _)

theorem pullback_sign (g : ℤˣ) :
    Manifold.pullback (𝓡 2) (𝓡 2) (fun v : (⊤ : Opens Plane) => g • v)
      (SymplecticAtlasSanity.planeForm : SymplecticForm (𝓡 2) (⊤ : Opens Plane)).toFun =
    (SymplecticAtlasSanity.planeForm : SymplecticForm (𝓡 2) (⊤ : Opens Plane)).toFun := by
  funext v
  ext z
  rw [Manifold.pullback_apply]
  show SymplecticAtlasSanity.planeArea _ = SymplecticAtlasSanity.planeArea z
  have key : ∀ a b : Plane,
      SymplecticAtlasSanity.planeArea ![((g : ℤ) : ℝ) • a, ((g : ℤ) : ℝ) • b] =
      SymplecticAtlasSanity.planeArea ![a, b] := fun a b => by
    rw [SymplecticAtlasSanity.planeArea_apply, SymplecticAtlasSanity.planeArea_apply]
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp
  refine ((congrArg SymplecticAtlasSanity.planeArea (funext fun i => ?_)).trans
    (key (z 0) (z 1))).trans (congrArg SymplecticAtlasSanity.planeArea
      (funext fun i => by fin_cases i <;> rfl))
  exact (DFunLike.congr_fun (mfderiv_sign g v) _).trans (by fin_cases i <;> rfl)

/-- The level set of the moment map `1` divided by `±1`. -/
def signReduced : MulAction.orbitRel.Quotient ℤˣ (⊤ : Opens Plane) ≃ₜ
    reducedSpace (fun _ : (⊤ : Opens Plane) => (1 : ℤˣ)) 1 where
  toFun := Quotient.map (fun v => ⟨v, rfl⟩) fun v w h => by
    obtain ⟨g, hg⟩ := h
    exact ⟨⟨g, fun x hx => by rw [Set.mem_singleton_iff.1 hx, one_mul, mul_one]⟩, hg⟩
  invFun := Quotient.map Subtype.val fun v w h => by
    obtain ⟨g, hg⟩ := h
    exact ⟨g.1, hg⟩
  left_inv q := Quotient.inductionOn q fun _ => rfl
  right_inv q := Quotient.inductionOn q fun _ => rfl
  continuous_toFun := continuous_quot_lift _
    (continuous_quotient_mk'.comp (Continuous.subtype_mk continuous_id _))
  continuous_invFun := continuous_quot_lift _ (continuous_quotient_mk'.comp continuous_subtype_val)

/-- The chart of the plane divided by `±1`. -/
def signChart : Chart 2 (reducedSpace (fun _ : (⊤ : Opens Plane) => (1 : ℤˣ)) 1) :=
  { domain := ⊤
    Γ := ℤˣ
    cover := ⊤
    mulAction := signAction
    continuousConstSMul := signAction_continuous
    φ :=
      { toFun := fun y => signReduced.symm y.1
        invFun := fun q => ⟨signReduced q, trivial⟩
        left_inv := fun y => Subtype.ext (signReduced.apply_symm_apply y.1)
        right_inv := fun q => signReduced.symm_apply_apply q
        continuous_toFun := signReduced.symm.continuous.comp continuous_subtype_val
        continuous_invFun := signReduced.continuous.subtype_mk _ } }

/-- The plane divided by `±1`, with its area form. -/
def signAtlas : SymplecticOrbifoldAtlas 2
    (reducedSpace (fun _ : (⊤ : Opens Plane) => (1 : ℤˣ)) 1) where
  t2Space :=
    haveI := signAction_continuous
    haveI := t2Space_quotient ℤˣ 2
    signReduced.t2Space
  charts := {signChart}
  exists_mem_domain _ := ⟨signChart, rfl, trivial⟩
  form c hc := (show c = signChart from hc) ▸
    (SymplecticAtlasSanity.planeForm : SymplecticForm (𝓡 2) signChart.cover)
  contMDiff_smul := by
    rintro c rfl γ
    exact contMDiff_sign γ
  pullback_smul := by
    rintro c rfl γ
    exact pullback_sign γ
  compatible := by
    rintro c rfl d rfl x hx -
    refine ⟨signChart, rfl, hx, Transition.refl _, Transition.refl _, ?_, ?_⟩ <;>
      refine ⟨contMDiff_id, fun v => ?_, funext fun u => ?_⟩
    · show Function.Bijective (mfderiv (𝓡 2) (𝓡 2) id v)
      rw [mfderiv_id]
      exact Function.bijective_id
    · ext z
      rw [Manifold.pullback_apply]
      refine congrArg _ (funext fun i => ?_)
      exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 2) (M := (⊤ : Opens Plane))) (z i)
    · show Function.Bijective (mfderiv (𝓡 2) (𝓡 2) id v)
      rw [mfderiv_id]
      exact Function.bijective_id
    · ext z
      rw [Manifold.pullback_apply]
      refine congrArg _ (funext fun i => ?_)
      exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 2) (M := (⊤ : Opens Plane))) (z i)

/-- A continuous lift of the quotient by `±1` is `v ↦ v` or `v ↦ -v`. -/
theorem lift_eq_sign (F : (⊤ : Opens Plane) → (⊤ : Opens Plane)) (hF : Continuous F)
    (h : ∀ w, (F w).1 = w.1 ∨ (F w).1 = -w.1) :
    ∃ g : ℤˣ, F = fun w => g • w := by
  let G : Plane → Plane := fun x => (F ⟨x, trivial⟩).1
  have hG : Continuous G := continuous_subtype_val.comp (hF.comp (continuous_id.subtype_mk _))
  have hne : ∀ x : Plane, x ≠ 0 → x ≠ -x := fun x hx e => hx (by
    have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 2 [e]; simp
    simpa using this)
  have hr : 1 < Module.rank ℝ Plane := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]; norm_num
  have hconn := (isConnected_compl_singleton_of_one_lt_rank hr (0 : Plane)).isPreconnected
  have hs := isPreconnected_closed_iff.1 hconn {x | G x = x} {x | G x = -x}
    (isClosed_eq hG continuous_id) (isClosed_eq hG continuous_neg)
    (fun x _ => h ⟨x, trivial⟩)
  rcases Set.eq_empty_or_nonempty ({0}ᶜ ∩ {x | G x = x}) with he | he
  · refine ⟨-1, funext fun w => Subtype.ext ?_⟩
    show (F w).1 = (((-1 : ℤˣ) : ℤ) : ℝ) • w.1
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]
    rcases h w with hw | hw
    · rcases eq_or_ne w.1 0 with h0 | h0
      · rw [hw, h0, neg_zero]
      · exact absurd (Set.mem_inter (show w.1 ∈ ({0}ᶜ : Set Plane) from h0)
          (show w.1 ∈ {x | G x = x} from hw)) (by rw [he]; exact Set.notMem_empty _)
    · exact hw
  · refine ⟨1, funext fun w => ?_⟩
    rw [one_smul]
    refine Subtype.ext ?_
    rcases h w with hw | hw
    · exact hw
    · rcases eq_or_ne w.1 0 with h0 | h0
      · rw [hw, h0, neg_zero]
      · obtain ⟨x, hx0, hx1, hx2⟩ := hs he ⟨w.1, h0, hw⟩
        exact absurd (hx1.symm.trans hx2) (hne x hx0)

/-- The plane with `±1` acting and the area form, reduced at `1`: the orbifold `ℂ / ±1`, along
every smooth lift of whose chart the form is the pullback. -/
theorem exists_isReducedAtlas_sign :
    ∃ (_ : MulAction ℤˣ (⊤ : Opens Plane))
      (ν : (p : (⊤ : Opens Plane)) → TangentSpace (𝓡 2) p [⋀^Fin 2]→L[ℝ] ℝ)
      (A : SymplecticOrbifoldAtlas 2 (reducedSpace (fun _ : (⊤ : Opens Plane) => (1 : ℤˣ)) 1)),
      (∀ (g : ℤˣ) (v : (⊤ : Opens Plane)), (g • v).1 = ((g : ℤ) : ℝ) • v.1) ∧
        IsReducedAtlas (𝓡 2) (fun _ : (⊤ : Opens Plane) => (1 : ℤˣ)) 1 ν A := by
  refine ⟨signAction,
    (SymplecticAtlasSanity.planeForm : SymplecticForm (𝓡 2) (⊤ : Opens Plane)).toFun,
    signAtlas, fun _ _ => rfl, ?_⟩
  refine ⟨signAtlas.t2Space, signAtlas.exists_mem_domain, signAtlas.contMDiff_smul,
    signAtlas.compatible, ?_, ?_, ?_⟩
  · rintro c (rfl : c = signChart) z -
    exact ⟨Set.univ, Filter.univ_mem, id, contMDiffOn_id, fun p _ => rfl⟩
  · rintro c (rfl : c = signChart)
    refine ⟨fun w => ⟨w, rfl⟩, contMDiff_id, fun w => rfl,
      (MonoidHom.id ℤˣ).codRestrict _ fun g => Subgroup.mem_centralizer_singleton_iff.2 (by simp),
      fun g h e => congrArg Subtype.val e, fun w w' g => ⟨fun h => ⟨g.1, rfl, h⟩, ?_⟩⟩
    rintro ⟨γ, rfl, h⟩
    exact h
  rintro ⟨c, rfl : c = signChart⟩ f hf hπ
  obtain ⟨g, hg⟩ := lift_eq_sign (fun w => (f w).1) hf.continuous fun w => by
    obtain ⟨γ, hγ⟩ := Quotient.exact (hπ w)
    rcases Int.units_eq_one_or γ.1 with e | e <;>
      [left; right] <;>
      · refine (congrArg Subtype.val hγ).symm.trans ?_
        show ((((γ.1 : ℤˣ)) : ℤ) : ℝ) • w.1 = _
        simp [e]
  exact (pullback_sign g).symm.trans
    (congrArg (fun F => Manifold.pullback (𝓡 2) (𝓡 2) F
      (SymplecticAtlasSanity.planeForm : SymplecticForm (𝓡 2) (⊤ : Opens Plane)).toFun) hg.symm)

end SignPlane

section Holonomy

/-- The components are the inverses of the holonomies round the boundary circles. For loops of a
surface with `r + 1` boundary circles that generate its fundamental group in the standard way, a
flat connection with holonomy `φ` has the coordinates `φ (a i)`, `φ (b i)`, an arbitrary
`u j` that says how the frame on the circle with number `j` was chosen, and the holonomy round that
circle seen in this frame. -/
theorem surfaceMomentMap_holonomy {G : Type} [Group G] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {x : S} {g r : ℕ}
    {a b : Fin g → FundamentalGroup.Concat S x} {ℓ : Fin (r + 1) → FundamentalGroup.Concat S x}
    (h : Surface.IsStandardGeneratorSystem o x a b ℓ) (φ : FundamentalGroup.Concat S x →* G)
    (u : Fin (r + 1) → G) (hu : u 0 = 1) (j : Fin (r + 1)) :
    surfaceMomentMap (fun i => (φ (a i), φ (b i)),
        fun j => (u j.succ, (u j.succ)⁻¹ * φ (ℓ j.succ) * u j.succ)) j =
      (u j)⁻¹ * (φ (ℓ j))⁻¹ * u j := by
  refine Fin.cases ?_ (fun j => ?_) j
  · have h1 := congrArg φ h.1.2.2
    rw [map_one, map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn,
      List.ofFn_succ, List.prod_cons, ← mul_assoc] at h1
    simp only [surfaceMomentMap, Fin.cons_zero, hu, inv_one, one_mul, mul_one]
    rw [eq_inv_iff_mul_eq_one]
    have h2 := mul_eq_one_comm.1 h1
    simpa [Function.comp_def, map_commutatorElement, mul_assoc] using h2
  · simp [surfaceMomentMap, mul_assoc]

/-- Reduction in stages: imposing conjugacy classes on all components of the moment map and dividing
by the changes of the frames gives the reduced space at `1` of the product `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ` on
handles and inverse classes. -/
theorem exists_homeomorph_framedReduction {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {k r : ℕ} (κ : Fin (r + 1) → G)
    [MulAction (Fin (r + 1) → G) ((Fin k → G × G) × (Fin r → G × G))]
    (hact : ∀ (g : Fin (r + 1) → G) (q : (Fin k → G × G) × (Fin r → G × G)), g • q =
      (fun i => (g 0 * (q.1 i).1 * (g 0)⁻¹, g 0 * (q.1 i).2 * (g 0)⁻¹),
        fun j => (g 0 * (q.2 j).1 * (g j.succ)⁻¹, g j.succ * (q.2 j).2 * (g j.succ)⁻¹))) :
    let P := (Fin k → G × G) × ((j : Fin (r + 1)) → MulAction.orbit (ConjAct G) (κ j))
    letI : MulAction G P := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
    ∃ e : Quotient ((MulAction.orbitRel (Fin (r + 1) → G) _).comap
        (Subtype.val : {q : (Fin k → G × G) × (Fin r → G × G) //
            ∀ j, IsConj (κ j)⁻¹ (surfaceMomentMap q j)} →
          (Fin k → G × G) × (Fin r → G × G))) ≃ₜ
        reducedSpace (fun p : P => (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod *
          (List.ofFn fun j => (p.2 j).1).prod) 1,
      ∀ q p, p.1.1 = q.1.1 →
        (∀ j, (p.1.2 j.succ).1 = (q.1.2 j).1 * (q.1.2 j).2 * (q.1.2 j).1⁻¹) →
        e (Quotient.mk _ q) = Quotient.mk _ p :=
  FurtherTheory.SurfaceMoment.exists_homeomorph_reducedSpace κ hact

end Holonomy

section FusionSpace

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {g r : ℕ} {κ : Fin r → G} (m : OrthogonalStructure I G)

/-- For a compact group with a positive form the surface space is quasi-Hamiltonian with the
moment map `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ`, whatever manifold structure without boundary it is given, and the
form is unique: the structure cannot degenerate. -/
theorem isSurfaceFusionForm_isQuasiHamiltonian [I.Boundaryless] [T2Space G] [CompactSpace G]
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {F K : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
    [ChartedSpace K ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))]
    [IsManifold J ∞ ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))]
    {ν : (p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) →
      TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ}
    (h : m.IsSurfaceFusionForm J ν) :
    (letI : MulAction G ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) :=
      MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
    IsQuasiHamiltonian J m ν fun p =>
      (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod * (List.ofFn fun j => (p.2 j).1).prod) ∧
    ∀ ν', m.IsSurfaceFusionForm (κ := κ) J ν' → ν' = ν :=
  isQuasiHamiltonian_of_isSurfaceFusionForm m hm h

/-- Two manifold structures that carry such forms are one: the identity is smooth between
them. -/
theorem isSurfaceFusionForm_smoothStructure {F K F' K' : Type w} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'} [J'.Boundaryless]
    [ChartedSpace K ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))]
    [IsManifold J ∞ ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))]
    [ChartedSpace K' ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))]
    [IsManifold J' ∞ ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))]
    {ν : (p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) →
      TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ} (h : m.IsSurfaceFusionForm J ν)
    {ν' : (p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) →
      TangentSpace J' p [⋀^Fin 2]→L[ℝ] ℝ} (h' : m.IsSurfaceFusionForm J' ν') :
    ContMDiff J J' ∞
      fun p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) => p :=
  contMDiff_id_of_jointly_immersive J J' h.isImmersion.1 h.isImmersion.2.1 h'.isImmersion.1
    h'.isImmersion.2.1 h'.isImmersion.2.2

/-- Every number of handles and classes of a compact group with positive form has such a space,
and it is quasi-Hamiltonian. -/
theorem exists_isSurfaceFusionForm_compact [I.Boundaryless] [T2Space G] [CompactSpace G]
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (g r : ℕ) (κ : Fin r → G) :
    letI : MulAction G ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) :=
      MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
    ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k))
        ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))))
      (_ : IsManifold (𝓡 k) ∞ ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))))
      (ν : (p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) →
        TangentSpace (𝓡 k) p [⋀^Fin 2]→L[ℝ] ℝ),
      m.IsSurfaceFusionForm (𝓡 k) ν ∧ IsQuasiHamiltonian (𝓡 k) m ν fun p =>
        (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod * (List.ofFn fun j => (p.2 j).1).prod := by
  obtain ⟨k, cs, hk, τ, h₁, h₂, h₃, -, -, h₄, h₅⟩ := exists_moduliSpace (g := g) m hm κ
  exact ⟨k, cs, hk, _, ⟨⟨h₁, h₂, h₃⟩, τ, h₄, rfl⟩, h₅⟩

end FusionSpace

section Reduction

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {F K M : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M] [MulAction G M]

/-- Reduction: at a regular value of the moment map of a quasi-Hamiltonian space of a compact
group the reduced space has a symplectic atlas with the induced form. -/
theorem exists_isReducedAtlas_regularValue [I.Boundaryless] [T2Space G] [CompactSpace G]
    [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space M]
    (m : OrthogonalStructure I G) (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G} {μ : G}
    (h : IsQuasiHamiltonian J m σ Φ) (hreg : Manifold.IsRegularValueOn J I Φ μ Set.univ) :
    ∃ (n : ℕ) (A : SymplecticOrbifoldAtlas n (reducedSpace Φ μ)), IsReducedAtlas J Φ μ σ A := by
  obtain ⟨n, A, hA⟩ := h.exists_symplecticOrbifoldAtlas hm hreg
  refine ⟨n, A, A.t2Space, A.exists_mem_domain, A.contMDiff_smul, A.compatible,
    fun c hc => (hA c hc).1, fun c hc => ?_, fun c => (hA c c.2).2.1⟩
  obtain ⟨-, -, f, hf, hπ, hρ, -⟩ := hA c hc
  exact ⟨f, hf, hπ, hρ⟩

omit [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] in
/-- **Isotropy.** The symmetries that a chart gives a point of the orbifold are the stabiliser, in
the centraliser, of any point of the level set over it. So they are the same in all charts. -/
theorem isReducedAtlas_isotropy {ν : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}
    {μ : G} {n : ℕ} {𝒜 : Set (Chart n (reducedSpace Φ μ))}
    {τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsReducedAtlas J Φ μ ν τ) {c : Chart n (reducedSpace Φ μ)} (hc : c ∈ 𝒜) (w : c.cover)
    (z : {x : M // Φ x = μ}) (hz : Quotient.mk _ z = c.proj w) :
    Nonempty (MulAction.stabilizer c.Γ w ≃*
      MulAction.stabilizer (Subgroup.centralizer ({μ} : Set G)) z.1) := by
  obtain ⟨f, -, hπ, ρ, hρ, hf⟩ := h.exists_lift c hc
  let S := MulAction.stabilizer (Subgroup.centralizer ({μ} : Set G)) (f w).1
  let φ : MulAction.stabilizer c.Γ w →* S :=
    (ρ.comp (Subgroup.subtype _)).codRestrict S fun γ => (hf w w _).2 ⟨γ, rfl, γ.2⟩
  have hφ : Function.Bijective φ := ⟨fun γ γ' e => Subtype.ext (hρ (congrArg Subtype.val e)),
    fun g => by
      obtain ⟨γ, hγ, hw⟩ := (hf w w g.1).1 g.2
      exact ⟨⟨γ, hw⟩, Subtype.ext hγ⟩⟩
  have ho : MulAction.orbitRel (Subgroup.centralizer ({μ} : Set G)) M (f w).1 z.1 :=
    Quotient.exact (s := (MulAction.orbitRel _ M).comap Subtype.val) ((hπ w).trans hz.symm)
  exact ⟨(MulEquiv.ofBijective φ hφ).trans (MulAction.stabilizerEquivStabilizerOfOrbitRel ho)⟩

omit [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] in
/-- The two-form is basic on the lifts: two smooth lifts of a chart pull it back to one form. -/
theorem isReducedAtlas_basic {ν : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}
    {μ : G} {n : ℕ} {𝒜 : Set (Chart n (reducedSpace Φ μ))}
    {τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsReducedAtlas J Φ μ ν τ) (c : 𝒜) (f f' : c.1.cover → {p : M // Φ p = μ})
    (hf : ContMDiff (𝓡 n) J ∞ fun w => (f w).1) (hf' : ContMDiff (𝓡 n) J ∞ fun w => (f' w).1)
    (hπ : ∀ w, Quotient.mk _ (f w) = c.1.proj w) (hπ' : ∀ w, Quotient.mk _ (f' w) = c.1.proj w) :
    Manifold.pullback (𝓡 n) J (fun w => (f w).1) ν =
      Manifold.pullback (𝓡 n) J (fun w => (f' w).1) ν :=
  (h.eq_pullback c f hf hπ).symm.trans (h.eq_pullback c f' hf' hπ')

omit [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] in
/-- The induced form is unique: a smooth transition between charts of two atlases that have the
form induced from `ν` preserves the forms. -/
theorem isReducedAtlas_unique {ν : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}
    {μ : G} {n : ℕ} {𝒜 𝒜' : Set (Chart n (reducedSpace Φ μ))}
    {τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ}
    {τ' : (c : 𝒜') → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsReducedAtlas J Φ μ ν τ) (h' : IsReducedAtlas J Φ μ ν τ')
    (c : 𝒜) (c' : 𝒜') (s : c.1.Transition c'.1) (hs : ContMDiff (𝓡 n) (𝓡 n) ∞ s.lift) :
    Manifold.pullback (𝓡 n) (𝓡 n) s.lift (τ' c') = τ c := by
  obtain ⟨f, hf, hπ, -⟩ := h'.exists_lift c' c'.2
  rw [h'.eq_pullback c' f hf hπ, h.eq_pullback c (fun w => f (s.lift w)) (hf.comp hs)
    fun w => (hπ _).trans (s.proj_lift w)]
  funext w
  ext z
  rw [Manifold.pullback_apply, Manifold.pullback_apply]
  have := mfderiv_comp w ((hf.mdifferentiable (by simp)) (s.lift w))
    ((hs.mdifferentiable (by simp)) w)
  exact congrArg (ν _) (funext fun i => (DFunLike.congr_fun this (z i)).symm)

omit [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] in
/-- If the induced forms are symplectic, the charts with them are a symplectic orbifold. -/
theorem exists_symplecticOrbifoldAtlas_of_isReducedAtlas
    {ν : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G} {μ : G} {n : ℕ}
    {𝒜 : Set (Chart n (reducedSpace Φ μ))} {τ : (c : 𝒜) → SymplecticForm (𝓡 n) c.1.cover}
    (h : IsReducedAtlas J Φ μ ν fun c => (τ c).toFun) :
    ∃ A : SymplecticOrbifoldAtlas n (reducedSpace Φ μ), A.charts = 𝒜 ∧
      ∀ c hc hc', A.form c hc = τ ⟨c, hc'⟩ := by
  refine ⟨⟨h.t2Space, 𝒜, h.exists_mem_domain, fun c hc => τ ⟨c, hc⟩, h.contMDiff_smul,
    fun c hc γ => ?_, h.compatible, fun c hc d hd v w e => ?_⟩, rfl, fun c _ _ => rfl⟩
  · obtain ⟨f, hf, hπ, -⟩ := h.exists_lift c hc
    rw [h.eq_pullback ⟨c, hc⟩ f hf hπ, pullback_pullback_opens hf (h.contMDiff_smul c hc γ)]
    exact isReducedAtlas_basic h ⟨c, hc⟩ (fun w => f (γ • w)) f
      (hf.comp (h.contMDiff_smul c hc γ)) hf (fun w => (hπ _).trans (proj_smul c γ w)) hπ
  · obtain ⟨z, hz⟩ := Quotient.exists_rep (c.proj v)
    obtain ⟨a⟩ := isReducedAtlas_isotropy h hc v z hz
    obtain ⟨b⟩ := isReducedAtlas_isotropy h hd w z (hz.trans e)
    exact ⟨a.trans b.symm⟩

omit [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] in
/-- The empty set of charts is an atlas just where the value is not taken. -/
theorem isReducedAtlas_empty_iff (Φ : M → G) (μ : G)
    (ν : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) :
    IsReducedAtlas J Φ μ ν (𝒜 := (∅ : Set (Chart n (reducedSpace Φ μ))))
      (fun c => absurd c.2 (Set.notMem_empty c.1)) ↔ ∀ x, Φ x ≠ μ := by
  refine ⟨fun h x hx => ?_, fun h => ?_⟩
  · obtain ⟨c, hc, -⟩ := h.exists_mem_domain (Quotient.mk _ ⟨x, hx⟩)
    exact Set.notMem_empty c hc
  · have : IsEmpty (reducedSpace Φ μ) :=
      ⟨fun q => Quotient.inductionOn q fun x => absurd x.2 (h x.1)⟩
    exact ⟨inferInstance, isEmptyElim, fun c hc => absurd hc (Set.notMem_empty c),
      fun c hc => absurd hc (Set.notMem_empty c), fun c hc => absurd hc (Set.notMem_empty c),
      fun c hc => absurd hc (Set.notMem_empty c), fun c => absurd c.2 (Set.notMem_empty c.1)⟩

omit [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] in
/-- A second group `L` that commutes with the first and keeps the moment map acts on the orbifold:
in the charts of any reduced atlas its action is smooth. -/
theorem isReducedAtlas_secondGroup {ν : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}
    {μ : G} {n : ℕ} {𝒜 : Set (Chart n (reducedSpace Φ μ))}
    {τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsReducedAtlas J Φ μ ν τ) {E' H' L : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace L] [ChartedSpace H' L]
    [Group L] [MulAction L M] [SMulCommClass G L M] [ContMDiffSMul I' J ∞ L M]
    (hΦ : ∀ (l : L) (x : M), Φ (l • x) = Φ x) {c d : Chart n (reducedSpace Φ μ)} (hc : c ∈ 𝒜)
    (hd : d ∈ 𝒜) {l : L} {w : c.cover} {z z' : {x : M // Φ x = μ}}
    (hz : Quotient.mk _ z = c.proj w) (hl : z'.1 = l • z.1) (hz' : Quotient.mk _ z' ∈ d.domain) :
    ∃ V : Set (L × c.cover), IsOpen V ∧ (l, w) ∈ V ∧ ∃ a : L × c.cover → d.cover,
      ContMDiffOn (I'.prod (𝓡 n)) (𝓡 n) ∞ a V ∧ ∀ q ∈ V, ∀ z z' : {x : M // Φ x = μ},
        Quotient.mk _ z = c.proj q.2 → z'.1 = q.1 • z.1 → Quotient.mk _ z' = d.proj (a q) :=
  FurtherNotions.ReducedAtlas.exists_contMDiffOn_smul h hΦ hc hd hz hl hz'

/-- **Reduction by one factor.** A space of `G × G'` with all the properties of a quasi-Hamiltonian
space except perhaps minimal degeneracy is reduced at a regular value of the first component of its
moment map. The factor `G'` acts on the orbifold: smoothly in the charts, preserving the induced
forms. In terms of a lift of each chart, the forms and the second component of the moment map have
the same properties for `G'`, and minimal degeneracy is inherited. -/
theorem exists_isReducedAtlas_factor [I.Boundaryless] [T2Space G] [CompactSpace G]
    [FiniteDimensional ℝ F] [J.Boundaryless] {N : Type w} [TopologicalSpace N] [ChartedSpace K N]
    [T2Space N] [IsManifold J ∞ N] {E' H' G' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [I'.Boundaryless] [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    [MulAction (G × G') N] (m : OrthogonalStructure I G) (m' : OrthogonalStructure I' G')
    {σ : (x : N) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : N → G × G'} {f : G}
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (hs : ContMDiffSMul (I.prod I') J ∞ (G × G') N) (hσ : Manifold.IsSmoothForm J σ)
    (hΦ : ContMDiff J (I.prod I') ∞ Φ) (hΦs : ∀ (g : G × G') (x : N), Φ (g • x) = g * Φ x * g⁻¹)
    (hinv : ∀ g : G × G', Manifold.pullback J J (fun x : N => g • x) σ = σ)
    (hd : Manifold.extDeriv J σ = -Manifold.pullback J (I.prod I') Φ (m.prod m').cartanThreeForm)
    (hmom : ∀ (ξ : GroupLieAlgebra (I.prod I') (G × G')) (x : N) (v : TangentSpace J x),
      σ x ![generatingVectorField (I.prod I') J ξ x, v] = 1 / 2 * (m.prod m').form
        (show E × E' from Manifold.pullback J (I.prod I') Φ
          (leftMaurerCartan (I.prod I') + rightMaurerCartan (I.prod I')) x ![v]) ξ)
    (hreg : Manifold.IsRegularValueOn J I (fun x => (Φ x).1) f Set.univ) :
    letI : MulAction G N := MulAction.compHom N (MonoidHom.inl G G')
    ∃ (n : ℕ) (𝒜 : Set (Chart n (reducedSpace (fun x => (Φ x).1) f)))
      (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ),
      IsReducedAtlas J (fun x => (Φ x).1) f σ τ ∧
      (∀ (c d : 𝒜) (l : G') (w : c.1.cover) (z z' : {x : N // (Φ x).1 = f}),
        Quotient.mk _ z = c.1.proj w → z'.1 = ((1, l) : G × G') • z.1 →
        Quotient.mk _ z' ∈ d.1.domain →
        ∃ V : Set (G' × c.1.cover), IsOpen V ∧ (l, w) ∈ V ∧ ∃ a : G' × c.1.cover → d.1.cover,
          ContMDiffOn (I'.prod (𝓡 n)) (𝓡 n) ∞ a V ∧
          (∀ q ∈ V, ∀ z z' : {x : N // (Φ x).1 = f}, Quotient.mk _ z = c.1.proj q.2 →
            z'.1 = ((1, q.1) : G × G') • z.1 → Quotient.mk _ z' = d.1.proj (a q)) ∧
          ∀ q ∈ V, Manifold.pullback (𝓡 n) (𝓡 n) (fun v => a (q.1, v)) (τ d) q.2 = τ c q.2) ∧
      ∀ c : 𝒜, ∃ h : c.1.cover → {x : N // (Φ x).1 = f},
        ContMDiff (𝓡 n) J ∞ (fun w => (h w).1) ∧ (∀ w, Quotient.mk _ (h w) = c.1.proj w) ∧
        Manifold.extDeriv (𝓡 n) (τ c) =
          -Manifold.pullback (𝓡 n) I' (fun w => (Φ (h w).1).2) m'.cartanThreeForm ∧
        (∀ w (u v : TangentSpace (𝓡 n) w) (ξ : E × E'),
          mfderiv (𝓡 n) J (fun w => (h w).1) w u =
            generatingVectorField (I.prod I') J (G := G × G') ξ (h w).1 →
          τ c w ![u, v] = 1 / 2 * m'.form (show E' from Manifold.pullback (𝓡 n) I'
            (fun w => (Φ (h w).1).2) (leftMaurerCartan I' + rightMaurerCartan I') w ![v]) ξ.2) ∧
        ((∀ x (v : TangentSpace J x), (∀ w, σ x ![v, w] = 0) → ∃ ξ : E × E',
            adjointRep (I.prod I') (Φ x) ξ = -ξ ∧
              generatingVectorField (I.prod I') J (G := G × G') ξ x = v) →
          ∀ w (v : TangentSpace (𝓡 n) w), (∀ u, τ c w ![v, u] = 0) ↔
            ∃ ξ : E × E', adjointRep I f ξ.1 = ξ.1 ∧ adjointRep I' (Φ (h w).1).2 ξ.2 = -ξ.2 ∧
              generatingVectorField (I.prod I') J (G := G × G') ξ (h w).1 =
                mfderiv (𝓡 n) J (fun w => (h w).1) w v) :=
  FurtherNotions.ReducedAtlas.exists_isReducedAtlas_factor m m' hm hs hσ hΦ hΦs hinv hd hmom hreg

/-- **A conjugacy class by reduction.** The double `G × G` reduced at `f` along its second factor is
the class of `f⁻¹`: the charts are immersed in `G` by the first component of the moment map and
carry the two-form of the class, which is degenerate in general and vanishes if `f²` is central. -/
theorem exists_isReducedAtlas_double [I.Boundaryless] [T2Space G] [CompactSpace G]
    (m : OrthogonalStructure I G) (hm : ∀ X, X ≠ 0 → 0 < m.form X X) [act : MulAction G (G × G)]
    (hsmul : ∀ (g : G) (p : G × G), act.toSMul.smul g p = (p.1 * g⁻¹, g * p.2)) (f : G) :
    ∃ (n : ℕ) (𝒜 : Set (Chart n (reducedSpace (fun p : G × G => p.1⁻¹ * p.2⁻¹) f)))
      (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ)
      (e : reducedSpace (fun p : G × G => p.1⁻¹ * p.2⁻¹) f ≃ₜ MulAction.orbit (ConjAct G) f⁻¹),
      IsReducedAtlas (I.prod I) (fun p : G × G => p.1⁻¹ * p.2⁻¹) f m.doubleForm τ ∧
      (∀ p, (e (Quotient.mk _ p) : G) = p.1.1 * p.1.2) ∧
      ∀ c : 𝒜, ContMDiff (𝓡 n) I ∞ (fun w => (e (c.1.proj w) : G)) ∧
        (∀ w v, mfderiv (𝓡 n) I (fun w => (e (c.1.proj w) : G)) w v = 0 → v = 0) ∧
        m.IsConjugacyClassForm (𝓡 n) (fun w => (e (c.1.proj w) : G)) (τ c) ∧
        ((∀ g, f * f * g = g * (f * f)) → τ c = 0) :=
  FurtherNotions.ReducedAtlas.exists_isReducedAtlas_double m hm hsmul f

end Reduction

section TwoSheets

open TwoSheets

/-- A form that is not basic induces nothing: on two sheets exchanged by `±1`, area on one and
twice the area on the other, although along a lift to one sheet the pullback is symplectic. -/
theorem not_isReducedAtlas_twoSheets :
    ∀ [MulAction ℤˣ sheets],
      (∀ (g : ℤˣ) (v : sheets), (g • v).1 = ((g : ℤ) : ℝ) • v.1) →
      ∀ (ν : (p : sheets) → TangentSpace (𝓡 2) p [⋀^Fin 2]→L[ℝ] ℝ),
        (∀ (p : sheets) (z : Fin 2 → EuclideanSpace ℝ (Fin 2)),
          ν p z = (if 0 < p.1 0 then 1 else 2) * (z 0 0 * z 1 1 - z 1 0 * z 0 1)) →
        ∀ A : SymplecticOrbifoldAtlas 2 (reducedSpace (fun _ : sheets => (1 : ℤˣ)) 1),
          ¬ IsReducedAtlas (𝓡 2) (fun _ : sheets => (1 : ℤˣ)) 1 ν A := by
  intro _ hact ν hν A h
  obtain ⟨c, hc, hx⟩ := A.exists_mem_domain
    (Quotient.mk _ ⟨⟨EuclideanSpace.single 0 1, by simp [sheets]⟩, rfl⟩)
  obtain ⟨u, -⟩ := (range_proj c).ge hx
  obtain ⟨f, hf, hπ, -⟩ := h.exists_lift c hc
  have hp := h.eq_pullback ⟨c, hc⟩
  let f' : c.cover → {p : sheets // (1 : ℤˣ) = 1} := fun w => ⟨(-1 : ℤˣ) • (f w).1, rfl⟩
  have hval : ∀ w, (f' w).1.1 = -(f w).1.1 := fun w => by
    show ((-1 : ℤˣ) • (f w).1).1 = _
    rw [hact]
    simp
  have hπ' : ∀ w, Quotient.mk _ (f' w) = c.proj w := fun w => by
    rw [← hπ w]
    exact Quotient.sound ⟨⟨-1, Subgroup.mem_centralizer_singleton_iff.2 (by simp)⟩, rfl⟩
  have hfv : ContMDiff (𝓡 2) (𝓡 2) ∞ fun w => (f w).1.1 := contMDiff_subtype_val.comp hf
  have hf' : ContMDiff (𝓡 2) (𝓡 2) ∞ fun w => (f' w).1 := fun w => by
    refine (ContMDiffAt.subtypeVal_comp_iff _ _ w).1 ?_
    rw [show (Subtype.val ∘ fun w => (f' w).1) = fun w => -(f w).1.1 from funext hval]
    exact hfv.neg w
  suffices h0 : ∀ b : EuclideanSpace ℝ (Fin 2),
      (A.form c hc).toFun u ![EuclideanSpace.single 0 1, b] = 0 by
    have h1 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) = 0 :=
      (A.form c hc).nondegenerate u (EuclideanSpace.single 0 1) h0
    simp at h1
  intro b
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) (fun w => (f w).1.1) u
  have hL : ∀ z : EuclideanSpace ℝ (Fin 2),
      @id (EuclideanSpace ℝ (Fin 2)) (mfderiv (𝓡 2) (𝓡 2) (fun w => (f w).1) u z) = L z :=
    fun z => DFunLike.congr_fun (mfderiv_into_opens hf u) z
  have hL' : ∀ z : EuclideanSpace ℝ (Fin 2),
      @id (EuclideanSpace ℝ (Fin 2)) (mfderiv (𝓡 2) (𝓡 2) (fun w => (f' w).1) u z) = -L z := by
    intro z
    refine (DFunLike.congr_fun (mfderiv_into_opens hf' u) z).trans ?_
    rw [show (Subtype.val ∘ fun w => (f' w).1) = -(fun w => (f w).1.1) from funext hval,
      mfderiv_neg]
    rfl
  have key : ∀ (F : c.cover → {p : sheets // (1 : ℤˣ) = 1}) (T : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)),
      (ContMDiff (𝓡 2) (𝓡 2) ∞ fun w => (F w).1) → (∀ w, Quotient.mk _ (F w) = c.proj w) →
      (∀ z, @id (EuclideanSpace ℝ (Fin 2)) (mfderiv (𝓡 2) (𝓡 2) (fun w => (F w).1) u z) = T z) →
      (A.form c hc).toFun u ![EuclideanSpace.single 0 1, b] =
        (if 0 < (F u).1.1 0 then 1 else 2) * (T (EuclideanSpace.single 0 1) 0 * T b 1 -
          T b 0 * T (EuclideanSpace.single 0 1) 1) := by
    intro F T hF hπF hT
    refine (congrArg (fun β => β u ![EuclideanSpace.single 0 1, b]) (hp F hF hπF)).trans ?_
    refine (Manifold.pullback_apply _ _ _ _).trans ((hν (F u).1 _).trans ?_)
    exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 2) =>
      (if 0 < (F u).1.1 0 then (1 : ℝ) else 2) * (a 0 * b 1 - b 0 * a 1)) (hT _) (hT b)
  have e₁ := key f L hf hπ hL
  have e₂ := key f' (fun z => -L z) hf' hπ' hL'
  have h0 : (f' u).1.1 0 = -((f u).1.1 0) := by rw [hval]; rfl
  simp only [h0, PiLp.neg_apply, neg_mul_neg] at e₂
  have hne : (f u).1.1 0 ≠ 0 := (f u).1.2
  rcases lt_or_gt_of_ne hne with hs | hs
  · rw [if_neg (not_lt.2 hs.le)] at e₁
    rw [if_pos (neg_pos.2 hs)] at e₂
    linarith
  · rw [if_pos hs] at e₁
    rw [if_neg (not_lt.2 (neg_nonpos.2 hs.le))] at e₂
    linarith

end TwoSheets

end

open AffineGroup ChainFactorization.ClassicalCharacterVariety in
/-- For one boundary circle the moment map at points of an affine group is given by the comorphism
of the moment map of the character variety of a closed surface. -/
theorem surfaceMomentMap_eq_comorphism {H A : Type*} [CommRing H] [HopfAlgebra ℂ H] [CommRing A]
    [Algebra ℂ A] {g : ℕ} (ρ : Loops g → Points ℂ H A) :
    surfaceMomentMap (fun i => (ρ (.inl i), ρ (.inr i)), fun j : Fin 0 => j.elim0) 0 =
      Points.of ((framedLift ρ).comp (momentMap H g)) :=
  SharedLemmasB.SurfaceMoment.surfaceMomentMap_eq ρ _

end LieGroup.ModuliSanity
