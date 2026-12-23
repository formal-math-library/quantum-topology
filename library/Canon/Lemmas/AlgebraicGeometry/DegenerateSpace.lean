import Canon.Lemmas.AlgebraicGeometry.SymplecticSpace

/-!
# A Poisson bracket on four-space which degenerates along a hyperplane

The bracket `x₁ (∂/∂x₁ ∧ ∂/∂y₁) + ∂/∂x₂ ∧ ∂/∂y₂` is non-degenerate on the affine open sets on which
`x₁` is a unit and on no other.  The plane `x₁ = x₂ = 0` is closed under it.
-/

noncomputable section

universe u

namespace AlgebraicGeometry.SymplecticSpace

open CategoryTheory TopologicalSpace MvPolynomial

variable {k : Type u} [CommRing k]

/-- The bracket which degenerates along `x₁ = 0`. -/
def degBrack (U : (space k).Opens) (f g : Γ(space k, U)) : Γ(space k, U) :=
  coord U 0 * (d 0 U f * d 1 U g - d 1 U f * d 0 U g) +
    (d 2 U f * d 3 U g - d 3 U f * d 2 U g)

theorem degBrack_self {U : (space k).Opens} (f : Γ(space k, U)) : degBrack U f f = 0 := by
  simp only [degBrack]; ring

theorem degBrack_jacobi {U : (space k).Opens} (f g h : Γ(space k, U)) :
    degBrack U f (degBrack U g h) =
      degBrack U (degBrack U f g) h + degBrack U g (degBrack U f h) := by
  have e0 : d 0 U (coord U 0) = 1 := by simp [d_coord]
  have e1 : d 1 U (coord U 0) = 0 := by simp [d_coord]
  have e2 : d 2 U (coord U 0) = 0 := by simp [d_coord]
  have e3 : d 3 U (coord U 0) = 0 := by simp [d_coord]
  simp only [degBrack, map_add, map_sub, d_mul, e0, e1, e2, e3, d_comm 1 0, d_comm 2 0,
    d_comm 3 0, d_comm 2 1, d_comm 3 1, d_comm 3 2]
  ring

theorem degBrack_mul {U : (space k).Opens} (f g h : Γ(space k, U)) :
    degBrack U f (g * h) = degBrack U f g * h + g * degBrack U f h := by
  simp only [degBrack, d_mul]; ring

/-- The Poisson algebra of the degenerate bracket on the sections over an open set. -/
def degPoisson (U : (space k).Opens) [Algebra k Γ(space k, U)]
    (hU : ∀ c, algebraMap k Γ(space k, U) c = specConst U (C c)) :
    PoissonAlgebra k Γ(space k, U) :=
  have hd : ∀ i (c : k) (s : Γ(space k, U)), d i U (c • s) = c • d i U s := fun i c s => by
    rw [Algebra.smul_def, Algebra.smul_def, d_mul, hU, d_specConst, pderiv_C, map_zero, zero_mul,
      add_zero]
  { bracket := LinearMap.mk₂ k (degBrack U)
      (fun a b c => by simp only [degBrack, map_add]; ring)
      (fun r a b => by simp only [degBrack, hd]; simp only [Algebra.smul_def]; ring)
      (fun a b c => by simp only [degBrack, map_add]; ring)
      (fun r a b => by simp only [degBrack, hd]; simp only [Algebra.smul_def]; ring)
    bracket_self := degBrack_self
    jacobi := degBrack_jacobi
    leibniz := degBrack_mul }

theorem map_coord {U V : (space k).Opens} (h : V ≤ U) (i : Fin 4) :
    ((space k).presheaf.map (homOfLE h).op).hom (coord U i) = coord V i :=
  rfl

theorem map_degBrack {U V : (space k).Opens} (h : V ≤ U) (f g : Γ(space k, U)) :
    ((space k).presheaf.map (homOfLE h).op).hom (degBrack U f g) =
      degBrack V (((space k).presheaf.map (homOfLE h).op).hom f)
        (((space k).presheaf.map (homOfLE h).op).hom g) := by
  simp only [degBrack, map_add, map_sub, map_mul, map_coord h, d, specDeriv_map]

/-- The open set on which `x₁` does not vanish. -/
abbrev hyperplaneCompl : (space k).Opens := PrimeSpectrum.basicOpen (X 0 : Coord k)

theorem isUnit_coord {V : (space k).Opens} (h : V ≤ hyperplaneCompl) :
    IsUnit (coord V 0) := by
  let s : Γ(space k, ⊤) := coord ⊤ 0
  have e : (space k).basicOpen s = hyperplaneCompl := basicOpen_eq_of_affine _
  have hu := RingedSpace.isUnit_res_basicOpen (space k).toSheafedSpace s
  exact hu.map ((space k).presheaf.map (homOfLE (h.trans e.ge)).op).hom

theorem mem_hyperplaneCompl {V : (space k).Opens} (h : IsUnit (coord V 0)) (x : V) :
    x.1 ∈ (hyperplaneCompl : (space k).Opens) := by
  intro hx
  have hu := h.map (specValue x)
  rw [coord, specValue_specConst] at hu
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ (specPoint x).asIdeal _).1 hu hx

theorem bijective_lift_degBrack {V : (space k).Opens} (hV : IsAffineOpen V)
    (h : V ≤ hyperplaneCompl) [Algebra k Γ(space k, V)]
    (hk : ∀ c, algebraMap k Γ(space k, V) c = specConst V (C c))
    (H : Derivation k Γ(space k, V) (Derivation k Γ(space k, V) Γ(space k, V)))
    (hH : ∀ f g, H f g = degBrack V f g) : Function.Bijective H.liftKaehlerDifferential :=
  bijective_lift_of_coord hV hk H ![coord V 0, -coord V 0, 1, -1]
    (fun i => by fin_cases i <;> simp [isUnit_coord h])
    fun i g => by rw [hH]; fin_cases i <;> simp [degBrack, d_coord, partner]

theorem not_surjective_lift_degBrack {V : (space k).Opens} {x : space k} (hxV : x ∈ V)
    (hx : x ∉ (hyperplaneCompl : (space k).Opens)) [Algebra k Γ(space k, V)]
    (hk : ∀ c, algebraMap k Γ(space k, V) c = specConst V (C c))
    (H : Derivation k Γ(space k, V) (Derivation k Γ(space k, V) Γ(space k, V)))
    (hH : ∀ f g, H f g = degBrack V f g) : ¬ Function.Surjective H.liftKaehlerDifferential := by
  intro hs
  let E : Derivation k Γ(space k, V) Γ(space k, V) :=
    Derivation.mk' ((poisson V hk).bracket (coord V 0)) fun a b => by
      rw [(poisson V hk).leibniz, smul_eq_mul, smul_eq_mul,
        mul_comm ((poisson V hk).bracket (coord V 0) a), add_comm]
  obtain ⟨ω, hω⟩ := hs E
  have hE : E (coord V 1) = 1 := by
    show brack V (coord V 0) (coord V 1) = 1
    simp [brack, d_coord]
  have hdvd : ∀ ω, coord V 0 ∣ H.liftKaehlerDifferential ω (coord V 1) := fun ω => by
    have hω : ω ∈ Submodule.span Γ(space k, V)
        (Set.range (KaehlerDifferential.D k Γ(space k, V))) :=
      KaehlerDifferential.span_range_derivation k Γ(space k, V) ▸ Submodule.mem_top
    induction hω using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, rfl⟩ := hy
      rw [Derivation.liftKaehlerDifferential_comp_D, hH]
      exact ⟨d 0 V f, by simp [degBrack, d_coord]⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, Derivation.add_apply]; exact ha.add hb
    | smul r a _ ha => rw [map_smul, Derivation.smul_apply, smul_eq_mul]; exact ha.mul_left r
  have hu : coord V 0 ∣ 1 := hE ▸ hω ▸ hdvd ω
  exact hx (mem_hyperplaneCompl (isUnit_of_dvd_one hu) ⟨x, hxV⟩)

/-- The restriction to the plane `x₁ = x₂ = 0`. -/
def boundaryMap : Coord k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![0, X 0, 0, X 1]

theorem surjective_boundaryMap : Function.Surjective (boundaryMap (k := k)) :=
  surjective_of_X fun j => ⟨![1, 3] j, by fin_cases j <;> simp [boundaryMap]⟩

theorem boundaryMap_pderiv (f : Coord k) :
    boundaryMap (pderiv 3 f) = pderiv 1 (boundaryMap f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [boundaryMap]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, h]
    fin_cases n <;> simp [boundaryMap]

theorem app_degBrack_eq_zero {V : (space k).Opens} (f g : Γ(space k, V))
    (hf : ((planeIn boundaryMap).app V).hom f = 0)
    (hg : ((planeIn boundaryMap).app V).hom g = 0) :
    ((planeIn boundaryMap).app V).hom (degBrack V f g) = 0 := by
  have hc : ((planeIn (boundaryMap (k := k))).app V).hom (coord V 0) = 0 := by
    refine specValue_injective fun x => ?_
    refine (specValue_app _ _ _).trans
      ((Localization.localRingHom_to_map _ _ _ _ (X 0 : Coord k)).trans ?_)
    rw [map_zero (specValue x)]
    simp [boundaryMap]
  have h3 := app_d_eq_zero (V := V) _ 3 1 (boundaryMap_pderiv (k := k))
  simp only [degBrack, map_add, map_sub, map_mul, hc, h3 f hf, h3 g hg]
  ring

theorem boundary_notMem (x : Spec (.of (MvPolynomial (Fin 2) k))) :
    planeIn boundaryMap x ∉ (hyperplaneCompl : (space k).Opens) := fun h =>
  h (show boundaryMap (X 0 : Coord k) ∈ (show PrimeSpectrum _ from x).asIdeal by
    simp [boundaryMap])

end AlgebraicGeometry.SymplecticSpace
