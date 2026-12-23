import Canon.Lemmas.ClassicalLanglands.SquareRoot.RegularCentralizer
import Canon.NumberTheory.Automorphic.LGroup.Parameter.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The complex points of a reductive group are connected

The points of the big cell `U⁻ × T × U⁺` form a connected set, being parametrised by a complex
vector space through the exponential function, and every point of the group lies with `1` in a
translate of the big cell.
-/

noncomputable section

open HopfAlgebra LanglandsDual WithConv

namespace ComplementaryLemmas

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

attribute [local instance] LanglandsDual.pointsTopology

/-- A map to `G(ℂ)` is continuous if its composite with every function of `G` is. -/
theorem continuous_points {S : Type*} [TopologicalSpace S] {f : S → Points ℂ H ℂ}
    (hf : ∀ h, Continuous fun s => (f s).toAlgHom h) : Continuous f :=
  continuous_induced_rng.2 (continuous_pi hf)

/-- The functions of `G` are continuous on `G(ℂ)`. -/
theorem continuous_apply_points (h : H) : Continuous fun g : Points ℂ H ℂ => g.toAlgHom h :=
  (continuous_apply h).comp continuous_induced_dom

/-- The value of a function at a product, as the value of a translate. -/
theorem mul_apply_points (g c : Points ℂ H ℂ) (h : H) : (g * c).toAlgHom h = g.toAlgHom
    (TensorProduct.rid ℂ H (c.toAlgHom.toLinearMap.lTensor H (Coalgebra.comul h))) := by
  have key : ∀ y : TensorProduct ℂ H H,
      Algebra.TensorProduct.lift g.toAlgHom c.toAlgHom (fun _ _ => .all ..) y =
        g.toAlgHom (TensorProduct.rid ℂ H (c.toAlgHom.toLinearMap.lTensor H y)) := fun y => by
    induction y with
    | zero => simp only [map_zero]
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  change ((g : WithConv (H →ₐ[ℂ] ℂ)) * c).ofConv h = _
  rw [AlgHom.convMul_apply]
  exact key _

/-- Right translation is continuous on `G(ℂ)`. -/
theorem continuous_mul_right_points (c : Points ℂ H ℂ) : Continuous fun g => g * c :=
  continuous_points fun h => by
    simp only [mul_apply_points _ c h]
    exact continuous_apply_points _

variable {X : Type} [AddCommGroup X]

/-- The one-parameter family `x ↦ exp(s l(x))` of points of a torus. -/
def expPoint (l : X →+ ℂ) (s : ℂ) : Multiplicative X →* ℂ where
  toFun x := Complex.exp (s * l x.toAdd)
  map_one' := by simp
  map_mul' x y := by rw [← Complex.exp_add, toAdd_mul, map_add, mul_add]

/-- A point of a torus is the exponential of an additive map. -/
theorem exists_expPoint [Module.Free ℤ X] (t : Multiplicative X →* ℂ) :
    ∃ l : X →+ ℂ, expPoint l 1 = t := by
  let e := Module.Free.chooseBasis ℤ X
  let l : X →ₗ[ℤ] ℂ := e.constr ℤ fun i => Complex.log (t (Multiplicative.ofAdd (e i)))
  let f : (Multiplicative X →* ℂ) → X →ₗ[ℤ] Additive ℂˣ := fun t =>
    (MonoidHom.toAdditiveRight t.toHomUnits).toIntLinearMap
  have h : f (expPoint l.toAddMonoidHom 1) = f t := e.ext fun i => by
    refine congrArg Additive.ofMul (Units.ext ?_)
    change Complex.exp (1 * l (e i)) = t (Multiplicative.ofAdd (e i))
    rw [one_mul, e.constr_basis]
    exact Complex.exp_log (t.toHomUnits (Multiplicative.ofAdd (e i))).ne_zero
  exact ⟨l.toAddMonoidHom, MonoidHom.ext fun x =>
    congrArg (fun g : X →ₗ[ℤ] Additive ℂˣ => ((g x.toAdd).toMul : ℂ)) h⟩

variable {ι : Type}

/-- The functions on `U⁻ × T × U⁺` are continuous along the curve with coordinates
`(exp(s l), s a)`. -/
theorem continuous_cellEval (l : X →+ ℂ) (a : ι → ℂ) (p : MvPolynomial ι (AddMonoidAlgebra ℂ X)) :
    Continuous fun s : ℂ => cellEval (k := ℂ) (expPoint l s) (s • a) p := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    simp only [cellEval_C]
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, continuous_const]
    | add f g hf hg => simp only [map_add]; exact hf.add hg
    | single x c =>
      simp only [AddMonoidAlgebra.lift_single]
      exact (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).const_smul c
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, cellEval_X, Pi.smul_apply]
    exact hp.mul (continuous_id.smul continuous_const)

variable {Y : Type} [Finite ι] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]

omit [Finite ι] [Module.Finite ℤ X] in
/-- The points of the big cell lie in the component of the unit. -/
theorem cellPoint_mem_connectedComponent [Module.Free ℤ X] {torus : H →ₐc[ℂ] AddMonoidAlgebra ℂ X}
    {root : ι → X} {u : ι → (H →ₐ[ℂ] Polynomial ℂ)}
    (hu : ∀ i, IsRootHom (torus : H →ₐ[ℂ] AddMonoidAlgebra ℂ X) (root i) (u i)) (lneg lpos : List ι)
    (t : Multiplicative X →* ℂ) (a : ι → ℂ) :
    cellPoint torus u lneg lpos t a ∈ connectedComponent (1 : Points ℂ H ℂ) := by
  obtain ⟨l, rfl⟩ := exists_expPoint t
  let γ : ℂ → Points ℂ H ℂ := fun s => cellPoint torus u lneg lpos (expPoint l s) (s • a)
  have hγ : Continuous γ := continuous_points fun h => by
    simp only [γ, toAlgHom_cellPoint]
    exact continuous_cellEval l a _
  have h0 : γ 0 = 1 := by
    simp only [γ, zero_smul]
    rw [cellPoint_zero hu, ← torusPoint_one torus]
    congr 1
    exact MonoidHom.ext fun x => by simp [expPoint]
  have h1 : γ 1 = cellPoint torus u lneg lpos (expPoint l 1) a := by simp only [γ, one_smul]
  rw [← h0, ← h1]
  exact (isPreconnected_range hγ).subset_connectedComponent ⟨0, rfl⟩ ⟨1, rfl⟩

omit [Finite ι] [Module.Finite ℤ Y] in
/-- The characters of a root datum form a free group. -/
theorem free_characters (P : RootDatum ι X Y) : Module.Free ℤ X := by
  have : Module.IsTorsionFree ℤ X := by
    refine ⟨fun n hn x y hxy => ?_⟩
    refine P.toPerfPair.injective (LinearMap.ext fun z => hn.left (?_ : n * _ = n * _))
    have h := congrArg (fun w => P.toPerfPair w z) hxy
    simpa using h
  exact Module.free_of_finite_type_torsion_free'

/-- **The complex points of a reductive group are connected.** -/
theorem connectedComponent_one_eq_univ (G : SplitReductiveGroup ℂ H ι X Y) :
    connectedComponent (1 : Points ℂ H ℂ) = Set.univ := by
  have := free_characters G.rootDatum
  obtain ⟨u, hu, -, b, lneg, lpos, -, -, -, -, hinj, f, hf, hsurj⟩ := G.exists_rootHom
  refine Set.eq_univ_of_forall fun g => ?_
  have hε : Coalgebra.counit (R := ℂ) f ≠ 0 := by
    have h1 := hf.map (cellEval (k := ℂ) (1 : Multiplicative X →* ℂ) (0 : ι → ℂ))
    rw [← AlgHom.comp_apply, ← toAlgHom_cellPoint, cellPoint_zero hu, torusPoint_one,
      Points.toAlgHom_one_apply] at h1
    simpa using h1.ne_zero
  obtain ⟨t, a, hta⟩ := exists_mul_cellPoint_apply_ne_zero
    (fun x hx => (Module.Projective.exists_dual_ne_zero ℤ hx).imp' LinearMap.toAddMonoidHom
      fun _ h => h) hε hinj g
  obtain ⟨s, c, hsc⟩ := exists_cellPoint_eq hinj hf hsurj _ hta.isUnit
  have h := (continuous_mul_right_points
    (cellPoint G.torus u lneg lpos t a)⁻¹).image_connectedComponent_subset 1
  rw [one_mul] at h
  have h1 := h ⟨_, cellPoint_mem_connectedComponent hu lneg lpos t a, mul_inv_cancel _⟩
  rw [connectedComponent_eq h1] at h
  exact h ⟨_, cellPoint_mem_connectedComponent hu lneg lpos s c, by
    rw [hsc]; exact mul_inv_cancel_right g _⟩

end ComplementaryLemmas
