import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Basic
import Canon.NumberTheory.Automorphic.LGroup.Parameter.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Split reductive groups over the complex numbers are connected

The complex points of a split reductive group, with the topology of the coordinates, form a
path-connected topological group: the points of the big cell are joined to each other, and every
translate of the big cell meets the big cell.
-/

open HopfAlgebra LanglandsDual
open scoped Coalgebra

noncomputable section

namespace ComplementaryLemmas.SplitReductive

section Points

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The value of a function at a product of two points, by a representative of its coproduct. -/
theorem toAlgHom_mul_apply (g g' : Points k H k) (h : H) : (g * g').toAlgHom h =
    ∑ i ∈ (ℛ k h).index, g.toAlgHom ((ℛ k h).left i) * g'.toAlgHom ((ℛ k h).right i) :=
  (ℛ k h).convMul_apply g.toConvForm g'.toConvForm

/-- The value of a function at an inverse, by the antipode. -/
theorem toAlgHom_inv_apply (g : Points k H k) (h : H) :
    g⁻¹.toAlgHom h = g.toAlgHom (antipode k h) :=
  congrArg (fun x : WithConv (H →ₐ[k] k) => x.ofConv h) (Units.val_inv_eq_inv_val g)

/-- The translate `x ↦ f(gx)` of a function by a point is a function. -/
theorem exists_translate (g : Points k H k) (f : H) :
    ∃ f' : H, ∀ x : Points k H k, (g * x).toAlgHom f = x.toAlgHom f' :=
  ⟨∑ i ∈ (ℛ k f).index, g.toAlgHom ((ℛ k f).left i) • (ℛ k f).right i,
    fun x => by simp only [toAlgHom_mul_apply, map_sum, map_smul, smul_eq_mul]⟩

end Points

/-- The points of an affine group over a topological field form a topological group. -/
theorem isTopologicalGroup_points {E H : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    [CommRing H] [HopfAlgebra E H] :
    @IsTopologicalGroup (Points E H E) (pointsTopology E H) _ := by
  let _ := pointsTopology E H
  have hc (h : H) : Continuous fun g : Points E H E => g.toAlgHom h :=
    (continuous_apply h).comp continuous_induced_dom
  have hmul (h : H) : Continuous fun p : Points E H E × Points E H E => (p.1 * p.2).toAlgHom h := by
    simp only [toAlgHom_mul_apply]
    exact continuous_finsetSum _ fun i _ => ((hc _).comp continuous_fst).mul
      ((hc _).comp continuous_snd)
  have hinv (h : H) : Continuous fun g : Points E H E => g⁻¹.toAlgHom h := by
    simp only [toAlgHom_inv_apply]
    exact hc _
  exact { continuous_mul := continuous_induced_rng.2 (continuous_pi hmul)
          continuous_inv := continuous_induced_rng.2 (continuous_pi hinv) }

/-- A nonzero function on a reduced affine variety over `ℂ` is nonzero at some point. -/
theorem exists_algHom_ne_zero {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [IsReduced A] {a : A} (ha : a ≠ 0) : ∃ p : A →ₐ[ℂ] ℂ, p a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  have h0 : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out this Ideal.isRadical_bot
  have h1 : a ∉ (⊥ : Ideal A).jacobson := by rwa [h0, Ideal.mem_bot]
  rw [Ideal.jacobson, Ideal.mem_sInf] at h1
  push Not at h1
  obtain ⟨M, ⟨-, hM⟩, haM⟩ := h1
  let _ := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ M)
  refine ⟨(IsAlgClosed.lift : (A ⧸ M) →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ M), fun h => haM ?_⟩
  rwa [AlgHom.comp_apply, map_eq_zero, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    at h

section BigCell

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The character `x ↦ exp ν(x)`. -/
def expHom (ν : X →+ ℂ) : Multiplicative X →* ℂ where
  toFun x := Complex.exp (ν x.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [Complex.exp_add]

/-- Every homomorphism from a free abelian group to `ℂˣ` is of the form `x ↦ exp ν(x)`. -/
theorem exists_expHom_eq [Module.Free ℤ X] (t : Multiplicative X →* ℂ) : ∃ ν, expHom ν = t := by
  let b := Module.Free.chooseBasis ℤ X
  have ht (x : Multiplicative X) : t x ≠ 0 := ((Group.isUnit x).map t).ne_zero
  let ν := (b.constr ℤ fun i => Complex.log (t (.ofAdd (b i)))).toAddMonoidHom
  have h (x : X) : expHom ν (.ofAdd x) = t (.ofAdd x) := by
    induction b.mem_span x using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      simp [expHom, ν, b.constr_basis, Complex.exp_log (ht _)]
    | zero => rw [ofAdd_zero, map_one, map_one]
    | add x y _ _ hx hy => rw [ofAdd_add, map_mul, map_mul, hx, hy]
    | smul n x _ hx => rw [ofAdd_zsmul, map_zpow, map_zpow, hx]
  exact ⟨ν, MonoidHom.ext h⟩

/-- A function on the big cell depends continuously on the coordinates. -/
theorem continuous_cellEval {T : Type*} [TopologicalSpace T] {ν : T → X →+ ℂ} {z : T → ι → ℂ}
    (hν : ∀ x, Continuous fun s => ν s x) (hz : ∀ i, Continuous fun s => z s i)
    (a : MvPolynomial ι (AddMonoidAlgebra ℂ X)) :
    Continuous fun s => cellEval (k := ℂ) (expHom (ν s)) (z s) a := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    simp only [cellEval_C, AddMonoidAlgebra.lift_apply]
    exact continuous_finsetSum _ fun x _ =>
      (Complex.continuous_exp.comp (hν x)).const_smul (c.coeff x)
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X a i ha =>
    simp only [map_mul]
    exact ha.mul (by simpa using hz i)

/-- Any two points of the big cell are joined by a path. -/
theorem joined_cellPt [Module.Free ℤ X] {H : Type} [CommRing H] [HopfAlgebra ℂ H]
    (D : CellDatum ℂ H ι X Y) (t t' : Multiplicative X →* ℂ) (z z' : ι → ℂ) :
    @Joined _ (pointsTopology ℂ H) (D.cellPt t z) (D.cellPt t' z') := by
  let _ := pointsTopology ℂ H
  obtain ⟨ν, rfl⟩ := exists_expHom_eq t
  obtain ⟨ν', rfl⟩ := exists_expHom_eq t'
  let q (s : unitInterval) : Points ℂ H ℂ :=
    D.cellPt (expHom ((1 - (s : ℝ)) • ν + (s : ℝ) • ν')) ((1 - (s : ℝ)) • z + (s : ℝ) • z')
  have hs : Continuous fun s : unitInterval => (s : ℝ) := continuous_subtype_val
  have hq (h : H) : Continuous fun s => (q s).toAlgHom h := by
    simp only [q, CellDatum.cellPt, toAlgHom_cellPoint]
    exact continuous_cellEval (fun x => ((continuous_const.sub hs).smul continuous_const).add
      (hs.smul continuous_const)) (fun i => ((continuous_const.sub hs).smul continuous_const).add
      (hs.smul continuous_const)) _
  refine ⟨⟨⟨q, continuous_induced_rng.2 (continuous_pi hq)⟩, ?_, ?_⟩⟩
  · simp [q]
  · simp [q]

end BigCell

section SplitReductiveGroup

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {ι X Y : Type*} [Finite ι] [AddCommGroup X]
  [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]

/-- The complex points of a split reductive group form a path-connected space. -/
theorem pathConnectedSpace_points (G : SplitReductiveGroup ℂ H ι X Y) :
    @PathConnectedSpace (Points ℂ H ℂ) (pointsTopology ℂ H) := by
  let _ := pointsTopology ℂ H
  have _ : IsTopologicalGroup (Points ℂ H ℂ) := isTopologicalGroup_points
  have _ : Module.IsReflexive ℤ X := .of_isPerfPair G.rootDatum.toLinearMap
  have _ : Module.Free ℤ X := inferInstance
  have _ : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have _ : IsDomain (AddMonoidAlgebra ℂ X) := NoZeroDivisors.to_isDomain _
  have _ : Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ X) :=
    AddMonoidAlgebra.finiteType_iff_group_fg.2 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  obtain ⟨D, -, -⟩ := G.exists_cellDatum
  obtain ⟨hinj, f, hf, hsurj⟩ := D.cell
  let m := bigCellMap (D.torus : H →ₐ[ℂ] AddMonoidAlgebra ℂ X) D.root D.lneg D.lpos
  have hcell (g : Points ℂ H ℂ) (hg : g.toAlgHom f ≠ 0) : ∃ t a, D.cellPt t a = g :=
    exists_cellPoint_eq hinj hf hsurj g (IsUnit.mk0 _ hg)
  have h1 (g : Points ℂ H ℂ) : Joined 1 g := by
    obtain ⟨f', hf'⟩ := exists_translate g f
    have hne : m f' ≠ 0 := fun h => by
      obtain ⟨p, hp⟩ := exists_algHom_ne_zero hf.ne_zero
      have hx := hf' (g⁻¹ * Points.ofAlgHom ℂ H (p.comp m))
      rw [mul_inv_cancel_left, hinj (h.trans (map_zero m).symm), map_zero] at hx
      exact hp hx
    obtain ⟨p, hp⟩ := exists_algHom_ne_zero (mul_ne_zero hf.ne_zero hne)
    rw [map_mul] at hp
    obtain ⟨t, z, hx⟩ := hcell (Points.ofAlgHom ℂ H (p.comp m)) (left_ne_zero_of_mul hp)
    obtain ⟨t', z', hy⟩ := hcell (g * D.cellPt t z)
      ((hf' _).trans_ne (hx ▸ right_ne_zero_of_mul hp))
    have := (joined_cellPt D t t' z z').map (continuous_mul_const (D.cellPt t z)⁻¹)
    rwa [hy, mul_inv_cancel, mul_inv_cancel_right] at this
  exact ⟨⟨1⟩, fun x y => (h1 x).symm.trans (h1 y)⟩

/-- The identity component of the centralizer of a central point is the whole group. -/
theorem connectedComponentIn_centralizer (G : SplitReductiveGroup ℂ H ι X Y) {s : Points ℂ H ℂ}
    (hs : s ∈ Subgroup.center _) :
    @connectedComponentIn _ (pointsTopology ℂ H) (Subgroup.centralizer {s} : Set _) 1 =
      Set.univ := by
  let _ := pointsTopology ℂ H
  have _ := pathConnectedSpace_points G
  rw [Subgroup.centralizer_eq_top_iff_subset.2 (Set.singleton_subset_iff.2 hs), Subgroup.coe_top,
    connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]

end SplitReductiveGroup

end ComplementaryLemmas.SplitReductive
