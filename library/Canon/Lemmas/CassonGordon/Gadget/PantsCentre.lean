/-
The centre of the gadget of characters which vanish on the regular fibre.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.CassonGordon.Model.SquareCorners
import Canon.Lemmas.Manifold.LocalHomeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The pants centre

A cyclic cover of the plane without `0` and `1`, times a complex line: the points `(x, w, y)`
with `x ≠ 0, 1` and `yⁿ = xᵃ (x - 1)ᵇ`. The projection to `(x, w)` in real coordinates is a local
homeomorphism, so the centre is a smooth 4-manifold, and the `n`-th roots of unity act freely on
`y`. Its monodromy round `0`, `1` and `∞` is given by `a`, `b` and `-(a + b)`.

## Main definitions and results

* `CassonGordon.PantsCentre`: the space, with `x`, `fibre` and `root`.
* `CassonGordon.PantsCentre.isLocalHomeomorph_proj`, the instance `IsManifold`.
* `CassonGordon.PantsCentre.contMDiff_smul`, `CassonGordon.PantsCentre.eq_one_of_smul`.
* `CassonGordon.PantsCentre.contMDiffAt_of_comp_proj`: smoothness of maps to the centre.
-/

open Set Function Topology Manifold Complex Filter
open Knot.CassonGordon.SquareSurface (pairEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- The function `xᵃ (x - 1)ᵇ` whose `n`-th root is adjoined. -/
def pantsFunction (a b : ℤ) (x : ℂ) : ℂ := x ^ a * (x - 1) ^ b

/-- The function has no zero on the plane without `0` and `1`. -/
theorem pantsFunction_ne_zero {a b : ℤ} {x : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    pantsFunction a b x ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ h₀) (zpow_ne_zero _ (sub_ne_zero.2 h₁))

/-- The points `(x, w)` in real coordinates with a root `y` over `x`. -/
abbrev PantsCentre (n : ℕ) (a b : ℤ) : Type :=
  {p : EuclideanSpace ℝ (Fin 4) × ℂ //
    (pairEquiv.symm p.1).1 ≠ 0 ∧ (pairEquiv.symm p.1).1 ≠ 1 ∧
      p.2 ^ n = pantsFunction a b (pairEquiv.symm p.1).1}

namespace PantsCentre

variable {n : ℕ} {a b : ℤ}

/-- The real coordinates of `(x, w)`. -/
def proj (p : PantsCentre n a b) : EuclideanSpace ℝ (Fin 4) := p.1.1

/-- The point of the plane without `0` and `1`. -/
def x (p : PantsCentre n a b) : ℂ := (pairEquiv.symm p.proj).1

/-- The coordinate along the line. -/
def fibre (p : PantsCentre n a b) : ℂ := (pairEquiv.symm p.proj).2

/-- The root over `x`. -/
def root (p : PantsCentre n a b) : ℂ := p.1.2

theorem x_ne_zero (p : PantsCentre n a b) : p.x ≠ 0 := p.2.1

theorem x_ne_one (p : PantsCentre n a b) : p.x ≠ 1 := p.2.2.1

theorem root_pow (p : PantsCentre n a b) : p.root ^ n = pantsFunction a b p.x := p.2.2.2

theorem root_ne_zero [NeZero n] (p : PantsCentre n a b) : p.root ≠ 0 := fun h =>
  pantsFunction_ne_zero p.x_ne_zero p.x_ne_one
    (p.root_pow.symm.trans (by rw [h, zero_pow (NeZero.ne n)]))

/-- The point with the coordinates `x`, `w`, `y`. -/
def mk (x w y : ℂ) (h₀ : x ≠ 0) (h₁ : x ≠ 1) (hy : y ^ n = pantsFunction a b x) :
    PantsCentre n a b :=
  ⟨(pairEquiv (x, w), y), by simpa using h₀, by simpa using h₁, by simpa using hy⟩

@[simp] theorem proj_mk (x w y : ℂ) (h₀ : x ≠ 0) (h₁ : x ≠ 1)
    (hy : y ^ n = pantsFunction a b x) : (mk x w y h₀ h₁ hy).proj = pairEquiv (x, w) := rfl

@[simp] theorem x_mk (z w y : ℂ) (h₀ : z ≠ 0) (h₁ : z ≠ 1)
    (hy : y ^ n = pantsFunction a b z) : (mk z w y h₀ h₁ hy).x = z := by simp [x]

@[simp] theorem fibre_mk (x w y : ℂ) (h₀ : x ≠ 0) (h₁ : x ≠ 1)
    (hy : y ^ n = pantsFunction a b x) : (mk x w y h₀ h₁ hy).fibre = w := by simp [fibre]

@[simp] theorem root_mk (x w y : ℂ) (h₀ : x ≠ 0) (h₁ : x ≠ 1)
    (hy : y ^ n = pantsFunction a b x) : (mk x w y h₀ h₁ hy).root = y := rfl

/-- A point is given by its three coordinates. -/
theorem ext {p q : PantsCentre n a b} (hx : p.x = q.x) (hw : p.fibre = q.fibre)
    (hy : p.root = q.root) : p = q :=
  Subtype.ext (Prod.ext (pairEquiv.symm.injective (Prod.ext hx hw)) hy)

theorem continuous_proj : Continuous (proj : PantsCentre n a b → EuclideanSpace ℝ (Fin 4)) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_x : Continuous (x : PantsCentre n a b → ℂ) :=
  continuous_fst.comp (pairEquiv.symm.continuous.comp continuous_proj)

theorem continuous_fibre : Continuous (fibre : PantsCentre n a b → ℂ) :=
  continuous_snd.comp (pairEquiv.symm.continuous.comp continuous_proj)

theorem continuous_root : Continuous (root : PantsCentre n a b → ℂ) :=
  continuous_snd.comp continuous_subtype_val

/-- **The projection is a local homeomorphism**: near a point the root is the one at the point
times the principal root of the quotient of the functions. -/
theorem isLocalHomeomorph_proj [NeZero n] :
    IsLocalHomeomorph (proj : PantsCentre n a b → EuclideanSpace ℝ (Fin 4)) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun p => ?_
  have hf0 := pantsFunction_ne_zero (a := a) (b := b) p.x_ne_zero p.x_ne_one
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  let z : EuclideanSpace ℝ (Fin 4) → ℂ := fun v => (pairEquiv.symm v).1
  have hz : Continuous z := continuous_fst.comp pairEquiv.symm.continuous
  let q : EuclideanSpace ℝ (Fin 4) → ℂ := fun v => pantsFunction a b (z v) / pantsFunction a b p.x
  have hq : ContinuousOn q {v | z v ≠ 0 ∧ z v ≠ 1} := fun v hv => by
    refine ((ContinuousAt.mul ?_ ?_).div_const _).continuousWithinAt
    · exact hz.continuousAt.zpow₀ a (.inl hv.1)
    · exact (hz.continuousAt.sub continuousAt_const).zpow₀ b (.inl (sub_ne_zero.2 hv.2))
  let V : Set (EuclideanSpace ℝ (Fin 4)) := {v | z v ≠ 0 ∧ z v ≠ 1} ∩ q ⁻¹' slitPlane
  have hV : IsOpen V := hq.isOpen_inter_preimage
    ((isOpen_ne_fun hz continuous_const).inter (isOpen_ne_fun hz continuous_const))
    isOpen_slitPlane
  let s : EuclideanSpace ℝ (Fin 4) → ℂ := fun v => p.root * exp (log (q v) / n)
  have hs : ∀ v ∈ V, s v ^ n = pantsFunction a b (z v) := fun v hv => by
    have h0 : q v ≠ 0 := slitPlane_ne_zero hv.2
    show (p.root * exp (log (q v) / n)) ^ n = _
    rw [mul_pow, ← exp_nat_mul, mul_div_cancel₀ _ hn, exp_log h0, p.root_pow]
    exact mul_div_cancel₀ _ hf0
  have hsc : ContinuousOn s V := fun v hv => by
    refine continuousWithinAt_const.mul ?_
    exact ((((hq v hv.1).mono inter_subset_left).clog hv.2).div_const _).cexp
  have hs0 : ∀ v ∈ V, s v ≠ 0 := fun v _ => mul_ne_zero p.root_ne_zero (exp_ne_zero _)
  let F : Set ℂ := {r | r ^ n = 1 ∧ r ≠ 1}
  have hF : IsClosed F :=
    ((Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet.subset fun r hr => by
      simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero (NeZero.ne n))] using hr.1).isClosed
  let U : Set (PantsCentre n a b) :=
    proj ⁻¹' V ∩ {m | m.root / s m.proj ∉ F}
  have hU : IsOpen U := by
    refine ContinuousOn.isOpen_inter_preimage (f := fun m : PantsCentre n a b => m.root / s m.proj)
      (fun m hm => ?_) (hV.preimage continuous_proj) hF.isOpen_compl
    exact (continuous_root.continuousWithinAt.div
      ((hsc _ hm).comp continuous_proj.continuousWithinAt (mapsTo_preimage _ _)) (hs0 _ hm))
  have hUs : ∀ m ∈ U, m.root = s m.proj := fun m hm => by
    have h1 : (m.root / s m.proj) ^ n = 1 := by
      rw [div_pow, hs _ hm.1, m.root_pow]
      exact div_self (pantsFunction_ne_zero m.x_ne_zero m.x_ne_one)
    exact (div_eq_one_iff_eq (hs0 _ hm.1)).1 (by_contra fun h => hm.2 ⟨h1, h⟩)
  have hpV : p.proj ∈ V := by
    refine ⟨⟨p.x_ne_zero, p.x_ne_one⟩, ?_⟩
    show q p.proj ∈ slitPlane
    simp only [q, z]
    exact (div_self hf0).symm ▸ one_mem_slitPlane
  have hsp : s p.proj = p.root := by
    show p.root * exp (log (pantsFunction a b p.x / pantsFunction a b p.x) / n) = p.root
    rw [div_self hf0, log_one, zero_div, exp_zero, mul_one]
  refine ⟨U, hU.mem_nhds ⟨hpV, fun h => h.2 ?_⟩, ?_⟩
  · rw [hsp, div_self p.root_ne_zero]
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_proj.comp continuous_subtype_val) (fun m m' h => ?_) fun W hW => ?_
  · exact Subtype.ext (Subtype.ext (Prod.ext h
      ((hUs _ m.2).trans ((congrArg s h).trans (hUs _ m'.2).symm))))
  · obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
    let g : V → PantsCentre n a b := fun v => ⟨(v.1, s v.1), v.2.1.1, v.2.1.2, hs _ v.2⟩
    have hg : Continuous g :=
      (continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.1 hsc)).subtype_mk _
    have himg : (U.domRestrict proj) '' (Subtype.val ⁻¹' W') = Subtype.val '' (g ⁻¹' (W' ∩ U)) := by
      ext v
      constructor
      · rintro ⟨m, hm, rfl⟩
        have e : g ⟨m.1.proj, m.2.1⟩ = m.1 :=
          Subtype.ext (Prod.ext rfl (hUs _ m.2).symm)
        exact ⟨⟨m.1.proj, m.2.1⟩, show g _ ∈ W' ∩ U from e.symm ▸ ⟨hm, m.2⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨g w, hw.2⟩, hw.1, rfl⟩
    rw [himg]
    exact hV.isOpenMap_subtype_val _ ((hW'.inter hU).preimage hg)

instance [NeZero n] : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (PantsCentre n a b) :=
  isLocalHomeomorph_proj.pullbackChartedSpace

instance [NeZero n] : IsManifold (𝓡 4) ∞ (PantsCentre n a b) :=
  isLocalHomeomorph_proj.isManifold_pullbackChartedSpace (𝓡 4) ∞

/-- The projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj [NeZero n] :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (proj : PantsCentre n a b → EuclideanSpace ℝ (Fin 4)) :=
  isLocalHomeomorph_proj.isLocalDiffeomorph_pullbackChartedSpace (𝓡 4) ∞

/-- A continuous map into the centre is smooth where its projection is. -/
theorem contMDiffAt_of_comp_proj [NeZero n] {E H M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → PantsCentre n a b} {m : M} (hf : ContinuousAt f m)
    (h : ContMDiffAt I (𝓡 4) ∞ (proj ∘ f) m) : ContMDiffAt I (𝓡 4) ∞ f m :=
  ((isLocalDiffeomorph_proj (f m)).contMDiffAt_comp_iff_left hf).1 h

/-- A root of unity turns the root. -/
instance : MulAction (rootsOfUnity n ℂ) (PantsCentre n a b) where
  smul g p := ⟨(p.proj, ((g : ℂˣ) : ℂ) * p.root), p.2.1, p.2.2.1, by
    rw [mul_pow, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n (g : ℂˣ)).1 g.2, Units.val_one,
      one_mul]
    exact p.root_pow⟩
  one_smul p := Subtype.ext (Prod.ext rfl (one_mul _))
  mul_smul g h p := Subtype.ext (Prod.ext rfl (mul_assoc _ _ _))

@[simp] theorem proj_smul (g : rootsOfUnity n ℂ) (p : PantsCentre n a b) :
    (g • p).proj = p.proj := rfl

@[simp] theorem x_smul (g : rootsOfUnity n ℂ) (p : PantsCentre n a b) : (g • p).x = p.x := rfl

@[simp] theorem fibre_smul (g : rootsOfUnity n ℂ) (p : PantsCentre n a b) :
    (g • p).fibre = p.fibre := rfl

@[simp] theorem root_smul (g : rootsOfUnity n ℂ) (p : PantsCentre n a b) :
    (g • p).root = ((g : ℂˣ) : ℂ) * p.root := rfl

instance : ContinuousConstSMul (rootsOfUnity n ℂ) (PantsCentre n a b) :=
  ⟨fun _ => (continuous_proj.prodMk (continuous_const.mul continuous_root)).subtype_mk _⟩

/-- The action is smooth. -/
theorem contMDiff_smul [NeZero n] (g : rootsOfUnity n ℂ) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : PantsCentre n a b → PantsCentre n a b) := fun p =>
  contMDiffAt_of_comp_proj (continuous_const_smul g).continuousAt
    (isLocalDiffeomorph_proj.contMDiff p)

/-- The action is free. -/
theorem eq_one_of_smul [NeZero n] {g : rootsOfUnity n ℂ} {p : PantsCentre n a b}
    (h : g • p = p) : g = 1 :=
  Subtype.ext (Units.ext ((mul_eq_right₀ p.root_ne_zero).1 (congrArg root h)))

instance [NeZero n] : T2Space (PantsCentre n a b) := inferInstance

end PantsCentre

end CassonGordon
