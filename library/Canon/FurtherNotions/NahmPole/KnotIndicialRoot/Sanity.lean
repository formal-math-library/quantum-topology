/-
Tests for the indicial roots at a knot.
-/
import Canon.Gauge.PrincipalTriple.Sanity
import Canon.Lemmas.FurtherNotions.NahmPole.IndicialRoots
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Fields
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Symmetry
import Canon.Lemmas.FurtherNotions.NahmPole.PoleSolutions
import Canon.Lemmas.FurtherNotions.NahmPole.TranslationRoot
import Canon.Lemmas.StatementNotions.NahmPole.KnotPoleWitnesses
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Unique
import Canon.FurtherNotions.NahmPole.KnotIndicialRoot

/-!
# Tests for indicial roots at a knot

* For the trivial label, so at a Nahm pole without a knot, `1` and `-3` are indicial roots.
* The indicial roots at the boundary off the knot are the exponents of the solutions `y ^ λ (a, p)`
  of the same equations at the pole.  The positive ones are roots for the trivial label; where the
  triple has spin `j` they are `j` and `j + 1`.
* At every knot of `SU(2)` the translations of the knot give `-2`, and `0` is another.
* At every model solution the roots are real, none lies in `[-3/2, -1/2]`, and they are symmetric
  about `-1`.
* Two model solutions of one label have the same roots; other fields have none.
-/

noncomputable section

namespace FurtherNotions.NahmPole.KnotIndicialRootSanity

open Set Filter KapustinWitten KapustinWitten.HalfSpace
open scoped Matrix.Norms.Frobenius Topology ContDiff

set_option maxSynthPendingDepth 3

universe u w

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {A Φ : Coord → Fin 4 → Matrix n n ℂ} {γ : ℂ}

/-- **Without a knot** `1` is an indicial root, with the solution `ϕ = y (t₀ dx⁰ - t₁ dx¹)`. -/
theorem isKnotIndicialRoot_zero_one (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) : IsKnotIndicialRoot G t 0 0 (poleComponents t) 1 := by
  set p : Fin 4 → Matrix n n ℂ := ![t 0, -t 1, 0, 0]
  have hϕ : ContDiff ℝ ∞ fun z : Coord => (1 * z 3) • p := by fun_prop
  have key := isKnotIndicialRoot_ofReal (γ := 1) (a := 0) (ϕ := fun z => (1 * z 3) • p)
    (KnotPoleWitnesses.isModelKnotSolution_zero ht) ⟨fun _ => 1, one_pos, fun h => ?_⟩
    (fun z hz => ⟨contDiffAt_const, hϕ.contDiffAt,
      fun μ => ⟨zero_mem _, Submodule.smul_mem _ _ ?_⟩, ?_, fun r => by simp,
      fun c hc => by simp [mul_smul]⟩)
    fun z _ _ => ⟨‖(1 * z 3) • p‖ + 1, ?_⟩
  · simpa using key
  · exact Gauge.PrincipalTripleSanity.ne_zero hG ht 0 (by
      simpa [p] using congrFun (congrArg Prod.snd h) 0)
  · fin_cases μ
    · exact Submodule.subset_span (ht.1 0)
    · exact neg_mem (Submodule.subset_span (ht.1 1))
    · exact zero_mem _
    · exact zero_mem _
  · have h := jetLinearization_poleComponents ht.2.1.2.1 ht.2.1.2.2 hz.ne' 0 1
    simp only [zero_mul, zero_smul] at h
    exact h
  · filter_upwards [((hϕ.continuous.norm.tendsto z).mono_left nhdsWithin_le_nhds).eventually_le_const
      (lt_add_one _)] with w hw
    exact ⟨by simpa using by positivity, hw⟩

/-- **No model solution has an indicial root with real part in `[-3/2, -1/2]`.** -/
theorem not_isKnotIndicialRoot_of_mem (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H)
    (hγ : γ.re ∈ Icc (-3 / 2 : ℝ) (-1 / 2)) : ¬IsKnotIndicialRoot G t H A Φ γ :=
  not_isKnotIndicialRoot hG ht hH hγ

attribute [local instance] Gauge.frobeniusInner in
/-- **The indicial roots are real and symmetric about `-1`.** -/
theorem isKnotIndicialRoot_symm (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (h : IsKnotIndicialRoot G t H A Φ γ) :
    γ.im = 0 ∧ IsKnotIndicialRoot G t H A Φ (-2 - γ) := by
  obtain ⟨proj, hproj⟩ :=
    (Submodule.span ℝ (Gauge.lieAlgebra G)).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
  obtain ⟨ht, hH⟩ := h.1.1
  have hproj' := fun X => LinearMap.congr_fun hproj X
  obtain ⟨S, hsymb, hzero⟩ := KnotEstimate.exists_system G hG t ht H hH A Φ h.1 proj hproj'
  have hiff := isKnotIndicialRoot_iff_hasRoot hG h.1 hproj' hsymb hzero
  obtain ⟨h1, h2⟩ := (hiff γ).1 h
  refine ⟨h1, (hiff _).2 ⟨by simp [h1], ?_⟩⟩
  simpa using h2.symm

/-- **Without a knot** `-3` is an indicial root. -/
theorem isKnotIndicialRoot_zero_neg_three (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) : IsKnotIndicialRoot G t 0 0 (poleComponents t) (-3) := by
  have h := (isKnotIndicialRoot_symm hG (isKnotIndicialRoot_zero_one hG ht)).2
  norm_num at h
  exact h

/-- **The roots belong to the label**: two model solutions of one label have the same. -/
theorem isKnotIndicialRoot_congr (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {A' Φ' : Coord → Fin 4 → Matrix n n ℂ} (hM : IsModelKnotSolution G t H A Φ)
    (h : IsKnotIndicialRoot G t H A' Φ' γ) : IsKnotIndicialRoot G t H A Φ γ := by
  obtain ⟨hM', a, ϕ, hne, hsol, hb⟩ := h
  refine ⟨hM, a, ϕ, hne, fun z hz => ?_, hb⟩
  obtain ⟨h1, h2⟩ := eq_of_isModelKnotSolution hG hM.1.1 hM.1.2 hM' hM hz
  rw [h1, h2]
  exact hsol z hz

section Boundary

open _root_.NahmPole FurtherTheorems.NahmPole
open scoped Manifold

/-- At the pole the multiples of `y ^ λ` solve the linearised equations exactly when their
coefficient lies in the kernel of the indicial family of the model. -/
theorem jetLinearization_rpow_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {inc : V →ₗ[ℝ] Matrix n n ℂ} (hinc : Function.Injective inc) {cl : Fin 3 → V →ₗ[ℝ] V}
    (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a) (lam : ℝ) (a p : Fin 4 → V)
    {z : Coord} (hz : 0 < z 3) :
    jetLinearization 1 0 0 (poleComponents t z)
        (jet (fun w => w 3 ^ lam • (inc ∘ a)) z, jet (fun w => w 3 ^ lam • (inc ∘ p)) z) = 0 ↔
      lam • blocks a p + modelPole cl (blocks a p) = 0 := by
  have hd : HasDerivAt (fun y : ℝ => y ^ lam) (lam * z 3 ^ (lam - 1)) (z 3) :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have hj : ∀ b : Fin 4 → V, jet (fun w : Coord => w 3 ^ lam • (inc ∘ b)) z =
      (inc ∘ (z 3 ^ lam • b), fun μ ν =>
        inc ((Pi.single 3 ((lam * z 3 ^ (lam - 1)) • b) : Fin 4 → Fin 4 → V) μ ν)) := fun b => by
    rw [jet_smul_const hd]
    refine Prod.ext (funext fun μ => (map_smul inc _ _).symm) (funext₂ fun μ ν => ?_)
    by_cases hμ : μ = 3
    · subst hμ; simp
    · simp [Pi.single_eq_of_ne hμ]
  have hp : poleComponents t z = (z 3)⁻¹ • ![t 0, t 1, t 2, 0] := by
    funext μ
    fin_cases μ <;> simp [poleComponents, Fin.snoc, Fin.castLT]
  rw [hj, hj, hp]
  have key := valueBlock_linearization_pole inc hcl (z 3)⁻¹ (z 3 ^ lam • a) (z 3 ^ lam • p)
    (Pi.single 3 ((lam * z 3 ^ (lam - 1)) • a)) (Pi.single 3 ((lam * z 3 ^ (lam - 1)) • p))
  set v := jetLinearization 1 0 0 ((z 3)⁻¹ • ![t 0, t 1, t 2, 0]) _
  have hskew : ∀ μ ν, v.1 ν μ = -v.1 μ ν := fun μ ν => by
    simp only [v, jetLinearization]
    rw [starTwo_swap 1 _ ν μ]
    abel
  have hv : v = 0 ↔ valueBlock v = 0 := ⟨fun h => by rw [h, map_zero], fun h => by
    rw [← blockValue_valueBlock hskew, h, map_zero]⟩
  have hms : modelSystem cl (z 3)⁻¹ (blocks (z 3 ^ lam • a) (z 3 ^ lam • p)) (fun μ =>
      blocks ((Pi.single 3 ((lam * z 3 ^ (lam - 1)) • a) : Fin 4 → Fin 4 → V) μ)
        ((Pi.single 3 ((lam * z 3 ^ (lam - 1)) • p) : Fin 4 → Fin 4 → V) μ)) =
      z 3 ^ (lam - 1) • (lam • blocks a p + modelPole cl (blocks a p)) := by
    rw [Real.rpow_sub_one hz.ne']
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
      simp [modelSystem, modelPole, modelSymbol, blockPole, blockSymbol, blocks,
        Fin.sum_univ_three] <;> module
  rw [hv, key, hms, map_eq_zero_iff (mapPair inc) (hinc.comp_left.prodMap hinc.comp_left),
    smul_eq_zero]
  exact or_iff_right (Real.rpow_pos_of_pos hz _).ne'

attribute [local instance] Gauge.frobeniusInner in
/-- The kernel of the indicial family of the model gives these solutions, and no others do. -/
theorem exists_smul_add_poleMap_iff_rpow_smul (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {cl : Fin 3 → Submodule.span ℝ (Gauge.lieAlgebra G) →ₗ[ℝ]
      Submodule.span ℝ (Gauge.lieAlgebra G)}
    (hcl : ∀ a X, (Submodule.span ℝ (Gauge.lieAlgebra G)).subtype (cl a X) = t a * X - X * t a)
    (lam : ℝ) :
    (∃ q : Blocks (Submodule.span ℝ (Gauge.lieAlgebra G)), q ≠ 0 ∧ lam • q + poleMap cl q = 0) ↔
      ∃ a p : Fin 4 → Matrix n n ℂ, (a, p) ≠ 0 ∧
        (∀ μ, a μ ∈ Gauge.lieAlgebra G ∧ p μ ∈ Gauge.lieAlgebra G) ∧
          ∀ z : Coord, 0 < z 3 → jetLinearization 1 0 0 (poleComponents t z)
            (jet (fun w => w 3 ^ lam • a) z, jet (fun w => w 3 ^ lam • p) z) = 0 := by
  let L := Submodule.span ℝ (Gauge.lieAlgebra G)
  have key : ∀ (a p : Fin 4 → L) {z : Coord}, 0 < z 3 → (jetLinearization 1 0 0
      (poleComponents t z) (jet (fun w => w 3 ^ lam • (L.subtype ∘ a)) z,
        jet (fun w => w 3 ^ lam • (L.subtype ∘ p)) z) = 0 ↔
      lam • blocks a p + modelPole cl (blocks a p) = 0) := fun a p _ hz =>
    jetLinearization_rpow_smul L.injective_subtype hcl lam a p hz
  have h00 : blocks (0 : Fin 4 → L) 0 = 0 := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨b, rfl⟩ := (blockEquiv L).symm.surjective q
    have hb := blocks_blocks b.1 b.2
    refine ⟨L.subtype ∘ (blocks b.1 b.2).1, L.subtype ∘ (blocks b.1 b.2).2, fun h0 => hq ?_,
      fun μ => ⟨(Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 (Subtype.prop _),
        (Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 (Subtype.prop _)⟩,
      fun z hz => (key _ _ hz).2 ?_⟩
    · have h1 : (blocks b.1 b.2).1 = 0 := L.injective_subtype.comp_left (congrArg Prod.fst h0)
      have h2 : (blocks b.1 b.2).2 = 0 := L.injective_subtype.comp_left (congrArg Prod.snd h0)
      rw [h1, h2, h00] at hb
      exact (congrArg _ hb.symm).trans (map_zero _)
    · rw [hb]
      have := congrArg (blockEquiv L) h
      rw [map_add, map_smul, blockEquiv_poleMap, LinearEquiv.apply_symm_apply, map_zero] at this
      exact this
  · rintro ⟨a, p, hne, hmem, h⟩
    let a' : Fin 4 → L := fun μ => ⟨a μ, Submodule.subset_span (hmem μ).1⟩
    let p' : Fin 4 → L := fun μ => ⟨p μ, Submodule.subset_span (hmem μ).2⟩
    refine ⟨(blockEquiv L).symm (blocks a' p'), fun h0 => hne ?_, (blockEquiv L).injective ?_⟩
    · have h1 := blocks_blocks a' p'
      rw [(LinearEquiv.map_eq_zero_iff _).1 h0] at h1
      have h2 := h00.symm.trans h1
      exact Prod.ext
        (funext fun μ => (congrArg Subtype.val (congrFun (congrArg Prod.fst h2) μ)).symm)
        (funext fun μ => (congrArg Subtype.val (congrFun (congrArg Prod.snd h2) μ)).symm)
    · rw [map_add, map_smul, blockEquiv_poleMap, LinearEquiv.apply_symm_apply, map_zero]
      exact (key a' p' (z := fun _ => 1) one_pos).1 (h _ one_pos)

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {F : Fields P}

/-- **The indicial roots at the boundary off the knot** are the exponents `λ` for which the
linearised equations at the pole have a solution `y ^ λ (a, p) ≠ 0`, which depends on `y` alone. -/
theorem isIndicialRoot_iff_rpow_smul (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hpole : IsNahmPole g o t F) {x : W}
    (hx : x ∈ (𝓡∂ 4).boundary W) {lam : ℝ} :
    IsIndicialRoot P o (scaledLinearization g F) x lam ↔ ∃ a p : Fin 4 → Matrix n n ℂ,
      (a, p) ≠ 0 ∧ (∀ μ, a μ ∈ Gauge.lieAlgebra G ∧ p μ ∈ Gauge.lieAlgebra G) ∧
        ∀ z : Coord, 0 < z 3 → jetLinearization 1 0 0 (poleComponents t z)
          (jet (fun w => w 3 ^ lam • a) z, jet (fun w => w 3 ^ lam • p) z) = 0 := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨hlie, proj, cl, hproj, hcl, -⟩ := exists_poleModel hG ht
  rw [isIndicialRoot_iff hpole (Submodule.range_subtype _) hproj hlie hcl hx]
  exact exists_smul_add_poleMap_iff_rpow_smul hG hcl lam

/-- A solution `y ^ λ (a, p)` at the pole with `λ > 0` makes `λ` an indicial root at the trivial
label. -/
theorem isKnotIndicialRoot_of_rpow_smul (ht : Gauge.IsPrincipalTriple G t) {lam : ℝ} (h0 : 0 < lam)
    {a p : Fin 4 → Matrix n n ℂ} (hne : (a, p) ≠ 0)
    (hmem : ∀ μ, a μ ∈ Gauge.lieAlgebra G ∧ p μ ∈ Gauge.lieAlgebra G)
    (h : ∀ z : Coord, 0 < z 3 → jetLinearization 1 0 0 (poleComponents t z)
      (jet (fun w => w 3 ^ lam • a) z, jet (fun w => w 3 ^ lam • p) z) = 0) :
    IsKnotIndicialRoot G t 0 0 (poleComponents t) lam := by
  have hc : ∀ b : Fin 4 → Matrix n n ℂ, Continuous fun z : Coord => z 3 ^ lam • b := fun b =>
    ((continuous_apply 3).rpow_const fun _ => Or.inr h0.le).smul continuous_const
  have hd : ∀ (b : Fin 4 → Matrix n n ℂ) {z : Coord}, 0 < z 3 →
      ContDiffAt ℝ ∞ (fun z : Coord => z 3 ^ lam • b) z := fun b z hz =>
    ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.rpow_const_of_ne hz.ne').smul contDiffAt_const
  have hs : ∀ (b : Fin 4 → Matrix n n ℂ) {c : ℝ} {z : Coord}, 0 < c → 0 < z 3 →
      (c • z) 3 ^ lam • b = c ^ lam • z 3 ^ lam • b := fun b c z hc hz => by
    rw [Pi.smul_apply, smul_eq_mul, Real.mul_rpow hc.le hz.le, mul_smul]
  refine isKnotIndicialRoot_ofReal (KnotPoleWitnesses.isModelKnotSolution_zero ht)
    (a := fun z => z 3 ^ lam • a) (ϕ := fun z => z 3 ^ lam • p)
    ⟨fun _ => 1, one_pos, by simpa using hne⟩
    (fun z hz => ⟨hd a hz, hd p hz, fun μ =>
      ⟨Submodule.smul_mem _ _ (Submodule.subset_span (hmem μ).1),
        Submodule.smul_mem _ _ (Submodule.subset_span (hmem μ).2)⟩,
      h z hz, fun r => by simp, fun c hc => ⟨hs a hc hz, hs p hc hz⟩⟩)
    fun z _ _ => ⟨max (‖z 3 ^ lam • a‖ + 1) (‖z 3 ^ lam • p‖ + 1), ?_⟩
  filter_upwards [(((hc a).norm.tendsto z).mono_left nhdsWithin_le_nhds).eventually_le_const
    (lt_add_one _), (((hc p).norm.tendsto z).mono_left nhdsWithin_le_nhds).eventually_le_const
    (lt_add_one _)] with w h1 h2
  exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩

/-- **The positive indicial roots at the boundary are roots at the trivial label**, with the same
solutions `y ^ λ (a, p)`. -/
theorem isKnotIndicialRoot_of_isIndicialRoot (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hpole : IsNahmPole g o t F) {x : W}
    (hx : x ∈ (𝓡∂ 4).boundary W) {lam : ℝ} (h0 : 0 < lam)
    (h : IsIndicialRoot P o (scaledLinearization g F) x lam) :
    IsKnotIndicialRoot G t 0 0 (poleComponents t) lam := by
  obtain ⟨a, p, hne, hmem, hsol⟩ := (isIndicialRoot_iff_rpow_smul hG ht hpole hx).1 h
  exact isKnotIndicialRoot_of_rpow_smul ht h0 hne hmem hsol

/-- **The roots of the spins**: where the Casimir of the triple has the eigenvalue `j (j + 1)` on
the Lie algebra, `j` and `j + 1` are indicial roots at the trivial label. -/
theorem isKnotIndicialRoot_zero_spin (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) {j : ℝ} (hj : 0 < j) {X : Matrix n n ℂ}
    (hX : X ∈ Gauge.lieAlgebra G) (hX0 : X ≠ 0)
    (h : -∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = (j * (j + 1)) • X) :
    IsKnotIndicialRoot G t 0 0 (poleComponents t) j ∧
      IsKnotIndicialRoot G t 0 0 (poleComponents t) (j + 1) := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨-, -, cl, -, hcl, -, htr, -⟩ := exists_poleModel hG ht
  set q : Submodule.span ℝ (Gauge.lieAlgebra G) := ⟨X, Submodule.subset_span hX⟩ with hq
  have hC : casimir cl q = (j * (j + 1)) • q := Subtype.ext <| by
    have h1 : ∀ a, ((cl a (cl a q) : Submodule.span ℝ (Gauge.lieAlgebra G)) : Matrix n n ℂ) =
        t a * (t a * X - X * t a) - (t a * X - X * t a) * t a := fun a => by
      have h2 := hcl a (cl a q)
      have h3 := hcl a q
      simp only [Submodule.subtype_apply] at h2 h3
      rw [h2, h3]
    simpa [casimir, h1] using h
  have hq0 : q ≠ 0 := fun h' => hX0 (congrArg Subtype.val h')
  have key : ∀ {lam : ℝ}, 0 < lam → ((∃ u, u ≠ 0 ∧ blockPole cl u = lam • u) ∨
      ∃ u, u ≠ 0 ∧ blockPole cl u = -lam • u) →
      IsKnotIndicialRoot G t 0 0 (poleComponents t) lam := fun h0 h => by
    obtain ⟨a, p, hne, hmem, hsol⟩ := (exists_smul_add_poleMap_iff_rpow_smul hG hcl _).1
      (exists_smul_add_poleMap_iff.2 h)
    exact isKnotIndicialRoot_of_rpow_smul ht h0 hne hmem hsol
  have h1 := key (lam := j + 1) (by positivity)
    (Or.inl (exists_blockPole_eq htr hj (Or.inr rfl) hq0 hC))
  push_cast at h1
  exact ⟨key hj (Or.inr (exists_blockPole_eq htr hj (Or.inl rfl) hq0 hC)), h1⟩

/-- At the trivial label of every group `2` is an indicial root, as the triple has spin one. -/
theorem isKnotIndicialRoot_zero_two (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) : IsKnotIndicialRoot G t 0 0 (poleComponents t) 2 := by
  obtain ⟨h01, h12, h20⟩ := ht.2.1
  have h := (isKnotIndicialRoot_zero_spin hG ht one_pos (ht.1 0)
    (Gauge.PrincipalTripleSanity.ne_zero hG ht 0) ?_).2
  · norm_num at h
    exact h
  · have e1 : t 1 * t 0 - t 0 * t 1 = -t 2 := by rw [← h01, neg_sub]
    have e2 : t 1 * -t 2 - -t 2 * t 1 = -t 0 := by rw [← h12, mul_neg, neg_mul]; abel
    have e3 : t 2 * t 1 - t 1 * t 2 = -t 0 := by rw [← h12, neg_sub]
    rw [Fin.sum_univ_three, sub_self, mul_zero, zero_mul, sub_self, e1, e2, h20, e3]
    module

end Boundary

open SU2Knot KnotPoleWitnesses Gauge.PrincipalTripleSanity

/-- For `SU(2)` without a knot `-1` is no indicial root. -/
theorem not_isKnotIndicialRoot_su2 :
    ¬IsKnotIndicialRoot (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple 0 0
      (poleComponents diagonalTriple) (-1) :=
  have ht := isPrincipalTriple_diagonalTriple
  not_isKnotIndicialRoot isCompactSimpleUnitaryGroup_specialUnitaryGroup_two ht
    (isModelKnotSolution_zero ht).1.2 ⟨by norm_num, by norm_num⟩

/-- For `SU(2)` without a knot `-3` is an indicial root. -/
theorem isKnotIndicialRoot_su2 :
    IsKnotIndicialRoot (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple 0 0
      (poleComponents diagonalTriple) (-3) :=
  isKnotIndicialRoot_zero_neg_three isCompactSimpleUnitaryGroup_specialUnitaryGroup_two
    isPrincipalTriple_diagonalTriple

/-- For `SU(2)` without a knot `1 + i` is no indicial root, although `1` is one. -/
theorem not_isKnotIndicialRoot_su2_add_I :
    ¬IsKnotIndicialRoot (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple 0 0
      (poleComponents diagonalTriple) (1 + Complex.I) := fun h => by
  simpa using (isKnotIndicialRoot_symm isCompactSimpleUnitaryGroup_specialUnitaryGroup_two h).1

/-- At fields that are no model solution there are no indicial roots: for `SU(2)` the zero fields,
with constant solutions of degree `0`, are none. -/
theorem not_isKnotIndicialRoot_su2_zero :
    ¬IsKnotIndicialRoot (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple 0 0 0 0 := fun h => by
  have ht := isPrincipalTriple_diagonalTriple
  have h1 := (eq_of_isModelKnotSolution isCompactSimpleUnitaryGroup_specialUnitaryGroup_two ht
    h.1.1.2 h.1 (isModelKnotSolution_zero ht) (z := fun _ => 1) one_pos).2
  exact diagonalTriple_zero_ne_zero (by
    simpa [poleComponents, Fin.snoc, Fin.castLT] using congrFun h1 0)

/-- **At every knot of `SU(2)`** the translations of the knot make `-2` an indicial root; the symmetry
makes `0` another. -/
theorem isKnotIndicialRoot_su2_knot {k : ℕ} (hk : 0 < k) :
    let H := ((2 * k : ℕ) : ℝ) • diagonalTriple 0
    IsKnotIndicialRoot (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple H (su2KnotA 1 (2 * k))
        (su2KnotPhi 1 (2 * k)) (-2) ∧
      IsKnotIndicialRoot (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple H
        (su2KnotA 1 (2 * k)) (su2KnotPhi 1 (2 * k)) 0 := by
  have h := isKnotIndicialRoot_su2_neg_two hk
  have h' := (isKnotIndicialRoot_symm isCompactSimpleUnitaryGroup_specialUnitaryGroup_two h).2
  rw [show (-2 - -2 : ℂ) = 0 by norm_num] at h'
  exact ⟨h, h'⟩

end FurtherNotions.NahmPole.KnotIndicialRootSanity

end
