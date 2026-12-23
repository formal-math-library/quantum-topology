/-
Negligible contents of planar rows in any three-manifold.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarRealisation
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.Negligible

/-!
# Negligible contents of planar rows in any three-manifold

A theorem of the library kills negligible elements at flat rows of interval bundles.  Its argument only
uses coordinates of space round the row, so it is made here for planar rows in coordinates of any
oriented three-manifold: what a linear map kills at every planar row is an ideal that grows with
straight strands, and a coloured loop round the row puts the idempotent on `r - 1` strands in it.

## Main results

* `Export.PlanarNegligible.exists_isPlanarValue`: the value of a planar row.
* `Export.PlanarNegligible.negligible_mem_planarKilled`
* `Export.PlanarNegligible.sum_smul_apply_mk_eq_zero`: the relation between links.
-/

noncomputable section

open Set Function Bundle Module CategoryTheory Polynomial
open scoped Manifold ContDiff
open Canon (FramedLink ManifoldOrientation SkeinModule PlanarMatching TemperleyLieb TLCat)
open Canon.Skein (IsPositiveEmbedding IsPlanarTangle modelBox)
open Canon.Skein.BoxAlgebra
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling
open Canon.TL

namespace Export.PlanarNegligible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {K : Type*} [Field K] {A : Kˣ} {δ : K}
  {V : Type*} [AddCommGroup V] [Module K V] {N : ℕ}

/-- The linear map gives the classes of what the planar row carries, up to loop values. -/
def IsPlanarValue (φ : Space → M) (L₀ : FramedLink I M) (x : Fin N → ℝ)
    (val : TemperleyLieb δ N →ₗ[K] SkeinModule o K A) : Prop :=
  ∀ D c L, CarriesMatching φ L₀ x D c L → SkeinModule.mk o K A L = δ ^ c • val (diagram δ D)

/-- The elements whose values the linear map kills at every planar row at the positions. -/
def planarKilled (δ : K) (q : SkeinModule o K A →ₗ[K] V) (x : Fin N → ℝ) :
    Submodule K (TemperleyLieb δ N) :=
  ⨅ (φ : Space → M) (L₀ : FramedLink I M) (val : TemperleyLieb δ N →ₗ[K] SkeinModule o K A)
    (_ : IsPositiveEmbedding o φ) (_ : IsPlanarOver φ L₀ (rowLines x)) (_ : ∀ i, |x i| < 1)
    (_ : StrictMono x) (_ : IsPlanarValue φ L₀ x val), LinearMap.ker (q ∘ₗ val)

omit [T2Space M] in
/-- The meaning of being killed at every planar row. -/
theorem mem_planarKilled {q : SkeinModule o K A →ₗ[K] V} {x : Fin N → ℝ}
    {z : TemperleyLieb δ N} :
    z ∈ planarKilled δ q x ↔ ∀ (φ : Space → M) L₀ val, IsPositiveEmbedding o φ →
      IsPlanarOver φ L₀ (rowLines x) → (∀ i, |x i| < 1) → StrictMono x →
      IsPlanarValue φ L₀ x val → q (val z) = 0 := by
  simp [planarKilled, Submodule.mem_iInf]

variable (hE : finrank ℝ E = 3) (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)

include hE hδA hδ

/-- A planar row has a value. -/
theorem exists_isPlanarValue {φ : Space → M} {L₀ : FramedLink I M} {x : Fin N → ℝ}
    (hφ : IsPositiveEmbedding o φ) (h₀ : IsPlanarOver φ L₀ (rowLines x)) (hx : ∀ i, |x i| < 1)
    (hm : StrictMono x) :
    ∃ val : TemperleyLieb δ N →ₗ[K] SkeinModule o K A, IsPlanarValue φ L₀ x val := by
  choose c L hL using exists_carriesMatching hφ h₀ hx hm
  refine ⟨(basis δ N N).constr K fun D => (δ ^ c D)⁻¹ • SkeinModule.mk o K A (L D),
    fun D c' L' hL' => ?_⟩
  rw [← basis_apply, Module.Basis.constr_basis, smul_smul]
  obtain ⟨T, hT, hT1, hLT, hout⟩ := hL D
  obtain ⟨T', hT', hT1', hLT', hout'⟩ := hL'
  rw [← TailEnds.stripTails_self] at hLT hLT'
  have e := IsPlanarOver.pow_smul_mk (R := K) (A := A) hE hφ hx hx hm.injective hm.injective hT hT1
    hT' hT1' hLT hLT' (hout.trans hout'.symm)
  rw [show -((A : K) ^ 2 + ((A⁻¹ : Kˣ) : K) ^ 2) = δ by rw [hδA]; ring] at e
  rw [mul_comm, mul_smul, e, inv_smul_smul₀ (pow_ne_zero _ hδ)]

variable {q : SkeinModule o K A →ₗ[K] V}

/-- What is killed stays killed with anything below it. -/
theorem mul_mem_planarKilled_right {x : Fin N → ℝ} {z : TemperleyLieb δ N}
    (hz : z ∈ planarKilled δ q x) (w : TemperleyLieb δ N) : z * w ∈ planarKilled δ q x := by
  change w ≫ z ∈ planarKilled δ q x
  induction w using hom_induction with
  | h0 => simp
  | hadd f g hf hg => rw [Preadditive.add_comp]; exact Submodule.add_mem _ hf hg
  | hsingle D a =>
    rw [Linear.smul_comp]
    refine Submodule.smul_mem _ _ (mem_planarKilled.2 fun φ L₀ val hφ h₀ hx hm hval => ?_)
    obtain ⟨φ₁, hφ₁, hrow₁, hstack⟩ := exists_stack_above_planar hφ h₀ hx hm
    obtain ⟨c₁, L₁, hL₁⟩ := exists_carriesMatching hφ₁ hrow₁ hx hm D
    obtain ⟨φ₂, hφ₂, hrow₂, hstack₂⟩ := hstack D c₁ L₁ hL₁
    obtain ⟨val₂, hval₂⟩ := exists_isPlanarValue (A := A) hE hδA hδ hφ₂ hrow₂ hx hm
    have e : val₂ = δ ^ c₁ • val ∘ₗ Linear.leftComp K _ (diagram δ D) :=
        (basis δ N N).ext fun G => by
      obtain ⟨c₂, L₂, hL₂⟩ := exists_carriesMatching hφ₂ hrow₂ hx hm G
      have h1 := (hval₂ G c₂ L₂ hL₂).symm.trans (hval _ _ L₂ (hstack₂ G c₂ L₂ hL₂))
      rw [basis_apply]
      refine smul_right_injective _ (pow_ne_zero c₂ hδ) ?_
      show δ ^ c₂ • val₂ (diagram δ G) = δ ^ c₂ • δ ^ c₁ • val (diagram δ D ≫ diagram δ G)
      rw [h1, diagram_comp, map_smul, smul_smul, smul_smul]
      congr 1
      ring
    have h0 := mem_planarKilled.1 hz φ₂ L₁ val₂ hφ₂ hrow₂ hx hm hval₂
    rw [e, LinearMap.smul_apply, LinearMap.comp_apply, map_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hδ)

/-- What is killed stays killed with anything above it. -/
theorem mul_mem_planarKilled_left {x : Fin N → ℝ} {z : TemperleyLieb δ N}
    (hz : z ∈ planarKilled δ q x) (w : TemperleyLieb δ N) : w * z ∈ planarKilled δ q x := by
  change z ≫ w ∈ planarKilled δ q x
  induction w using hom_induction with
  | h0 => simp
  | hadd f g hf hg => rw [Preadditive.comp_add]; exact Submodule.add_mem _ hf hg
  | hsingle D a =>
    rw [Linear.comp_smul]
    refine Submodule.smul_mem _ _ (mem_planarKilled.2 fun φ L₀ val hφ h₀ hx hm hval => ?_)
    obtain ⟨φ₂, hφ₂, hrow₂, hstack⟩ := exists_stack_below_planar hφ h₀ hx hm
    obtain ⟨c₂, L₂, hL₂⟩ := exists_carriesMatching hφ₂ hrow₂ hx hm D
    obtain ⟨φ₁, hφ₁, hrow₁, hstack₁⟩ := hstack D c₂ L₂ hL₂
    obtain ⟨val₁, hval₁⟩ := exists_isPlanarValue (A := A) hE hδA hδ hφ₁ hrow₁ hx hm
    have e : val₁ = δ ^ c₂ • val ∘ₗ Linear.rightComp K _ (diagram δ D) :=
        (basis δ N N).ext fun G => by
      obtain ⟨c₁, L₁, hL₁⟩ := exists_carriesMatching hφ₁ hrow₁ hx hm G
      have h1 := (hval₁ G c₁ L₁ hL₁).symm.trans (hval _ _ L₁ (hstack₁ G c₁ L₁ hL₁))
      rw [basis_apply]
      refine smul_right_injective _ (pow_ne_zero c₁ hδ) ?_
      show δ ^ c₁ • val₁ (diagram δ G) = δ ^ c₁ • δ ^ c₂ • val (diagram δ G ≫ diagram δ D)
      rw [h1, diagram_comp, map_smul, smul_smul, smul_smul]
      congr 1
      ring
    have h0 := mem_planarKilled.1 hz φ₁ L₂ val₁ hφ₁ hrow₁ hx hm hval₁
    rw [e, LinearMap.smul_apply, LinearMap.comp_apply, map_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hδ)

omit hE hδA hδ [FiniteDimensional ℝ E] [T2Space M] in
/-- Planar rows with equal numbers of strands. -/
theorem carriesMatching_cast {φ : Space → M} {L₀ : FramedLink I M} {N' : ℕ} (h : N = N')
    {x : Fin N' → ℝ} {D : PlanarMatching N N} {c : ℕ} {L : FramedLink I M}
    (hL : CarriesMatching φ L₀ (x ∘ Fin.cast h) D c L) :
    CarriesMatching φ L₀ x (D.cast h h) c L := by
  subst h
  simpa [PlanarMatching.cast] using hL

/-- The middle strands of a planar row and the value there. -/
theorem exists_value_beside {n m : ℕ} {φ : Space → M} {L₀ : FramedLink I M}
    {x : Fin (n + m) → ℝ} {val : TemperleyLieb δ (n + m) →ₗ[K] SkeinModule o K A}
    (hφ : IsPositiveEmbedding o φ) (h₀ : IsPlanarOver φ L₀ (rowLines x)) (hx : ∀ i, |x i| < 1)
    (hm : StrictMono x) (hval : IsPlanarValue φ L₀ x val) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (φ' : Space → M) (y : Fin n → ℝ) (val' : TemperleyLieb δ n →ₗ[K] SkeinModule o K A),
      IsPositiveEmbedding o φ' ∧ IsPlanarOver φ' L₀ (rowLines y) ∧ (∀ j, |y j| < η) ∧
      StrictMono y ∧ IsPlanarValue φ' L₀ y val' ∧
      ∀ g, val' g = val (tensorHom δ g.asHom (𝟙 (TLCat.of δ m))) := by
  have hN : 0 + n + m = n + m := by omega
  set x' : Fin (0 + n + m) → ℝ := x ∘ Fin.cast hN
  have hm' : StrictMono x' := hm.comp fun i j h => h
  have h₀' : IsPlanarOver φ L₀ (rowLines x') := by
    convert h₀ using 1
    ext z
    exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩,
      fun ⟨i, hi⟩ => ⟨i.cast hN.symm, by simpa [x'] using hi⟩⟩
  obtain ⟨f, y, hf, hf', hy, hym, hfy, hrange⟩ :=
    exists_middle_positions (x := x') (fun i => hx _) hm' hη
  obtain ⟨φ', hφ', hrow, hbeside⟩ :=
    exists_beside_planar hφ h₀' (fun i => hx _) hm' hf hf' hfy hrange
  obtain ⟨val', hval'⟩ := exists_isPlanarValue (A := A) hE hδA hδ hφ' hrow
    (fun j => (hy j).trans_le hη1) hym
  have e : val' = val ∘ₗ (tensorHomBilin (δ := δ)).flip (𝟙 (TLCat.of δ m)) :=
    (basis δ n n).ext fun D => by
      obtain ⟨c, L, hL⟩ := exists_carriesMatching hφ' hrow (fun j => (hy j).trans_le hη1) hym D
      have h1 := (hval' D c L hL).symm.trans
        (hval _ c L (carriesMatching_cast hN (hbeside D c L hL)))
      rw [basis_apply]
      refine smul_right_injective _ (pow_ne_zero c hδ) (h1.trans ?_)
      rw [LinearMap.comp_apply, LinearMap.flip_apply, ← diagram_id, tensorHomBilin_diagram,
        PlanarMatching.id_zero_tensor]
      congr 3
      exact cast_tensor_cast _ _ _
  refine ⟨φ', y, val', hφ', hrow, hy, hym, hval', fun g => ?_⟩
  rw [e, LinearMap.comp_apply, LinearMap.flip_apply, ← tensorHom_eq]

/-- What is killed at all positions stays killed next to straight strands. -/
theorem tensorHom_id_mem_planarKilled {n m : ℕ} {z : TemperleyLieb δ n}
    (hz : ∀ y, z ∈ planarKilled δ q y) (x : Fin (n + m) → ℝ) :
    (End.of (tensorHom δ z.asHom (𝟙 (TLCat.of δ m))) : TemperleyLieb δ (n + m)) ∈
      planarKilled δ q x := by
  refine mem_planarKilled.2 fun φ L₀ val hφ h₀ hx hm hval => ?_
  obtain ⟨φ', y, val', hφ', hrow, hy, hym, hval', he⟩ :=
    exists_value_beside hE hδA hδ hφ h₀ hx hm hval one_pos le_rfl
  have h0 := mem_planarKilled.1 (hz y) φ' L₀ val' hφ' hrow hy hym hval'
  rwa [he] at h0

/-- What is killed at all positions near the middle is killed at all positions. -/
theorem mem_planarKilled_of_small {n : ℕ} {z : TemperleyLieb δ n} {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hz : ∀ y : Fin n → ℝ, (∀ j, |y j| < η) → z ∈ planarKilled δ q y)
    (x : Fin n → ℝ) : z ∈ planarKilled δ q x := by
  refine mem_planarKilled.2 fun φ L₀ val hφ h₀ hx hm hval => ?_
  obtain ⟨φ', y, val', hφ', hrow, hy, hym, hval', he⟩ :=
    exists_value_beside (m := 0) hE hδA hδ hφ h₀ hx hm hval hη hη1
  have h := mem_planarKilled.1 (hz y hy) φ' L₀ val' hφ' hrow
    (fun j => (hy j).trans_le hη1) hym hval'
  rw [he] at h
  rw [tensorHom_id_zero] at h
  exact h

omit hE hδA hδ [T2Space M] in
/-- A change of levels has the meridians at the changed levels. -/
theorem image_framed_meridianAt {φ ψ : Space → M} (hφ : IsPositiveEmbedding o φ) {f : ℝ → ℝ}
    (hψ : IsSubChart φ ψ (Prod.map id f)) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    framed I ψ '' meridianAt s = framed I φ '' meridianAt (f s) := by
  rw [meridianAt, meridianAt, ← range_comp, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  set σ := Canon.verticalShear (Prod.map (id : ℝ → ℝ) f) (fun _ => 0) 1
  have hsm : ContDiff ℝ ∞ σ := Canon.contDiff_verticalShear hψ.contDiff contDiff_const
  set q : Space := !₂[3 / 4 * Real.cos t, s, -(3 / 4 * Real.sin t)]
  have hpt : σ q = !₂[3 / 4 * Real.cos t, f s, -(3 / 4 * Real.sin t)] := by
    ext i; fin_cases i <;> simp [σ, q, Canon.verticalShear, Canon.planeProj]
  have hd : ∀ z v : ℝ × ℝ, fderiv ℝ (Prod.map (id : ℝ → ℝ) f) z v = (v.1, deriv f z.2 * v.2) := by
    intro z v
    rw [((hasFDerivAt_id (𝕜 := ℝ) z.1).prodMap z
      (hf.differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv]
    simp [Prod.map, fderiv_eq_smul_deriv, mul_comm]
  have hvec : fderiv ℝ σ q (circlePt 1 t) = circlePt 1 t := by
    rw [Canon.fderiv_verticalShear_apply hψ.contDiff contDiff_const, hd]
    ext i; fin_cases i <;> simp [circlePt, Canon.planeProj]
  rw [comp_apply, comp_apply, framed, framed, hψ.eq,
    tangentMap_comp_at _ (hφ.2.1.mdifferentiableAt (by simp))
      (hsm.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
  refine congrArg (tangentMap (𝓡 3) I φ) (TotalSpace.ext hpt (heq_of_eq ?_))
  exact (DFunLike.congr_fun (Canon.Skein.Closure.differential_eq_fderiv _ _) _).trans hvec

omit hE hδA hδ [T2Space M] in
/-- Meridians at positive levels are outside the lower half of the box. -/
theorem disjoint_lower {φ ψ : Space → M} (hφ : IsPositiveEmbedding o φ)
    (hψ : IsSubChart φ ψ (Prod.map id lowerLevel)) {T : Finset ℝ} (hT : ∀ τ ∈ T, 0 ≤ τ) :
    Disjoint (TotalSpace.proj '' (framed I φ '' ⋃ τ ∈ T, meridianAt τ)) (ψ '' modelBox) := by
  rw [disjoint_left]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨v, hv, e⟩
  obtain ⟨τ, hτ, hq⟩ := mem_iUnion₂.1 hq
  rw [hψ.eq, comp_apply] at e
  have e1 := congrArg (fun z : Space => z 1) (hφ.1.injective e)
  simp only [(axisRadiusSq_of_mem_meridianAt hq).2.1] at e1
  simp [Canon.verticalShear, Canon.planeProj] at e1
  linarith [hT τ hτ, lowerLevel_neg (v 1)]

omit hE hδA hδ in
/-- **Loops round a planar row are an element of the algebra.** -/
theorem exists_loopElement_planar {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (hxs : ∀ i, |x i| < 1 / 16) :
    ∃ ℓ : TemperleyLieb δ n, idCoeff ℓ = loopEigen A n ∧
      ∀ (φ : Space → M) L₀, IsPositiveEmbedding o φ → IsPlanarOver φ L₀ (rowLines x) →
        ∀ val : TemperleyLieb δ n →ₗ[K] SkeinModule o K A, IsPlanarValue φ L₀ x val →
        ∀ τ : Finset ℝ, (∀ t ∈ τ, |t| < 3 / 4) →
        ∀ X, HoldsInBox φ (offBox φ L₀) (loopedRow x τ) X →
          SkeinModule.mk o K A X = val (ℓ ^ τ.card) := by
  obtain ⟨ι, hι, coef, T, D, c, hT, hexp⟩ := exists_loop_expansion o A x hx hxs
  have hx1 : ∀ i, |x i| < 1 := fun i => (hxs i).trans (by norm_num)
  refine ⟨loopEigen A n • 1 + ∑ i, (coef i * δ ^ c i) • End.of (diagram δ (D i)), ?_, ?_⟩
  · classical
    rw [map_add, map_smul, idCoeff_one, map_sum, Finset.sum_eq_zero fun i _ => ?_, add_zero,
      smul_eq_mul, mul_one]
    rw [map_smul, show idCoeff (End.of (diagram δ (D i))) = 0 from
      (idCoeff_diagram (D i)).trans (if_neg (hT i).2.2), smul_zero]
  set ℓ := loopEigen A n • (1 : TemperleyLieb δ n) +
    ∑ i, (coef i * δ ^ c i) • End.of (diagram δ (D i))
  suffices key : ∀ (j : ℕ) (φ : Space → M) L₀, IsPositiveEmbedding o φ →
      IsPlanarOver φ L₀ (rowLines x) → ∀ val : TemperleyLieb δ n →ₗ[K] SkeinModule o K A,
      IsPlanarValue φ L₀ x val →
      ∀ τ : Finset ℝ, τ.card = j → (∀ t ∈ τ, |t| < 3 / 4) →
      ∀ X, HoldsInBox φ (offBox φ L₀) (loopedRow x τ) X → SkeinModule.mk o K A X = val (ℓ ^ j) from
    fun φ L₀ hφ h₀ val hval τ hτ X hX => key _ φ L₀ hφ h₀ val hval τ rfl hτ X hX
  intro j
  induction j with
  | zero =>
    intro φ L₀ hφ h₀ val hval τ hτ _ X hX
    obtain rfl := Finset.card_eq_zero.1 hτ
    have hcar : CarriesMatching φ L₀ x (PlanarMatching.id n) 0 X := by
      refine carriesMatching_of_holdsInBox hφ.1.injective h₀
        (isPlanarTangle_segments hx.injective (by norm_num : (-1 : ℝ) < 1)) ?_ hx1 (hX.congr ?_)
      · intro z hz
        obtain ⟨-, i, hi⟩ := mem_segments.1 hz
        exact hi ▸ hx1 i
      · rw [loopedRow_eq]
        simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
        exact inBox_planarLift_congr fun z _ hz =>
          ⟨fun hm => mem_segments.2 ⟨abs_le.1 hz.le, hm⟩, fun hm => (mem_segments.1 hm).2⟩
    rw [hval _ _ _ hcar, pow_zero, one_smul, pow_zero]
    exact congrArg val (diagram_id δ n)
  | succ j ih =>
    intro φ L₀ hφ h₀ val hval τ hτ hτb X hX
    have hid : ∀ t, (0 : ℝ) < deriv id t := fun t => by simp
    obtain ⟨φ₁, hφ₁, hs₁⟩ :=
      exists_isSubChart hφ contDiff_id contDiff_lowerLevel hid deriv_lowerLevel_pos
    obtain ⟨φ₂, hφ₂, hs₂⟩ :=
      exists_isSubChart hφ contDiff_id contDiff_upperLevel hid deriv_upperLevel_pos
    have hrow₁ : IsPlanarOver φ₁ L₀ (rowLines x) := hs₁.isPlanarOver hφ h₀
    have hL₀ := h₀.holdsInBox hφ.1.injective
    have hL₀' := hrow₁.holdsInBox hφ₁.1.injective
    set C₁ := offBox φ₁ L₀
    have hk : Injective upperLevel := (strictMono_of_deriv_pos deriv_upperLevel_pos).injective
    set T' := (someLevels j).image upperLevel
    have hT'card : T'.card = j := by
      rw [Finset.card_image_of_injective _ hk, (someLevels_spec j).1]
    have hT'pos : ∀ t ∈ T', 0 ≤ t := fun t ht => by
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
      exact (upperLevel_pos s).le
    have hT' : ∀ t ∈ T', |t| < 3 / 4 := fun t ht => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨-, hs1⟩ := (someLevels_spec j).2 s hs
      rw [abs_of_pos (upperLevel_pos s), upperLevel]
      calc Real.exp (s - 1) ≤ Real.exp (-(3 / 4)) := Real.exp_le_exp.2 (by linarith)
        _ < 3 / 4 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.add_one_lt_exp (show (3 / 4 : ℝ) ≠ 0 by norm_num)]
    set l : ℝ := lowerLevel 0
    have hl : l ∉ T' := fun hm => (hT'pos l hm).not_gt (lowerLevel_neg 0)
    have hT₁ : ∀ t ∈ insert l T', |t| < 3 / 4 := fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      exacts [abs_lowerLevel_zero_lt, hT' t ht]
    have h1 : ∀ {T : Finset ℝ}, (∀ t ∈ T, |t| < 3 / 4) → ∀ t ∈ T, |t| < 1 := fun hT t ht =>
      (hT t ht).trans (by norm_num)
    rw [loopedRow_eq] at hX
    obtain ⟨X₁, hiso, hX₁⟩ := hX.exists_meridiansAt hφ (T' := insert l T')
      (fun q hq => by
        obtain ⟨⟨i, hi⟩, h2, -⟩ := hq
        rw [axisRadiusSq, h2, show q.1 0 = x i from hi]
        nlinarith [hxs i, sq_abs (x i), abs_nonneg (x i)])
      (by rw [Finset.card_insert_of_notMem hl, hT'card, hτ]) hτb hT₁
    rw [← loopedRow_eq] at hX₁
    obtain ⟨-, X₀, -, hX₀, -⟩ := hL₀.exists_loops A hφ
      (fun i => (hxs i).trans (by norm_num)) (T := T') (h1 hT') (o := o) (R := K)
    set Z := framed I φ '' ⋃ t ∈ T', meridianAt t
    have hZ := disjoint_lower hφ hs₁ hT'pos
    have hmid : framed I φ '' meridianAt l = framed I φ₁ '' meridianAt 0 := by
      rw [image_framed_meridianAt hφ hs₁ contDiff_lowerLevel]
    have hX₁' : HoldsInBox φ₁ (C₁ ∪ Z) (loopedRow x {0}) X₁ := by
      rw [loopedRow_eq, Finset.set_biUnion_singleton]
      refine hL₀'.add hZ (fun q hq => mem_modelBox_of_mem_meridianAt (by norm_num) hq) ?_
      rw [hX₁.support_loopedRow (h1 hT₁) hL₀, Finset.set_biUnion_insert, image_union, hmid]
      ac_rfl
    have hX₀' : HoldsInBox φ₁ (C₁ ∪ Z) (loopedRow x ∅) X₀ := by
      refine (hL₀'.add hZ (P := ∅) (fun q hq => hq.elim) ?_).congr (by simp [loopedRow_eq])
      rw [hX₀.support_loopedRow (h1 hT') hL₀]
      simp
    obtain ⟨-, La, -, hLa, -⟩ := hL₀'.exists_loops A hφ₁
      (fun i => (hxs i).trans (by norm_num)) (T := {0}) (by simp) (o := o) (R := K)
    obtain ⟨Y, hY, -⟩ := hexp φ₁ hφ₁ C₁ La L₀ hLa (hL₀'.congr (by simp [loopedRow_eq]))
    obtain ⟨X', hX', heq⟩ := hexp φ₁ hφ₁ (C₁ ∪ Z) X₁ X₀ hX₁' hX₀'
    have hstep : ∀ i, SkeinModule.mk o K A (X' i) =
        δ ^ c i • val (ℓ ^ j * End.of (diagram δ (D i))) := by
      intro i
      obtain ⟨T₁, hT₁t, hT₁w, hY₁, hout₁⟩ :=
        carriesMatching_of_holdsInBox hφ₁.1.injective hrow₁ (hT i).1 (hT i).2.1 hx1 (hY i)
      have hg₁ := hs₁.glue hφ h₀ hY₁ hout₁
      have hrow₂ : IsPlanarOver φ₂ (Y i) (rowLines x) :=
        preimage_upperLevel_glue (x := x) (T₁ ∪ rowTails x) ▸ hs₂.isPlanarOver hφ hg₁
      set val₂ : TemperleyLieb δ n →ₗ[K] SkeinModule o K A :=
        δ ^ c i • val ∘ₗ LinearMap.mulRight K (End.of (diagram δ (D i)))
      have hlev : ∀ t ∈ someLevels j, |t| < 3 / 4 := fun t ht => by
        obtain ⟨h0, h4⟩ := (someLevels_spec j).2 t ht
        rw [abs_lt]; constructor <;> linarith
      have hval₂ : IsPlanarValue φ₂ (Y i) x val₂ := by
        rintro D' c' L' ⟨T₂, hT₂, hT₂w, hL₂, hout₂⟩
        obtain ⟨T₀, hT₀, hT₀w, he⟩ := exists_halves_tangle hx1 hx.injective hT₁t hT₁w hT₂ hT₂w
        have hg₂ := hs₂.glue hφ hg₁ hL₂ hout₂
        rw [glue_upper_after_lower, he] at hg₂
        rw [hval _ _ _ ⟨T₀, hT₀, hT₀w, hg₂, (hs₂.agreesOff hout₂).trans (hs₁.agreesOff hout₁)⟩]
        show _ = δ ^ c' • δ ^ c i •
          val (HMul.hMul (α := TemperleyLieb δ n) (diagram δ D') (End.of (diagram δ (D i))))
        rw [diagram_mul, map_smul, smul_smul, smul_smul, ← pow_add, ← pow_add]
        congr 2
        omega
      have hXi : HoldsInBox φ₂ (offBox φ₂ (Y i)) (loopedRow x (someLevels j)) (X' i) := by
        rw [loopedRow_eq, ← union_empty (offBox φ₂ (Y i))]
        refine (hrow₂.holdsInBox hφ₂.1.injective).add (by simp) (fun q hq => ?_) ?_
        · obtain ⟨t, ht, hq⟩ := mem_iUnion₂.1 hq
          exact mem_modelBox_of_mem_meridianAt (h1 hlev t ht) hq
        · rw [(hX' i).2, (hY i).2, union_empty]
          simp only [Z, T', image_iUnion₂, image_framed_meridianAt hφ hs₂ contDiff_upperLevel,
            Finset.set_biUnion_finset_image]
          ac_rfl
      exact ih φ₂ (Y i) hφ₂ hrow₂ val₂ hval₂ (someLevels j) (someLevels_spec j).1 hlev (X' i) hXi
    rw [sub_eq_iff_eq_add] at heq
    rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, heq,
      ih φ L₀ hφ h₀ val hval T' hT'card hT' X₀ hX₀, pow_succ, mul_add, Finset.mul_sum, map_add,
      map_sum, mul_smul_comm, mul_one, map_smul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hstep, mul_smul_comm, map_smul, smul_smul]

omit hE hδA hδ in
/-- **A coloured loop round a planar row.** -/
theorem exists_loopThreading_planar [I.Boundaryless] {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (hxs : ∀ i, |x i| < 1 / 16) :
    ∃ ℓ : TemperleyLieb δ n, idCoeff ℓ = loopEigen A n ∧
      ∀ (φ : Space → M) L₀, IsPositiveEmbedding o φ → IsPlanarOver φ L₀ (rowLines x) →
        ∀ val : TemperleyLieb δ n →ₗ[K] SkeinModule o K A, IsPlanarValue φ L₀ x val →
        ∀ P : Polynomial K, ∃ (G : FramedLink I M) (i : Fin G.numComponents)
          (Q : Fin G.numComponents → Polynomial K),
          Q i = P ∧ SkeinModule.threadEach o A G Q = val (Polynomial.aeval ℓ P) := by
  obtain ⟨ℓ, hℓ, hloop⟩ := exists_loopElement_planar (o := o) (A := A) hx hxs
  refine ⟨ℓ, hℓ, fun φ L₀ hφ h₀ val hval P => ?_⟩
  have hL₀ := h₀.holdsInBox hφ.1.injective
  have hlines : lineSet (Finset.univ.image x) = planarLift (rowLines x) := by
    ext q; simp [lineSet, planarLift, rowLines, eq_comm]
  obtain ⟨G, i, Q, T, N, hQ, hN, hsum⟩ := exists_threadEach_eq_sum (o := o) hφ A
    (fun y hy => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
      linarith [hxs l]) (hlines.symm ▸ hL₀) P
  refine ⟨G, i, Q, hQ, ?_⟩
  rw [hsum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨hc, hT, hk⟩ := hN k
  rw [hlines] at hk
  obtain ⟨La, Lr, ha, hr, e⟩ := hL₀.exists_loops A hφ (fun i => (hxs i).trans (by norm_num))
    (T := T k) (fun t ht => (hT t ht).trans (by norm_num)) (o := o) (R := K)
  rw [← Algebra.smul_def, map_smul, SkeinModule.mk_eq_mk_of_isIsotopic (hk.isIsotopic ha rfl), e,
    hloop φ L₀ hφ h₀ val hval (T k) hT Lr hr, hc]

/-- **Negligible elements are killed at planar rows.** -/
theorem negligible_mem_planarKilled [I.Boundaryless] {r : ℕ} (hr : 2 ≤ r)
    (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (hq : ∀ (G : FramedLink I M) (i : Fin G.numComponents) (Q : Fin G.numComponents → K[X]),
      Q i = Chebyshev.S K ((r : ℤ) - 1) → q (SkeinModule.threadEach o A G Q) = 0)
    {N : ℕ} {z : TemperleyLieb δ N} (hz : Canon.TL.IsNegligible z.asHom) (x : Fin N → ℝ) :
    z ∈ planarKilled δ q x := by
  have hjw : ∀ y : Fin (r - 1) → ℝ, jonesWenzl δ (r - 1) ∈ planarKilled δ q y := by
    refine mem_planarKilled_of_small hE hδA hδ (η := 1 / 16) (by norm_num) (by norm_num)
      fun y hy => mem_planarKilled.2 fun φ L₀ val hφ h₀ hy1 hm hval => ?_
    obtain ⟨ℓ, hℓ, hthread⟩ := exists_loopThreading_planar (o := o) (A := A) (δ := δ) hm hy
    have hg : (fun i : Fin (r - 1) => if h : (i : ℕ) < r - 1 then y ⟨i, h⟩ else 0) = y :=
      funext fun i => dif_pos i.isLt
    have h := jonesWenzl_asHom_mem_of_aeval_mem (δ := δ)
      (K := fun n => planarKilled δ q fun i : Fin n =>
        if h : (i : ℕ) < r - 1 then y ⟨i, h⟩ else 0)
      (fun n a b w hw => mul_mem_planarKilled_right hE hδA hδ
        (mul_mem_planarKilled_left hE hδA hδ hw b) a)
      (fun j _ hj => eval_S_ne_zero hA hδA (by omega)) ℓ (Chebyshev.S K ((r : ℤ) - 1)) (by
        rw [hg]
        refine mem_planarKilled.2 fun φ L₀ val hφ h₀ _ _ hval => ?_
        obtain ⟨G, i, Q, hQ, e⟩ := hthread φ L₀ hφ h₀ val hval (Chebyshev.S K ((r : ℤ) - 1))
        exact (congrArg q e).symm.trans (hq G i Q hQ))
      (by rw [hℓ]; exact eval_loopEigen_ne_zero hr hA hrK)
    rw [hg] at h
    exact mem_planarKilled.1 h φ L₀ val hφ h₀ hy1 hm hval
  have h := mem_of_isNegligible_end (K := fun n => ⨅ y : Fin n → ℝ, planarKilled δ q y)
    (fun n a b w hw => ?_) (fun n w hw => ?_) hδ (N := r - 1)
    (fun j _ hj => eval_S_ne_zero hA hδA (by omega)) ((Submodule.mem_iInf _).2 hjw) hz
  · exact (Submodule.mem_iInf _).1 h x
  · simp only [Submodule.mem_iInf] at hw ⊢
    exact fun y => mul_mem_planarKilled_right hE hδA hδ
      (mul_mem_planarKilled_left hE hδA hδ (hw y) b) a
  · simp only [Submodule.mem_iInf] at hw ⊢
    exact fun y => tensorHom_id_mem_planarKilled hE hδA hδ hw y

/-- **Negligible combinations vanish in a box.**  Links that agree off coordinates and carry there
the matchings of a negligible combination: `q` kills the combination, each divided by its loop
values. -/
theorem sum_smul_apply_mk_eq_zero [I.Boundaryless] {r : ℕ} (hr : 2 ≤ r)
    (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (hq : ∀ (G : FramedLink I M) (i : Fin G.numComponents) (Q : Fin G.numComponents → K[X]),
      Q i = Chebyshev.S K ((r : ℤ) - 1) → q (SkeinModule.threadEach o A G Q) = 0)
    {ι : Type*} {N : ℕ} (t : Finset ι) (a : ι → K) (D : ι → PlanarMatching N N)
    (hz : Canon.TL.IsNegligible (∑ j ∈ t, a j • diagram δ (D j)))
    {φ : Space → M} (hφ : IsPositiveEmbedding o φ) {x : Fin N → ℝ} (hx : ∀ i, |x i| < 1)
    (hm : StrictMono x) {L₀ : FramedLink I M} (h₀ : IsPlanarOver φ L₀ (rowLines x))
    {c : ι → ℕ} {L : ι → FramedLink I M}
    (hL : ∀ j ∈ t, CarriesMatching φ L₀ x (D j) (c j) (L j)) :
    ∑ j ∈ t, (a j * (δ ^ c j)⁻¹) • q (SkeinModule.mk o K A (L j)) = 0 := by
  obtain ⟨val, hval⟩ := exists_isPlanarValue (A := A) hE hδA hδ hφ h₀ hx hm
  have h0 := mem_planarKilled.1 (negligible_mem_planarKilled hE hδA hδ hr hA hrK hq
    (z := (∑ j ∈ t, a j • diagram δ (D j) : TemperleyLieb δ N)) hz x) φ L₀ val hφ h₀ hx hm hval
  rw [map_sum, map_sum] at h0
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) h0
  rw [hval _ _ _ (hL j hj), map_smul, map_smul, map_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hδ), mul_one]

end Export.PlanarNegligible

end
