import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Triple
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Frames of the cokernels of a map of twists

For a map `σ : L → L'` on a chart, the functions carrying `L'` into the image of `L` form an ideal
`I`. An `r`-tuple generating `E` modulo `I` and a section generating `L'` modulo the image give
frames over `A ⧸ I` of the cokernels on `E ⊗ L'`, `L'` and `det E ⊗ L'`, and two such choices
differ as a change of a frame of `E` and one of the twist.

## Main statements

* `DetCohomology.Weil.CokernelFrame.bijective_X`, `DetCohomology.Weil.CokernelFrame.bijective_Y`,
  `DetCohomology.Weil.CokernelFrame.bijective_Z`.
* `DetCohomology.Weil.CokernelFrame.exists_change`.
-/

universe u

namespace DetCohomology.Weil

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] {r : ℕ} {S : Setting P r}
  {T T' : Triple S} (σ : TripleHom T T') {A : Subalgebra R P}
  {SE : Submodule A S.E.carrier} {SY : Submodule A T.Y.carrier} {SY' : Submodule A T'.Y.carrier}

/-- The functions that carry the target into the image. -/
def TripleHom.ideal (SY : Submodule A T.Y.carrier) (SY' : Submodule A T'.Y.carrier) : Ideal A where
  carrier := {p | ∀ y ∈ SY', ∃ w ∈ SY, σ.Y w = (p : P) • y}
  add_mem' {p q} hp hq y hy := by
    obtain ⟨w, hw, e⟩ := hp y hy
    obtain ⟨w', hw', e'⟩ := hq y hy
    exact ⟨w + w', add_mem hw hw', by rw [map_add, e, e', AddMemClass.coe_add, add_smul]⟩
  zero_mem' y _ := ⟨0, zero_mem _, by simp⟩
  smul_mem' c p hp y hy := by
    obtain ⟨w, hw, e⟩ := hp y hy
    exact ⟨(c : P) • w, Cover.smul_mem_of_mem c.2 hw,
      by rw [map_smul, e, smul_eq_mul, MulMemClass.coe_mul, mul_smul]⟩

/-- An `r`-tuple generating the bundle modulo the ideal and a section generating the target line
bundle modulo the image. -/
structure CokernelFrame (SE : Submodule A S.E.carrier) (SY : Submodule A T.Y.carrier)
    (SY' : Submodule A T'.Y.carrier) where
  /-- The tuple of sections of the bundle. -/
  e : Fin r → S.E.carrier
  e_mem : ∀ j, e j ∈ SE
  /-- The section of the line bundle. -/
  ν : T'.Y.carrier
  ν_mem : ν ∈ SY'
  genY : ∀ y ∈ SY', ∃ p : A, ∃ w ∈ SY, y = (p : P) • ν + σ.Y w
  genE : ∀ v ∈ SE, ∃ c : Fin r → A, ∃ δ ∈ σ.ideal SY SY' • SE, v = (∑ j, (c j : P) • e j) + δ

namespace CokernelFrame

variable {σ} (F : CokernelFrame σ SE SY SY') (K' : TripleCover T' SE SY')

theorem exists_apply_β {p : A} (hp : p ∈ σ.ideal SY SY') {v : S.E.carrier} (hv : v ∈ SE)
    {y : T'.Y.carrier} (hy : y ∈ SY') :
    ∃ x ∈ T.spanX SE SY, σ.X x = (p : P) • T'.β v y := by
  obtain ⟨w, hw, e⟩ := hp y hy
  exact ⟨T.β v w, Submodule.subset_span ⟨v, hv, w, hw, rfl⟩, by rw [σ.map_β, e, map_smul]⟩

theorem exists_apply_γ {p : A} (hp : p ∈ σ.ideal SY SY') {v : Fin r → S.E.carrier}
    (hv : ∀ i, v i ∈ SE) {y : T'.Y.carrier} (hy : y ∈ SY') :
    ∃ x ∈ T.spanZ SE SY, σ.Z x = (p : P) • T'.γ (S.α v) y := by
  obtain ⟨w, hw, e⟩ := hp y hy
  exact ⟨T.γ (S.α v) w, Submodule.subset_span ⟨v, hv, w, hw, rfl⟩,
    by rw [σ.map_γ, e, map_smul]⟩

theorem exists_apply_of_mem_smul {δ : S.E.carrier} (hδ : δ ∈ σ.ideal SY SY' • SE)
    {y : T'.Y.carrier} (hy : y ∈ SY') : ∃ x ∈ T.spanX SE SY, σ.X x = T'.β δ y := by
  refine Submodule.smul_induction_on hδ (fun p hp v hv ↦ ?_) fun a b ha hb ↦ ?_
  · obtain ⟨x, hx, e⟩ := exists_apply_β (σ := σ) hp hv hy
    exact ⟨x, hx, by rw [e, Subalgebra.smul_def, map_smul, LinearMap.smul_apply]⟩
  · obtain ⟨x, hx, e⟩ := ha
    obtain ⟨x', hx', e'⟩ := hb
    exact ⟨x + x', add_mem hx hx', by rw [map_add, e, e', map_add, LinearMap.add_apply]⟩

include F in
theorem mem_ideal {p : A} {w : T.Y.carrier} (hw : w ∈ SY) (h : σ.Y w = (p : P) • F.ν) :
    p ∈ σ.ideal SY SY' := by
  intro y hy
  obtain ⟨q, w', hw', rfl⟩ := F.genY y hy
  exact ⟨(q : P) • w + (p : P) • w', add_mem (Cover.smul_mem_of_mem q.2 hw)
    (Cover.smul_mem_of_mem p.2 hw'),
    by rw [map_add, map_smul, map_smul, h, smul_add, smul_smul, smul_smul, mul_comm]⟩

/-- The coordinates of the frame of the bundle on a piece. -/
def coords (m : Fin K'.coverE.size) : Matrix (Fin r) (Fin r) A :=
  Matrix.of fun i j ↦ ⟨K'.coverE.φ m i (F.e j), K'.coverE.φ_mem m i _ (F.e_mem j)⟩

theorem φ_mem_ideal {δ : S.E.carrier} (hδ : δ ∈ σ.ideal SY SY' • SE) (m : Fin K'.coverE.size)
    (i : Fin r) : ∃ q ∈ σ.ideal SY SY', (q : P) = K'.coverE.φ m i δ := by
  refine Submodule.smul_induction_on hδ (fun p hp v hv ↦ ?_) fun a b ha hb ↦ ?_
  · exact ⟨p * ⟨K'.coverE.φ m i v, K'.coverE.φ_mem m i v hv⟩, Ideal.mul_mem_right _ _ hp,
      by rw [Subalgebra.smul_def, map_smul]; rfl⟩
  · obtain ⟨q, hq, e⟩ := ha
    obtain ⟨q', hq', e'⟩ := hb
    exact ⟨q + q', add_mem hq hq', by rw [map_add, AddMemClass.coe_add, e, e']⟩

/-- The coordinates of a tuple are, modulo the ideal, those of the frame times its coefficients. -/
theorem mk_coords {v : Fin r → S.E.carrier} (hv : ∀ j, v j ∈ SE) {c : Fin r → Fin r → A}
    {δ : Fin r → S.E.carrier} (hδ : ∀ j, δ j ∈ σ.ideal SY SY' • SE)
    (h : ∀ j, v j = (∑ i, (c j i : P) • F.e i) + δ j) (m : Fin K'.coverE.size) :
    (Matrix.of fun i j ↦ Ideal.Quotient.mk (σ.ideal SY SY')
      ⟨K'.coverE.φ m i (v j), K'.coverE.φ_mem m i _ (hv j)⟩) =
      (F.coords K' m * Matrix.of fun i j ↦ c j i).map (Ideal.Quotient.mk (σ.ideal SY SY')) := by
  ext i j
  obtain ⟨q, hq, e⟩ := φ_mem_ideal K' (hδ j) m i
  rw [Matrix.map_apply, Matrix.of_apply, Ideal.Quotient.eq]
  convert hq using 1
  refine Subtype.ext ?_
  simp only [Matrix.mul_apply, coords, Matrix.of_apply, AddSubgroupClass.coe_sub,
    AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, e, h j, map_add, map_sum, map_smul,
    smul_eq_mul]
  rw [sub_eq_iff_eq_add', add_left_inj]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- On a piece the determinant of the coordinates of the frame is invertible modulo the ideal up
to a power of the function of the piece. -/
theorem exists_mul_det (m : Fin K'.coverE.size) : ∃ q : A,
    (F.coords K' m).det * q - K'.coverE.f m ^ r ∈ σ.ideal SY SY' := by
  choose c δ hδ hc using fun j ↦ F.genE _ (K'.coverE.e_mem m j)
  refine ⟨(Matrix.of fun i j ↦ c j i).det, Ideal.Quotient.eq.1 ?_⟩
  rw [map_pow, map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, ← Matrix.det_mul, ← Matrix.map_mul,
    ← F.mk_coords K' (K'.coverE.e_mem m) hδ hc m]
  rw [show (Matrix.of fun i j ↦ Ideal.Quotient.mk (σ.ideal SY SY')
      ⟨K'.coverE.φ m i (K'.coverE.e m j), K'.coverE.φ_mem m i _ (K'.coverE.e_mem m j)⟩) =
      Matrix.diagonal fun _ ↦ Ideal.Quotient.mk (σ.ideal SY SY') (K'.coverE.f m) from
    Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [K'.coverE.φ_e]
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.of_apply, ← map_zero (Ideal.Quotient.mk _)]
        exact congrArg _ (Subtype.ext (by simp [K'.coverE.φ_e, hij]))]
  simp

include K' in
theorem mem_ideal_of_forall {p : A}
    (h : ∀ m, ∃ n : ℕ, K'.coverE.f m ^ n * p ∈ σ.ideal SY SY') : p ∈ σ.ideal SY SY' := by
  choose n hn using h
  obtain ⟨N, hN⟩ : ∃ N, ∀ m, n m ≤ N :=
    ⟨Finset.univ.sup n, fun m ↦ Finset.le_sup (Finset.mem_univ m)⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
    (show (1 : A) ∈ Ideal.span (Set.range fun m ↦ K'.coverE.f m ^ N) by
      rw [K'.span_pow]; trivial)
  rw [← one_mul p, ← hb, Finset.sum_mul]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [smul_eq_mul, mul_assoc, ← Nat.sub_add_cancel (hN m), pow_add, mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hn m))

include K' in
/-- A combination of the products of the frame lies in the image only with coefficients in the
ideal. -/
theorem coeff_mem_X {p : Fin r → A} {x : T.X.carrier} (hx : x ∈ T.spanX SE SY)
    (h : σ.X x = ∑ j, (p j : P) • T'.β (F.e j) F.ν) (j : Fin r) : p j ∈ σ.ideal SY SY' := by
  refine mem_ideal_of_forall K' fun m ↦ ?_
  have hrow : ∀ i, ((F.coords K' m).mulVec p) i * K'.coverE.f m ∈ σ.ideal SY SY' := by
    intro i
    have hsp : ∃ w ∈ SY, σ.Y w = K'.ξ m i (σ.X x) • K'.l m := by
      clear h
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨v, hv, y, hy, rfl⟩ := hx
        refine ⟨(K'.coverE.φ m i v * K'.coverE.f m) • y, Cover.smul_mem_of_mem
          (mul_mem (K'.coverE.φ_mem m i v hv) (K'.coverE.f m).2) hy, ?_⟩
        rw [σ.map_β, K'.ξ_β, map_smul, mul_smul, mul_smul, K'.smul_eqY]
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨w, hw, e⟩ := ha
        obtain ⟨w', hw', e'⟩ := hb
        exact ⟨w + w', add_mem hw hw', by rw [map_add, e, e', map_add, map_add, add_smul]⟩
      | smul c a _ ha =>
        obtain ⟨w, hw, e⟩ := ha
        exact ⟨c • w, Submodule.smul_mem _ c hw, by
          rw [LinearMap.map_smul_of_tower, e, LinearMap.map_smul_of_tower,
            LinearMap.map_smul_of_tower, smul_assoc]⟩
    obtain ⟨w, hw, e⟩ := hsp
    refine F.mem_ideal hw (e.trans ?_)
    simp only [h, map_sum, map_smul, smul_eq_mul, K'.ξ_β, Matrix.mulVec, dotProduct, coords,
      Matrix.of_apply, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Finset.sum_smul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_smul, mul_smul, mul_smul, mul_smul, ← K'.smul_eqY, smul_comm (p l : P)]
  obtain ⟨q, hq⟩ := F.exists_mul_det K' m
  refine ⟨r + 1, ?_⟩
  rw [← neg_sub, Ideal.neg_mem_iff] at hq
  rw [show K'.coverE.f m ^ (r + 1) * p j = (K'.coverE.f m ^ r - (F.coords K' m).det * q) *
      (K'.coverE.f m * p j) + q * ((F.coords K' m).det * p j * K'.coverE.f m) by ring]
  refine add_mem (Ideal.mul_mem_right _ _ hq) (Ideal.mul_mem_left _ _ ?_)
  have hadj : (F.coords K' m).det * p j =
      ∑ i, (F.coords K' m).adjugate j i * ((F.coords K' m).mulVec p) i := by
    have := congrFun (congrArg (fun M ↦ Matrix.mulVec M p) (F.coords K' m).adjugate_mul) j
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul] at this
    exact this.symm
  rw [hadj, Finset.sum_mul]
  exact Submodule.sum_mem _ fun i _ ↦ by
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (hrow i)

include K' in
/-- A multiple of the product of the frame lies in the image of the twist of the determinant only
with coefficient in the ideal. -/
theorem coeff_mem_Z {p : A} {x : T.Z.carrier} (hx : x ∈ T.spanZ SE SY)
    (h : σ.Z x = (p : P) • T'.γ (S.α F.e) F.ν) : p ∈ σ.ideal SY SY' := by
  refine mem_ideal_of_forall K' fun m ↦ ?_
  have hsp : ∃ w ∈ SY, σ.Y w = K'.ζ m (σ.Z x) • K'.l m := by
    clear h
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, y, hy, rfl⟩ := hx
      refine ⟨(K'.η m (S.α v) * K'.coverE.f m) • y, Cover.smul_mem_of_mem
        (mul_mem ?_ (K'.coverE.f m).2) hy, ?_⟩
      · rw [K'.η_α, Matrix.det_apply]
        refine Subalgebra.sum_mem _ fun s _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul]
        exact mul_mem (intCast_mem A _)
          (Subalgebra.prod_mem _ fun i _ ↦ K'.coverE.φ_mem m _ _ (hv i))
      · rw [σ.map_γ, K'.ζ_γ, map_smul, mul_smul, mul_smul, K'.smul_eqY]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨w, hw, e⟩ := ha
      obtain ⟨w', hw', e'⟩ := hb
      exact ⟨w + w', add_mem hw hw', by rw [map_add, e, e', map_add, map_add, add_smul]⟩
    | smul c a _ ha =>
      obtain ⟨w, hw, e⟩ := ha
      exact ⟨c • w, Submodule.smul_mem _ c hw, by
        rw [LinearMap.map_smul_of_tower, e, LinearMap.map_smul_of_tower,
          LinearMap.map_smul_of_tower, smul_assoc]⟩
  obtain ⟨w, hw, e⟩ := hsp
  have hdet : K'.η m (S.α F.e) = ((F.coords K' m).det : A) := by
    rw [K'.η_α]
    exact ((A.val : A →ₐ[R] P).toRingHom.map_det (F.coords K' m)).symm
  have hrow : p * (F.coords K' m).det * K'.coverE.f m ∈ σ.ideal SY SY' := by
    refine F.mem_ideal hw (e.trans ?_)
    rw [h, map_smul, K'.ζ_γ, hdet, smul_eq_mul, MulMemClass.coe_mul, MulMemClass.coe_mul,
      mul_smul, mul_smul, mul_smul, mul_smul, ← K'.smul_eqY]
  obtain ⟨q, hq⟩ := F.exists_mul_det K' m
  refine ⟨r + 1, ?_⟩
  rw [← neg_sub, Ideal.neg_mem_iff] at hq
  rw [show K'.coverE.f m ^ (r + 1) * p = (K'.coverE.f m ^ r - (F.coords K' m).det * q) *
      (K'.coverE.f m * p) + q * (p * (F.coords K' m).det * K'.coverE.f m) by ring]
  exact add_mem (Ideal.mul_mem_right _ _ hq) (Ideal.mul_mem_left _ _ hrow)

/-- The cokernel of a map on the sections of a chart. -/
abbrev cokernel {M M' : Type u} [AddCommGroup M] [AddCommGroup M'] [Module P M] [Module P M']
    (f : M →ₗ[P] M') (U : Submodule A M) (U' : Submodule A M') : Type u :=
  U' ⧸ (U.map (f.restrictScalars A)).comap U'.subtype

theorem mk_eq_mk_iff {M M' : Type u} [AddCommGroup M] [AddCommGroup M'] [Module P M] [Module P M']
    {f : M →ₗ[P] M'} {U : Submodule A M} {U' : Submodule A M'} (a b : U') :
    (Submodule.Quotient.mk a : cokernel f U U') = Submodule.Quotient.mk b ↔
      ∃ x ∈ U, f x = (a : M') - b := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.mem_map]
  rfl

/-- The frame of the cokernel on `E ⊗ L'`. -/
def mapX : (Fin r → A ⧸ σ.ideal SY SY') →ₗ[A] cokernel σ.X (T.spanX SE SY) (T'.spanX SE SY') :=
  LinearMap.lsum A _ A fun j ↦ Submodule.liftQ _ (LinearMap.toSpanSingleton A _
    (Submodule.Quotient.mk ⟨T'.β (F.e j) F.ν,
      Submodule.subset_span ⟨_, F.e_mem j, _, F.ν_mem, rfl⟩⟩)) fun p hp ↦ by
    obtain ⟨x, hx, e⟩ := exists_apply_β (σ := σ) hp (F.e_mem j) F.ν_mem
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_zero, mk_eq_mk_iff]
    exact ⟨x, hx, e.trans (by simp [Subalgebra.smul_def])⟩

/-- The frame of the cokernel on `L'`. -/
def mapY : (Fin 1 → A ⧸ σ.ideal SY SY') →ₗ[A] cokernel σ.Y SY SY' :=
  LinearMap.lsum A _ A fun _ ↦ Submodule.liftQ _ (LinearMap.toSpanSingleton A _
    (Submodule.Quotient.mk ⟨F.ν, F.ν_mem⟩)) fun p hp ↦ by
    obtain ⟨x, hx, e⟩ := hp F.ν F.ν_mem
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_zero, mk_eq_mk_iff]
    exact ⟨x, hx, e.trans (by simp [Subalgebra.smul_def])⟩

/-- The frame of the cokernel on `det E ⊗ L'`. -/
def mapZ : (Fin 1 → A ⧸ σ.ideal SY SY') →ₗ[A] cokernel σ.Z (T.spanZ SE SY) (T'.spanZ SE SY') :=
  LinearMap.lsum A _ A fun _ ↦ Submodule.liftQ _ (LinearMap.toSpanSingleton A _
    (Submodule.Quotient.mk ⟨T'.γ (S.α F.e) F.ν,
      Submodule.subset_span ⟨_, F.e_mem, _, F.ν_mem, rfl⟩⟩)) fun p hp ↦ by
    obtain ⟨x, hx, e⟩ := exists_apply_γ (σ := σ) hp F.e_mem F.ν_mem
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_zero, mk_eq_mk_iff]
    exact ⟨x, hx, e.trans (by simp [Subalgebra.smul_def])⟩

theorem mapX_mk (p : Fin r → A) :
    F.mapX (fun j ↦ Ideal.Quotient.mk _ (p j)) =
      Submodule.Quotient.mk ⟨∑ j, (p j : P) • T'.β (F.e j) F.ν, Submodule.sum_mem _ fun j _ ↦
        Cover.smul_mem_of_mem (p j).2 (Submodule.subset_span ⟨_, F.e_mem j, _, F.ν_mem, rfl⟩)⟩ := by
  simp only [mapX, LinearMap.lsum_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans ((map_sum ((T.spanX SE SY).map
    (σ.X.restrictScalars A) |>.comap (T'.spanX SE SY').subtype).mkQ (fun j ↦
      (⟨(p j : P) • T'.β (F.e j) F.ν, Cover.smul_mem_of_mem (p j).2
        (Submodule.subset_span ⟨_, F.e_mem j, _, F.ν_mem, rfl⟩)⟩ : T'.spanX SE SY')) _).symm.trans
    (congrArg _ (Subtype.ext (by simp))))
  rfl

theorem mapY_mk (p : A) :
    F.mapY (fun _ ↦ Ideal.Quotient.mk _ p) =
      Submodule.Quotient.mk ⟨(p : P) • F.ν, Cover.smul_mem_of_mem p.2 F.ν_mem⟩ := by
  simp only [mapY, LinearMap.lsum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Fin.sum_univ_one]
  rfl

theorem mapZ_mk (p : A) :
    F.mapZ (fun _ ↦ Ideal.Quotient.mk _ p) =
      Submodule.Quotient.mk ⟨(p : P) • T'.γ (S.α F.e) F.ν, Cover.smul_mem_of_mem p.2
        (Submodule.subset_span ⟨_, F.e_mem, _, F.ν_mem, rfl⟩)⟩ := by
  simp only [mapZ, LinearMap.lsum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Fin.sum_univ_one]
  rfl

/-- The product of a section of the bundle and one of the line bundle in the frame. -/
theorem exists_β_eq {v : S.E.carrier} (hv : v ∈ SE) {c : Fin r → A} {δ : S.E.carrier}
    (hδ : δ ∈ σ.ideal SY SY' • SE) (h : v = (∑ j, (c j : P) • F.e j) + δ) {y : T'.Y.carrier}
    {p : A} {w : T.Y.carrier} (hw : w ∈ SY) (hp : y = (p : P) • F.ν + σ.Y w) :
    ∃ x ∈ T.spanX SE SY,
      σ.X x = T'.β v y - ∑ j, ((p * c j : A) : P) • T'.β (F.e j) F.ν := by
  obtain ⟨x, hx, e⟩ := exists_apply_of_mem_smul (σ := σ) hδ F.ν_mem
  refine ⟨T.β v w + (p : P) • x, add_mem (Submodule.subset_span ⟨v, hv, w, hw, rfl⟩)
    (Cover.smul_mem_of_mem p.2 hx), ?_⟩
  have hv' : T'.β v F.ν = (∑ j, (c j : P) • T'.β (F.e j) F.ν) + T'.β δ F.ν := by
    simp [h, LinearMap.add_apply]
  rw [map_add, σ.map_β, map_smul, e, hp, map_add, map_smul, hv', smul_add, Finset.smul_sum,
    Finset.sum_congr rfl fun j _ ↦ show (p : P) • (c j : P) • T'.β (F.e j) F.ν =
      ((p * c j : A) : P) • T'.β (F.e j) F.ν by rw [smul_smul]; rfl]
  abel

include K' in
/-- The product of a wedge of sections and a section of the line bundle in the frame. -/
theorem exists_γ_eq {v : Fin r → S.E.carrier} (hv : ∀ j, v j ∈ SE) {c : Fin r → Fin r → A}
    {δ : Fin r → S.E.carrier} (hδ : ∀ j, δ j ∈ σ.ideal SY SY' • SE)
    (h : ∀ j, v j = (∑ i, (c j i : P) • F.e i) + δ j) {y : T'.Y.carrier} {p : A}
    {w : T.Y.carrier} (hw : w ∈ SY) (hp : y = (p : P) • F.ν + σ.Y w) :
    ∃ x ∈ T.spanZ SE SY, σ.Z x = T'.γ (S.α v) y -
      ((p * (Matrix.of fun i j ↦ c j i).det : A) : P) • T'.γ (S.α F.e) F.ν := by
  set D := (Matrix.of fun i j ↦ c j i).det
  suffices hz : ∃ x ∈ T.spanZ SE SY,
      σ.Z x = T'.γ (S.α v) F.ν - (D : P) • T'.γ (S.α F.e) F.ν by
    obtain ⟨x, hx, e⟩ := hz
    refine ⟨T.γ (S.α v) w + (p : P) • x, add_mem (Submodule.subset_span ⟨v, hv, w, hw, rfl⟩)
      (Cover.smul_mem_of_mem p.2 hx), ?_⟩
    rw [map_add, σ.map_γ, map_smul, e, hp, map_add, map_smul, smul_sub, smul_smul,
      MulMemClass.coe_mul]
    abel
  have hm : ∀ m, ∃ q ∈ σ.ideal SY SY', (q : P) = K'.η m (S.α v) - D * K'.η m (S.α F.e) := by
    intro m
    have hd : ∀ u : Fin r → S.E.carrier, ∀ hu : ∀ j, u j ∈ SE, K'.η m (S.α u) =
        ((Matrix.of fun i j : Fin r ↦ (⟨K'.coverE.φ m i (u j), K'.coverE.φ_mem m i _ (hu j)⟩ : A)).det : P) :=
      fun u hu ↦ by
        rw [K'.η_α]
        exact ((A.val : A →ₐ[R] P).toRingHom.map_det (Matrix.of fun i j : Fin r ↦
          (⟨K'.coverE.φ m i (u j), K'.coverE.φ_mem m i _ (hu j)⟩ : A))).symm
    refine ⟨(Matrix.of fun i j : Fin r ↦ (⟨K'.coverE.φ m i (v j), K'.coverE.φ_mem m i _ (hv j)⟩ : A)).det -
      D * (F.coords K' m).det, ?_, ?_⟩
    swap
    · rw [hd v hv, hd F.e F.e_mem]
      rfl
    refine Ideal.Quotient.eq.1 ?_
    rw [RingHom.map_det, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    have := F.mk_coords K' hv hδ h m
    rw [Matrix.map_mul] at this
    refine (congrArg Matrix.det this).trans ?_
    rw [Matrix.det_mul, RingHom.map_det, RingHom.mapMatrix_apply, mul_comm]
  choose q hq hqe using hm
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
    (show (1 : A) ∈ Ideal.span (Set.range fun m ↦ K'.coverE.f m ^ r) by rw [K'.span_pow]; trivial)
  choose x hx hxe using fun m ↦
    exists_apply_γ (σ := σ) (Ideal.mul_mem_left _ (b m) (hq m)) (K'.coverE.e_mem m) F.ν_mem
  refine ⟨∑ m, x m, Submodule.sum_mem _ fun m _ ↦ hx m, ?_⟩
  have h1 : ∑ m, (b m : P) * (K'.coverE.f m : P) ^ r = 1 := by
    simpa [smul_eq_mul] using congrArg (Subtype.val : A → P) hb
  rw [map_sum]
  conv_rhs => rw [← one_smul P (T'.γ (S.α v) F.ν - (D : P) • T'.γ (S.α F.e) F.ν), ← h1,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hs : ∀ z, (K'.coverE.f m : P) ^ r • T'.γ z F.ν =
      K'.η m z • T'.γ (S.α (K'.coverE.e m)) F.ν := fun z ↦ by
    rw [← LinearMap.smul_apply, ← map_smul, K'.smul_eqK, map_smul, LinearMap.smul_apply]
  rw [hxe, MulMemClass.coe_mul, hqe, mul_smul (b m : P) ((K'.coverE.f m : P) ^ r), smul_sub,
    smul_comm ((K'.coverE.f m : P) ^ r), hs, hs, smul_smul (D : P), ← sub_smul, smul_smul]

include K' in
theorem bijective_X : Function.Bijective (F.mapX (σ := σ)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun x ↦ ?_⟩
  · choose p hp using fun j ↦ Ideal.Quotient.mk_surjective (c j)
    obtain rfl : (fun j ↦ Ideal.Quotient.mk _ (p j)) = c := funext hp
    rw [mapX_mk, ← Submodule.Quotient.mk_zero, mk_eq_mk_iff] at hc
    obtain ⟨x, hx, e⟩ := hc
    exact funext fun j ↦ Ideal.Quotient.eq_zero_iff_mem.2
      (F.coeff_mem_X K' hx (e.trans (by simp)) j)
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    suffices ∃ p : Fin r → A, ∃ w ∈ T.spanX SE SY,
        σ.X w = x - ∑ j, (p j : P) • T'.β (F.e j) F.ν by
      obtain ⟨p, w, hw, e⟩ := this
      exact ⟨_, ((F.mapX_mk p).trans ((mk_eq_mk_iff _ _).2
        ⟨-w, neg_mem hw, by rw [map_neg, e, neg_sub]⟩))⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, y, hy, rfl⟩ := hx
      obtain ⟨c, δ, hδ, h⟩ := F.genE v hv
      obtain ⟨p, w, hw, hp⟩ := F.genY y hy
      exact ⟨fun j ↦ p * c j, F.exists_β_eq hv hδ h hw hp⟩
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, w, hw, e⟩ := ha
      obtain ⟨p', w', hw', e'⟩ := hb
      refine ⟨p + p', w + w', add_mem hw hw', ?_⟩
      simp [e, e', add_smul, Finset.sum_add_distrib]
      abel
    | smul d a _ ha =>
      obtain ⟨p, w, hw, e⟩ := ha
      refine ⟨d • p, (d : P) • w, Cover.smul_mem_of_mem d.2 hw, ?_⟩
      simp [e, smul_sub, Subalgebra.smul_def, Finset.smul_sum, mul_smul]

theorem bijective_Y : Function.Bijective (F.mapY (σ := σ)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (c 0)
    obtain rfl : (fun _ ↦ Ideal.Quotient.mk _ p) = c := funext fun i ↦ by
      rw [Subsingleton.elim i 0, hp]
    rw [mapY_mk, ← Submodule.Quotient.mk_zero, mk_eq_mk_iff] at hc
    obtain ⟨x, hx, e⟩ := hc
    exact funext fun _ ↦ Ideal.Quotient.eq_zero_iff_mem.2 (F.mem_ideal hx (e.trans (by simp)))
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨p, w, hw, hp⟩ := F.genY y hy
    exact ⟨_, (F.mapY_mk p).trans ((mk_eq_mk_iff _ _).2
      ⟨-w, neg_mem hw, by show σ.Y (-w) = (p : P) • F.ν - y; rw [map_neg, hp]; abel⟩)⟩

include K' in
theorem bijective_Z : Function.Bijective (F.mapZ (σ := σ)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (c 0)
    obtain rfl : (fun _ ↦ Ideal.Quotient.mk _ p) = c := funext fun i ↦ by
      rw [Subsingleton.elim i 0, hp]
    rw [mapZ_mk, ← Submodule.Quotient.mk_zero, mk_eq_mk_iff] at hc
    obtain ⟨x, hx, e⟩ := hc
    exact funext fun _ ↦ Ideal.Quotient.eq_zero_iff_mem.2 (F.coeff_mem_Z K' hx (e.trans (by simp)))
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    suffices ∃ p : A, ∃ w ∈ T.spanZ SE SY, σ.Z w = x - (p : P) • T'.γ (S.α F.e) F.ν by
      obtain ⟨p, w, hw, e⟩ := this
      exact ⟨_, ((F.mapZ_mk p).trans ((mk_eq_mk_iff _ _).2
        ⟨-w, neg_mem hw, by rw [map_neg, e, neg_sub]⟩))⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, y, hy, rfl⟩ := hx
      choose c δ hδ h using fun j ↦ F.genE _ (hv j)
      obtain ⟨p, w, hw, hp⟩ := F.genY y hy
      exact ⟨_, F.exists_γ_eq K' hv hδ h hw hp⟩
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, w, hw, e⟩ := ha
      obtain ⟨p', w', hw', e'⟩ := hb
      refine ⟨p + p', w + w', add_mem hw hw', ?_⟩
      simp [e, e', add_smul]
      abel
    | smul d a _ ha =>
      obtain ⟨p, w, hw, e⟩ := ha
      refine ⟨d * p, (d : P) • w, Cover.smul_mem_of_mem d.2 hw, ?_⟩
      simp [e, smul_sub, Subalgebra.smul_def, mul_smul]

include K' in
/-- Two frames differ by the changes of a frame of the bundle and one of the twist. -/
theorem exists_change (F' : CokernelFrame σ SE SY SY') :
    ∃ (G : Matrix (Fin r) (Fin r) (A ⧸ σ.ideal SY SY'))
      (g h : Matrix (Fin 1) (Fin 1) (A ⧸ σ.ideal SY SY')),
      (∀ c, F'.mapX c = F.mapX (G.mulVec c)) ∧ (∀ c, F'.mapY c = F.mapY (g.mulVec c)) ∧
      (∀ c, F'.mapZ c = F.mapZ (h.mulVec c)) ∧ G.det * g.det = g.det ^ r * h.det := by
  choose c δ hδ hc using fun j ↦ F.genE _ (F'.e_mem j)
  obtain ⟨p, w, hw, hp⟩ := F.genY _ F'.ν_mem
  let C : Matrix (Fin r) (Fin r) A := Matrix.of fun i j ↦ c j i
  let mk := Ideal.Quotient.mk (σ.ideal SY SY')
  refine ⟨(p • C).map mk, Matrix.of fun _ _ ↦ mk p, Matrix.of fun _ _ ↦ mk (p * C.det),
    fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · choose q hq using fun j ↦ Ideal.Quotient.mk_surjective (v j)
    obtain rfl : (fun j ↦ mk (q j)) = v := funext hq
    rw [show ((p • C).map mk).mulVec (fun j ↦ mk (q j)) = fun i ↦ mk ((p • C).mulVec q i) from
      funext fun i ↦ (RingHom.map_mulVec mk (p • C) q i).symm, mapX_mk, mapX_mk, mk_eq_mk_iff]
    choose x hx e using fun j ↦ F.exists_β_eq (F'.e_mem j) (hδ j) (hc j) hw hp
    refine ⟨∑ j, (q j : P) • x j,
      Submodule.sum_mem _ fun j _ ↦ Cover.smul_mem_of_mem (q j).2 (hx j), ?_⟩
    simp only [map_sum, map_smul, e, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul,
      Matrix.mulVec, dotProduct, Matrix.smul_apply, C, Matrix.of_apply, smul_eq_mul,
      AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Finset.sum_smul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  · obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (v 0)
    obtain rfl : (fun _ ↦ mk q) = v := funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hq
    rw [show (Matrix.of fun _ _ : Fin 1 ↦ mk p).mulVec (fun _ ↦ mk q) = fun _ ↦ mk (p * q) from
      funext fun i ↦ by simp [Matrix.mulVec, dotProduct], mapY_mk, mapY_mk, mk_eq_mk_iff]
    refine ⟨(q : P) • w, Cover.smul_mem_of_mem q.2 hw, ?_⟩
    simp only [map_smul, hp, MulMemClass.coe_mul, smul_add, smul_smul, mul_comm (q : P) p]
    abel
  · obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (v 0)
    obtain rfl : (fun _ ↦ mk q) = v := funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hq
    rw [show (Matrix.of fun _ _ : Fin 1 ↦ mk (p * C.det)).mulVec (fun _ ↦ mk q) =
      fun _ ↦ mk (p * C.det * q) from
      funext fun i ↦ by simp [Matrix.mulVec, dotProduct], mapZ_mk, mapZ_mk, mk_eq_mk_iff]
    obtain ⟨x, hx, e⟩ := F.exists_γ_eq K' F'.e_mem hδ hc hw hp
    refine ⟨(q : P) • x, Cover.smul_mem_of_mem q.2 hx, ?_⟩
    simp only [map_smul, e, smul_sub, smul_smul, MulMemClass.coe_mul, C,
      mul_comm (q : P) (_ * _)]
  · rw [Matrix.det_fin_one, Matrix.det_fin_one, Matrix.of_apply, Matrix.of_apply,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_smul, Fintype.card_fin, map_mul,
      map_mul, map_pow]
    ring

end CokernelFrame

end DetCohomology.Weil
