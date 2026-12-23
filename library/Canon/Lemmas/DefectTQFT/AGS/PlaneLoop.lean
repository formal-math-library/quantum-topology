import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.PuncturedPlaneLoop
import Canon.Lemmas.FundamentalGroup.TurnLoop
import Canon.Lemmas.Surface.TypeCircle
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Loops once around the centre of an embedded plane

The loops of the plane less its origin are counted by the turns of their direction.  An open
embedding of the plane that fixes the origin keeps this number up to a sign common to all loops.
So in a space less a point the two classes of loops that run once around the point inside an
embedded plane centred there do not change when the plane is enlarged.

## Main definitions

* `DefectTQFT.AGS.planeWinding`: the number of turns of a loop of the plane less the origin.
* `DefectTQFT.AGS.IsLoopAbout`: a class runs once around the centre inside an embedded plane.

## Main results

* `DefectTQFT.AGS.IsLoopAbout.mono`: the plane may be enlarged.
* `DefectTQFT.AGS.IsLoopAbout.eq_or_eq_inv`: there is one class up to inversion.
* `DefectTQFT.AGS.IsLoopAbout.map`, `DefectTQFT.AGS.IsLoopAbout.basePointChange`
-/

open Set Function Metric Topology FundamentalGroup
open scoped unitInterval

noncomputable section

namespace DefectTQFT.AGS

/-- At the propositionally equal point, the map on the classes is the map on the classes. -/
theorem mapOfEq_rfl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X)
    (a : FundamentalGroup X x) : mapOfEq f (rfl : f x = f x) a = map f x a := by
  induction a using Path.Homotopic.Quotient.ind with | mk l => ?_
  exact mapOfEq_apply f rfl _

/-- The direction of a vector of the plane other than zero. -/
def planeTurn : C({v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, Circle) :=
  radialPlane.comp
    ⟨fun v => ⟨Complex.orthonormalBasisOneI.repr.symm v, fun h => v.2
        ((map_eq_zero_iff _ Complex.orthonormalBasisOneI.repr.symm.injective).1 h)⟩,
      by fun_prop⟩

/-- The point of norm `r` in the direction `z`. -/
def planeCircle (r : ℝ) (hr : 0 < r) : C(Circle, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :=
  ⟨fun z => ⟨r • Surface.circlePlane z, fun h => by
      have := congrArg norm h
      rw [norm_smul, Surface.norm_circlePlane, mul_one, norm_zero, norm_eq_zero] at this
      exact hr.ne' this⟩,
    (Surface.continuous_circlePlane.const_smul r).subtype_mk _⟩

theorem norm_smul_circlePlane_planeTurn (v : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :
    ‖(v : EuclideanSpace ℝ (Fin 2))‖ • Surface.circlePlane (planeTurn v) = v := by
  have hn : ‖(v : EuclideanSpace ℝ (Fin 2))‖ ≠ 0 := norm_ne_zero_iff.2 v.2
  set z : ℂ := Complex.orthonormalBasisOneI.repr.symm v with hz
  have hzn : ‖z‖ = ‖(v : EuclideanSpace ℝ (Fin 2))‖ := LinearIsometryEquiv.norm_map _ _
  have hv : (v : EuclideanSpace ℝ (Fin 2)) = !₂[z.re, z.im] := by
    rw [hz]
    ext k
    fin_cases k <;> simp [Complex.orthonormalBasisOneI]
  rw [Surface.circlePlane]
  show ‖(v : EuclideanSpace ℝ (Fin 2))‖ • !₂[(z / (‖z‖ : ℂ)).re, (z / (‖z‖ : ℂ)).im] = v
  rw [← hzn, Complex.div_ofReal_re, Complex.div_ofReal_im]
  rw [hv]
  ext k
  fin_cases k <;> simp <;> field_simp [hzn ▸ hn]

/-- The direction of a positive multiple of a point of the circle is the point. -/
theorem planeTurn_of_eq_smul {v : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}} {r : ℝ} (hr : 0 < r)
    {z : Circle} (h : (v : EuclideanSpace ℝ (Fin 2)) = r • Surface.circlePlane z) :
    planeTurn v = z := by
  have h1 := norm_smul_circlePlane_planeTurn v
  rw [h, norm_smul, Surface.norm_circlePlane, mul_one, Real.norm_of_nonneg hr.le] at h1
  have h2 := smul_right_injective (EuclideanSpace ℝ (Fin 2)) hr.ne' h1
  refine Circle.ext (Complex.ext ?_ ?_)
  · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h2
  · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h2

/-- The direction induces a bijection of the fundamental groups. -/
theorem bijective_map_planeTurn (u : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :
    Bijective (map planeTurn u) := by
  set r := ‖(u : EuclideanSpace ℝ (Fin 2))‖ with hr0
  have hr : 0 < r := norm_pos_iff.2 u.2
  let K := planeCircle r hr
  have hKu : K (planeTurn u) = u := Subtype.ext (norm_smul_circlePlane_planeTurn u)
  have hid : planeTurn.comp K = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => planeTurn_of_eq_smul hr rfl
  refine ⟨(injective_iff_map_eq_one (map planeTurn u)).2 fun a ha => ?_, ?_⟩
  · induction a using Path.Homotopic.Quotient.ind with | mk l => ?_
    have h0 : (l.map planeTurn.continuous).Homotopic (Path.refl _) :=
      Path.Homotopic.Quotient.eq.1 ha
    have h1 : l.Homotopic (((l.map planeTurn.continuous).map K.continuous).cast hKu.symm
        hKu.symm) := by
      refine Path.homotopic_of_segment_ne_zero _ _ fun t s hzero => ?_
      change (1 - (s : ℝ)) • ((l t : EuclideanSpace ℝ (Fin 2))) +
        (s : ℝ) • (r • Surface.circlePlane (planeTurn (l t))) = 0 at hzero
      rw [← norm_smul_circlePlane_planeTurn (l t), smul_smul, smul_smul, ← add_smul,
        smul_eq_zero] at hzero
      have hl : 0 < ‖(l t : EuclideanSpace ℝ (Fin 2))‖ := norm_pos_iff.2 (l t).2
      rcases hzero with h | h
      · rcases s.2.1.lt_or_eq with hs | hs
        · nlinarith [mul_pos hs hr, mul_nonneg (sub_nonneg.2 s.2.2) hl.le]
        · rw [← hs] at h
          simp at h
          exact hl.ne' (norm_eq_zero.2 h)
      · have := congrArg norm h
        rw [Surface.norm_circlePlane, norm_zero] at this
        exact one_ne_zero this
    refine Path.Homotopic.Quotient.eq.2 (h1.trans ?_)
    have h2 := (h0.map K).pathCast hKu.symm hKu.symm
    refine h2.trans (Path.Homotopic.Quotient.eq.1 (congrArg Path.Homotopic.Quotient.mk ?_))
    exact Path.ext (funext fun t => hKu)
  · have hs := map_surjective_of_comp_eq_id planeTurn K hid (planeTurn u)
    have key : ∀ u' : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, u' = u →
        Surjective (map planeTurn u') → Surjective (map planeTurn u) := by
      rintro u' rfl h
      exact h
    exact key _ hKu hs

/-- The number of turns of a loop of the plane less the origin. -/
def planeWinding (u : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :
    FundamentalGroup {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} u ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective _ (bijective_map_planeTurn u)).trans
    (Circle.fundamentalGroupEquiv (planeTurn u))

/-- The number of turns does not change with the base point. -/
theorem planeWinding_mulEquivOfPath {u u' : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}}
    (p : Path u u') (a : FundamentalGroup {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} u) :
    planeWinding u' (fundamentalGroupMulEquivOfPath p a) = planeWinding u a := by
  show Circle.fundamentalGroupEquiv _ (map planeTurn u' _) = _
  rw [map_fundamentalGroupMulEquivOfPath, Circle.fundamentalGroupEquiv_mulEquivOfPath]
  rfl

/-- A loop of direction `exp (θ + 2πt)` turns once. -/
theorem planeWinding_mk {u : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}} (L : Path u u) (θ : ℝ)
    (h : ∀ t : I, planeTurn (L t) = Circle.exp (θ + 2 * Real.pi * t)) :
    planeWinding u (fromPath (Path.Homotopic.Quotient.mk L)) = Multiplicative.ofAdd 1 :=
  Circle.fundamentalGroupEquiv_map_eq_ofAdd_one planeTurn L θ h

/-- An open embedding of the plane fixing the origin, on the plane less the origin. -/
def planeMap {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hφ : IsOpenEmbedding φ)
    (h0 : φ 0 = 0) :
    C({v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :=
  ⟨fun v => ⟨φ v, fun h => v.2 (hφ.injective (h.trans h0.symm))⟩,
    (hφ.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- An open embedding of the plane fixing the origin multiplies the numbers of turns by an
integer. -/
theorem exists_planeWinding_map {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsOpenEmbedding φ) (h0 : φ 0 = 0) :
    ∃ n : ℤ, ∀ u a, planeWinding (planeMap hφ h0 u) (map (planeMap hφ h0) u a) =
      planeWinding u a ^ n := by
  have : PathConnectedSpace {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0)
  let u₀ : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} := planeCircle 1 one_pos 1
  let ρ : Multiplicative ℤ →* Multiplicative ℤ :=
    (planeWinding (planeMap hφ h0 u₀)).toMonoidHom.comp
      ((map (planeMap hφ h0) u₀).comp (planeWinding u₀).symm.toMonoidHom)
  refine ⟨Multiplicative.toAdd (ρ (Multiplicative.ofAdd 1)), fun u a => ?_⟩
  let p : Path u u₀ := PathConnectedSpace.somePath u u₀
  have key : ∀ b, planeWinding (planeMap hφ h0 u₀) (map (planeMap hφ h0) u₀ b) =
      planeWinding u₀ b ^ Multiplicative.toAdd (ρ (Multiplicative.ofAdd 1)) := fun b => by
    obtain ⟨k, rfl⟩ := (planeWinding u₀).symm.surjective b
    rw [MulEquiv.apply_symm_apply]
    show ρ k = _
    conv_lhs => rw [show k = Multiplicative.ofAdd 1 ^ Multiplicative.toAdd k by
      apply Multiplicative.toAdd.injective; simp, map_zpow]
    apply Multiplicative.toAdd.injective
    simp [mul_comm]
  have h1 := key (fundamentalGroupMulEquivOfPath p a)
  rwa [map_fundamentalGroupMulEquivOfPath, planeWinding_mulEquivOfPath,
    planeWinding_mulEquivOfPath] at h1

/-- **An open embedding of the plane fixing the origin keeps the numbers of turns up to a
sign.** -/
theorem planeWinding_map_eq_or {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsOpenEmbedding φ) (h0 : φ 0 = 0) (u : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0})
    (a : FundamentalGroup {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} u) :
    planeWinding (planeMap hφ h0 u) (map (planeMap hφ h0) u a) = planeWinding u a ∨
      planeWinding (planeMap hφ h0 u) (map (planeMap hφ h0) u a) = (planeWinding u a)⁻¹ := by
  obtain ⟨n, hn⟩ := exists_planeWinding_map hφ h0
  -- the shrinking of the plane into a ball inside the image
  obtain ⟨ε, hε, hεr⟩ := Metric.isOpen_iff.1 hφ.isOpen_range 0 ⟨0, h0⟩
  let ψ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) ε
  have hψ : IsOpenEmbedding ψ := ψ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hψr : range ψ ⊆ range φ := by
    rintro _ ⟨v, rfl⟩
    refine hεr ?_
    rw [← OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 2)) hε]
    exact ψ.map_source (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ v)
  let χ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => invFun φ (ψ v)
  have hχφ : ∀ v, φ (χ v) = ψ v := fun v => invFun_eq (hψr ⟨v, rfl⟩)
  have hχ : IsOpenEmbedding χ := hφ.of_comp _ ((funext hχφ : φ ∘ χ = ψ) ▸ hψ)
  have hψ0 : ψ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hχ0 : χ 0 = 0 := hφ.injective (((hχφ 0).trans hψ0).trans h0.symm)
  obtain ⟨m, hm⟩ := exists_planeWinding_map hχ hχ0
  have hcomp : planeTurn.comp ((planeMap hφ h0).comp (planeMap hχ hχ0)) = planeTurn := by
    refine ContinuousMap.ext fun v => ?_
    have hv : 0 < ‖(v : EuclideanSpace ℝ (Fin 2))‖ := norm_pos_iff.2 v.2
    refine planeTurn_of_eq_smul (mul_pos hε (mul_pos
      (inv_pos.2 (Real.sqrt_pos.2 (by positivity :
        0 < 1 + ‖(v : EuclideanSpace ℝ (Fin 2))‖ ^ 2))) hv)) ?_
    show φ (χ v) = _
    rw [hχφ, mul_smul, mul_smul, norm_smul_circlePlane_planeTurn]
    simp [ψ, OpenPartialHomeomorph.univBall, hε,
      OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.unitBallBall]
  have hone : m * n = 1 := by
    let b := (planeWinding (planeCircle 1 one_pos 1)).symm (Multiplicative.ofAdd 1)
    have key : ∀ k : C({v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, Circle), k = planeTurn →
        Circle.fundamentalGroupEquiv _ (map k _ b) = Multiplicative.ofAdd 1 := by
      rintro k rfl
      exact (planeWinding _).apply_symm_apply _
    have h1 := key _ hcomp
    rw [map_comp_apply, map_comp_apply] at h1
    have h2 := (hn _ (map (planeMap hχ hχ0) _ b)).symm.trans h1
    rw [hm, MulEquiv.apply_symm_apply, ← zpow_mul] at h2
    simpa using congrArg Multiplicative.toAdd h2
  rw [hn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm m n ▸ hone) with h | h
  · exact Or.inl (by rw [h, zpow_one])
  · exact Or.inr (by rw [h, zpow_neg_one])

variable {M : Type*} [TopologicalSpace M] {q : M} {x y : ↥({q}ᶜ : Set M)}

/-- The class `a` runs once, in either sense, around the point `q` inside the plane `j` centred
at `q`. -/
def IsLoopAbout (j : EuclideanSpace ℝ (Fin 2) → M)
    (a : FundamentalGroup ↥({q}ᶜ : Set M) x) : Prop :=
  IsOpenEmbedding j ∧ j 0 = q ∧
    ∃ (f : C({v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, ↥({q}ᶜ : Set M)))
      (u : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) (h : f u = x)
      (b : FundamentalGroup {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} u),
      (∀ v, (f v : M) = j v) ∧
      (planeWinding u b = Multiplicative.ofAdd 1 ∨ planeWinding u b = Multiplicative.ofAdd (-1)) ∧
      a = mapOfEq f h b

/-- An embedded plane on the plane less the origin. -/
def planePunctured {j : EuclideanSpace ℝ (Fin 2) → M} (hj : IsOpenEmbedding j) (hj0 : j 0 = q) :
    C({v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, ↥({q}ᶜ : Set M)) :=
  ⟨fun v => ⟨j v, fun h => v.2 (hj.injective ((mem_singleton_iff.1 h).trans hj0.symm))⟩,
    (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A loop of the plane less the origin that turns once gives a loop about the centre. -/
theorem IsLoopAbout.of_path {j : EuclideanSpace ℝ (Fin 2) → M} (hj : IsOpenEmbedding j)
    (hj0 : j 0 = q) {u : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}} (L : Path u u)
    (hL : planeWinding u (fromPath (Path.Homotopic.Quotient.mk L)) = Multiplicative.ofAdd 1)
    (l : Path x x) (hl : ∀ t, (l t : M) = j (L t)) :
    IsLoopAbout j (fromPath (Path.Homotopic.Quotient.mk l)) := by
  have hx : planePunctured hj hj0 u = x := Subtype.ext (by
    have h := hl 0
    rw [l.source, L.source] at h
    exact h.symm)
  refine ⟨hj, hj0, planePunctured hj hj0, u, hx, fromPath (Path.Homotopic.Quotient.mk L),
    fun v => rfl, Or.inl hL, ?_⟩
  rw [mapOfEq_apply]
  refine congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p)) ?_
  ext t
  exact hl t

/-- There is a class about the centre at every other point of the plane. -/
theorem exists_isLoopAbout {j : EuclideanSpace ℝ (Fin 2) → M} (hj : IsOpenEmbedding j)
    (hj0 : j 0 = q) (hx : (x : M) ∈ range j) :
    ∃ a : FundamentalGroup ↥({q}ᶜ : Set M) x, IsLoopAbout j a := by
  obtain ⟨v, hv⟩ := hx
  let u : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} := ⟨v, fun h => x.2 (by rw [← hv, h, hj0]; rfl)⟩
  exact ⟨_, hj, hj0, planePunctured hj hj0, u, Subtype.ext hv,
    (planeWinding u).symm (Multiplicative.ofAdd 1), fun v => rfl,
    Or.inl ((planeWinding u).apply_symm_apply _), rfl⟩

/-- The plane may be enlarged. -/
theorem IsLoopAbout.mono {j j' : EuclideanSpace ℝ (Fin 2) → M}
    {a : FundamentalGroup ↥({q}ᶜ : Set M) x} (ha : IsLoopAbout j a) (hj' : IsOpenEmbedding j')
    (hj'0 : j' 0 = q) (hsub : range j ⊆ range j') : IsLoopAbout j' a := by
  obtain ⟨hj, hj0, f, u, rfl, b, hf, hb, rfl⟩ := ha
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => invFun j' (j v)
  have hφj : ∀ v, j' (φ v) = j v := fun v => invFun_eq (hsub ⟨v, rfl⟩)
  have hφ : IsOpenEmbedding φ := hj'.of_comp _ ((funext hφj : j' ∘ φ = j) ▸ hj)
  have hφ0 : φ 0 = 0 := hj'.injective (((hφj 0).trans hj0).trans hj'0.symm)
  have hfe : f = (planePunctured hj' hj'0).comp (planeMap hφ hφ0) :=
    ContinuousMap.ext fun v => Subtype.ext ((hf v).trans (hφj v).symm)
  subst hfe
  refine ⟨hj', hj'0, planePunctured hj' hj'0, planeMap hφ hφ0 u, rfl, map (planeMap hφ hφ0) u b,
    fun v => rfl, ?_,
    by rw [mapOfEq_rfl, mapOfEq_rfl]; exact map_comp_apply _ _ u b⟩
  rcases planeWinding_map_eq_or hφ hφ0 u b with h | h <;> rw [h]
  · exact hb
  · rcases hb with hb | hb <;> simp [hb]

/-- **There is one class about the centre up to inversion.** -/
theorem IsLoopAbout.eq_or_eq_inv {j : EuclideanSpace ℝ (Fin 2) → M}
    {a a' : FundamentalGroup ↥({q}ᶜ : Set M) x} (ha : IsLoopAbout j a)
    (ha' : IsLoopAbout j a') : a = a' ∨ a = a'⁻¹ := by
  obtain ⟨hj, hj0, f, u, rfl, b, hf, hb, rfl⟩ := ha
  obtain ⟨-, -, f', u', h', b', hf', hb', rfl⟩ := ha'
  obtain rfl : f' = f := ContinuousMap.ext fun v => Subtype.ext ((hf' v).trans (hf v).symm)
  obtain rfl : u = u' := Subtype.ext (hj.injective (by
    rw [← hf, ← hf]
    exact (congrArg Subtype.val h').symm))
  rcases hb with hb | hb <;> rcases hb' with hb' | hb'
  all_goals first
    | exact Or.inl (congrArg _ ((planeWinding u).injective (hb.trans hb'.symm)))
    | refine Or.inr ?_
      rw [← map_inv]
      refine congrArg _ ((planeWinding u).injective ?_)
      rw [hb, map_inv, hb']
      rfl

/-- The base point may be moved along a path inside the plane. -/
theorem IsLoopAbout.basePointChange {j : EuclideanSpace ℝ (Fin 2) → M}
    {a : FundamentalGroup ↥({q}ᶜ : Set M) x} (ha : IsLoopAbout j a) (p : Path x y)
    (hp : ∀ t, (p t : M) ∈ range j) :
    IsLoopAbout j (fundamentalGroupMulEquivOfPath p a) := by
  obtain ⟨hj, hj0, f, u, rfl, b, hf, hb, rfl⟩ := ha
  have hne : ∀ t, invFun j (p t : M) ≠ 0 := fun t h => (p t).2 (by
    rw [mem_singleton_iff, ← invFun_eq (hp t), h, hj0])
  have hinv : ContinuousOn (invFun j) (range j) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hj.isEmbedding.toHomeomorph.symm.continuous.congr fun z => ?_
    obtain ⟨v, hv⟩ := z.2
    rw [show z = hj.isEmbedding.toHomeomorph v from Subtype.ext hv.symm,
      Homeomorph.symm_apply_apply]
    exact (leftInverse_invFun hj.injective v).symm
  let L : C(I, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) := ⟨fun t => ⟨invFun j (p t : M), hne t⟩,
    (hinv.comp_continuous (continuous_subtype_val.comp p.continuous) hp).subtype_mk _⟩
  have hfL : ∀ t, f (L t) = p t := fun t => Subtype.ext ((hf _).trans (invFun_eq (hp t)))
  have hL0 : L 0 = u := Subtype.ext (by
    show invFun j (p 0 : M) = u
    rw [p.source, hf, leftInverse_invFun hj.injective (u : EuclideanSpace ℝ (Fin 2))])
  let P : Path u (L 1) := ⟨L, hL0, rfl⟩
  have hy : f (L 1) = y := (hfL 1).trans p.target
  refine ⟨hj, hj0, f, L 1, hy, fundamentalGroupMulEquivOfPath P b, hf,
    by rwa [planeWinding_mulEquivOfPath], ?_⟩
  have key : ∀ (z : ↥({q}ᶜ : Set M)) (hz : f (L 1) = z) (p' : Path (f u) z),
      (∀ t, f (L t) = p' t) → fundamentalGroupMulEquivOfPath p' (mapOfEq f rfl b) =
        mapOfEq f hz (fundamentalGroupMulEquivOfPath P b) := by
    rintro z rfl p' hp'
    rw [mapOfEq_rfl, mapOfEq_rfl, map_fundamentalGroupMulEquivOfPath]
    exact congrArg (fun r => fundamentalGroupMulEquivOfPath r _)
      (Path.ext (funext fun t => (hp' t).symm))
  exact key y hy p hfL

/-- A map of the complements carries a class about a plane to one about the image plane. -/
theorem IsLoopAbout.map {M' : Type*} [TopologicalSpace M'] {q' : M'} {x' : ↥({q'}ᶜ : Set M')}
    {j : EuclideanSpace ℝ (Fin 2) → M} {j' : EuclideanSpace ℝ (Fin 2) → M'}
    {a : FundamentalGroup ↥({q}ᶜ : Set M) x} (ha : IsLoopAbout j a)
    (hj' : IsOpenEmbedding j') (hj'0 : j' 0 = q') (h : C(↥({q}ᶜ : Set M), ↥({q'}ᶜ : Set M')))
    (hx' : h x = x') (hh : ∀ (z : ↥({q}ᶜ : Set M)) v, (z : M) = j v → (h z : M') = j' v) :
    IsLoopAbout j' (mapOfEq h hx' a) := by
  obtain ⟨hj, hj0, f, u, rfl, b, hf, hb, rfl⟩ := ha
  subst hx'
  exact ⟨hj', hj'0, h.comp f, u, rfl, b, fun v => hh _ _ (hf v), hb,
    by rw [mapOfEq_rfl, mapOfEq_rfl, mapOfEq_rfl]; exact (map_comp_apply h f u b).symm⟩

/-- The inverse of a class about a plane is one. -/
theorem IsLoopAbout.inv {j : EuclideanSpace ℝ (Fin 2) → M}
    {a : FundamentalGroup ↥({q}ᶜ : Set M) x} (ha : IsLoopAbout j a) : IsLoopAbout j a⁻¹ := by
  obtain ⟨hj, hj0, f, u, h, b, hf, hb, rfl⟩ := ha
  refine ⟨hj, hj0, f, u, h, b⁻¹, hf, ?_, (map_inv _ b).symm⟩
  rw [map_inv]
  rcases hb with hb | hb <;> simp [hb]

end DefectTQFT.AGS
