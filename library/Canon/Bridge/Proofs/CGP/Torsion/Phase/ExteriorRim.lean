/-
The rim of a spanning chain in the exterior of a tube read in space.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Balance
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorReading
import Canon.Bridge.Proofs.CGP.Torsion.Phase.TubeVectors
import Canon.Lemmas.EulerStructure.TorusFieldHomology

/-!
# The rim of a chain in the exterior

A chain in the exterior read in space whose boundary is a longitude with multiples of meridians
of radius `1 / 8` has its rim on the boundary tori.  There the fields with constant coordinates
are constant in the frames, and fields directed outside are never opposite.

## Main definitions

* `Canon.Link.IsSurgeryGluing.rimLoop`, `Canon.Link.IsSurgeryGluing.rimFrame`
* `Knot.Tube.SpaceReading.rimVec`

## Main results

* `Canon.Link.IsSurgeryGluing.degreeClass_sub_eq_rimSum`: the change of the degree on the chain.
* `Knot.Tube.SpaceReading.read_rimLoop`: constant fields on the rim.
* `Knot.Tube.SpaceReading.segment_read_ne_zero`: outward fields on the rim.
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric

namespace Canon.Link.IsSurgeryGluing

open FieldDegree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
  (i : Fin L.numComponents) (c : Fin L.numComponents → ℤ) {r : ℝ} (hr : 0 < r)
include g

/-- The loops of the rim: the longitude and the meridians. -/
def rimLoop (r : ℝ) : Option (Fin L.numComponents) → C(Circle, E3)
  | none => g.longPoint i r
  | some j => g.merPoint j r

/-- The frames on the loops of the rim. -/
def rimFrame : Option (Fin L.numComponents) → C(Circle × E3, E3)
  | none => twisted (g.longFrame i hr)
  | some j => g.merFrame j hr

theorem isFrame_rimFrame (a : Option (Fin L.numComponents)) : IsFrame (g.rimFrame i hr a) := by
  cases a with
  | none => exact isFrame_twisted (g.isFrame_longFrame i hr)
  | some j => exact g.isFrame_merFrame j hr

omit g in
/-- The multiplicities of the loops of the rim. -/
def rimCoef (c : Fin L.numComponents → ℤ) : Option (Fin L.numComponents) → ℤ
  | none => 1
  | some j => c j

theorem tubeBoundary_eq_rimSum (r : ℝ) :
    tubeBoundary g.tubes i c r = ∑ a, rimCoef c a • pushChain (g.rimLoop i r a) 1 circleCycle := by
  rw [g.tubeBoundary_eq_pushChain, Fintype.sum_option]
  simp [rimCoef, rimLoop]

theorem rimArc_eq_rimSum (ρ ρ' : E3) :
    g.rimArc i c hr ρ ρ' =
      ∑ a, rimCoef c a • arcClass (g.rimFrame i hr a) ρ ρ' circleCycle := by
  rw [Fintype.sum_option]
  simp [rimArc, rimCoef, rimFrame]

/-- **A family changes the degree on the chain by its classes on the rim.** -/
theorem degreeClass_sub_eq_rimSum {R : Set E3} {f f' : E3 → E3} (G : C(↥R × ℝ, E3))
    (hne : ∀ p, G p ≠ 0) (h0 : ∀ y : R, G (y, 0) = f y) (h1 : ∀ y : R, G (y, 1) = f' y)
    {S : singularChains E3 2} (hS : S ∈ chainsWithin R 2)
    (hSb : singularBoundary E3 1 S = tubeBoundary g.tubes i c r)
    (l : Option (Fin L.numComponents) → C(Circle, ↥R))
    (hl : ∀ a x, (l a x : E3) = g.rimLoop i r a x) :
    degreeClass (fieldPush f' 2 S) - degreeClass (fieldPush f 2 S) =
      ∑ a, rimCoef c a • cylinderClass (G.comp ((l a).prodMap (ContinuousMap.id ℝ))) circleCycle := by
  obtain ⟨S', rfl⟩ := exists_pushChain_eq hS
  have hbd : singularBoundary R 1 S' = ∑ a, rimCoef c a • pushChain (l a) 1 circleCycle := by
    refine pushChain_subtypeInclusion_injective _ ?_
    rw [pushChain_singularBoundary, hSb, g.tubeBoundary_eq_rimSum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, ← pushChain_comp]
    exact congrArg (fun m => rimCoef c a • pushChain m 1 circleCycle)
      (ContinuousMap.ext fun x => (hl a x).symm)
  have hpush : ∀ (s : ℝ) (f : E3 → E3), (∀ x : R, G (x, s) = f x) →
      fieldPush f 2 (pushChain (subtypeInclusion R) 2 S') = pushChain (timeSlice G s) 2 S' := by
    intro s f hf
    have hcont : ContinuousOn f R := continuousOn_iff_continuous_domRestrict.2
      ((timeSlice G s).continuous.congr hf)
    rw [fieldPush_eq_pushChain hcont]
    exact congrArg (fun F => pushChain F 2 S') (ContinuousMap.ext fun x => (hf x).symm)
  rw [hpush 1 _ h1, hpush 0 _ h0, degreeClass_sub_eq_cylinderClass hne S', hbd, map_sum]
  simp only [map_zsmul, cylinderClass_pushChain]

end Canon.Link.IsSurgeryGluing

namespace Knot.Tube.SpaceReading

open Canon Canon.FieldDegree Manifold3.IsChargeStructure

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  (S : T.SpaceReading)

/-- A point of a tube in space, carried to the sphere. -/
theorem spaceMap_tube (j : Fin n) (u : ℝ) (z : ℂ) :
    S.spaceMap (S.tube (S.index j) (u, z)) = T j (2 * π * u, compressDisc z) := by
  rw [spaceMap, Knot.toSphereThree_eq_stereoInv, S.stereoInv_tube, Diffeomorph.symm_apply_apply]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Link (𝓡 3) M n} {T' : Tube K} {s : Fin n → ℤ} {o : ManifoldOrientation (𝓡 3) M}
  (g : S.link.toLink.IsSurgeryGluing o S.tube (φ ∘ S.toDiffeo.symm) (S.solidTubes T' s))
  (i : Fin S.link.numComponents)

/-- The loops of the rim run on the boundary tori. -/
theorem exists_spaceMap_rimLoop (a : Option (Fin S.link.numComponents)) (x : Circle) :
    ∃ (j : Fin n) (b : ℝ) (w : ℂ), ‖w‖ = 1 ∧
      S.spaceMap (g.rimLoop i (1 / 8) a x) = T j (b, w) := by
  have key : ∀ (k : Fin S.link.numComponents) (u : ℝ) (z : ℂ), ‖z‖ = 1 / 8 →
      ∃ (j : Fin n) (b : ℝ) (w : ℂ), ‖w‖ = 1 ∧ S.spaceMap (S.tube k (u, z)) = T j (b, w) := by
    intro k u z hz
    obtain ⟨j, rfl⟩ := S.index.surjective k
    exact ⟨j, _, _, by rw [norm_compressDisc, hz, compressRadius_eighth], S.spaceMap_tube j u z⟩
  cases a with
  | none => exact key i (Complex.arg x / (2 * π)) _ (by simp)
  | some k => exact key k 0 _ (by simp [Circle.norm_coe])

/-- The rim lies in the exterior. -/
theorem rimLoop_mem (a : Option (Fin S.link.numComponents)) (x : Circle) :
    g.rimLoop i (1 / 8) a x ∈ S.spaceExterior := by
  obtain ⟨j, b, w, hw, e⟩ := S.exists_spaceMap_rimLoop g i a x
  show S.spaceMap _ ∈ T.exterior
  rw [e]
  exact apply_mem_exterior j b hw.ge

/-- The constant value on the rim of the field with the coordinates `(-γ, β w)` on the boundary
tori of the old tube. -/
def rimVec (β γ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec 0 (((1 / 8 : ℝ) : ℂ) * ⟨β * (4 / 3), -γ⟩)

/-- **A field with constant coordinates on the boundary tori is constant on the rim.** -/
theorem read_rimLoop
    (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
    {Y : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hXY : ∀ y ∈ T.exterior,
      (X (φ y) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ y (Y y)) {β γ : ℝ}
    (hY : ∀ (j : Fin n) (x : ℝ) (w : ℂ), ‖w‖ = 1 → (Y (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (x, w) (-γ, w * (β : ℂ)))
    (a : Option (Fin S.link.numComponents)) (x : Circle) :
    S.read Y (g.rimLoop i (1 / 8) a x) =
      g.rimFrame i (show (0 : ℝ) < 1 / 8 by norm_num) a (x, rimVec β γ) := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hmem : g.rimLoop i (1 / 8) a x ∈ S.spaceExterior := S.rimLoop_mem g i a x
  rw [S.read_eq_pullVector (S.isLocalDiffeomorphAt_surgery g hmem) (hXY _ hmem)]
  have key : ∀ (j : Fin n) (t : ℝ) (z : ℂ), ‖z‖ = 1 / 8 →
      Canon.Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j)) X (t, z) =
        vec 0 (z * (⟨β * (4 / 3), -γ⟩ : ℂ)) := by
    intro j t z hz
    have h := S.coordField_of_tube g hs hXY j 0 β γ (fun x w hw => by simpa using hY j x w hw) t hz
    rw [h, zero_div]
    refine congrArg (fun b => vec 0 (z * b)) ?_
    rw [solidCoeff, Complex.normSq_eq_norm_sq, hz]
    refine Complex.ext ?_ ?_
    · simp
      norm_num
    · simp
  cases a with
  | none =>
    obtain ⟨j, rfl⟩ := S.index.surjective i
    show pullVector _ X (g.longPoint (S.index j) (1 / 8) x) =
      twisted (g.longFrame (S.index j) hr) (x, rimVec β γ)
    rw [g.pullVector_longPoint (S.index j) hr X x, twisted_apply, key j 0 _ (by simp [Circle.norm_coe]), rimVec,
      rot_vec, mul_left_comm, ← mul_assoc]
  | some k =>
    obtain ⟨j, rfl⟩ := S.index.surjective k
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
    show pullVector _ X (g.merPoint (S.index j) (1 / 8) (Circle.exp θ)) =
      g.merFrame (S.index j) hr (Circle.exp θ, rimVec β γ)
    rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, g.pullVector_merPoint (S.index j) hr X,
      key j _ _ (by simp), rimVec]

/-- **Fields directed outside are never opposite on the rim.** -/
theorem segment_read_ne_zero
    {Y Y' : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hY : IsOutwardOn (range fun j => collar T j 1) A Y)
    (hY' : IsOutwardOn (range fun j => collar T j 1) A Y')
    (a : Option (Fin S.link.numComponents)) (x : Circle)
    (hA : S.spaceMap (g.rimLoop i (1 / 8) a x) ∈ A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • S.read Y (g.rimLoop i (1 / 8) a x) +
      t • S.read Y' (g.rimLoop i (1 / 8) a x) ≠ 0 := by
  obtain ⟨j, b, w, hw, e⟩ := S.exists_spaceMap_rimLoop g i a x
  let p : ℝ × ℝ × ℝ := (b, Complex.arg w, 0)
  have hp : collar T j 1 p = S.spaceMap (g.rimLoop i (1 / 8) a x) := by
    rw [e]
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h
    simp [collar, p, h]
  obtain ⟨v, hv, hv3⟩ := hY.2 _ ⟨j, rfl⟩ p rfl (show collar T j 1 p ∈ A by rw [hp]; exact hA)
  obtain ⟨v', hv', hv3'⟩ := hY'.2 _ ⟨j, rfl⟩ p rfl (show collar T j 1 p ∈ A by rw [hp]; exact hA)
  intro h
  have hd := congrArg (differential (𝓡 3) (𝓡 3) S.spaceMap (g.rimLoop i (1 / 8) a x)) h
  rw [map_add, map_smul, map_smul, map_zero, S.differential_read, S.differential_read, ← hp,
    hv, hv'] at hd
  set D := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (collar T j 1) p
  have hD : Function.Injective D := by
    show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (collar T j 1) p)
    rw [SphereTube.collar_eq_polar]
    exact T.mfderiv_comp_polarMap_injective j (by norm_num) (by simp [p])
  have h0 : (1 - t) • v + t • v' = 0 :=
    hD (((D.map_add _ _).trans (congrArg₂ (· + ·) (D.map_smul _ _) (D.map_smul _ _))).trans
      (hd.trans (map_zero D).symm))
  have h3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h0
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h3
  rcases ht.2.lt_or_eq with hlt | rfl
  · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hlt) hv3, mul_nonpos_of_nonneg_of_nonpos ht.1 hv3'.le]
  · linarith

end Knot.Tube.SpaceReading
