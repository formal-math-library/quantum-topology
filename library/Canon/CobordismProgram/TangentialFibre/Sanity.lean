import Canon.CobordismProgram.TangentialFibre
import Canon.Topology.UniversalOrientedBundle

/-!
# Tests of the fibres of the bundle of a tangential structure

* The fibre at a point is the plane of the point: its vectors are those of the plane, two
  different planes have different fibres, and the fibre has dimension `d`.
* Along the first axis the fibre is that axis: it holds the multiples of the first unit vector
  and misses the second one; along the second axis it is the other way round.
* Along the map from the unit circle to lines that sends `v` to `ℝv`, whose bundle is the Möbius
  band, the fibre at `v` consists of the multiples of `v`, so antipodal points have one fibre and
  the fibres at `(1, 0)` and at `(0, 1)` differ.
* For `d = 0` a fibre is a point; along the oriented double cover the fibre at an oriented plane
  is the plane beneath it, the fibre of the universal oriented bundle.
-/

namespace CobordismProgram.TangentialFibreSanity

open TangentialFibre

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The vectors of a fibre are the vectors of its plane. -/
theorem range_vec (x : X) :
    Set.range (vec : TangentialFibre θ x → ℕ →₀ ℝ) = ((θ x).1 : Set (ℕ →₀ ℝ)) := by
  refine Set.Subset.antisymm ?_ fun w hw => ⟨show ↥(θ x).1 from ⟨w, hw⟩, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact vec_mem v

/-- The operations of a fibre are those of `ℝ^∞`. -/
theorem vec_smul_add_smul {x : X} (a b : ℝ) (v w : TangentialFibre θ x) :
    vec (a • v + b • w) = a • vec v + b • vec w :=
  rfl

/-- A fibre has dimension `d`. -/
theorem finrank_fibre (x : X) : Module.finrank ℝ (TangentialFibre θ x) = d :=
  TangentialFibre.finrank_eq x

/-- Different planes have different fibres. -/
theorem range_vec_ne {x y : X} (h : θ x ≠ θ y) :
    Set.range (vec : TangentialFibre θ x → ℕ →₀ ℝ) ≠
      Set.range (vec : TangentialFibre θ y → ℕ →₀ ℝ) := by
  rw [range_vec, range_vec]
  exact fun e => h (Subtype.ext (SetLike.coe_injective e))

/-- For `d = 0` a fibre is a point. -/
theorem subsingleton_fibre_zero (θ : C(X, TopCat.infiniteGrassmannian 0)) (x : X) :
    Subsingleton (TangentialFibre θ x) := by
  refine ⟨fun v w => vec_injective ?_⟩
  have h : (θ x).1 = ⊥ := Submodule.rank_eq_zero.1 ((θ x).2.trans Nat.cast_zero)
  have key : ∀ u : TangentialFibre θ x, vec u = 0 := fun u =>
    (Submodule.mem_bot ℝ).1 (h ▸ vec_mem u)
  rw [key v, key w]

/-- The first axis as a map from a point to the space of lines. -/
noncomputable def axis : C(Unit, TopCat.infiniteGrassmannian 1) :=
  ContinuousMap.const _ (TopCat.infiniteGrassmannianSpan (q := 1)
    ⟨fun _ => EuclideanSpace.single 0 1, by simp⟩)

/-- The fibre of the first axis holds the first unit vector and not the second. -/
theorem exists_vec_axis :
    (∃ v : TangentialFibre axis (), vec v = Finsupp.single 0 1) ∧
      ¬ ∃ v : TangentialFibre axis (), vec v = Finsupp.single 1 1 := by
  have e : TopCat.finiteCoordinates 1 (EuclideanSpace.single (0 : Fin 1) 1) =
      Finsupp.single 0 1 := by
    ext m
    rcases m with _ | m <;> simp [TopCat.finiteCoordinates_apply]
  refine ⟨?_, fun ⟨v, hv⟩ => ?_⟩
  · have h : Finsupp.single 0 1 ∈ (axis ()).1 := Submodule.subset_span ⟨0, e⟩
    rwa [← SetLike.mem_coe, ← range_vec] at h
  · obtain ⟨u, hu⟩ := (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩) :
      (axis ()).1 ≤ LinearMap.range (TopCat.finiteCoordinates 1)) (vec_mem v)
    have e' := congrArg (fun w : ℕ →₀ ℝ => w 1) (hu.trans hv)
    simp [TopCat.finiteCoordinates_apply] at e'

/-- The second axis as a map from a point to the space of lines. -/
noncomputable def secondAxis : C(Unit, TopCat.infiniteGrassmannian 1) :=
  ContinuousMap.const _ (TopCat.infiniteGrassmannianSpan (q := 2)
    ⟨fun _ => EuclideanSpace.single 1 1, by simp⟩)

/-- The fibre of the second axis holds the second unit vector and not the first. -/
theorem exists_vec_secondAxis :
    (∃ v : TangentialFibre secondAxis (), vec v = Finsupp.single 1 1) ∧
      ¬ ∃ v : TangentialFibre secondAxis (), vec v = Finsupp.single 0 1 := by
  have e : TopCat.finiteCoordinates 2 (EuclideanSpace.single (1 : Fin 2) 1) =
      Finsupp.single 1 1 := by
    ext m
    rcases m with _ | _ | m <;> simp [TopCat.finiteCoordinates_apply]
  refine ⟨?_, fun ⟨v, hv⟩ => ?_⟩
  · have h : Finsupp.single 1 1 ∈ (secondAxis ()).1 := Submodule.subset_span ⟨0, e⟩
    rwa [← SetLike.mem_coe, ← range_vec] at h
  · have h : (secondAxis ()).1 ≤ Submodule.span ℝ {Finsupp.single (1 : ℕ) (1 : ℝ)} :=
      Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact Submodule.subset_span e)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h (vec_mem v))
    have e' := congrArg (fun w : ℕ →₀ ℝ => w 0) (hc.trans hv)
    simp at e'

/-- The line through a unit vector of the plane. -/
noncomputable def circleLine :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, TopCat.infiniteGrassmannian 1) where
  toFun v := TopCat.infiniteGrassmannianSpan (q := 2)
    ⟨fun _ => v.1, ⟨fun _ => mem_sphere_zero_iff_norm.1 v.2,
      fun i j h => absurd (Subsingleton.elim i j) h⟩⟩
  continuous_toFun := by
    have h : @Continuous {v : Fin 1 → EuclideanSpace ℝ (Fin 2) // Orthonormal ℝ v}
        (TopCat.infiniteGrassmannian 1) _ _ TopCat.infiniteGrassmannianSpan :=
      @continuous_iSup_rng _ _ _ _ _ (fun q : ℕ => TopologicalSpace.coinduced
        (TopCat.infiniteGrassmannianSpan (n := 1) (q := q)) instTopologicalSpaceSubtype) 2
        continuous_coinduced_rng
    exact h.comp ((continuous_pi fun _ => continuous_subtype_val).subtype_mk _)

/-- The Möbius band: the fibre at a point of the circle consists of the multiples of the point. -/
theorem exists_vec_circleLine (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (w : ℕ →₀ ℝ) :
    (∃ u : TangentialFibre circleLine v, vec u = w) ↔
      ∃ c : ℝ, c • TopCat.finiteCoordinates 2 v.1 = w := by
  have hspan : (circleLine v).1 = Submodule.span ℝ {TopCat.finiteCoordinates 2 v.1} :=
    show Submodule.span ℝ (Set.range fun _ : Fin 1 => TopCat.finiteCoordinates 2 v.1) = _ by
      rw [Set.range_const]
  change w ∈ Set.range (vec : TangentialFibre circleLine v → ℕ →₀ ℝ) ↔ _
  rw [range_vec, SetLike.mem_coe, hspan, Submodule.mem_span_singleton]

/-- Antipodal points of the circle have one fibre. -/
theorem range_vec_circleLine_neg (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Set.range (vec : TangentialFibre circleLine ⟨-v.1, by simp⟩ → ℕ →₀ ℝ) =
      Set.range (vec : TangentialFibre circleLine v → ℕ →₀ ℝ) := by
  ext w
  simp only [Set.mem_range, exists_vec_circleLine]
  constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨-c, by simp⟩

/-- The fibre at `(0, 1)` misses the first unit vector, which spans the fibre at `(1, 0)`. -/
theorem not_exists_vec_circleLine_single :
    ¬ ∃ u : TangentialFibre circleLine ⟨EuclideanSpace.single 1 1, by simp⟩,
      vec u = Finsupp.single 0 1 := by
  rw [exists_vec_circleLine]
  rintro ⟨c, hc⟩
  have e := congrArg (fun w : ℕ →₀ ℝ => w 0) hc
  simp [TopCat.finiteCoordinates_apply] at e

/-- Along the oriented double cover the fibre at an oriented plane is the plane beneath it. -/
theorem range_vec_orientedGrassmannianCover (d : ℕ)
    (ℓ : TopCat.infiniteOrientedGrassmannian d) :
    Set.range (vec : TangentialFibre (TopCat.orientedGrassmannianCover d).hom ℓ → ℕ →₀ ℝ) =
      (ℓ.1.1 : Set (ℕ →₀ ℝ)) :=
  range_vec _ ℓ

end CobordismProgram.TangentialFibreSanity
