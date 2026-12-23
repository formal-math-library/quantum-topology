import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmannOrthogonal
import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann.Sanity

/-!
# Tests for the Madsen–Tillmann spectrum `MTO(m)`

The `k`-th space of `MTO(m)` is the Thom space over the Grassmannian `Gr_m(ℝ^k)` of the
complement of the tautological bundle. The tests describe

* its points: the base point and the classes `[A, v]` of an orthonormal frame `A` of `m` vectors
  of `ℝ^k` and a vector `v` of length at most one orthogonal to the frame; the vectors of length
  one give the base point, and otherwise `[A, v] = [B, w]` exactly when `v = w` and the frames
  differ by an element of `O(m)`, which happens exactly when they span the same plane; every
  `m`-plane `W` of `ℝ^k` with a vector of `W^⊥` of length at most one gives exactly one point, so
  that the space is the Thom space over the set of all `m`-planes; the fibre over a plane of
  `ℝ^{m+n}` is the unit disc of a space of dimension `n`;
* the levels: below `m` the space is a point, because `ℝ^k` has no `m`-planes, and the `m`-th
  space is the sphere `S⁰`, the Thom space of the bundle of rank zero over the one-point
  Grassmannian `Gr_m(ℝ^m)`; from level `m` on there are points other than the base point;
* the structure maps: `(t, [A, v]) ↦ [(A; 0), (√(1 - s²) v, s)]` with `s = 2 t - 1`, which
  embed the reduced suspension of each space in the next one;
* the case `m = 0`: the spectrum `MTO(0)`, the Thom spectrum over a point, is the sphere
  spectrum, so that its homotopy groups are the stable homotopy groups of spheres and its group
  `π_0` is not trivial.
-/

namespace StiefelThom

open Matrix CategoryTheory
open scoped unitInterval

section Frames

variable {ι : Type} {m : ℕ}

/-- Two orthonormal frames that span the same plane differ by an orthogonal matrix. -/
theorem exists_orthogonal_of_range_eq [Fintype ι] {A B : Matrix ι (Fin m) ℝ} (hA : Aᵀ * A = 1)
    (hB : Bᵀ * B = 1)
    (h : LinearMap.range (Matrix.mulVecLin A) = LinearMap.range (Matrix.mulVecLin B)) :
    ∃ g : orthogonalGroup (Fin m) ℝ, B = A * (g⁻¹ : orthogonalGroup (Fin m) ℝ).1 := by
  have hAB : A * (Aᵀ * B) = B := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    have hw : B *ᵥ w ∈ LinearMap.range (Matrix.mulVecLin A) := h ▸ ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := hw
    rw [Matrix.mulVecLin_apply] at hu
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← hu, Matrix.mulVec_mulVec u Aᵀ A, hA, Matrix.one_mulVec]
  have hR : (Aᵀ * B)ᵀ * (Aᵀ * B) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hAB, hB]
  let R : orthogonalGroup (Fin m) ℝ := ⟨Aᵀ * B, (mem_orthogonalGroup_iff' (Fin m) ℝ).2 hR⟩
  exact ⟨R⁻¹, by rw [inv_inv]; exact hAB.symm⟩

/-- Frames that differ by an orthogonal matrix span the same plane. -/
theorem range_mul_orthogonal (A : Matrix ι (Fin m) ℝ) (g : orthogonalGroup (Fin m) ℝ) :
    LinearMap.range (Matrix.mulVecLin (A * (g : Matrix (Fin m) (Fin m) ℝ))) =
      LinearMap.range (Matrix.mulVecLin A) := by
  rw [Matrix.mulVecLin_mul]
  refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun w => ?_)
  refine ⟨((g⁻¹ : orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) *ᵥ w, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel,
    Submonoid.coe_one, Matrix.one_mulVec]

/-- A frame of `m` vectors exists only in a space of dimension at least `m`. -/
theorem le_card_of_frame [Fintype ι] {A : Matrix ι (Fin m) ℝ} (hA : Aᵀ * A = 1) :
    m ≤ Fintype.card ι := by
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    intro u u' h
    have h' := congrArg (fun w => Aᵀ *ᵥ w) h
    simpa [Matrix.mulVec_mulVec, hA] using h'
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at h

/-- A frame of `m` vectors of a space of dimension `m` is an orthogonal matrix. -/
theorem mul_transpose_of_card_eq [Fintype ι] [DecidableEq ι] {A : Matrix ι (Fin m) ℝ}
    (hA : Aᵀ * A = 1) (hc : Fintype.card ι = m) : A * Aᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (A := Aᵀ) (B := A)
    (Fintype.equivOfCardEq ((Fintype.card_fin m).trans hc.symm))).1 hA

/-- A frame of `m` vectors of a space of dimension `m` has no complement. -/
theorem eq_zero_of_frame_of_card_eq [Fintype ι] {A : Matrix ι (Fin m) ℝ} (hA : Aᵀ * A = 1)
    (hc : Fintype.card ι = m) {v : ι → ℝ} (hv : Aᵀ *ᵥ v = 0) : v = 0 := by
  classical
  rw [← Matrix.one_mulVec v, ← mul_transpose_of_card_eq hA hc, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_zero]

/-- A frame of `m` vectors of a space of dimension `m` spans the whole space. -/
theorem range_eq_top_of_card_eq [Fintype ι] {A : Matrix ι (Fin m) ℝ} (hA : Aᵀ * A = 1)
    (hc : Fintype.card ι = m) : LinearMap.range (Matrix.mulVecLin A) = ⊤ := by
  classical
  refine LinearMap.range_eq_top.2 fun w => ⟨Aᵀ *ᵥ w, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, mul_transpose_of_card_eq hA hc,
    Matrix.one_mulVec]

/-- Every subspace of dimension `m` of `ℝ^ι` is the plane of an orthonormal frame of `m`
vectors. -/
theorem exists_frame_of_finrank [Fintype ι] (W : Submodule ℝ (ι → ℝ))
    (hW : Module.finrank ℝ W = m) :
    ∃ A : Matrix ι (Fin m) ℝ, Aᵀ * A = 1 ∧ LinearMap.range (Matrix.mulVecLin A) = W := by
  classical
  let e : EuclideanSpace ℝ ι ≃ₗ[ℝ] (ι → ℝ) := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  let W' : Submodule ℝ (EuclideanSpace ℝ ι) := W.comap e.toLinearMap
  have hW'map : W'.map e.toLinearMap = W := Submodule.map_comap_eq_of_surjective e.surjective W
  have hW' : Module.finrank ℝ W' = m := by
    rw [← hW, ← hW'map]
    exact (LinearEquiv.finrank_map_eq e W').symm
  let b : OrthonormalBasis (Fin m) ℝ W' := (stdOrthonormalBasis ℝ W').reindex (finCongr hW')
  refine ⟨Matrix.of fun i j => e (b j : EuclideanSpace ℝ ι) i, ?_, ?_⟩
  · ext j j'
    have h := orthonormal_iff_ite.1 b.orthonormal j j'
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    simp [dotProduct, e, mul_comm]
  · have hspan : Submodule.span ℝ (Set.range fun j => (b j : EuclideanSpace ℝ ι)) = W' := by
      have h1 := b.toBasis.span_eq
      have h2 := congrArg (Submodule.map W'.subtype) h1
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h2
      exact h2
    have hmap := congrArg (Submodule.map e.toLinearMap) hspan
    rw [Submodule.map_span, ← Set.range_comp, hW'map] at hmap
    rw [Matrix.range_mulVecLin, ← hmap]
    rfl

/-- The complement of the plane of a frame of `m` vectors of `ℝ^ι` has dimension
`|ι| - m`. -/
theorem finrank_ker_transpose_add [Fintype ι] {A : Matrix ι (Fin m) ℝ} (hA : Aᵀ * A = 1) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin Aᵀ)) + m = Fintype.card ι := by
  have hsurj : LinearMap.range (Matrix.mulVecLin Aᵀ) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun w => ⟨A *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Aᵀ)
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h
  omega

end Frames

section Points

variable (m k : ℕ)

/-- Every point of the `k`-th space of `MTO(m)` is the base point or the class `[A, v]` of a
frame `A` of `m` vectors of `ℝ^k` and a vector `v` of length at most one orthogonal to it. -/
theorem madsenTillmannOrthogonal_eq_base_or_eq_mk
    (z : (SequentialSpectrum.madsenTillmannOrthogonal m).space k) :
    z = (SequentialSpectrum.madsenTillmannOrthogonal m).base k ∨
      ∃ x : Disc Unit true k 0 m, z = Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) x :=
  space_eq_base_or_eq_mk _ z

/-- The class `[A, v]` is the base point of the `k`-th space of `MTO(m)` exactly when `v` has
length one: the unit sphere bundle is collapsed. -/
theorem madsenTillmannOrthogonal_mk_eq_base_iff (x : Disc Unit true k 0 m) :
    Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) x =
        (SequentialSpectrum.madsenTillmannOrthogonal m).base k ↔
      x.1.2.2 ⬝ᵥ x.1.2.2 = 1 :=
  space_mk_eq_base_iff _ x

/-- Two classes `[A, v]` and `[B, w]` are the same point of the `k`-th space of `MTO(m)` exactly
when both vectors have length one, or `v = w` and `B = A g⁻¹` for an element `g` of `O(m)`: the
space is the orbit space `O(ℝ^m, ℝ^k) / O(m)`. -/
theorem madsenTillmannOrthogonal_mk_eq_mk_iff (x y : Disc Unit true k 0 m) :
    (Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) x :
        (SequentialSpectrum.madsenTillmannOrthogonal m).space k) =
        Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) y ↔
      (x.1.2.2 ⬝ᵥ x.1.2.2 = 1 ∧ y.1.2.2 ⬝ᵥ y.1.2.2 = 1) ∨
        ((∃ g : orthogonalGroup (Fin m) ℝ,
          y.1.2.1 = x.1.2.1 * (g⁻¹ : orthogonalGroup (Fin m) ℝ).1) ∧ y.1.2.2 = x.1.2.2) := by
  refine (space_mk_eq_mk_iff (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) x y).trans
    (or_congr_right ?_)
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g, congrArg (fun p => p.2.1) (disc_smul_val _ g x)⟩,
      congrArg (fun p => p.2.2) (disc_smul_val _ g x)⟩
  · rintro ⟨⟨g, hg⟩, hv⟩
    refine ⟨g, Subtype.ext ?_⟩
    rw [disc_smul_val]
    exact Prod.ext rfl (Prod.ext hg.symm hv.symm)

/-- Two classes `[A, v]` and `[B, w]` away from the base point are the same point of the `k`-th
space of `MTO(m)` exactly when `v = w` and the frames `A` and `B` span the same plane: the
orbits of `O(m)` on the frames are the `m`-planes of `ℝ^k`, the points of the Grassmannian
`Gr_m(ℝ^k)`. -/
theorem madsenTillmannOrthogonal_mk_eq_mk_iff_range (x y : Disc Unit true k 0 m) :
    (Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) x :
        (SequentialSpectrum.madsenTillmannOrthogonal m).space k) =
        Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) y ↔
      (x.1.2.2 ⬝ᵥ x.1.2.2 = 1 ∧ y.1.2.2 ⬝ᵥ y.1.2.2 = 1) ∨
        (LinearMap.range (Matrix.mulVecLin x.1.2.1) = LinearMap.range (Matrix.mulVecLin y.1.2.1) ∧
          x.1.2.2 = y.1.2.2) := by
  rw [madsenTillmannOrthogonal_mk_eq_mk_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨⟨g, hg⟩, hv⟩
    exact ⟨by rw [hg, range_mul_orthogonal], hv.symm⟩
  · rintro ⟨hr, hv⟩
    exact ⟨exists_orthogonal_of_range_eq x.2.1 y.2.1 hr, hv.symm⟩

/-- The `k`-th space of `MTO(m)` is the Thom space over the Grassmannian of all `m`-planes of
`ℝ^k`: every subspace `W` of dimension `m` of `ℝ^k` and every vector `v` of length at most one
orthogonal to `W` give exactly one point `[A, v]`, with `A` a frame that spans `W`. -/
theorem existsUnique_madsenTillmannOrthogonal_plane (W : Submodule ℝ (Fin k ⊕ Fin 0 → ℝ))
    (hW : Module.finrank ℝ W = m) (v : Fin k ⊕ Fin 0 → ℝ) (hv : ∀ w ∈ W, w ⬝ᵥ v = 0)
    (h1 : v ⬝ᵥ v ≤ 1) :
    ∃! z : (SequentialSpectrum.madsenTillmannOrthogonal m).space k,
      ∃ x : Disc Unit true k 0 m, z = Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) x ∧
        LinearMap.range (Matrix.mulVecLin x.1.2.1) = W ∧ x.1.2.2 = v := by
  obtain ⟨A, hA, hAW⟩ := exists_frame_of_finrank W hW
  have hAv : Aᵀ *ᵥ v = 0 := by
    funext j
    have hj : A *ᵥ Pi.single j 1 ∈ W := hAW ▸ ⟨Pi.single j 1, rfl⟩
    have h := hv _ hj
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h
    simpa using h
  refine ⟨Space.mk _ ⟨((), A, v), hA, fun _ => hAv, h1⟩, ⟨_, rfl, hAW, rfl⟩, ?_⟩
  rintro z ⟨x, rfl, hxW, hxv⟩
  exact (madsenTillmannOrthogonal_mk_eq_mk_iff_range m k x _).2 (Or.inr ⟨hxW.trans hAW.symm, hxv⟩)

/-- The Thom space minus its base point lies over the Grassmannian: every point of the `k`-th
space of `MTO(m)` other than the base point has a plane of dimension `m` in `ℝ^k`, the plane
spanned by the frame, and the vector of the point is orthogonal to it. -/
theorem exists_madsenTillmannOrthogonal_plane :
    ∃ W : {z : (SequentialSpectrum.madsenTillmannOrthogonal m).space k //
        z ≠ (SequentialSpectrum.madsenTillmannOrthogonal m).base k} →
          Submodule ℝ (Fin k ⊕ Fin 0 → ℝ),
      (∀ z, Module.finrank ℝ (W z) = m) ∧
        ∀ (x : Disc Unit true k 0 m)
          (hx : Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) x ≠ Space.base _),
          W ⟨Space.mk _ x, hx⟩ = LinearMap.range (Matrix.mulVecLin x.1.2.1) ∧
            ∀ w ∈ W ⟨Space.mk _ x, hx⟩, w ⬝ᵥ x.1.2.2 = 0 := by
  have hex : ∀ z : {z : (SequentialSpectrum.madsenTillmannOrthogonal m).space k //
      z ≠ (SequentialSpectrum.madsenTillmannOrthogonal m).base k},
      ∃ x : Disc Unit true k 0 m,
        z.1 = Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) x := fun z =>
    (madsenTillmannOrthogonal_eq_base_or_eq_mk m k z.1).resolve_left z.2
  have hW : ∀ (x : Disc Unit true k 0 m)
      (hx : Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) x ≠ Space.base _),
      LinearMap.range (Matrix.mulVecLin (Classical.choose (hex ⟨_, hx⟩)).1.2.1) =
        LinearMap.range (Matrix.mulVecLin x.1.2.1) := by
    intro x hx
    have h := (madsenTillmannOrthogonal_mk_eq_mk_iff_range m k x _).1
      (Classical.choose_spec (hex ⟨_, hx⟩))
    rcases h with ⟨h1, -⟩ | ⟨h2, -⟩
    · exact absurd (Space.mk_eq_base h1) hx
    · exact h2.symm
  have hrank : ∀ x : Disc Unit true k 0 m,
      Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin x.1.2.1)) = m := by
    intro x
    have hinj : Function.Injective (Matrix.mulVecLin x.1.2.1) := by
      intro u u' h
      have h' := congrArg (fun w => x.1.2.1ᵀ *ᵥ w) h
      simpa [Matrix.mulVec_mulVec, show x.1.2.1ᵀ * x.1.2.1 = 1 from x.2.1] using h'
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  refine ⟨fun z => LinearMap.range (Matrix.mulVecLin (Classical.choose (hex z)).1.2.1),
    fun z => hrank _, fun x hx => ⟨hW x hx, fun w hw => ?_⟩⟩
  obtain ⟨u, rfl⟩ := (SetLike.ext_iff.1 (hW x hx) w).1 hw
  rw [Matrix.mulVecLin_apply, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, show x.1.2.1ᵀ *ᵥ x.1.2.2 = 0 from x.2.2.1 rfl, zero_dotProduct]

/-- The bundle over `Gr_m(ℝ^{m+n})` has rank `n`: the complement of the plane of a frame `A` of
`m` vectors of `ℝ^{m+n}` has dimension `n`, and each of its vectors `v` of length at most one
gives the point `[A, v]` of the `(m + n)`-th space of `MTO(m)`. -/
theorem madsenTillmannOrthogonal_fibre (n : ℕ) (x : Disc Unit true (m + n) 0 m) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin x.1.2.1ᵀ)) = n ∧
      ∀ v ∈ LinearMap.ker (Matrix.mulVecLin x.1.2.1ᵀ), v ⬝ᵥ v ≤ 1 →
        ∃ (z : (SequentialSpectrum.madsenTillmannOrthogonal m).space (m + n))
          (y : Disc Unit true (m + n) 0 m),
          z = Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) y ∧ y.1.2.1 = x.1.2.1 ∧
            y.1.2.2 = v := by
  constructor
  · have h := finrank_ker_transpose_add (show x.1.2.1ᵀ * x.1.2.1 = 1 from x.2.1)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    omega
  · intro v hv h1
    exact ⟨_, ⟨((), x.1.2.1, v), x.2.1, fun _ => hv, h1⟩, rfl, rfl, rfl⟩

end Points

section Levels

variable (m : ℕ)

/-- Below the level `m` the spaces of `MTO(m)` are points: `ℝ^k` has no `m`-planes for
`k < m`, and the Thom space over the empty Grassmannian is a point. -/
theorem subsingleton_madsenTillmannOrthogonal_space {k : ℕ} (h : k < m) :
    Subsingleton ((SequentialSpectrum.madsenTillmannOrthogonal m).space k) := by
  have key : ∀ z : (SequentialSpectrum.madsenTillmannOrthogonal m).space k,
      z = (SequentialSpectrum.madsenTillmannOrthogonal m).base k := by
    intro z
    rcases madsenTillmannOrthogonal_eq_base_or_eq_mk m k z with rfl | ⟨x, rfl⟩
    · rfl
    · have hle := le_card_of_frame (show x.1.2.1ᵀ * x.1.2.1 = 1 from x.2.1)
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
      omega
  exact ⟨fun z z' => (key z).trans (key z').symm⟩

/-- The frame of the first `m` coordinate vectors of `ℝ^{m+n}`. -/
def levelFrame (n : ℕ) : Matrix (Fin (m + n) ⊕ Fin 0) (Fin m) ℝ :=
  Matrix.of fun i j => if i = Sum.inl (Fin.castAdd n j) then 1 else 0

theorem transpose_levelFrame_mul_levelFrame (n : ℕ) :
    (levelFrame m n)ᵀ * levelFrame m n = 1 := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, levelFrame, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply]
  by_cases hj : j = j'
  · rw [if_pos hj, if_pos (by rw [hj])]
  · rw [if_neg hj, if_neg fun e => hj (Fin.castAdd_injective m n (Sum.inl.inj e))]

/-- From the level `m` on the spaces of `MTO(m)` have points other than the base point: the
zero vector over the plane of the first `m` coordinates of `ℝ^{m+n}`. -/
theorem exists_madsenTillmannOrthogonal_ne_base (n : ℕ) :
    ∃ z : (SequentialSpectrum.madsenTillmannOrthogonal m).space (m + n),
      z ≠ (SequentialSpectrum.madsenTillmannOrthogonal m).base (m + n) := by
  refine ⟨Space.mk _ ⟨((), levelFrame m n, 0), transpose_levelFrame_mul_levelFrame m n,
    fun _ => Matrix.mulVec_zero _, by simp⟩, fun h => ?_⟩
  have h0 := (madsenTillmannOrthogonal_mk_eq_base_iff m (m + n) _).1 h
  simp at h0

/-- The `m`-th space of `MTO(m)` has only one point other than the base point: the Grassmannian
`Gr_m(ℝ^m)` is a point and the bundle over it has rank zero. -/
theorem madsenTillmannOrthogonal_eq_of_ne_base
    (z z' : (SequentialSpectrum.madsenTillmannOrthogonal m).space m)
    (hz : z ≠ (SequentialSpectrum.madsenTillmannOrthogonal m).base m)
    (hz' : z' ≠ (SequentialSpectrum.madsenTillmannOrthogonal m).base m) : z = z' := by
  have hc : Fintype.card (Fin m ⊕ Fin 0) = m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_zero]
  rcases madsenTillmannOrthogonal_eq_base_or_eq_mk m m z with rfl | ⟨x, rfl⟩
  · exact absurd rfl hz
  rcases madsenTillmannOrthogonal_eq_base_or_eq_mk m m z' with rfl | ⟨y, rfl⟩
  · exact absurd rfl hz'
  refine (madsenTillmannOrthogonal_mk_eq_mk_iff_range m m x y).2 (Or.inr ⟨?_, ?_⟩)
  · rw [range_eq_top_of_card_eq x.2.1 hc, range_eq_top_of_card_eq y.2.1 hc]
  · rw [eq_zero_of_frame_of_card_eq x.2.1 hc (x.2.2.1 rfl),
      eq_zero_of_frame_of_card_eq y.2.1 hc (y.2.2.1 rfl)]

/-- The base point of the `m`-th space of `MTO(m)` is an isolated point. -/
theorem isOpen_singleton_base_madsenTillmannOrthogonal :
    IsOpen ({(SequentialSpectrum.madsenTillmannOrthogonal m).base m} :
      Set ((SequentialSpectrum.madsenTillmannOrthogonal m).space m)) := by
  have hc : Fintype.card (Fin m ⊕ Fin 0) = m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_zero]
  refine (isOpen_space_iff (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) _).2 ?_
  have e : Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) ⁻¹'
      ({Space.base _} : Set (Space (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) Unit true 0 m)) =
        ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h1 := (space_mk_eq_base_iff _ x).1 hx
    rw [eq_zero_of_frame_of_card_eq x.2.1 hc (x.2.2.1 rfl)] at h1
    simp at h1
  change IsOpen (Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) ⁻¹'
    ({Space.base _} : Set (Space (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) Unit true 0 m)))
  rw [e]
  exact isOpen_empty

/-- The `m`-th space of `MTO(m)` is the sphere `S⁰`: a discrete space of two points. -/
theorem nonempty_homeomorph_madsenTillmannOrthogonal_bool :
    Nonempty ((SequentialSpectrum.madsenTillmannOrthogonal m).space m ≃ₜ Bool) := by
  classical
  obtain ⟨z₀, hz₀⟩ : ∃ z : (SequentialSpectrum.madsenTillmannOrthogonal m).space m,
      z ≠ (SequentialSpectrum.madsenTillmannOrthogonal m).base m :=
    exists_madsenTillmannOrthogonal_ne_base m 0
  let f : (SequentialSpectrum.madsenTillmannOrthogonal m).space m → Bool := fun z =>
    decide (z = (SequentialSpectrum.madsenTillmannOrthogonal m).base m)
  have hf : Continuous f := by
    refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
    · have e : f ⁻¹' {true} = {(SequentialSpectrum.madsenTillmannOrthogonal m).base m} := by
        ext z
        simp [f]
      rw [e]
      exact isClosed_singleton_base (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) true 0 m
    · have e : f ⁻¹' {true} = {(SequentialSpectrum.madsenTillmannOrthogonal m).base m} := by
        ext z
        simp [f]
      rw [e]
      exact isOpen_singleton_base_madsenTillmannOrthogonal m
  let g : Bool → (SequentialSpectrum.madsenTillmannOrthogonal m).space m := fun b =>
    if b then (SequentialSpectrum.madsenTillmannOrthogonal m).base m else z₀
  refine ⟨⟨⟨f, g, fun z => ?_, fun b => ?_⟩, hf, continuous_of_discreteTopology⟩⟩
  · by_cases hz : z = (SequentialSpectrum.madsenTillmannOrthogonal m).base m
    · simp [f, g, hz]
    · have : f z = false := by simp [f, hz]
      rw [this]
      exact madsenTillmannOrthogonal_eq_of_ne_base m _ _ hz₀ hz
  · cases b
    · simp [f, g, hz₀]
    · simp [f, g]

end Levels

section StructureMaps

variable (m k : ℕ)

/-- The structure maps of `MTO(m)` are `(t, [A, v]) ↦ [(A; 0), (√(1 - s²) v, s)]` with
`s = 2 t - 1`: the plane stays in `ℝ^k ⊂ ℝ^{k+1}` and the new coordinate is the suspension
coordinate, along the trivial line added to the complement. -/
theorem madsenTillmannOrthogonal_structMap_mk (t : I) (x : Disc Unit true k 0 m) :
    ∃ y : Disc Unit true (k + 1) 0 m,
      y.1.2.1 = snocRow x.1.2.1 ∧
        y.1.2.2 =
          snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) ∧
        (SequentialSpectrum.madsenTillmannOrthogonal m).structMap k
            (t, Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) x) =
          Space.mk (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) y :=
  ⟨Disc.raise t x, rfl, rfl, rfl⟩

/-- A structure map of `MTO(m)` takes a point to the base point exactly at the two ends of the
suspension coordinate and on the base point. -/
theorem madsenTillmannOrthogonal_structMap_eq_base_iff (t : I)
    (z : (SequentialSpectrum.madsenTillmannOrthogonal m).space k) :
    (SequentialSpectrum.madsenTillmannOrthogonal m).structMap k (t, z) =
        (SequentialSpectrum.madsenTillmannOrthogonal m).base (k + 1) ↔
      t = 0 ∨ t = 1 ∨ z = (SequentialSpectrum.madsenTillmannOrthogonal m).base k :=
  structFun_eq_base_iff _ t z

/-- A structure map of `MTO(m)` is injective away from the base point: it embeds the reduced
suspension of the `k`-th space in the `(k + 1)`-st space, as the Thom space of the restriction
of the complement bundle to `Gr_m(ℝ^k)`, the sum of the complement bundle in `ℝ^k` and a trivial
line. -/
theorem eq_of_madsenTillmannOrthogonal_structMap_eq {t t' : I}
    {z z' : (SequentialSpectrum.madsenTillmannOrthogonal m).space k}
    (h : (SequentialSpectrum.madsenTillmannOrthogonal m).structMap k (t, z) =
      (SequentialSpectrum.madsenTillmannOrthogonal m).structMap k (t', z'))
    (hb : (SequentialSpectrum.madsenTillmannOrthogonal m).structMap k (t, z) ≠
      (SequentialSpectrum.madsenTillmannOrthogonal m).base (k + 1)) : t = t' ∧ z = z' :=
  eq_of_structFun_eq _ h hb

end StructureMaps

section Sphere

/-- The spectrum `MTO(0)`, the Thom spectrum over the one-point Grassmannian `Gr_0(ℝ^∞)`, is
the sphere spectrum: the two are isomorphic in the homotopy category of spectra. -/
theorem nonempty_iso_madsenTillmannOrthogonal_zero :
    Nonempty (SequentialSpectrum.toHomotopyCategory.obj
      (SequentialSpectrum.madsenTillmannOrthogonal 0) ≅
        SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{0}) :=
  ⟨(pointFundamentalLoops (MonoidHom.id (orthogonalGroup (Fin 0) ℝ))).iso
    SequentialSpectrum.sphereFundamentalLoops⟩

/-- The homotopy groups of `MTO(0)` are the stable homotopy groups of spheres. -/
theorem nonempty_mulEquiv_homotopyGroup_madsenTillmannOrthogonal_zero (k : ℤ) :
    Nonempty ((SequentialSpectrum.madsenTillmannOrthogonal 0).homotopyGroup k ≃*
      SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup k) :=
  nonempty_iso_madsenTillmannOrthogonal_zero.map fun e =>
    SequentialSpectrum.homotopyGroupMulEquivOfIso e k

/-- The group `π_0` of `MTO(0)` is not trivial. -/
theorem nontrivial_homotopyGroup_zero_madsenTillmannOrthogonal_zero :
    Nontrivial ((SequentialSpectrum.madsenTillmannOrthogonal 0).homotopyGroup 0) :=
  ⟨⟨(pointFundamentalLoops (MonoidHom.id (orthogonalGroup (Fin 0) ℝ))).unit, 1,
    (pointFundamentalLoops (MonoidHom.id (orthogonalGroup (Fin 0) ℝ))).unit_ne_one⟩⟩

end Sphere

end StiefelThom
