import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann
import Canon.Lemmas.MilnorJoin.Principal
import Canon.Lemmas.SymmetryType.ExtendedGroup
import Canon.Lemmas.StableHomotopy.FundamentalLoopsIso
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrp
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# Tests for Madsen–Tillmann spectra

The spaces of the spectra of this module are Thom spaces: orbit spaces of disc bundles over
`P × V_m(ℝ^{q+n})` with the vectors of length one collapsed to the base point. The tests describe

* their points, the zeroth space (an orbit space of frames with an isolated base point, because a
  square frame has no complement), the rank `q` of the bundle `Q_q`, the maps to the Grassmannian
  and to `P / Γ`, and the structure maps (embeddings of the reduced suspension);
* the spectrum `Σⁿ MTH`: the group `H` acts freely, and the frames are twisted by `ρ` (for a
  homomorphism onto `O(1)` the space `X_0` is path connected);
* the two projections of the fibre product `X_q`: the continuous map onto `BH = EH / H`, whose
  fibres are Stiefel manifolds, and the plane of a point, with the vector in its complement;
  for `n = 0` the zeroth space is `BH` with a base point added (for `H = {±1}` the points are the
  pairs `{e, -e}` of points of `E{±1}`);
* the equivariant spectrum `Σⁿ MTH^β`: the reflection `-1` acts through the second factor of
  `EΓ × {±1}`, which is the action of the elements of sign `-1` of the extension; it has no
  fixed point but the base points, and the underlying spectrum is the Thom spectrum over the
  orbits of `ker ε`; when the sign is trivial the two sheets are not identified;
* the underlying spectrum of `Σⁿ MTH^β`: it is isomorphic to the Thom spectrum `Σⁿ MTH` of the
  kernel `H` of the sign formed with `EΓ`, and the spectrum `Σⁿ MTH` of this module, formed with
  `EH`, maps to it by `[e, A, v] ↦ [(e, 1), A, v]`, injectively on every space; the same holds
  for the spectrum formed with the universal bundle of another group `Γ'`
  (`GSpectrum.madsenTillmannSuspensionIn`), which is isomorphic to the spectrum `Σⁿ MTK` itself
  when the extension of `K` has a retraction, as the product extension `{±1} × K` has (its
  reflection is then the identity); the group `O(n)` with `A ↦ (det A, A)`, the extension of
  `SO(n)` whose reflection is the action of a reflection of `ℝⁿ` on the frames;
* the stabilisation maps, which add the new coordinate vector to the frames and identify the
  fibres of the bundles `Q_q`, and the maps of Freed–Hopkins (7.6) for a stabilisation of a
  symmetry type; the underlying maps of the equivariant stabilisation maps are the stabilisation
  maps of the Thom spectra of the kernels of the signs, under the inclusions of the sheets
  `EΓ' × {1}`, which are isomorphisms of spectra (for the product extensions `{±1} × K_n` these
  are the stabilisation maps `Σⁿ MTK_n → Σⁿ⁺¹ MTK_{n+1}` themselves);
* the case `n = 0`: the Thom spectrum over a point is a sphere spectrum, presented by the cubes
  modulo their boundaries, and it is a retract of `Σ⁰ MTH`, whose group `π_0` is therefore not
  trivial; for a trivial group `H` the spectrum `Σ⁰ MTH` is isomorphic to the sphere spectrum in
  the homotopy category, so that the homotopy groups of `MTO_0` are the stable homotopy groups
  of spheres (`π_0 MTO_0` is the group of integers in Freed–Hopkins, Remark 7.5).
-/

namespace StiefelThom

open Matrix CategoryTheory
open scoped unitInterval

section Points

variable {Γ : Type} [Group Γ] {n m : ℕ} {P : Type} {c : Bool} {q : ℕ}
  (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P]

/-- Every point of the Thom space is the base point or the class of a point of the disc
bundle. -/
theorem space_eq_base_or_eq_mk (z : Space ρ P c n q) :
    z = Space.base ρ ∨ ∃ x : Disc P c q n m, z = Space.mk ρ x := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact Or.inr ⟨x, rfl⟩
    · exact Or.inl rfl

/-- The class of a point of the disc bundle is the base point of the Thom space exactly when its
vector has length one. -/
theorem space_mk_eq_base_iff (x : Disc P c q n m) :
    Space.mk ρ x = Space.base ρ ↔ x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := by
  constructor
  · intro h
    rcases Quotient.exact h with e | ⟨γ, e⟩
    · exact e.1
    · cases e
  · exact Space.mk_eq_base

/-- Two points of the disc bundle have the same class in the Thom space exactly when both their
vectors have length one or they lie in one orbit of the group. -/
theorem space_mk_eq_mk_iff (x y : Disc P c q n m) :
    Space.mk ρ x = Space.mk ρ y ↔
      (x.1.2.2 ⬝ᵥ x.1.2.2 = 1 ∧ y.1.2.2 ⬝ᵥ y.1.2.2 = 1) ∨ ∃ γ : Γ, Disc.smul ρ γ x = y := by
  constructor
  · intro h
    rcases Quotient.exact h with e | ⟨γ, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨γ, Sum.inl.inj e⟩
  · rintro (⟨hx, hy⟩ | ⟨γ, rfl⟩)
    · rw [Space.mk_eq_base hx, Space.mk_eq_base hy]
    · exact (Space.mk_smul γ x).symm

/-- The group acts on the frames through the inverse of the representation and does not move the
vectors: `γ • (p, A, v) = (γ • p, A ρ(γ)⁻¹, v)`. -/
theorem disc_smul_val (γ : Γ) (x : Disc P c q n m) :
    (Disc.smul ρ γ x).1 =
      (γ • x.1.1, x.1.2.1 * ((ρ γ)⁻¹ : orthogonalGroup (Fin m) ℝ).1, x.1.2.2) := by
  rw [← map_inv]
  rfl

/-- A subset of the Thom space is open exactly when its inverse image in the disc bundle is
open. -/
theorem isOpen_space_iff [TopologicalSpace P] (s : Set (Space ρ P c n q)) :
    IsOpen s ↔ IsOpen (Space.mk ρ ⁻¹' s) := by
  have h : IsOpen s ↔ IsOpen (Quotient.mk (setoid ρ P c n q) ⁻¹' s) := Iff.rfl
  rw [h, isOpen_sum_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, isOpen_discrete _⟩⟩

/-- The class of a point of the disc bundle depends continuously on the point. -/
theorem continuous_space_mk [TopologicalSpace P] :
    Continuous (Space.mk ρ : Disc P c q n m → Space ρ P c n q) :=
  continuous_quotient_mk'.comp continuous_inl

end Points

section LevelZero

variable {Γ : Type} [Group Γ] {n : ℕ} {P : Type} (ρ : Γ →* orthogonalGroup (Fin n) ℝ)
  [MulAction Γ P]

/-- At the level `q = 0` a frame of `n` vectors of `ℝⁿ` is a basis, so that its complement is
zero: the vector of a point of the disc bundle of `Q_0` vanishes. -/
theorem disc_vec_eq_zero (x : Disc P true 0 n n) : x.1.2.2 = 0 := by
  have h1 : x.1.2.1ᵀ * x.1.2.1 = 1 := x.2.1
  have h2 : x.1.2.1 * x.1.2.1ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.emptySum (Fin 0) (Fin n)).symm).1 h1
  have h3 : x.1.2.1ᵀ *ᵥ x.1.2.2 = 0 := x.2.2.1 rfl
  calc x.1.2.2 = (x.1.2.1 * x.1.2.1ᵀ) *ᵥ x.1.2.2 := by rw [h2, Matrix.one_mulVec]
    _ = x.1.2.1 *ᵥ (x.1.2.1ᵀ *ᵥ x.1.2.2) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h3, Matrix.mulVec_zero]

/-- No point of the disc bundle of `Q_0` is collapsed: the zeroth space of `Σⁿ MTH` is the orbit
space `X_0` of frames with a base point added. -/
theorem space_mk_ne_base_zero (x : Disc P true 0 n n) : Space.mk ρ x ≠ Space.base ρ := by
  rw [Ne, space_mk_eq_base_iff, disc_vec_eq_zero]
  simp

/-- Two points of the disc bundle of `Q_0` have the same class in the zeroth space exactly when
they lie in one orbit. -/
theorem space_mk_eq_mk_zero_iff (x y : Disc P true 0 n n) :
    Space.mk ρ x = Space.mk ρ y ↔ ∃ γ : Γ, Disc.smul ρ γ x = y := by
  rw [space_mk_eq_mk_iff]
  refine ⟨?_, Or.inr⟩
  rintro (⟨hx, -⟩ | h)
  · rw [disc_vec_eq_zero] at hx
    simp at hx
  · exact h

/-- The base point of the zeroth space is an isolated point. -/
theorem isOpen_singleton_base_zero [TopologicalSpace P] :
    IsOpen ({Space.base ρ} : Set (Space ρ P true n 0)) := by
  rw [isOpen_space_iff]
  have e : Space.mk ρ ⁻¹' ({Space.base ρ} : Set (Space ρ P true n 0)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => space_mk_ne_base_zero ρ x hx
  rw [e]
  exact isOpen_empty

end LevelZero

section StructureMaps

variable {Γ : Type} [Group Γ] {n m : ℕ} {P : Type} {c : Bool} {q : ℕ}
  (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P]

/-- The frame of a raised point is the old frame in the old coordinates. -/
theorem raise_frame (t : I) (x : Disc P c q n m) : (Disc.raise t x).1.2.1 = snocRow x.1.2.1 :=
  rfl

/-- The new coordinate of the vector of a raised point is the height `2 t - 1`. -/
theorem raise_vec_last (t : I) (x : Disc P c q n m) :
    (Disc.raise t x).1.2.2 (Sum.inl (Fin.last q)) = 2 * (t : ℝ) - 1 :=
  snoc_inl_last (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1)

/-- The old coordinates of the vector of a raised point are those of the old vector, scaled by
`√(1 - s²)` for the height `s = 2 t - 1`. -/
theorem raise_vec_map (t : I) (x : Disc P c q n m) (i : Fin q ⊕ Fin n) :
    (Disc.raise t x).1.2.2 (Sum.map Fin.castSucc id i) =
      √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i :=
  snoc_map (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) i

/-- In the middle of the suspension coordinate the structure map is the inclusion of the disc
bundle over `X_q` in the disc bundle over `X_{q+1}`: `(p, A, v) ↦ (p, A, (v, 0))`. -/
theorem raise_half_vec (x : Disc P c q n m) :
    (Disc.raise ⟨1 / 2, by norm_num, by norm_num⟩ x).1.2.2 = snoc x.1.2.2 0 := by
  change snoc (fun i => √(1 - (2 * (1 / 2 : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (1 / 2 : ℝ) - 1) = _
  norm_num

/-- The vector of a raised point has length one exactly at the two ends of the suspension
coordinate and over the vectors of length one. -/
theorem raise_dotProduct_eq_one_iff (t : I) (x : Disc P c q n m) :
    (Disc.raise t x).1.2.2 ⬝ᵥ (Disc.raise t x).1.2.2 = 1 ↔
      t = 0 ∨ t = 1 ∨ x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := by
  rw [Disc.raise_dotProduct]
  constructor
  · intro h
    have h0 : (1 - (2 * (t : ℝ) - 1) ^ 2) * (x.1.2.2 ⬝ᵥ x.1.2.2 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h' | h'
    · have h1 : (t : ℝ) * ((t : ℝ) - 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h1 with h'' | h''
      · exact Or.inl (Subtype.ext h'')
      · exact Or.inr (Or.inl (Subtype.ext (sub_eq_zero.1 h'')))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | h)
    · norm_num
    · norm_num
    · rw [h]
      ring

/-- The structure map takes a point to the base point exactly at the two ends of the suspension
coordinate and on the base point. -/
theorem structFun_eq_base_iff (t : I) (z : Space ρ P c n q) :
    Space.structFun ρ (t, z) = Space.base ρ ↔ t = 0 ∨ t = 1 ∨ z = Space.base ρ := by
  rcases space_eq_base_or_eq_mk ρ z with rfl | ⟨x, rfl⟩
  · simp [Space.structFun_base]
  · rw [Space.structFun_mk, space_mk_eq_base_iff, space_mk_eq_base_iff,
      raise_dotProduct_eq_one_iff]

/-- Away from the base point the structure map is injective: it embeds the reduced suspension of
the Thom space over `X_q` in the Thom space over `X_{q+1}`. -/
theorem eq_of_structFun_eq {t t' : I} {z z' : Space ρ P c n q}
    (h : Space.structFun ρ (t, z) = Space.structFun ρ (t', z'))
    (hb : Space.structFun ρ (t, z) ≠ Space.base ρ) : t = t' ∧ z = z' := by
  have hb' : Space.structFun ρ (t', z') ≠ Space.base ρ := h ▸ hb
  rw [Ne, structFun_eq_base_iff] at hb hb'
  push Not at hb hb'
  rcases space_eq_base_or_eq_mk ρ z with rfl | ⟨x, rfl⟩
  · exact absurd rfl hb.2.2
  rcases space_eq_base_or_eq_mk ρ z' with rfl | ⟨y, rfl⟩
  · exact absurd rfl hb'.2.2
  rw [Space.structFun_mk, Space.structFun_mk, space_mk_eq_mk_iff] at h
  rcases h with ⟨h1, -⟩ | ⟨γ, hγ⟩
  · rw [raise_dotProduct_eq_one_iff] at h1
    have hx := hb.2.2
    rw [Ne, space_mk_eq_base_iff] at hx
    rcases h1 with h1 | h1 | h1
    exacts [absurd h1 hb.1, absurd h1 hb.2.1, absurd h1 hx]
  · have hv : (Disc.raise t x).1.2.2 = (Disc.raise t' y).1.2.2 := congrArg (fun d => d.1.2.2) hγ
    have hA : snocRow x.1.2.1 * ((ρ γ⁻¹ : orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
        snocRow y.1.2.1 := congrArg (fun d => d.1.2.1) hγ
    have hp : γ • x.1.1 = y.1.1 := congrArg (fun d => d.1.1) hγ
    have hs : 2 * (t : ℝ) - 1 = 2 * (t' : ℝ) - 1 := by
      have := congrFun hv (Sum.inl (Fin.last q))
      rwa [raise_vec_last, raise_vec_last] at this
    have ht : t = t' := Subtype.ext (by linarith)
    subst ht
    have hpos : 0 < 1 - (2 * (t : ℝ) - 1) ^ 2 := by
      have h0 : (t : ℝ) ≠ 0 := fun h0 => hb.1 (Subtype.ext h0)
      have h1 : (t : ℝ) ≠ 1 := fun h1 => hb.2.1 (Subtype.ext h1)
      have h2 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
      have h3 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 h1
      nlinarith
    have hvec : x.1.2.2 = y.1.2.2 := by
      funext i
      have := congrFun hv (Sum.map Fin.castSucc id i)
      rw [raise_vec_map, raise_vec_map] at this
      exact mul_left_cancel₀ (Real.sqrt_pos.2 hpos).ne' this
    have hframe : x.1.2.1 * ((ρ γ⁻¹ : orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
        y.1.2.1 := by
      rw [snocRow_mul] at hA
      ext i k
      have := congrFun (congrFun hA (Sum.map Fin.castSucc id i)) k
      rwa [snocRow_map, snocRow_map] at this
    refine ⟨rfl, ?_⟩
    rw [← Space.mk_smul γ x]
    exact congrArg (Space.mk ρ) (Subtype.ext (Prod.ext hp (Prod.ext hframe hvec)))

end StructureMaps

section Bundle

variable {Γ : Type} [Group Γ] {n : ℕ} {P : Type} {q : ℕ}

/-- The vector of a point of the disc bundle of `Q_q` lies in the complement `W^⊥` of the plane
spanned by the frame, the kernel of the transpose of the frame. -/
theorem vec_mem_ker_transpose {m : ℕ} (x : Disc P true q n m) :
    x.1.2.2 ∈ LinearMap.ker (Matrix.mulVecLin x.1.2.1ᵀ) :=
  x.2.2.1 rfl

/-- The bundle `Q_q` has rank `q`: the complement of the plane spanned by a frame of `n` vectors
of `ℝ^{q+n}` has dimension `q`. -/
theorem finrank_ker_transpose (x : Disc P true q n n) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin x.1.2.1ᵀ)) = q := by
  have h1 : x.1.2.1ᵀ * x.1.2.1 = 1 := x.2.1
  have hsurj : LinearMap.range (Matrix.mulVecLin x.1.2.1ᵀ) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun w => ⟨x.1.2.1 *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin x.1.2.1ᵀ)
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  omega

variable (ρ : Γ →* orthogonalGroup (Fin n) ℝ) [MulAction Γ P]

/-- The plane spanned by the frame is the same for all points of the disc bundle in one class
of the Thom space, away from the base point: the Thom space minus its base point maps to the
Grassmannian `Gr_n(ℝ^{q+n})`. -/
theorem range_eq_of_mk_eq {x y : Disc P true q n n} (h : Space.mk ρ x = Space.mk ρ y)
    (hx : Space.mk ρ x ≠ Space.base ρ) :
    LinearMap.range (Matrix.mulVecLin x.1.2.1) = LinearMap.range (Matrix.mulVecLin y.1.2.1) := by
  rw [space_mk_eq_mk_iff] at h
  rcases h with ⟨h1, -⟩ | ⟨γ, rfl⟩
  · exact absurd (Space.mk_eq_base h1) hx
  · rw [disc_smul_val, Matrix.mulVecLin_mul]
    refine (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun w => ?_)).symm
    refine ⟨((ρ γ : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
      Submonoid.coe_one, Matrix.one_mulVec]

/-- The orbit of the point of `P` is the same for all points of the disc bundle in one class of
the Thom space, away from the base point: the Thom space minus its base point maps to the orbit
space `P / Γ`. -/
theorem orbit_eq_of_mk_eq {x y : Disc P true q n n} (h : Space.mk ρ x = Space.mk ρ y)
    (hx : Space.mk ρ x ≠ Space.base ρ) :
    MulAction.orbit Γ x.1.1 = MulAction.orbit Γ y.1.1 := by
  rw [space_mk_eq_mk_iff] at h
  rcases h with ⟨h1, -⟩ | ⟨γ, rfl⟩
  · exact absurd (Space.mk_eq_base h1) hx
  · exact (MulAction.orbit_smul γ x.1.1).symm

end Bundle

section MadsenTillmann

variable {H : Type} [Group H] [TopologicalSpace H] {n : ℕ} (ρ : H →ₜ* orthogonalGroup (Fin n) ℝ)

/-- Every point of the `q`-th space of `Σⁿ MTH` is the base point or the class `[e, A, v]` of a
point `e` of `EH`, a frame `A` of `n` vectors of `ℝ^{q+n}` and a vector `v` of length at most one
in the complement of the plane of the frame. -/
theorem madsenTillmannSuspension_eq_base_or_eq_mk (q : ℕ)
    (z : (SequentialSpectrum.madsenTillmannSuspension ρ).space q) :
    z = (SequentialSpectrum.madsenTillmannSuspension ρ).base q ∨
      ∃ x : Disc (MilnorJoin H) true q n n,
        z = Space.mk (ρ : H →* orthogonalGroup (Fin n) ℝ) x :=
  space_eq_base_or_eq_mk _ z

/-- The base point of the zeroth space of `Σⁿ MTH` is isolated: the bundle `Q_0` has rank zero,
and its Thom space is `X_0` with a base point added. -/
theorem isOpen_singleton_base_madsenTillmannSuspension :
    IsOpen ({(SequentialSpectrum.madsenTillmannSuspension ρ).base 0} :
      Set ((SequentialSpectrum.madsenTillmannSuspension ρ).space 0)) :=
  isOpen_singleton_base_zero (ρ : H →* orthogonalGroup (Fin n) ℝ)

/-- The points of the zeroth space of `Σⁿ MTH` other than the base point are the points of
`X_0 = (EH × O(n)) / H`: the classes `[e, A]` and `[e', A']` agree exactly when `e' = h e` and
`A' = A ρ(h)⁻¹` for some `h` in `H`. -/
theorem madsenTillmannSuspension_mk_eq_mk_zero_iff (x y : Disc (MilnorJoin H) true 0 n n) :
    (Space.mk (ρ : H →* orthogonalGroup (Fin n) ℝ) x :
        (SequentialSpectrum.madsenTillmannSuspension ρ).space 0) =
      Space.mk (ρ : H →* orthogonalGroup (Fin n) ℝ) y ↔
      ∃ h : H, h • x.1.1 = y.1.1 ∧
        x.1.2.1 * ((ρ h)⁻¹ : orthogonalGroup (Fin n) ℝ).1 = y.1.2.1 := by
  rw [space_mk_eq_mk_zero_iff]
  refine exists_congr fun h => ⟨fun e => ?_, fun e => ?_⟩
  · have e' := congrArg Subtype.val e
    rw [disc_smul_val] at e'
    exact ⟨congrArg Prod.fst e', congrArg (fun d => d.2.1) e'⟩
  · refine Subtype.ext ?_
    rw [disc_smul_val]
    refine Prod.ext e.1 (Prod.ext e.2 ?_)
    change x.1.2.2 = y.1.2.2
    rw [disc_vec_eq_zero x, disc_vec_eq_zero y]

/-- The group `H` acts freely on the disc bundle over `EH × V_n(ℝ^{q+n})`, so that the fibres
of `X_q → BH` are the Stiefel manifolds `V_n(ℝ^{q+n})`, the fibres of the pullback of the
Grassmannian along `BH → BO(n)` formed on frames. -/
theorem eq_one_of_disc_smul_eq {q : ℕ} {c : Bool} {h : H} {x : Disc (MilnorJoin H) c q n n}
    (e : Disc.smul (ρ : H →* orthogonalGroup (Fin n) ℝ) h x = x) : h = 1 :=
  MilnorJoin.eq_one_of_smul_eq (congrArg (fun d => d.1.1) e)

/-- A structure map of `Σⁿ MTH` takes a point to the base point exactly at the two ends of the
suspension coordinate and on the base point. -/
theorem madsenTillmannSuspension_structMap_eq_base_iff (q : ℕ) (t : I)
    (z : (SequentialSpectrum.madsenTillmannSuspension ρ).space q) :
    (SequentialSpectrum.madsenTillmannSuspension ρ).structMap q (t, z) =
        (SequentialSpectrum.madsenTillmannSuspension ρ).base (q + 1) ↔
      t = 0 ∨ t = 1 ∨ z = (SequentialSpectrum.madsenTillmannSuspension ρ).base q :=
  structFun_eq_base_iff _ t z

/-- A structure map of `Σⁿ MTH` is injective away from the base point: it embeds the reduced
suspension of `Thom(X_q; Q_q)` in `Thom(X_{q+1}; Q_{q+1})`, as the Thom space of the restriction
`Q_q ⊕ ℝ` of `Q_{q+1}` to `X_q`. -/
theorem eq_of_madsenTillmannSuspension_structMap_eq {q : ℕ} {t t' : I}
    {z z' : (SequentialSpectrum.madsenTillmannSuspension ρ).space q}
    (h : (SequentialSpectrum.madsenTillmannSuspension ρ).structMap q (t, z) =
      (SequentialSpectrum.madsenTillmannSuspension ρ).structMap q (t', z'))
    (hb : (SequentialSpectrum.madsenTillmannSuspension ρ).structMap q (t, z) ≠
      (SequentialSpectrum.madsenTillmannSuspension ρ).base (q + 1)) : t = t' ∧ z = z' :=
  eq_of_structFun_eq _ h hb

/-- A frame of one vector of `ℝ¹` is `1` or `-1`: its entry has square one. -/
theorem frame_one_entry (A : Matrix (Fin 0 ⊕ Fin 1) (Fin 1) ℝ) (h : Aᵀ * A = 1) :
    A (Sum.inr 0) 0 * A (Sum.inr 0) 0 = 1 := by
  have h00 := congrFun (congrFun h 0) 0
  simpa [Matrix.mul_apply] using h00

/-- A matrix with one row and one column is determined by its entry. -/
theorem frame_one_ext {A B : Matrix (Fin 0 ⊕ Fin 1) (Fin 1) ℝ}
    (h : A (Sum.inr 0) 0 = B (Sum.inr 0) 0) : A = B := by
  ext i j
  rcases i with i | i
  · exact i.elim0
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact h

/-- An element of `O(1)` other than the identity is `-1`. -/
theorem orthogonal_one_entry {R : orthogonalGroup (Fin 1) ℝ} (hR : R ≠ 1) :
    (R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 := by
  have h1 : (R : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (R : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
    (mem_orthogonalGroup_iff' (Fin 1) ℝ).1 R.2
  have h00 := congrFun (congrFun h1 0) 0
  have hsq : (R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    simpa [Matrix.mul_apply] using h00
  have hne : (R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ≠ 1 := by
    intro h
    refine hR (Subtype.ext ?_)
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]
    simp
  have h0 : ((R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 - 1) * ((R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 + 1) =
      0 := by linarith
  rcases mul_eq_zero.1 h0 with h' | h'
  · exact absurd (sub_eq_zero.1 h') hne
  · linarith

/-- The bundle `V` is twisted by `ρ`: when `ρ : H → O(1)` is not trivial, the space
`X_0 = (EH × O(1)) / H`, the zeroth space of `Σ¹ MTH` without its base point, is path connected,
because `H` exchanges the two frames of `ℝ¹`. (If `H` did not act on the frames, this space
would be `BH × O(1)`, with two components.) -/
theorem madsenTillmannSuspension_joined_zero_one (ρ₁ : H →ₜ* orthogonalGroup (Fin 1) ℝ) {h₀ : H}
    (hh₀ : ρ₁ h₀ ≠ 1) (z z' : (SequentialSpectrum.madsenTillmannSuspension ρ₁).space 0)
    (hz : z ≠ (SequentialSpectrum.madsenTillmannSuspension ρ₁).base 0)
    (hz' : z' ≠ (SequentialSpectrum.madsenTillmannSuspension ρ₁).base 0) : Joined z z' := by
  rcases space_eq_base_or_eq_mk (ρ₁ : H →* orthogonalGroup (Fin 1) ℝ) z with rfl | ⟨x, rfl⟩
  · exact absurd rfl hz
  rcases space_eq_base_or_eq_mk (ρ₁ : H →* orthogonalGroup (Fin 1) ℝ) z' with rfl | ⟨x', rfl⟩
  · exact absurd rfl hz'
  have key : ∃ x'' : Disc (MilnorJoin H) true 0 1 1,
      Space.mk (ρ₁ : H →* orthogonalGroup (Fin 1) ℝ) x'' =
        Space.mk (ρ₁ : H →* orthogonalGroup (Fin 1) ℝ) x' ∧ x''.1.2.1 = x.1.2.1 := by
    by_cases hA : x'.1.2.1 = x.1.2.1
    · exact ⟨x', rfl, hA⟩
    · refine ⟨Disc.smul (ρ₁ : H →* orthogonalGroup (Fin 1) ℝ) h₀ x', Space.mk_smul h₀ x', ?_⟩
      have hR : ρ₁ h₀⁻¹ ≠ 1 := by
        rw [map_inv]
        exact inv_ne_one.2 hh₀
      have hr := orthogonal_one_entry hR
      have ha := frame_one_entry x.1.2.1 x.2.1
      have ha' := frame_one_entry x'.1.2.1 x'.2.1
      have hne : x'.1.2.1 (Sum.inr 0) 0 ≠ x.1.2.1 (Sum.inr 0) 0 := fun h => hA (frame_one_ext h)
      refine frame_one_ext ?_
      change (x'.1.2.1 * (ρ₁ h₀⁻¹ : Matrix (Fin 1) (Fin 1) ℝ)) (Sum.inr 0) 0 =
        x.1.2.1 (Sum.inr 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_one, hr]
      have h0 : (x'.1.2.1 (Sum.inr 0) 0 - x.1.2.1 (Sum.inr 0) 0) *
          (x'.1.2.1 (Sum.inr 0) 0 + x.1.2.1 (Sum.inr 0) 0) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h' | h'
      · exact absurd (sub_eq_zero.1 h') hne
      · linarith
  obtain ⟨x'', hx'', hA⟩ := key
  rw [← hx'']
  have hc : Continuous fun e : MilnorJoin H =>
      (⟨(e, x.1.2), x.2⟩ : Disc (MilnorJoin H) true 0 1 1) :=
    Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
  have hx2 : (⟨(x''.1.1, x.1.2), x.2⟩ : Disc (MilnorJoin H) true 0 1 1) = x'' :=
    Subtype.ext (Prod.ext rfl (Prod.ext hA.symm
      ((disc_vec_eq_zero x).trans (disc_vec_eq_zero x'').symm)))
  obtain ⟨p⟩ := PathConnectedSpace.joined x.1.1 x''.1.1
  exact ⟨(p.map ((continuous_space_mk (ρ₁ : H →* orthogonalGroup (Fin 1) ℝ)).comp hc)).cast rfl
    (congrArg (Space.mk (ρ₁ : H →* orthogonalGroup (Fin 1) ℝ)) hx2.symm)⟩

end MadsenTillmann

section ClassifyingSpace

/-- The standard frame of `n` vectors of `ℝ^{q+n}`: the last `n` coordinate vectors. -/
def stdFrame (q n : ℕ) : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => if i = Sum.inr k then 1 else 0

theorem transpose_stdFrame_mul_stdFrame (q n : ℕ) : (stdFrame q n)ᵀ * stdFrame q n = 1 := by
  ext k l
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [stdFrame, Matrix.transpose_apply, Matrix.one_apply, eq_comm]

/-- The point `(p, A₀, 0)` of the zero section of the disc bundle over the standard frame. -/
def stdDisc {P : Type} (p : P) (c : Bool) (q n : ℕ) : Disc P c q n n :=
  ⟨(p, stdFrame q n, 0), transpose_stdFrame_mul_stdFrame q n,
    fun _ => Matrix.mulVec_zero _, by simp⟩

/-- The base point of the Thom space is a closed point. -/
theorem isClosed_singleton_base {Γ : Type} [Group Γ] {m : ℕ} {P : Type} [TopologicalSpace P]
    [MulAction Γ P] (ρ : Γ →* orthogonalGroup (Fin m) ℝ) (c : Bool) (n q : ℕ) :
    IsClosed ({Space.base ρ} : Set (Space ρ P c n q)) := by
  rw [← isOpen_compl_iff, isOpen_space_iff]
  have e : Space.mk ρ ⁻¹' ({Space.base ρ}ᶜ : Set (Space ρ P c n q)) =
      {x : Disc P c q n m | x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1} := by
    ext x
    exact not_congr (space_mk_eq_base_iff ρ x)
  rw [e]
  have hc : Continuous fun x : Disc P c q n m => x.1.2.2 ⬝ᵥ x.1.2.2 := by
    have hv : Continuous fun x : Disc P c q n m => x.1.2.2 :=
      continuous_subtype_val.snd.snd
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hv).mul ((continuous_apply i).comp hv)
  exact isOpen_ne_fun hc continuous_const

variable {H : Type} [Group H] [TopologicalSpace H] {n : ℕ} (ρ : H →ₜ* orthogonalGroup (Fin n) ℝ)

/-- The projection `X_q → BH` of the fibre product: the complement of the base point of
`Thom(X_q; Q_q)`, the total space of the bundle `Q_q`, maps continuously onto `BH = EH / H` by
`[e, A, v] ↦ [e]`. -/
theorem exists_continuous_madsenTillmannSuspension_proj (q : ℕ) :
    ∃ π : {z : (SequentialSpectrum.madsenTillmannSuspension ρ).space q //
        z ≠ (SequentialSpectrum.madsenTillmannSuspension ρ).base q} → MilnorJoin.Base H,
      Continuous π ∧ Function.Surjective π ∧
        ∀ (x : Disc (MilnorJoin H) true q n n)
          (hx : Space.mk (ρ : H →* orthogonalGroup (Fin n) ℝ) x ≠ Space.base _),
          π ⟨Space.mk _ x, hx⟩ = MilnorJoin.proj H x.1.1 := by
  classical
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : H →* orthogonalGroup (Fin n) ℝ,
      ρ' = (ρ : H →* orthogonalGroup (Fin n) ℝ) := ⟨_, rfl⟩
  let g : Disc (MilnorJoin H) true q n n ⊕ Unit → Option (MilnorJoin.Base H) :=
    Sum.elim (fun x => if x.1.2.2 ⬝ᵥ x.1.2.2 = 1 then none else some (MilnorJoin.proj H x.1.1))
      fun _ => none
  have hg : ∀ a b, Rel ρ' a b → g a = g b := by
    rintro a b (⟨ha, hb⟩ | ⟨γ, rfl⟩)
    · rcases a with x | u <;> rcases b with y | u'
      · exact (if_pos ha).trans (if_pos hb).symm
      · exact if_pos ha
      · exact (if_pos hb).symm
      · rfl
    · rcases a with x | u
      · have h1 : MilnorJoin.proj H (γ • x.1.1) = MilnorJoin.proj H x.1.1 :=
          MilnorJoin.proj_eq_proj_iff.2 ⟨γ, rfl⟩
        change (if x.1.2.2 ⬝ᵥ x.1.2.2 = 1 then none else some (MilnorJoin.proj H x.1.1)) =
          if x.1.2.2 ⬝ᵥ x.1.2.2 = 1 then none else some (MilnorJoin.proj H (γ • x.1.1))
        rw [h1]
      · rfl
  let G : Space ρ' (MilnorJoin H) true n q → Option (MilnorJoin.Base H) :=
    Quotient.lift g hg
  have hG : ∀ x : Disc (MilnorJoin H) true q n n, Space.mk ρ' x ≠ Space.base ρ' →
      G (Space.mk ρ' x) = some (MilnorJoin.proj H x.1.1) := fun x hx =>
    if_neg fun h => hx (Space.mk_eq_base h)
  subst hρ'
  let π : {z : (SequentialSpectrum.madsenTillmannSuspension ρ).space q //
      z ≠ (SequentialSpectrum.madsenTillmannSuspension ρ).base q} → MilnorJoin.Base H :=
    fun z => (G z.1).getD (MilnorJoin.proj H (MilnorJoin.vertex 1))
  have hπ : ∀ (x : Disc (MilnorJoin H) true q n n)
      (hx : Space.mk (ρ : H →* orthogonalGroup (Fin n) ℝ) x ≠ Space.base _),
      π ⟨Space.mk _ x, hx⟩ = MilnorJoin.proj H x.1.1 := fun x hx => by
    change (G (Space.mk _ x)).getD _ = _
    rw [hG x hx]
    rfl
  refine ⟨π, ?_, ?_, hπ⟩
  · have hs : IsOpen {z : (SequentialSpectrum.madsenTillmannSuspension ρ).space q |
        z ≠ (SequentialSpectrum.madsenTillmannSuspension ρ).base q} :=
      (isClosed_singleton_base (ρ : H →* orthogonalGroup (Fin n) ℝ) true n q).isOpen_compl
    have hq := (isQuotientMap_quotient_mk' (s := setoid (ρ : H →* orthogonalGroup (Fin n) ℝ)
      (MilnorJoin H) true n q)).restrictPreimage_isOpen hs
    refine hq.continuous_iff.2 ?_
    have hc : Continuous (Sum.elim (fun x : Disc (MilnorJoin H) true q n n =>
        MilnorJoin.proj H x.1.1) fun _ : Unit => MilnorJoin.proj H (MilnorJoin.vertex 1)) :=
      (MilnorJoin.continuous_proj.comp continuous_subtype_val.fst).sumElim
        continuous_const
    refine (hc.comp continuous_subtype_val).congr ?_
    rintro ⟨x | u, ha⟩
    · exact (hπ x ha).symm
    · exact absurd rfl ha
  · intro b
    obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
    have hx : Space.mk (ρ : H →* orthogonalGroup (Fin n) ℝ) (stdDisc e true q n) ≠
        Space.base _ := by
      rw [Ne, space_mk_eq_base_iff]
      simp [stdDisc]
    exact ⟨⟨_, hx⟩, hπ _ hx⟩

/-- The group `H` acts freely on `EH`: over a fixed point `e` of `EH` the classes `[e, A, v]` of
different pairs `(A, v)` are different, so that the fibres of `X_q → BH` are the Stiefel
manifolds `V_n(ℝ^{q+n})`, as for the pullback of the Grassmannian along `BH → BO(n)` formed on
frames. -/
theorem madsenTillmannSuspension_mk_eq_mk_iff_of_fst_eq {q : ℕ}
    {x y : Disc (MilnorJoin H) true q n n} (hxy : x.1.1 = y.1.1)
    (hx : Space.mk (ρ : H →* orthogonalGroup (Fin n) ℝ) x ≠
      (SequentialSpectrum.madsenTillmannSuspension ρ).base q) :
    (Space.mk (ρ : H →* orthogonalGroup (Fin n) ℝ) x :
        (SequentialSpectrum.madsenTillmannSuspension ρ).space q) =
      Space.mk (ρ : H →* orthogonalGroup (Fin n) ℝ) y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases (space_mk_eq_mk_iff _ x y).1 h with ⟨h1, -⟩ | ⟨γ, rfl⟩
  · exact absurd (Space.mk_eq_base h1) hx
  · have hγ : γ = 1 := MilnorJoin.eq_one_of_smul_eq hxy.symm
    rw [hγ, Disc.smul_one]

/-- For `n = 0` the zeroth space of `Σ⁰ MTH` without its base point is the classifying space
`BH = EH / H` of Milnor: the zeroth space of `Σ⁰ MTH` is `BH` with a base point added, as for the
suspension spectrum of `BH` with a disjoint base point. -/
theorem nonempty_homeomorph_madsenTillmannSuspension_zero
    (ρ₀ : H →ₜ* orthogonalGroup (Fin 0) ℝ) :
    Nonempty ({z : (SequentialSpectrum.madsenTillmannSuspension ρ₀).space 0 //
      z ≠ (SequentialSpectrum.madsenTillmannSuspension ρ₀).base 0} ≃ₜ MilnorJoin.Base H) := by
  obtain ⟨π, hπc, -, hπ⟩ := exists_continuous_madsenTillmannSuspension_proj ρ₀ 0
  have hne : ∀ e : MilnorJoin H,
      Space.mk (ρ₀ : H →* orthogonalGroup (Fin 0) ℝ) (stdDisc e true 0 0) ≠
        (SequentialSpectrum.madsenTillmannSuspension ρ₀).base 0 := fun e =>
    space_mk_ne_base_zero _ _
  have hstd : ∀ x : Disc (MilnorJoin H) true 0 0 0, x = stdDisc x.1.1 true 0 0 := fun x =>
    Subtype.ext (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
  have hc : Continuous fun e : MilnorJoin H =>
      (Space.mk (ρ₀ : H →* orthogonalGroup (Fin 0) ℝ) (stdDisc e true 0 0) :
        (SequentialSpectrum.madsenTillmannSuspension ρ₀).space 0) :=
    (continuous_space_mk _).comp
      (Continuous.subtype_mk (continuous_id.prodMk continuous_const) _)
  let sec₀ : MilnorJoin H → {z : (SequentialSpectrum.madsenTillmannSuspension ρ₀).space 0 //
      z ≠ (SequentialSpectrum.madsenTillmannSuspension ρ₀).base 0} := fun e => ⟨_, hne e⟩
  have hsec₀ : ∀ e e' : MilnorJoin H, MulAction.orbitRel H (MilnorJoin.Point H) e e' →
      sec₀ e = sec₀ e' := by
    rintro e e' he
    obtain ⟨h, rfl⟩ := MulAction.orbitRel_apply.1 he
    refine Subtype.ext ?_
    change Space.mk (ρ₀ : H →* orthogonalGroup (Fin 0) ℝ) (stdDisc (h • e') true 0 0) =
      Space.mk (ρ₀ : H →* orthogonalGroup (Fin 0) ℝ) (stdDisc e' true 0 0)
    rw [← Space.mk_smul (ρ := (ρ₀ : H →* orthogonalGroup (Fin 0) ℝ)) h (stdDisc e' true 0 0)]
    exact (congrArg (Space.mk (ρ₀ : H →* orthogonalGroup (Fin 0) ℝ))
      (hstd (Disc.smul (ρ₀ : H →* orthogonalGroup (Fin 0) ℝ) h (stdDisc e' true 0 0)))).symm
  let sec : MilnorJoin.Base H → {z : (SequentialSpectrum.madsenTillmannSuspension ρ₀).space 0 //
      z ≠ (SequentialSpectrum.madsenTillmannSuspension ρ₀).base 0} :=
    Quotient.lift sec₀ hsec₀
  have hsec₀c : Continuous sec₀ := Continuous.subtype_mk hc _
  have hsecc : Continuous sec := Continuous.quotient_lift hsec₀c hsec₀
  refine ⟨⟨⟨π, sec, fun z => ?_, fun b => ?_⟩, hπc, hsecc⟩⟩
  · obtain ⟨z, hz⟩ := z
    rcases space_eq_base_or_eq_mk (ρ₀ : H →* orthogonalGroup (Fin 0) ℝ) z with rfl | ⟨x, rfl⟩
    · exact absurd rfl hz
    · rw [hπ x hz]
      exact Subtype.ext (congrArg (Space.mk _) (hstd x).symm)
  · obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
    exact hπ _ (hne e)

/-- The group `{±1}` acts freely on its universal bundle. -/
theorem neg_one_smul_ne (e : MilnorJoin ℤˣ) : (-1 : ℤˣ) • e ≠ e := fun h =>
  absurd (MilnorJoin.eq_one_of_smul_eq h) (by decide)

/-- For `H = {±1}` and `n = 0`, the points of the zeroth space of `Σ⁰ MTH` other than the base
point are the pairs `{e, -e}` of points of `E{±1}`: the zeroth space is the classifying space
`B{±1}`, an infinite real projective space, with a base point added. -/
theorem madsenTillmannSuspension_units_mk_eq_mk_iff (ρ₀ : ℤˣ →ₜ* orthogonalGroup (Fin 0) ℝ)
    (x y : Disc (MilnorJoin ℤˣ) true 0 0 0) :
    (Space.mk (ρ₀ : ℤˣ →* orthogonalGroup (Fin 0) ℝ) x :
        (SequentialSpectrum.madsenTillmannSuspension ρ₀).space 0) =
      Space.mk (ρ₀ : ℤˣ →* orthogonalGroup (Fin 0) ℝ) y ↔
      y.1.1 = x.1.1 ∨ y.1.1 = (-1 : ℤˣ) • x.1.1 := by
  have hsub : ∀ x y : Disc (MilnorJoin ℤˣ) true 0 0 0, x.1.1 = y.1.1 → x = y := fun x y h =>
    Subtype.ext (Prod.ext h (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
  rw [space_mk_eq_mk_zero_iff]
  constructor
  · rintro ⟨γ, rfl⟩
    rcases Int.units_eq_one_or γ with rfl | rfl
    · exact Or.inl (one_smul _ _)
    · exact Or.inr rfl
  · rintro (h | h)
    · exact ⟨1, hsub _ _ ((one_smul _ _).trans h.symm)⟩
    · exact ⟨-1, hsub _ _ h.symm⟩

/-- The projection `X_q → Gr_n(ℝ^{q+n})` of the fibre product, and the bundle `Q_q`: a point
`[e, A, v]` of `Thom(X_q; Q_q)` other than the base point has a well defined plane `W`, the span
of the frame `A`, of dimension `n`, and its vector `v` lies in the complement `W^⊥`, the fibre
of the quotient bundle at `W`. -/
theorem exists_madsenTillmannSuspension_plane (q : ℕ) :
    ∃ W : {z : (SequentialSpectrum.madsenTillmannSuspension ρ).space q //
        z ≠ (SequentialSpectrum.madsenTillmannSuspension ρ).base q} →
          Submodule ℝ (Fin q ⊕ Fin n → ℝ),
      (∀ z, Module.finrank ℝ (W z) = n) ∧
        ∀ (x : Disc (MilnorJoin H) true q n n)
          (hx : Space.mk (ρ : H →* orthogonalGroup (Fin n) ℝ) x ≠ Space.base _),
          W ⟨Space.mk _ x, hx⟩ = LinearMap.range (Matrix.mulVecLin x.1.2.1) ∧
            ∀ w ∈ W ⟨Space.mk _ x, hx⟩, w ⬝ᵥ x.1.2.2 = 0 := by
  have hex : ∀ z : {z : (SequentialSpectrum.madsenTillmannSuspension ρ).space q //
      z ≠ (SequentialSpectrum.madsenTillmannSuspension ρ).base q},
      ∃ x : Disc (MilnorJoin H) true q n n,
        z.1 = Space.mk (ρ : H →* orthogonalGroup (Fin n) ℝ) x := fun z =>
    (space_eq_base_or_eq_mk (ρ : H →* orthogonalGroup (Fin n) ℝ) z.1).resolve_left z.2
  have hW : ∀ (x : Disc (MilnorJoin H) true q n n)
      (hx : Space.mk (ρ : H →* orthogonalGroup (Fin n) ℝ) x ≠ Space.base _),
      LinearMap.range (Matrix.mulVecLin (Classical.choose (hex ⟨_, hx⟩)).1.2.1) =
        LinearMap.range (Matrix.mulVecLin x.1.2.1) := fun x hx =>
    (range_eq_of_mk_eq (ρ : H →* orthogonalGroup (Fin n) ℝ)
      (Classical.choose_spec (hex ⟨_, hx⟩)) hx).symm
  have hrank : ∀ x : Disc (MilnorJoin H) true q n n,
      Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin x.1.2.1)) = n := by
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

end ClassifyingSpace

section Reflection

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ}
  (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ)

/-- The element `g` of `{±1}` acts on `Σⁿ MTH^β` by `[(e, s), A, v] ↦ [(e, g s), A, v]`. -/
theorem madsenTillmannSuspension_act_mk (q : ℕ) (g : ℤˣ)
    (x : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n) :
    ∃ y : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n,
      y.1 = ((x.1.1.1, g * x.1.1.2), x.1.2) ∧
        (GSpectrum.madsenTillmannSuspension ρ).act q g (Space.mk (rotation ρ) x) =
          Space.mk (rotation ρ) y :=
  ⟨Disc.map (ReflectionJoin.translate (sign ρ) (MonoidHom.id Γ) g) x, rfl, rfl⟩

/-- The reflection acts on `Σⁿ MTH^β` through the extension `Γ` of `H = ker ε`: for an element
`γ₀` of `Γ` of sign `-1`, it is `[(e, s), A, v] ↦ [(γ₀ e, s), A ρ(γ₀)⁻¹, v]`, the action of
`γ₀` on `BH = EΓ / H` and on the bundle `V`. -/
theorem madsenTillmannSuspension_act_neg_one_mk (q : ℕ) {γ₀ : Γ} (hγ₀ : (ρ γ₀).1 = -1)
    (x : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n) :
    ∃ y : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n,
      y.1 = ((γ₀ • x.1.1.1, x.1.1.2),
        x.1.2.1 * (((ρ γ₀).2)⁻¹ : orthogonalGroup (Fin n) ℝ).1, x.1.2.2) ∧
        (GSpectrum.madsenTillmannSuspension ρ).act q (-1) (Space.mk (rotation ρ) x) =
          Space.mk (rotation ρ) y := by
  refine ⟨Disc.smul (rotation ρ) γ₀
    (Disc.map (ReflectionJoin.translate (sign ρ) (MonoidHom.id Γ) (-1)) x), ?_, ?_⟩
  · rw [disc_smul_val]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change (ρ γ₀).1 * (-1 * x.1.1.2) = x.1.1.2
    rw [hγ₀]
    simp
  · exact (Space.mk_smul γ₀ _).symm

/-- The reflection has no fixed point on `Σⁿ MTH^β` other than the base points: the group `Γ`
acts freely on `EΓ`, so that the residual involution of `BH = EΓ / H` is free. -/
theorem madsenTillmannSuspension_act_neg_one_eq_iff (q : ℕ)
    (z : (GSpectrum.madsenTillmannSuspension ρ).space q) :
    (GSpectrum.madsenTillmannSuspension ρ).act q (-1) z = z ↔
      z = (GSpectrum.madsenTillmannSuspension ρ).base q := by
  constructor
  · intro h
    rcases space_eq_base_or_eq_mk (rotation ρ) z with rfl | ⟨x, rfl⟩
    · rfl
    · have h' : Space.mk (rotation ρ)
          (Disc.map (ReflectionJoin.translate (sign ρ) (MonoidHom.id Γ) (-1)) x) =
            Space.mk (rotation ρ) x := h
      rw [space_mk_eq_mk_iff] at h'
      rcases h' with ⟨-, h1⟩ | ⟨γ, hγ⟩
      · exact Space.mk_eq_base h1
      · exfalso
        have e1 : γ • x.1.1.1 = x.1.1.1 := congrArg (fun d => d.1.1.1) hγ
        have e2 : (ρ γ).1 * (-1 * x.1.1.2) = x.1.1.2 := congrArg (fun d => d.1.1.2) hγ
        have hγ1 : γ = 1 := MilnorJoin.eq_one_of_smul_eq e1
        rw [hγ1, map_one, Prod.fst_one, one_mul] at e2
        rcases Int.units_eq_one_or x.1.1.2 with hs | hs <;> rw [hs] at e2 <;>
          exact absurd e2 (by decide)
  · rintro rfl
    exact (GSpectrum.madsenTillmannSuspension ρ).act_base q (-1)

/-- When the sign is onto, every point of `Σⁿ MTH^β` other than the base point is the class of
a point on the sheet `EΓ × {1}`. -/
theorem madsenTillmannSuspension_exists_mk_sheet_one {γ₀ : Γ} (hγ₀ : (ρ γ₀).1 = -1) (q : ℕ)
    (z : (GSpectrum.madsenTillmannSuspension ρ).space q)
    (hz : z ≠ (GSpectrum.madsenTillmannSuspension ρ).base q) :
    ∃ x : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n,
      x.1.1.2 = 1 ∧ z = Space.mk (rotation ρ) x := by
  rcases space_eq_base_or_eq_mk (rotation ρ) z with rfl | ⟨x, rfl⟩
  · exact absurd rfl hz
  · rcases Int.units_eq_one_or x.1.1.2 with hs | hs
    · exact ⟨x, hs, rfl⟩
    · refine ⟨Disc.smul (rotation ρ) γ₀ x, ?_, (Space.mk_smul γ₀ x).symm⟩
      change (ρ γ₀).1 * x.1.1.2 = 1
      rw [hγ₀, hs]
      rfl

/-- Two points on the sheet `EΓ × {1}` have the same class in `Σⁿ MTH^β` exactly when both
vectors have length one or the points lie in one orbit of the subgroup `H = ker ε`. With the
previous test: the underlying spectrum of `Σⁿ MTH^β` is the Thom spectrum over the orbit spaces
of `EΓ × V_n(ℝ^{q+n})` under `H`, a Grassmannian model of `Σⁿ MTH` in which the contractible
free `H`-space is `EΓ`. -/
theorem madsenTillmannSuspension_mk_eq_mk_sheet_one_iff (q : ℕ)
    (x y : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n) (hx : x.1.1.2 = 1)
    (hy : y.1.1.2 = 1) :
    (Space.mk (rotation ρ) x : (GSpectrum.madsenTillmannSuspension ρ).space q) =
        Space.mk (rotation ρ) y ↔
      (x.1.2.2 ⬝ᵥ x.1.2.2 = 1 ∧ y.1.2.2 ⬝ᵥ y.1.2.2 = 1) ∨
        ∃ γ : Γ, (ρ γ).1 = 1 ∧ Disc.smul (rotation ρ) γ x = y := by
  rw [space_mk_eq_mk_iff]
  refine or_congr_right ⟨?_, fun ⟨γ, _, h⟩ => ⟨γ, h⟩⟩
  rintro ⟨γ, h⟩
  refine ⟨γ, ?_, h⟩
  have e2 : (ρ γ).1 * x.1.1.2 = y.1.1.2 := congrArg (fun d => d.1.1.2) h
  rwa [hx, hy, mul_one] at e2

/-- When the sign is trivial, so that `Γ` is no extension by `{±1}`, the sign `s` of a class
`[(e, s), A, v]` other than the base point is well defined: the spaces of `Σⁿ MTH^β` are then
two copies of the Thom spaces of `Γ`, one for each sign, which the reflection exchanges. -/
theorem madsenTillmannSuspension_sheet_eq_of_sign_eq_one (hρ : ∀ γ, (ρ γ).1 = 1) (q : ℕ)
    (x y : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n)
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1)
    (h : (Space.mk (rotation ρ) x : (GSpectrum.madsenTillmannSuspension ρ).space q) =
      Space.mk (rotation ρ) y) : x.1.1.2 = y.1.1.2 := by
  rw [space_mk_eq_mk_iff] at h
  rcases h with ⟨h1, -⟩ | ⟨γ, hγ⟩
  · exact absurd h1 hx
  · have e2 : (ρ γ).1 * x.1.1.2 = y.1.1.2 := congrArg (fun d => d.1.1.2) hγ
    rwa [hρ, one_mul] at e2

/-- When the sign is onto, the space `BH^β`, the zeroth space of `Σ⁰ MTH^β` without its base
point, is path connected: the two components of `EΓ × {±1}` are exchanged by the elements of
`Γ` of sign `-1`, so that the orbit space is `EΓ / H` and not two copies of `EΓ / Γ`. -/
theorem madsenTillmannSuspension_joined_zero (ρ₀ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin 0) ℝ)
    {γ₀ : Γ} (hγ₀ : (ρ₀ γ₀).1 = -1) (z z' : (GSpectrum.madsenTillmannSuspension ρ₀).space 0)
    (hz : z ≠ (GSpectrum.madsenTillmannSuspension ρ₀).base 0)
    (hz' : z' ≠ (GSpectrum.madsenTillmannSuspension ρ₀).base 0) : Joined z z' := by
  rcases space_eq_base_or_eq_mk (rotation ρ₀) z with rfl | ⟨x, rfl⟩
  · exact absurd rfl hz
  rcases space_eq_base_or_eq_mk (rotation ρ₀) z' with rfl | ⟨x', rfl⟩
  · exact absurd rfl hz'
  have key : ∃ x'' : Disc (ReflectionJoin (sign ρ₀) (MonoidHom.id Γ)) true 0 0 0,
      Space.mk (rotation ρ₀) x'' = Space.mk (rotation ρ₀) x' ∧ x''.1.1.2 = x.1.1.2 := by
    by_cases hs : x'.1.1.2 = x.1.1.2
    · exact ⟨x', rfl, hs⟩
    · refine ⟨Disc.smul (rotation ρ₀) γ₀ x', Space.mk_smul γ₀ x', ?_⟩
      change (ρ₀ γ₀).1 * x'.1.1.2 = x.1.1.2
      rw [hγ₀]
      rcases Int.units_eq_one_or x'.1.1.2 with h1 | h1 <;>
        rcases Int.units_eq_one_or x.1.1.2 with h2 | h2 <;> rw [h1, h2] at hs ⊢ <;> simp at hs ⊢
  obtain ⟨x'', hx'', hs⟩ := key
  rw [← hx'']
  have hc : Continuous fun e : MilnorJoin Γ =>
      (⟨((e, x.1.1.2), x.1.2), x.2⟩ :
        Disc (ReflectionJoin (sign ρ₀) (MonoidHom.id Γ)) true 0 0 0) :=
    Continuous.subtype_mk ((continuous_id.prodMk continuous_const).prodMk continuous_const) _
  have hx2 : (⟨((x''.1.1.1, x.1.1.2), x.1.2), x.2⟩ :
      Disc (ReflectionJoin (sign ρ₀) (MonoidHom.id Γ)) true 0 0 0) = x'' :=
    Subtype.ext (Prod.ext (Prod.ext rfl hs.symm) (Subsingleton.elim _ _))
  obtain ⟨p⟩ := PathConnectedSpace.joined x.1.1.1 x''.1.1.1
  exact ⟨(p.map ((continuous_space_mk (rotation ρ₀)).comp hc)).cast rfl
    (congrArg (Space.mk (rotation ρ₀)) hx2.symm)⟩

end Reflection

section Stabilization

variable {q n : ℕ}

/-- Every family indexed by the coordinates of `ℝ^{q+(n+1)}` consists of a value at the new
coordinate and a family indexed by the coordinates of `ℝ^{q+n}`. -/
theorem cons_map_succ {α : Type*} (u : Fin q ⊕ Fin (n + 1) → α) :
    cons (fun i => u (Sum.map id Fin.succ i)) (u (Sum.inr 0)) = u := by
  funext i
  rcases i with i | j
  · rfl
  · induction j using Fin.cases with
    | zero => rfl
    | succ j => simp

/-- The plane spanned by the frame `(e₀, A)` is the sum of the line of the new coordinate vector
`e₀` and the plane spanned by `A`. -/
theorem consFrame_mulVec_cons (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) (a : ℝ) (w : Fin n → ℝ) :
    consFrame A *ᵥ Fin.cons (α := fun _ => ℝ) a w = cons (A *ᵥ w) a := by
  funext i
  rcases i with i | j
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · induction j using Fin.cases with
    | zero => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    | succ j => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The complement of the plane spanned by the frame `(e₀, A)` in `ℝ^{q+(n+1)}` is the complement
of the plane spanned by `A` in `ℝ^{q+n}`: the stabilisation maps identify the fibres of the
bundles `Q_q`. -/
theorem transpose_consFrame_mulVec_eq_zero_iff (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ)
    (u : Fin q ⊕ Fin (n + 1) → ℝ) :
    (consFrame A)ᵀ *ᵥ u = 0 ↔ ∃ w, Aᵀ *ᵥ w = 0 ∧ u = cons w 0 := by
  constructor
  · intro h
    rw [← cons_map_succ u, transpose_consFrame_mulVec_cons] at h
    have h0 : u (Sum.inr 0) = 0 := congrFun h 0
    refine ⟨fun i => u (Sum.map id Fin.succ i), ?_, ?_⟩
    · funext j
      simpa using congrFun h j.succ
    · rw [← h0, cons_map_succ]
  · rintro ⟨w, hw, rfl⟩
    rw [transpose_consFrame_mulVec_cons, hw]
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ j => simp

variable {Γ₁ Γ₁' Γ₂ Γ₂' : Type} [Group Γ₁] [TopologicalSpace Γ₁] [Group Γ₁']
  [TopologicalSpace Γ₁'] [Group Γ₂] [TopologicalSpace Γ₂] [Group Γ₂'] [TopologicalSpace Γ₂']
  {ρ₁ : Γ₁ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ} {φ₁ : Γ₁ →ₜ* Γ₁'}
  {ρ₂ : Γ₂ →ₜ* ℤˣ × orthogonalGroup (Fin (n + 1)) ℝ} {φ₂ : Γ₂ →ₜ* Γ₂'}
  (ι : Γ₁ →* Γ₂) (ι' : Γ₁' →ₜ* Γ₂') (hφ : ∀ γ, φ₂ (ι γ) = ι' (φ₁ γ))
  (hε : ∀ γ, (ρ₂ (ι γ)).1 = (ρ₁ γ).1)
  (hρ : ∀ γ, ((ρ₂ (ι γ)).2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ₁ γ).2)

/-- The stabilisation map is `[(e, s), A, v] ↦ [(ι' e, s), (e₀, A), (v, 0)]` on the `q`-th
spaces. -/
theorem madsenTillmannStabilization_app_mk
    (x : Disc (ReflectionJoin (sign ρ₁) φ₁.toMonoidHom) true q n n) :
    ∃ y : Disc (ReflectionJoin (sign ρ₂) φ₂.toMonoidHom) true q (n + 1) (n + 1),
      y.1 = ((MilnorJoin.mapFun ι'.toMonoidHom x.1.1.1, x.1.1.2), consFrame x.1.2.1,
        cons x.1.2.2 0) ∧
        (GSpectrum.madsenTillmannSuspensionIn.stabilization ι ι' hφ hε hρ).hom.app q
            (Space.mk (rotation ρ₁) x) = Space.mk (rotation ρ₂) y :=
  ⟨Disc.stab (ReflectionJoin.map (sign ρ₁) φ₁.toMonoidHom (sign ρ₂) φ₂.toMonoidHom
    ι'.toMonoidHom) x, rfl, rfl⟩

/-- The stabilisation map takes only the base point to the base point: it is a map of Thom
spaces that preserves the length of the vectors. -/
theorem madsenTillmannStabilization_app_eq_base_iff
    (z : (GSpectrum.madsenTillmannSuspensionIn ρ₁ φ₁).space q) :
    (GSpectrum.madsenTillmannSuspensionIn.stabilization ι ι' hφ hε hρ).hom.app q z =
        (GSpectrum.madsenTillmannSuspensionIn ρ₂ φ₂).base q ↔
      z = (GSpectrum.madsenTillmannSuspensionIn ρ₁ φ₁).base q := by
  constructor
  · intro h
    rcases space_eq_base_or_eq_mk (rotation ρ₁) z with rfl | ⟨x, rfl⟩
    · rfl
    · have h' : Space.mk (rotation ρ₂) (Disc.stab (ReflectionJoin.map (sign ρ₁) φ₁.toMonoidHom
          (sign ρ₂) φ₂.toMonoidHom ι'.toMonoidHom) x) = Space.base (rotation ρ₂) := h
      rw [space_mk_eq_base_iff] at h'
      have h'' : cons x.1.2.2 0 ⬝ᵥ cons x.1.2.2 0 = 1 := h'
      rw [cons_dotProduct, mul_zero, add_zero] at h''
      exact Space.mk_eq_base h''
  · rintro rfl
    rfl

end Stabilization

section PointThom

variable {Γ : Type} [Group Γ] (ρ : Γ →* orthogonalGroup (Fin 0) ℝ) [MulAction Γ Unit]

/-- A point of the disc bundle over a point, for frames of no vectors, is determined by its
vector: the disc bundle is the disc `D^q`. -/
theorem disc_ext_vec {q : ℕ} {x y : Disc Unit true q 0 0} (h : x.1.2.2 = y.1.2.2) : x = y :=
  Subtype.ext (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) h))

/-- The point of the disc `D^q` with cube coordinates `u`: the iterated structure maps applied to
the point of `D^0`, so that the boundary of the cube goes to the sphere and the cube modulo its
boundary is the Thom space `D^q / S^{q-1}` of the bundle of rank `q` over a point. -/
noncomputable def cubeDisc : ∀ q : ℕ, (Fin q → I) → Disc Unit true q 0 0
  | 0, _ => ⟨((), 0, 0), Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, by simp⟩
  | q + 1, u => Disc.raise (u 0) (cubeDisc q fun i => u i.succ)

theorem cubeDisc_succ (q : ℕ) (u : Fin (q + 1) → I) :
    cubeDisc (q + 1) u = Disc.raise (u 0) (cubeDisc q fun i => u i.succ) :=
  rfl

theorem continuous_cubeDisc : ∀ q : ℕ, Continuous (cubeDisc q)
  | 0 => continuous_const
  | q + 1 => by
    have h : Continuous fun u : Fin (q + 1) → I => (u 0, cubeDisc q fun i => u i.succ) :=
      (continuous_apply 0).prodMk
        ((continuous_cubeDisc q).comp (continuous_pi fun i => continuous_apply i.succ))
    exact Disc.continuous_raise.comp h

/-- The point with cube coordinates `u` lies on the unit sphere exactly when `u` lies on the
boundary of the cube. -/
theorem cubeDisc_dotProduct_eq_one_iff : ∀ (q : ℕ) (u : Fin q → I),
    (cubeDisc q u).1.2.2 ⬝ᵥ (cubeDisc q u).1.2.2 = 1 ↔ u ∈ Cube.boundary (Fin q)
  | 0, u => by
    constructor
    · intro h
      have h0 : (0 : Fin 0 ⊕ Fin 0 → ℝ) ⬝ᵥ 0 = 1 := h
      simp at h0
    · rintro ⟨i, -⟩
      exact i.elim0
  | q + 1, u => by
    rw [cubeDisc_succ, raise_dotProduct_eq_one_iff, cubeDisc_dotProduct_eq_one_iff q]
    constructor
    · rintro (h | h | ⟨i, hi⟩)
      · exact ⟨0, Or.inl h⟩
      · exact ⟨0, Or.inr h⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      induction i using Fin.cases with
      | zero =>
        rcases hi with h | h
        exacts [Or.inl h, Or.inr (Or.inl h)]
      | succ i => exact Or.inr (Or.inr ⟨i, hi⟩)

/-- Two points of the cube with the same point of the disc are equal or both on the boundary. -/
theorem cubeDisc_vec_injective : ∀ (q : ℕ) (u u' : Fin q → I),
    (cubeDisc q u).1.2.2 = (cubeDisc q u').1.2.2 →
      (u ∈ Cube.boundary (Fin q) ∧ u' ∈ Cube.boundary (Fin q)) ∨ u = u'
  | 0, u, u', _ => Or.inr (Subsingleton.elim _ _)
  | q + 1, u, u', h => by
    rw [cubeDisc_succ, cubeDisc_succ] at h
    have hs : 2 * (u 0 : ℝ) - 1 = 2 * (u' 0 : ℝ) - 1 := by
      have := congrFun h (Sum.inl (Fin.last q))
      rwa [raise_vec_last, raise_vec_last] at this
    have ht : u 0 = u' 0 := Subtype.ext (by linarith)
    by_cases hb : u 0 = 0 ∨ u 0 = 1
    · exact Or.inl ⟨⟨0, hb⟩, ⟨0, ht ▸ hb⟩⟩
    · push Not at hb
      have hpos : 0 < 1 - (2 * (u 0 : ℝ) - 1) ^ 2 := by
        have h0 : (u 0 : ℝ) ≠ 0 := fun h0 => hb.1 (Subtype.ext h0)
        have h1 : (u 0 : ℝ) ≠ 1 := fun h1 => hb.2 (Subtype.ext h1)
        have h2 : 0 < (u 0 : ℝ) := lt_of_le_of_ne (u 0).2.1 (Ne.symm h0)
        have h3 : (u 0 : ℝ) < 1 := lt_of_le_of_ne (u 0).2.2 h1
        nlinarith
      have hvec : (cubeDisc q fun i => u i.succ).1.2.2 = (cubeDisc q fun i => u' i.succ).1.2.2 := by
        funext i
        have := congrFun h (Sum.map Fin.castSucc id i)
        rw [raise_vec_map, raise_vec_map, ← ht] at this
        exact mul_left_cancel₀ (Real.sqrt_pos.2 hpos).ne' this
      rcases cubeDisc_vec_injective q _ _ hvec with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | e
      · exact Or.inl ⟨⟨i.succ, hi⟩, ⟨j.succ, hj⟩⟩
      · refine Or.inr (funext fun i => ?_)
        induction i using Fin.cases with
        | zero => exact ht
        | succ i => exact congrFun e i

/-- Every family indexed by the coordinates of `ℝ^{(q+1)+n}` consists of a value at the new
coordinate and a family indexed by the coordinates of `ℝ^{q+n}`. -/
theorem snoc_map_last {α : Type*} {q n : ℕ} (v : Fin (q + 1) ⊕ Fin n → α) :
    snoc (fun i => v (Sum.map Fin.castSucc id i)) (v (Sum.inl (Fin.last q))) = v := by
  funext i
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  · rfl

/-- Every point of the disc `D^q` has cube coordinates. -/
theorem exists_cubeDisc_vec : ∀ (q : ℕ) (v : Fin q ⊕ Fin 0 → ℝ), v ⬝ᵥ v ≤ 1 →
    ∃ u : Fin q → I, (cubeDisc q u).1.2.2 = v
  | 0, v, _ => ⟨fun i => i.elim0, Subsingleton.elim _ _⟩
  | q + 1, v, hv => by
    obtain ⟨s, hs⟩ : ∃ s, s = v (Sum.inl (Fin.last q)) := ⟨_, rfl⟩
    obtain ⟨v', hv'⟩ : ∃ v' : Fin q ⊕ Fin 0 → ℝ, v' = fun i => v (Sum.map Fin.castSucc id i) :=
      ⟨_, rfl⟩
    have hsplit : v = snoc v' s := by rw [hs, hv', snoc_map_last]
    have hnorm : v' ⬝ᵥ v' + s * s ≤ 1 := by
      rw [← snoc_dotProduct, ← hsplit]
      exact hv
    have hv'0 : 0 ≤ v' ⬝ᵥ v' := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hs2 : s * s ≤ 1 := by linarith
    have hs1 : -1 ≤ s ∧ s ≤ 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 hs2)
    obtain ⟨t, ht⟩ : ∃ t : I, 2 * (t : ℝ) - 1 = s :=
      ⟨⟨(s + 1) / 2, by constructor <;> linarith [hs1.1, hs1.2]⟩, by ring⟩
    obtain ⟨c, hc⟩ : ∃ c, c = √(1 - s ^ 2) := ⟨_, rfl⟩
    have hc2 : c * c = 1 - s ^ 2 := by
      rw [hc]
      exact Real.mul_self_sqrt (by nlinarith)
    have hcv : ∀ i, c * (c⁻¹ * v' i) = v' i := by
      intro i
      by_cases hc0 : c = 0
      · have hz : v' ⬝ᵥ v' = 0 := by
          rw [hc0] at hc2
          nlinarith
        rw [dotProduct_self_eq_zero.1 hz]
        simp
      · rw [mul_inv_cancel_left₀ hc0]
    have hw : (c⁻¹ • v') ⬝ᵥ (c⁻¹ • v') ≤ 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      by_cases hc0 : c = 0
      · simp [hc0]
      · have h1 : v' ⬝ᵥ v' ≤ c * c := by
          rw [hc2]
          nlinarith
        have hcc : 0 < c * c := mul_self_pos.2 hc0
        calc c⁻¹ * (c⁻¹ * (v' ⬝ᵥ v')) = (c * c)⁻¹ * (v' ⬝ᵥ v') := by
              rw [mul_inv, mul_assoc]
          _ ≤ (c * c)⁻¹ * (c * c) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hcc.le)
          _ = 1 := inv_mul_cancel₀ hcc.ne'
    obtain ⟨u', hu'⟩ := exists_cubeDisc_vec q (c⁻¹ • v') hw
    refine ⟨Fin.cons t u', ?_⟩
    have e1 : (fun i : Fin q => (Fin.cons t u' : Fin (q + 1) → I) i.succ) = u' := by
      funext i
      simp
    rw [cubeDisc_succ, e1, Fin.cons_zero, hsplit]
    change snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * (cubeDisc q u').1.2.2 i)
      (2 * (t : ℝ) - 1) = snoc v' s
    rw [ht, hu', ← hc]
    congr 1
    funext i
    exact hcv i

/-- The map `[v] ↦ (√(1 - |v|²) v, |v|²)` of the Thom space `D^q / S^{q-1}` over a point to
`ℝ^q × ℝ`, which takes the base point to `(0, 1)`. -/
noncomputable def pointEmb (q : ℕ) : Space ρ Unit true 0 q → (Fin q ⊕ Fin 0 → ℝ) × ℝ :=
  Quotient.lift (Sum.elim (fun x : Disc Unit true q 0 0 =>
    (√(1 - x.1.2.2 ⬝ᵥ x.1.2.2) • x.1.2.2, x.1.2.2 ⬝ᵥ x.1.2.2)) fun _ => (0, 1)) (by
    have key : ∀ d : Disc Unit true q 0 0 ⊕ Unit, IsCollapsed d →
        Sum.elim (fun x : Disc Unit true q 0 0 =>
          (√(1 - x.1.2.2 ⬝ᵥ x.1.2.2) • x.1.2.2, x.1.2.2 ⬝ᵥ x.1.2.2))
          (fun _ => ((0 : Fin q ⊕ Fin 0 → ℝ), (1 : ℝ))) d = (0, 1) := by
      rintro (x | u) hd
      · have hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := hd
        simp [hx]
      · rfl
    rintro a b (h | ⟨γ, rfl⟩)
    · exact (key a h.1).trans (key b h.2).symm
    · rcases a with x | u <;> rfl)

theorem continuous_pointEmb (q : ℕ) : Continuous (pointEmb ρ q) := by
  have hv : Continuous fun x : Disc Unit true q 0 0 => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hd : Continuous fun x : Disc Unit true q 0 0 => x.1.2.2 ⬝ᵥ x.1.2.2 := hv.dotProduct hv
  exact Continuous.quotient_lift (Continuous.sumElim
    (((Real.continuous_sqrt.comp (continuous_const.sub hd)).smul hv).prodMk hd)
    continuous_const) _

theorem pointEmb_injective (q : ℕ) : Function.Injective (pointEmb ρ q) := by
  intro z z' h
  have key : ∀ x : Disc Unit true q 0 0, pointEmb ρ q (Space.mk ρ x) =
      (√(1 - x.1.2.2 ⬝ᵥ x.1.2.2) • x.1.2.2, x.1.2.2 ⬝ᵥ x.1.2.2) := fun _ => rfl
  have kb : pointEmb ρ q (Space.base ρ) = (0, 1) := rfl
  rcases space_eq_base_or_eq_mk ρ z with rfl | ⟨x, rfl⟩ <;>
    rcases space_eq_base_or_eq_mk ρ z' with rfl | ⟨y, rfl⟩
  · rfl
  · rw [kb, key] at h
    exact (Space.mk_eq_base (congrArg Prod.snd h).symm).symm
  · rw [kb, key] at h
    exact Space.mk_eq_base (congrArg Prod.snd h)
  · rw [key, key] at h
    have h2 : x.1.2.2 ⬝ᵥ x.1.2.2 = y.1.2.2 ⬝ᵥ y.1.2.2 := congrArg Prod.snd h
    have h1 : √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) • x.1.2.2 = √(1 - y.1.2.2 ⬝ᵥ y.1.2.2) • y.1.2.2 :=
      congrArg Prod.fst h
    rw [← h2] at h1
    by_cases hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1
    · rw [Space.mk_eq_base hx, Space.mk_eq_base (h2 ▸ hx)]
    · have hpos : 0 < 1 - x.1.2.2 ⬝ᵥ x.1.2.2 := sub_pos.2 (lt_of_le_of_ne x.2.2.2 hx)
      rw [disc_ext_vec (smul_right_injective _ (Real.sqrt_pos.2 hpos).ne' h1)]

/-- The Thom spectrum of the bundle of rank zero over a point is a sphere spectrum: its spaces
are the spheres `D^q / S^{q-1}`, presented by the cubes modulo their boundaries, compatibly with
the structure maps. -/
noncomputable def pointFundamentalLoops :
    SequentialSpectrum.FundamentalLoops (spectrum ρ Unit true 0) where
  loop n := ⟨⟨fun u => Space.mk ρ (cubeDisc n u),
    (continuous_space_mk ρ).comp (continuous_cubeDisc n)⟩,
    fun u hu => Space.mk_eq_base ((cubeDisc_dotProduct_eq_one_iff n u).2 hu)⟩
  suspendLoop_loop n := GenLoop.ext _ _ fun _ => rfl
  t2Space n _ := T2Space.of_injective_continuous (pointEmb_injective ρ n) (continuous_pointEmb ρ n)
  surjective n hn z := by
    rcases space_eq_base_or_eq_mk ρ z with rfl | ⟨x, rfl⟩
    · exact ⟨fun _ => 0, Space.mk_eq_base
        ((cubeDisc_dotProduct_eq_one_iff n _).2 ⟨⟨0, hn⟩, Or.inl rfl⟩)⟩
    · obtain ⟨u, hu⟩ := exists_cubeDisc_vec n x.1.2.2 x.2.2.2
      exact ⟨u, congrArg (Space.mk ρ) (disc_ext_vec hu)⟩
  eq_of_loop_eq n v v' h := by
    have h' : Space.mk ρ (cubeDisc n v) = Space.mk ρ (cubeDisc n v') := h
    rw [space_mk_eq_mk_iff] at h'
    rcases h' with ⟨h1, h2⟩ | ⟨γ, hγ⟩
    · exact Or.inl ⟨(cubeDisc_dotProduct_eq_one_iff n v).1 h1,
        (cubeDisc_dotProduct_eq_one_iff n v').1 h2⟩
    · exact cubeDisc_vec_injective n v v' (congrArg (fun d => d.1.2.2) hγ)

/-- The group `π_0` of `Σ⁰ MTH` is not trivial, for every group `H`: the spectrum `Σ⁰ MTH` is
the suspension spectrum of `BH` with a base point added, of which the sphere spectrum, the Thom
spectrum over a point, is a retract. For the trivial group this is the group `π_0 MTO_0`, the
integers by Freed–Hopkins, Remark 7.5. -/
theorem nontrivial_homotopyGroup_zero_madsenTillmannSuspension {H : Type} [Group H]
    [TopologicalSpace H] (ρ₀ : H →ₜ* orthogonalGroup (Fin 0) ℝ) :
    Nontrivial ((SequentialSpectrum.madsenTillmannSuspension ρ₀).homotopyGroup 0) := by
  have hsub : ∀ a b : orthogonalGroup (Fin 0) ℝ, a = b := fun a b =>
    Subtype.ext (Subsingleton.elim _ _)
  let s : spectrum (1 : Unit →* orthogonalGroup (Fin 0) ℝ) Unit true 0 ⟶
      SequentialSpectrum.madsenTillmannSuspension ρ₀ :=
    spectrumMap (φ := (1 : Unit →* H)) (fun _ => hsub _ _) (f := fun _ => MilnorJoin.vertex 1)
      (fun _ _ => (one_smul H _).symm) continuous_const true
  let g : SequentialSpectrum.madsenTillmannSuspension ρ₀ ⟶
      spectrum (1 : Unit →* orthogonalGroup (Fin 0) ℝ) Unit true 0 :=
    spectrumMap (φ := (1 : H →* Unit)) (fun _ => hsub _ _) (f := fun _ => ())
      (fun _ _ => rfl) continuous_const true
  have hsg : s ≫ g = 𝟙 _ := by
    ext n z
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  have hinj : Function.Injective (s.homotopyGroupMap 0) := by
    intro a b hab
    have h := congrArg (g.homotopyGroupMap 0) hab
    rwa [← SequentialSpectrum.Hom.homotopyGroupMap_comp,
      ← SequentialSpectrum.Hom.homotopyGroupMap_comp, hsg,
      SequentialSpectrum.Hom.homotopyGroupMap_id, SequentialSpectrum.Hom.homotopyGroupMap_id] at h
  exact ⟨⟨s.homotopyGroupMap 0 (pointFundamentalLoops 1).unit, 1, fun h =>
    (pointFundamentalLoops 1).unit_ne_one (hinj (h.trans (map_one _).symm))⟩⟩

/-- The spectrum `Σ⁰ MTH` is not weakly contractible: no map from it to the point spectrum is a
weak equivalence. -/
theorem not_weakEquivalences_madsenTillmannSuspension_pointSpectrum {H : Type} [Group H]
    [TopologicalSpace H] (ρ₀ : H →ₜ* orthogonalGroup (Fin 0) ℝ)
    (f : SequentialSpectrum.madsenTillmannSuspension ρ₀ ⟶ SequentialSpectrum.pointSpectrum.{0}) :
    ¬ SequentialSpectrum.weakEquivalences f := fun h =>
  have := nontrivial_homotopyGroup_zero_madsenTillmannSuspension ρ₀
  not_subsingleton ((SequentialSpectrum.madsenTillmannSuspension ρ₀).homotopyGroup 0)
    (h 0).1.subsingleton

end PointThom

section SphereSpectrum

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n m : ℕ} {P P' : Type} [TopologicalSpace P]
  [TopologicalSpace P'] [MulAction Γ P] [MulAction Γ' P']
  {ρ : Γ →* orthogonalGroup (Fin m) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin m) ℝ} {φ : Γ →* Γ'}

/-- The maps of Thom spaces over a continuous family of equivariant maps `P → P'`, parametrised
by the interval, are jointly continuous. -/
theorem continuous_space_map_family (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {h : P × I → P'}
    (hh : ∀ (r : I) (γ : Γ) (p : P), h (γ • p, r) = φ γ • h (p, r)) (hc : Continuous h)
    (c : Bool) (q : ℕ) :
    Continuous fun z : Space ρ P c n q × I =>
      (Space.map hρ (f := fun p => h (p, z.2)) (hh z.2) z.1 : Space ρ' P' c n q) := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_left ?_
  have hd : Continuous fun y : Disc P c q n m × I =>
      (Disc.map (fun p => h (p, y.2)) y.1 : Disc P' c q n m) := by
    have hval : Continuous fun y : Disc P c q n m × I => y.1.1 :=
      continuous_subtype_val.comp continuous_fst
    exact Continuous.subtype_mk ((hc.comp (hval.fst.prodMk continuous_snd)).prodMk hval.snd) _
  have hs : Continuous fun y : (Disc P c q n m ⊕ Unit) × I =>
      Sum.map (Disc.map fun p => h (p, y.2)) (id : Unit → Unit) y.1 := by
    have h' : Continuous (Sum.map (fun y : Disc P c q n m × I =>
        (Disc.map (fun p => h (p, y.2)) y.1 : Disc P' c q n m)) (fun y : Unit × I => y.1) ∘
          (Homeomorph.sumProdDistrib : (Disc P c q n m ⊕ Unit) × I ≃ₜ _)) :=
      (hd.sumMap continuous_fst).comp (Homeomorph.continuous _)
    refine h'.congr ?_
    rintro ⟨x | u, r⟩ <;> rfl
  exact continuous_quotient_mk'.comp hs

/-- A homotopy through equivariant maps between two equivariant maps `P → P'` induces a homotopy
of the maps of Thom spectra over them: the Thom spectrum depends on the space over which the
bundle lies only up to equivariant homotopy. -/
noncomputable def thomSpectrumMapHomotopy (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {h : P × I → P'}
    (hh : ∀ (r : I) (γ : Γ) (p : P), h (γ • p, r) = φ γ • h (p, r)) (hc : Continuous h)
    {f₀ f₁ : P → P'} (hf₀ : ∀ γ p, f₀ (γ • p) = φ γ • f₀ p) (hf₀c : Continuous f₀)
    (hf₁ : ∀ γ p, f₁ (γ • p) = φ γ • f₁ p) (hf₁c : Continuous f₁) (h0 : ∀ p, h (p, 0) = f₀ p)
    (h1 : ∀ p, h (p, 1) = f₁ p) (c : Bool) :
    SequentialSpectrum.Homotopy
      (spectrumMap hρ hf₀ hf₀c c : spectrum ρ P c n ⟶ spectrum ρ' P' c n)
      (spectrumMap hρ hf₁ hf₁c c) :=
  SequentialSpectrum.Homotopy.ofLevelwise
    (fun q => ⟨fun z => Space.map hρ (f := fun p => h (p, z.2)) (hh z.2) z.1,
      continuous_space_map_family hρ hh hc c q⟩)
    (fun _ _ => rfl)
    (fun q s x r => by
      induction x using Quotient.inductionOn with
      | _ a => rcases a with x | u <;> rfl)
    (fun q x => by
      induction x using Quotient.inductionOn with
      | _ a =>
        rcases a with x | u
        · exact congrArg (Space.mk ρ') (Subtype.ext (Prod.ext (h0 _) rfl))
        · rfl)
    (fun q x => by
      induction x using Quotient.inductionOn with
      | _ a =>
        rcases a with x | u
        · exact congrArg (Space.mk ρ') (Subtype.ext (Prod.ext (h1 _) rfl))
        · rfl)

variable (ρ₀ : Γ →* orthogonalGroup (Fin 0) ℝ)

/-- The collapse of `P` to a point, as a map from the Thom spectrum of the bundles `ℝ^q` over
the orbit space of `P` to the Thom spectrum over a point. -/
noncomputable def collapseToPoint : spectrum ρ₀ P true 0 ⟶ spectrum ρ₀ Unit true 0 :=
  spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) (f := fun _ => ()) (fun _ _ => rfl)
    continuous_const true

variable [Subsingleton Γ]

omit [TopologicalSpace P] in
/-- Under a trivial group every map is equivariant. -/
theorem map_smul_id_of_subsingleton {P'' : Type} [MulAction Γ P''] (f : P → P'') (γ : Γ) (p : P) :
    f (γ • p) = (MonoidHom.id Γ) γ • f p := by
  rw [Subsingleton.elim γ 1, one_smul, map_one, one_smul]

/-- For a trivial group and a contractible space `P`, the collapse of `P` to a point induces an
isomorphism of Thom spectra in the homotopy category of spectra. -/
theorem isIso_map_collapseToPoint [ContractibleSpace P] :
    IsIso (SequentialSpectrum.toHomotopyCategory.map (collapseToPoint (P := P) ρ₀)) := by
  obtain ⟨e₀, ⟨H⟩⟩ := id_nullhomotopic P
  let i : spectrum ρ₀ Unit true 0 ⟶ spectrum ρ₀ P true 0 :=
    spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) (f := fun _ => e₀)
      (map_smul_id_of_subsingleton fun _ : Unit => e₀) continuous_const true
  have h1 : i ≫ collapseToPoint ρ₀ = 𝟙 _ := SequentialSpectrum.hom_ext fun q z => by
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  have e0 : (spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) (f := id) (fun _ _ => rfl)
      continuous_id true : spectrum ρ₀ P true 0 ⟶ spectrum ρ₀ P true 0) = 𝟙 _ :=
    SequentialSpectrum.hom_ext fun q z => by
      induction z using Quotient.inductionOn with
      | _ a => rcases a with x | u <;> rfl
  have e1 : (spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) (f := fun _ => e₀)
      (map_smul_id_of_subsingleton fun _ : P => e₀) continuous_const true :
        spectrum ρ₀ P true 0 ⟶ spectrum ρ₀ P true 0) = collapseToPoint ρ₀ ≫ i :=
    SequentialSpectrum.hom_ext fun q z => by
      induction z using Quotient.inductionOn with
      | _ a => rcases a with x | u <;> rfl
  have h2 : SequentialSpectrum.toHomotopyCategory.map (collapseToPoint ρ₀ ≫ i) =
      SequentialSpectrum.toHomotopyCategory.map (𝟙 _) := by
    rw [← e1, ← e0]
    exact (thomSpectrumMapHomotopy (φ := MonoidHom.id Γ) (ρ := ρ₀) (ρ' := ρ₀) (fun _ => rfl)
      (h := fun y => H (y.2, y.1))
      (fun r γ p => map_smul_id_of_subsingleton (fun p => H (r, p)) γ p)
      (H.continuous.comp continuous_swap) (fun _ _ => rfl) continuous_id
      (map_smul_id_of_subsingleton fun _ : P => e₀) continuous_const (fun p => H.apply_zero p)
      (fun p => H.apply_one p) true).eq_in_ho.symm
  exact ⟨SequentialSpectrum.toHomotopyCategory.map i,
    by rw [← Functor.map_comp, h2, CategoryTheory.Functor.map_id],
    by rw [← Functor.map_comp, h1, CategoryTheory.Functor.map_id]⟩

/-- The spectrum `Σ⁰ MTH` of a trivial group `H`, the Thom spectrum of the bundle of rank zero
over the contractible space `EH`, is the sphere spectrum: the two are isomorphic in the homotopy
category of spectra. -/
theorem nonempty_madsenTillmannSuspension_iso_sphereSpectrum {H : Type} [Group H]
    [Subsingleton H] [TopologicalSpace H] (ρ₁ : H →ₜ* orthogonalGroup (Fin 0) ℝ) :
    Nonempty (SequentialSpectrum.toHomotopyCategory.obj
      (SequentialSpectrum.madsenTillmannSuspension ρ₁) ≅
        SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{0}) := by
  have hiso := isIso_map_collapseToPoint (P := MilnorJoin H)
    (ρ₁ : H →* orthogonalGroup (Fin 0) ℝ)
  exact ⟨@asIso _ _ _ _ _ hiso ≪≫
    (pointFundamentalLoops (ρ₁ : H →* orthogonalGroup (Fin 0) ℝ)).iso
      SequentialSpectrum.sphereFundamentalLoops⟩

end SphereSpectrum

section SymmetryType

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H]

/-- The block matrix `diag(1, R)` of this file is the block matrix of the stabilisation of
symmetry types. -/
theorem succDiag_eq_matrix_succDiag (R : Matrix (Fin n) (Fin n) ℝ) :
    succDiag R = Matrix.succDiag R :=
  rfl

/-- The hypothesis on the frames of the stabilisation maps says that the homomorphism
`ρ_{n+1}` restricts to `ρ_n` followed by the embedding `O(n) → O(n + 1)` of the stabilisation
of symmetry types. -/
theorem coe_succEmbedding_eq_succDiag (A : orthogonalGroup (Fin n) ℝ) :
    (Matrix.orthogonalGroup.succEmbedding n A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      succDiag (A : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

/-- The continuous homomorphism `ρ_{n+k} : H_{n+k} → O(n + k)` of a stabilisation of a symmetry
type, from which the spectrum `Σⁿ⁺ᵏ MTH_{n+k}` of Freed–Hopkins is formed. -/
def stabilizationHom {S : SymmetryType n H} (T : S.Stabilization) (k : ℕ) :
    T.group k →ₜ* orthogonalGroup (Fin (n + k)) ℝ :=
  ⟨T.ρ k, T.continuous_ρ k⟩

/-- The stabilisation maps `Σⁿ⁺ᵏ MTH_{n+k} → Σⁿ⁺ᵏ⁺¹ MTH_{n+k+1}` of Freed–Hopkins (7.6), for a
stabilisation of a symmetry type: the map of Thom spectra induced by the inclusion
`H_{n+k} → H_{n+k+1}`, which adds the new coordinate vector to the frames. -/
noncomputable def symmetryTypeStabilization {S : SymmetryType n H} (T : S.Stabilization)
    (k : ℕ) :
    SequentialSpectrum.madsenTillmannSuspension (stabilizationHom T k) ⟶
      SequentialSpectrum.madsenTillmannSuspension (stabilizationHom T (k + 1)) :=
  spectrumStab (ρ := T.ρ k) (ρ' := T.ρ (k + 1)) (φ := T.incl k)
    (fun h => congrArg Subtype.val (T.ρ_incl k h)) (f := MilnorJoin.mapFun (T.incl k))
    (fun γ p => MilnorJoin.mapFun_smul (T.incl k) γ p)
    (MilnorJoin.continuous_mapFun (T.continuous_incl k)) true

/-- The stabilisation map of a stabilisation of a symmetry type is
`[e, A, v] ↦ [i e, (e₀, A), (v, 0)]` on the `q`-th spaces, where `i : EH_{n+k} → EH_{n+k+1}` is
induced by the inclusion of the groups. -/
theorem symmetryTypeStabilization_app_mk {S : SymmetryType n H} (T : S.Stabilization) (k q : ℕ)
    (x : Disc (MilnorJoin (T.group k)) true q (n + k) (n + k)) :
    ∃ y : Disc (MilnorJoin (T.group (k + 1))) true q (n + k + 1) (n + k + 1),
      y.1 = (MilnorJoin.mapFun (T.incl k) x.1.1, consFrame x.1.2.1, cons x.1.2.2 0) ∧
        (symmetryTypeStabilization T k).app q (Space.mk (T.ρ k) x) =
          Space.mk (T.ρ (k + 1)) y :=
  ⟨Disc.stab (MilnorJoin.mapFun (T.incl k)) x, rfl, rfl⟩

/-- In positive dimension there is an orthogonal matrix of determinant `-1`: a reflection. -/
theorem exists_orthogonal_det_neg_one {m : ℕ} (hm : 0 < m) :
    ∃ A : orthogonalGroup (Fin m) ℝ, (A : Matrix (Fin m) (Fin m) ℝ).det = -1 := by
  obtain ⟨d, hd⟩ : ∃ d : Fin m → ℝ, d = Function.update (fun _ => (1 : ℝ)) ⟨0, hm⟩ (-1) :=
    ⟨_, rfl⟩
  have hsq : ∀ i, d i * d i = 1 := by
    intro i
    rw [hd]
    by_cases hi : i = ⟨0, hm⟩
    · simp [hi]
    · simp [Function.update_of_ne hi]
  refine ⟨⟨Matrix.diagonal d, ?_⟩, ?_⟩
  · rw [mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, hsq, Matrix.one_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  · change (Matrix.diagonal d).det = -1
    rw [Matrix.det_diagonal, hd, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp

variable {S : SymmetryType n H} (T : S.Stabilization) (k : ℕ)

/-- The homomorphism `ρ̂_m : Ĥ_m → {±1} × O(m)` of the extended symmetry group of a
stabilisation of a symmetry type, `m = n + k`, as a continuous homomorphism: the datum from which
the spectrum `Σᵐ MTH_m^β` of Freed–Hopkins is formed. -/
def extendedSymmetryHom : T.extendedGroup k →ₜ* ℤˣ × orthogonalGroup (Fin (n + k)) ℝ :=
  ⟨T.extendedHom k, T.continuous_extendedHom k⟩

/-- The sign of the extended symmetry group is onto in positive dimension, so that the extended
group is an extension by `{±1}` of the kernel of the sign. -/
theorem exists_extendedHom_fst_eq_neg_one (hm : 0 < n + k) :
    ∃ γ₀ : T.extendedGroup k, (extendedSymmetryHom T k γ₀).1 = -1 := by
  obtain ⟨A, hA⟩ := exists_orthogonal_det_neg_one hm
  obtain ⟨g, hg⟩ := T.exists_extendedHom_eq k (-1) A (by rw [hA]; simp)
  exact ⟨g, congrArg Prod.fst hg⟩

/-- For the extended symmetry group of a stabilisation of a symmetry type, with its own
universal bundle, every point of `Σᵐ MTH_m^β` other than the base point lies on the sheet
`EĤ_m × {1}`: the underlying spectrum is the Thom spectrum over `EĤ_m / H_m`, a model of
`Σᵐ MTH_m`, as the source states. -/
theorem extended_exists_mk_sheet_one (hm : 0 < n + k) (q : ℕ)
    (z : (GSpectrum.madsenTillmannSuspension (extendedSymmetryHom T k)).space q)
    (hz : z ≠ (GSpectrum.madsenTillmannSuspension (extendedSymmetryHom T k)).base q) :
    ∃ x : Disc (ReflectionJoin (sign (extendedSymmetryHom T k))
        (MonoidHom.id (T.extendedGroup k))) true q (n + k) (n + k),
      x.1.1.2 = 1 ∧ z = Space.mk (rotation (extendedSymmetryHom T k)) x := by
  obtain ⟨γ₀, hγ₀⟩ := exists_extendedHom_fst_eq_neg_one T k hm
  exact madsenTillmannSuspension_exists_mk_sheet_one _ hγ₀ q z hz

/-- For the extended symmetry group of a stabilisation of a symmetry type, the reflection of
`Σᵐ MTH_m^β` has no fixed point other than the base points. -/
theorem extended_act_neg_one_eq_iff (q : ℕ)
    (z : (GSpectrum.madsenTillmannSuspension (extendedSymmetryHom T k)).space q) :
    (GSpectrum.madsenTillmannSuspension (extendedSymmetryHom T k)).act q (-1) z = z ↔
      z = (GSpectrum.madsenTillmannSuspension (extendedSymmetryHom T k)).base q :=
  madsenTillmannSuspension_act_neg_one_eq_iff _ q z

/-- The equivariant lift `Σᵐ MTH_m^β → Σᵐ⁺¹ MTH_{m+1}^β` of the stabilisation maps of
Freed–Hopkins (7.6), for the extended symmetry groups of a stabilisation of a symmetry type,
each with its own universal bundle: the homomorphisms `î_m : Ĥ_m → Ĥ_{m+1}` are compatible with
the signs and with the embedding `O(m) → O(m + 1)`. -/
noncomputable def extendedStabilization :
    GSpectrum.madsenTillmannSuspension (extendedSymmetryHom T k) ⟶
      GSpectrum.madsenTillmannSuspension (extendedSymmetryHom T (k + 1)) :=
  GSpectrum.madsenTillmannSuspensionIn.stabilization
    (φ₁ := ContinuousMonoidHom.id (T.extendedGroup k))
    (φ₂ := ContinuousMonoidHom.id (T.extendedGroup (k + 1))) (T.extendedIncl k)
    ⟨T.extendedIncl k, T.continuous_extendedIncl k⟩ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The stabilisation map of the extended symmetry groups takes only the base point to the
base point. -/
theorem extendedStabilization_app_eq_base_iff (q : ℕ)
    (z : (GSpectrum.madsenTillmannSuspension (extendedSymmetryHom T k)).space q) :
    (extendedStabilization T k).hom.app q z =
        (GSpectrum.madsenTillmannSuspension (extendedSymmetryHom T (k + 1))).base q ↔
      z = (GSpectrum.madsenTillmannSuspension (extendedSymmetryHom T k)).base q :=
  madsenTillmannStabilization_app_eq_base_iff (ρ₁ := extendedSymmetryHom T k)
    (φ₁ := ContinuousMonoidHom.id (T.extendedGroup k)) (ρ₂ := extendedSymmetryHom T (k + 1))
    (φ₂ := ContinuousMonoidHom.id (T.extendedGroup (k + 1))) (T.extendedIncl k)
    ⟨T.extendedIncl k, T.continuous_extendedIncl k⟩ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    z

end SymmetryType

section Kernel

/-- A map of spectra whose maps of spaces have continuous inverses is an isomorphism of
spectra. -/
theorem isIso_of_inverse {X Y : SequentialSpectrum.{0}} (F : X ⟶ Y)
    (G : ∀ q, C(Y.space q, X.space q)) (hGF : ∀ q x, G q (F.app q x) = x)
    (hFG : ∀ q y, F.app q (G q y) = y) : IsIso F := by
  refine ⟨⟨⟨G, fun q => ?_, fun q t y => ?_⟩, ?_, ?_⟩⟩
  · rw [← F.app_base q, hGF]
  · have h := F.app_structMap q t (G q y)
    rw [hFG] at h
    rw [← h, hGF]
  · exact SequentialSpectrum.hom_ext fun q x => hGF q x
  · exact SequentialSpectrum.hom_ext fun q y => hFG q y

/-- The map `p ↦ (f p, 1)` to the sheet `EΓ' × {1}` of `EΓ' × {±1}`. -/
def sheet {Γ Γ' : Type} [Group Γ] [Group Γ'] [TopologicalSpace Γ'] {P : Type} (ε : Γ →* ℤˣ)
    (φ : Γ →* Γ') (f : P → MilnorJoin Γ') (p : P) : ReflectionJoin ε φ :=
  (f p, 1)

/-- The map to the sheet `EΓ' × {1}` is equivariant for a homomorphism `ι : K → Γ` into the
kernel of the sign. -/
theorem sheet_smul {K Γ Γ' : Type} [Group K] [Group Γ] [Group Γ'] [TopologicalSpace Γ'] {P : Type}
    [MulAction K P] (ε : Γ →* ℤˣ) (φ : Γ →* Γ') {ι : K →* Γ} (hι : ∀ k, ε (ι k) = 1)
    {f : P → MilnorJoin Γ'} (hf : ∀ k p, f (k • p) = φ (ι k) • f p) (k : K) (p : P) :
    sheet ε φ f (k • p) = ι k • sheet ε φ f p :=
  Prod.ext (hf k p) ((one_mul (1 : ℤˣ)).symm.trans (congrArg (· * (1 : ℤˣ)) (hι k).symm))

variable {K Γ Γ' : Type} [Group K] [Group Γ] [Group Γ'] [TopologicalSpace Γ'] {m : ℕ}
  {P : Type} [TopologicalSpace P] [MulAction K P]

/-- The action of an element of `Γ` on the disc bundle over `EΓ' × {±1}` is continuous when the
translations of `EΓ'` are. -/
theorem continuous_disc_smul (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin m) ℝ) (φ : Γ →* Γ')
    (hsmul : ∀ g : Γ', Continuous fun e : MilnorJoin Γ' => g • e) {c : Bool} {q n : ℕ} (γ : Γ) :
    Continuous (Disc.smul ρ γ : Disc (ReflectionJoin ε φ) c q n m → _) := by
  have hval : Continuous fun x : Disc (ReflectionJoin ε φ) c q n m => x.1 :=
    continuous_subtype_val
  have h1 : Continuous fun p : ReflectionJoin ε φ => γ • p :=
    ((hsmul (φ γ)).comp continuous_fst).prodMk (continuous_const.mul continuous_snd)
  exact Continuous.subtype_mk ((h1.comp hval.fst).prodMk
    ((hval.snd.fst.matrix_mul continuous_const).prodMk hval.snd.snd)) _

theorem continuous_sheet (ε : Γ →* ℤˣ) (φ : Γ →* Γ') {f : P → MilnorJoin Γ'}
    (hf : Continuous f) : Continuous (sheet ε φ f) :=
  hf.prodMk continuous_const

/-- The Thom spectrum over the orbits of `Γ` on `EΓ' × {±1}` is the Thom spectrum over the
orbits of the kernel of the sign on `EΓ'`: the map of Thom spectra over the inclusion of the
sheet `EΓ' × {1}` is an isomorphism of spectra. Here `Γ` acts on `EΓ' × {±1}` through
`φ : Γ → Γ'` and a homomorphism `ε` onto `{±1}`, and the kernel of `ε` is the image of a group
`K` that acts on a copy `P` of `EΓ'`: every orbit of `Γ` meets the sheet in one orbit of `K`. -/
theorem isIso_spectrumMap_sheet (ε : Γ →* ℤˣ)
    (ρ : Γ →* orthogonalGroup (Fin m) ℝ) (φ : Γ →* Γ') (ι : K →* Γ)
    (ρK : K →* orthogonalGroup (Fin m) ℝ) (hρ : ∀ k, ρ (ι k) = ρK k) (hι : ∀ k, ε (ι k) = 1)
    (hker : ∀ γ, ε γ = 1 → ∃ k, ι k = γ) {γ₀ : Γ} (hγ₀ : ε γ₀ = -1) (f : P ≃ₜ MilnorJoin Γ')
    (hf : ∀ k p, f (k • p) = φ (ι k) • f p)
    (hsmul : ∀ g : Γ', Continuous fun e : MilnorJoin Γ' => g • e) (c : Bool) (n : ℕ) :
    IsIso (spectrumMap (φ := ι) hρ (sheet_smul ε φ hι hf) (continuous_sheet ε φ f.continuous) c :
      spectrum ρK P c n ⟶ spectrum ρ (ReflectionJoin ε φ) c n) := by
  classical
  -- the map to the sheet `EΓ' × {1}`
  let j : P → ReflectionJoin ε φ := sheet ε φ f
  -- the map back to `P`
  let g : ReflectionJoin ε φ → P := fun p => f.symm p.1
  have hgc : Continuous g := f.symm.continuous.comp continuous_fst
  have hg : ∀ k (p : ReflectionJoin ε φ), g (ι k • p) = k • g p := fun k p =>
    f.symm_apply_eq.2 ((hf k _).trans (congrArg (φ (ι k) • ·) (f.apply_symm_apply _))).symm
  have hmap : ∀ {q : ℕ} (k : K) (y : Disc (ReflectionJoin ε φ) c q n m),
      Disc.map g (Disc.smul ρ (ι k) y) = Disc.smul ρK k (Disc.map g y) := by
    intro q k y
    refine Subtype.ext (Prod.ext (hg k _) (Prod.ext ?_ rfl))
    change y.1.2.1 * (ρ (ι k)⁻¹ : Matrix (Fin m) (Fin m) ℝ) =
      y.1.2.1 * (ρK k⁻¹ : Matrix (Fin m) (Fin m) ℝ)
    rw [← map_inv ι, hρ]
  -- the elements that move the sheets to the sheet `EΓ' × {1}`
  let τ : ℤˣ → Γ := fun s => if s = 1 then 1 else γ₀
  have hτ : ∀ s, ε (τ s) = s := by
    intro s
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact (congrArg ε (if_pos rfl)).trans (map_one ε)
    · exact (congrArg ε (if_neg (by decide))).trans hγ₀
  let B : ∀ q : ℕ, Γ → Disc (ReflectionJoin ε φ) c q n m → Space ρK P c n q := fun q γ x =>
    Space.mk ρK (Disc.map g (Disc.smul ρ γ x))
  have hBc : ∀ q γ, Continuous (B q γ) := fun q γ =>
    (continuous_space_mk ρK).comp ((Disc.continuous_map hgc).comp
      (continuous_disc_smul ε ρ φ hsmul γ))
  have hB : ∀ q (δ γ : Γ) (x : Disc (ReflectionJoin ε φ) c q n m), ε δ = 1 →
      B q (δ * γ) x = B q γ x := by
    intro q δ γ x hδ
    obtain ⟨k, rfl⟩ := hker δ hδ
    change Space.mk ρK (Disc.map g (Disc.smul ρ (ι k * γ) x)) = _
    rw [Disc.smul_mul, hmap, Space.mk_smul]
  let back₀ : ∀ q : ℕ, Disc (ReflectionJoin ε φ) c q n m → Space ρK P c n q := fun q x =>
    B q (τ x.1.1.2)⁻¹ x
  have hback₀ : ∀ q (γ : Γ) (x : Disc (ReflectionJoin ε φ) c q n m),
      back₀ q (Disc.smul ρ γ x) = back₀ q x := by
    intro q γ x
    change Space.mk ρK (Disc.map g (Disc.smul ρ (τ (ε γ * x.1.1.2))⁻¹ (Disc.smul ρ γ x))) =
      B q (τ x.1.1.2)⁻¹ x
    rw [← Disc.smul_mul]
    have e : (τ (ε γ * x.1.1.2))⁻¹ * γ =
        ((τ (ε γ * x.1.1.2))⁻¹ * γ * τ x.1.1.2) * (τ x.1.1.2)⁻¹ := by group
    rw [e]
    refine hB q _ _ x ?_
    rw [map_mul, map_mul, map_inv, hτ, hτ, _root_.mul_inv_rev, mul_assoc, mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel]
  have hback₀c : ∀ q, Continuous (back₀ q) := by
    intro q
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    have hs : Continuous fun x : Disc (ReflectionJoin ε φ) c q n m => x.1.1.2 :=
      continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
    have hU : {x : Disc (ReflectionJoin ε φ) c q n m | x.1.1.2 = x₀.1.1.2} ∈ nhds x₀ :=
      ((isOpen_discrete {x₀.1.1.2}).preimage hs).mem_nhds rfl
    refine (hBc q (τ x₀.1.1.2)⁻¹).continuousAt.congr (Filter.eventuallyEq_of_mem hU ?_)
    intro x hx
    change B q (τ x₀.1.1.2)⁻¹ x = B q (τ x.1.1.2)⁻¹ x
    rw [show x.1.1.2 = x₀.1.1.2 from hx]
  let back : ∀ q : ℕ, Space ρ (ReflectionJoin ε φ) c n q → Space ρK P c n q := fun q =>
    Quotient.lift (Sum.elim (back₀ q) fun _ => Space.base ρK) (by
      rintro a b (⟨ha, hb⟩ | ⟨γ, rfl⟩)
      · have key : ∀ a : Disc (ReflectionJoin ε φ) c q n m ⊕ Unit, IsCollapsed a →
            Sum.elim (back₀ q) (fun _ => Space.base ρK) a = Space.base ρK := by
          rintro (x | u) h
          · exact Space.mk_eq_base h
          · rfl
        rw [key a ha, key b hb]
      · rcases a with x | u
        · exact (hback₀ q γ x).symm
        · rfl)
  have hbackc : ∀ q, Continuous (back q) := fun q =>
    Continuous.quotient_lift ((hback₀c q).sumElim continuous_const) _
  refine isIso_of_inverse _ (fun q => ⟨back q, hbackc q⟩) (fun q z => ?_) (fun q z => ?_)
  · induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · change Space.mk ρK (Disc.map g (Disc.smul ρ (τ 1)⁻¹ (Disc.map j x))) = Space.mk ρK x
        have h1 : (τ 1)⁻¹ = 1 := by
          rw [show τ 1 = 1 from if_pos rfl, inv_one]
        rw [h1, Disc.smul_one]
        exact congrArg (Space.mk ρK) (Subtype.ext (Prod.ext (f.symm_apply_apply _) rfl))
      · rfl
  · induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · change Space.mk ρ (Disc.map j (Disc.map g (Disc.smul ρ (τ x.1.1.2)⁻¹ x))) = Space.mk ρ x
        have h2 : (Disc.smul ρ (τ x.1.1.2)⁻¹ x).1.1.2 = 1 := by
          change ε (τ x.1.1.2)⁻¹ * x.1.1.2 = 1
          rw [map_inv, hτ, inv_mul_cancel]
        have h3 : Disc.map j (Disc.map g (Disc.smul ρ (τ x.1.1.2)⁻¹ x)) =
            Disc.smul ρ (τ x.1.1.2)⁻¹ x :=
          Subtype.ext (Prod.ext (Prod.ext (f.apply_symm_apply _) h2.symm) rfl)
        rw [h3, Space.mk_smul]
      · rfl

/-- The Thom spectrum over the orbits of `Γ` on `EΓ' × {±1}` is isomorphic to the Thom spectrum
over the orbits of the kernel of the sign on `EΓ'`. -/
theorem nonempty_iso_spectrum_reflectionJoin (ε : Γ →* ℤˣ)
    (ρ : Γ →* orthogonalGroup (Fin m) ℝ) (φ : Γ →* Γ') (ι : K →* Γ)
    (ρK : K →* orthogonalGroup (Fin m) ℝ) (hρ : ∀ k, ρ (ι k) = ρK k) (hι : ∀ k, ε (ι k) = 1)
    (hker : ∀ γ, ε γ = 1 → ∃ k, ι k = γ) {γ₀ : Γ} (hγ₀ : ε γ₀ = -1) (f : P ≃ₜ MilnorJoin Γ')
    (hf : ∀ k p, f (k • p) = φ (ι k) • f p)
    (hsmul : ∀ g : Γ', Continuous fun e : MilnorJoin Γ' => g • e) (c : Bool) (n : ℕ) :
    Nonempty (spectrum ρK P c n ≅ spectrum ρ (ReflectionJoin ε φ) c n) :=
  have := isIso_spectrumMap_sheet ε ρ φ ι ρK hρ hι hker hγ₀ f hf hsmul c n
  ⟨asIso (spectrumMap (φ := ι) hρ (sheet_smul ε φ hι hf) (continuous_sheet ε φ f.continuous) c)⟩

end Kernel

section Underlying

variable {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] {n : ℕ}
  (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ) (φ : Γ →ₜ* Γ')

/-- The base point of the zeroth space of `Σⁿ MTH^β` is isolated: the bundle `Q_0` has rank
zero, so that the zeroth space is the orbit space `X_0` of `EΓ × {±1} × O(n)` with a base point
added. -/
theorem isOpen_singleton_base_equivariantMadsenTillmannSuspension :
    IsOpen ({(GSpectrum.madsenTillmannSuspension ρ).base 0} :
      Set ((GSpectrum.madsenTillmannSuspension ρ).space 0)) :=
  isOpen_singleton_base_zero (rotation ρ)

/-- The Thom spectrum `Σⁿ MTH` of the kernel `H` of the sign `ε` of a homomorphism
`ρ = (ε, ρ₂) : Γ → {±1} × O(n)`, formed with the universal bundle `EΓ'` of a group `Γ'` on which
`H` acts through `φ : Γ → Γ'`: the Thom spectrum of `ℝⁿ - V` over `EΓ' / H` for the restriction
of `ρ₂` to `H`. -/
noncomputable def kernelSpectrum : SequentialSpectrum.{0} :=
  letI : MulAction (sign ρ).ker (MilnorJoin Γ') :=
    MulAction.compHom (MilnorJoin Γ') (φ.toMonoidHom.comp (sign ρ).ker.subtype)
  spectrum ((rotation ρ).comp (sign ρ).ker.subtype) (MilnorJoin Γ') true n

/-- The point `[e, A, v]` of the `q`-th space of the Thom spectrum of the kernel of the sign:
the orbit of a point `(e, A, v)` of the disc bundle over `EΓ' × V_n(ℝ^{q+n})`. -/
noncomputable def kernelMk (q : ℕ) (x : Disc (MilnorJoin Γ') true q n n) :
    (kernelSpectrum ρ φ).space q :=
  letI : MulAction (sign ρ).ker (MilnorJoin Γ') :=
    MulAction.compHom (MilnorJoin Γ') (φ.toMonoidHom.comp (sign ρ).ker.subtype)
  Space.mk ((rotation ρ).comp (sign ρ).ker.subtype) x

/-- The map `Σⁿ MTH → Σⁿ MTH^β` of Thom spectra over the inclusion of the sheet `EΓ' × {1}`, from
the Thom spectrum of the kernel `H` of the sign to the underlying spectrum of `Σⁿ MTH^β`: on the
`q`-th spaces it is `[e, A, v] ↦ [(e, 1), A, v]`. -/
noncomputable def sheetOne :
    kernelSpectrum ρ φ ⟶ (GSpectrum.madsenTillmannSuspensionIn ρ φ).toSequentialSpectrum :=
  letI : MulAction (sign ρ).ker (MilnorJoin Γ') :=
    MulAction.compHom (MilnorJoin Γ') (φ.toMonoidHom.comp (sign ρ).ker.subtype)
  spectrumMap (φ := (sign ρ).ker.subtype) (ρ := (rotation ρ).comp (sign ρ).ker.subtype)
    (ρ' := rotation ρ) (fun _ => rfl)
    (sheet_smul (sign ρ) φ.toMonoidHom (ι := (sign ρ).ker.subtype) (f := id)
      (fun k => MonoidHom.mem_ker.1 k.2) (fun _ _ => rfl))
    (continuous_sheet (sign ρ) φ.toMonoidHom continuous_id) true

/-- The underlying spectrum of `Σⁿ MTH^β` is `Σⁿ MTH` for the kernel `H` of the sign, when the
sign is onto: the inclusion of the sheet `EΓ' × {1}` is an isomorphism of spectra from the Thom
spectrum of `ℝⁿ - V` over `EΓ' / H`. -/
theorem isIso_sheetOne [ContinuousMul Γ'] {γ₀ : Γ} (hγ₀ : (ρ γ₀).1 = -1) :
    IsIso (sheetOne ρ φ) := by
  let _ : MulAction (sign ρ).ker (MilnorJoin Γ') :=
    MulAction.compHom (MilnorJoin Γ') (φ.toMonoidHom.comp (sign ρ).ker.subtype)
  exact isIso_spectrumMap_sheet (sign ρ) (rotation ρ) φ.toMonoidHom
    (sign ρ).ker.subtype _ (fun _ => rfl) (fun k => MonoidHom.mem_ker.1 k.2)
    (fun γ h => ⟨⟨γ, MonoidHom.mem_ker.2 h⟩, rfl⟩) hγ₀ (Homeomorph.refl _) (fun _ _ => rfl)
    (fun g => continuous_const_smul g) true n

/-- The inclusion of the sheet `EΓ' × {1}` is `[e, A, v] ↦ [(e, 1), A, v]` on the `q`-th
spaces. -/
theorem sheetOne_app_kernelMk (q : ℕ) (x : Disc (MilnorJoin Γ') true q n n) :
    ∃ y : Disc (ReflectionJoin (sign ρ) φ.toMonoidHom) true q n n,
      y.1 = ((x.1.1, 1), x.1.2) ∧
        (sheetOne ρ φ).app q (kernelMk ρ φ q x) = Space.mk (rotation ρ) y :=
  ⟨Disc.map (sheet (sign ρ) φ.toMonoidHom id) x, rfl, rfl⟩

/-- The underlying spectrum of `Σⁿ MTH^β` is `Σⁿ MTH` for the kernel `H` of the sign, when the
sign is onto: it is isomorphic to the Thom spectrum of `ℝⁿ - V` over `EΓ' / H`. -/
theorem nonempty_iso_kernelSpectrum [ContinuousMul Γ'] {γ₀ : Γ} (hγ₀ : (ρ γ₀).1 = -1) :
    Nonempty (kernelSpectrum ρ φ ≅
      (GSpectrum.madsenTillmannSuspensionIn ρ φ).toSequentialSpectrum) :=
  have := isIso_sheetOne ρ φ hγ₀
  ⟨asIso (sheetOne ρ φ)⟩

/-- The underlying spectrum of `Σⁿ MTH^β` is `Σⁿ MTH` for the kernel `H` of the sign, when the
sign is onto: the inclusion `[e, A, v] ↦ [(e, 1), A, v]` of the sheet `EΓ × {1}` is an
isomorphism of spectra from the Thom spectrum of `ℝⁿ - V` over `EΓ / H`, the Grassmannian model
of `Σⁿ MTH` in which the contractible free `H`-space is `EΓ`. -/
theorem exists_iso_kernelSpectrum_madsenTillmannSuspension [ContinuousMul Γ] {γ₀ : Γ}
    (hγ₀ : (ρ γ₀).1 = -1) :
    ∃ e : kernelSpectrum ρ (ContinuousMonoidHom.id Γ) ≅
        (GSpectrum.madsenTillmannSuspension ρ).toSequentialSpectrum,
      ∀ (q : ℕ) (x : Disc (MilnorJoin Γ) true q n n),
        ∃ y : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n,
          y.1 = ((x.1.1, 1), x.1.2) ∧
            e.hom.app q (kernelMk ρ (ContinuousMonoidHom.id Γ) q x) = Space.mk (rotation ρ) y :=
  have := isIso_sheetOne ρ (ContinuousMonoidHom.id Γ) hγ₀
  ⟨(asIso (sheetOne ρ (ContinuousMonoidHom.id Γ)) : kernelSpectrum ρ (ContinuousMonoidHom.id Γ) ≅
      (GSpectrum.madsenTillmannSuspensionIn ρ (ContinuousMonoidHom.id Γ)).toSequentialSpectrum),
    fun q x => sheetOne_app_kernelMk ρ (ContinuousMonoidHom.id Γ) q x⟩

/-- The restriction of `ρ₂` to the kernel `H` of the sign of a continuous homomorphism
`ρ = (ε, ρ₂) : Γ → {±1} × O(n)`: the continuous homomorphism `H → O(n)` of the group `H` of
which `Γ` is an extension by `{±1}`. -/
def kernelRotation : (sign ρ).ker →ₜ* orthogonalGroup (Fin n) ℝ :=
  ⟨(rotation ρ).comp (sign ρ).ker.subtype,
    (continuous_snd.comp ρ.continuous_toFun).comp continuous_subtype_val⟩

/-- The spectrum `Σⁿ MTH` of the kernel `H` of the sign, with the restriction of `ρ₂`, maps to
the underlying spectrum of `Σⁿ MTH^β`: the inclusion of `H` in `Γ` maps `EH` to `EΓ`, and the
map of spectra is `[e, A, v] ↦ [(e, 1), A, v]` on the `q`-th spaces, injective on every space.
It is the map of the Thom spectra of `ℝⁿ - V` over the map `EH / H → EΓ / H` between two models
of `BH`, followed by the isomorphism of `exists_iso_kernelSpectrum_madsenTillmannSuspension`. -/
theorem exists_hom_madsenTillmannSuspension_kernel :
    ∃ F : SequentialSpectrum.madsenTillmannSuspension (kernelRotation ρ) ⟶
        (GSpectrum.madsenTillmannSuspension ρ).toSequentialSpectrum,
      (∀ (q : ℕ) (x : Disc (MilnorJoin (sign ρ).ker) true q n n),
        ∃ y : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n,
          y.1 = ((MilnorJoin.mapFun (sign ρ).ker.subtype x.1.1, 1), x.1.2) ∧
            F.app q (Space.mk (kernelRotation ρ : (sign ρ).ker →* orthogonalGroup (Fin n) ℝ) x) =
              Space.mk (rotation ρ) y) ∧
        ∀ q, Function.Injective (F.app q) := by
  let ι : (sign ρ).ker →* Γ := (sign ρ).ker.subtype
  let j : MilnorJoin (sign ρ).ker → ReflectionJoin (sign ρ) (MonoidHom.id Γ) :=
    sheet (sign ρ) (MonoidHom.id Γ) (MilnorJoin.mapFun ι)
  have hj : ∀ (k : (sign ρ).ker) (p : MilnorJoin (sign ρ).ker), j (k • p) = ι k • j p :=
    sheet_smul (sign ρ) (MonoidHom.id Γ) (ι := ι) (fun k => MonoidHom.mem_ker.1 k.2)
      (fun k p => MilnorJoin.mapFun_smul ι k p)
  have hjc : Continuous j :=
    continuous_sheet (sign ρ) (MonoidHom.id Γ) (MilnorJoin.continuous_mapFun continuous_subtype_val)
  refine ⟨spectrumMap (φ := ι) (ρ := (kernelRotation ρ : (sign ρ).ker →* orthogonalGroup (Fin n) ℝ))
    (ρ' := rotation ρ) (fun _ => rfl) hj hjc true, fun q x => ⟨Disc.map j x, rfl, rfl⟩,
    fun q z w h => ?_⟩
  rcases space_eq_base_or_eq_mk _ z with rfl | ⟨x, rfl⟩ <;>
    rcases space_eq_base_or_eq_mk _ w with rfl | ⟨y, rfl⟩
  · rfl
  · have hy : (Disc.map j y).1.2.2 ⬝ᵥ (Disc.map j y).1.2.2 = 1 :=
      (space_mk_eq_base_iff (rotation ρ) (Disc.map j y)).1 h.symm
    exact (Space.mk_eq_base (x := y) hy).symm
  · have hx : (Disc.map j x).1.2.2 ⬝ᵥ (Disc.map j x).1.2.2 = 1 :=
      (space_mk_eq_base_iff (rotation ρ) (Disc.map j x)).1 h
    exact Space.mk_eq_base (x := x) hx
  · rcases (space_mk_eq_mk_iff (rotation ρ) (Disc.map j x) (Disc.map j y)).1 h with
      ⟨hx, hy⟩ | ⟨γ, hγ⟩
    · exact (space_mk_eq_mk_iff _ x y).2 (Or.inl ⟨hx, hy⟩)
    · have h1 : γ • j x.1.1 = j y.1.1 :=
        congrArg (fun d : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n => d.1.1) hγ
      have hε : sign ρ γ = 1 := by
        have h2 : sign ρ γ * 1 = 1 := congrArg Prod.snd h1
        rwa [mul_one] at h2
      let k : (sign ρ).ker := ⟨γ, MonoidHom.mem_ker.2 hε⟩
      refine (space_mk_eq_mk_iff _ x y).2 (Or.inr ⟨k, Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩)
      · exact MilnorJoin.mapFun_injective (φ := ι) Subtype.val_injective
          ((MilnorJoin.mapFun_smul ι k x.1.1).trans (congrArg Prod.fst h1))
      · exact congrArg
          (fun d : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n => d.1.2.1) hγ
      · exact congrArg
          (fun d : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n => d.1.2.2) hγ

/-- The underlying spectrum of `Σⁿ MTH^β` is the spectrum `Σⁿ MTH` of the kernel of the sign:
when the extension `Γ` of a group `K` by `{±1}` has a retraction `φ : Γ → K` (which is used to
form the universal bundle), the underlying spectrum of `Σⁿ MTH^β` is isomorphic to the spectrum
`Σⁿ MTK` of the restriction of `ρ₂` to `K`. -/
theorem nonempty_iso_madsenTillmannSuspension_of_retraction {K : Type} [Group K]
    [TopologicalSpace K] [ContinuousMul K] (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ)
    (φ : Γ →ₜ* K) (ι : K →* Γ) (ρK : K →ₜ* orthogonalGroup (Fin n) ℝ)
    (hρ : ∀ k, (ρ (ι k)).2 = ρK k) (hι : ∀ k, (ρ (ι k)).1 = 1) (hφι : ∀ k, φ (ι k) = k)
    (hker : ∀ γ, (ρ γ).1 = 1 → ι (φ γ) = γ) {γ₀ : Γ} (hγ₀ : (ρ γ₀).1 = -1) :
    Nonempty (SequentialSpectrum.madsenTillmannSuspension ρK ≅
      (GSpectrum.madsenTillmannSuspensionIn ρ φ).toSequentialSpectrum) :=
  nonempty_iso_spectrum_reflectionJoin (sign ρ) (rotation ρ) φ.toMonoidHom ι
    (ρK : K →* orthogonalGroup (Fin n) ℝ) hρ hι (fun γ h => ⟨φ γ, hker γ h⟩) hγ₀
    (Homeomorph.refl _) (fun k p => congrArg (· • p) (hφι k).symm)
    (fun g => continuous_const_smul g) true n

end Underlying

section Product

variable {K : Type} [Group K] [TopologicalSpace K] {n : ℕ}
  (ρK : K →ₜ* orthogonalGroup (Fin n) ℝ)

/-- The product extension `{±1} × K` of a group `K` with a homomorphism `ρ_K : K → O(n)`, with
the homomorphism `(s, k) ↦ (s, ρ_K k)` to `{±1} × O(n)`: the extension of `K = O(n)` that
defines the reflection structure of unoriented manifolds. -/
def prodSign : ℤˣ × K →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ :=
  (ContinuousMonoidHom.id ℤˣ).prodMap ρK

/-- For the product extension `{±1} × K`, the underlying spectrum of `Σⁿ MTK^β` is `Σⁿ MTK`. -/
theorem nonempty_iso_madsenTillmannSuspension_prodSign [ContinuousMul K] :
    Nonempty (SequentialSpectrum.madsenTillmannSuspension ρK ≅
      (GSpectrum.madsenTillmannSuspensionIn (prodSign ρK)
        (ContinuousMonoidHom.snd ℤˣ K)).toSequentialSpectrum) :=
  nonempty_iso_madsenTillmannSuspension_of_retraction (prodSign ρK)
    (ContinuousMonoidHom.snd ℤˣ K) (MonoidHom.inr ℤˣ K) ρK (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ h => Prod.ext h.symm rfl) (γ₀ := (-1, 1)) rfl

/-- For the product extension `{±1} × K` the reflection of `Σⁿ MTK^β` is the identity: the
element `(-1, 1)` acts trivially on `EK` and on the frames. -/
theorem prodSign_act (q : ℕ) (g : ℤˣ)
    (z : (GSpectrum.madsenTillmannSuspensionIn (prodSign ρK)
      (ContinuousMonoidHom.snd ℤˣ K)).space q) :
    (GSpectrum.madsenTillmannSuspensionIn (prodSign ρK)
      (ContinuousMonoidHom.snd ℤˣ K)).act q g z = z := by
  rcases space_eq_base_or_eq_mk (rotation (prodSign ρK)) z with rfl | ⟨x, rfl⟩
  · exact (GSpectrum.madsenTillmannSuspensionIn (prodSign ρK)
      (ContinuousMonoidHom.snd ℤˣ K)).act_base q g
  · have h : Disc.map (ReflectionJoin.translate (sign (prodSign ρK))
        (ContinuousMonoidHom.snd ℤˣ K).toMonoidHom g) x =
          Disc.smul (rotation (prodSign ρK)) (g, 1) x := by
      refine Subtype.ext ?_
      rw [disc_smul_val]
      refine Prod.ext (Prod.ext (one_smul K x.1.1.1).symm rfl) (Prod.ext ?_ rfl)
      change x.1.2.1 = x.1.2.1 * ((ρK 1)⁻¹ : orthogonalGroup (Fin n) ℝ).1
      rw [map_one, inv_one]
      exact (Matrix.mul_one _).symm
    exact (congrArg (Space.mk (rotation (prodSign ρK))) h).trans (Space.mk_smul _ _)

end Product

section UnderlyingStabilization

variable {n : ℕ} {Γ₁ Γ₁' Γ₂ Γ₂' : Type} [Group Γ₁] [TopologicalSpace Γ₁] [Group Γ₁']
  [TopologicalSpace Γ₁'] [Group Γ₂] [TopologicalSpace Γ₂] [Group Γ₂'] [TopologicalSpace Γ₂']
  {ρ₁ : Γ₁ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ} {φ₁ : Γ₁ →ₜ* Γ₁'}
  {ρ₂ : Γ₂ →ₜ* ℤˣ × orthogonalGroup (Fin (n + 1)) ℝ} {φ₂ : Γ₂ →ₜ* Γ₂'}
  (ι : Γ₁ →* Γ₂) (ι' : Γ₁' →ₜ* Γ₂') (hφ : ∀ γ, φ₂ (ι γ) = ι' (φ₁ γ))
  (hε : ∀ γ, (ρ₂ (ι γ)).1 = (ρ₁ γ).1)
  (hρ : ∀ γ, ((ρ₂ (ι γ)).2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ₁ γ).2)

/-- A homomorphism of the extended groups that is compatible with the signs restricts to a
homomorphism `H_n → H_{n+1}` of the kernels of the signs. -/
def kernelHom : (sign ρ₁).ker →* (sign ρ₂).ker :=
  (ι.comp (sign ρ₁).ker.subtype).codRestrict _ fun k =>
    MonoidHom.mem_ker.2 ((hε k).trans (MonoidHom.mem_ker.1 k.2))

/-- The stabilisation map `Σⁿ MTH_n → Σⁿ⁺¹ MTH_{n+1}` of the Thom spectra of the kernels of the
signs, induced by the restriction `H_n → H_{n+1}` of `ι`: the non-equivariant stabilisation map
of Freed–Hopkins (7.6), in the model formed with the universal bundles of `Γ₁'` and `Γ₂'`. -/
noncomputable def kernelStabilization : kernelSpectrum ρ₁ φ₁ ⟶ kernelSpectrum ρ₂ φ₂ :=
  letI : MulAction (sign ρ₁).ker (MilnorJoin Γ₁') :=
    MulAction.compHom (MilnorJoin Γ₁') (φ₁.toMonoidHom.comp (sign ρ₁).ker.subtype)
  letI : MulAction (sign ρ₂).ker (MilnorJoin Γ₂') :=
    MulAction.compHom (MilnorJoin Γ₂') (φ₂.toMonoidHom.comp (sign ρ₂).ker.subtype)
  spectrumStab (ρ := (rotation ρ₁).comp (sign ρ₁).ker.subtype)
    (ρ' := (rotation ρ₂).comp (sign ρ₂).ker.subtype) (φ := kernelHom ι hε) (fun k => hρ k)
    (f := MilnorJoin.mapFun ι'.toMonoidHom)
    (fun k p => (MilnorJoin.mapFun_smul ι'.toMonoidHom (φ₁ k) p).trans
      (congrArg (· • MilnorJoin.mapFun ι'.toMonoidHom p) (hφ k).symm))
    (MilnorJoin.continuous_mapFun ι'.continuous_toFun) true

/-- The stabilisation map of the Thom spectra of the kernels is
`[e, A, v] ↦ [ι' e, (e₀, A), (v, 0)]` on the `q`-th spaces. -/
theorem kernelStabilization_app_kernelMk (q : ℕ) (x : Disc (MilnorJoin Γ₁') true q n n) :
    ∃ y : Disc (MilnorJoin Γ₂') true q (n + 1) (n + 1),
      y.1 = (MilnorJoin.mapFun ι'.toMonoidHom x.1.1, consFrame x.1.2.1, cons x.1.2.2 0) ∧
        (kernelStabilization ι ι' hφ hε hρ).app q (kernelMk ρ₁ φ₁ q x) = kernelMk ρ₂ φ₂ q y :=
  ⟨Disc.stab (MilnorJoin.mapFun ι'.toMonoidHom) x, rfl, rfl⟩

/-- The underlying maps of the equivariant stabilisation maps are the stabilisation maps: under
the inclusions of the sheets `EΓ' × {1}`, which identify the Thom spectra `Σⁿ MTH_n` of the
kernels of the signs with the underlying spectra of `Σⁿ MTH_n^β`, the map of spectra that
underlies `Σⁿ MTH_n^β → Σⁿ⁺¹ MTH_{n+1}^β` is the stabilisation map
`Σⁿ MTH_n → Σⁿ⁺¹ MTH_{n+1}`. -/
theorem sheetOne_comp_madsenTillmannStabilization :
    sheetOne ρ₁ φ₁ ≫ (GSpectrum.madsenTillmannSuspensionIn.stabilization ι ι' hφ hε hρ).hom =
      kernelStabilization ι ι' hφ hε hρ ≫ sheetOne ρ₂ φ₂ := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · rfl
    · rfl

end UnderlyingStabilization

section ProductStabilization

variable {K : Type} [Group K] [TopologicalSpace K] {n : ℕ}
  (ρK : K →ₜ* orthogonalGroup (Fin n) ℝ)

/-- For the product extension `{±1} × K`, the map `Σⁿ MTK → Σⁿ MTK^β` of Thom spectra over the
inclusion of the sheet `EK × {1}`: on the `q`-th spaces it is `[e, A, v] ↦ [(e, 1), A, v]`. -/
noncomputable def prodSheetOne :
    SequentialSpectrum.madsenTillmannSuspension ρK ⟶
      (GSpectrum.madsenTillmannSuspensionIn (prodSign ρK)
        (ContinuousMonoidHom.snd ℤˣ K)).toSequentialSpectrum :=
  spectrumMap (φ := MonoidHom.inr ℤˣ K) (ρ := (ρK : K →* orthogonalGroup (Fin n) ℝ))
    (ρ' := rotation (prodSign ρK)) (fun _ => rfl)
    (sheet_smul (sign (prodSign ρK)) (ContinuousMonoidHom.snd ℤˣ K).toMonoidHom
      (ι := MonoidHom.inr ℤˣ K) (f := id) (fun _ => rfl) (fun _ _ => rfl))
    (continuous_sheet _ _ continuous_id) true

/-- For the product extension `{±1} × K`, the inclusion of the sheet `EK × {1}` is an
isomorphism of spectra from `Σⁿ MTK` to the underlying spectrum of `Σⁿ MTK^β`. -/
theorem isIso_prodSheetOne [ContinuousMul K] : IsIso (prodSheetOne ρK) :=
  isIso_spectrumMap_sheet (sign (prodSign ρK)) (rotation (prodSign ρK))
    (ContinuousMonoidHom.snd ℤˣ K).toMonoidHom (MonoidHom.inr ℤˣ K)
    (ρK : K →* orthogonalGroup (Fin n) ℝ) (fun _ => rfl) (fun _ => rfl)
    (fun γ h => ⟨γ.2, Prod.ext (show (1 : ℤˣ) = γ.1 from h.symm) rfl⟩) (γ₀ := (-1, 1)) rfl
    (Homeomorph.refl _) (fun _ _ => rfl) (fun g => continuous_const_smul g) true n

variable {K₂ : Type} [Group K₂] [TopologicalSpace K₂]
  (ρ₂ : K₂ →ₜ* orthogonalGroup (Fin (n + 1)) ℝ) (i : K →ₜ* K₂)
  (hi : ∀ k, ((ρ₂ (i k) : orthogonalGroup (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρK k))

/-- The stabilisation map `Σⁿ MTK_n → Σⁿ⁺¹ MTK_{n+1}` of Freed–Hopkins (7.6), for a continuous
homomorphism `i : K_n → K_{n+1}` with `ρ_{n+1} (i k) = diag(1, ρ_n k)`: the map of Thom spectra
`[e, A, v] ↦ [i e, (e₀, A), (v, 0)]`. -/
noncomputable def sequentialStabilization :
    SequentialSpectrum.madsenTillmannSuspension ρK ⟶
      SequentialSpectrum.madsenTillmannSuspension ρ₂ :=
  spectrumStab (ρ := (ρK : K →* orthogonalGroup (Fin n) ℝ))
    (ρ' := (ρ₂ : K₂ →* orthogonalGroup (Fin (n + 1)) ℝ)) (φ := i.toMonoidHom) hi
    (f := MilnorJoin.mapFun i.toMonoidHom) (fun γ p => MilnorJoin.mapFun_smul i.toMonoidHom γ p)
    (MilnorJoin.continuous_mapFun i.continuous_toFun) true

/-- The stabilisation map is `[e, A, v] ↦ [i e, (e₀, A), (v, 0)]` on the `q`-th spaces. -/
theorem sequentialStabilization_app_mk (q : ℕ) (x : Disc (MilnorJoin K) true q n n) :
    ∃ y : Disc (MilnorJoin K₂) true q (n + 1) (n + 1),
      y.1 = (MilnorJoin.mapFun i.toMonoidHom x.1.1, consFrame x.1.2.1, cons x.1.2.2 0) ∧
        (sequentialStabilization ρK ρ₂ i hi).app q
            (Space.mk (ρK : K →* orthogonalGroup (Fin n) ℝ) x) =
          Space.mk (ρ₂ : K₂ →* orthogonalGroup (Fin (n + 1)) ℝ) y :=
  ⟨Disc.stab (MilnorJoin.mapFun i.toMonoidHom) x, rfl, rfl⟩

/-- The stabilisation maps of a stabilisation of a symmetry type are the stabilisation maps of
the inclusions `H_{n+k} → H_{n+k+1}`. -/
theorem symmetryTypeStabilization_eq {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType m H} (T : S.Stabilization) (k : ℕ) :
    symmetryTypeStabilization T k =
      sequentialStabilization (stabilizationHom T k)
        (stabilizationHom T (k + 1)) ⟨T.incl k, T.continuous_incl k⟩
        (fun h => congrArg Subtype.val (T.ρ_incl k h)) :=
  rfl

/-- For the product extensions `{±1} × K_n`, the underlying map of the equivariant stabilisation
map `Σⁿ MTK_n^β → Σⁿ⁺¹ MTK_{n+1}^β` is the stabilisation map `Σⁿ MTK_n → Σⁿ⁺¹ MTK_{n+1}`, under
the isomorphisms of `Σⁿ MTK_n` with the underlying spectra. -/
theorem prodSheetOne_comp_madsenTillmannStabilization :
    prodSheetOne ρK ≫ (GSpectrum.madsenTillmannSuspensionIn.stabilization (ρ₁ := prodSign ρK)
        (φ₁ := ContinuousMonoidHom.snd ℤˣ K) (ρ₂ := prodSign ρ₂)
        (φ₂ := ContinuousMonoidHom.snd ℤˣ K₂) ((MonoidHom.id ℤˣ).prodMap i.toMonoidHom) i
        (fun _ => rfl) (fun _ => rfl) (fun γ => hi γ.2)).hom =
      sequentialStabilization ρK ρ₂ i hi ≫ prodSheetOne ρ₂ := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · rfl
    · rfl

end ProductStabilization

section Orthogonal

/-- The determinant of an orthogonal matrix is `1` or `-1`. -/
theorem det_orthogonal_eq_one_or (n : ℕ) (A : orthogonalGroup (Fin n) ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (A : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h : (A : Matrix (Fin n) (Fin n) ℝ).det * (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    have h1 := congrArg Matrix.det ((mem_orthogonalGroup_iff' (Fin n) ℝ).1 A.2)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  exact mul_self_eq_one_iff.1 h

/-- The determinant of orthogonal matrices as a homomorphism `O(n) → {±1}`. -/
noncomputable def detSign (n : ℕ) : orthogonalGroup (Fin n) ℝ →* ℤˣ where
  toFun A := if (A : Matrix (Fin n) (Fin n) ℝ).det = 1 then 1 else -1
  map_one' := by simp
  map_mul' A B := by
    have hAB : ((A * B : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det =
        (A : Matrix (Fin n) (Fin n) ℝ).det * (B : Matrix (Fin n) (Fin n) ℝ).det :=
      Matrix.det_mul _ _
    rw [hAB]
    rcases det_orthogonal_eq_one_or n A with hA | hA <;>
      rcases det_orthogonal_eq_one_or n B with hB | hB <;> rw [hA, hB] <;> norm_num

theorem detSign_eq_one_iff (n : ℕ) (A : orthogonalGroup (Fin n) ℝ) :
    detSign n A = 1 ↔ (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  change (if (A : Matrix (Fin n) (Fin n) ℝ).det = 1 then (1 : ℤˣ) else -1) = 1 ↔ _
  by_cases h : (A : Matrix (Fin n) (Fin n) ℝ).det = 1
  · simp [h]
  · simp only [h, iff_false]
    decide

theorem continuous_detSign (n : ℕ) : Continuous (detSign n) := by
  have hdet : Continuous fun A : orthogonalGroup (Fin n) ℝ =>
      (A : Matrix (Fin n) (Fin n) ℝ).det := continuous_subtype_val.matrix_det
  refine continuous_discrete_rng.2 fun u => ?_
  rcases Int.units_eq_one_or u with rfl | rfl
  · have e : detSign n ⁻¹' {1} =
        {A : orthogonalGroup (Fin n) ℝ | 0 < (A : Matrix (Fin n) (Fin n) ℝ).det} := by
      ext A
      rw [Set.mem_preimage, Set.mem_singleton_iff, detSign_eq_one_iff, Set.mem_ofPred_eq]
      rcases det_orthogonal_eq_one_or n A with hA | hA <;> rw [hA] <;> norm_num
    rw [e]
    exact isOpen_lt continuous_const hdet
  · have e : detSign n ⁻¹' {-1} =
        {A : orthogonalGroup (Fin n) ℝ | (A : Matrix (Fin n) (Fin n) ℝ).det < 0} := by
      ext A
      have h1 : detSign n A = -1 ↔ ¬ detSign n A = 1 := by
        rcases Int.units_eq_one_or (detSign n A) with h | h <;> rw [h] <;> decide
      rw [Set.mem_preimage, Set.mem_singleton_iff, h1, detSign_eq_one_iff, Set.mem_ofPred_eq]
      rcases det_orthogonal_eq_one_or n A with hA | hA <;> rw [hA] <;> norm_num
    rw [e]
    exact isOpen_lt hdet continuous_const

/-- The homomorphism `A ↦ (det A, A)` of `O(n)` to `{±1} × O(n)`: the orthogonal group as an
extension of `SO(n)` by `{±1}`, which defines the reflection structure of oriented manifolds
(reversal of the orientation). -/
noncomputable def orthogonalDet (n : ℕ) :
    orthogonalGroup (Fin n) ℝ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ :=
  ⟨(detSign n).prod (MonoidHom.id _), (continuous_detSign n).prodMk continuous_id⟩

/-- The kernel of the sign of `O(n) → {±1} × O(n)` is the special orthogonal group. -/
theorem orthogonalDet_fst_eq_one_iff (n : ℕ) (A : orthogonalGroup (Fin n) ℝ) :
    (orthogonalDet n A).1 = 1 ↔ (A : Matrix (Fin n) (Fin n) ℝ) ∈ specialOrthogonalGroup (Fin n) ℝ :=
  (detSign_eq_one_iff n A).trans
    ⟨fun h => mem_specialOrthogonalGroup_iff.2 ⟨A.2, h⟩,
      fun h => (mem_specialOrthogonalGroup_iff.1 h).2⟩

/-- In positive dimension the sign of `O(n) → {±1} × O(n)` is onto: a reflection has sign
`-1`. -/
theorem exists_orthogonalDet_fst_eq_neg_one {n : ℕ} (hn : 0 < n) :
    ∃ R : orthogonalGroup (Fin n) ℝ, (orthogonalDet n R).1 = -1 := by
  obtain ⟨R, hR⟩ := exists_orthogonal_det_neg_one hn
  refine ⟨R, ?_⟩
  have h1 : ¬ (orthogonalDet n R).1 = 1 := by
    change ¬ detSign n R = 1
    rw [detSign_eq_one_iff, hR]
    norm_num
  rcases Int.units_eq_one_or (orthogonalDet n R).1 with h | h
  · exact absurd h h1
  · exact h

/-- The spectrum `Σⁿ MTSO_n^β` of oriented manifolds, for the extension `O(n)` of `SO(n)`: its
underlying spectrum is the Thom spectrum `Σⁿ MTSO_n` over `EO(n) / SO(n)`. -/
theorem nonempty_iso_kernelSpectrum_orthogonalDet {n : ℕ} (hn : 0 < n) :
    Nonempty (kernelSpectrum (orthogonalDet n) (ContinuousMonoidHom.id _) ≅
      (GSpectrum.madsenTillmannSuspension (orthogonalDet n)).toSequentialSpectrum) := by
  obtain ⟨R, hR⟩ := exists_orthogonalDet_fst_eq_neg_one hn
  exact nonempty_iso_kernelSpectrum _ _ hR

/-- The reflection of `Σⁿ MTSO_n^β` is the action of a reflection `R` of `ℝⁿ` on `EO(n) / SO(n)`
and on the frames: `[(e, s), A, v] ↦ [(R e, s), A R⁻¹, v]`. It reverses the orientation of the
bundle `V`. -/
theorem orthogonalDet_act_neg_one_mk {n : ℕ} (q : ℕ) {R : orthogonalGroup (Fin n) ℝ}
    (hR : (orthogonalDet n R).1 = -1)
    (x : Disc (ReflectionJoin (sign (orthogonalDet n))
      (MonoidHom.id (orthogonalGroup (Fin n) ℝ))) true q n n) :
    ∃ y : Disc (ReflectionJoin (sign (orthogonalDet n))
        (MonoidHom.id (orthogonalGroup (Fin n) ℝ))) true q n n,
      y.1 = ((R • x.1.1.1, x.1.1.2), x.1.2.1 * (R⁻¹ : orthogonalGroup (Fin n) ℝ).1, x.1.2.2) ∧
        (GSpectrum.madsenTillmannSuspension (orthogonalDet n)).act q (-1)
          (Space.mk (rotation (orthogonalDet n)) x) = Space.mk (rotation (orthogonalDet n)) y :=
  madsenTillmannSuspension_act_neg_one_mk (orthogonalDet n) q hR x

/-- The reflection of `Σⁿ MTSO_n^β` has no fixed point other than the base points. -/
theorem orthogonalDet_act_neg_one_eq_iff (n q : ℕ)
    (z : (GSpectrum.madsenTillmannSuspension (orthogonalDet n)).space q) :
    (GSpectrum.madsenTillmannSuspension (orthogonalDet n)).act q (-1) z = z ↔
      z = (GSpectrum.madsenTillmannSuspension (orthogonalDet n)).base q :=
  madsenTillmannSuspension_act_neg_one_eq_iff (orthogonalDet n) q z

end Orthogonal

section Examples

/-- The spectrum `MTO_0` of Freed–Hopkins, Remark 7.5, for the identity of `O(0)`: its group
`π_0`, the integers according to the remark, is not trivial. -/
theorem nontrivial_homotopyGroup_zero_orthogonal_zero :
    Nontrivial ((SequentialSpectrum.madsenTillmannSuspension
      (ContinuousMonoidHom.id (orthogonalGroup (Fin 0) ℝ))).homotopyGroup 0) :=
  nontrivial_homotopyGroup_zero_madsenTillmannSuspension _

/-- The spectrum `MTO_0` is the sphere spectrum: the two are isomorphic in the homotopy category
of spectra. -/
theorem nonempty_iso_sphereSpectrum_orthogonal_zero :
    Nonempty (SequentialSpectrum.toHomotopyCategory.obj
      (SequentialSpectrum.madsenTillmannSuspension
        (ContinuousMonoidHom.id (orthogonalGroup (Fin 0) ℝ))) ≅
          SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{0}) :=
  have : Subsingleton (orthogonalGroup (Fin 0) ℝ) :=
    ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  nonempty_madsenTillmannSuspension_iso_sphereSpectrum _

/-- The homotopy groups of `MTO_0` are the stable homotopy groups of spheres; in degree zero
this is the isomorphism `π_0 MTO_0 ≅ ℤ` of Freed–Hopkins, Remark 7.5. -/
theorem nonempty_mulEquiv_homotopyGroup_orthogonal_zero (k : ℤ) :
    Nonempty ((SequentialSpectrum.madsenTillmannSuspension
      (ContinuousMonoidHom.id (orthogonalGroup (Fin 0) ℝ))).homotopyGroup k ≃*
        SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup k) :=
  nonempty_iso_sphereSpectrum_orthogonal_zero.map fun e =>
    SequentialSpectrum.homotopyGroupMulEquivOfIso e k

/-- The spectrum `Σ¹ MTO_1`, for the identity of `O(1)`: the space `X_0 = (EO(1) × O(1)) / O(1)`,
a copy of the contractible space `EO(1)`, is path connected. -/
theorem joined_zero_orthogonal_one
    (z z' : (SequentialSpectrum.madsenTillmannSuspension
      (ContinuousMonoidHom.id (orthogonalGroup (Fin 1) ℝ))).space 0)
    (hz : z ≠ (SequentialSpectrum.madsenTillmannSuspension
      (ContinuousMonoidHom.id (orthogonalGroup (Fin 1) ℝ))).base 0)
    (hz' : z' ≠ (SequentialSpectrum.madsenTillmannSuspension
      (ContinuousMonoidHom.id (orthogonalGroup (Fin 1) ℝ))).base 0) : Joined z z' := by
  refine madsenTillmannSuspension_joined_zero_one _ (h₀ := -1) ?_ z z' hz hz'
  intro h
  have h00 : (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
    congrFun (congrFun (congrArg Subtype.val h) 0) 0
  norm_num at h00

/-- The homomorphism `s ↦ (s, 1)` of `{±1}` to `{±1} × O(n)`: the extension of the trivial group
`H` by `{±1}`, which gives the reflection structure of framed manifolds. -/
def unitsSign (n : ℕ) : ℤˣ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ :=
  ⟨MonoidHom.prod (MonoidHom.id ℤˣ) 1, continuous_of_discreteTopology⟩

/-- For the trivial group extended by `{±1}`, the space `BH^β = E{±1}` of `Σ⁰ MTH^β` is path
connected. -/
theorem joined_zero_unitsSign
    (z z' : (GSpectrum.madsenTillmannSuspension (unitsSign 0)).space 0)
    (hz : z ≠ (GSpectrum.madsenTillmannSuspension (unitsSign 0)).base 0)
    (hz' : z' ≠ (GSpectrum.madsenTillmannSuspension (unitsSign 0)).base 0) : Joined z z' :=
  madsenTillmannSuspension_joined_zero (unitsSign 0) (γ₀ := -1) rfl z z' hz hz'

/-- For the trivial group extended by `{±1}`, the reflection of `Σⁿ MTH^β` has no fixed point
other than the base points. -/
theorem act_neg_one_eq_iff_unitsSign (n q : ℕ)
    (z : (GSpectrum.madsenTillmannSuspension (unitsSign n)).space q) :
    (GSpectrum.madsenTillmannSuspension (unitsSign n)).act q (-1) z = z ↔
      z = (GSpectrum.madsenTillmannSuspension (unitsSign n)).base q :=
  madsenTillmannSuspension_act_neg_one_eq_iff (unitsSign n) q z

/-- The equivariant stabilisation map `Σⁿ MTH_n^β → Σⁿ⁺¹ MTH_{n+1}^β` for the trivial groups
`H_n` extended by `{±1}`. -/
noncomputable def unitsStabilization (n : ℕ) :
    GSpectrum.madsenTillmannSuspension (unitsSign n) ⟶
      GSpectrum.madsenTillmannSuspension (unitsSign (n + 1)) :=
  GSpectrum.madsenTillmannSuspensionIn.stabilization (φ₁ := ContinuousMonoidHom.id ℤˣ)
    (φ₂ := ContinuousMonoidHom.id ℤˣ) (MonoidHom.id ℤˣ) (ContinuousMonoidHom.id ℤˣ)
    (fun _ => rfl) (fun _ => rfl) (fun _ => succDiag_one.symm)

/-- The stabilisation map for the trivial groups extended by `{±1}` takes no point other than
the base point to the base point. -/
theorem unitsStabilization_app_eq_base_iff (n q : ℕ)
    (z : (GSpectrum.madsenTillmannSuspension (unitsSign n)).space q) :
    (unitsStabilization n).hom.app q z =
        (GSpectrum.madsenTillmannSuspension (unitsSign (n + 1))).base q ↔
      z = (GSpectrum.madsenTillmannSuspension (unitsSign n)).base q :=
  madsenTillmannStabilization_app_eq_base_iff (ρ₁ := unitsSign n)
    (φ₁ := ContinuousMonoidHom.id ℤˣ) (ρ₂ := unitsSign (n + 1)) (φ₂ := ContinuousMonoidHom.id ℤˣ)
    (MonoidHom.id ℤˣ) (ContinuousMonoidHom.id ℤˣ) (fun _ => rfl) (fun _ => rfl)
    (fun _ => succDiag_one.symm) z

end Examples

end StiefelThom
