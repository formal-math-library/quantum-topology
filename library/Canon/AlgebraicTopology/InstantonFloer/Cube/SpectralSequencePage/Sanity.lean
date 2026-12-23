import Canon.AlgebraicTopology.InstantonFloer.Cube.SpectralSequencePage

open DirectSum

namespace InstantonFloer.SpectralSequencePageSanity

/-- `(a, b) ↦ (0, a)` on `ℤ²`. -/
def dEx : ℤ × ℤ →+ ℤ × ℤ := (AddMonoidHom.inr ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ)

/-- `F_p = 0` for `p < 0`, `0 × ℤ` for `p = 0`, `ℤ²` for `p > 0`. -/
def fEx (p : ℤ) : AddSubgroup (ℤ × ℤ) :=
  if p < 0 then ⊥ else if p = 0 then (AddMonoidHom.inr ℤ ℤ).range else ⊤

theorem mem_cycles_one_one : ((1 : ℤ), (0 : ℤ)) ∈ dEx.filtrationCycles fEx 1 1 :=
  AddSubgroup.mem_inf.2 ⟨by simp [fEx], by simp [fEx, dEx]⟩

/-- `δ̃` on the edges `(1,1) → (0,1)` and `(1,1) → (1,0)` of the square: `2` and `1`. -/
theorem cubeEdgeSignTilde_square :
    cubeEdgeSignTilde ![1, 1] ![0, 1] = 2 ∧ cubeEdgeSignTilde ![1, 1] ![1, 0] = 1 := by
  decide

/-- `δ(v, u) + δ̃(v, u) = Σᵢ vᵢ` (Corollary 6.10: `δ̃ - δ ≡ s(v, u)` mod 2 on an edge). -/
theorem cubeEdgeSign_add_cubeEdgeSignTilde {N : ℕ} (v u : Fin N → ℤ) :
    cubeEdgeSign v u + cubeEdgeSignTilde v u = ∑ i, v i := by
  rw [cubeEdgeSign, cubeEdgeSignTilde, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => ∀ j ≤ i, v j = u j)]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
  push Not
  rfl

/-- On an edge which changes the coordinate `i` the exponent is the sum of the coordinates of the
source from `i` on. -/
theorem cubeEdgeSignTilde_update {N : ℕ} (v : Fin N → ℤ) (i : Fin N) (a : ℤ) (h : v i ≠ a) :
    cubeEdgeSignTilde v (Function.update v i a) = ∑ k ∈ Finset.univ.filter (i ≤ ·), v k := by
  refine Finset.sum_congr (Finset.filter_congr fun k _ => ⟨?_, fun hk => ?_⟩) fun _ _ => rfl
  · rintro ⟨j, hj, hne⟩
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd (Function.update_of_ne hji a v).symm hne
  · exact ⟨i, hk, by simpa using h⟩

/-- Property (the squares of the cube anticommute): along the two ways round the face of the
coordinates `i < j` below the vertex `w` the exponents differ by `1`. -/
theorem cubeEdgeSignTilde_face {N : ℕ} (w : Fin N → ℤ) {i j : Fin N} (hij : i < j)
    (hi : w i = 1) (hj : w j = 1) :
    cubeEdgeSignTilde w (Function.update w i 0) +
        cubeEdgeSignTilde (Function.update w i 0) (Function.update (Function.update w i 0) j 0) =
      1 + (cubeEdgeSignTilde w (Function.update w j 0) +
        cubeEdgeSignTilde (Function.update w j 0)
          (Function.update (Function.update w j 0) i 0)) := by
  rw [cubeEdgeSignTilde_update w i 0 (by simp [hi]),
    cubeEdgeSignTilde_update w j 0 (by simp [hj]),
    cubeEdgeSignTilde_update _ j 0 (by simp [hj, hij.ne']),
    cubeEdgeSignTilde_update _ i 0 (by simp [hi, hij.ne])]
  have h1 : ∑ k ∈ Finset.univ.filter (j ≤ ·), Function.update w i 0 k =
      ∑ k ∈ Finset.univ.filter (j ≤ ·), w k :=
    Finset.sum_congr rfl fun k hk =>
      Function.update_of_ne (ne_of_gt (hij.trans_le (Finset.mem_filter.1 hk).2)) _ _
  have h2 := Finset.sum_update_of_mem (s := Finset.univ.filter (i ≤ ·))
    (Finset.mem_filter.2 ⟨Finset.mem_univ j, hij.le⟩) w 0
  have h3 := Finset.sum_update_of_mem (s := Finset.univ.filter (i ≤ ·))
    (Finset.mem_filter.2 ⟨Finset.mem_univ j, hij.le⟩) w (w j)
  rw [Function.update_eq_self] at h3
  rw [h1, h2, h3, hj]
  ring

/-- The vertex `1 ∈ {0,1}¹`, with `|1|₁ = 1`. -/
def topVertex : Finset.Icc (0 : Fin 1 → ℤ) 1 := ⟨1, Finset.right_mem_Icc.2 zero_le_one⟩

/-- In `C = ℤ ⊕ ℤ` (`N = 1`) the generator at `v = 1` has filtration exactly `1`: it lies in `F₁`
and not in `F₀`. -/
theorem of_topVertex_mem_cubeFiltration :
    of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => (fun _ => ℤ) w.1) topVertex 1 ∈
        cubeFiltration (fun _ => ℤ) 1 ∧
      of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => (fun _ => ℤ) w.1) topVertex 1 ∉
        cubeFiltration (fun _ => ℤ) 0 := by
  refine ⟨fun w hw => ?_, fun h => ?_⟩
  · have hw' : l1Norm w.1 ≤ 1 := by
      have h0 := (Finset.mem_Icc.1 w.2).1 0
      have h1 := (Finset.mem_Icc.1 w.2).2 0
      simp only [l1Norm, Fin.sum_univ_one, Pi.zero_apply, Pi.one_apply] at h0 h1 ⊢
      rw [abs_of_nonneg h0]; exact h1
    exact absurd hw (not_lt.2 hw')
  · have := h topVertex (by simp [topVertex, l1Norm])
    rw [DirectSum.of_eq_same] at this
    exact one_ne_zero this

/-- The cube filtration is finite: `F_p = 0` for `p < 0` and `F_p = C` for `p ≥ N`, since every
vertex of `{0,1}^N` has `0 ≤ |v|₁ ≤ N`. -/
theorem cubeFiltration_finite {N : ℕ} (Cc : (Fin N → ℤ) → Type) [∀ w, AddCommGroup (Cc w)] :
    (∀ p : ℤ, p < 0 → cubeFiltration Cc p = ⊥) ∧
      ∀ p : ℤ, (N : ℤ) ≤ p → cubeFiltration Cc p = ⊤ := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · refine eq_bot_iff.2 fun x hx => (AddSubgroup.mem_bot).2 ?_
    ext w
    exact hx w (hp.trans_le (Finset.sum_nonneg fun i _ => abs_nonneg _))
  · refine eq_top_iff.2 fun x _ w hw => absurd hw (not_lt.2 (le_trans ?_ hp))
    obtain ⟨h0, h1⟩ := Finset.mem_Icc.1 w.2
    calc l1Norm (w : Fin N → ℤ) ≤ ∑ _i : Fin N, (1 : ℤ) :=
          Finset.sum_le_sum fun i _ => abs_le.2 ⟨by linarith [show (0 : ℤ) ≤ _ from h0 i], h1 i⟩
      _ = N := by simp

end InstantonFloer.SpectralSequencePageSanity

namespace InstantonFloer.SpectralSequencePageSanity

/-- The vertex `0 ∈ {0,1}¹`, with `|0|₁ = 0`. -/
def botVertex : Finset.Icc (0 : Fin 1 → ℤ) 1 := ⟨0, Finset.left_mem_Icc.2 zero_le_one⟩

theorem botVertex_coe : (botVertex : Fin 1 → ℤ) = 0 := rfl

theorem topVertex_coe : (topVertex : Fin 1 → ℤ) = 1 := rfl

theorem botVertex_ne_topVertex : botVertex ≠ topVertex := fun h => by
  have := congrArg (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => (w : Fin 1 → ℤ) 0) h
  simp [botVertex, topVertex] at this

/-- `{0,1}¹` has exactly the two vertices `0` and `1`. -/
theorem vertex_eq (w : Finset.Icc (0 : Fin 1 → ℤ) 1) : w = botVertex ∨ w = topVertex := by
  have h0 := (Finset.mem_Icc.1 w.2).1 0
  have h1 := (Finset.mem_Icc.1 w.2).2 0
  simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
  rcases (by omega : (w : Fin 1 → ℤ) 0 = 0 ∨ (w : Fin 1 → ℤ) 0 = 1) with h | h
  · exact Or.inl (Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; simpa [botVertex] using h))
  · exact Or.inr (Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; simpa [topVertex] using h))

/-- For `N = 1` the cube map sends `x ∈ C_1` to `f_{1w} x` in each component `w`. -/
theorem cubeComplexMap_of_topVertex_apply (Cc : (Fin 1 → ℤ) → Type) [∀ w, AddCommGroup (Cc w)]
    (f : ∀ v u, Cc v →+ Cc u) (x : Cc (topVertex : Fin 1 → ℤ))
    (w : Finset.Icc (0 : Fin 1 → ℤ) 1) :
    cubeComplexMap Cc f 1 0 (of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) topVertex x) w =
      f (topVertex : Fin 1 → ℤ) (w : Fin 1 → ℤ) x := by
  rw [cubeComplexMap, toAddMonoid_of, AddMonoidHom.finsetSum_apply, DirectSum.sum_apply,
    Finset.sum_eq_single w]
  · rw [AddMonoidHom.comp_apply, DirectSum.of_eq_same]
  · intro b _ hb
    rw [AddMonoidHom.comp_apply, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hb)]
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => (Finset.mem_Icc.1 w.2).2 i⟩) h

/-- The one-crossing cube `ℤ → ℤ` with `m̆_{1,0} = id`: `m̆_vu = v₀ (1 - u₀) · id`, zero
except on the edge `1 → 0`. -/
def mEx (v u : Fin 1 → ℤ) : ℤ →+ ℤ := (v 0 * (1 - u 0)) • AddMonoidHom.id ℤ

/-- On the one-crossing cube, `d` kills `F₀ = C_0`. -/
theorem fullCubeDifferential_mEx_of_mem {z : FullCubeComplexGroup (fun _ : Fin 1 → ℤ => ℤ)}
    (hz : z ∈ cubeFiltration (fun _ : Fin 1 → ℤ => ℤ) 0) :
    fullCubeDifferential (fun _ : Fin 1 → ℤ => ℤ) mEx z = 0 := by
  have hz' : z = of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => (fun _ : Fin 1 → ℤ => ℤ) w.1)
      botVertex (z botVertex) := by
    ext w
    rcases vertex_eq w with rfl | rfl
    · rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ botVertex_ne_topVertex.symm]
      exact hz topVertex (by simp [topVertex, l1Norm])
  rw [hz', fullCubeDifferential, cubeComplexMap, toAddMonoid_of, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  simp [signAdjustedCubeMap, mEx, botVertex_coe]

theorem cubeFiltration_one_eq_top (q : ℤ) (hq : 1 ≤ q)
    (c : FullCubeComplexGroup (fun _ : Fin 1 → ℤ => ℤ)) :
    c ∈ cubeFiltration (fun _ : Fin 1 → ℤ => ℤ) q := by
  rw [(cubeFiltration_finite (fun _ : Fin 1 → ℤ => ℤ)).2 q (by exact_mod_cast hq)]
  exact AddSubgroup.mem_top c

theorem mem_cycles_zero_topVertex :
    of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => (fun _ : Fin 1 → ℤ => ℤ) w.1) topVertex 1 ∈
      (fullCubeDifferential (fun _ : Fin 1 → ℤ => ℤ) mEx).filtrationCycles
        (cubeFiltration (fun _ : Fin 1 → ℤ => ℤ)) 0 1 :=
  AddSubgroup.mem_inf.2 ⟨cubeFiltration_one_eq_top _ le_rfl _,
    AddSubgroup.mem_comap.2 (cubeFiltration_one_eq_top _ (by norm_num) _)⟩

/-- The page `E⁰₁` of the one-crossing cube `ℤ → ℤ` is not the one-point group: the class of the
generator at the vertex `1` is nonzero (it has filtration exactly `1`). Catalogue:
qt-con-cube-of-resolutions-spectral-sequence. -/
theorem cubeSpectralPage_zero_one_ne_zero :
    (QuotientAddGroup.mk ⟨of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => (fun _ : Fin 1 → ℤ => ℤ) w.1)
        topVertex 1, mem_cycles_zero_topVertex⟩ :
      CubeSpectralPage (fun _ : Fin 1 → ℤ => ℤ) mEx 0 1) ≠ 0 := by
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  intro h
  obtain ⟨y, hy, z, hz, hyz⟩ := AddSubgroup.mem_sup.1 h
  obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.1 hz
  have hy0 : y ∈ cubeFiltration (fun _ : Fin 1 → ℤ => ℤ) 0 := by
    simpa using (AddSubgroup.mem_inf.1 hy).1
  have hw0 : w ∈ cubeFiltration (fun _ : Fin 1 → ℤ => ℤ) 0 := by
    simpa using (AddSubgroup.mem_inf.1 hw).1
  have hx : y + fullCubeDifferential (fun _ : Fin 1 → ℤ => ℤ) mEx w ∈
      cubeFiltration (fun _ : Fin 1 → ℤ => ℤ) 0 := by
    rw [fullCubeDifferential_mEx_of_mem hw0, add_zero]; exact hy0
  rw [hyz] at hx
  exact of_topVertex_mem_cubeFiltration.2 hx

theorem mem_cycles_one_topVertex :
    of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => (fun _ : Fin 1 → ℤ => ℤ) w.1) topVertex 1 ∈
      (fullCubeDifferential (fun _ : Fin 1 → ℤ => ℤ) mEx).filtrationCycles
        (cubeFiltration (fun _ : Fin 1 → ℤ => ℤ)) 1 1 := by
  refine AddSubgroup.mem_inf.2 ⟨cubeFiltration_one_eq_top _ le_rfl _,
    AddSubgroup.mem_comap.2 fun w hw => ?_⟩
  rcases vertex_eq w with rfl | rfl
  · simp [botVertex_coe, l1Norm] at hw
  · rw [fullCubeDifferential, cubeComplexMap_of_topVertex_apply]
    simp [signAdjustedCubeMap, mEx, topVertex_coe]

theorem cubeEdgeSignTilde_one_zero : cubeEdgeSignTilde (1 : Fin 1 → ℤ) 0 = 1 := by decide

end InstantonFloer.SpectralSequencePageSanity
