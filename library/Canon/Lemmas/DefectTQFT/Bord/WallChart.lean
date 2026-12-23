/-
Piecewise linear charts at the points of open walls.
-/
import Canon.Lemmas.DefectTQFT.Bord.SubdividedEdges
import Canon.Lemmas.DefectTQFT.Bord.TopIso
import Canon.Lemmas.DefectTQFT.Gray.Realise.SignedPairs
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallChart

/-!
# Piecewise linear charts at the points of open walls

Near a point of an open wall a bordism of dimension three is, piecewise linearly, a product of the
line and a plane, with the wall where the first coordinate vanishes.

## Main results

* `FieldTheoryResults.RTDefect.WallModel.exists_selection_coord`,
  `FieldTheoryResults.RTDefect.WallModel.exists_selection_coord_inv`: the coordinates at a vertex of a wall
  are piecewise linear, in both directions.
* `DefectTQFT.DefectBordism.exists_wallChart`: the charts.
-/

open DefectTQFT DefectTQFT.StratifiedComplex FieldTheoryResults.RTDefect

universe u

namespace FieldTheoryResults.RTDefect

variable {L : Fin 4 → Type u} {c : ℕ} {P : StratifiedComplex L c} {v : ℕ} {y : L 2} {la lb : L 3}

/-- The weights of plain coordinates are piecewise linear in them. -/
theorem exists_selection_planeInv (a qn qp : ℕ) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin (a + 1)) →ₗ[ℝ] ℕ → ℝ),
      ∀ u, ∃ β ∈ C, planeInv a qn qp u = β u := by
  classical
  let pr : Fin (a + 1) → EuclideanSpace ℝ (Fin (a + 1)) →ₗ[ℝ] ℝ := fun i =>
    (EuclideanSpace.proj i).toLinearMap
  let sn : Fin (a + 1) → EuclideanSpace ℝ (Fin (a + 1)) →ₗ[ℝ] ℝ :=
    Fin.snoc (α := fun _ => _) (fun j : Fin a => pr j.succ) 0
  have hsn : ∀ i u, sn i u = Fin.snoc (α := fun _ => ℝ) (fun j : Fin a => u j.succ) 0 i :=
    fun i u => by
      refine i.lastCases ?_ fun j => ?_ <;> simp [sn, pr]
  let β : Bool → Fin (a + 1) → EuclideanSpace ℝ (Fin (a + 1)) →ₗ[ℝ] ℕ → ℝ := fun s j =>
    LinearMap.pi fun p => if p = 2 * qp + 1 then (if s then pr 0 else 0)
      else if p = 2 * qn + 1 then (if s then 0 else -pr 0)
      else if h : p % 2 = 0 ∧ p / 2 < a + 1 then sn ⟨p / 2, h.2⟩ - sn j else 0
  refine ⟨Finset.image₂ β Finset.univ Finset.univ, fun u => ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (a + 1)))
    (Fin.snoc (α := fun _ => ℝ) (fun j : Fin a => u j.succ) 0)
  refine ⟨β (decide (0 ≤ u 0)) j, Finset.mem_image₂_of_mem (Finset.mem_univ _) (Finset.mem_univ _),
    funext fun p => ?_⟩
  have hlow : planeLow a u = sn j u := (hsn j u).symm ▸ hj
  rw [planeInv, LinearMap.pi_apply]
  split_ifs with h1 h2 h3 h4 h5
  · exact max_eq_left (of_decide_eq_true h2)
  · exact max_eq_right (not_le.1 (of_decide_eq_false (Bool.not_eq_true _ ▸ h2))).le
  · exact max_eq_right (neg_nonpos.2 (of_decide_eq_true h4))
  · exact max_eq_left (neg_nonneg.2 (not_le.1 (of_decide_eq_false (Bool.not_eq_true _ ▸ h4))).le)
  · rw [hlow, LinearMap.sub_apply, hsn, hsn]
  · rfl

/-- The part of a point of the open star of a vertex on the link. -/
theorem sub_smul_single {w : P.Space} (hw : 0 < w.1 v) (h1 : w.1 v < 1) :
    w.1 - w.1 v • Pi.single v 1 = (1 - w.1 v) • (linkBase w hw h1).1 := by
  funext p
  have hb : (linkBase w hw h1).1 p = if p = v then 0 else w.1 p / (1 - w.1 v) := rfl
  rw [Pi.smul_apply, hb]
  split_ifs with hp
  · simp [hp]
  · simp [hp, mul_div_cancel₀ _ (sub_pos.2 h1).ne']

/-- The coordinates of the open star of a vertex of a wall are piecewise linear. -/
theorem WallModel.exists_selection_coord (M : WallModel P v y la lb) :
    ∃ A : Finset ((ℕ → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (M.dim + 1))),
      ∀ w : P.Space, 0 < w.1 v → ∃ α ∈ A, M.coord w = α w.1 := by
  classical
  obtain ⟨A, hA⟩ := exists_global_selection _ M.iso.isPL
  let pc : (ℕ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (M.dim + 1)) :=
    { toFun := planeCoord M.dim M.neg M.pos
      map_add' := fun w w' => by
        ext i
        refine i.cases ?_ fun j => ?_ <;> simp [planeCoord] <;> ring
      map_smul' := planeCoord_smul }
  let d : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := LinearMap.id - (LinearMap.proj v).smulRight (Pi.single v 1)
  let α : ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)) → (ℕ → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (M.dim + 1)) := fun g =>
    (pc.comp (g.linear.comp d - (LinearMap.proj v).smulRight (g 0))).toAffineMap +
      AffineMap.const ℝ _ (pc (g 0))
  have hα : ∀ g x, α g x = pc (g.linear (x - x v • Pi.single v 1) + (1 - x v) • g 0) :=
    fun g x => by
      simp only [α, d, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
        LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        LinearMap.id_apply, AffineMap.const_apply, ← map_add]
      congr 1
      module
  refine ⟨insert (AffineMap.const ℝ _ 0) (A.image α), fun w hw => ?_⟩
  rcases (WallModel.weight_le_one w).lt_or_eq with h1 | h1
  · obtain ⟨g, hg, he⟩ := hA (linkBase w hw h1)
    refine ⟨α g, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hg), ?_⟩
    have e := sub_smul_single hw h1
    rw [M.coord_of_lt hw h1, hα, e, map_smul, ← smul_add, map_smul,
      show g.linear (linkBase w hw h1).1 + g 0 = g (linkBase w hw h1).1 from
        (congrFun g.decomp _).symm, ← he]
    rfl
  · exact ⟨_, Finset.mem_insert_self _ _, M.coord_of_eq_one h1⟩

/-- A point of the open star is piecewise linear in its coordinates. -/
theorem WallModel.exists_selection_coord_inv (M : WallModel P v y la lb) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin (M.dim + 1)) →ᵃ[ℝ] ℕ → ℝ),
      ∀ w : P.Space, 0 < w.1 v → ∃ α ∈ A, w.1 = α (M.coord w) := by
  classical
  obtain ⟨B, hB⟩ := exists_global_selection _ M.iso.isPL_symm
  obtain ⟨C, hC⟩ := exists_selection_planeInv M.dim M.neg M.pos
  let ℓ : (ℕ → ℝ) →ₗ[ℝ] ℝ := ∑ p ∈ (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) M.sign
    M.sphere).vertexFinset, LinearMap.proj p
  let ev : ℕ → ℝ := Pi.single v 1
  let α : ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)) → (EuclideanSpace ℝ (Fin (M.dim + 1)) →ₗ[ℝ] ℕ → ℝ) →
      EuclideanSpace ℝ (Fin (M.dim + 1)) →ᵃ[ℝ] ℕ → ℝ := fun h β =>
    ((h.linear + ℓ.smulRight (h 0 - ev)).comp β).toAffineMap + AffineMap.const ℝ _ ev
  refine ⟨insert (AffineMap.const ℝ _ ev) (Finset.image₂ α B C), fun w hw => ?_⟩
  rcases (WallModel.weight_le_one (v := v) w).lt_or_eq with h1 | h1
  · let z := M.iso.toHomeomorph (linkBase w hw h1)
    have hz : planeInv M.dim M.neg M.pos (M.coord w) = (1 - w.1 v) • z.1 := by
      rw [M.coord_of_lt hw h1, planeInv_smul (sub_pos.2 h1).le]
      exact congrArg _ (planeInv_join M.dim_eq M.isTwoPoints z)
    obtain ⟨h, hh, he⟩ := hB z
    obtain ⟨β, hβ, e⟩ := hC (M.coord w)
    have he' : (linkBase w hw h1).1 = h z.1 := by
      rw [← he]
      exact congrArg Subtype.val (M.iso.toHomeomorph.symm_apply_apply _).symm
    have hℓ : ℓ z.1 = 1 := by
      simpa [ℓ] using z.2.2.2.2
    refine ⟨α h β, Finset.mem_insert_of_mem (Finset.mem_image₂_of_mem hh hβ), ?_⟩
    have hw' := sub_smul_single hw h1
    simp only [α, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, LinearMap.comp_apply,
      AffineMap.const_apply, ← e, hz, map_smul, LinearMap.add_apply, LinearMap.smulRight_apply, hℓ]
    refine (sub_eq_iff_eq_add.1 hw').trans ?_
    rw [he', show h z.1 = h.linear z.1 + h 0 from congrFun h.decomp z.1]
    module
  · exact ⟨_, Finset.mem_insert_self _ _, eq_single_of_apply_eq_one w.2 h1⟩

end FieldTheoryResults.RTDefect

namespace DefectTQFT.DefectBordism

/-- Three-dimensional space with its first coordinate apart. -/
theorem exists_equiv_prod {d : ℕ} (hd : d = 2) :
    ∃ e : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ℝ × ℂ, ∀ x, (e x).1 = x 0 := by
  subst hd
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] ℝ × ℂ :=
    { toFun := fun x => (x 0, ⟨x 1, x 2⟩)
      invFun := fun p => !₂[p.1, p.2.re, p.2.im]
      map_add' := fun x y => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      map_smul' := fun t x => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl⟩

variable {D : DefectData.{u} 3} {M N : DefectObj D}

/-- **Charts at the points of open walls.**  Near a point of a surface stratum of a bordism, off the
ends, there are piecewise linear coordinates in the product of the line and a plane: the wall is
where the first one vanishes, and its sign tells the region. -/
theorem exists_wallChart (W : DefectBordism M N) {x : W.complex.Space} {y : D.Label 2}
    (hx : W.complex.labelAt x = some ⟨2, y⟩)
    (hv : ∃ v ∈ W.complex.support x.1, v ∉ W.endVertices) :
    ∃ φ : OpenPartialHomeomorph W.complex.Space (ℝ × ℂ), x ∈ φ.source ∧
      (∀ w ∈ φ.source, w ∈ W.complex.walls ↔ (φ w).1 = 0) ∧
      (∀ w ∈ φ.source, ∀ w' ∈ φ.source, SignType.sign (φ w).1 = SignType.sign (φ w').1 →
        W.complex.labelAt w = W.complex.labelAt w') ∧
      (∀ w ∈ φ.source, PL.IsAffineSelectionAt Subtype.val φ w) ∧
      ∀ z ∈ φ.target, PL.IsAffineSelectionAt id (fun z => (φ.symm z).1) z := by
  obtain ⟨v, hvs, hve⟩ := hv
  obtain ⟨R, E, m, x', hm, hx', hEx⟩ := FurtherTheory.PointDefects.exists_vertex_at x
  have hmod : IsModelledAt D.adjacency R m := FurtherTheory.PointDefects.isModelledAt_of_iso E
    (W.isModelled v (mem_vertices_of_mem x.2.2.2.1 hvs) (fun h => hve (.inl h))
      fun h => hve (.inr h)) x' hx' (by
        rw [hEx]
        exact (x.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support x v).2 hvs))
  have hsupp : R.support x'.1 = {m} := by
    ext p
    rw [← ne_zero_iff_mem_support, hx', Finset.mem_singleton]
    simp [Pi.single_apply]
  have hml : R.label {m} = some ⟨2, y⟩ := by
    rw [← hsupp, ← hx, ← hEx]
    exact (E.labelAt_eq x').symm
  obtain ⟨S, hS, hdef⟩ := D.exists_isDefectSphere 2 y 1
  obtain ⟨la, lb, hab⟩ := exists_equivalent_twoPointSphere hdef
  obtain ⟨M⟩ := exists_wallModel hmod hml (hS.symm.trans (Quot.sound hab)) (Nat.zero_le 2)
  obtain ⟨e, he⟩ := exists_equiv_prod ((zero_add _).symm.trans M.dim_eq)
  obtain ⟨φ₀, hφs, hφ⟩ := M.exists_chart (one_half_pos (α := ℝ))
  let φ : OpenPartialHomeomorph W.complex.Space (ℝ × ℂ) :=
    E.toHomeomorph.symm.transOpenPartialHomeomorph (φ₀.transHomeomorph e.toHomeomorph)
  have hφ' : ∀ w, φ w = e (M.coord (E.toHomeomorph.symm w)) := fun w => by
    rw [← hφ]
    rfl
  have hs : ∀ w ∈ φ.source, 1 / 2 < (E.toHomeomorph.symm w).1 m := fun w hw => by
    have h : E.toHomeomorph.symm w ∈ φ₀.source := hw
    rwa [hφs] at h
  have hlab : ∀ w ∈ φ.source, ((φ w).1 = 0 ∧ W.complex.labelAt w = some ⟨2, y⟩) ∨
      ((φ w).1 < 0 ∧ W.complex.labelAt w = some ⟨3, la⟩) ∨
      (0 < (φ w).1 ∧ W.complex.labelAt w = some ⟨3, lb⟩) := fun w hw => by
    have h := M.labelAt_coord (E.toHomeomorph.symm w) (one_half_pos.trans (hs w hw))
    rwa [← he, ← hφ', ← E.labelAt_eq, E.toHomeomorph.apply_symm_apply] at h
  refine ⟨φ, ?_, fun w hw => ?_, fun w hw w' hw' h => ?_, fun w hw => ?_, fun z hz => ?_⟩
  · show E.toHomeomorph.symm x ∈ φ₀.source
    rw [hφs, ← hEx, E.toHomeomorph.symm_apply_apply]
    simp [hx']
    norm_num
  · constructor
    · rintro ⟨u, hu, hu3⟩
      rcases hlab w hw with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      all_goals
        rw [h] at hu
        exact absurd (congrArg Sigma.fst (Option.some.inj hu)).symm hu3
    · intro h0
      rcases hlab w hw with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨_, h, show (2 : Fin 4) ≠ Fin.last 3 by decide⟩
      · exact absurd h0 h.ne
      · exact absurd h0 h.ne'
  · rcases hlab w hw with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
      rcases hlab w' hw' with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
      first
        | exact e1.trans e2.symm
        | (simp [h1, h2] at h)
  · obtain ⟨A, hA⟩ := M.exists_selection_coord
    have hg : PL.IsAffineSelectionAt (Subtype.val : R.Space → ℕ → ℝ) (fun q => e (M.coord q))
        (E.toHomeomorph.symm w) := by
      classical
      refine ⟨{q | 1 / 2 < q.1 m}, (isOpen_lt continuous_const ((continuous_apply m).comp
        continuous_subtype_val)).mem_nhds (hs w hw),
        A.image fun α => (e : _ →ₗ[ℝ] ℝ × ℂ).toAffineMap.comp α, fun q hq => ?_⟩
      obtain ⟨α, hα, h⟩ := hA q (one_half_pos.trans hq)
      exact ⟨_, Finset.mem_image_of_mem _ hα, congrArg e h⟩
    exact (hg.comp (E.isPL_symm w)
      E.toHomeomorph.symm.continuous.continuousAt).congr_of_eventuallyEq (.of_forall hφ')
  · obtain ⟨B, hB⟩ := M.exists_selection_coord_inv
    have hz' : e.symm z ∈ φ₀.target := hz
    have hc : ContinuousAt (fun z => φ₀.symm (e.symm z)) z :=
      (φ₀.continuousAt_symm hz').comp e.symm.continuous.continuousAt
    have hf : PL.IsAffineSelectionAt id (Subtype.val ∘ fun z => φ₀.symm (e.symm z)) z := by
      classical
      refine ⟨e.symm ⁻¹' φ₀.target, (φ₀.open_target.preimage e.symm.continuous).mem_nhds hz',
        B.image fun α => α.comp (e.symm : ℝ × ℂ →ₗ[ℝ] _).toAffineMap, fun q hq => ?_⟩
      have hq' := φ₀.map_target hq
      rw [hφs] at hq'
      obtain ⟨α, hα, h⟩ := hB _ (one_half_pos.trans hq')
      refine ⟨_, Finset.mem_image_of_mem _ hα, h.trans ?_⟩
      rw [← hφ, φ₀.right_inv hq]
      rfl
    show PL.IsAffineSelectionAt id ((Subtype.val ∘ E.toHomeomorph) ∘
      fun z => φ₀.symm (e.symm z)) z
    exact PL.IsAffineSelectionAt.comp (E.isPL _) hf hc

end DefectTQFT.DefectBordism
