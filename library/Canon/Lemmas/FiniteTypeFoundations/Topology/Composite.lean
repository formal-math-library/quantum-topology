/-
Existence of the composite of two cobordisms.
-/
import Canon.Lemmas.FiniteTypeFoundations.CobordismEnds
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.ModelPieces
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamHomology
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamOrientable

/-!
# Composites of cobordisms

The bottom of `M` and the top of `N` are seams; glued along them the two manifolds give a compact
connected orientable manifold, whose boundary is parametrised on the three pieces of the model:
by the top of `M`, by the two sides at half height, and by the bottom of `N`.

## Main results

* `FiniteTypeFoundations.Cobordism.isSeamGluing_of_isComposite`: a composite is a seam gluing.
* `FiniteTypeFoundations.Cobordism.exists_isComposite`: composites exist.
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations

/-- A point of the faces moved to a height in `[-1, 1]`. -/
def sideAt (p : sideFaces) (c : ℝ) : sideFaces :=
  ⟨!₂[(p : Space) 0, (p : Space) 1, (projIcc (-1 : ℝ) 1 (by norm_num) c : ℝ)],
    by simpa using p.2.1, by simpa using abs_le.2 (projIcc (-1 : ℝ) 1 (by norm_num) c).2⟩

/-- The coordinates of a moved point. -/
theorem coe_sideAt (p : sideFaces) {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    (sideAt p c : Space) 0 = (p : Space) 0 ∧ (sideAt p c : Space) 1 = (p : Space) 1 ∧
      (sideAt p c : Space) 2 = c := by
  simp [sideAt, projIcc_of_mem _ hc]

/-- Moving is continuous in the point and the height. -/
theorem continuous_sideAt : Continuous fun q : sideFaces × ℝ => sideAt q.1 q.2 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)) _
  have hv : Continuous fun q : sideFaces × ℝ => (q.1 : Space) :=
    continuous_subtype_val.comp continuous_fst
  fin_cases l
  · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hv
  · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp hv
  · exact continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)

namespace Cobordism

variable {g h f : ℕ} {M : Cobordism g h} {N : Cobordism h f}

/-- A composite is glued along the seam. -/
theorem isSeamGluing_of_isComposite {P : Cobordism g f} {i : C(M.carrier, P.carrier)}
    {j : C(N.carrier, P.carrier)} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hcov : range i ∪ range j = univ)
    (hmeet : ∀ a b, i a = j b ↔ ∃ x, a = M.bottom x ∧ b = N.top x) :
    IsSeamGluing M.bottom N.top i j where
  left := M.isSeamSide_bottom
  right := N.isSeamSide_top
  t2Space := P.isTopologicalManifold.t2Space
  injective_left := hi.injective
  injective_right := hj.injective
  range_union := hcov
  glue x := (hmeet _ _).2 ⟨x, rfl, rfl⟩
  meet a b e := (hmeet a b).1 e

/-- **Composites exist.** -/
theorem exists_isComposite (M : Cobordism g h) (N : Cobordism h f) :
    ∃ P : Cobordism g f, IsComposite M N P := by
  obtain ⟨X, _, i, j, hX⟩ := exists_isSeamGluing M.isSeamSide_bottom N.isSeamSide_top
  have := M.compactSpace
  have := N.compactSpace
  have := M.connectedSpace
  have := N.connectedSpace
  have := hX.t2Space
  have := hX.compactSpace
  obtain ⟨hXm, hXb⟩ := hX.isTopologicalManifold
  let up : sideFaces → sideFaces := fun p => sideAt p (2 * (p : Space) 2 - 1)
  let down : sideFaces → sideFaces := fun p => sideAt p (2 * (p : Space) 2 + 1)
  have hz : Continuous fun p : sideFaces => (p : Space) 2 :=
    (continuous_coord 2).comp continuous_subtype_val
  have hup : ∀ p : sideFaces, 0 ≤ (p : Space) 2 → (up p : Space) 0 = (p : Space) 0 ∧
      (up p : Space) 1 = (p : Space) 1 ∧ (up p : Space) 2 = 2 * (p : Space) 2 - 1 := fun p hp =>
    coe_sideAt p ⟨by linarith, by linarith [(abs_le.1 p.2.2).2]⟩
  have hdown : ∀ p : sideFaces, (p : Space) 2 ≤ 0 → (down p : Space) 0 = (p : Space) 0 ∧
      (down p : Space) 1 = (p : Space) 1 ∧ (down p : Space) 2 = 2 * (p : Space) 2 + 1 := fun p hp =>
    coe_sideAt p ⟨by linarith [(abs_le.1 p.2.2).1], by linarith⟩
  have hseam : ∀ p : sideFaces, (p : Space) 2 = 0 →
      i (M.side (up p)) = j (N.side (down p)) := fun p hp => by
    obtain ⟨a0, a1, a2⟩ := hup p hp.ge
    obtain ⟨b0, b1, b2⟩ := hdown p hp.le
    let x : standardSurface h :=
      ⟨!₂[(p : Space) 0, (p : Space) 1, 0], rim_mem_standardSurface p.2.1⟩
    have ea : M.bottom x = M.side (up p) := congrArg M.param (modelBottom_eq_modelSide_iff.2
      ⟨a0.symm, a1.symm, by rw [a2, hp]; norm_num⟩)
    have eb : N.top x = N.side (down p) := congrArg N.param (modelTop_eq_modelSide_iff.2
      ⟨b0.symm, b1.symm, by rw [b2, hp]; norm_num⟩)
    rw [← ea, ← eb]
    exact hX.glue x
  let s : C(sideFaces, X) :=
    ⟨fun p => if 0 ≤ (p : Space) 2 then i (M.side (up p)) else j (N.side (down p)), by
      refine continuous_if_le continuous_const hz (Continuous.continuousOn ?_)
        (Continuous.continuousOn ?_) fun p hp => hseam p hp.symm
      · exact i.continuous.comp (M.side.continuous.comp (continuous_sideAt.comp
          (continuous_id.prodMk ((continuous_const.mul hz).sub continuous_const))))
      · exact j.continuous.comp (N.side.continuous.comp (continuous_sideAt.comp
          (continuous_id.prodMk ((continuous_const.mul hz).add continuous_const))))⟩
  have hsu : ∀ p : sideFaces, 0 ≤ (p : Space) 2 → s p = i (M.side (up p)) :=
    fun p hp => if_pos hp
  have hsd : ∀ p : sideFaces, (p : Space) 2 ≤ 0 → s p = j (N.side (down p)) := fun p hp => by
    rcases hp.lt_or_eq with hp | hp
    · exact if_neg (not_le.2 hp)
    · exact (hsu p hp.ge).trans (hseam p hp)
  have htop : ∀ (x : standardSurface g) (p : sideFaces), (x : Space) 0 = (p : Space) 0 →
      (x : Space) 1 = (p : Space) 1 → (p : Space) 2 = 1 → i (M.top x) = s p := fun x p e0 e1 e2 => by
    obtain ⟨a0, a1, a2⟩ := hup p (by rw [e2]; norm_num)
    rw [hsu p (by rw [e2]; norm_num)]
    exact congrArg i (congrArg M.param (modelTop_eq_modelSide_iff.2
      ⟨e0.trans a0.symm, e1.trans a1.symm, by rw [a2, e2]; norm_num⟩))
  have hbot : ∀ (x : standardSurface f) (p : sideFaces), (x : Space) 0 = (p : Space) 0 →
      (x : Space) 1 = (p : Space) 1 → (p : Space) 2 = -1 → j (N.bottom x) = s p :=
    fun x p e0 e1 e2 => by
      obtain ⟨a0, a1, a2⟩ := hdown p (by rw [e2]; norm_num)
      rw [hsd p (by rw [e2]; norm_num)]
      exact congrArg j (congrArg N.param (modelBottom_eq_modelSide_iff.2
        ⟨e0.trans a0.symm, e1.trans a1.symm, by rw [a2, e2]; norm_num⟩))
  obtain ⟨m, hmt, hms, hmb⟩ := exists_map_modelSurface (i.comp M.top) s (j.comp N.bottom) htop hbot
  replace hmt : ∀ x, m (modelTop g f x) = i (M.top x) := hmt
  replace hmb : ∀ x, m (modelBottom g f x) = j (N.bottom x) := hmb
  -- the two halves of the model
  have hcases : ∀ p : modelSurface g f,
      (∃ c, m p = i (M.param c) ∧ (∀ x, c ≠ modelBottom g h x ∨ x ∈ boundary 2 (standardSurface h)) ∧
        ((∃ x, p = modelTop g f x ∧ c = modelTop g h x) ∨
          ∃ y, p = modelSide g f y ∧ 0 ≤ (y : Space) 2 ∧ c = modelSide g h (up y))) ∨
      ∃ c, m p = j (N.param c) ∧
        ((∃ x, p = modelBottom g f x ∧ c = modelBottom h f x) ∨
          ∃ y, p = modelSide g f y ∧ (y : Space) 2 < 0 ∧ c = modelSide h f (down y)) := by
    intro p
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨_, hmt x, fun z => Or.inl (modelTop_ne_modelBottom x z),
        Or.inl ⟨x, rfl, rfl⟩⟩
    · rcases le_or_gt 0 ((y : Space) 2) with hy | hy
      · refine Or.inl ⟨_, (hms y).trans (hsu y hy), fun z => ?_, Or.inr ⟨y, rfl, hy, rfl⟩⟩
        by_cases e : modelSide g h (up y) = modelBottom g h z
        · obtain ⟨e0, e1, -⟩ := modelBottom_eq_modelSide_iff.1 e.symm
          refine Or.inr ((boundary_standardSurface h).superset ?_)
          rw [mem_ofPred_eq, e0, e1]
          exact (up y).2.1
        · exact Or.inl e
      · exact Or.inr ⟨_, (hms y).trans (hsd y hy.le), Or.inr ⟨y, rfl, hy, rfl⟩⟩
    · exact Or.inr ⟨_, hmb x, Or.inl ⟨x, rfl, rfl⟩⟩
  -- the parametrisation is injective
  have hupinj : ∀ {y y' : sideFaces}, 0 ≤ (y : Space) 2 → 0 ≤ (y' : Space) 2 → up y = up y' →
      y = y' := by
    intro y y' hy hy' e
    obtain ⟨a0, a1, a2⟩ := hup y hy
    obtain ⟨b0, b1, b2⟩ := hup y' hy'
    rw [e] at a0 a1 a2
    exact Subtype.ext (eq_iff_coord.2 ⟨a0.symm.trans b0, a1.symm.trans b1,
      by linarith [a2.symm.trans b2]⟩)
  have hdowninj : ∀ {y y' : sideFaces}, (y : Space) 2 ≤ 0 → (y' : Space) 2 ≤ 0 →
      down y = down y' → y = y' := by
    intro y y' hy hy' e
    obtain ⟨a0, a1, a2⟩ := hdown y hy
    obtain ⟨b0, b1, b2⟩ := hdown y' hy'
    rw [e] at a0 a1 a2
    exact Subtype.ext (eq_iff_coord.2 ⟨a0.symm.trans b0, a1.symm.trans b1,
      by linarith [a2.symm.trans b2]⟩)
  have hside : ∀ (x : standardSurface g) (y : sideFaces), 0 ≤ (y : Space) 2 →
      modelTop g h x = modelSide g h (up y) → modelTop g f x = modelSide g f y := by
    intro x y hy e
    obtain ⟨a0, a1, a2⟩ := hup y hy
    obtain ⟨e0, e1, e2⟩ := modelTop_eq_modelSide_iff.1 e
    exact modelTop_eq_modelSide_iff.2 ⟨e0.trans a0, e1.trans a1, by linarith⟩
  have hside' : ∀ (x : standardSurface f) (y : sideFaces), (y : Space) 2 ≤ 0 →
      modelBottom h f x = modelSide h f (down y) → modelBottom g f x = modelSide g f y := by
    intro x y hy e
    obtain ⟨a0, a1, a2⟩ := hdown y hy
    obtain ⟨e0, e1, e2⟩ := modelBottom_eq_modelSide_iff.1 e
    exact modelBottom_eq_modelSide_iff.2 ⟨e0.trans a0, e1.trans a1, by linarith⟩
  have hcross : ∀ (c : modelSurface g h) (d : modelSurface h f), i (M.param c) = j (N.param d) →
      ∃ x, c = modelBottom g h x ∧ d = modelTop h f x := by
    intro c d e
    obtain ⟨x, ea, eb⟩ := hX.meet _ _ e
    exact ⟨x, M.isEmbedding_param.injective ea, N.isEmbedding_param.injective eb⟩
  have hlow : ∀ (p : modelSurface g f) (d : modelSurface h f),
      ((∃ x, p = modelBottom g f x ∧ d = modelBottom h f x) ∨
        ∃ y, p = modelSide g f y ∧ (y : Space) 2 < 0 ∧ d = modelSide h f (down y)) →
      ∀ x, d ≠ modelTop h f x := by
    rintro p d (⟨z, -, rfl⟩ | ⟨y, -, hy, rfl⟩) x e
    · exact modelTop_ne_modelBottom x z e.symm
    · have := (modelTop_eq_modelSide_iff.1 e.symm).2.2
      linarith [(hdown y hy.le).2.2]
  have hinj : Function.Injective m := by
    intro p q e
    rcases hcases p with ⟨c, hc, -, hp⟩ | ⟨c, hc, hp⟩ <;>
      rcases hcases q with ⟨d, hd, -, hq⟩ | ⟨d, hd, hq⟩ <;> rw [hc, hd] at e
    · have e' := M.isEmbedding_param.injective (hX.injective_left e)
      rcases hp with ⟨x, rfl, rfl⟩ | ⟨x, rfl, hx, rfl⟩ <;>
        rcases hq with ⟨y, rfl, rfl⟩ | ⟨y, rfl, hy, rfl⟩
      · rw [modelTop_injective e']
      · exact hside x y hy e'
      · exact (hside y x hx e'.symm).symm
      · rw [hupinj hx hy (modelSide_injective e')]
    · obtain ⟨x, -, rfl⟩ := hcross c d e
      exact absurd rfl (hlow q _ hq x)
    · obtain ⟨x, -, rfl⟩ := hcross d c e.symm
      exact absurd rfl (hlow p _ hp x)
    · have e' := N.isEmbedding_param.injective (hX.injective_right e)
      rcases hp with ⟨x, rfl, rfl⟩ | ⟨x, rfl, hx, rfl⟩ <;>
        rcases hq with ⟨y, rfl, rfl⟩ | ⟨y, rfl, hy, rfl⟩
      · rw [modelBottom_injective e']
      · exact hside' x y hy.le e'
      · exact (hside' y x hx.le e'.symm).symm
      · rw [hdowninj hx.le hy.le (modelSide_injective e')]
  -- its image is the boundary
  have hrange : range m = manifoldBoundary 3 X := by
    show range m = boundary 3 X
    rw [hXb]
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      rcases hcases p with ⟨c, hc, hns, -⟩ | ⟨c, hc, hp⟩
      · refine Or.inl ⟨_, ⟨M.param_mem_boundary c, ?_⟩, hc.symm⟩
        rintro ⟨x, hx, ex⟩
        rcases hns x with hne | hb
        · exact hne (M.isEmbedding_param.injective ex).symm
        · exact hx hb
      · refine Or.inr ⟨_, ⟨N.param_mem_boundary c, ?_⟩, hc.symm⟩
        rintro ⟨x, -, ex⟩
        exact hlow p c hp x (N.isEmbedding_param.injective ex).symm
    · rintro (⟨_, ⟨hu, hno⟩, rfl⟩ | ⟨_, ⟨hu, hno⟩, rfl⟩)
      · obtain ⟨c, rfl⟩ := M.range_param.symm.subset hu
        have key : ∀ y : sideFaces, i (M.param (modelSide g h y)) ∈ range m := fun y => by
          let y' := sideAt y (((y : Space) 2 + 1) / 2)
          obtain ⟨b0, b1, b2⟩ := coe_sideAt y (c := ((y : Space) 2 + 1) / 2)
            ⟨by linarith [(abs_le.1 y.2.2).1], by linarith [(abs_le.1 y.2.2).2]⟩
          have h0 : 0 ≤ (y' : Space) 2 := by linarith [b2, (abs_le.1 y.2.2).1]
          obtain ⟨a0, a1, a2⟩ := hup y' h0
          have e : up y' = y := Subtype.ext (eq_iff_coord.2
            ⟨a0.trans b0, a1.trans b1, by rw [a2, b2]; ring⟩)
          exact ⟨modelSide g f y', by rw [hms, hsu y' h0, e]; rfl⟩
        rcases modelSurface_cases' c with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
        · exact ⟨modelTop g f x, hmt x⟩
        · exact key y
        · have hx : x ∈ boundary 2 (standardSurface h) := by_contra fun hn => hno ⟨x, hn, rfl⟩
          have hr : max |(x : Space) 0| |(x : Space) 1| = 1 :=
            (boundary_standardSurface h).subset hx
          rw [modelBottom_eq_modelSide_iff (y := ⟨!₂[(x : Space) 0, (x : Space) 1, -1],
            by simpa using hr, by simp⟩) |>.2 ⟨by simp, by simp, by simp⟩]
          exact key _
      · obtain ⟨c, rfl⟩ := N.range_param.symm.subset hu
        have key : ∀ y : sideFaces, j (N.param (modelSide h f y)) ∈ range m := fun y => by
          let y' := sideAt y (((y : Space) 2 - 1) / 2)
          obtain ⟨b0, b1, b2⟩ := coe_sideAt y (c := ((y : Space) 2 - 1) / 2)
            ⟨by linarith [(abs_le.1 y.2.2).1], by linarith [(abs_le.1 y.2.2).2]⟩
          have h0 : (y' : Space) 2 ≤ 0 := by linarith [b2, (abs_le.1 y.2.2).2]
          obtain ⟨a0, a1, a2⟩ := hdown y' h0
          have e : down y' = y := Subtype.ext (eq_iff_coord.2
            ⟨a0.trans b0, a1.trans b1, by rw [a2, b2]; ring⟩)
          exact ⟨modelSide g f y', by rw [hms, hsd y' h0, e]; rfl⟩
        rcases modelSurface_cases' c with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
        · have hx : x ∈ boundary 2 (standardSurface h) := by_contra fun hn => hno ⟨x, hn, rfl⟩
          have hr : max |(x : Space) 0| |(x : Space) 1| = 1 :=
            (boundary_standardSurface h).subset hx
          rw [modelTop_eq_modelSide_iff (y := ⟨!₂[(x : Space) 0, (x : Space) 1, 1],
            by simpa using hr, by simp⟩) |>.2 ⟨by simp, by simp, by simp⟩]
          exact key _
        · exact key y
        · exact ⟨modelBottom g f x, hmb x⟩
  have hemb : IsEmbedding m := (m.continuous.isClosedEmbedding hinj).isEmbedding
  obtain ⟨o, ho⟩ := exists_preservesBoundaryOrientation hXm hemb hrange
    (hX.nonempty_orientation ⟨M.orientation⟩ ⟨N.orientation⟩)
  refine ⟨⟨X, hXm, inferInstance, hX.connectedSpace, o, m, hemb, hrange, ho⟩, i, j,
    hX.isClosedEmbedding_left.isEmbedding, hX.isClosedEmbedding_right.isEmbedding, hX.range_union,
    fun a b => ⟨hX.meet a b, fun ⟨x, ea, eb⟩ => ea ▸ eb ▸ hX.glue x⟩, hmt, hmb, ?_, ?_⟩
  · intro p q e0 e1 e2
    have hp : 0 ≤ (p : Space) 2 := by linarith [(abs_le.1 q.2.2).1]
    obtain ⟨a0, a1, a2⟩ := hup p hp
    have e : up p = q := Subtype.ext (eq_iff_coord.2
      ⟨a0.trans e0.symm, a1.trans e1.symm, a2.trans e2.symm⟩)
    show m (modelSide g f p) = _
    rw [hms, hsu p hp, e]
  · intro p q e0 e1 e2
    have hp : (p : Space) 2 ≤ 0 := by linarith [(abs_le.1 q.2.2).2]
    obtain ⟨a0, a1, a2⟩ := hdown p hp
    have e : down p = q := Subtype.ext (eq_iff_coord.2
      ⟨a0.trans e0.symm, a1.trans e1.symm, a2.trans e2.symm⟩)
    show m (modelSide g f p) = _
    rw [hms, hsd p hp, e]

end Cobordism

end FiniteTypeFoundations

end
