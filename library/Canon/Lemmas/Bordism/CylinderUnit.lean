/-
Gluing a cylinder to the outgoing end of a bordism gives back the bordism.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.DiffeomorphComp

/-!
# The right unit law for gluing of bordisms

Let `W` be a bordism from `M` to `N`, and let `C` be a bordism from `N` to itself which is a
cylinder: it is diffeomorphic to `[0, 1] × N` in such a way that its collars become the standard
collars `BordismB.cylinderInCollar` and `BordismB.cylinderOutCollar`.  Then `W` itself, with
suitable maps `W → W` and `C → W`, is a gluing of `W` and `C` along `N` in the sense of
`BordismB.IsGluing`.

The map `W → W` pushes the out-collar `[0, ∞) × N` of `W` into itself, so that its end `t = 0`
lands on the level `t = 1` (`Manifold.collarTwist` by a collar shift).  The map `C → W` fills the
part `t ≤ 1` of the collar by the cylinder, reparametrised so that the out-collar of the cylinder
becomes that of `W` (`BordismB.cylinderToOutCollar`).  No hypothesis on the orientation of `C` is
needed: it is determined by the collars.

## Main result

* `BordismB.exists_isGluing_cylinder_right`: the right unit law in recognition form.
-/

open scoped ContDiff Topology Manifold
open Set Manifold Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

section Seams

variable (C : BordismB N N)
  (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier))

/-- In a bordism whose in-collar is that of the cylinder, the incoming boundary is the level
`u = 0`. -/
theorem mem_inCollar_image_iff_of_cylinder
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar N.carrier p) (w : C.carrier) :
    w ∈ C.inCollar '' {p | p.1.1 0 = 0} ↔ ((e w).1 : ℝ) = 0 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hin]
    exact (cylinderInCollar_fst_eq_zero_iff p).2 hp
  · intro h
    refine ⟨(halfLineMk 0, (e w).2), ?_, ?_⟩
    · show halfLineCoord (halfLineMk 0) = 0
      simp
    · refine e.injective ?_
      show e (C.inCollar (halfLineMk 0, (e w).2)) = e w
      rw [hin]
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [h]
      refine (cylinderInCollar_fst_eq_zero_iff _).2 ?_
      show halfLineCoord (halfLineMk 0) = 0
      simp

/-- In a bordism whose out-collar is that of the cylinder, the outgoing boundary is the level
`u = 1`. -/
theorem mem_outCollar_image_iff_of_cylinder
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar N.carrier p) (w : C.carrier) :
    w ∈ C.outCollar '' {p | p.1.1 0 = 0} ↔ ((e w).1 : ℝ) = 1 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hout]
    exact (cylinderOutCollar_fst_eq_one_iff p).2 hp
  · intro h
    refine ⟨(halfLineMk 0, (e w).2), ?_, ?_⟩
    · show halfLineCoord (halfLineMk 0) = 0
      simp
    · refine e.injective ?_
      show e (C.outCollar (halfLineMk 0, (e w).2)) = e w
      rw [hout]
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [h]
      refine (cylinderOutCollar_fst_eq_one_iff _).2 ?_
      show halfLineCoord (halfLineMk 0) = 0
      simp

end Seams

section Right

variable (W : BordismB M N) (C : BordismB N N)
  (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier))
  {σ β : ℝ → ℝ}

/-- The map from a cylinder `C ≃ [0, 1] × N` onto the part `t ≤ 1` of the out-collar of `W`
given by a reparametrisation `β` of the interval: the point `(u, x)` goes to the collar point
with coordinates `(1 - β u, x)`. -/
def cylinderToOutCollar (β : ℝ → ℝ) (w : C.carrier) : W.carrier :=
  W.outCollar (halfLineMk (1 - β (e w).1), (e w).2)

/-- The shift of the out-collar of a bordism is continuous. -/
theorem continuous_collarTwist_outCollar (hσ : IsCollarShift σ) :
    Continuous (collarTwist W.outCollar σ) :=
  (contMDiff_collarTwist W.isLocalDiffeomorph_outCollar W.injective_outCollar hσ.contDiff
    (fun _ ht => hσ.nonneg ht) (R := 3) hσ.eq_self).continuous

/-- The shift of the out-collar of a bordism is injective. -/
theorem injective_collarTwist_outCollar (hσ : IsCollarShift σ) :
    Injective (collarTwist W.outCollar σ) :=
  injective_collarTwist W.injective_outCollar (fun _ ht => hσ.nonneg ht)
    hσ.strictMono.injective.injOn

/-- The image of the shift of the out-collar is the complement of the part `t < 1` of the
collar. -/
theorem range_collarTwist_outCollar (hσ : IsCollarShift σ) :
    range (collarTwist W.outCollar σ) = (W.outCollar '' {q | halfLineCoord q.1 < 1})ᶜ := by
  have h := range_collarTwist (c := W.outCollar) (φ := σ) W.injective_outCollar
    (by rw [hσ.apply_zero]; exact zero_le_one)
    (fun t ht => by rw [hσ.apply_zero]; exact hσ.one_le ht)
    (fun s hs => hσ.exists_eq (by rwa [hσ.apply_zero] at hs))
  rwa [hσ.apply_zero] at h

/-- The map from the cylinder to the out-collar is continuous. -/
theorem continuous_cylinderToOutCollar (hβ : IsCylinderReparam β) :
    Continuous (cylinderToOutCollar W C e β) := by
  have hc : Continuous W.outCollar := W.isLocalDiffeomorph_outCollar.contMDiff.continuous
  have he : Continuous e := e.continuous
  unfold cylinderToOutCollar
  refine hc.comp (Continuous.prodMk ?_ (continuous_snd.comp he))
  exact continuous_halfLineMk.comp (continuous_const.sub
    (hβ.contDiff.continuous.comp (continuous_subtype_val.comp (continuous_fst.comp he))))

/-- The map from the cylinder to the out-collar is injective. -/
theorem injective_cylinderToOutCollar (hβ : IsCylinderReparam β) :
    Injective (cylinderToOutCollar W C e β) := by
  intro w w' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (W.injective_outCollar h)
  have hc := congrArg halfLineCoord h1
  have hw := hβ.le_one (e w).1.2.2
  have hw' := hβ.le_one (e w').1.2.2
  rw [halfLineCoord_mk_of_nonneg (by linarith), halfLineCoord_mk_of_nonneg (by linarith)] at hc
  have h3 : ((e w).1 : ℝ) = (e w').1 := hβ.strictMono.injective (by linarith)
  exact e.injective (Prod.ext (Subtype.ext h3) h2)

/-- The image of the map from the cylinder contains the part `t ≤ 1` of the out-collar. -/
theorem image_subset_range_cylinderToOutCollar (hβ : IsCylinderReparam β) :
    W.outCollar '' {q | halfLineCoord q.1 ≤ 1} ⊆ range (cylinderToOutCollar W C e β) := by
  rintro _ ⟨q, hq, rfl⟩
  have hq' : halfLineCoord q.1 ≤ 1 := hq
  obtain ⟨u, hu, hβu⟩ := hβ.exists_eq (s := 1 - halfLineCoord q.1)
    ⟨by linarith, by linarith [halfLineCoord_nonneg q.1]⟩
  refine ⟨e.symm (⟨u, hu⟩, q.2), ?_⟩
  unfold cylinderToOutCollar
  rw [e.apply_symm_apply]
  show W.outCollar (halfLineMk (1 - β u), q.2) = W.outCollar q
  rw [hβu, sub_sub_cancel, halfLineMk_coord]

/-- The shifted bordism and the cylinder cover the bordism. -/
theorem range_union_cylinder_right (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β) :
    range (collarTwist W.outCollar σ) ∪ range (cylinderToOutCollar W C e β) = univ := by
  ext w
  simp only [mem_union, mem_univ, iff_true]
  by_cases hw : w ∈ W.outCollar '' {q | halfLineCoord q.1 < 1}
  · right
    obtain ⟨q, hq, rfl⟩ := hw
    exact image_subset_range_cylinderToOutCollar W C e hβ
      ⟨q, (show halfLineCoord q.1 ≤ 1 from le_of_lt hq), rfl⟩
  · left
    rw [range_collarTwist_outCollar W hσ]
    exact hw

/-- The shifted bordism and the cylinder meet exactly along the end of the collar and the
incoming end of the cylinder. -/
theorem collarTwist_eq_cylinderToOutCollar_iff (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β)
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar N.carrier p) (w₁ : W.carrier)
    (w₂ : C.carrier) :
    collarTwist W.outCollar σ w₁ = cylinderToOutCollar W C e β w₂ ↔ ∃ y : N.carrier,
      w₁ = W.outCollar (halfLineMk 0, y) ∧ w₂ = C.inCollar (halfLineMk 0, y) := by
  constructor
  · intro h
    by_cases hw₁ : w₁ ∈ range W.outCollar
    · obtain ⟨q, rfl⟩ := hw₁
      rw [collarTwist_apply W.injective_outCollar] at h
      unfold cylinderToOutCollar at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (W.injective_outCollar h)
      have hc := congrArg halfLineCoord h1
      have h3 := hσ.one_le (halfLineCoord_nonneg q.1)
      have h4 := hβ.nonneg (e w₂).1.2.1
      have h4' := hβ.le_one (e w₂).1.2.2
      rw [halfLineCoord_map (hσ.nonneg (halfLineCoord_nonneg q.1)),
        halfLineCoord_mk_of_nonneg (by linarith)] at hc
      have h5 : σ (halfLineCoord q.1) = σ 0 := by rw [hσ.apply_zero]; linarith
      have h6 : halfLineCoord q.1 = 0 := hσ.strictMono.injective h5
      have h7 : β (e w₂).1 = β 0 := by rw [hβ.apply_zero]; linarith
      have h8 : ((e w₂).1 : ℝ) = 0 := hβ.strictMono.injective h7
      refine ⟨q.2, ?_, ?_⟩
      · congr 1
        refine Prod.ext ?_ rfl
        show q.1 = halfLineMk 0
        rw [← halfLineMk_coord q.1, h6]
      · refine e.injective ?_
        show e w₂ = e (C.inCollar (halfLineMk 0, q.2))
        rw [hin]
        refine Prod.ext (Subtype.ext ?_) ?_
        · rw [h8]
          symm
          refine (cylinderInCollar_fst_eq_zero_iff _).2 ?_
          show halfLineCoord (halfLineMk 0) = 0
          simp
        · exact h2.symm
    · exfalso
      rw [collarTwist_of_notMem_range hw₁] at h
      exact hw₁ ⟨_, h.symm⟩
  · rintro ⟨y, rfl, rfl⟩
    rw [collarTwist_apply W.injective_outCollar]
    unfold cylinderToOutCollar
    rw [hin]
    congr 1
    refine Prod.ext ?_ rfl
    show halfLineMap σ (halfLineMk 0) =
      halfLineMk (1 - β ((cylinderInCollar N.carrier (halfLineMk 0, y)).1 : ℝ))
    have h0 : ((cylinderInCollar N.carrier (halfLineMk 0, y)).1 : ℝ) = 0 := by
      refine (cylinderInCollar_fst_eq_zero_iff _).2 ?_
      show halfLineCoord (halfLineMk 0) = 0
      simp
    rw [h0, hβ.apply_zero]
    unfold halfLineMap
    rw [halfLineCoord_mk_of_nonneg le_rfl, hσ.apply_zero, sub_zero]

/-- Off the end of the collar, the shift of the out-collar is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_collarTwist_outCollar (hσ : IsCollarShift σ) {w : W.carrier}
    (hw : w ∉ W.outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (collarTwist W.outCollar σ) w := by
  by_cases h : w ∈ range W.outCollar
  · obtain ⟨q, rfl⟩ := h
    have hq : 0 < halfLineCoord q.1 := by
      rcases (halfLineCoord_nonneg q.1).lt_or_eq with h | h
      · exact h
      · exact absurd ⟨q, h.symm, rfl⟩ hw
    exact isLocalDiffeomorphAt_collarTwist_apply W.isLocalDiffeomorph_outCollar
      W.injective_outCollar (hσ.isLocalDiffeomorphAt_prodMap hq)
  · refine isLocalDiffeomorphAt_collarTwist_of_notMem
      W.isLocalDiffeomorph_outCollar.contMDiff.continuous W.injective_outCollar (R := 3)
      hσ.eq_self ?_
    rintro ⟨q, -, rfl⟩
    exact h ⟨q, rfl⟩

/-- Off the end of the collar, the shift of the out-collar preserves orientation. -/
theorem preservesAt_collarTwist_outCollar (hσ : IsCollarShift σ) {w : W.carrier}
    (hw : w ∉ W.outCollar '' {p | p.1.1 0 = 0}) :
    W.orientation.PreservesAt W.orientation (collarTwist W.outCollar σ) w := by
  by_cases h : w ∈ range W.outCollar
  · obtain ⟨⟨p, x⟩, rfl⟩ := h
    have hq : 0 < halfLineCoord p := by
      rcases (halfLineCoord_nonneg p).lt_or_eq with h | h
      · exact h
      · exact absurd ⟨(p, x), h.symm, rfl⟩ hw
    exact Orientation.preservesAt_collarTwist_of_pos W.orientation
      W.isLocalDiffeomorph_outCollar W.injective_outCollar (R := 3) hσ.eq_self
      (fun p' hp' => hσ.isLocalDiffeomorphAt_prodMap hp') hq
  · refine Orientation.preservesAt_collarTwist_of_notMem W.orientation
      W.isLocalDiffeomorph_outCollar.contMDiff.continuous W.injective_outCollar (R := 3)
      hσ.eq_self ?_
    rintro ⟨q, -, rfl⟩
    exact h ⟨q, rfl⟩

/-- Off the incoming end of the cylinder, the map from the cylinder to the out-collar is a
local diffeomorphism. -/
theorem isLocalDiffeomorphAt_cylinderToOutCollar (hβ : IsCylinderReparam β)
    {w : C.carrier} (hw : 0 < ((e w).1 : ℝ)) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (cylinderToOutCollar W C e β) w := by
  have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun p : Icc (0 : ℝ) 1 × N.carrier => (halfLineMk (1 - β p.1), p.2)) (e w) :=
    hβ.isLocalDiffeomorphAt_prod_one_sub hw
  have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (W.outCollar ∘ fun p : Icc (0 : ℝ) 1 × N.carrier => (halfLineMk (1 - β p.1), p.2))
      (e w) :=
    IsLocalDiffeomorphAt.comp _ _ h1 (W.isLocalDiffeomorph_outCollar _)
  exact e.isLocalDiffeomorphAt_comp_diffeomorph_iff.2 h2

/-- Near the outgoing end of the cylinder, the map to the out-collar carries the out-collar of
the cylinder to the out-collar of the bordism. -/
theorem cylinderToOutCollar_outCollar (hβ : IsCylinderReparam β)
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar N.carrier p)
    (p : EuclideanHalfSpace 1 × N.carrier) (hp : halfLineCoord p.1 ≤ 1 / 14) :
    cylinderToOutCollar W C e β (C.outCollar p) = W.outCollar p := by
  unfold cylinderToOutCollar
  rw [hout]
  congr 1
  refine Prod.ext ?_ rfl
  show halfLineMk (1 - β ((cylinderOutCollar N.carrier p).1 : ℝ)) = p.1
  rw [cylinderOutCollar_fst, hβ.apply_one_sub_collarProfile (halfLineCoord_nonneg _) hp,
    sub_sub_cancel, halfLineMk_coord]

/-- Off the incoming end of the cylinder, the map from the cylinder to the out-collar preserves
orientation. -/
theorem preservesAt_cylinderToOutCollar (hβ : IsCylinderReparam β)
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar N.carrier p)
    {w : C.carrier} (hw : 0 < ((e w).1 : ℝ)) :
    C.orientation.PreservesAt W.orientation (cylinderToOutCollar W C e β) w := by
  set x : N.carrier := (e w).2 with hx
  -- the far end of the curve through `w`
  have he₀ : e (C.outCollar (halfLineMk 0, x)) = (⟨1, by simp⟩, x) := by
    rw [hout]
    refine Prod.ext (Subtype.ext ?_) rfl
    refine (cylinderOutCollar_fst_eq_one_iff _).2 ?_
    show halfLineCoord (halfLineMk 0) = 0
    simp
  have hpos₀ : 0 < ((e (C.outCollar (halfLineMk 0, x))).1 : ℝ) := by
    rw [he₀]
    exact one_pos
  have h₀ : C.orientation.PreservesAt W.orientation (cylinderToOutCollar W C e β)
      (C.outCollar (halfLineMk 0, x)) := by
    have hj : (halfLine.prod N.orientation).PreservesAt (-C.orientation) C.outCollar
        (halfLineMk 0, x) := C.reverses_outCollar _
    have hψj : (halfLine.prod N.orientation).PreservesAt (-W.orientation)
        (cylinderToOutCollar W C e β ∘ C.outCollar) (halfLineMk 0, x) := by
      refine (W.reverses_outCollar (halfLineMk 0, x)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {p : EuclideanHalfSpace 1 × N.carrier | halfLineCoord p.1 < 1 / 14} :=
        isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
      have hmem : ((halfLineMk 0, x) : EuclideanHalfSpace 1 × N.carrier) ∈
          {p : EuclideanHalfSpace 1 × N.carrier | halfLineCoord p.1 < 1 / 14} := by
        show halfLineCoord (halfLineMk 0) < 1 / 14
        simp
      filter_upwards [hopen.mem_nhds hmem] with p hp
      exact (cylinderToOutCollar_outCollar W C e hβ hout p (le_of_lt hp)).symm
    have key := Orientation.PreservesAt.of_comp_right hj hψj
      ((isLocalDiffeomorphAt_cylinderToOutCollar W C e hβ hpos₀).mdifferentiableAt (by simp))
      ((C.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
    exact Orientation.preservesAt_neg_neg_iff.1 key
  -- propagation along the curve `u ↦ (u, x)`, `0 < u ≤ 1`
  have hg : Continuous fun t : ℝ => e.symm (projIcc (0 : ℝ) 1 zero_le_one t, x) :=
    e.symm.continuous.comp (Continuous.prodMk continuous_projIcc continuous_const)
  have hU : IsPreconnected ((fun t : ℝ => e.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) ''
      Ioc (0 : ℝ) 1) := isPreconnected_Ioc.image _ hg.continuousOn
  refine h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU ?_ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine isLocalDiffeomorphAt_cylinderToOutCollar W C e hβ ?_
    rw [e.apply_symm_apply]
    show 0 < ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ)
    rw [projIcc_of_mem zero_le_one ⟨le_of_lt ht.1, ht.2⟩]
    exact ht.1
  · refine ⟨1, ⟨one_pos, le_rfl⟩, ?_⟩
    refine e.injective ?_
    show e (e.symm (projIcc (0 : ℝ) 1 zero_le_one 1, x)) = e (C.outCollar (halfLineMk 0, x))
    rw [e.apply_symm_apply, he₀]
    refine Prod.ext (Subtype.ext ?_) rfl
    simp
  · refine ⟨((e w).1 : ℝ), ⟨hw, (e w).1.2.2⟩, ?_⟩
    refine e.injective ?_
    show e (e.symm (projIcc (0 : ℝ) 1 zero_le_one ((e w).1 : ℝ), x)) = e w
    rw [e.apply_symm_apply, projIcc_val]

/-- Near the middle boundary, the bicollar of the shifted bordism and the cylinder is the
out-collar of the bordism, reparametrised by `s ↦ 1 - s`. -/
theorem bicollar_cylinder_right (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β)
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar N.carrier p) (p : ℝ × N.carrier)
    (hp1 : -1 ≤ p.1) (hp2 : p.1 ≤ 1 / 14) :
    bicollar W C (collarTwist W.outCollar σ) (cylinderToOutCollar W C e β) p =
      W.outCollar (halfLineMk (1 - p.1), p.2) := by
  unfold bicollar
  split_ifs with h
  · rw [collarTwist_apply W.injective_outCollar]
    congr 1
    refine Prod.ext ?_ rfl
    show halfLineMap σ (halfLineMk (-p.1)) = halfLineMk (1 - p.1)
    unfold halfLineMap
    rw [halfLineCoord_mk_of_nonneg (by linarith), hσ.eq_add_one _ (by linarith)]
    congr 1
    ring
  · have h' : 0 < p.1 := not_le.1 h
    unfold cylinderToOutCollar
    rw [hin]
    congr 1
    refine Prod.ext ?_ rfl
    show halfLineMk (1 - β ((cylinderInCollar N.carrier (halfLineMk p.1, p.2)).1 : ℝ)) =
      halfLineMk (1 - p.1)
    rw [cylinderInCollar_fst]
    show halfLineMk (1 - β (collarProfile (halfLineCoord (halfLineMk p.1)))) = _
    rw [halfLineCoord_mk_of_nonneg h'.le, hβ.apply_collarProfile h'.le hp2]

/-- The bicollar of the shifted bordism and the cylinder is a local diffeomorphism at the middle
boundary. -/
theorem isLocalDiffeomorphAt_bicollar_cylinder_right (hσ : IsCollarShift σ)
    (hβ : IsCylinderReparam β) (hin : ∀ p, e (C.inCollar p) = cylinderInCollar N.carrier p)
    (y : N.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (bicollar W C (collarTwist W.outCollar σ) (cylinderToOutCollar W C e β)) (0, y) := by
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun p : ℝ × N.carrier => (halfLineMk (1 - p.1), p.2)) (0, y) :=
    isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 m) (N := N.carrier) isRealCoord_halfLine
      (U := Ioo (-1) 1) (V := Ioo 0 2) isOpen_Ioo isOpen_Ioo (φ := fun s => 1 - s)
      (ψ := fun t => 1 - t) (by fun_prop) (by fun_prop)
      (fun t ht _ => ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩,
        by show (0 : ℝ) ≤ 1 - t; linarith [ht.2]⟩)
      (fun s hs _ => ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, mem_univ _⟩)
      (fun t _ _ => by ring) (fun s _ _ => by ring)
      (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (W.outCollar ∘ fun p : ℝ × N.carrier => (halfLineMk (1 - p.1), p.2)) (0, y) :=
    IsLocalDiffeomorphAt.comp _ _ h1 (W.isLocalDiffeomorph_outCollar _)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h2 ?_
  have hopen : IsOpen {p : ℝ × N.carrier | -1 < p.1 ∧ p.1 < 1 / 14} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hmem : ((0, y) : ℝ × N.carrier) ∈ {p : ℝ × N.carrier | -1 < p.1 ∧ p.1 < 1 / 14} :=
    ⟨by norm_num, by norm_num⟩
  filter_upwards [hopen.mem_nhds hmem] with p hp
  exact (bicollar_cylinder_right W C e hσ hβ hin p hp.1.le hp.2.le).symm

/-- **Right unit law, recognition form.**  Let `C` be a bordism from `N` to itself which is
diffeomorphic to `[0, 1] × N` in such a way that its collars become the collars of the cylinder.
Then every bordism `W` from `M` to `N` is a gluing of `W` and `C` along `N`. -/
theorem exists_isGluing_cylinder_right
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar N.carrier p)
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar N.carrier p) :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : C.carrier → W.carrier), IsGluing W C W j₁ j₂ := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have hseam : ∀ w : C.carrier, w ∉ C.inCollar '' {p | p.1.1 0 = 0} → 0 < ((e w).1 : ℝ) := by
    intro w hw
    rcases (e w).1.2.1.lt_or_eq with h | h
    · exact h
    · exact absurd ((mem_inCollar_image_iff_of_cylinder C e hin w).2 h.symm) hw
  refine ⟨collarTwist W.outCollar σ, cylinderToOutCollar W C e β, IsGluing.mk
    (continuous_collarTwist_outCollar W hσ) (continuous_cylinderToOutCollar W C e hβ)
    (injective_collarTwist_outCollar W hσ) (injective_cylinderToOutCollar W C e hβ)
    (range_union_cylinder_right W C e hσ hβ)
    (collarTwist_eq_cylinderToOutCollar_iff W C e hσ hβ hin)
    (fun w hw => isLocalDiffeomorphAt_collarTwist_outCollar W hσ hw)
    (fun w hw => preservesAt_collarTwist_outCollar W hσ hw)
    (fun w hw => isLocalDiffeomorphAt_cylinderToOutCollar W C e hβ (hseam w hw))
    (fun w hw => preservesAt_cylinderToOutCollar W C e hβ hout (hseam w hw))
    (isLocalDiffeomorphAt_bicollar_cylinder_right W C e hσ hβ hin)
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range
      (fun h => Set.disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ h) σ⟩
    ⟨1 / 14, by norm_num, fun p hp =>
      cylinderToOutCollar_outCollar W C e hβ hout p (le_of_lt hp)⟩⟩

end Right

end BordismB
