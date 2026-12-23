/-
Two copies of a cylinder `[0, 1] × X`, stacked, make the cylinder again.
-/
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Stacking two cylinders

The cylinder `[0, 1] × X` over a manifold `X` is the union of two copies of itself, placed end to
end.  For a collar shift `σ` and a cylinder reparametrisation `β` this file gives two maps of the
segment `[0, 1]` to itself:

* `BordismB.stackLower σ`, which pushes the collar of the end `1` into itself, so that the end
  `1` lands on the level of collar coordinate `1`, and is the identity on `[0, 1/2]`;
* `BordismB.stackUpper β`, which maps the segment onto the part of the collar of the end `1`
  with collar coordinate at most `1`, and is the identity near the end `1`.

The maps `(u, x) ↦ (stackLower σ u, x)` and `(u, x) ↦ (stackUpper β u, x)` of `[0, 1] × X` are
continuous and injective, their images cover the cylinder and meet along the image of the end
`{1} × X` of the first copy, which is the image of the end `{0} × X` of the second; they are
local diffeomorphisms off these ends, the two collars of the seam make a smooth bicollar, and the
maps keep the collar of the end `{0} × X`, respectively `{1} × X`.  These are the clauses which
say that the cylinder is a gluing of two copies of itself, for all the notions of gluing of
bordisms, with or without corners.
-/

open scoped ContDiff Topology Manifold
open Set Function Manifold

noncomputable section

/-- The points of the half line with nonpositive parameter are the end point. -/
theorem Manifold.halfLineMk_of_nonpos {t : ℝ} (ht : t ≤ 0) : halfLineMk t = halfLineMk 0 :=
  halfLine_ext (by rw [halfLineCoord_mk, halfLineCoord_mk, max_eq_right ht, max_self])

namespace BordismB

variable {σ β : ℝ → ℝ}

/-- The self-map of the segment `[0, 1]` which moves the collar of the end `1` along itself by
the function `σ` of the collar coordinate, and fixes the rest of the segment. -/
def stackLower (σ : ℝ → ℝ) (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  (collarTwist (cylinderOutCollar Unit) σ (u, ())).1

/-- The self-map of the segment `[0, 1]` which sends `u` to the point of the collar of the end
`1` with collar coordinate `1 - β u`. -/
def stackUpper (β : ℝ → ℝ) (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  (cylinderOutCollar Unit (halfLineMk (1 - β u), ())).1

/-- The map `stackUpper β` takes its values in the upper half of the segment. -/
theorem half_lt_stackUpper (β : ℝ → ℝ) (u : Icc (0 : ℝ) 1) : 1 / 2 < (stackUpper β u : ℝ) :=
  cylinderOutCollar_fst_gt _

section Formulas

variable {X : Type}

/-- The twist of the collar of the end `{1} × X` of the cylinder acts on the segment coordinate
only, by `stackLower`. -/
theorem collarTwist_cylinderOutCollar (σ : ℝ → ℝ) (w : Icc (0 : ℝ) 1 × X) :
    collarTwist (cylinderOutCollar X) σ w = (stackLower σ w.1, w.2) := by
  by_cases hw : w ∈ range (cylinderOutCollar X)
  · obtain ⟨q, rfl⟩ := hw
    rw [collarTwist_apply injective_cylinderOutCollar]
    have h : stackLower σ (cylinderOutCollar X q).1 =
        (cylinderOutCollar Unit (halfLineMap σ q.1, ())).1 := by
      show (collarTwist (cylinderOutCollar Unit) σ (cylinderOutCollar Unit (q.1, ()))).1 = _
      rw [collarTwist_apply injective_cylinderOutCollar]
    rw [h]
    rfl
  · rw [collarTwist_of_notMem_range hw]
    have hw' : ((w.1, ()) : Icc (0 : ℝ) 1 × Unit) ∉ range (cylinderOutCollar Unit) := by
      rw [range_cylinderOutCollar] at hw ⊢
      exact hw
    show w = ((collarTwist (cylinderOutCollar Unit) σ (w.1, ())).1, w.2)
    rw [collarTwist_of_notMem_range hw']

/-- The map `(u, x) ↦ (stackLower σ u, x)` is the twist of the collar of the end `{1} × X`. -/
theorem prodMap_stackLower_eq (σ : ℝ → ℝ) :
    (Prod.map (stackLower σ) id : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × X) =
      collarTwist (cylinderOutCollar X) σ :=
  funext fun w => (collarTwist_cylinderOutCollar σ w).symm

/-- The map `(u, x) ↦ (stackUpper β u, x)` sends `(u, x)` to the point of the collar of the end
`{1} × X` with coordinates `(1 - β u, x)`. -/
theorem prodMap_stackUpper_apply (β : ℝ → ℝ) (w : Icc (0 : ℝ) 1 × X) :
    (Prod.map (stackUpper β) id w : Icc (0 : ℝ) 1 × X) =
      cylinderOutCollar X (halfLineMk (1 - β w.1), w.2) :=
  rfl

/-- The map `(u, x) ↦ (stackLower σ u, x)` is injective. -/
theorem injective_prodMap_stackLower (hσ : IsCollarShift σ) :
    Injective (Prod.map (stackLower σ) id : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × X) := by
  rw [prodMap_stackLower_eq]
  exact injective_collarTwist injective_cylinderOutCollar (fun _ ht => hσ.nonneg ht)
    hσ.strictMono.injective.injOn

/-- The map `(u, x) ↦ (stackUpper β u, x)` is injective. -/
theorem injective_prodMap_stackUpper (hβ : IsCylinderReparam β) :
    Injective (Prod.map (stackUpper β) id : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × X) := by
  intro w w' h
  rw [prodMap_stackUpper_apply, prodMap_stackUpper_apply] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (injective_cylinderOutCollar h)
  have hc := congrArg halfLineCoord h1
  have hw := hβ.le_one w.1.2.2
  have hw' := hβ.le_one w'.1.2.2
  rw [halfLineCoord_mk_of_nonneg (by linarith), halfLineCoord_mk_of_nonneg (by linarith)] at hc
  have h3 : (w.1 : ℝ) = w'.1 := hβ.strictMono.injective (by linarith)
  exact Prod.ext (Subtype.ext h3) h2

/-- The image of `(u, x) ↦ (stackLower σ u, x)` is the complement of the part of the collar of
the end `{1} × X` with collar coordinate less than `1`. -/
theorem range_prodMap_stackLower (hσ : IsCollarShift σ) :
    range (Prod.map (stackLower σ) id : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × X) =
      (cylinderOutCollar X '' {q | halfLineCoord q.1 < 1})ᶜ := by
  rw [prodMap_stackLower_eq]
  have h := range_collarTwist (c := cylinderOutCollar X) (φ := σ) injective_cylinderOutCollar
    (by rw [hσ.apply_zero]; exact zero_le_one)
    (fun t ht => by rw [hσ.apply_zero]; exact hσ.one_le ht)
    (fun s hs => hσ.exists_eq (by rwa [hσ.apply_zero] at hs))
  rwa [hσ.apply_zero] at h

/-- The image of `(u, x) ↦ (stackUpper β u, x)` contains the part of the collar of the end
`{1} × X` with collar coordinate at most `1`. -/
theorem image_subset_range_prodMap_stackUpper (hβ : IsCylinderReparam β) :
    cylinderOutCollar X '' {q | halfLineCoord q.1 ≤ 1} ⊆
      range (Prod.map (stackUpper β) id : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × X) := by
  rintro _ ⟨q, hq, rfl⟩
  have hq' : halfLineCoord q.1 ≤ 1 := hq
  obtain ⟨u, hu, hβu⟩ := hβ.exists_eq (s := 1 - halfLineCoord q.1)
    ⟨by linarith, by linarith [halfLineCoord_nonneg q.1]⟩
  refine ⟨(⟨u, hu⟩, q.2), ?_⟩
  rw [prodMap_stackUpper_apply]
  show cylinderOutCollar X (halfLineMk (1 - β u), q.2) = cylinderOutCollar X q
  rw [hβu, sub_sub_cancel, halfLineMk_coord]

/-- The two copies of the cylinder cover the cylinder. -/
theorem range_prodMap_stackLower_union (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β) :
    range (Prod.map (stackLower σ) id : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × X) ∪
      range (Prod.map (stackUpper β) id : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × X) = univ := by
  ext w
  simp only [mem_union, mem_univ, iff_true]
  by_cases hw : w ∈ cylinderOutCollar X '' {q | halfLineCoord q.1 < 1}
  · right
    obtain ⟨q, hq, rfl⟩ := hw
    exact image_subset_range_prodMap_stackUpper hβ
      ⟨q, (show halfLineCoord q.1 ≤ 1 from le_of_lt hq), rfl⟩
  · left
    rw [range_prodMap_stackLower hσ]
    exact hw

/-- The two copies of the cylinder meet exactly along the end `{1} × X` of the first, which is
identified with the end `{0} × X` of the second. -/
theorem prodMap_stackLower_eq_prodMap_stackUpper_iff (hσ : IsCollarShift σ)
    (hβ : IsCylinderReparam β) (w₁ w₂ : Icc (0 : ℝ) 1 × X) :
    (Prod.map (stackLower σ) id w₁ : Icc (0 : ℝ) 1 × X) = Prod.map (stackUpper β) id w₂ ↔
      ∃ x : X, w₁ = cylinderOutCollar X (halfLineMk 0, x) ∧
        w₂ = cylinderInCollar X (halfLineMk 0, x) := by
  rw [prodMap_stackLower_eq, prodMap_stackUpper_apply]
  constructor
  · intro h
    by_cases hw₁ : w₁ ∈ range (cylinderOutCollar X)
    · obtain ⟨q, rfl⟩ := hw₁
      rw [collarTwist_apply injective_cylinderOutCollar] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (injective_cylinderOutCollar h)
      have hc := congrArg halfLineCoord h1
      have h3 := hσ.one_le (halfLineCoord_nonneg q.1)
      have h4 := hβ.nonneg w₂.1.2.1
      have h4' := hβ.le_one w₂.1.2.2
      rw [halfLineCoord_map (hσ.nonneg (halfLineCoord_nonneg q.1)),
        halfLineCoord_mk_of_nonneg (by linarith)] at hc
      have h5 : σ (halfLineCoord q.1) = σ 0 := by rw [hσ.apply_zero]; linarith
      have h6 : halfLineCoord q.1 = 0 := hσ.strictMono.injective h5
      have h7 : β w₂.1 = β 0 := by rw [hβ.apply_zero]; linarith
      have h8 : (w₂.1 : ℝ) = 0 := hβ.strictMono.injective h7
      refine ⟨q.2, ?_, ?_⟩
      · congr 1
        refine Prod.ext ?_ rfl
        show q.1 = halfLineMk 0
        rw [← halfLineMk_coord q.1, h6]
      · refine Prod.ext (Subtype.ext ?_) ?_
        · rw [h8]
          symm
          refine (cylinderInCollar_fst_eq_zero_iff _).2 ?_
          show halfLineCoord (halfLineMk 0) = 0
          simp
        · exact h2.symm
    · exfalso
      rw [collarTwist_of_notMem_range hw₁] at h
      exact hw₁ ⟨_, h.symm⟩
  · rintro ⟨x, rfl, rfl⟩
    rw [collarTwist_apply injective_cylinderOutCollar]
    congr 1
    refine Prod.ext ?_ rfl
    show halfLineMap σ (halfLineMk 0) =
      halfLineMk (1 - β ((cylinderInCollar X (halfLineMk 0, x)).1 : ℝ))
    have h0 : ((cylinderInCollar X (halfLineMk 0, x)).1 : ℝ) = 0 := by
      refine (cylinderInCollar_fst_eq_zero_iff _).2 ?_
      show halfLineCoord (halfLineMk 0) = 0
      simp
    rw [h0, hβ.apply_zero]
    unfold halfLineMap
    rw [halfLineCoord_mk_of_nonneg le_rfl, hσ.apply_zero, sub_zero]

/-- The map `(u, x) ↦ (stackLower σ u, x)` keeps the collar of the end `{0} × X`. -/
theorem prodMap_stackLower_cylinderInCollar (σ : ℝ → ℝ) (p : EuclideanHalfSpace 1 × X) :
    (Prod.map (stackLower σ) id (cylinderInCollar X p) : Icc (0 : ℝ) 1 × X) =
      cylinderInCollar X p := by
  rw [prodMap_stackLower_eq]
  exact collarTwist_of_notMem_range
    (fun h => Set.disjoint_left.1 disjoint_range_cylinderCollars ⟨p, rfl⟩ h) σ

/-- Near the end `{1} × X`, the map `(u, x) ↦ (stackUpper β u, x)` keeps the collar of that
end. -/
theorem prodMap_stackUpper_cylinderOutCollar (hβ : IsCylinderReparam β)
    (p : EuclideanHalfSpace 1 × X) (hp : halfLineCoord p.1 ≤ 1 / 14) :
    (Prod.map (stackUpper β) id (cylinderOutCollar X p) : Icc (0 : ℝ) 1 × X) =
      cylinderOutCollar X p := by
  rw [prodMap_stackUpper_apply]
  congr 1
  refine Prod.ext ?_ rfl
  show halfLineMk (1 - β ((cylinderOutCollar X p).1 : ℝ)) = p.1
  rw [cylinderOutCollar_fst, hβ.apply_one_sub_collarProfile (halfLineCoord_nonneg _) hp,
    sub_sub_cancel, halfLineMk_coord]

/-- Near the seam, the bicollar of the two copies of the cylinder is the collar of the end
`{1} × X`, reparametrised by `s ↦ 1 - s`. -/
theorem stackBicollar_eq (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β) (p : ℝ × X)
    (hp1 : -1 ≤ p.1) (hp2 : p.1 ≤ 1 / 14) :
    (if p.1 ≤ 0 then
        (Prod.map (stackLower σ) id (cylinderOutCollar X (halfLineMk (-p.1), p.2)) :
          Icc (0 : ℝ) 1 × X)
      else Prod.map (stackUpper β) id (cylinderInCollar X (halfLineMk p.1, p.2))) =
      cylinderOutCollar X (halfLineMk (1 - p.1), p.2) := by
  split_ifs with h
  · rw [prodMap_stackLower_eq, collarTwist_apply injective_cylinderOutCollar]
    congr 1
    refine Prod.ext ?_ rfl
    show halfLineMap σ (halfLineMk (-p.1)) = halfLineMk (1 - p.1)
    unfold halfLineMap
    rw [halfLineCoord_mk_of_nonneg (by linarith), hσ.eq_add_one _ (by linarith)]
    congr 1
    ring
  · have h' : 0 < p.1 := not_le.1 h
    rw [prodMap_stackUpper_apply]
    congr 1
    refine Prod.ext ?_ rfl
    show halfLineMk (1 - β ((cylinderInCollar X (halfLineMk p.1, p.2)).1 : ℝ)) =
      halfLineMk (1 - p.1)
    rw [cylinderInCollar_fst]
    show halfLineMk (1 - β (collarProfile (halfLineCoord (halfLineMk p.1)))) = _
    rw [halfLineCoord_mk_of_nonneg h'.le, hβ.apply_collarProfile h'.le hp2]

end Formulas

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type} [TopologicalSpace X] [ChartedSpace H X]

include I in
/-- The map `(u, x) ↦ (stackLower σ u, x)` of the cylinder over a compact manifold is
continuous. -/
theorem continuous_prodMap_stackLower [T2Space X] [CompactSpace X] (hσ : IsCollarShift σ) :
    Continuous (Prod.map (stackLower σ) id : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × X) := by
  rw [prodMap_stackLower_eq]
  exact (contMDiff_collarTwist (I := (𝓡∂ 1).prod I) (J := I) isLocalDiffeomorph_cylinderOutCollar
    injective_cylinderOutCollar hσ.contDiff (fun _ ht => hσ.nonneg ht) (R := 3)
    hσ.eq_self).continuous

omit [ChartedSpace H X] in
/-- The map `(u, x) ↦ (stackUpper β u, x)` is continuous. -/
theorem continuous_prodMap_stackUpper (hβ : IsCylinderReparam β) :
    Continuous (Prod.map (stackUpper β) id : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × X) := by
  have h : (Prod.map (stackUpper β) id : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × X) =
      fun w => (projIcc 0 1 zero_le_one
        (1 - collarProfile (halfLineCoord (halfLineMk (1 - β w.1)))), w.2) := rfl
  rw [h]
  have hcp : Continuous fun w : Icc (0 : ℝ) 1 × X =>
      collarProfile (halfLineCoord (halfLineMk (1 - β w.1))) := by
    unfold collarProfile
    refine Continuous.div ?_ ?_ ?_
    · exact continuous_halfLineCoord.comp (continuous_halfLineMk.comp (continuous_const.sub
        (hβ.contDiff.continuous.comp (continuous_subtype_val.comp continuous_fst))))
    · exact continuous_const.add (continuous_const.mul (continuous_halfLineCoord.comp
        (continuous_halfLineMk.comp (continuous_const.sub
          (hβ.contDiff.continuous.comp (continuous_subtype_val.comp continuous_fst))))))
    · intro w
      have := halfLineCoord_nonneg (halfLineMk (1 - β w.1))
      linarith
  exact (continuous_projIcc.comp (continuous_const.sub hcp)).prodMk continuous_snd

/-- Off the end `{1} × X`, the map `(u, x) ↦ (stackLower σ u, x)` of the cylinder over a compact
manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_prodMap_stackLower [T2Space X] [CompactSpace X]
    (hσ : IsCollarShift σ) {w : Icc (0 : ℝ) 1 × X}
    (hw : w ∉ cylinderOutCollar X '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
      (Prod.map (stackLower σ) id : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × X) w := by
  rw [prodMap_stackLower_eq]
  by_cases h : w ∈ range (cylinderOutCollar X)
  · obtain ⟨q, rfl⟩ := h
    have hq : 0 < halfLineCoord q.1 := by
      rcases (halfLineCoord_nonneg q.1).lt_or_eq with h | h
      · exact h
      · exact absurd ⟨q, h.symm, rfl⟩ hw
    exact isLocalDiffeomorphAt_collarTwist_apply isLocalDiffeomorph_cylinderOutCollar
      injective_cylinderOutCollar (hσ.isLocalDiffeomorphAt_prodMap hq)
  · refine isLocalDiffeomorphAt_collarTwist_of_notMem
      (isLocalDiffeomorph_cylinderOutCollar (I := I)).contMDiff.continuous
      injective_cylinderOutCollar (R := 3) hσ.eq_self ?_
    rintro ⟨q, -, rfl⟩
    exact h ⟨q, rfl⟩

/-- Off the end `{0} × X`, the map `(u, x) ↦ (stackUpper β u, x)` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_prodMap_stackUpper (hβ : IsCylinderReparam β)
    {w : Icc (0 : ℝ) 1 × X} (hw : w ∉ cylinderInCollar X '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
      (Prod.map (stackUpper β) id : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × X) w := by
  have hw0 : 0 < (w.1 : ℝ) := by
    rcases w.1.2.1.lt_or_eq with h | h
    · exact h
    · refine absurd ⟨(halfLineMk 0, w.2), ?_, ?_⟩ hw
      · show halfLineCoord (halfLineMk 0) = 0
        simp
      · refine Prod.ext (Subtype.ext ?_) rfl
        rw [← h]
        refine (cylinderInCollar_fst_eq_zero_iff _).2 ?_
        show halfLineCoord (halfLineMk 0) = 0
        simp
  have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
      (fun p : Icc (0 : ℝ) 1 × X => (halfLineMk (1 - β p.1), p.2)) w :=
    hβ.isLocalDiffeomorphAt_prod_one_sub hw0
  exact IsLocalDiffeomorphAt.comp _ _ h1 (isLocalDiffeomorph_cylinderOutCollar _)

/-- The bicollar of the two copies of the cylinder is a local diffeomorphism at the seam. -/
theorem isLocalDiffeomorphAt_stackBicollar (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β)
    (x : X) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) ∞
      (fun p : ℝ × X => if p.1 ≤ 0 then
          (Prod.map (stackLower σ) id (cylinderOutCollar X (halfLineMk (-p.1), p.2)) :
            Icc (0 : ℝ) 1 × X)
        else Prod.map (stackUpper β) id (cylinderInCollar X (halfLineMk p.1, p.2))) (0, x) := by
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) ∞
      (fun p : ℝ × X => (halfLineMk (1 - p.1), p.2)) (0, x) :=
    isRealCoord_real.isLocalDiffeomorphAt_prod (I := I) (N := X) isRealCoord_halfLine
      (U := Ioo (-1) 1) (V := Ioo 0 2) isOpen_Ioo isOpen_Ioo (φ := fun s => 1 - s)
      (ψ := fun t => 1 - t) (by fun_prop) (by fun_prop)
      (fun t ht _ => ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩,
        by show (0 : ℝ) ≤ 1 - t; linarith [ht.2]⟩)
      (fun s hs _ => ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, mem_univ _⟩)
      (fun t _ _ => by ring) (fun s _ _ => by ring)
      (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) ∞
      (cylinderOutCollar X ∘ fun p : ℝ × X => (halfLineMk (1 - p.1), p.2)) (0, x) :=
    IsLocalDiffeomorphAt.comp _ _ h1 (isLocalDiffeomorph_cylinderOutCollar _)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h2 ?_
  have hopen : IsOpen {p : ℝ × X | -1 < p.1 ∧ p.1 < 1 / 14} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hmem : ((0, x) : ℝ × X) ∈ {p : ℝ × X | -1 < p.1 ∧ p.1 < 1 / 14} :=
    ⟨by norm_num, by norm_num⟩
  filter_upwards [hopen.mem_nhds hmem] with p hp
  exact (stackBicollar_eq hσ hβ p hp.1.le hp.2.le).symm

end Smooth

end BordismB
