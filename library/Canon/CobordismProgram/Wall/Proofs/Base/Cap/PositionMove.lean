import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Signed permutations of the positions

A permutation of finitely many position coordinates with signs keeps the times and the parameters,
so it carries bordisms to bordisms over the same intervals and commutes with reindexing: with the
fields moved by it, it is a map of the bordisms with fields of any kind.

## Main definitions

* `CobordismProgram.Walls.PositionPerm`: the signed permutations.
* `CobordismProgram.Walls.PositionPerm.place`, `movedFamily`: the moves of places and families.
* `CobordismProgram.Walls.positionMove D T`: the map of bordisms with fields.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (value fieldBord)

noncomputable section

namespace CobordismProgram.Walls

/-- A signed permutation of finitely many positions. -/
structure PositionPerm where
  /-- Where each new position comes from. -/
  perm : Equiv.Perm ℕ
  /-- The sign of each new position. -/
  sign : ℕ → ℝ
  sign_mul_self : ∀ r, sign r * sign r = 1
  /-- Positions from here on are kept in their places. -/
  bound : ℕ
  perm_eq_self : ∀ r, bound ≤ r → perm r = r

namespace PositionPerm

variable (T : PositionPerm)

/-- The inverse signed permutation. -/
def symm : PositionPerm where
  perm := T.perm.symm
  sign r := T.sign (T.perm.symm r)
  sign_mul_self _ := T.sign_mul_self _
  bound := T.bound
  perm_eq_self r hr := (Equiv.symm_apply_eq _).2 (T.perm_eq_self r hr).symm

/-- Positions below a bound come from positions below it. -/
theorem perm_lt {N : ℕ} (hN : T.bound ≤ N) {r : ℕ} (hr : r < N) : T.perm r < N := by
  by_contra h
  have h' := T.perm_eq_self (T.perm r) (hN.trans (not_lt.1 h))
  exact h (lt_of_eq_of_lt (T.perm.injective h') hr)

variable {n l : ℕ}

/-- The places moved: positions permuted with signs, times kept. -/
def place (n : ℕ) : Ambient n →L[ℝ] Ambient n :=
  (ContinuousLinearMap.pi fun r ↦ T.sign r •
    (ContinuousLinearMap.proj (T.perm r)).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))).prod
    (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ))

/-- The positions of a moved vector. -/
@[simp]
theorem place_fst (e : Ambient n) (r : ℕ) :
    (T.place n e).1 r = T.sign r * e.1 (T.perm r) := rfl

/-- The inverse move undoes the move. -/
@[simp]
theorem symm_place_place (e : Ambient n) : T.symm.place n (T.place n e) = e := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  simp [symm, ← mul_assoc, T.sign_mul_self]

/-- The move undoes the inverse one. -/
@[simp]
theorem place_symm_place (e : Ambient n) : T.place n (T.symm.place n e) = e := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  simp [symm, ← mul_assoc, T.sign_mul_self]

/-- The moved point, the parameter kept. -/
def point (p : Point n l) : Point n l := (T.place n p.1, p.2)

/-- The move undoes the inverse one on points. -/
@[simp]
theorem point_symm_point (p : Point n l) : T.point (T.symm.point p) = p :=
  Prod.ext (T.place_symm_place p.1) rfl

/-- The inverse move undoes the move on points. -/
@[simp]
theorem symm_point_point (p : Point n l) : T.symm.point (T.point p) = p :=
  Prod.ext (T.symm_place_place p.1) rfl

/-- Moves of points are continuous. -/
theorem continuous_point : Continuous (T.point (n := n) (l := l)) :=
  ((T.place n).continuous.comp continuous_fst).prodMk continuous_snd

/-- Vertical tangent spaces of moved sets are moved. -/
theorem verticalTangent_moved (M : Set (Point n l)) (p : Point n l) :
    verticalTangent (T.symm.point ⁻¹' M) p =
      (verticalTangent M (T.symm.point p)).map (T.place n : Ambient n →ₗ[ℝ] Ambient n) := by
  have key : ∀ (S : PositionPerm) (M : Set (Point n l)) (p : Point n l),
      (verticalTangent (S.point ⁻¹' M) p).map (S.place n : Ambient n →ₗ[ℝ] Ambient n) ≤
        verticalTangent M (S.point p) := fun S M p ↦ by
    rw [verticalTangent, Submodule.map_span, Submodule.span_le, image_subset_iff]
    intro v hv
    refine Submodule.subset_span ?_
    have himage : S.place n '' fibre (S.point ⁻¹' M) p.2 ⊆ fibre M (S.point p).2 :=
      image_subset_iff.2 fun e he ↦ he
    obtain ⟨α, Fl, hFl, c, d, hd, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    have := hFl
    refine mem_tangentConeAt_of_seq Fl c (fun r ↦ S.place n (d r)) ?_
      (hmem.mono fun r hr ↦ himage ⟨_, hr, map_add _ _ _⟩) ?_
    · simpa [Function.comp_def] using ((S.place n).continuous.tendsto 0).comp hd
    · simpa [Function.comp_def, map_smul] using ((S.place n).continuous.tendsto v).comp hlim
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · exact ⟨_, key T.symm M p ⟨v, hv, rfl⟩, T.place_symm_place v⟩
  · have h := key T (T.symm.point ⁻¹' M) (T.symm.point p)
    rw [← preimage_comp, show T.symm.point ∘ T.point = id from
      funext T.symm_point_point, preimage_id] at h
    rwa [point_symm_point] at h

/-- The move in finitely many coordinates. -/
def chart {N : ℕ} (hN : T.bound ≤ N) :
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.pi fun r : Fin N ↦ T.sign r •
    (ContinuousLinearMap.proj (⟨T.perm r, T.perm_lt hN r.2⟩ : Fin N)).comp
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ))).prod
    (ContinuousLinearMap.snd ℝ _ _)

/-- The inclusion of finitely many coordinates commutes with the move. -/
theorem point_inclPoint {N : ℕ} (hN : T.bound ≤ N)
    (q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :
    T.point (inclPoint N q) = inclPoint N (Prod.map (T.chart hN) id q) := by
  refine Prod.ext (Prod.ext (funext fun r ↦ ?_) rfl) rfl
  by_cases h : r < N
  · simp [point, inclPoint, chart, h, T.perm_lt hN h]
  · simp [point, inclPoint, h, T.perm_eq_self r (hN.trans (not_lt.1 h))]

/-- Moving back in finitely many coordinates. -/
theorem symm_chart_chart {N : ℕ} (hN : T.bound ≤ N) (e : (Fin N → ℝ) × (Fin n → ℝ)) :
    T.symm.chart (n := n) hN (T.chart hN e) = e := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  simp [chart, symm, ← mul_assoc, T.sign_mul_self]

/-- Moving undoes moving back in finitely many coordinates. -/
theorem chart_symm_chart {N : ℕ} (hN : T.bound ≤ N)
    (q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :
    Prod.map (T.chart hN) id (Prod.map (T.symm.chart (n := n) hN) id q) = q := by
  refine Prod.ext (Prod.ext (funext fun r ↦ ?_) rfl) rfl
  simp [chart, symm, ← mul_assoc, T.sign_mul_self]

/-- A moved set of points is a family of bordisms over the same grid. -/
theorem isBordismFamily_moved {k : Fin n → ℕ} {I : IntervalGrid k l} {M : Set (Point n l)}
    (h : IsBordismFamily I M) : IsBordismFamily I (T.symm.point ⁻¹' M) where
  mem_box p hp := h.mem_box (T.symm.point p) hp
  exists_chart := by
    obtain ⟨N₀, hN₀⟩ := h.exists_chart_le
    obtain ⟨hz, hsub⟩ := hN₀ (max N₀ T.bound) (le_max_left _ _)
    have hb : T.bound ≤ max N₀ T.bound := le_max_right _ _
    refine ⟨max N₀ T.bound, fun p hp r hr ↦ ?_, ?_⟩
    · have e : T.symm.perm r = r := T.symm.perm_eq_self r (hb.trans hr)
      have := hz (T.symm.point p) hp r hr
      rw [point, place_fst, e] at this
      exact (mul_eq_zero.1 this).resolve_left
        (left_ne_zero_of_mul_eq_one (T.symm.sign_mul_self r))
    · convert hsub.image_of_retraction (T.chart hb) (T.symm.chart hb) (T.symm_chart_chart hb)
        using 1
      ext q
      refine ⟨fun hq ↦ ⟨Prod.map (T.symm.chart (n := n) hb) id q, ?_, ?_⟩, ?_⟩
      · change inclPoint _ _ ∈ M
        exact T.symm.point_inclPoint hb q ▸ hq
      · exact T.chart_symm_chart hb q
      · rintro ⟨q, hq, rfl⟩
        change T.symm.point _ ∈ M
        rw [← point_inclPoint, symm_point_point]
        exact hq
  isClosed p hp hbox :=
    h.isClosed _ (T.symm.continuous_point.closure_preimage_subset M hp) hbox
  proper K hK hKI := by
    convert (h.proper K hK hKI).image T.continuous_point using 1
    ext p
    constructor
    · exact fun hp ↦ ⟨T.symm.point p, hp, T.point_symm_point p⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨by simpa using hq.1, hq.2⟩
  bounded := Bornology.forall_isBounded_image_eval_iff.1 fun r ↦ by
    have hr := (Bornology.forall_isBounded_image_eval_iff.2 h.bounded
      (T.perm r)).isCompact_closure.image (continuous_const_mul (T.sign r))
    refine hr.isBounded.subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨(T.symm.point p).1.1 (T.perm r), subset_closure ⟨_, ⟨_, hp, rfl⟩, rfl⟩, ?_⟩
    simp [point, symm, ← mul_assoc, T.sign_mul_self]
  submersive p hp i r hr w := by
    rw [verticalTangent_moved]
    obtain ⟨v, hv, hvw⟩ := h.submersive _ hp i r hr w
    exact ⟨T.place n v, ⟨v, hv, rfl⟩, fun i' hi' ↦ hvw i' hi'⟩

variable {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- **A family of bordisms with the positions moved.** -/
def movedFamily (σ : BordismFamily n m k l) : BordismFamily n m k l where
  intervals := σ.intervals
  part β := T.symm.point ⁻¹' σ.part β
  isBordismFamily β := T.isBordismFamily_moved (σ.isBordismFamily β)
  disjoint _ _ h := (σ.disjoint h).preimage _

/-- The points of a moved family. -/
theorem mem_total_movedFamily {σ : BordismFamily n m k l} {p : Point n l} :
    p ∈ (T.movedFamily σ).total ↔ T.symm.point p ∈ σ.total := by
  simp [BordismFamily.total, movedFamily]

/-- They are the moved points of the family. -/
theorem total_movedFamily (σ : BordismFamily n m k l) :
    (T.movedFamily σ).total = T.symm.point ⁻¹' σ.total :=
  Set.ext fun _ ↦ T.mem_total_movedFamily

/-- The point a point of a moved family comes from. -/
def oldPoint {σ : BordismFamily n m k l} (p : (T.movedFamily σ).total) : σ.total :=
  ⟨T.symm.point p.1, T.mem_total_movedFamily.1 p.2⟩

variable {D : FieldType n}

/-- A family with a field, the positions and the values moved. -/
def movedStructured (σ : StructuredFamily (fieldStructure D) m k a) :
    StructuredFamily (fieldStructure D) m k a :=
  ⟨T.movedFamily σ.family, ({
    value := fun p ↦ D.map (T.place n : Ambient n →ₗ[ℝ] Ambient n) (value σ (T.oldPoint p))
    continuous_value := D.continuous_map
      ((T.place n).continuous.comp continuous_snd)
      ((σ.str : TangentField D σ.family.total).continuous_value.comp
        ((T.symm.continuous_point.comp continuous_subtype_val).subtype_mk _))
    isAdmissible := fun p ↦ by
      have e := (congrArg (verticalTangent · p.1) (T.total_movedFamily σ.family)).trans
        (T.verticalTangent_moved σ.family.total p.1)
      rw [e]
      exact D.isAdmissible_map ((σ.str : TangentField D σ.family.total).isAdmissible
          (T.oldPoint p))
        (Function.LeftInverse.injective T.symm_place_place).injOn } :
      TangentField D (T.movedFamily σ.family).total)⟩

/-- Moving commutes with reindexing. -/
theorem movedStructured_reindex (σ : StructuredFamily (fieldStructure D) m k b)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    T.movedStructured (σ.reindex φ g f) = (T.movedStructured σ).reindex φ g f :=
  StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun _ ↦ rfl))
    fun _ _ _ ↦ congrArg (fun q ↦ D.map (T.place n : Ambient n →ₗ[ℝ] Ambient n)
      (value σ q)) (Subtype.ext rfl)

end PositionPerm

variable {n : ℕ}

/-- **Moving positions, as a map of the bordisms with fields.** -/
def positionMove (D : FieldType n) (T : PositionPerm) : fieldBord D ⟶ fieldBord D where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦ T.movedStructured
        (σ : StructuredFamily (fieldStructure D) _ _ _)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        T.movedStructured_reindex (σ : StructuredFamily (fieldStructure D) _ _ _) _ _ _ }
  naturality d d' u := NatTrans.ext <| funext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    change T.movedStructured (((fieldBord D).map u).app L σ :
      StructuredFamily (fieldStructure D) _ _ _) = ((fieldBord D).map u).app L
        (T.movedStructured (σ : StructuredFamily (fieldStructure D) _ _ _))
    rw [Opens.fieldBord_map_apply]
    exact (T.movedStructured_reindex
      (σ : StructuredFamily (fieldStructure D) _ _ _) _ _ _).trans
      (Opens.fieldBord_map_apply u
        (T.movedStructured (σ : StructuredFamily (fieldStructure D) _ _ _))).symm

end CobordismProgram.Walls
