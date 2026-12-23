import Canon.CobordismSingularities.Proofs.Excision.PositionMove
import Canon.CobordismSingularities.Proofs.Excision.TopDoubling
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam

/-!
# Compressing the coordinates of the top stratum

The body coordinates of the stratum of greatest codimension of a configuration are moved to those
of twice their index, the values with them.  The motion keeps configurations and collar parts,
and it ends avoiding the odd coordinates of the top stratum.

## Main definitions

* `CobordismSingularities.Excision.compressFamily u τ`: the family moved at the times `u`.
* `CobordismSingularities.Excision.compressMap X d`: the homotopy at an index.

## Main results

* `CobordismSingularities.Excision.isConfigPart_compressFamily`, `isProductPart_compressFamily`:
  moved configurations and collar parts are configurations and collar parts.
* `CobordismSingularities.Excision.isCompressed_compressFamily`: at the end the motion avoids the
  odd coordinates.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat MonoidalCategory
open CobordismLow.Opens (fieldBord value)
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)}

/-! ### Positions, vectors and values -/

/-- The map of configuration coordinates: the coordinates of the double are doubled in the top
ones, the others stay. -/
def doublePositions (n k : ℕ) (u : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  LinearMap.pi fun q ↦ if q < n + 2 then LinearMap.proj q else
    (LinearMap.proj (q - (n + 2))).comp
      ((doubleTop k u).comp (LinearMap.funLeft ℝ ℝ (n + 2 + ·)))

/-- The coordinates of the double are moved by `doubleTop`. -/
theorem coordPart_doublePositions (u : ℝ) (y : ℕ → ℝ) :
    coordPart n (doublePositions n k u y) = doubleTop k u (coordPart n y) := by
  funext p
  simp only [coordPart, doublePositions, LinearMap.pi_apply,
    if_neg (show ¬ n + 2 + p < n + 2 by omega), LinearMap.comp_apply, LinearMap.proj_apply,
    Nat.add_sub_cancel_left]
  rfl

/-- The first coordinates are kept. -/
theorem doublePositions_of_lt (u : ℝ) (y : ℕ → ℝ) {q : ℕ} (hq : q < n + 2 + (k + 1)) :
    doublePositions n k u y q = y q := by
  rcases lt_or_ge q (n + 2) with h | h
  · simp [doublePositions, h]
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
    refine (congrFun (coordPart_doublePositions u y) p).trans
      (doubleTop_of_notMem u _ fun hp ↦ ?_)
    have := le_of_mem_top hp
    omega

/-- The map of configuration coordinates is injective. -/
theorem injective_doublePositions (u : ℝ) : Function.Injective (doublePositions n k u) :=
  fun y y' h ↦ funext fun q ↦ by
    rcases lt_or_ge q (n + 2) with hq | hq
    · have := congrFun h q
      rwa [doublePositions_of_lt u y (by omega), doublePositions_of_lt u y' (by omega)] at this
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hq
      exact congrFun (injective_doubleTop u ((coordPart_doublePositions u y).symm.trans
        ((congrArg (coordPart n) h).trans (coordPart_doublePositions u y')))) p

/-- The vectors moved with the coordinates of the double. -/
def doubleVector (n k : ℕ) (u : ℝ) : Ambient n →ₗ[ℝ] Ambient n :=
  (doubleTop k u).prodMap LinearMap.id

/-- Moving vectors of the double and of configurations agree. -/
theorem liftVector_doubleVector (u : ℝ) (e : Ambient n) :
    liftVector (doubleVector n k u e) =
      (doublePositions n k u (liftVector e).1, (liftVector e).2) := by
  refine Prod.ext (funext fun q ↦ ?_) rfl
  rcases lt_or_ge q (n + 2) with hq | hq
  · refine Eq.trans ?_ (doublePositions_of_lt u (liftVector e).1
      (show q < n + 2 + (k + 1) by omega)).symm
    simp [liftVector, hq]
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hq
    refine Eq.trans ?_ (congrFun (coordPart_doublePositions u (liftVector e).1) p).symm
    have he : coordPart n (liftVector e).1 = e.1 := funext fun j ↦ by simp [coordPart, liftVector]
    rw [he]
    simp [liftVector, doubleVector]

variable {a b : SimplexCategory} (u : C(TopologicalSimplex a.len, I))

/-- The motion of configurations at the times `u`. -/
def compressMove (n k : ℕ) (u : C(TopologicalSimplex a.len, I)) : PositionMove a.len where
  map s := doublePositions n k (u s)
  continuous_map := by
    refine continuous_pi fun q ↦ ?_
    simp only [doublePositions, LinearMap.pi_apply]
    split_ifs with h
    · simp only [LinearMap.proj_apply]
      fun_prop
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply]
      exact (continuous_apply _).comp (continuous_doubleTop.comp
        ((continuous_subtype_val.comp (u.continuous.comp continuous_fst)).prodMk
          (continuous_pi fun p ↦ (continuous_apply _).comp continuous_snd)))
  injective s := injective_doublePositions _
  exists_bound N := by
    refine ⟨n + 2 + (2 * N + k + 1), fun s v hv j hj ↦ ?_⟩
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (show n + 2 ≤ j by omega)
    exact (congrFun (coordPart_doublePositions (u s : ℝ) v) p).trans
      (doubleTop_bound (u s : ℝ) (N := N) (fun i hi ↦ hv _ (by omega)) (by omega))

variable (X) in
/-- The values moved at the times `u`. -/
def compressValue : C(TopologicalSimplex a.len × ConfigValue X, ConfigValue X) where
  toFun q := (q.2.1, fun d ↦ doubleVector n k (u q.1) (q.2.2 d))
  continuous_toFun := by
    refine (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun d ↦ ?_)
    have hd : Continuous fun q : TopologicalSimplex a.len × ConfigValue X ↦ q.2.2 d :=
      (continuous_apply d).comp (continuous_snd.comp continuous_snd)
    exact (continuous_doubleTop.comp ((continuous_subtype_val.comp
      (u.continuous.comp continuous_fst)).prodMk (continuous_fst.comp hd))).prodMk
        (continuous_snd.comp hd)

/-- The moved value keeps the codimension. -/
theorem codim_compressValue (q : TopologicalSimplex a.len × ConfigValue X) :
    codim (compressValue X u q) = codim q.2 := rfl

variable {m m' : ℕ} {K K' : Fin n → ℕ}

/-- A family with its coordinates of the top stratum and its values moved at the times `u`. -/
def compressFamily (τ : StructuredFamily (fieldStructure (configType X)) m K a) :
    StructuredFamily (fieldStructure (configType X)) m K a :=
  (compressMove n k u).moveField (D := configType X) (compressValue X u) (fun _ _ ↦ trivial) τ

variable {u} {τ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m}

/-- A point of a moved family comes from a point with the value before the move. -/
theorem exists_oldPoint {y : Point n a.len} (hy : y ∈ (compressFamily u τ).family.part β) :
    ∃ p : τ.family.total, p.1 ∈ τ.family.part β ∧ (compressMove n k u).apply p.1 = y ∧
      value (compressFamily u τ)
          ⟨y, (compressFamily u τ).family.mem_total_of_mem_part hy⟩ =
        compressValue X u (p.1.2, value τ p) :=
  PositionMove.exists_oldPoint (D := configType X) (fun _ _ ↦ trivial) τ hy

variable (u) in
/-- A folded point with value, moved. -/
def compressEntry (z : Point n a.len × ConfigValue X) : Point n a.len × ConfigValue X :=
  (((doubleTop k (u z.1.2) z.1.1.1, z.1.1.2), z.1.2), compressValue X u (z.1.2, z.2))

/-- The folded coordinates of a moved point are the moved ones. -/
theorem foldedCoord_compress (y : ℕ → ℝ) (t : ℝ) {v w : ConfigValue X}
    (h : codim w = codim v) :
    foldedCoord (doublePositions n k t y) w = doubleTop k t (foldedCoord y v) := by
  rw [foldedCoord, foldedCoord, coordPart_doublePositions, h,
    doubleTop_fold t (Nat.sub_le _ _)]

/-- The strata of a moved family are the moved strata. -/
theorem mem_strata_compressFamily_iff {z : Point n a.len × ConfigValue X} :
    z ∈ strata (compressFamily u τ) β ↔ ∃ z₀ ∈ strata τ β, compressEntry u z₀ = z := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, hp, rfl, hv⟩ := exists_oldPoint hy
    refine ⟨_, ⟨p.1, hp, rfl⟩, ?_⟩
    rw [hv]
    exact Prod.ext (Prod.ext (Prod.ext (foldedCoord_compress p.1.1.1 (u p.1.2 : ℝ)
      (codim_compressValue u (p.1.2, value τ p))).symm rfl) rfl) rfl
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hy : (compressMove n k u).apply p ∈ (compressFamily u τ).family.part β := ⟨p, hp, rfl⟩
    refine ⟨_, hy, ?_⟩
    have hv : value (compressFamily u τ)
        ⟨_, (compressFamily u τ).family.mem_total_of_mem_part hy⟩ =
        compressValue X u (p.2, value τ ⟨p, τ.family.mem_total_of_mem_part hp⟩) :=
      PositionMove.value_moveField (D := configType X) (fun _ _ ↦ trivial) τ
        ⟨p, τ.family.mem_total_of_mem_part hp⟩ _
    rw [hv]
    exact Prod.ext (Prod.ext (Prod.ext (foldedCoord_compress p.1.1 (u p.2 : ℝ)
      (codim_compressValue u (p.2, value τ ⟨p, τ.family.mem_total_of_mem_part hp⟩))).symm
      rfl) rfl) rfl

/-! ### Cones and products -/

/-- The radial coordinates of length `k + 1` come before the body coordinates. -/
theorem radialCoord_lt (i : Fin (k + 1)) : radialCoord (k + 1) i < k + 1 := by
  simp only [radialCoord]
  omega

/-- A vector over a cone with moved frame is a moved such vector. -/
theorem isConeVector_double_iff (t : ℝ) (i : Fin (k + 1)) (x : X.Label i.succ)
    (j : Fin ((i : ℕ) + 1)) (xE : HigherBord.TotalInf n 0) (frame : Fin n → Ambient n)
    (d : Fin (n - (j : ℕ))) (e : Ambient n) :
    IsConeVector X i x j xE (fun q ↦ doubleVector n k t (frame q)) d e ↔
      ∃ e₀, IsConeVector X i x j xE frame d e₀ ∧ doubleVector n k t e₀ = e := by
  have key : ∀ (b : ℝ) (v : ℕ → ℝ) (w : EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1)))),
      doubleVector n k t (Pi.single (radialCoord (k + 1) i) b + linkEmb (k + 1) i v +
          ∑ q, w q • (frame (q.castLE (Nat.sub_le _ _))).1,
        ∑ q, w q • (frame (q.castLE (Nat.sub_le _ _))).2) =
      (Pi.single (radialCoord (k + 1) i) b + linkEmb (k + 1) i v +
          ∑ q, w q • (doubleVector n k t (frame (q.castLE (Nat.sub_le _ _)))).1,
        ∑ q, w q • (doubleVector n k t (frame (q.castLE (Nat.sub_le _ _)))).2) := fun b v w ↦ by
    simp [doubleVector, map_add, map_sum, map_smul, doubleTop_single t (radialCoord_lt i),
      doubleTop_linkEmb t (Nat.lt_succ_iff.1 i.isLt)]
  constructor
  · rintro ⟨zE, hE, h₁, h₂, b, w, h₃, rfl⟩
    exact ⟨_, ⟨zE, hE, h₁, h₂, b, w, h₃, rfl⟩, key b _ w⟩
  · rintro ⟨_, ⟨zE, hE, h₁, h₂, b, w, h₃, rfl⟩, rfl⟩
    exact ⟨zE, hE, h₁, h₂, b, w, h₃, key b _ w⟩

/-- The cones on moved strata are the moved cones. -/
theorem mem_coneSet_compress_iff (i : Fin (k + 1)) {S T : Set (Point n a.len × ConfigValue X)}
    (hT : ∀ z, z ∈ T ↔ ∃ z₀ ∈ S, compressEntry u z₀ = z) {z : Point n a.len × ConfigValue X} :
    z ∈ coneSet i T ↔ ∃ z₀ ∈ coneSet i S, compressEntry u z₀ = z := by
  classical
  constructor
  · rintro ⟨zS, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩
    obtain ⟨zS₀, hS₀, rfl⟩ := (hT _).1 hS
    have hs : z.1.2 = zS₀.1.2 := by rw [h₁]; rfl
    have hd : ∀ d : Fin n, ∃ e : Ambient n, (if hd : (d : ℕ) < n - (j : ℕ) then
        IsConeVector X i x j zE.1.1 zS₀.2.2 ⟨d, hd⟩ e else e = 0) ∧
        doubleVector n k (u zS₀.1.2) e = z.2.2 d := fun d ↦ by
      by_cases hd : (d : ℕ) < n - (j : ℕ)
      · have := h₃ d
        simp only [dif_pos hd] at this ⊢
        exact (isConeVector_double_iff _ i x j _ _ _ _).1 this
      · have := h₃ d
        simp only [dif_neg hd] at this ⊢
        exact ⟨0, rfl, by rw [map_zero, this]⟩
    choose e he heq using hd
    refine ⟨(((Pi.single (radialCoord (k + 1) i) r + linkEmb (k + 1) i zE.1.1.1 + zS₀.1.1.1,
      zS₀.1.1.2), zS₀.1.2), (z.2.1, e)), ⟨zS₀, hS₀, x, hx, j, zE, hE, r, hr, rfl, h₂, he⟩, ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl (funext heq))
    refine Eq.trans ?_ h₁.symm
    simp [compressEntry, map_add, doubleTop_single _ (radialCoord_lt i),
      doubleTop_linkEmb _ (Nat.lt_succ_iff.1 i.isLt)]
  · rintro ⟨⟨⟨⟨x₀, t₀⟩, s₀⟩, v₀⟩, ⟨zS, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩, rfl⟩
    simp only [Prod.ext_iff] at h₁
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h₁
    refine ⟨compressEntry u zS, (hT _).2 ⟨zS, hS, rfl⟩, x, hx, j, zE, hE, r, hr, ?_, h₂,
      fun d ↦ ?_⟩
    · simp [compressEntry, map_add, doubleTop_single _ (radialCoord_lt i),
        doubleTop_linkEmb _ (Nat.lt_succ_iff.1 i.isLt)]
    · have h := h₃ d
      by_cases hd : (d : ℕ) < n - (j : ℕ)
      · simp only [dif_pos hd] at h ⊢
        exact (isConeVector_double_iff (u zS.1.2) i x j _ zS.2.2 _ _).2 ⟨_, h, rfl⟩
      · simp only [dif_neg hd] at h ⊢
        exact (congrArg (doubleVector n k (u zS.1.2)) h).trans (map_zero _)

/-- The top coordinates are coordinates of collar factors. -/
theorem top_subset_collarCoords : stratumCoords (k + 1) (k + 1) ⊆ collarCoords k :=
  subset_insert _ _

/-- A vector over a product with moved frame is a moved such vector. -/
theorem isLinkVector_double_iff (t : ℝ) (x : X.Label (Fin.last k).succ) (j : Fin (k + 1))
    (xE : HigherBord.TotalInf n 0) (f : Fin n → Ambient n) (d : Fin (n - (j : ℕ)))
    (e : Ambient n) :
    IsLinkVector x j xE (fun q ↦ doubleVector n k t (f q)) d e ↔
      ∃ e₀, IsLinkVector x j xE f d e₀ ∧ doubleVector n k t e₀ = e := by
  have key : ∀ (b : ℝ) (v : ℕ → ℝ) (w : EuclideanSpace ℝ (Fin (n - (k + 1)))),
      doubleVector n k t ((linkEmb (k + 1) k v, (0 : Fin n → ℝ)) +
        ((if h : n - (k + 1) < n then b • f ⟨n - (k + 1), h⟩ else 0) +
          ∑ q, w q • f (q.castLE (Nat.sub_le _ _)))) =
      (linkEmb (k + 1) k v, (0 : Fin n → ℝ)) +
        ((if h : n - (k + 1) < n then b • doubleVector n k t (f ⟨n - (k + 1), h⟩) else 0) +
          ∑ q, w q • doubleVector n k t (f (q.castLE (Nat.sub_le _ _)))) := fun b v w ↦ by
    have hlink : doubleVector n k t (linkEmb (k + 1) k v, (0 : Fin n → ℝ)) =
        (linkEmb (k + 1) k v, 0) := Prod.ext (doubleTop_linkEmb t le_rfl v) rfl
    rw [map_add, map_add, map_sum, hlink]
    simp only [map_smul]
    congr 2
    split_ifs <;> simp
  constructor
  · rintro ⟨zE, hE, h₁, h₂, b, w, h₃, rfl⟩
    exact ⟨_, ⟨zE, hE, h₁, h₂, b, w, h₃, rfl⟩, key b _ w⟩
  · rintro ⟨_, ⟨zE, hE, h₁, h₂, b, w, h₃, rfl⟩, rfl⟩
    exact ⟨zE, hE, h₁, h₂, b, w, h₃, key b _ w⟩

variable (u) in
/-- A point of a collar factor with frame, moved. -/
def compressFactor (w : Point n a.len × (Fin n → Ambient n)) :
    Point n a.len × (Fin n → Ambient n) :=
  (((doubleTop k (u w.1.2) w.1.1.1, w.1.1.2), w.1.2),
    fun d ↦ doubleVector n k (u w.1.2) (w.2 d))

/-- The product with a moved collar factor is the moved product. -/
theorem mem_productSet_compress_iff (x : X.Label (Fin.last k).succ)
    (W : Set (Point n a.len × (Fin n → Ambient n))) {z : Point n a.len × ConfigValue X} :
    z ∈ productSet x (compressFactor (k := k) u '' W) ↔
      ∃ z₀ ∈ productSet x W, compressEntry u z₀ = z := by
  classical
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, j, zE, hE, h₁, h₂, h₃⟩
    have hd : ∀ d : Fin n, ∃ e : Ambient n, (if hd : (d : ℕ) < n - (j : ℕ) then
        IsLinkVector x j zE.1.1 w.2 ⟨d, hd⟩ e else e = 0) ∧
        doubleVector n k (u w.1.2) e = z.2.2 d := fun d ↦ by
      by_cases hd : (d : ℕ) < n - (j : ℕ)
      · have := h₃ d
        simp only [dif_pos hd] at this ⊢
        exact (isLinkVector_double_iff _ x j _ _ _ _).1 this
      · have := h₃ d
        simp only [dif_neg hd] at this ⊢
        exact ⟨0, rfl, by rw [map_zero, this]⟩
    choose e he heq using hd
    refine ⟨(((linkEmb (k + 1) k zE.1.1.1 + w.1.1.1, w.1.1.2), w.1.2), (z.2.1, e)),
      ⟨w, hw, j, zE, hE, rfl, h₂, he⟩, Prod.ext ?_ (Prod.ext rfl (funext heq))⟩
    refine Eq.trans ?_ h₁.symm
    simp [compressEntry, compressFactor, map_add, doubleTop_linkEmb _ le_rfl]
  · rintro ⟨⟨⟨⟨x₀, t₀⟩, s₀⟩, v₀⟩, ⟨w, hw, j, zE, hE, h₁, h₂, h₃⟩, rfl⟩
    simp only [Prod.ext_iff] at h₁
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h₁
    refine ⟨_, mem_image_of_mem _ hw, j, zE, hE, ?_, h₂, fun d ↦ ?_⟩
    · simp [compressEntry, compressFactor, map_add, doubleTop_linkEmb _ le_rfl]
    · have h := h₃ d
      by_cases hd : (d : ℕ) < n - (j : ℕ)
      · simp only [dif_pos hd] at h ⊢
        exact (isLinkVector_double_iff (u w.1.2) x j _ w.2 _ _).2 ⟨_, h, rfl⟩
      · simp only [dif_neg hd] at h ⊢
        exact (congrArg (doubleVector n k (u w.1.2)) h).trans (map_zero _)

/-! ### The classes kept -/

/-- A stand-in depends only on the first coordinates. -/
theorem IsStandIn.congr {j : ℕ} {y y' : ℕ → ℝ} (h : IsStandIn n j y) (hj : j ≤ k + 1)
    (he : ∀ q < n + 2 + (k + 1), y' q = y q) : IsStandIn n j y' where
  tag := (he 0 (by omega)).trans h.tag
  sphere := by
    refine Eq.trans ?_ h.sphere
    exact Finset.sum_congr rfl fun q hq ↦ by
      have := Finset.mem_range.1 hq
      rw [he (q + 1) (by omega)]
  rest q h₁ h₂ := (he q (by omega)).trans (h.rest q h₁ h₂)

/-- The codimension of a value is at most the length. -/
theorem codim_le_succ (v : ConfigValue X) : codim v ≤ k + 1 :=
  Nat.lt_succ_iff.1 v.1.ofTopology.1.isLt

/-- Moved configurations are configurations. -/
theorem isConfigPart_compressFamily (h : IsConfigPart τ β) :
    IsConfigPart (compressFamily u τ) β where
  standIn := by
    rintro ⟨y, hy⟩ hyβ
    obtain ⟨p, hp, rfl, hv⟩ := exists_oldPoint hyβ
    rw [hv]
    exact (h.standIn p hp).congr (codim_le_succ _) fun q hq ↦ doublePositions_of_lt _ _ hq
  invariant := by
    rintro ⟨_, hy⟩ hyβ y' hy' hfold
    obtain ⟨p, hp, rfl, hv⟩ := exists_oldPoint hyβ
    rw [hv] at hy' hfold ⊢
    let y₀ : ℕ → ℝ := fun q ↦ if q < n + 2 + (k + 1) then y' q else p.1.1.1 q
    have hlow : ∀ q < n + 2 + (k + 1), y' q = y₀ q := fun q hq ↦ (if_pos hq).symm
    have hfold' : foldedCoord y' (value τ p) =
        doubleTop k (u p.1.2) (foldedCoord p.1.1.1 (value τ p)) :=
      hfold.trans (foldedCoord_compress _ _ (codim_compressValue u _))
    have hbody : ∀ q, k + 1 ≤ q → coordPart n y₀ q = coordPart n p.1.1.1 q := fun q hq ↦
      if_neg (by omega)
    have hlast : ∀ q, k + 1 ≤ q → ∀ w : ℕ → ℝ,
        fold (k + 1 - codim (value τ p)) w q = w q := fun q hq w ↦ if_neg (by omega)
    have hfold₀ : foldedCoord y₀ (value τ p) = foldedCoord p.1.1.1 (value τ p) := by
      funext q
      rcases lt_or_ge q (k + 1) with hq | hq
      · have h1 : doubleTop k (u p.1.2) (foldedCoord p.1.1.1 (value τ p)) q =
            foldedCoord p.1.1.1 (value τ p) q :=
          doubleTop_of_notMem _ _ fun ht ↦ by have := le_of_mem_top ht; omega
        refine Eq.trans ?_ ((congrFun hfold' q).trans h1)
        simp only [foldedCoord, fold, coordPart, hlow (n + 2 + q) (by omega)]
      · show fold _ _ q = fold _ _ q
        rw [hlast q hq, hlast q hq, hbody q hq]
    obtain ⟨h₀, hv₀⟩ := h.invariant p hp y₀
      (hy'.congr (codim_le_succ _) fun q hq ↦ (hlow q hq).symm) hfold₀
    have hy₀ : doublePositions n k (u p.1.2) y₀ = y' := funext fun q ↦ by
      rcases lt_or_ge q (n + 2 + (k + 1)) with hq | hq
      · exact (doublePositions_of_lt _ _ hq).trans (hlow q hq).symm
      · obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le (show n + 2 ≤ q by omega)
        refine (congrFun (coordPart_doublePositions (u p.1.2 : ℝ) y₀) q').trans ?_
        refine Eq.trans ?_ ((congrFun hfold' q').symm.trans
          (hlast q' (by omega) (coordPart n y')))
        have heq : ∀ j, k + 1 ≤ j →
            coordPart n y₀ j = foldedCoord p.1.1.1 (value τ p) j := fun j hj ↦
          (hbody j hj).trans (hlast j hj _).symm
        by_cases ht : q' ∈ stratumCoords (k + 1) (k + 1)
        · exact doubleTop_congr _ (fun j hj ↦ heq j (le_of_mem_top hj)) ht
        · rw [doubleTop_of_notMem _ _ ht, doubleTop_of_notMem _ _ ht]
          exact heq q' (by omega)
    have hmv : (compressMove n k u).apply ((y₀, p.1.1.2), p.1.2) = ((y', p.1.1.2), p.1.2) :=
      Prod.ext (Prod.ext hy₀ rfl) rfl
    have hy'' : ((y', p.1.1.2), p.1.2) ∈ (compressFamily u τ).family.part β := ⟨_, h₀, hmv⟩
    refine ⟨hy'', ?_⟩
    refine Eq.trans ?_ (congrArg (fun v ↦ compressValue X u (p.1.2, v)) hv₀)
    refine Eq.trans (TangentField.value_congr _ hmv.symm _
      ((compressFamily u τ).family.mem_total_of_mem_part
      (show (compressMove n k u).apply _ ∈ _ from ⟨_, h₀, rfl⟩))) ?_
    exact PositionMove.value_moveField (D := configType X) (fun _ _ ↦ trivial) τ
      ⟨_, τ.family.mem_total_of_mem_part h₀⟩ _
  support := by
    rintro ⟨_, hy⟩ hyβ
    obtain ⟨p, hp, rfl, hv⟩ := exists_oldPoint hyβ
    rw [hv]
    intro q hq
    refine (congrFun (coordPart_doublePositions (u p.1.2 : ℝ) p.1.1.1) q).trans ?_
    exact doubleTop_support _ (top_subset_stratumCoords (codim_le_succ _)) (h.support p hp) q hq
  frame := by
    rintro ⟨_, hy⟩ hyβ
    obtain ⟨p, hp, rfl, hv⟩ := exists_oldPoint hyβ
    rw [hv]
    intro hpos
    have hpos' : ∀ q < k + 1 - codim (value τ p), 0 ≤ coordPart n p.1.1.1 q := fun q hq ↦
      (hpos q hq).trans_eq (doublePositions_of_lt (k := k) (u p.1.2 : ℝ) p.1.1.1
        (show n + 2 + q < n + 2 + (k + 1) by omega))
    obtain ⟨hli, hd⟩ := h.frame p hp hpos'
    refine ⟨hli.map' (doubleVector n k (u p.1.2))
      (LinearMap.ker_eq_bot.2 ((injective_doubleTop _).prodMap Function.injective_id)),
      fun d ↦ ⟨?_, fun hd' ↦ ?_⟩⟩
    · have hmem : (compressMove n k u).tangentMap p.1.2 (liftVector ((value τ p).2 d)) ∈
          verticalTangent ((compressMove n k u).apply '' τ.family.total)
            ((compressMove n k u).apply p.1) :=
        (compressMove n k u).map_verticalTangent_le τ.family.total p.1 ⟨_, (hd d).1, rfl⟩
      refine (congrArg (fun M ↦ verticalTangent M ((compressMove n k u).apply p.1))
        ((compressMove n k u).total_moveFamily τ.family)).ge ?_
      exact (congrArg (· ∈ verticalTangent _ _)
        (liftVector_doubleVector (u p.1.2 : ℝ) ((value τ p).2 d))).mpr hmem
    · exact (congrArg (doubleVector n k (u p.1.2)) ((hd d).2 hd')).trans (map_zero _)
  collar i q₀ hq₀ := by
    obtain ⟨O, hO, hq₀O, c, hc, hiff⟩ := h.collar i q₀ hq₀
    refine ⟨O, hO, hq₀O, c, hc, fun z hzO hzi hzc ↦ ?_⟩
    rw [mem_strata_compressFamily_iff,
      mem_coneSet_compress_iff i fun _ ↦ mem_strata_compressFamily_iff]
    refine exists_congr fun z₀ ↦ and_congr_left ?_
    rintro rfl
    refine hiff z₀ hzO hzi (lt_of_eq_of_lt ?_ hzc)
    exact (doubleTop_of_notMem _ _ fun ht ↦ by
      have := le_of_mem_top ht; have := radialCoord_lt (k := k) i; omega).symm

/-- Moved collar parts are collar parts at the same label. -/
theorem isProductPart_compressFamily {x : X.Label (Fin.last k).succ} (h : IsProductPart x τ β) :
    IsProductPart x (compressFamily u τ) β := by
  refine ⟨fun z hz hk ↦ ?_, ?_⟩
  · obtain ⟨z₀, hz₀, rfl⟩ := mem_strata_compressFamily_iff.1 hz
    exact h.1 z₀ hz₀ hk
  obtain ⟨W, hW, hiff⟩ := h.2
  refine ⟨compressFactor (k := k) u '' W, ?_, fun z hz ↦ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hc, hf⟩ := hW w hw
    exact ⟨doubleTop_support _ top_subset_collarCoords hc, fun q ↦
      ⟨doubleTop_support _ top_subset_collarCoords (hf q).1,
        fun hq ↦ (congrArg (doubleVector n k (u w.1.2)) ((hf q).2 hq)).trans (map_zero _)⟩⟩
  · rw [mem_strata_compressFamily_iff, mem_productSet_compress_iff]
    refine exists_congr fun z₀ ↦ and_congr_left ?_
    rintro rfl
    exact hiff z₀ hz

/-- A moved family avoids the odd coordinates of the top stratum if the family does, or at the
time one. -/
theorem isCompressed_compressFamily (h : IsCompressed τ ∨ ∀ s, u s = 1) :
    IsCompressed (compressFamily u τ) := by
  rintro ⟨y, hy⟩ q hq
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 hy
  obtain ⟨p, -, rfl, hv⟩ := exists_oldPoint hγ
  have key : ∀ v : ℕ → ℝ, (IsCompressed τ → v q = 0) → doubleTop k (u p.1.2) v q = 0 := by
    intro v hv0
    rw [doubleTop_odd _ _ hq]
    rcases h with h | h
    · rw [hv0 h, mul_zero]
    · simp [h p.1.2]
  refine ⟨(congrFun (coordPart_doublePositions (u p.1.2 : ℝ) p.1.1.1) q).trans
    (key _ fun hc ↦ (hc p q hq).1), fun d ↦ ?_⟩
  exact (congrArg (fun w : ConfigValue X ↦ (w.2 d).1 q) hv).trans
    (key _ fun hc ↦ (hc p q hq).2 d)

/-! ### The homotopy -/

/-- At the time zero nothing moves. -/
theorem compressFamily_zero (hu : ∀ s, u s = 0) : compressFamily u τ = τ := by
  have h0 : ∀ s, (u s : ℝ) = 0 := fun s ↦ congrArg Subtype.val (hu s)
  refine PositionMove.moveField_eq_self (D := configType X) (fun _ _ ↦ trivial) τ (fun p ↦ ?_)
    fun s v ↦ ?_
  · refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
    rcases lt_or_ge q (n + 2) with hq | hq
    · exact doublePositions_of_lt _ _ (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hq
      refine (congrFun (coordPart_doublePositions (u p.2 : ℝ) p.1.1) j).trans ?_
      rw [h0, doubleTop_zero]
      rfl
  · refine Prod.ext rfl (funext fun d ↦ Prod.ext ?_ rfl)
    show doubleTop k (u s) (v.2 d).1 = (v.2 d).1
    rw [h0, doubleTop_zero]

/-- Moving commutes with reindexing. -/
theorem compressFamily_reindex (v : C(TopologicalSimplex b.len, I)) (f : a ⟶ b)
    (τ : StructuredFamily (fieldStructure (configType X)) m K b) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    compressFamily (v.comp (TopologicalSimplex.map f)) (τ.reindex φ g f) =
      (compressFamily v τ).reindex φ g f :=
  PositionMove.moveField_reindex (D := configType X) (fun _ _ ↦ trivial) f (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) τ φ g

variable (X) in
/-- The homotopy at an index. -/
def compressMap (d : Local.Index n) :
    (fieldBord (configType X)).obj d ⊗ Δ[1] ⟶ (fieldBord (configType X)).obj d where
  app L := ↾fun z ↦ compressFamily (edgeParam z.2)
    (z.1 : StructuredFamily (fieldStructure (configType X)) _ _ _)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Eq.trans ?_ (compressFamily_reindex (edgeParam z.2) f.unop
      (z.1 : StructuredFamily (fieldStructure (configType X)) _ _ _) some fun _ ↦ OrderHom.id)
    exact congrArg (fun v ↦ compressFamily v _) (edgeParam_map f z.2)

end CobordismSingularities.Excision
