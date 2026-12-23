import Canon.CobordismSingularities.Structured.Proofs.Collar.CompressValue
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandSub

/-!
# Doubling the coordinates of the deepest stratum in collar families

The motion of positions which doubles the coordinates of the deepest stratum moves a collar family,
its values and recorded classes with it, to a collar family with the same walls.

## Main definitions

* `CobordismSingularities.Collar.compressConfig u ρ`, `compressCollar u τ`: moved families.

## Main results

* `CobordismSingularities.Collar.IsConfig.compressConfig`: moved configurations.
* `CobordismSingularities.Collar.IsCollarFamily.compressCollar`: moved collar families.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (coordPart fold collarCoords collarPoint liftVector
  IsStandIn PositionMove compressMove doubleTop doubleVector doublePositions doublePositions_of_lt
  coordPart_doublePositions injective_doubleTop doubleTop_of_notMem doubleTop_congr
  doubleTop_support doubleTop_fold le_of_mem_top top_subset_collarCoords top_subset_stratumCoords
  radialCoord_lt liftVector_doubleVector)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep StratumValue ConfigValue
  IsWalls IsCollarRep IsConfig IsConfigPart IsCollarFamily TopDatum configType collarType
  forgetCollar foldedCoord foldedPoint mapClass mapValueVec mkValue codim
  exists_mapValueVec_eq productSet strata wallGraph wallPoint)
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {X : ConfigShape n (k + 1)} {K : Fin n → ℕ} {a : SimplexCategory}
  (u : C(Canon.TopologicalSimplex a.len, I))

variable (X) in
/-- The values of collar families moved at the times `u`, the recorded classes with them. -/
def compressCollarValue :
    C(Canon.TopologicalSimplex a.len × (collarType X).Value, (collarType X).Value) :=
  ⟨fun q ↦ (compressConfigValue X u (q.1, q.2.1), q.2.2.mapVec (doubleVector n k (u q.1))),
    ((compressConfigValue X u).continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_top⟩

/-- A configuration with the coordinates of the deepest stratum moved. -/
def compressConfig (ρ : StructuredFamily (fieldStructure (configType X)) m K a) :
    StructuredFamily (fieldStructure (configType X)) m K a :=
  (compressMove n k u).moveField (D := configType X) (compressConfigValue X u)
    (fun _ _ ↦ trivial) ρ

/-- A collar family with the coordinates of the deepest stratum moved. -/
def compressCollar (τ : StructuredFamily (fieldStructure (collarType X)) m K a) :
    StructuredFamily (fieldStructure (collarType X)) m K a :=
  (compressMove n k u).moveField (D := collarType X) (compressCollarValue X u)
    (fun _ _ ↦ ⟨trivial, trivial⟩) τ

/-- Forgetting the records commutes with the move. -/
theorem forgetCollar_compressCollar
    (τ : StructuredFamily (fieldStructure (collarType X)) m K a) :
    forgetCollar (compressCollar u τ) = compressConfig u (forgetCollar τ) :=
  rfl

variable {u} {ρ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m}

/-- A point of a moved configuration comes from a point with the value before the move. -/
theorem exists_oldPoint_compress {y : Point n a.len}
    (hy : y ∈ (compressConfig u ρ).family.part β) :
    ∃ p : ρ.family.total, p.1 ∈ ρ.family.part β ∧ (compressMove n k u).apply p.1 = y ∧
      value (compressConfig u ρ) ⟨y, (compressConfig u ρ).family.mem_total_of_mem_part hy⟩ =
        mapValueVec (doubleVector n k (u p.1.2)) (value ρ p) :=
  PositionMove.exists_oldPoint (D := configType X) (fun _ _ ↦ trivial) ρ hy

/-- The value at a moved point. -/
theorem value_compressConfig (p : ρ.family.total)
    (h : (compressMove n k u).apply p.1 ∈ (compressConfig u ρ).family.total) :
    value (compressConfig u ρ) ⟨_, h⟩ = mapValueVec (doubleVector n k (u p.1.2)) (value ρ p) :=
  PositionMove.value_moveField (D := configType X) (fun _ _ ↦ trivial) ρ p h

/-- Moved points are points of the moved configuration. -/
theorem apply_mem_compressConfig (p : ρ.family.total) :
    (compressMove n k u).apply p.1 ∈ (compressConfig u ρ).family.total :=
  ((compressMove n k u).total_moveFamily ρ.family).symm ▸ mem_image_of_mem _ p.2

/-- A folded moved point is the moved folded point. -/
theorem foldedPoint_compress (p : Point n a.len) (v : ConfigValue X) :
    foldedPoint ((compressMove n k u).apply p) (mapValueVec (doubleVector n k (u p.2)) v) =
      compressEntry u (foldedPoint p v) :=
  Prod.ext (Prod.ext (Prod.ext
    (foldedCoord_doublePositions p.1.1 (u p.2 : ℝ) (w := mapValueVec _ v) (v := v) rfl) rfl) rfl)
    rfl

/-- The point of the collar below a moved point is the moved one. -/
theorem collarPoint_compress (p : Point n a.len) :
    collarPoint k ((compressMove n k u).apply p) = compressPoint (k := k) u (collarPoint k p) := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  show (collarCoords k).indicator (fold 1 (coordPart n (doublePositions n k (u p.2) p.1.1))) =
    doubleTop k (u p.2) ((collarCoords k).indicator (fold 1 (coordPart n p.1.1)))
  rw [coordPart_doublePositions, ← doubleTop_fold _ (Nat.succ_le_succ (Nat.zero_le k))]
  funext q
  by_cases hq : q ∈ stratumCoords (k + 1) (k + 1)
  · rw [Set.indicator_of_mem (top_subset_collarCoords hq)]
    exact doubleTop_congr _
      (fun j hj ↦ (Set.indicator_of_mem (top_subset_collarCoords hj) _).symm) hq
  · rw [doubleTop_of_notMem _ _ hq]
    by_cases hc : q ∈ collarCoords k
    · rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc, doubleTop_of_notMem _ _ hq]
    · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hc]

/-- The point of the wall below a moved point is the moved one. -/
theorem wallPoint_compress (p : Point n a.len) :
    wallPoint k ((compressMove n k u).apply p) = compressPoint (k := k) u (wallPoint k p) := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  show Function.update (collarPoint k ((compressMove n k u).apply p)).1.1 0 0 =
    doubleTop k (u p.2) (Function.update (collarPoint k p).1.1 0 0)
  rw [collarPoint_compress]
  show Function.update (doubleTop k (u p.2) (collarPoint k p).1.1) 0 0 = _
  funext q
  by_cases hq : q ∈ stratumCoords (k + 1) (k + 1)
  · have hne : ∀ j ∈ stratumCoords (k + 1) (k + 1), j ≠ 0 := fun j hj ↦ by
      have := le_of_mem_top hj
      omega
    rw [Function.update_of_ne (hne q hq)]
    exact doubleTop_congr _ (fun j hj ↦ (Function.update_of_ne (hne j hj) _ _).symm) hq
  · rw [doubleTop_of_notMem _ _ hq]
    by_cases h0 : q = 0
    · subst h0
      simp
    · rw [Function.update_of_ne h0, Function.update_of_ne h0, doubleTop_of_notMem _ _ hq]

/-- Points over one point of the collar keep this after the move, and conversely. -/
theorem collarPoint_compress_eq_iff (p q : Point n a.len) :
    collarPoint k ((compressMove n k u).apply q) = collarPoint k ((compressMove n k u).apply p) ↔
      collarPoint k q = collarPoint k p := by
  rw [collarPoint_compress, collarPoint_compress]
  exact (injective_compressPoint u).eq_iff

/-- The radial coordinates are not moved. -/
theorem coordPart_apply_compress (p : Point n a.len) {q : ℕ} (hq : q < k + 1) :
    coordPart n ((compressMove n k u).apply p).1.1 q = coordPart n p.1.1 q :=
  doublePositions_of_lt (k := k) (u p.2 : ℝ) p.1.1 (by omega)

/-- The strata of a moved configuration are the moved strata. -/
theorem strata_compressConfig :
    strata (compressConfig u ρ) β = compressEntry u '' strata ρ β := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, hp, rfl, hv⟩ := exists_oldPoint_compress hy
    refine ⟨_, ⟨p.1, hp, rfl⟩, ?_⟩
    rw [hv]
    exact (foldedPoint_compress _ _).symm
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨_, mem_image_of_mem _ hp, ?_⟩
    rw [value_compressConfig ⟨p, ρ.family.mem_total_of_mem_part hp⟩]
    exact (foldedPoint_compress _ _).symm

/-- Representatives of moved values are moved representatives, with their frame and walls. -/
theorem exists_rep_compress {y : Point n a.len} (hy : y ∈ (compressConfig u ρ).family.part β)
    {j : Fin (k + 1 + 1)} {r : StratumRep X j}
    (hr : value (compressConfig u ρ)
      ⟨y, (compressConfig u ρ).family.mem_total_of_mem_part hy⟩ = mkValue j r) :
    ∃ p : ρ.family.total, p.1 ∈ ρ.family.part β ∧ (compressMove n k u).apply p.1 = y ∧
      ∃ r₀, value ρ p = mkValue j r₀ ∧ r₀.mapVec (doubleVector n k (u p.1.2)) = r := by
  obtain ⟨p, hp, hpy, hv⟩ := exists_oldPoint_compress hy
  exact ⟨p, hp, hpy, exists_mapValueVec_eq (hv.symm.trans hr)⟩

/-- Moved parts are invariant under stand-ins and mirrors. -/
theorem invariant_compressConfig (h : IsConfigPart ρ β) (p : ρ.family.total)
    (hp : p.1 ∈ ρ.family.part β) {y' : ℕ → ℝ} (hy' : IsStandIn n (codim (value ρ p)) y')
    (hfold : foldedCoord y' (value ρ p) =
      doubleTop k (u p.1.2) (foldedCoord p.1.1.1 (value ρ p))) :
    ∃ hq : ((y', p.1.1.2), p.1.2) ∈ (compressConfig u ρ).family.part β,
      value (compressConfig u ρ)
          ⟨_, (compressConfig u ρ).family.mem_total_of_mem_part hq⟩ =
        mapValueVec (doubleVector n k (u p.1.2)) (value ρ p) := by
  let y₀ : ℕ → ℝ := fun q ↦ if q < n + 2 + (k + 1) then y' q else p.1.1.1 q
  have hlow : ∀ q < n + 2 + (k + 1), y' q = y₀ q := fun q hq ↦ (if_pos hq).symm
  have hbody : ∀ q, k + 1 ≤ q → coordPart n y₀ q = coordPart n p.1.1.1 q := fun q hq ↦
    if_neg (by omega)
  have hlast : ∀ q, k + 1 ≤ q → ∀ w : ℕ → ℝ,
      fold (k + 1 - codim (value ρ p)) w q = w q := fun q hq w ↦ if_neg (by omega)
  have hfold₀ : foldedCoord y₀ (value ρ p) = foldedCoord p.1.1.1 (value ρ p) := by
    funext q
    rcases lt_or_ge q (k + 1) with hq | hq
    · have h1 : doubleTop k (u p.1.2) (foldedCoord p.1.1.1 (value ρ p)) q =
          foldedCoord p.1.1.1 (value ρ p) q :=
        doubleTop_of_notMem _ _ fun ht ↦ by have := le_of_mem_top ht; omega
      refine Eq.trans ?_ ((congrFun hfold q).trans h1)
      simp only [foldedCoord, fold, coordPart, hlow (n + 2 + q) (by omega)]
    · show fold _ _ q = fold _ _ q
      rw [hlast q hq, hlast q hq, hbody q hq]
  obtain ⟨h₀, hv₀⟩ := h.invariant p hp y₀
    (hy'.congr (Fin.is_le _) fun q hq ↦ (hlow q hq).symm) hfold₀
  have hy₀ : doublePositions n k (u p.1.2) y₀ = y' := funext fun q ↦ by
    rcases lt_or_ge q (n + 2 + (k + 1)) with hq | hq
    · exact (doublePositions_of_lt _ _ hq).trans (hlow q hq).symm
    · obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le (show n + 2 ≤ q by omega)
      refine (congrFun (coordPart_doublePositions (u p.1.2 : ℝ) y₀) q').trans ?_
      refine Eq.trans ?_ ((congrFun hfold q').symm.trans
        (hlast q' (by omega) (coordPart n y')))
      have heq : ∀ j, k + 1 ≤ j →
          coordPart n y₀ j = foldedCoord p.1.1.1 (value ρ p) j := fun j hj ↦
        (hbody j hj).trans (hlast j hj _).symm
      by_cases ht : q' ∈ stratumCoords (k + 1) (k + 1)
      · exact doubleTop_congr _ (fun j hj ↦ heq j (le_of_mem_top hj)) ht
      · rw [doubleTop_of_notMem _ _ ht, doubleTop_of_notMem _ _ ht]
        exact heq q' (by omega)
  have hmv : (compressMove n k u).apply ((y₀, p.1.1.2), p.1.2) = ((y', p.1.1.2), p.1.2) :=
    Prod.ext (Prod.ext hy₀ rfl) rfl
  refine ⟨⟨_, h₀, hmv⟩, ?_⟩
  refine Eq.trans ?_ (congrArg (mapValueVec (doubleVector n k (u p.1.2))) hv₀)
  exact (TangentField.value_congr _ hmv.symm _ _).trans
    (value_compressConfig ⟨_, ρ.family.mem_total_of_mem_part h₀⟩
      (apply_mem_compressConfig ⟨_, ρ.family.mem_total_of_mem_part h₀⟩))

/-- Moved parts are configurations. -/
theorem IsConfigPart.compressConfig (h : IsConfigPart ρ β) :
    IsConfigPart (Collar.compressConfig u ρ) β := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i j ↦ ?_, fun i i' q₀ hq₀ ↦ ?_, fun i q₀ hq₀ ↦ ?_⟩
  rotate_left 5
  · obtain ⟨g, hg⟩ := (compressMove n k u).exists_back_total ρ.family
    refine (h.regular_walls i j).comap g.continuous ?_
    rintro ⟨⟨⟨y, f⟩, x⟩, o⟩ ⟨hy, r, hr, hf, hw⟩
    dsimp only at hy hr hf hw ⊢
    obtain ⟨p, hp, rfl, r₀, hr₀, rfl⟩ := exists_rep_compress hy hr
    rw [hg p.1 p.2]
    exact ⟨hp, r₀, hr₀, hf, hw⟩
  · obtain ⟨O, hO, hqO, c, hc, htr⟩ := h.translated i i' q₀ hq₀
    refine ⟨O, hO, hqO, c, hc, fun y hy hyO r hr ↦ ?_⟩
    obtain ⟨p, hp, hpy, r₀, hr₀, rfl⟩ := exists_rep_compress hy hr
    rw [← hpy] at hyO
    exact htr p hp hyO r₀ hr₀
  · obtain ⟨O, hO, hqO, c, hc, hiff⟩ := h.collar i q₀ hq₀
    refine ⟨O, hO, hqO, c, hc, fun z hzO hzi hzc ↦ ?_⟩
    rw [strata_compressConfig, coneSet_compress ?_]
    · have key : ∀ z₀, compressEntry u z₀ = z → (z₀ ∈ strata ρ β ↔
          z₀ ∈ Structured.Excision.coneSet i (strata ρ β)) := by
        rintro z₀ rfl
        refine hiff z₀ hzO hzi (lt_of_eq_of_lt ?_ hzc)
        exact (doubleTop_of_notMem _ _ fun ht ↦ by
          have := le_of_mem_top ht; have := radialCoord_lt (k := k) i; omega).symm
      exact exists_congr fun z₀ ↦ and_congr_left (key z₀)
    · rintro _ ⟨p, hp, rfl⟩ r hr
      exact (h.walls ⟨p, ρ.family.mem_total_of_mem_part hp⟩ hp i r hr).1
  all_goals rintro ⟨_, hmem⟩ hy
  all_goals obtain ⟨p, hp, rfl, hv⟩ := exists_oldPoint_compress hy
  all_goals rw [hv]
  · exact (h.standIn p hp).congr (Fin.is_le _)
      fun q hq ↦ doublePositions_of_lt _ _ hq
  · intro y' hy' hfold
    exact invariant_compressConfig h p hp hy'
      (hfold.trans (foldedCoord_doublePositions _ _ (v := value ρ p) rfl))
  · intro q hq
    refine (congrFun (coordPart_doublePositions (u p.1.2 : ℝ) p.1.1.1) q).trans ?_
    exact doubleTop_support _ (top_subset_stratumCoords (Fin.is_le _)) (h.support p hp) q hq
  · intro hpos j r hr
    obtain ⟨r₀, hr₀, rfl⟩ := exists_mapValueVec_eq hr
    have hpos' : ∀ q < k + 1 - codim (value ρ p), 0 ≤ coordPart n p.1.1.1 q := fun q hq ↦
      (hpos q hq).trans_eq (coordPart_apply_compress p.1 (by omega))
    obtain ⟨hli, hd, hw⟩ := h.frame p hp hpos' j r₀ hr₀
    refine ⟨hli.map' _
      (LinearMap.ker_eq_bot.2 ((injective_doubleTop _).prodMap Function.injective_id)),
      fun d ↦ ⟨?_, fun hd' ↦ (congrArg _ ((hd d).2 hd')).trans (map_zero _)⟩, hw⟩
    have hm : (compressMove n k u).tangentMap p.1.2 (liftVector (r₀.vec d)) ∈
        verticalTangent ((compressMove n k u).apply '' ρ.family.total)
          ((compressMove n k u).apply p.1) :=
      (compressMove n k u).map_verticalTangent_le ρ.family.total p.1 ⟨_, (hd d).1, rfl⟩
    refine (congrArg (fun M ↦ verticalTangent M ((compressMove n k u).apply p.1))
      ((compressMove n k u).total_moveFamily ρ.family)).ge ?_
    exact (congrArg (· ∈ verticalTangent _ _)
      (liftVector_doubleVector (u p.1.2 : ℝ) (r₀.vec d))).mpr hm
  · intro i r hr
    obtain ⟨r₀, hr₀, rfl⟩ := exists_mapValueVec_eq hr
    obtain ⟨hw, hrad⟩ := h.walls p hp i r₀ hr₀
    exact ⟨hw.congr rfl rfl, hrad⟩

/-- Moved configurations are configurations. -/
theorem IsConfig.compressConfig (h : IsConfig ρ) : IsConfig (Collar.compressConfig u ρ) :=
  fun β ↦ IsConfigPart.compressConfig (h β)

/-- A moved representative of the collar is one. -/
theorem isCollarRep_compress {r : StratumRep X (Fin.last k).succ} (h : IsCollarRep r) (t : ℝ) :
    IsCollarRep (r.mapVec (doubleVector n k t)) :=
  ⟨h.1.map' _ (LinearMap.ker_eq_bot.2 ((injective_doubleTop _).prodMap Function.injective_id)),
    fun q ↦ ⟨doubleTop_support _ top_subset_collarCoords (h.2.1 q).1,
      fun hq ↦ (congrArg _ ((h.2.1 q).2 hq)).trans (map_zero _)⟩, h.2.2⟩

variable {τ : StructuredFamily (fieldStructure (collarType X)) m K a}

/-- Moved recorded classes are continuous. -/
theorem continuous_recorded_compress (hσ : IsCollarFamily τ) :
    Continuous fun y : {y // (value (Collar.compressCollar u τ) y).2.get ≠ none} ↦
      (value (Collar.compressCollar u τ) y.1).2.get.get (Option.ne_none_iff_isSome.1 y.2) := by
  obtain ⟨g, hg⟩ := (compressMove n k u).exists_back_total τ.family
  have key : ∀ y : (Collar.compressCollar u τ).family.total, ∃ h : g y.1 ∈ τ.family.total,
      (value (Collar.compressCollar u τ) y).2.get =
        (value τ ⟨g y.1, h⟩).2.get.map (mapClass (doubleVector n k (u (g y.1).2))) := by
    rintro ⟨y, hy⟩
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 hy
    obtain ⟨p, -, rfl, hv⟩ := PositionMove.exists_oldPoint (F := compressMove n k u)
      (v := compressCollarValue X u) (fun _ _ ↦ ⟨trivial, trivial⟩) τ hγ
    simp only [hg p.1 p.2]
    exact ⟨p.2, congrArg (fun v : (collarType X).Value ↦ v.2.get) hv⟩
  choose hmem heq using key
  have hne : ∀ y : {y // (value (Collar.compressCollar u τ) y).2.get ≠ none},
      (value τ ⟨g y.1.1, hmem y.1⟩).2.get ≠ none := fun y h ↦
    y.2 ((heq y.1).trans (congrArg _ h))
  have hg' : Continuous fun y : {y // (value (Collar.compressCollar u τ) y).2.get ≠ none} ↦
      g y.1.1 :=
    g.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hclass := hσ.continuous_class.comp ((hg'.subtype_mk fun y ↦ hmem y.1).subtype_mk hne)
  have hmap := (continuous_mapClass (T := fun s ↦ doubleVector n k (u s))
    (continuous_doubleVector u) (Fin.last k).succ).comp ((continuous_snd.comp hg').prodMk hclass)
  refine hmap.congr fun y ↦ Option.some_injective _ ?_
  rw [Option.some_get, heq y.1]
  exact (congrArg (Option.map _) (Option.some_get (Option.ne_none_iff_isSome.1 (hne y))).symm).symm

/-- **Moved collar families** are collar families. -/
theorem IsCollarFamily.compressCollar (hσ : IsCollarFamily τ) :
    IsCollarFamily (Collar.compressCollar u τ) := by
  let ρ' := Collar.compressConfig u (forgetCollar τ)
  let π : τ.family.total → (Collar.compressCollar u τ).family.total :=
    fun p ↦ ⟨_, apply_mem_compressConfig (ρ := forgetCollar τ) p⟩
  have hback : ∀ y, ∃ p, π p = y := fun y ↦ by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 y.2
    obtain ⟨p, -, hp, -⟩ := exists_oldPoint_compress (ρ := forgetCollar τ) hγ
    exact ⟨p, Subtype.ext hp⟩
  have hv : ∀ p : τ.family.total, value ρ' (π p) =
      mapValueVec (doubleVector n k (u p.1.2)) (value (forgetCollar τ) p) :=
    fun p ↦ value_compressConfig (ρ := forgetCollar τ) p _
  have hδ : ∀ p : τ.family.total, (value (Collar.compressCollar u τ) (π p)).2.get =
      (value τ p).2.get.map (mapClass (doubleVector n k (u p.1.2))) := fun p ↦
    congrArg (fun v : (collarType X).Value ↦ v.2.get)
      (PositionMove.value_moveField (D := collarType X) (fun _ _ ↦ ⟨trivial, trivial⟩) τ p _)
  have hcodim : ∀ p : τ.family.total, codim (value ρ' (π p)) = codim (value (forgetCollar τ) p) :=
    fun p ↦ (congrArg codim (hv p)).trans rfl
  have h0 : ∀ p : τ.family.total, coordPart n (π p).1.1.1 0 = coordPart n p.1.1.1 0 :=
    fun p ↦ coordPart_apply_compress p.1 (Nat.succ_pos k)
  have hrep : ∀ (p : τ.family.total) r,
      (value (Collar.compressCollar u τ) (π p)).2.get = some (Quotient.mk _ r) →
        ∃ r₀ : StratumRep X (Fin.last k).succ, (value τ p).2.get = some (Quotient.mk _ r₀) ∧
          r₀.mapVec (doubleVector n k (u p.1.2)) = r := by
    intro p r hr
    rw [hδ] at hr
    obtain ⟨q, hq, hqr⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨r₁, hr₁, e⟩ := exists_mapValueVec_eq
      (v := (⟨(Fin.last k).succ, q⟩ : ConfigValue X)) (r' := r)
      (congrArg (fun q' ↦ (⟨(Fin.last k).succ, q'⟩ : ConfigValue X)) hqr)
    exact ⟨r₁, hq.trans (congrArg some (eq_of_heq (Sigma.mk.inj_iff.1 hr₁).2)), e⟩
  refine ⟨fun y hy _ ↦ ?_, fun y z hy hz _ e γ hγ ↦ ?_, fun q₀ hq₀ ↦ ?_,
    fun y hy ↦ ?_, ?_, fun j ↦ ?_, fun i' q₀ hq₀ ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := hback y
    obtain ⟨b, hb, hw, hall, hex⟩ := hσ.product p (hcodim p ▸ hy) trivial
    have hpair : productSet (Fin.last k) {(collarPoint k (π p).1,
        b.mapVec (doubleVector n k (u p.1.2)))} =
          compressEntry u '' productSet (Fin.last k) {(collarPoint k p.1, b)} := by
      rw [← productSet_compress (by rintro _ rfl; exact hw), image_singleton]
      exact congrArg _ (congrArg _ (Prod.ext (collarPoint_compress p.1) rfl))
    refine ⟨_, isCollarRep_compress hb (u p.1.2 : ℝ), hw.congr rfl rfl, fun z e hz ↦ ?_,
      fun z hz ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := hback z
      have e' := (collarPoint_compress_eq_iff p.1 q.1).1 e
      have hs : q.1.2 = p.1.2 := (congrArg Prod.snd e' :)
      obtain ⟨hmem, hq⟩ := hall q e' (hcodim q ▸ hz)
      refine ⟨?_, fun _ ↦ ?_⟩
      · refine hpair.symm ▸ ⟨_, hmem, ?_⟩
        exact ((congrArg (foldedPoint (π q).1) (hv q)).trans (foldedPoint_compress _ _)).symm
      · refine (hδ q).trans ?_
        rw [hq trivial, hs]
        rfl
    · rw [hpair] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      obtain ⟨q, hq, rfl⟩ := hex z₀ hz₀
      exact ⟨π q, (collarPoint_compress_eq_iff p.1 q.1).2 hq,
        (congrArg (foldedPoint (π q).1) (hv q)).trans (foldedPoint_compress _ _)⟩
  · obtain ⟨p, rfl⟩ := hback y
    obtain ⟨q, rfl⟩ := hback z
    obtain ⟨p₀, hp₀, e₀⟩ := hγ
    obtain rfl : p₀ = p.1 := (compressMove n k u).apply_injective e₀
    exact ⟨q.1, hσ.part p q (hcodim p ▸ hy) (hcodim q ▸ hz) trivial
      ((collarPoint_compress_eq_iff p.1 q.1).1 e) γ hp₀, rfl⟩
  · obtain ⟨O, hO, hqO, c, hc, hwall⟩ := hσ.wall q₀ hq₀
    refine ⟨O, hO, hqO, c, hc, fun y z hyO hy hr e r hx ↦ ?_⟩
    obtain ⟨p, rfl⟩ := hback y
    obtain ⟨q, rfl⟩ := hback z
    have e' : collarPoint k q.1 = wallPoint k p.1 := injective_compressPoint u
      ((collarPoint_compress q.1).symm.trans (e.trans (wallPoint_compress p.1)))
    obtain ⟨r₀, hr₀, rfl⟩ := exists_mapValueVec_eq ((hv q).symm.trans hx)
    refine (hδ p).trans ?_
    rw [hwall p q hyO (hcodim p ▸ hy) (h0 p ▸ hr) e' r₀ hr₀,
      show q.1.2 = p.1.2 from (congrArg Prod.snd e' :)]
    exact congrArg (fun r ↦ some (Quotient.mk _ r)) (addRadial_compress _ r₀).symm
  · obtain ⟨p, rfl⟩ := hback y
    refine (hδ p).trans ?_
    rw [hσ.off p ((hcodim p ▸ hy).imp_right fun hn ↦ absurd trivial hn)]
    rfl
  · exact continuous_recorded_compress hσ
  · obtain ⟨g, hg⟩ := (compressMove n k u).exists_back_total τ.family
    refine (hσ.regular_walls j).comap g.continuous ?_
    rintro w ⟨hy, r, hr, hf, hw⟩
    obtain ⟨p, e⟩ := hback ⟨w.1.1.1, hy⟩
    obtain ⟨r₀, hr₀, rfl⟩ := hrep p r
      ((congrArg (fun q ↦ (value (Collar.compressCollar u τ) q).2.get) e).trans hr)
    have hp : g w.1.1.1 = p.1 := by
      rw [show w.1.1.1 = (π p).1 from congrArg Subtype.val e.symm]
      exact hg p.1 p.2
    refine ⟨hp ▸ p.2, r₀, ?_, hf, hw⟩
    exact (congrArg (fun q ↦ (value τ q).2.get) (Subtype.ext hp)).trans hr₀
  · obtain ⟨O, hO, hqO, c, hc, htr⟩ := hσ.translated i' q₀ hq₀
    refine ⟨O, hO, hqO, c, hc, fun y hyO r hr ↦ ?_⟩
    obtain ⟨p, rfl⟩ := hback y
    obtain ⟨r₀, hr₀, rfl⟩ := hrep p r hr
    exact htr p hyO r₀ hr₀

end CobordismSingularities.Collar
