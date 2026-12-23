import Canon.CobordismSingularities.Proofs.Excision.BandPush
import Canon.CobordismSingularities.Proofs.Excision.CollarBelow
import Canon.CobordismSingularities.Proofs.Excision.TopDoubling
import Canon.CobordismSingularities.Structured.Proofs.Excision.AllowedClasses
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigPush
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls

/-!
# The deepest stratum below the points of a structured collar

Within the top collar of a structured configuration a point lies over a point of the deepest
stratum.  The class of a representative there, with its radial vector put in, describes the
product over the point of the collar, and the walls below are regular and translated.  So within
a collar of one width a configuration has recorded products.

## Main definitions

* `CobordismSingularities.Structured.Excision.topClass`: a class with its radial vector put in.
* `CobordismSingularities.Structured.Excision.belowClass σ c`: the classes below, within a width.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfigPart.exists_belowPoint`: the point below.
* `CobordismSingularities.Structured.Excision.IsConfig.exists_collarProduct`: the product.
* `CobordismSingularities.Structured.Excision.IsConfig.isCollared_belowClass`: recorded products.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (coordPart fold liftVector IsStandIn collarPoint collarCoords
  belowPoint belowCoord deepStandIn collarPoint_eq coordPart_belowCoord isStandIn_belowCoord
  belowPoint_eq_of_collarPoint_eq continuous_belowPoint mem_stratumCoords_iff_inLevel
  coord_eq_zero_of_mem_verticalTangent)
open CobordismSingularities.Generic (InLevel)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

/-- Regularity of walls is pulled back along maps of points given and continuous near each point
when there the pulled back walls are among those of one of the given graphs. -/
theorem IsRegularWalls.comap_locally {n : ℕ} {A A' P ι : Type} [TopologicalSpace A]
    [TopologicalSpace A'] [TopologicalSpace P]
    {S : ι → Set (((A × P) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)))}
    {S' : Set (((A' × P) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)))}
    (hS : ∀ i, IsRegularWalls (S i))
    (hle : ∀ w₀ ∈ S', ∃ (i : ι) (O : Set A') (φ : A' → A), IsOpen O ∧ w₀.1.1.1 ∈ O ∧
      ContinuousOn φ O ∧
        ∀ w ∈ S', w.1.1.1 ∈ O → (((φ w.1.1.1, w.1.1.2), w.1.2), w.2) ∈ S i) :
    IsRegularWalls S' := by
  classical
  choose g hg hgeq using fun i ↦ (hS i).1
  let G : (A' × P) × ((ℕ → ℝ) × Ambient n) → (ℕ → ℝ) × (ℕ → ℝ) := fun x ↦
    if h : ∃ w ∈ S', w.1 = x then h.choose.2 else 0
  have hG : ∀ (i : ι) (O : Set A') (φ : A' → A),
      (∀ w ∈ S', w.1.1.1 ∈ O → (((φ w.1.1.1, w.1.1.2), w.1.2), w.2) ∈ S i) →
      ∀ x ∈ Prod.fst '' S', x.1.1 ∈ O → G x = g i ((φ x.1.1, x.1.2), x.2) := by
    rintro i O φ hO _ ⟨w, hw, rfl⟩ hxO
    have h : ∃ w' ∈ S', w'.1 = w.1 := ⟨w, hw, rfl⟩
    simp only [G, dif_pos h]
    obtain ⟨hm, he⟩ := h.choose_spec
    rw [hgeq i _ (hO _ hm (by rw [he]; exact hxO)), he]
  refine ⟨⟨G, ?_, fun w hw ↦ ?_⟩, fun w₀ hw₀ ↦ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨i, O, φ, hO, hwO, hφ, hS'⟩ := hle w hw
    have hev : ∀ᶠ x in 𝓝[Prod.fst '' S'] w.1, x ∈ Prod.fst '' S' ∧ x.1.1 ∈ O :=
      Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((hO.preimage (continuous_fst.comp continuous_fst)).mem_nhds hwO))
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_
      (hev.mono fun x hx ↦ hG i O φ hS' x hx.1 hx.2) (hG i O φ hS' w.1 ⟨w, hw, rfl⟩ hwO)
    refine (hg i _ ⟨_, hS' w hw hwO, rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((((hφ.continuousAt (hO.mem_nhds hwO)).comp
        (f := fun x : (A' × P) × ((ℕ → ℝ) × Ambient n) ↦ x.1.1) (x := w.1)
        (continuous_fst.comp continuous_fst).continuousAt).prodMk
          (continuous_snd.comp continuous_fst).continuousAt).prodMk
            continuous_snd.continuousAt).mono_left nhdsWithin_le_nhds, hev.mono fun x hx ↦ ?_⟩)
    obtain ⟨⟨w', hw', rfl⟩, hx'⟩ := hx
    exact ⟨_, hS' w' hw' hx', rfl⟩
  · obtain ⟨i, O, φ, -, hwO, -, hS'⟩ := hle w hw
    rw [hG i O φ hS' w.1 ⟨w, hw, rfl⟩ hwO]
    exact hgeq i _ (hS' w hw hwO)
  · obtain ⟨i, O, φ, hO, hwO, hφ, hS'⟩ := hle w₀ hw₀
    obtain ⟨U, hU, hw₀U, r, r', Ψ, hΨ, hrep⟩ := (hS i).2 _ (hS' w₀ hw₀ hwO)
    exact ⟨O ∩ φ ⁻¹' U, hφ.isOpen_inter_preimage hO hU, ⟨hwO, hw₀U⟩, r, r', fun x ↦ Ψ (φ x),
      ⟨fun x hx ↦ hΨ.1 _ hx.2, fun q ↦ (hΨ.2 q).comp
        (f := fun x : A' × (Fin r → ℝ) ↦ (φ x.1, x.2))
        ((hφ.comp continuous_fst.continuousOn fun x hx ↦ hx.1.1).prodMk
          continuous_snd.continuousOn) fun x hx ↦ ⟨hx.1.2, hx.2⟩⟩,
      fun w hw hwU h0 ↦ hrep _ (hS' w hw hwU.1) hwU.2 h0⟩

/-- The radial coordinate is no coordinate of the deepest stratum. -/
theorem zero_notMem_stratumCoords (k : ℕ) : 0 ∉ stratumCoords (k + 1) (k + 1) := by
  rintro (h | ⟨h, -⟩) <;> omega

/-- The point of the wall under a point of the collar has its point below. -/
theorem belowPoint_eq_of_collarPoint_eq_wallPoint {n k l : ℕ} {p q : Point n l}
    (h : collarPoint k q = wallPoint k p) : belowPoint k q = belowPoint k p := by
  refine Prod.ext (Prod.ext (funext fun r ↦ ?_) (congrArg (fun z : Point n l ↦ z.1.2) h :))
    (congrArg (fun z : Point n l ↦ z.2) h :)
  show belowCoord n k (deepStandIn k) q.1.1 r = belowCoord n k (deepStandIn k) p.1.1 r
  unfold belowCoord
  split_ifs with h₁ h₂
  · rfl
  · have hk : 1 ≤ r - (n + 2) := by rcases h₂ with ⟨_, h₃⟩ | ⟨h₃, -⟩ <;> omega
    have e := congrFun (congrArg (fun z : Point n l ↦ z.1.1) h) (r - (n + 2))
    simp only [wallPoint, Function.update_of_ne (show r - (n + 2) ≠ 0 by omega), collarPoint,
      indicator_of_mem (show r - (n + 2) ∈ collarCoords k from
        Or.inr (mem_stratumCoords_iff_inLevel.2 h₂)), fold,
      if_neg (show ¬ r - (n + 2) < 1 by omega), coordPart,
      show n + 2 + (r - (n + 2)) = r by omega] at e
    exact e
  · rfl

variable {n k m : ℕ} {X : ConfigShape n (k + 1)} {K : Fin n → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}

/-- Folding does nothing at the deepest stratum. -/
theorem foldedCoord_eq_coordPart {v : ConfigValue X} (hv : codim v = k + 1) (y : ℕ → ℝ) :
    foldedCoord y v = coordPart n y :=
  funext fun _ ↦ by simp [foldedCoord, fold, hv]

/-- Folding at a point of the collar folds the top radial only. -/
theorem collarPoint_apply {p : Point n a.len} {v : ConfigValue X} (hv : codim v ≤ k) {r : ℕ}
    (hr : r ∈ collarCoords k) :
    (collarPoint k p).1.1 r = foldedCoord p.1.1 v r := by
  show (collarCoords k).indicator (fold 1 (coordPart n p.1.1)) r = _
  rw [indicator_of_mem hr]
  rcases hr with rfl | hr
  · simp [foldedCoord, fold, show 0 < k + 1 - codim v by omega]
  · have : k + 1 ≤ r := by rcases hr with h | ⟨h, -⟩ <;> omega
    simp [foldedCoord, fold, show ¬ r < 1 by omega, show ¬ r < k + 1 - codim v by omega]

/-- The representative of a value of the deepest stratum with its radial vector, as a class. -/
def topClass : StratumValue X (Fin.last k).succ → StratumValue X (Fin.last k).succ :=
  Quotient.map (Rep.addRadial (k + 1)) fun r r' ⟨g, hg⟩ ↦ ⟨g, by
    show g • r'.addRadial (k + 1) = r.addRadial (k + 1)
    rw [← Rep.addRadial_smul]
    exact congrArg _ hg⟩

/-- Putting in the radial vector is continuous on classes. -/
theorem continuous_topClass : Continuous (topClass (X := X)) :=
  have h : Continuous (Rep.addRadial (P := X.Frame (Fin.last k).succ) (n := n)
      (c := ((Fin.last k).succ : ℕ)) (k + 1)) :=
    Rep.continuous_iff.2 ⟨Rep.continuous_frame_vec.fst, continuous_pi fun d ↦ by
      show Continuous fun r : StratumRep X (Fin.last k).succ ↦
        withRadial (k + 1) ((Fin.last k).succ : ℕ) r.vec d
      unfold withRadial
      split_ifs
      · exact continuous_const
      · exact (continuous_apply d).comp Rep.continuous_frame_vec.snd⟩
  h.quotient_map' _

/-- The class with radial vector of a value of the deepest stratum, or none. -/
def topValue (v : ConfigValue X) : Option (StratumValue X (Fin.last k).succ) :=
  if h : v.1 = (Fin.last k).succ then some (topClass (h ▸ v.2)) else none

/-- The class of a representative at the deepest stratum. -/
theorem topValue_mkValue (r : StratumRep X (Fin.last k).succ) :
    topValue (mkValue (Fin.last k).succ r) = some (Quotient.mk _ (r.addRadial (k + 1))) :=
  (dif_pos rfl).trans rfl

/-- The representatives of the class of a value. -/
theorem exists_of_topValue_eq {v : ConfigValue X} {r : StratumRep X (Fin.last k).succ}
    (h : topValue v = some (Quotient.mk _ r)) :
    ∃ r₀, v = mkValue (Fin.last k).succ r₀ ∧ r₀.addRadial (k + 1) = r := by
  obtain ⟨j, r₁, rfl⟩ := exists_mkValue v
  by_cases hj : j = (Fin.last k).succ
  · subst hj
    rw [topValue_mkValue, Option.some.injEq] at h
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h.symm)
    exact ⟨g • r₁, (mkValue_eq_iff.2 ⟨g, rfl⟩).symm, (Rep.addRadial_smul (k + 1) g r₁).trans hg⟩
  · rw [topValue, dif_neg (show (mkValue j r₁).1 ≠ (Fin.last k).succ from hj)] at h
    exact absurd h (Option.some_ne_none _).symm

/-- A frame over the deepest stratum with the radial vector put in is one of the collar. -/
theorem IsConfig.isCollarRep (hσ : IsConfig σ) (hk : k + 1 ≤ n) {q : σ.family.total}
    {r : StratumRep X (Fin.last k).succ} (hr : value σ q = mkValue (Fin.last k).succ r) :
    IsCollarRep (r.addRadial (k + 1)) ∧ IsWalls (Fin.last k) (r.addRadial (k + 1)) := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
  have hcod : codim (value σ q) = k + 1 := by rw [hr]; rfl
  obtain ⟨hli, hd, -⟩ := (hσ β).frame q hβ
    (fun p hp ↦ absurd hp (by rw [hcod, Nat.sub_self]; omega)) _ r hr
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈⟩ := ((hσ β).walls q hβ _ r hr).1
  refine ⟨?_, ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈⟩⟩
  have hregular : ∀ j : ℕ, IsRegularWalls {w : ((Unit × X.Frame (Fin.last k).succ) ×
      ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)) |
        w.1.1.2 = r.frame ∧ (w.1.2, w.2) ∈ r.walls j} := fun j ↦
    ((hσ β).regular_walls (Fin.last k) j).comap (φ := fun _ ↦ q.1) continuous_const
      fun w hw ↦ ⟨hβ, r, hr, hw.1.symm, hw.2⟩
  have hv : ∀ (d : Fin n) (p : ℕ), p ∉ stratumCoords (k + 1) (k + 1) → (r.vec d).1 p = 0 := by
    intro d p hp
    have hev : ∀ᶠ z in 𝓝 q.1, z ∈ σ.family.total → z.1.1 (n + 2 + p) = 0 := by
      obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 ((isOpen_discrete {k + 1}).preimage
        (continuous_codim.comp
          (σ.str : TangentField (configType X) σ.family.total).continuous_value) :)
      filter_upwards [hO.mem_nhds (show q.1 ∈ O by
        have h : q ∈ Subtype.val ⁻¹' O := by rw [hOeq]; exact hcod
        exact h)] with z hzO hz
      have hz' : (⟨z, hz⟩ : σ.family.total) ∈ Subtype.val ⁻¹' O := hzO
      rw [hOeq] at hz'
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 hz
      exact (hσ γ).support ⟨z, hz⟩ hγ p
        (by rw [show codim (value σ ⟨z, hz⟩) = k + 1 from hz']; exact hp)
    have h := coord_eq_zero_of_mem_verticalTangent hev
      ((hσ β).support q hβ p (by rw [hcod]; exact hp)) (hd d).1
    simpa [liftVector, show ¬ n + 2 + p < n + 2 by omega] using h
  have hj : ((Fin.last k).succ : ℕ) = k + 1 := rfl
  have hrad : radialCoord (k + 1) (((Fin.last k).succ : ℕ) - 1) = 0 := Nat.sub_self _
  refine ⟨?_, fun d ↦ ⟨fun p hp ↦ ?_, fun h ↦ ?_⟩, hregular⟩
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    have hlt : n - (k + 1) < n - k := by omega
    have hterm : ∀ d : Fin (n - k), (d : ℕ) ≠ n - (k + 1) →
        withRadial (k + 1) ((Fin.last k).succ : ℕ) r.vec (d.castLE (Nat.sub_le _ _)) =
          r.vec (d.castLE (Nat.sub_le _ _)) := fun d hd' ↦ if_neg hd'
    have hlast : g ⟨n - (k + 1), hlt⟩ = 0 := by
      have h := congrArg (fun u : Ambient n ↦ u.1 0) hg
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_zero, Pi.zero_apply] at h
      rw [Finset.sum_eq_single ⟨n - (k + 1), hlt⟩] at h
      · simpa [Rep.addRadial, withRadial, hj, show radialCoord (k + 1) k = 0 from Nat.sub_self _]
          using h
      · intro d _ hne
        have hd' : (d : ℕ) ≠ n - (k + 1) := fun e ↦ hne (Fin.ext e)
        simp [Rep.addRadial, withRadial, hd', hv _ 0 (zero_notMem_stratumCoords k)]
      · simp
    let g' : Fin (n - (k + 1)) → ℝ := fun d ↦ g (d.castLE (by omega))
    have hzero : ∑ d, g' d • r.vec (d.castLE (Nat.sub_le _ _)) = 0 := by
      rw [← hg]
      refine Fintype.sum_of_injective (Fin.castLE (by omega)) (Fin.castLE_injective _) _ _
        (fun d hd' ↦ ?_) fun d ↦ ?_
      · rw [show d = ⟨n - (k + 1), hlt⟩ from Fin.ext (le_antisymm
          (show (d : ℕ) ≤ n - (k + 1) by omega)
          (not_lt.1 fun h ↦ hd' ⟨⟨d, h⟩, rfl⟩)), hlast, zero_smul]
      · exact congrArg _ (hterm (d.castLE (by omega)) d.isLt.ne).symm
    intro d
    by_cases hd' : (d : ℕ) = n - (k + 1)
    · rw [show d = ⟨n - (k + 1), hlt⟩ from Fin.ext hd', hlast]
    · exact hli g' hzero ⟨d, by omega⟩
  · show (withRadial (k + 1) _ r.vec d).1 p = 0
    unfold withRadial
    split_ifs
    · rw [hrad]
      exact Pi.single_eq_of_ne (fun e ↦ hp (Or.inl e)) _
    · exact hv d p fun h ↦ hp (Or.inr h)
  · show withRadial (k + 1) _ r.vec d = 0
    unfold withRadial
    rw [if_neg (by rw [hj]; omega)]
    exact (hd d).2 (by rw [hj]; omega)

/-- **The point below.** Within a top collar the point below is in the part, of the deepest
stratum, and the folded point is in the product over the point of the collar with a representative
there. -/
theorem IsConfigPart.exists_belowPoint {β : Fin m} (hσ : IsConfigPart σ β) (hk : k + 1 ≤ n)
    {p : σ.family.total} (hp : p.1 ∈ σ.family.part β) (hi : codim (value σ p) ≤ k) {c : ℝ}
    (hc : ∀ z : Point n a.len × ConfigValue X, timeParam z.1 = timeParam p.1 →
      codim z.2 ≤ k → z.1.1.1 0 < c → (z ∈ strata σ β ↔ z ∈ coneSet (Fin.last k) (strata σ β)))
    (hr : |coordPart n p.1.1.1 0| < c) :
    ∃ h : belowPoint k p.1 ∈ σ.family.part β, ∃ r : StratumRep X (Fin.last k).succ,
      value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = mkValue (Fin.last k).succ r ∧
      foldedPoint p.1 (value σ p) ∈
        productSet (Fin.last k) {(collarPoint k p.1, r.addRadial (k + 1))} := by
  have hx0 : foldedCoord p.1.1.1 (value σ p) 0 = |coordPart n p.1.1.1 0| :=
    if_pos (show 0 < k + 1 - codim (value σ p) by omega)
  obtain ⟨w, ⟨zS, hS, rS, hrS, a', -, rfl⟩, j, e, rE, hE, pt, r', hover, h₁, h₂⟩ :=
    (hc (foldedPoint p.1 (value σ p)) rfl hi (hx0.trans_lt hr)).1 ⟨p.1, hp, rfl⟩
  obtain ⟨q, hq, rfl⟩ := hS
  let q' : σ.family.total := ⟨q, σ.family.mem_total_of_mem_part hq⟩
  have hvq : value σ q' = mkValue (Fin.last k).succ rS := hrS
  have hcod : codim (value σ q') = k + 1 := by rw [hvq]; rfl
  have hpt : ∀ r ∈ collarCoords k, pt r = 0 := fun r hr ↦
    ((hσ.walls q' hq _ rS hvq).1.support j _ hover.offset r (notMem_range_linkCoord_of_collar hr)).1
  simp only [Prod.ext_iff, foldedPoint] at h₁
  obtain ⟨⟨hx, ht⟩, hs⟩ := h₁
  rw [foldedCoord_eq_coordPart hcod] at hx
  have hrad : radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 := Nat.sub_self _
  rw [hrad] at hx
  have hq0 : ∀ r ∉ stratumCoords (k + 1) (k + 1), coordPart n q.1.1 r = 0 :=
    fun r hr ↦ hσ.support q' hq r (by rwa [hcod])
  have hcoord : coordPart n (belowPoint k p.1).1.1 = coordPart n q.1.1 := by
    funext r
    show coordPart n (belowCoord n k (deepStandIn k) p.1.1.1) r = _
    rw [coordPart_belowCoord]
    split_ifs with hlev
    · have hmem : r ∈ collarCoords k :=
        Or.inr (mem_stratumCoords_iff_inLevel.2 hlev)
      have hne : r ≠ 0 := fun h0 ↦ zero_notMem_stratumCoords k
        (h0 ▸ mem_stratumCoords_iff_inLevel.2 hlev)
      have e := congrFun hx r
      rw [← collarPoint_apply hi hmem] at e
      simp only [Pi.add_apply, hpt r hmem, Pi.single_eq_of_ne hne, zero_add] at e
      rw [← e, collarPoint_eq]
      simp only [Pi.add_apply, Pi.single_eq_of_ne hne, zero_add]
      show _ = coordPart n (belowCoord n k (deepStandIn k) p.1.1.1) r
      rw [coordPart_belowCoord, if_pos hlev]
    · exact (hq0 r fun h ↦
        hlev (mem_stratumCoords_iff_inLevel.1 h)).symm
  obtain ⟨hmem, hval⟩ := hσ.invariant q' hq (belowPoint k p.1).1.1
    (by rw [hcod]; exact isStandIn_belowCoord hk _)
    (by rw [foldedCoord_eq_coordPart hcod, foldedCoord_eq_coordPart hcod]; exact hcoord)
  have hb : (((belowPoint k p.1).1.1, q.1.2), q.2) = belowPoint k p.1 :=
    Prod.ext (Prod.ext rfl ht.symm) hs.symm
  refine ⟨hb ▸ hmem, rS,
    ((congrArg (value σ) (Subtype.ext hb.symm)).trans hval).trans hvq,
    _, rfl, j, e, rE, hE, pt, r', hover, ?_, h₂⟩
  have ha : a' = |coordPart n p.1.1.1 0| := by
    have h := congrFun hx 0
    rw [hx0] at h
    simpa [hpt 0 (Or.inl rfl), hq0 0 (zero_notMem_stratumCoords k)] using h.symm
  rw [collarPoint_eq]
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  show foldedCoord p.1.1.1 (value σ p) = _
  rw [hx, ha, hcoord]

/-- Within a top collar a product with the class below lies in the part. -/
theorem IsConfigPart.exists_of_mem_productSet {β : Fin m} (hσ : IsConfigPart σ β)
    {p : Point n a.len} {c : ℝ}
    (hc : ∀ z : Point n a.len × ConfigValue X, timeParam z.1 = timeParam p →
      codim z.2 ≤ k → z.1.1.1 0 < c → (z ∈ strata σ β ↔ z ∈ coneSet (Fin.last k) (strata σ β)))
    (hr : |coordPart n p.1.1 0| < c) (h : belowPoint k p ∈ σ.family.part β)
    {r : StratumRep X (Fin.last k).succ}
    (hv : value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = mkValue (Fin.last k).succ r)
    {z : Point n a.len × ConfigValue X}
    (hz : z ∈ productSet (Fin.last k) {(collarPoint k p, r.addRadial (k + 1))}) :
    ∃ q : σ.family.total, q.1 ∈ σ.family.part β ∧ collarPoint k q.1 = collarPoint k p ∧
      foldedPoint q.1 (value σ q) = z := by
  have hcodz := codim_le_of_mem_productSet hz
  obtain ⟨w, rfl, j, e, rE, hE, pt, r', hover, h₁, h₂⟩ := hz
  obtain ⟨hwalls, -⟩ := hσ.walls ⟨_, σ.family.mem_total_of_mem_part h⟩ h _ r hv
  have hpt : ∀ r ∈ collarCoords k, pt r = 0 := fun r hr ↦
    (hwalls.support j _ hover.offset r (notMem_range_linkCoord_of_collar hr)).1
  have hzc : ∀ r ∈ collarCoords k, z.1.1.1 r = (collarPoint k p).1.1 r := fun r hr ↦ by
    rw [h₁]
    simp [hpt r hr]
  have hz0 : z.1.1.1 0 = |coordPart n p.1.1 0| := by
    rw [hzc 0 (Or.inl rfl)]
    show (collarCoords k).indicator _ 0 = _
    rw [indicator_of_mem (show (0 : ℕ) ∈ collarCoords k from Or.inl rfl)]
    exact if_pos one_pos
  have hcod : codim (value σ ⟨_, σ.family.mem_total_of_mem_part h⟩) = k + 1 := by rw [hv]; rfl
  obtain ⟨q, hq, rfl⟩ : z ∈ strata σ β :=
    (hc z (by rw [h₁]; rfl) hcodz (hz0.trans_lt hr)).2
      ⟨_, ⟨_, ⟨_, h, rfl⟩, r, hv, |coordPart n p.1.1 0|, abs_nonneg _, rfl⟩,
        j, e, rE, hE, pt, r', hover, h₁.trans (by
          rw [collarPoint_eq, foldedCoord_eq_coordPart hcod]
          simp only [show radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 from
            Nat.sub_self _]
          rfl), h₂⟩
  refine ⟨⟨q, σ.family.mem_total_of_mem_part hq⟩, hq, ?_, rfl⟩
  refine Prod.ext (Prod.ext (funext fun r ↦ ?_)
    (congrArg (fun P : Point n a.len ↦ P.1.2) h₁ :))
    (congrArg (fun P : Point n a.len ↦ P.2) h₁ :)
  by_cases hr : r ∈ collarCoords k
  · rw [← hzc r hr]
    exact collarPoint_apply (v := value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩) hcodz hr
  · show (collarCoords k).indicator _ r = (collarCoords k).indicator _ r
    rw [indicator_of_notMem hr, indicator_of_notMem hr]

/-- The top collars of all parts have one width over the box. -/
def HasCollarWidth (σ : StructuredFamily (fieldStructure (configType X)) m K a) (c : ℝ) : Prop :=
  ∀ (β : Fin m) (z : Point n a.len × ConfigValue X), timeParam z.1 ∈ σ.family.intervals.box →
    codim z.2 ≤ k → z.1.1.1 0 < c → (z ∈ strata σ β ↔ z ∈ coneSet (Fin.last k) (strata σ β))

/-- The width, read at the time of a point of a part. -/
theorem HasCollarWidth.at_point {c : ℝ} (hc : HasCollarWidth σ c) {β β' : Fin m}
    {p : Point n a.len} (hp : p ∈ σ.family.part β') (z : Point n a.len × ConfigValue X)
    (hz : timeParam z.1 = timeParam p) (hzi : codim z.2 ≤ k) (hzc : z.1.1.1 0 < c) :
    z ∈ strata σ β ↔ z ∈ coneSet (Fin.last k) (strata σ β) :=
  hc β z (hz.symm ▸ (σ.family.isBordismFamily β').mem_box _ hp) hzi hzc

/-- **The product over a point of the collar.** Within a top collar of one width the points over
the point of the collar of a point are exactly one product with the representative below, and
lie in the parts of the point. -/
theorem IsConfig.exists_collarProduct (hσ : IsConfig σ) (hk : k + 1 ≤ n) {c : ℝ}
    (hc : HasCollarWidth σ c) (p : σ.family.total) (hp : codim (value σ p) ≤ k)
    (hr : |coordPart n p.1.1.1 0| < c) :
    ∃ (h : belowPoint k p.1 ∈ σ.family.total) (r : StratumRep X (Fin.last k).succ),
      value σ ⟨_, h⟩ = mkValue (Fin.last k).succ r ∧
      (∀ β, p.1 ∈ σ.family.part β → belowPoint k p.1 ∈ σ.family.part β) ∧
      (∀ q : σ.family.total, collarPoint k q.1 = collarPoint k p.1 → codim (value σ q) ≤ k →
        foldedPoint q.1 (value σ q) ∈
          productSet (Fin.last k) {(collarPoint k p.1, r.addRadial (k + 1))} ∧
        ∀ β, p.1 ∈ σ.family.part β → q.1 ∈ σ.family.part β) ∧
      ∀ z ∈ productSet (Fin.last k) {(collarPoint k p.1, r.addRadial (k + 1))},
        ∃ q : σ.family.total, collarPoint k q.1 = collarPoint k p.1 ∧
          foldedPoint q.1 (value σ q) = z := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨hT, r, hv, -⟩ :=
    (hσ β).exists_belowPoint hk hβ hp (fun z ↦ hc.at_point hβ z) hr
  have hall : ∀ q : σ.family.total, collarPoint k q.1 = collarPoint k p.1 →
      codim (value σ q) ≤ k → foldedPoint q.1 (value σ q) ∈
        productSet (Fin.last k) {(collarPoint k p.1, r.addRadial (k + 1))} := by
    intro q e hq
    obtain ⟨eb, er⟩ := belowPoint_eq_of_collarPoint_eq e
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
    obtain ⟨h', r₁, hv₁, hmem⟩ :=
      (hσ γ).exists_belowPoint hk hγ hq (fun z ↦ hc.at_point hγ z) (er.trans_lt hr)
    rw [show (⟨_, σ.family.mem_total_of_mem_part h'⟩ : σ.family.total) =
      ⟨_, σ.family.mem_total_of_mem_part hT⟩ from Subtype.ext eb, hv] at hv₁
    obtain ⟨g, hg⟩ := mkValue_eq_iff.1 hv₁.symm
    rwa [e, ← hg, Rep.addRadial_smul, productSet_smul] at hmem
  have hbelow : ∀ γ, p.1 ∈ σ.family.part γ → belowPoint k p.1 ∈ σ.family.part γ :=
    fun γ hγ ↦ ((hσ γ).exists_belowPoint hk hγ hp (fun z ↦ hc.at_point hγ z) hr).1
  refine ⟨σ.family.mem_total_of_mem_part hT, r, hv, hbelow,
    fun q e hq ↦ ⟨hall q e hq, fun γ hγ ↦ ?_⟩, fun z hz ↦
      let ⟨q, _, hq⟩ :=
        (hσ β).exists_of_mem_productSet (fun z ↦ hc.at_point hβ z) hr hT hv hz
      ⟨q, hq⟩⟩
  obtain ⟨q', hq', e', he⟩ := (hσ γ).exists_of_mem_productSet
    (fun z ↦ hc.at_point hγ z) hr (hbelow γ hγ) hv (hall q e hq)
  obtain ⟨δ, hδ⟩ := mem_iUnion.1 q.2
  have hv' : value σ q' = value σ q := congrArg Prod.snd he
  obtain ⟨hmem, -⟩ := (hσ γ).invariant q' hq' q.1.1.1
    (by rw [hv']; exact (hσ δ).standIn q hδ)
    (by rw [hv']; exact ((congrArg (fun z ↦ z.1.1.1) he :).symm.trans (by rw [hv']; rfl)))
  have hpt : ((q.1.1.1, q'.1.1.2), q'.1.2) = q.1 :=
    Prod.ext (Prod.ext rfl (congrArg (fun z ↦ z.1.1.2) he :))
      (congrArg (fun z ↦ z.1.2) he :)
  exact hpt ▸ hmem

open Classical in
/-- The classes below with radial vectors, within a width. -/
def belowClass (σ : StructuredFamily (fieldStructure (configType X)) m K a) (c : ℝ)
    (p : σ.family.total) : Option (StratumValue X (Fin.last k).succ) :=
  if codim (value σ p) ≤ k ∧ |coordPart n p.1.1.1 0| < c then
    if h : belowPoint k p.1 ∈ σ.family.total then topValue (value σ ⟨_, h⟩) else none
  else none

/-- The class over a point below with a representative. -/
theorem belowClass_eq {c : ℝ} {p : σ.family.total} (hp : codim (value σ p) ≤ k)
    (hr : |coordPart n p.1.1.1 0| < c) {h : belowPoint k p.1 ∈ σ.family.total}
    {r : StratumRep X (Fin.last k).succ} (hv : value σ ⟨_, h⟩ = mkValue (Fin.last k).succ r) :
    belowClass σ c p = some (Quotient.mk _ (r.addRadial (k + 1))) := by
  rw [belowClass, if_pos ⟨hp, hr⟩, dif_pos h, hv, topValue_mkValue]

/-- The representatives of the classes below. -/
theorem exists_of_belowClass_eq {c : ℝ} {p : σ.family.total}
    {r : StratumRep X (Fin.last k).succ} (h : belowClass σ c p = some (Quotient.mk _ r)) :
    codim (value σ p) ≤ k ∧ |coordPart n p.1.1.1 0| < c ∧
      ∃ (hb : belowPoint k p.1 ∈ σ.family.total) (r₀ : StratumRep X (Fin.last k).succ),
        value σ ⟨_, hb⟩ = mkValue (Fin.last k).succ r₀ ∧ r₀.addRadial (k + 1) = r := by
  unfold belowClass at h
  split_ifs at h with h₁ h₂
  exact ⟨h₁.1, h₁.2, h₂, exists_of_topValue_eq h⟩

/-- **Recorded products below a width.** A configuration with a top collar of one width has
recorded products within it. -/
theorem IsConfig.isCollared_belowClass (hσ : IsConfig σ) (hk : k + 1 ≤ n) {c : ℝ} (hc₀ : 0 < c)
    (hc : HasCollarWidth σ c) : IsCollared σ (Iio c) (Iio c) (belowClass σ c) := by
  have hnone : ∀ p : σ.family.total, belowClass σ c p ≠ none →
      ∃ r : StratumRep X (Fin.last k).succ,
        belowClass σ c p = some (Quotient.mk _ r) := fun p hp ↦ by
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hp
    obtain ⟨r, rfl⟩ := Quotient.exists_rep q
    exact ⟨r, hq⟩
  refine ⟨fun p hp hr ↦ ?_, fun p q hp hq hr e ↦ ?_, fun q₀ _ ↦ ?_, fun p hp ↦ ?_,
    ?_, fun j ↦ ?_, fun i' q₀ hq₀ ↦ ?_⟩
  · obtain ⟨hT, r, hv, -, hall, hex⟩ := hσ.exists_collarProduct hk hc p hp hr
    obtain ⟨hβ, hw⟩ := hσ.isCollarRep hk hv
    refine ⟨_, hβ, hw, fun q e hq ↦ ⟨(hall q e hq).1, fun hE ↦ ?_⟩, hex⟩
    obtain ⟨eb, er⟩ := belowPoint_eq_of_collarPoint_eq e
    exact belowClass_eq hq (er.trans_lt hE) (h := eb.symm ▸ hT) (by rw [← hv]; congr 2)
  · obtain ⟨_, _, _, _, hall, _⟩ := hσ.exists_collarProduct hk hc p hp hr
    exact (hall q e hq).2
  · refine ⟨univ, isOpen_univ, mem_univ _, c, hc₀, fun p q _ hp hr e r hx ↦ ?_⟩
    have eb := belowPoint_eq_of_collarPoint_eq_wallPoint e
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
    have hcod : codim (value σ q) = k + 1 := by rw [hx]; rfl
    obtain ⟨hmem, hval⟩ := (hσ γ).invariant q hγ (belowPoint k p.1).1.1
      (by rw [hcod]; exact isStandIn_belowCoord hk _) (by
        rw [foldedCoord_eq_coordPart hcod, foldedCoord_eq_coordPart hcod, ← eb]
        funext t
        show coordPart n (belowCoord n k (deepStandIn k) q.1.1.1) t = _
        rw [coordPart_belowCoord]
        split_ifs with ht
        · rfl
        · exact ((hσ γ).support q hγ t (by
            rw [hcod]
            exact fun h ↦ ht
              (mem_stratumCoords_iff_inLevel.1 h))).symm)
    have hb : (((belowPoint k p.1).1.1, q.1.1.2), q.1.2) = belowPoint k p.1 :=
      Prod.ext (Prod.ext rfl (congrArg (fun w : Point n a.len ↦ w.1.2) e :))
        (congrArg (fun w : Point n a.len ↦ w.2) e :)
    exact belowClass_eq hp hr (h := hb ▸ σ.family.mem_total_of_mem_part hmem)
      (((congrArg (value σ) (Subtype.ext hb.symm)).trans hval).trans hx)
  · exact if_neg fun h ↦ hp.elim (not_lt.2 h.1) fun hE ↦ hE h.2
  · let B : {p // belowClass σ c p ≠ none} → σ.family.total := fun p ↦
      ⟨belowPoint k p.1.1, (hnone p.1 p.2).elim fun r hr ↦ (exists_of_belowClass_eq hr).2.2.fst⟩
    have hB : Continuous B := ((continuous_belowPoint k).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have hmk : ∀ p, ∃ x : StratumValue X (Fin.last k).succ,
        value σ (B p) = ⟨(Fin.last k).succ, x⟩ := fun p ↦ by
      obtain ⟨r, hr⟩ := hnone p.1 p.2
      obtain ⟨-, -, hb, r₀, hv, -⟩ := exists_of_belowClass_eq hr
      exact ⟨_, hv⟩
    choose x hx using hmk
    have hxc : Continuous x := by
      rw [(Topology.IsOpenEmbedding.sigmaMk
        (i := (Fin.last k).succ)).toIsEmbedding.continuous_iff]
      exact ((σ.str : TangentField (configType X) σ.family.total).continuous_value.comp hB).congr hx
    refine (continuous_topClass.comp hxc).congr fun p ↦ ?_
    obtain ⟨r, hr⟩ := hnone p.1 p.2
    obtain ⟨-, -, hb, r₀, hv, rfl⟩ := exists_of_belowClass_eq hr
    have e : x p = Quotient.mk _ r₀ := eq_of_heq (Sigma.mk.inj_iff.1 ((hx p).symm.trans hv)).2
    simp only [Function.comp_apply, e, hr, Option.get_some]
    rfl
  · refine IsRegularWalls.comap_locally (fun β ↦ (hσ β).regular_walls (Fin.last k) j)
      ?_
    rintro w₀ ⟨hp₀, r, hr, -, -⟩
    obtain ⟨-, -, hb, -⟩ := exists_of_belowClass_eq hr
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hb
    obtain ⟨O, hO, hOo, hmem⟩ := mem_nhds_iff.1
      ((continuous_belowPoint k).continuousAt.eventually
        ((σ.family.isOpenPullback_part β) _ hβ).2)
    refine ⟨β, O, belowPoint k, hOo, hmem, (continuous_belowPoint k).continuousOn, ?_⟩
    rintro w ⟨hp, r', hr', hf, hw⟩ hwO
    obtain ⟨-, -, hb', r₀, hv, rfl⟩ := exists_of_belowClass_eq hr'
    have h := hO hwO
    simp only [mem_ofPred_eq, Canon.TopologicalSimplex.map_id] at h
    exact ⟨h.2 hb', r₀, hv, hf, hw⟩
  · have htr : ∀ β : Fin m, ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ p : σ.family.total, p.1 ∈ σ.family.part β → timeParam p.1 ∈ O →
          ∀ r, value σ p = mkValue (Fin.last k).succ r →
            IsTranslated (Fin.last k) i' ε r := fun β ↦ (hσ β).translated _ i' q₀ hq₀
    choose O hO hmem ε hε htr using htr
    refine ⟨⋂ β, O β, isOpen_iInter_of_finite hO, mem_iInter.2 hmem,
      Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 ε),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_, fun p hpO r hr ↦ ?_⟩
    · cases o with
      | none => exact one_pos
      | some β => exact hε β
    obtain ⟨-, -, hb, r₀, hv, rfl⟩ := exists_of_belowClass_eq hr
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hb
    intro j hj e U pt V hw he d b hd hdc
    exact htr β ⟨_, hb⟩ hβ (mem_iInter.1 hpO β) r₀ hv j hj e U pt V hw he d b hd
      (hdc.trans_le (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 ε)
        (Finset.mem_univ (some β))))

end CobordismSingularities.Structured.Excision
