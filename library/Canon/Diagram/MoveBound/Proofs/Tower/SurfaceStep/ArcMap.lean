/-
Maps between paths of placed edges.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Placed
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Radial
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds

/-!
# Maps between arcs

The vertices of a path are numbered from one end, each edge going up by one.  So placed edges
forming a path are carried onto the unit interval by the map affine on each edge, and two paths
are carried onto each other, end to end, with boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_pathNumbering`: the numbering of a path.
* `LowDimensionalTopology.Tower.exists_pathParam`: the map of a path onto the unit interval.
* `LowDimensionalTopology.Tower.exists_arcMap`: **the map between two arcs**.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The vertices of a path are numbered from an end, each edge going up by one. -/
theorem exists_pathNumbering {α : Type*} [DecidableEq α] {Z : Finset (Finset α)} {a : α}
    (h2 : ∀ e ∈ Z, e.card = 2) (hdeg : ∀ v, (Z.filter (v ∈ ·)).card ≤ 2)
    (ha : (Z.filter (a ∈ ·)).card ≤ 1)
    (hlink : ∀ v ∈ TriangleSurface.vertices Z, Relation.ReflTransGen (EdgeLinked Z) a v) :
    ∃ n : α → ℕ, n a = 0 ∧
      (∀ v ∈ insert a (TriangleSurface.vertices Z), n v ≤ Z.card) ∧
      InjOn n (insert a (TriangleSurface.vertices Z) : Finset α) ∧
      (∀ e ∈ Z, ∃ x y, e = {x, y} ∧ n y = n x + 1) ∧
      (∀ i < Z.card, ∃ x y, ({x, y} : Finset α) ∈ Z ∧ n x = i ∧ n y = i + 1) ∧
      ∀ v ∈ TriangleSurface.vertices Z, (Z.filter (v ∈ ·)).card = 1 → v = a ∨ n v = Z.card := by
  obtain ⟨k, hk⟩ : ∃ k, Z.card = k := ⟨_, rfl⟩
  induction k generalizing Z a with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hk
    have h0 : TriangleSurface.vertices (∅ : Finset (Finset α)) = ∅ := rfl
    exact ⟨0, rfl, fun _ _ => Nat.zero_le _, by simp [h0], by simp, by simp, by simp [h0]⟩
  | succ k ih =>
    -- the first edge
    obtain ⟨e, he, hae⟩ : ∃ e ∈ Z, a ∈ e := by
      obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < Z.card)
      obtain ⟨x, hx⟩ := card_pos.1 (by rw [h2 e he]; norm_num : 0 < e.card)
      rcases (hlink x (TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩)).cases_head with
        rfl | ⟨u, ⟨f, hf, haf, -⟩, -⟩
      exacts [⟨e, he, hx⟩, ⟨f, hf, haf⟩]
    have honly : ∀ f ∈ Z, a ∈ f → f = e := fun f hf haf =>
      Finset.card_le_one.1 ha f (mem_filter.2 ⟨hf, haf⟩) e (mem_filter.2 ⟨he, hae⟩)
    obtain ⟨w, hwa, rfl⟩ : ∃ w, w ≠ a ∧ e = {a, w} := by
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (h2 e he)
      rcases Finset.mem_insert.1 hae with rfl | h
      · exact ⟨y, hxy.symm, rfl⟩
      · exact ⟨x, (Finset.mem_singleton.1 h) ▸ hxy,
          by rw [Finset.mem_singleton.1 h, Finset.pair_comm]⟩
    set e : Finset α := {a, w} with hedef
    have hwe : w ∈ e := by simp [hedef]
    set Z' := Z.erase e with hZ'
    have hk' : Z'.card = k := by rw [card_erase_of_mem he, hk, Nat.add_sub_cancel]
    have hreach : ∀ v, Relation.ReflTransGen (EdgeLinked Z) a v →
        v = a ∨ Relation.ReflTransGen (EdgeLinked Z') w v := fun v hv => by
      induction hv with
      | refl => exact .inl rfl
      | @tail b c _ hbc ih' =>
        obtain ⟨f, hf, hbf, hcf⟩ := hbc
        rcases eq_or_ne f e with rfl | hfe
        · rcases Finset.mem_insert.1 hcf with h | h
          exacts [.inl h, .inr (Finset.mem_singleton.1 h ▸ .refl)]
        exact .inr ((ih'.resolve_left fun hba => hfe (honly f hf (hba ▸ hbf))).tail
          ⟨f, mem_erase.2 ⟨hfe, hf⟩, hbf, hcf⟩)
    have hsub : ∀ v ∈ TriangleSurface.vertices Z', v ∈ TriangleSurface.vertices Z ∧ v ≠ a := by
      intro v hv
      obtain ⟨f, hf, hvf⟩ := TriangleSurface.mem_vertices.1 hv
      obtain ⟨hfe, hf⟩ := mem_erase.1 hf
      exact ⟨TriangleSurface.mem_vertices.2 ⟨f, hf, hvf⟩, fun h => hfe (honly f hf (h ▸ hvf))⟩
    have hwf : Z'.filter (w ∈ ·) = (Z.filter (w ∈ ·)).erase e := filter_erase _ _ _
    have hwmem : e ∈ Z.filter (w ∈ ·) := mem_filter.2 ⟨he, hwe⟩
    obtain ⟨n, hn0, hle, hinj, hedge, hstep, hend⟩ := ih (Z := Z') (a := w)
      (fun f hf => h2 f (mem_of_mem_erase hf))
      (fun v => le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) (hdeg v))
      (by rw [hwf, card_erase_of_mem hwmem]; have := hdeg w; omega)
      (fun v hv => (hreach v (hlink v (hsub v hv).1)).resolve_left (hsub v hv).2) hk'
    have hcases : ∀ v ∈ insert a (TriangleSurface.vertices Z),
        v ≠ a → v ∈ insert w (TriangleSurface.vertices Z') := by
      intro v hv hva
      obtain ⟨f, hf, hvf⟩ :=
        TriangleSurface.mem_vertices.1 ((Finset.mem_insert.1 hv).resolve_left hva)
      rcases eq_or_ne f e with rfl | hfe
      · exact Finset.mem_insert.2
          (.inl (Finset.mem_singleton.1 ((Finset.mem_insert.1 hvf).resolve_left hva)))
      · exact Finset.mem_insert_of_mem
          (TriangleSurface.mem_vertices.2 ⟨f, mem_erase.2 ⟨hfe, hf⟩, hvf⟩)
    refine ⟨fun v => if v = a then 0 else n v + 1, if_pos rfl, fun v hv => ?_,
      fun u hu v hv huv => ?_, fun f hf => ?_, fun i hi => ?_, fun v hv hv1 => ?_⟩
    · simp only
      split_ifs with h
      · exact Nat.zero_le _
      · have := hle v (hcases v hv h)
        omega
    · simp only at huv
      split_ifs at huv with h₁ h₂
      · exact h₁.trans h₂.symm
      · exact hinj (hcases u hu h₁) (hcases v hv (by assumption)) (by omega)
    · rcases eq_or_ne f e with rfl | hfe
      · exact ⟨a, w, rfl, by simp [hwa, hn0]⟩
      · obtain ⟨x, y, rfl, hxy⟩ := hedge f (mem_erase.2 ⟨hfe, hf⟩)
        have hne : ∀ z ∈ ({x, y} : Finset α), z ≠ a := fun z hz h =>
          hfe (honly _ hf (h ▸ hz))
        exact ⟨x, y, rfl, by simp [hne x (by simp), hne y (by simp), hxy]⟩
    · rcases i with - | i
      · exact ⟨a, w, he, by simp, by simp [hwa, hn0]⟩
      · obtain ⟨x, y, hxyZ, hx, hy⟩ := hstep i (by omega)
        have hne : ∀ z ∈ ({x, y} : Finset α), z ≠ a := fun z hz h =>
          (mem_erase.1 hxyZ).1 (honly _ (mem_of_mem_erase hxyZ) (h ▸ hz))
        exact ⟨x, y, mem_of_mem_erase hxyZ, by simp [hne x (by simp), hx],
          by simp [hne y (by simp), hy]⟩
    · refine or_iff_not_imp_left.2 fun hva => ?_
      simp only [if_neg hva]
      rcases eq_or_ne v w with rfl | hvw
      · -- the path is one edge
        have hempty : Z'.card = 0 := by
          rw [Finset.card_eq_zero]
          refine eq_empty_of_forall_notMem fun f hf => ?_
          obtain ⟨x, hx⟩ := card_pos.1
            (by rw [h2 f (mem_of_mem_erase hf)]; norm_num : 0 < f.card)
          have hnone : ∀ g ∈ Z', v ∉ g := fun g hg hvg => (mem_erase.1 hg).1
            (Finset.card_le_one.1 hv1.le g (mem_filter.2 ⟨mem_of_mem_erase hg, hvg⟩) e hwmem)
          have hxv := hsub x (TriangleSurface.mem_vertices.2 ⟨f, hf, hx⟩)
          rcases ((hreach x (hlink x hxv.1)).resolve_left hxv.2).cases_head with
            rfl | ⟨u, ⟨g, hg, hvg, -⟩, -⟩
          exacts [hnone f hf hx, hnone g hg hvg]
        rw [hn0]
        omega
      · have hve : v ∉ e := fun h => by
          rcases Finset.mem_insert.1 h with h | h
          exacts [hva h, hvw (Finset.mem_singleton.1 h)]
        have hfil : Z'.filter (v ∈ ·) = Z.filter (v ∈ ·) := by
          rw [filter_erase]
          exact erase_eq_of_notMem fun h => hve (mem_filter.1 h).2
        have hv' := (Finset.mem_insert.1 (hcases v (Finset.mem_insert_of_mem hv) hva)).resolve_left
          hvw
        rcases hend v hv' (hfil ▸ hv1) with h | h
        exacts [absurd h hvw, by omega]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DecidableEq V] {Z : Finset (Finset V)} {a b : V}

/-- The edges of a path are carried onto the unit interval, affinely on each of them. -/
theorem exists_pathParam (h2 : ∀ e ∈ Z, e.card = 2) (hP : HasUniqueWeights Z)
    (hdeg : ∀ v, (Z.filter (v ∈ ·)).card ≤ 2) (hab : a ≠ b) (ha : (Z.filter (a ∈ ·)).card = 1)
    (hb : (Z.filter (b ∈ ·)).card = 1)
    (hlink : ∀ v ∈ TriangleSurface.vertices Z, Relation.ReflTransGen (EdgeLinked Z) a v) :
    ∃ φ : V → ℝ, HasPiecesOn Z.card φ (⋃ e ∈ Z, convexHull ℝ (e : Set V)) ∧
      ContinuousOn φ (⋃ e ∈ Z, convexHull ℝ (e : Set V)) ∧
      BijOn φ (⋃ e ∈ Z, convexHull ℝ (e : Set V)) (Icc 0 1) ∧ φ a = 0 ∧ φ b = 1 := by
  classical
  obtain ⟨n, hn0, hle, hinj, hedge, hstep, hend⟩ := exists_pathNumbering h2 hdeg ha.le hlink
  have hvert : ∀ v, (Z.filter (v ∈ ·)).card = 1 → v ∈ TriangleSurface.vertices Z := fun v hv => by
    obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < (Z.filter (v ∈ ·)).card)
    exact TriangleSurface.mem_vertices.2 ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2⟩
  have hl : (0 : ℝ) < Z.card := by
    obtain ⟨e, he, -⟩ := TriangleSurface.mem_vertices.1 (hvert a ha)
    exact_mod_cast card_pos.2 ⟨e, he⟩
  let val : V → ℝ := fun x => n x / Z.card
  let φ : V → ℝ := fun z =>
    if h : ∃ u : V → ℝ, ∃ e ∈ Z, IsWeight e u ∧ ∑ x ∈ e, u x • x = z then
      ∑ x ∈ TriangleSurface.vertices Z, h.choose x * val x
    else 0
  -- the value at a point of an edge
  have hφ : ∀ {e u}, e ∈ Z → IsWeight e u →
      φ (∑ x ∈ e, u x • x) = ∑ x ∈ e, u x * val x := by
    intro e u he hu
    have h : ∃ v : V → ℝ, ∃ f ∈ Z, IsWeight f v ∧ ∑ x ∈ f, v x • x = ∑ x ∈ e, u x • x :=
      ⟨u, e, he, hu, rfl⟩
    obtain ⟨f, hf, hv, hsum⟩ := h.choose_spec
    simp only [φ, dif_pos h]
    rw [hP hf he hv hu hsum]
    exact (sum_subset (fun x hx => TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩)
      fun x _ hx => by rw [hu.support x hx, zero_mul]).symm
  have hseg : ∀ x y : V, x ≠ y → ({x, y} : Finset V) ∈ Z → ∀ t ∈ Icc (0 : ℝ) 1,
      φ (AffineMap.lineMap x y t) = AffineMap.lineMap (val x) (val y) t := by
    intro x y hxy he t ht
    set u : V → ℝ := fun z => if z = x then 1 - t else if z = y then t else 0 with hudef
    have hu : IsWeight ({x, y} : Finset V) u := by
      refine ⟨fun z => ?_, fun z hz => ?_, ?_⟩
      · simp only [u]
        split_ifs <;> linarith [ht.1, ht.2]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp [u, hz.1, hz.2]
      · simp [sum_pair hxy, u, hxy.symm]
    have h := hφ he hu
    simp only [sum_pair hxy, hudef, if_true, if_neg hxy.symm] at h
    rw [AffineMap.lineMap_apply_module, h, AffineMap.lineMap_apply_module, smul_eq_mul,
      smul_eq_mul]
  have hsplit : ∀ e ∈ Z, ∃ x y, e = {x, y} ∧ x ≠ y ∧ n y = n x + 1 ∧ n y ≤ Z.card ∧
      x ∈ insert a (TriangleSurface.vertices Z) ∧ y ∈ insert a (TriangleSurface.vertices Z) ∧
      convexHull ℝ (e : Set V) = AffineMap.lineMap x y '' Icc (0 : ℝ) 1 := by
    intro e he
    obtain ⟨x, y, rfl, hxy⟩ := hedge e he
    have hx : x ∈ insert a (TriangleSurface.vertices Z) :=
      Finset.mem_insert_of_mem (TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩)
    have hy : y ∈ insert a (TriangleSurface.vertices Z) :=
      Finset.mem_insert_of_mem (TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩)
    refine ⟨x, y, rfl, fun h => ?_, hxy, hle y hy, hx, hy, ?_⟩
    · rw [h] at hxy
      omega
    · rw [coe_pair, convexHull_pair, segment_eq_image_lineMap]
  have haff : ∀ e ∈ Z, ∃ A : V →ᵃ[ℝ] ℝ, EqOn φ A (convexHull ℝ (e : Set V)) := by
    intro e he
    obtain ⟨x, y, rfl, hxy, -, -, -, -, hhull⟩ := hsplit e he
    obtain ⟨B, hB⟩ := exists_affine_leftInverse (convex_Icc (0 : ℝ) 1)
      (AffineMap.lineMap x y) fun s _ t _ h => AffineMap.lineMap_injective ℝ hxy h
    refine ⟨(AffineMap.lineMap (val x) (val y)).comp B, fun z hz => ?_⟩
    rw [hhull] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [hseg x y hxy he t ht, AffineMap.comp_apply, hB t ht]
  choose! A hA using haff
  refine ⟨φ, ⟨fun i => A (Z.equivFin.symm i), fun z hz => ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    exact ⟨Z.equivFin ⟨e, he⟩, by simp [hA e he hze]⟩
  · rw [show (⋃ e ∈ Z, convexHull ℝ (e : Set V)) = ⋃ e : Z, convexHull ℝ (e.1 : Set V) from
      (iUnion_subtype (fun e => e ∈ Z) fun e => convexHull ℝ (e.1 : Set V)).symm]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun e => (finite_toSet _).isClosed_convexHull ℝ)
      fun e => (A e.1).continuous_of_finiteDimensional.continuousOn.congr (hA e.1 e.2)
  · intro z hz
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    obtain ⟨x, y, rfl, hxy, hn, hy, -, -, hhull⟩ := hsplit e he
    rw [hhull] at hze
    obtain ⟨t, ht, rfl⟩ := hze
    rw [hseg x y hxy he t ht]
    have hval : ∀ v, n v ≤ Z.card → val v ∈ Icc (0 : ℝ) 1 := fun v hv =>
      ⟨div_nonneg (Nat.cast_nonneg _) hl.le, (div_le_one hl).2 (by exact_mod_cast hv)⟩
    exact (convex_Icc (0 : ℝ) 1).lineMap_mem (hval x (by omega)) (hval y hy) ht
  · intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨e₁, he₁, hze₁⟩ := mem_iUnion₂.1 hz₁
    obtain ⟨e₂, he₂, hze₂⟩ := mem_iUnion₂.1 hz₂
    obtain ⟨x₁, y₁, rfl, hne₁, hn₁, -, hx₁, hy₁, hhull₁⟩ := hsplit e₁ he₁
    obtain ⟨x₂, y₂, rfl, hne₂, hn₂, -, hx₂, hy₂, hhull₂⟩ := hsplit e₂ he₂
    rw [hhull₁] at hze₁
    rw [hhull₂] at hze₂
    obtain ⟨t₁, ht₁, rfl⟩ := hze₁
    obtain ⟨t₂, ht₂, rfl⟩ := hze₂
    rw [hseg _ _ hne₁ he₁ t₁ ht₁, hseg _ _ hne₂ he₂ t₂ ht₂] at heq
    simp only [val, hn₁, hn₂, AffineMap.lineMap_apply_module, smul_eq_mul] at heq
    have h : (n x₁ : ℝ) + t₁ = n x₂ + t₂ := by
      field_simp at heq
      push_cast at heq
      linarith
    rcases Nat.lt_trichotomy (n x₁) (n x₂) with hlt | hlt | hlt
    · have hle' : (n x₁ : ℝ) + 1 ≤ n x₂ := by exact_mod_cast hlt
      have h1 : t₁ = 1 := le_antisymm ht₁.2 (by linarith [ht₂.1])
      have h2' : t₂ = 0 := le_antisymm (by linarith [ht₁.2]) ht₂.1
      have hnn : n y₁ = n x₂ := by
        rw [hn₁]
        rw [h1, h2', add_zero] at h
        exact_mod_cast h
      rw [h1, h2', AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, hinj hy₁ hx₂ hnn]
    · obtain rfl := hinj hx₁ hx₂ hlt
      obtain rfl := hinj hy₁ hy₂ (hn₁.trans hn₂.symm)
      rw [show t₁ = t₂ by linarith]
    · have hle' : (n x₂ : ℝ) + 1 ≤ n x₁ := by exact_mod_cast hlt
      have h1 : t₂ = 1 := le_antisymm ht₂.2 (by linarith [ht₁.1])
      have h2' : t₁ = 0 := le_antisymm (by linarith [ht₂.2]) ht₁.1
      have hnn : n y₂ = n x₁ := by
        rw [hn₂]
        rw [h1, h2', add_zero] at h
        exact_mod_cast h.symm
      rw [h1, h2', AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, hinj hy₂ hx₁ hnn]
  · intro s hs
    -- the edge over a point of the interval
    obtain ⟨i, hi, h1, h2'⟩ : ∃ i < Z.card, (i : ℝ) ≤ Z.card * s ∧ Z.card * s ≤ i + 1 := by
      have hnn : (0 : ℝ) ≤ Z.card * s := mul_nonneg hl.le hs.1
      rcases lt_or_ge (Z.card * s) Z.card with h | h
      · exact ⟨⌊Z.card * s⌋₊, (Nat.floor_lt hnn).2 h, Nat.floor_le hnn,
          (Nat.lt_floor_add_one _).le⟩
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
          (by exact_mod_cast hl.ne' : Z.card ≠ 0)
        have h' : Z.card * s ≤ Z.card := mul_le_of_le_one_right hl.le hs.2
        have hc : (Z.card : ℝ) = m + 1 := by rw [hm]; push_cast; ring
        exact ⟨m, by omega, by linarith, by linarith⟩
    obtain ⟨x, y, he, hx, hy⟩ := hstep i hi
    have hne : x ≠ y := fun hxy => by rw [hxy] at hx; omega
    have ht : Z.card * s - i ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨AffineMap.lineMap x y (Z.card * s - i), mem_iUnion₂.2 ⟨{x, y}, he, ?_⟩, ?_⟩
    · rw [coe_pair, convexHull_pair, segment_eq_image_lineMap]
      exact mem_image_of_mem _ ht
    · rw [hseg x y hne he _ ht]
      simp only [val, hx, hy, AffineMap.lineMap_apply_module, smul_eq_mul]
      push_cast
      field_simp
      ring
  · obtain ⟨e, he, hae⟩ := TriangleSurface.mem_vertices.1 (hvert a ha)
    have h := hφ he (isWeight_single hae).1
    rw [(isWeight_single hae).2] at h
    simp [h, hae, val, hn0]
  · obtain ⟨e, he, hbe⟩ := TriangleSurface.mem_vertices.1 (hvert b hb)
    have h := hφ he (isWeight_single hbe).1
    rw [(isWeight_single hbe).2] at h
    have hnb : n b = Z.card := (hend b (hvert b hb) hb).resolve_left hab.symm
    simp [h, hbe, val, hnb, hl.ne']

/-- **The map between two arcs**: two paths of placed edges are carried onto each other, end to
end, with boundedly many pieces. -/
theorem exists_arcMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DecidableEq W] {Z' : Finset (Finset W)} {a' b' : W}
    (h2 : ∀ e ∈ Z, e.card = 2) (hP : HasUniqueWeights Z)
    (hdeg : ∀ v, (Z.filter (v ∈ ·)).card ≤ 2) (hab : a ≠ b) (ha : (Z.filter (a ∈ ·)).card = 1)
    (hb : (Z.filter (b ∈ ·)).card = 1)
    (hlink : ∀ v ∈ TriangleSurface.vertices Z, Relation.ReflTransGen (EdgeLinked Z) a v)
    (h2' : ∀ e ∈ Z', e.card = 2) (hP' : HasUniqueWeights Z')
    (hdeg' : ∀ v, (Z'.filter (v ∈ ·)).card ≤ 2) (hab' : a' ≠ b')
    (ha' : (Z'.filter (a' ∈ ·)).card = 1) (hb' : (Z'.filter (b' ∈ ·)).card = 1)
    (hlink' : ∀ v ∈ TriangleSurface.vertices Z', Relation.ReflTransGen (EdgeLinked Z') a' v) :
    ∃ g : V → W, HasPiecesOn (Z.card * (Z'.card * 3 ^ (Z'.card ^ 2))) g
        (⋃ e ∈ Z, convexHull ℝ (e : Set V)) ∧
      ContinuousOn g (⋃ e ∈ Z, convexHull ℝ (e : Set V)) ∧
      BijOn g (⋃ e ∈ Z, convexHull ℝ (e : Set V)) (⋃ e ∈ Z', convexHull ℝ (e : Set W)) ∧
      g a = a' ∧ g b = b' := by
  obtain ⟨φ, hφK, hφc, hφ, hφa, hφb⟩ := exists_pathParam h2 hP hdeg hab ha hb hlink
  obtain ⟨χ, hχK, hχc, hχ, hχa, hχb⟩ := exists_pathParam h2' hP' hdeg' hab' ha' hb' hlink'
  let P : Fin Z'.card → Set W := fun i => convexHull ℝ ((Z'.equivFin.symm i).1 : Set W)
  have hP'' : (⋃ i, P i) = ⋃ e ∈ Z', convexHull ℝ (e : Set W) :=
    (Z'.equivFin.symm.surjective.iUnion_comp fun e => convexHull ℝ (e.1 : Set W)).trans
      (iUnion_subtype (fun e => e ∈ Z') fun e => convexHull ℝ (e.1 : Set W))
  rw [← hP''] at hχK hχc hχ
  have hinv := HasPiecesOn.invFunOn (P := P) (fun i => convex_convexHull ℝ _) hχK
    (fun i => hχc.mono (subset_iUnion P i)) hχ.injOn
  rw [hχ.image_eq, Module.finrank_self, one_mul] at hinv
  have hcomp : IsCompact (⋃ i, P i) :=
    isCompact_iUnion fun i => (finite_toSet _).isCompact_convexHull ℝ
  have hcont : ContinuousOn (Function.invFunOn χ (⋃ i, P i)) (Icc 0 1) := by
    rw [← hχ.image_eq]
    exact continuousOn_image_of_comp hcomp hχc
      (continuousOn_id.congr hχ.injOn.leftInvOn_invFunOn)
  have hmem : ∀ {x : W}, (Z'.filter (x ∈ ·)).card = 1 → x ∈ ⋃ i, P i := fun {x} hx => by
    obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < (Z'.filter (x ∈ ·)).card)
    rw [hP'']
    exact mem_iUnion₂.2 ⟨e, (mem_filter.1 he).1,
      subset_convexHull ℝ _ (mem_filter.1 he).2⟩
  refine ⟨Function.invFunOn χ (⋃ i, P i) ∘ φ,
    (hinv.comp hφK hφ.mapsTo).mono (Nat.mul_comm _ _).le, hcont.comp hφc hφ.mapsTo,
    hP'' ▸ (hχ.symm hχ.invOn_invFunOn.symm).comp hφ, ?_, ?_⟩
  · rw [Function.comp_apply, hφa, ← hχa]
    exact hχ.injOn.leftInvOn_invFunOn (hmem ha')
  · rw [Function.comp_apply, hφb, ← hχb]
    exact hχ.injOn.leftInvOn_invFunOn (hmem hb')

end LowDimensionalTopology.Tower
