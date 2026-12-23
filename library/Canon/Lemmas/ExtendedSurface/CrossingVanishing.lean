import Canon.Topology.ThreeManifold.Lagrangian.IntersectionLaw

/-!
# Vanishing crossing numbers of cycles

On a triangulated surface the crossing number of an edge cycle with a dual cycle vanishes as soon
as the crossing sign is, for each edge and dual edge, a coboundary in the edge plus one in the dual
edge, or as soon as the flux of the dual cycle through the edges is the coboundary of a function of
the vertices. A surface with all these numbers zero has the zero form as its intersection form.

## Main results

* `PLIntersection.sum_edge_coboundary`, `PLIntersection.sum_dual_coboundary`: coboundaries vanish
  on cycles.
* `PLIntersection.crossing_eq_zero_of_coboundary`: tables of coboundaries force zero crossing.
* `PLIntersection.crossing_eq_zero_of_flux`: a potential for the flux forces zero crossing.
* `PLIntersection.crossing_eq_zero_of_table`: the same test on explicit integer tables, for a
  triangulation given by labelled triangles; it can be checked by computation.
* `PLIntersection.isPLIntersectionForm_zero_iff`: the zero form is the intersection form exactly
  when all crossing numbers of cycles vanish.
-/

open Geometry Geometry.SimplicialComplex

noncomputable section

namespace PLIntersection

variable {X : Type} [TopologicalSpace X] (P : PLManifold 2 X)

/-- A linear functional on points, evaluated on the boundary of a chain of paths. -/
private theorem sum_bd (g : X → ℝ) (z : Pth X →₀ ℝ) :
    Finsupp.linearCombination ℝ g (bd ℝ X z) = z.sum fun γ r => r * (g γ.2.1 - g γ.1) := by
  rw [bd, Finsupp.linearCombination_apply ℝ z, map_finsuppSum]
  simp

private theorem segPth_fst (s : Finset (EuclideanSpace ℝ (Fin P.N))) (hs : s ∈ P.complex.faces)
    (x y : EuclideanSpace ℝ (Fin P.N)) (hx : x ∈ convexHull ℝ (s : Set _))
    (hy : y ∈ convexHull ℝ (s : Set _)) :
    (P.homeo.symm (segPth P s hs x y hx hy).1 : EuclideanSpace ℝ (Fin P.N)) = x := by
  rw [← (segPth P s hs x y hx hy).2.2.source]
  refine (congrArg Subtype.val (P.homeo.symm_apply_apply _)).trans ?_
  exact AffineMap.lineMap_apply_zero x y

private theorem segPth_snd (s : Finset (EuclideanSpace ℝ (Fin P.N))) (hs : s ∈ P.complex.faces)
    (x y : EuclideanSpace ℝ (Fin P.N)) (hx : x ∈ convexHull ℝ (s : Set _))
    (hy : y ∈ convexHull ℝ (s : Set _)) :
    (P.homeo.symm (segPth P s hs x y hx hy).2.1 : EuclideanSpace ℝ (Fin P.N)) = y := by
  rw [← (segPth P s hs x y hx hy).2.2.target]
  refine (congrArg Subtype.val (P.homeo.symm_apply_apply _)).trans ?_
  exact AffineMap.lineMap_apply_one x y

/-- The coboundary of a function of the vertices vanishes on every edge cycle. -/
theorem sum_edge_coboundary {c : Edge P →₀ ℝ} (hc : edgeSing P c ∈ Zc ℝ X)
    (φ : EuclideanSpace ℝ (Fin P.N) → ℝ) :
    (c.sum fun e r => r * (φ e.1.2 - φ e.1.1)) = 0 := by
  have h : Finsupp.linearCombination ℝ
      (fun y => φ (P.homeo.symm y : EuclideanSpace ℝ (Fin P.N))) (bd ℝ X (edgeSing P c)) = 0 := by
    rw [LinearMap.mem_ker.1 hc, map_zero]
  rw [sum_bd, edgeSing, Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _)] at h
  refine Eq.trans (Finsupp.sum_congr fun e _ => ?_) h
  rw [edgePth, segPth_snd, segPth_fst]

/-- Distinct triangles have distinct barycentres. -/
theorem bary_injOn {t t' : Finset (EuclideanSpace ℝ (Fin P.N))} (ht : t ∈ P.complex.faces)
    (ht' : t' ∈ P.complex.faces) (hc : t.card = 3) (hc' : t'.card = 3)
    (h : bary P t = bary P t') : t = t' := by
  classical
  have hsum : bary P t = ∑ y ∈ t, (3 : ℝ)⁻¹ • y := by
    rw [bary, Finset.centerMass, Finset.sum_const, hc, nsmul_eq_mul, mul_one]
    simp only [one_smul, id, Nat.cast_ofNat]
    exact Finset.smul_sum
  by_contra hne
  have hsub : ¬ t ⊆ t' := fun hs => hne (Finset.eq_of_subset_of_card_le hs (by rw [hc, hc']))
  obtain ⟨x, hxt, hxt'⟩ := Finset.not_subset.1 hsub
  have hb : bary P t ∈ convexHull ℝ ((t ∩ t' : Finset _) : Set _) := by
    rw [Finset.coe_inter]
    exact P.complex.inter_subset_convexHull ht ht'
      ⟨bary_mem P subset_rfl (P.complex.nonempty_of_mem_faces ht),
        h ▸ bary_mem P subset_rfl (P.complex.nonempty_of_mem_faces ht')⟩
  obtain ⟨w, -, hw1, hwx⟩ := Finset.mem_convexHull'.1 hb
  have key := (P.complex.indep ht).eq_of_sum_eq_sum_subtype (w₁ := fun _ => (3 : ℝ)⁻¹)
    (w₂ := fun y => if y ∈ t' then w y else 0) ?_ ?_ x hxt
  · rw [if_neg hxt'] at key
    norm_num at key
  · rw [Finset.sum_const, hc, Finset.sum_ite_mem, hw1]
    norm_num
  · rw [← hsum]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, hwx]

/-- The coboundary of a function of the triangles vanishes on every dual cycle. -/
theorem sum_dual_coboundary {d : DualEdge P →₀ ℝ} (hd : dualSing P d ∈ Zc ℝ X)
    (V : Finset (EuclideanSpace ℝ (Fin P.N)) → ℝ) :
    (d.sum fun f r => r * (V f.1.2 - V f.1.1)) = 0 := by
  classical
  let g : EuclideanSpace ℝ (Fin P.N) → ℝ := fun y =>
    if h : ∃ t, t ∈ P.complex.faces ∧ t.card = 3 ∧ bary P t = y then V h.choose else 0
  have hg : ∀ t ∈ P.complex.faces, t.card = 3 → g (bary P t) = V t := fun t ht hc => by
    have hex : ∃ u, u ∈ P.complex.faces ∧ u.card = 3 ∧ bary P u = bary P t := ⟨t, ht, hc, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos hex]
    exact congrArg V (bary_injOn P hex.choose_spec.1 ht hex.choose_spec.2.1 hc
      hex.choose_spec.2.2)
  have h : Finsupp.linearCombination ℝ
      (fun y => g (P.homeo.symm y : EuclideanSpace ℝ (Fin P.N))) (bd ℝ X (dualSing P d)) = 0 := by
    rw [LinearMap.mem_ker.1 hd, map_zero]
  rw [dualSing, map_finsuppSum, map_finsuppSum] at h
  refine Eq.trans (Finsupp.sum_congr fun f _ => ?_) h
  rw [map_smul, map_smul, smul_eq_mul, dualChain, map_add, map_add, sum_bd, sum_bd,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [segPth_fst, segPth_snd, hg _ f.2.2.1 f.2.2.2.2.1, hg _ f.2.1 f.2.2.2.1]
  ring

variable (o : P.complex.Orientation 2)

/-- If each crossing sign is a coboundary in the edge plus one in the dual edge, the crossing
number of any two cycles vanishes. -/
theorem crossing_eq_zero_of_coboundary {c : Edge P →₀ ℝ} {d : DualEdge P →₀ ℝ}
    (hc : edgeSing P c ∈ Zc ℝ X) (hd : dualSing P d ∈ Zc ℝ X)
    (U : DualEdge P → EuclideanSpace ℝ (Fin P.N) → ℝ)
    (V : Edge P → Finset (EuclideanSpace ℝ (Fin P.N)) → ℝ)
    (h : ∀ e f, crossSign P o e f =
      (U f e.1.2 - U f e.1.1) + (V e f.1.2 - V e f.1.1)) :
    crossing P o c d = 0 := by
  have h1 : (c.sum fun e r => d.sum fun f s => r * s * (U f e.1.2 - U f e.1.1)) = 0 := by
    simp only [Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ => ?_
    calc _ = d f * ∑ e ∈ c.support, c e * (U f e.1.2 - U f e.1.1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ = 0 := mul_eq_zero_of_right _ (sum_edge_coboundary P hc (U f))
  have h2 : (c.sum fun e r => d.sum fun f s => r * s * (V e f.1.2 - V e f.1.1)) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    calc _ = c e * d.sum fun f s => s * (V e f.1.2 - V e f.1.1) := by
          simp only [Finsupp.sum]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by ring
      _ = 0 := mul_eq_zero_of_right _ (sum_dual_coboundary P hd (V e))
  simp only [crossing, h, mul_add, Finsupp.sum_add, h1, h2, add_zero]

/-- If the flux of a dual cycle through the edges is the coboundary of a function of the vertices,
it crosses every edge cycle zero times. -/
theorem crossing_eq_zero_of_flux {c : Edge P →₀ ℝ} (hc : edgeSing P c ∈ Zc ℝ X)
    {d : DualEdge P →₀ ℝ} (φ : EuclideanSpace ℝ (Fin P.N) → ℝ)
    (h : ∀ e, (d.sum fun f s => s * crossSign P o e f) = φ e.1.2 - φ e.1.1) :
    crossing P o c d = 0 := by
  refine Eq.trans (Finsupp.sum_congr fun e _ => ?_) (sum_edge_coboundary P hc φ)
  rw [← h e, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun f _ => by ring

section Table

/-- The value of a sparse integral table at three indices. -/
def look (l : List (ℕ × ℕ × ℕ × ℤ)) (a b c : ℕ) : ℤ :=
  (l.map fun x => if x.1 = a ∧ x.2.1 = b ∧ x.2.2.1 = c then x.2.2.2 else 0).sum

variable {n : ℕ}

/-- The crossing sign of the edge from `u` to `w` with the dual edge from `t` to `t'`, computed on
labels from a sign `σ` of the ordered triangles. -/
def labelSign (σ : Fin n → Fin n → Fin n → ℤ) (u w : Fin n) (t t' : Finset (Fin n)) : ℤ :=
  if t ∩ t' = {u, w} then ∑ a ∈ t' \ {u, w}, σ u w a else 0

/-- The tables express every crossing sign as a coboundary in the edge plus one in the dual
edge. -/
def IsCrossingTable (T : List (Finset (Fin n))) (σ : Fin n → Fin n → Fin n → ℤ)
    (U V : List (ℕ × ℕ × ℕ × ℤ)) : Prop :=
  (∀ i j : Fin T.length, T.get i = T.get j → i = j) ∧
  ∀ i : Fin T.length, ∀ j : Fin T.length, (T.get i ∩ T.get j).card = 2 →
    ∀ u w : Fin n, u ≠ w → (∃ k : Fin T.length, u ∈ T.get k ∧ w ∈ T.get k) →
      labelSign σ u w (T.get i) (T.get j) =
        look U i j w - look U i j u + (look V u w j - look V u w i)

instance (T : List (Finset (Fin n))) (σ : Fin n → Fin n → Fin n → ℤ)
    (U V : List (ℕ × ℕ × ℕ × ℤ)) : Decidable (IsCrossingTable T σ U V) := by
  unfold IsCrossingTable; infer_instance

/-- The sign of an ordered triangle in a list of positively listed triangles: `1` if it is a
rotation of one of them, `-1` otherwise. -/
def listSign (T : List (Fin 3 → Fin n)) (u w a : Fin n) : ℤ :=
  if ∃ i : Fin T.length, ∃ k : Fin 3,
    (T.get i) k = u ∧ (T.get i) (k + 1) = w ∧ (T.get i) (k + 2) = a then 1 else -1

variable {T : List (Finset (Fin n))} {σ : Fin n → Fin n → Fin n → ℤ}
  (vtx : Fin n ↪ EuclideanSpace ℝ (Fin P.N))

open scoped Classical in
/-- Tables as in `IsCrossingTable` force all crossing numbers of cycles to vanish. -/
theorem crossing_eq_zero_of_table (hT : ∀ t ∈ T, t.card ≤ 3)
    (hfaces : ∀ s ∈ P.complex.faces, ∃ t ∈ T, s ⊆ t.map vtx)
    (hσ : ∀ t ∈ T, ∀ u w a, u ≠ w → u ∈ t → w ∈ t → a ∈ t \ {u, w} →
      o.toFun ![vtx u, vtx w, vtx a] = σ u w a)
    {U V : List (ℕ × ℕ × ℕ × ℤ)} (h : IsCrossingTable T σ U V) {c : Edge P →₀ ℝ}
    (hc : edgeSing P c ∈ Zc ℝ X) {d : DualEdge P →₀ ℝ} (hd : dualSing P d ∈ Zc ℝ X) :
    crossing P o c d = 0 := by
  have htri : ∀ s ∈ P.complex.faces, s.card = 3 → ∃ i : Fin T.length, s = (T.get i).map vtx := by
    intro s hs hc3
    obtain ⟨t, ht, hst⟩ := hfaces s hs
    obtain ⟨i, rfl⟩ := List.get_of_mem ht
    refine ⟨i, Finset.eq_of_subset_of_card_le hst ?_⟩
    rw [Finset.card_map, hc3]
    exact hT _ ht
  have hedge : ∀ e : Edge P, ∃ u w : Fin n, u ≠ w ∧ e.1.1 = vtx u ∧ e.1.2 = vtx w ∧
      ∃ k : Fin T.length, u ∈ T.get k ∧ w ∈ T.get k := by
    intro e
    obtain ⟨s, hs, -, h1, h2, hne⟩ := e.2
    obtain ⟨t, ht, hst⟩ := hfaces s hs
    obtain ⟨k, rfl⟩ := List.get_of_mem ht
    obtain ⟨u, hu, hu'⟩ := Finset.mem_map.1 (hst h1)
    obtain ⟨w, hw, hw'⟩ := Finset.mem_map.1 (hst h2)
    exact ⟨u, w, fun e' => hne (by rw [← hu', ← hw', e']), hu'.symm, hw'.symm, k, hu, hw⟩
  choose eu ew hne he1 he2 hk using hedge
  choose di hdi using fun f : DualEdge P => htri _ f.2.1 f.2.2.2.1
  choose dj hdj using fun f : DualEdge P => htri _ f.2.2.1 f.2.2.2.2.1
  let Uf : DualEdge P → EuclideanSpace ℝ (Fin P.N) → ℝ := fun f x =>
    ∑ v : Fin n, if x = vtx v then (look U (di f) (dj f) v : ℝ) else 0
  let Vf : Edge P → Finset (EuclideanSpace ℝ (Fin P.N)) → ℝ := fun e s =>
    if hs : ∃ i : Fin T.length, s = (T.get i).map vtx then
      (look V (eu e) (ew e) hs.choose : ℝ) else 0
  have hU : ∀ f v, Uf f (vtx v) = look U (di f) (dj f) v := fun f v => by
    show (∑ v' : Fin n, _) = _
    rw [Finset.sum_eq_single v (fun b _ hb => if_neg fun h' => hb (vtx.injective h').symm)
      (fun h' => absurd (Finset.mem_univ v) h'), if_pos rfl]
  have hV : ∀ e (i : Fin T.length),
      Vf e ((T.get i).map vtx) = look V (eu e) (ew e) i := fun e i => by
    have hs : ∃ k : Fin T.length, (T.get i).map vtx = (T.get k).map vtx := ⟨i, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos hs, h.1 _ _ (Finset.map_inj.1 hs.choose_spec).symm]
  refine crossing_eq_zero_of_coboundary P o hc hd Uf Vf fun e f => ?_
  have hcard : (T.get (di f) ∩ T.get (dj f)).card = 2 := by
    have h2 := f.2.2.2.2.2
    rw [hdi f, hdj f, ← Finset.map_inter, Finset.card_map] at h2
    exact h2
  have hp : ({vtx (eu e), vtx (ew e)} : Finset (EuclideanSpace ℝ (Fin P.N))) =
      ({eu e, ew e} : Finset (Fin n)).map vtx := by
    rw [Finset.map_insert, Finset.map_singleton]
  have hsign : crossSign P o e f = labelSign σ (eu e) (ew e) (T.get (di f)) (T.get (dj f)) := by
    rw [crossSign, he1 e, he2 e, hdi f, hdj f, hp, ← Finset.map_inter, labelSign]
    by_cases hi : T.get (di f) ∩ T.get (dj f) = {eu e, ew e}
    · rw [if_pos (by rw [hi]), if_pos hi, ← Finset.map_sdiff, Finset.sum_map, Int.cast_sum]
      have hs : ({eu e, ew e} : Finset (Fin n)) ⊆ T.get (dj f) := hi ▸ Finset.inter_subset_right
      exact Finset.sum_congr rfl fun a ha => by
        rw [hσ _ (List.get_mem _ _) _ _ a (hne e) (hs (by simp)) (hs (by simp)) ha]
    · rw [if_neg (fun h' => hi (Finset.map_inj.1 h')), if_neg hi, Int.cast_zero]
  rw [hsign, h.2 (di f) (dj f) hcard (eu e) (ew e) (hne e) (hk e), he1 e, he2 e, hdi f, hdj f,
    hV e (dj f), hV e (di f), hU f (ew e), hU f (eu e)]
  push_cast
  rfl

open scoped Classical in
/-- With every listed triangle positive, `listSign` is the orientation on their rotations and
reversals. -/
theorem orientation_eq_listSign {T : List (Fin 3 → Fin n)}
    (ho : ∀ t ∈ T, o.toFun (vtx ∘ t) = 1) {t : Fin 3 → Fin n} (ht : t ∈ T) {u w a : Fin n}
    (huw : u ≠ w) (hu : u ∈ Finset.univ.image t) (hw : w ∈ Finset.univ.image t)
    (ha : a ∈ Finset.univ.image t \ {u, w}) :
    o.toFun ![vtx u, vtx w, vtx a] = listSign T u w a := by
  have hrot : ∀ (s : Fin 3 → Fin n), s ∈ T → ∀ k : Fin 3,
      o.toFun ![vtx (s k), vtx (s (k + 1)), vtx (s (k + 2))] = 1 := by
    intro s hs k
    have e : (![vtx (s k), vtx (s (k + 1)), vtx (s (k + 2))] : Fin (2 + 1) → _) =
        (vtx ∘ s) ∘ Equiv.addRight k := by
      funext i; fin_cases i <;> fin_cases k <;> rfl
    rw [e, o.toFun_comp_perm, ho s hs]
    fin_cases k <;> decide
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨ha, hne⟩ := Finset.mem_sdiff.1 ha
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  have hij : i ≠ j := fun e => huw (by rw [e])
  have hki : k ≠ i := fun e => hne.1 (by rw [e])
  have hkj : k ≠ j := fun e => hne.2 (by rw [e])
  have hperm : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j →
      (j = i + 1 ∧ k = i + 2) ∨ (i = j + 1 ∧ k = j + 2) := by decide
  have hcase := hperm i j k hij hki hkj
  rw [listSign]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨l, hl⟩ := List.get_of_mem ht
    rw [hrot t ht i, if_pos ⟨l, i, by rw [hl], by rw [hl], by rw [hl]⟩]
  · have e : (![vtx (t (j + 1)), vtx (t j), vtx (t (j + 2))] : Fin (2 + 1) → _) =
        ![vtx (t j), vtx (t (j + 1)), vtx (t (j + 2))] ∘ Equiv.swap 0 1 := by
      funext i; fin_cases i <;> rfl
    have hval : o.toFun ![vtx (t (j + 1)), vtx (t j), vtx (t (j + 2))] = -1 := by
      rw [e, o.toFun_comp_perm, hrot t ht j, Equiv.Perm.sign_swap (by decide)]
      rfl
    rw [hval, if_neg]
    rintro ⟨l, k, h0, h1, h2⟩
    have := hrot _ (List.get_mem T l) k
    rw [h0, h1, h2, hval] at this
    norm_num at this

end Table

/-- The zero form is the intersection form exactly when every edge cycle crosses every dual cycle
zero times. -/
theorem isPLIntersectionForm_zero_iff :
    IsPLIntersectionForm P o 0 ↔ ∀ c : Edge P →₀ ℝ, edgeSing P c ∈ Zc ℝ X →
      ∀ d : DualEdge P →₀ ℝ, dualSing P d ∈ Zc ℝ X → crossing P o c d = 0 :=
  ⟨fun h c hc d hd => (h c hc d hd).symm, fun h c hc d hd => (h c hc d hd).symm⟩

/-- A triangulation without dual edges has the zero form as intersection form. -/
theorem isPLIntersectionForm_zero [IsEmpty (DualEdge P)] : IsPLIntersectionForm P o 0 :=
  (isPLIntersectionForm_zero_iff P o).2 fun c _ d _ => by
    rw [Subsingleton.elim d 0]
    simp [crossing]

end PLIntersection
