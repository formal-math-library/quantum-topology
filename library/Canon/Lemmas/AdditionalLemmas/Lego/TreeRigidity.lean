/-
The marking of a bracketing determines the bracketing and the parametrisation up to isotopy.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ParamIsotopy
import Canon.Lemmas.BordismPresentation.GenusZero.TreeMarking
import Canon.Lemmas.AdditionalLemmas.Lego.LowerArcs
import Canon.Lemmas.FurtherTheory.Markings.Blocks

/-!
# Rigidity of markings of bracketings

Markings of bracketings in two parametrisations which differ by words in half twists of neighbouring
holes and twists of the holes have the same class only if the bracketings are equal and the words
have the same framed braid: the seams lie below the real axis and join the lowest points of the
circles.

## Main results

* `AdditionalLemmas.Lego.framedBraid_eq_of_toClass_eq`
* `AdditionalLemmas.Lego.bracketing_eq_of_toClass_eq`
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set BordismPresentation.GenusZero Surface

noncomputable section

namespace AdditionalLemmas.Lego

variable {k s : ℕ} {t t' : Bracketing Unit} {x : ℕ × ℕ × ℕ}

/-! ### Blocks -/

/-- A bracketing is determined by the blocks of its nodes. -/
theorem eq_of_blocks (h : size t = size t') (hb : ∀ x ∈ (pieces s t).tail,
    ∃ y ∈ (pieces s t').tail, y.1 = x.1 ∧ y.2.1 + y.2.2 = x.2.1 + x.2.2) : t = t' := by
  induction t generalizing s t' with
  | leaf a =>
    cases t' with
    | leaf b => rfl
    | join l r =>
      have := one_le_size l
      have := one_le_size r
      rw [size_leaf, size_join] at h
      omega
  | join l r hl hr =>
    have h1 := one_le_size l
    have h2 := one_le_size r
    cases t' with
    | leaf b =>
      rw [size_leaf, size_join] at h
      omega
    | join l' r' =>
      have h1' := one_le_size l'
      have h2' := one_le_size r'
      rw [size_join, size_join] at h
      simp only [pieces, List.tail_cons, List.mem_append] at hb
      have hll : size l = size l' := by
        rcases lt_trichotomy (size l) (size l') with hlt | he | hlt
        · obtain h3 | ⟨x, hx, hx1, hx2⟩ := exists_root r (s + size l)
          · omega
          · obtain ⟨y, hy | hy, hy1, hy2⟩ := hb x (.inr hx)
            all_goals
              have := mem_pieces hy
              omega
        · exact he
        · obtain h3 | ⟨x, hx, hx1, hx2⟩ := exists_root l s
          · omega
          · obtain ⟨y, hy | hy, hy1, hy2⟩ := hb x (.inl hx)
            all_goals
              have := mem_pieces hy
              omega
      have hrr : size r = size r' := by omega
      refine congrArg₂ _ (hl (s := s) hll fun x hx => ?_) (hr (s := s + size l) hrr fun x hx => ?_)
      · have hx1 := mem_pieces (List.mem_of_mem_tail hx)
        have hx2 := mem_pieces_tail hx
        obtain ⟨y, hy | hy, hy1, hy2⟩ := hb x (.inl (List.mem_of_mem_tail hx))
        · rcases eq_root_or_mem_tail hy with h3 | h3
          · omega
          · exact ⟨y, h3, hy1, hy2⟩
        · have := mem_pieces hy
          omega
      · have hx1 := mem_pieces (List.mem_of_mem_tail hx)
        have hx2 := mem_pieces_tail hx
        obtain ⟨y, hy | hy, hy1, hy2⟩ := hb x (.inr (List.mem_of_mem_tail hx))
        · have := mem_pieces hy
          omega
        · rw [← hll] at hy
          rcases eq_root_or_mem_tail hy with h3 | h3
          · omega
          · exact ⟨y, h3, hy1, hy2⟩

/-! ### Seams -/

/-- The seams of a node lie below the real axis. -/
theorem im_neg_of_mem_nodeSeam (hp : 1 ≤ x.2.1) (hq : 1 ≤ x.2.2) {A : Set ℂ}
    (hA : A ∈ nodeSeams k x) {z : ℂ} (hz : z ∈ A) : z.im < 0 := by
  obtain ⟨B, hB, rfl⟩ := hA
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' : w.im < 0 := by
    have hc : Convex ℝ {z : ℂ | z.im < 0} := convex_halfSpace_im_lt 0
    have h1 : Planar.leftPoint ∈ {z : ℂ | z.im < 0} := by simp [Planar.leftPoint]
    have h2 : Planar.rightPoint ∈ {z : ℂ | z.im < 0} := by simp [Planar.rightPoint]
    have h3 : Planar.outerPoint ∈ {z : ℂ | z.im < 0} := by simp [Planar.outerPoint]
    rcases hB with rfl | rfl | rfl
    exacts [hc.segment_subset h1 h2 hw, hc.segment_subset h1 h3 hw, hc.segment_subset h2 h3 hw]
  have hμ := isNodeMap_base hp hq
  have h := hμ.im_pos (conj w) (by simpa using hw')
  rw [hμ.map_conj, Complex.conj_im] at h
  rw [nodeMap_apply, Complex.add_im, show (nodeCentre k x.1 (x.2.1 + x.2.2)).im = 0 from
    Complex.ofReal_im _]
  linarith

/-- The lowest point of the circle around the holes `s, …, s + m - 1`. -/
def lowPoint (k s m : ℕ) : ℂ :=
  nodeCentre k s m - nodeRadius m * Complex.I

/-- In the seams of a node the lowest point of its circle is joined to those of its two blocks. -/
theorem joinedIn_nodeSeams {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    JoinedIn (⋃₀ nodeSeams k (s, p, q)) (lowPoint k s (p + q)) (lowPoint k s p) ∧
      JoinedIn (⋃₀ nodeSeams k (s, p, q)) (lowPoint k s (p + q)) (lowPoint k (s + p) q) := by
  have key {a b : ℂ} (h : segment ℝ a b ∈ Planar.standardSeams) :
      JoinedIn (⋃₀ nodeSeams k (s, p, q)) (nodeMap k s p q b) (nodeMap k s p q a) := by
    have h1 := ((convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩).image
      (nodeMap k s p q).continuous
    exact (h1.joinedIn _ (mem_image_of_mem _ (right_mem_segment ℝ a b)) _
      (mem_image_of_mem _ (left_mem_segment ℝ a b))).mono
        (subset_sUnion_of_mem (mem_image_of_mem _ h))
  rw [lowPoint, lowPoint, lowPoint, ← nodeMap_leftPoint hp hq, ← nodeMap_rightPoint hp hq,
    ← nodeMap_outerPoint hp hq]
  exact ⟨key (by simp [Planar.standardSeams]), key (by simp [Planar.standardSeams])⟩

/-- In the seams of a bracketing the lowest point of its circle is joined to those of its holes. -/
theorem joinedIn_seams (k : ℕ) {j : ℕ} (hs : s ≤ j) (hj : j < s + size t) :
    JoinedIn (insert (lowPoint k s (size t)) (⋃ x ∈ {x | x ∈ pieces s t}, ⋃₀ nodeSeams k x))
      (lowPoint k s (size t)) (lowPoint k j 1) := by
  induction t generalizing s with
  | leaf a =>
    obtain rfl : j = s := by
      rw [size_leaf] at hj
      omega
    exact JoinedIn.refl (mem_insert _ _)
  | join l r hl hr =>
    obtain ⟨h1, h2⟩ := joinedIn_nodeSeams (k := k) (s := s) (one_le_size l) (one_le_size r)
    rw [← size_join] at h1 h2
    have hroot : ⋃₀ nodeSeams k (s, size l, size r) ⊆
        ⋃ x ∈ {x | x ∈ pieces s (l.join r)}, ⋃₀ nodeSeams k x :=
      subset_biUnion_of_mem (u := fun x => ⋃₀ nodeSeams k x) (by simp [pieces])
    have hsub {s' : ℕ} {u : Bracketing Unit} (h : ∀ x ∈ pieces s' u, x ∈ pieces s (l.join r))
        {p : ℂ} (hp : p ∈ ⋃₀ nodeSeams k (s, size l, size r)) :
        insert p (⋃ x ∈ {x | x ∈ pieces s' u}, ⋃₀ nodeSeams k x) ⊆
          insert (lowPoint k s (size (l.join r)))
            (⋃ x ∈ {x | x ∈ pieces s (l.join r)}, ⋃₀ nodeSeams k x) :=
      insert_subset (mem_insert_of_mem _ (hroot hp))
        ((biUnion_subset_biUnion_left fun x hx => h x hx).trans (subset_insert _ _))
    have hroot' := hroot.trans (subset_insert (lowPoint k s (size (l.join r))) _)
    rcases Nat.lt_or_ge j (s + size l) with h | h
    · exact (h1.mono hroot').trans ((hl hs h).mono
        (hsub (fun x hx => by simp [pieces, hx]) h1.target_mem))
    · exact (h2.mono hroot').trans ((hr h (by rw [size_join] at hj; omega)).mono
        (hsub (fun x hx => by simp [pieces, hx]) h2.target_mem))

/-- The seams of a bracketing lie below the real axis. -/
theorem treeSeam_subset_lowerHalf (ht : size t = k) {A : Set ℂ} (hA : A ∈ treeSeams t) :
    A ⊆ lowerHalf k := fun z hz => by
  refine ⟨ht ▸ treeSeam_subset hA hz, ?_⟩
  obtain ⟨x, hx, hA⟩ := mem_iUnion₂.1 hA
  exact (im_neg_of_mem_nodeSeam (mem_pieces hx).1 (mem_pieces hx).2.1 hA hz).le

/-- Seams join the lowest point of the outer circle to those of the holes. -/
theorem exists_seamPath (hk : 2 ≤ k) (ht : size t = k) {j : ℕ} (hj : j < k) :
    ∃ γ : Path (-nodeRadius k * Complex.I : ℂ) (holeCentre k j - 1 / 2 * Complex.I),
      ∀ s, ∃ A ∈ treeSeams t, γ s ∈ A := by
  have hJ := joinedIn_seams (t := t) k (Nat.zero_le j) (by omega : j < 0 + size t)
  rw [insert_eq_of_mem] at hJ
  swap
  · obtain ⟨l, r, rfl⟩ : ∃ l r, t = .join l r := by
      cases t with
      | leaf => rw [size_leaf] at ht; omega
      | join l r => exact ⟨l, r, rfl⟩
    exact mem_biUnion (x := (0, size l, size r)) (by simp [pieces])
      (size_join l r ▸ (joinedIn_nodeSeams (k := k) (one_le_size l) (one_le_size r)).1.source_mem)
  obtain ⟨γ, hγ⟩ := hJ
  have hO : -nodeRadius k * Complex.I = lowPoint k 0 (size t) := by
    rw [ht, lowPoint, nodeCentre_self, zero_sub, neg_mul]
  have hj' : holeCentre k j - 1 / 2 * Complex.I = lowPoint k j 1 := by
    rw [lowPoint, nodeRadius_one, holeCentre_eq_nodeCentre]
    norm_num
  refine ⟨γ.cast hO hj', fun s => ?_⟩
  obtain ⟨x, hx, A, hA, hz⟩ := by simpa only [mem_iUnion₂, mem_sUnion] using hγ s
  exact ⟨A, mem_iUnion₂.2 ⟨x, hx, ht ▸ hA⟩, hz⟩

/-! ### Rigidity -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {Φ Φ' : ℂ → S} {M M' : Marking X}

/-- If markings of bracketings in two parametrisations have one class, then the change of the
parametrisation keeps the arcs below the holes. -/
theorem exists_homotopic_of_toClass_eq (hΦ : IsParam X k Φ) (hΦ' : IsParam X k Φ') (hk : 2 ≤ k)
    (ht : size t = k) (ht' : size t' = k) (hM : IsTreeMarking X Φ t M)
    (hM' : IsTreeMarking X Φ' t' M') (e : M.toClass = M'.toClass) {h : C(modelDisc k, modelDisc k)}
    (hh : ∀ z, Φ' (h z) = Φ z) {a b : modelDisc k} (ha : (a : ℂ) = -nodeRadius k * Complex.I)
    {j : ℕ} (hj : j < k) (hb : (b : ℂ) = holeCentre k j - 1 / 2 * Complex.I) :
    ∃ (p : Path a b) (r : Path (h a) (h b)), (∀ s, (p s : ℂ).im ≤ 0) ∧ (∀ s, (r s : ℂ).im ≤ 0) ∧
      (p.map h.continuous).Homotopic r := by
  obtain ⟨g, hg, hi⟩ := Quotient.exact e
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hg
  obtain ⟨ε, hε⟩ := hΦ'.exists_homeomorph
  obtain ⟨γ, hγ⟩ := exists_seamPath hk ht hj
  have hγ' (s) : γ s ∈ lowerHalf k := by
    obtain ⟨A, hA, hz⟩ := hγ s
    exact treeSeam_subset_lowerHalf ht hA hz
  let p : Path a b := ⟨⟨fun s => ⟨γ s, (hγ' s).1⟩, by fun_prop⟩,
    Subtype.ext (γ.source.trans ha.symm), Subtype.ext (γ.target.trans hb.symm)⟩
  have hfix (u : unitInterval) {z : modelDisc k} (hz : (z : ℂ) ∉ modelRegion k) :
      ε.symm (F (u, Φ z)) = h z := by
    obtain ⟨m, hm, hmF⟩ := hF u
    rw [← hmF, hm _ ((hΦ.apply_mem_boundary_iff hk z.2).2 hz), ← hh, ← hε, ε.symm_apply_apply]
  have hc : Continuous fun s => Φ (p s) := by
    simp only [← hh, ← hε]
    fun_prop
  let B : C(unitInterval × unitInterval, modelDisc k) :=
    ⟨fun x => ε.symm (F (unitInterval.symm x.1, Φ (p x.2))), by
      have := hc.comp (continuous_snd (X := unitInterval))
      exact ε.symm.continuous.comp (F.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk this))⟩
  have ha' : (a : ℂ) ∉ modelRegion k := fun h => by
    refine (mem_modelRegion.1 h).1.ne ?_
    rw [ha, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (nodeRadius_pos (by omega))]
  have hb' : (b : ℂ) ∉ modelRegion k := fun h => by
    refine ((mem_modelRegion.1 h).2 j hj).ne' ?_
    rw [hb, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I]
    norm_num
  have hBa (u) : B (u, 0) = h a := by
    show ε.symm (F (_, Φ (p 0))) = _
    rw [p.source]
    exact hfix _ ha'
  have hBb (u) : B (u, 1) = h b := by
    show ε.symm (F (_, Φ (p 1))) = _
    rw [p.target]
    exact hfix _ hb'
  have hB0 (s) : B (0, s) = h (p s) := by
    show ε.symm (F (unitInterval.symm 0, Φ (p s))) = _
    rw [unitInterval.symm_zero, h1, Homeomorph.one_apply, ← hh, ← hε, ε.symm_apply_apply]
  refine ⟨p, ⟨⟨fun s => B (1, s), by fun_prop⟩, hBa 1, hBb 1⟩, fun s => (hγ' s).2, fun s => ?_,
    ⟨⟨⟨B, hB0, fun s => rfl⟩, fun u x hx => ?_⟩⟩⟩
  · obtain ⟨A, hA, hz⟩ := hγ s
    have h2 : g.1 '' (Φ '' A) ∈ M'.seams :=
      hi.2.2 ▸ mem_image_of_mem _ (hM.seams_eq ▸ mem_image_of_mem _ hA)
    rw [hM'.seams_eq] at h2
    obtain ⟨A', hA', he⟩ := h2
    obtain ⟨z, hz', hze⟩ := he.symm.subset (mem_image_of_mem g.1 (mem_image_of_mem Φ hz))
    have hz2 := treeSeam_subset_lowerHalf ht' hA' hz'
    have h3 : B (1, s) = ⟨z, hz2.1⟩ := by
      show ε.symm (F (unitInterval.symm 1, Φ (γ s))) = _
      rw [unitInterval.symm_one, h0, ε.symm_apply_eq, hε]
      exact hze.symm
    show (B (1, s) : ℂ).im ≤ 0
    rw [h3]
    exact hz2.2
  · rcases hx with rfl | rfl
    · exact (hBa u).trans (p.map h.continuous).source.symm
    · exact (hBb u).trans (p.map h.continuous).target.symm

/-- Words are homeomorphisms of the model. -/
theorem isModelHomeo_wordHomeo (hk : 2 ≤ k) (w : FreeGroup (Fin (k - 1) ⊕ Fin k)) :
    IsModelHomeo k (wordHomeo k w) := by
  refine isModelHomeo_of_mem_closure hk ?_
  induction w using FreeGroup.induction_on with
  | C1 => exact map_one (wordHomeo k) ▸ one_mem _
  | of s =>
    refine Subgroup.subset_closure ?_
    show FreeGroup.lift _ (FreeGroup.of s) ∈ _
    rw [FreeGroup.lift_apply_of]
    rcases s with i | j
    · exact .inl ⟨i, by omega, rfl⟩
    · exact .inr ⟨j, j.2, rfl⟩
  | inv_of s h => exact map_inv (wordHomeo k) _ ▸ inv_mem h
  | mul v w hv hw => exact map_mul (wordHomeo k) v w ▸ mul_mem hv hw

/-- **The class of the marking of a bracketing determines the framed braid.** -/
theorem framedBraid_eq_of_toClass_eq (hΦ : IsParam X k Φ) (hk : 2 ≤ k)
    {v w : FreeGroup (Fin (k - 1) ⊕ Fin k)} (ht : size t = k) (ht' : size t' = k)
    (hM : IsTreeMarking X (Φ ∘ wordHomeo k v) t M) (hM' : IsTreeMarking X (Φ ∘ wordHomeo k w) t' M')
    (e : M.toClass = M'.toClass) : framedBraid k v = framedBraid k w := by
  have hv := isModelHomeo_wordHomeo hk v
  have hw := isModelHomeo_wordHomeo hk w
  have hg := hw.inv.mul hv
  have h : KeepsLower k ((wordHomeo k w)⁻¹ * wordHomeo k v) := fun j => by
    let h : C(modelDisc k, modelDisc k) :=
      ⟨fun z => ⟨((wordHomeo k w)⁻¹ * wordHomeo k v) z, (hg.mem_modelDisc_iff z).2 z.2⟩, by fun_prop⟩
    obtain ⟨p, r, hp, hr, H⟩ := exists_homotopic_of_toClass_eq (hΦ.comp_modelHomeo hv)
      (hΦ.comp_modelHomeo hw) hk ht ht' hM hM' e (h := h)
      (fun z => congrArg Φ ((wordHomeo k w).apply_symm_apply _))
      (a := ⟨_, (outer_mem_lowerHalf hk).1⟩) rfl j.2 (b := ⟨_, (hole_mem_lowerHalf hk j.2).1⟩) rfl
    exact ⟨⟨fun s => p s, by fun_prop⟩, _, _, _, r, congrArg Subtype.val p.source,
      congrArg Subtype.val p.target, fun s => ⟨(p s).2, hp s⟩, fun s => rfl, hr, H⟩
  rw [← map_inv, ← map_mul] at h
  have h1 := framedBraid_eq_one_of_keepsLower hk h
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1.symm

/-- **The class of the marking of a bracketing determines the bracketing.** -/
theorem bracketing_eq_of_toClass_eq [FiniteDimensional ℝ E] (hΦ : IsParam X k Φ) (hk : 2 ≤ k)
    {v w : FreeGroup (Fin (k - 1) ⊕ Fin k)} (ht : size t = k) (ht' : size t' = k)
    (hM : IsTreeMarking X (Φ ∘ wordHomeo k v) t M) (hM' : IsTreeMarking X (Φ ∘ wordHomeo k w) t' M')
    (e : M.toClass = M'.toClass) : t = t' := by
  have hw := isModelHomeo_wordHomeo hk w
  obtain ⟨N, hN, -⟩ := exists_isTreeMarking (hΦ.comp_modelHomeo hw) ht hk
  have h1 : M.toClass = N.toClass := toClass_eq_of_modelIsotopic hΦ hw
    ((modelIsotopic_wordHomeo_iff hk).2 (framedBraid_eq_of_toClass_eq hΦ hk ht ht' hM hM' e))
    ht hM hN
  refine eq_of_blocks (s := 0) (ht.trans ht'.symm) fun x hx => ?_
  obtain ⟨y, hy, he⟩ := List.mem_map.1 (FurtherTheory.Markings.blocks_mem_of_toClass_eq
    (hΦ.comp_modelHomeo hw) hk ht ht' hN hM' (h1.symm.trans e) hx)
  exact ⟨y, hy, Prod.ext_iff.1 he⟩

end AdditionalLemmas.Lego
