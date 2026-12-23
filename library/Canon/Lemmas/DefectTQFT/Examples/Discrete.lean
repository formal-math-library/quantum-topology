import Canon.Lemmas.DefectTQFT.Bord.Retriangulation

/-!
# Stratified complexes without edges

An isomorphism of two complexes that consist of points is a bijection of the points that keeps
labels and signs.

* `DefectTQFT.StratifiedComplex.IsDiscrete`: every simplex is a point.
* `DefectTQFT.StratifiedComplex.equivalent_of_discrete`: the isomorphism.
* `DefectTQFT.StratifiedComplex.equivalent_pair`: two pairs of opposite points are isomorphic.
-/

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- Every simplex is a point. -/
def IsDiscrete (P : StratifiedComplex L c) : Prop :=
  ∀ s ∈ P.faces, s.card = 1

/-- A point of a complex without edges has all its weight at one vertex. -/
theorem IsDiscrete.exists_eq_single (h : IsDiscrete P) (x : P.Space) :
    ∃ v ∈ P.vertices, P.support x.1 = {v} ∧ x.1 = Pi.single v 1 := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (h _ x.2.2.2.1)
  have hmem : v ∈ P.vertices := by
    have := x.2.2.2.1
    rwa [hv] at this
  refine ⟨v, hmem, hv, funext fun w => ?_⟩
  rcases eq_or_ne w v with rfl | hw
  · have := sum_eq_one P x (s := {w}) (Finset.singleton_subset_iff.2
      (P.finite_vertices.mem_toFinset.2 hmem)) hv.subset
    simpa using this
  · rw [eq_zero_of_support_subset x hv.subset (by simpa using hw), Pi.single_eq_of_ne hw]

/-- The value at a point of a linear map of a complex without edges. -/
theorem IsDiscrete.evalAt_eq (h : IsDiscrete P) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : ℕ → V) (x : P.Space) {v : ℕ} (hv : P.support x.1 = {v}) :
    evalAt P g x = g v := by
  obtain ⟨w, hw, hsupp, hx⟩ := h.exists_eq_single x
  obtain rfl : w = v := Finset.singleton_injective (hsupp.symm.trans hv)
  rw [evalAt_eq_sum P g x (s := {w}) (Finset.singleton_subset_iff.2
    (P.finite_vertices.mem_toFinset.2 hw)) hsupp.subset]
  simp [hx]

/-- A vertex is a point of the realisation. -/
theorem exists_point {v : ℕ} (hv : v ∈ P.vertices) (h : IsDiscrete P) :
    ∃ x : P.Space, P.support x.1 = {v} := by
  have hx : Pi.single v (1 : ℝ) ∈ P.points := mem_points_of_mem_faces (s := {v}) hv
    (fun w => by rcases eq_or_ne w v with rfl | hw <;> simp [*])
    (fun w hw => Pi.single_eq_of_ne (by simpa using hw) _) (by simp)
  refine ⟨⟨_, hx⟩, ?_⟩
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (h _ hx.2.2.1)
  have : v ∈ P.support (Pi.single v (1 : ℝ)) :=
    Finset.mem_filter.2 ⟨P.finite_vertices.mem_toFinset.2 hv, by simp⟩
  rw [hw, Finset.mem_singleton] at this
  exact this ▸ hw

/-- Complexes of points related by a bijection of the points that keeps labels and signs are
isomorphic. -/
theorem equivalent_of_discrete (hP : IsDiscrete P) (hQ : IsDiscrete Q) (f : ℕ → ℕ)
    (hf : Set.BijOn f P.vertices Q.vertices)
    (hlab : ∀ v ∈ P.vertices, Q.label {f v} = P.label {v})
    (hor : ∀ v ∈ P.vertices, P.IsTop {v} → Q.orient {f v} = P.orient {v}) : Equivalent P Q := by
  classical
  let g : ℕ → ℕ → ℝ := fun v => Pi.single (f v) 1
  let g' : ℕ → ℕ → ℝ := fun w => Pi.single w 1
  have hgg : ∀ a b, g' a = g' b → a = b := fun a b h => by
    by_contra hne
    have := congrFun h a
    simp [g', Pi.single_eq_of_ne hne] at this
  have hg : Function.Injective (evalAt P g) := fun x y hxy => by
    obtain ⟨v, hv, hsv, hx⟩ := hP.exists_eq_single x
    obtain ⟨w, hw, hsw, hy⟩ := hP.exists_eq_single y
    rw [hP.evalAt_eq g x hsv, hP.evalAt_eq g y hsw] at hxy
    obtain rfl := hf.injOn hv hw (hgg _ _ hxy)
    exact Subtype.ext (hx.trans hy.symm)
  have hg' : Function.Injective (evalAt Q g') := fun x y hxy => by
    obtain ⟨v, hv, hsv, hx⟩ := hQ.exists_eq_single x
    obtain ⟨w, hw, hsw, hy⟩ := hQ.exists_eq_single y
    rw [hQ.evalAt_eq g' x hsv, hQ.evalAt_eq g' y hsw] at hxy
    obtain rfl := hgg _ _ hxy
    exact Subtype.ext (hx.trans hy.symm)
  refine ⟨isoOfEmbeddings P Q g g' hg hg' (Set.ext fun z => ⟨?_, ?_⟩) (fun x y h => ?_) ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨v, hv, hsv, -⟩ := hP.exists_eq_single x
    obtain ⟨y, hy⟩ := exists_point (hf.mapsTo hv) hQ
    exact ⟨y, by rw [hQ.evalAt_eq g' y hy, hP.evalAt_eq g x hsv]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨w, hw, hsw, -⟩ := hQ.exists_eq_single y
    obtain ⟨v, hv, rfl⟩ := hf.surjOn hw
    obtain ⟨x, hx⟩ := exists_point hv hP
    exact ⟨x, by rw [hQ.evalAt_eq g' y hsw, hP.evalAt_eq g x hx]⟩
  · obtain ⟨v, hv, hsv, -⟩ := hP.exists_eq_single x
    obtain ⟨w, hw, hsw, -⟩ := hQ.exists_eq_single y
    rw [hP.evalAt_eq g x hsv, hQ.evalAt_eq g' y hsw] at h
    rw [labelAt, labelAt, hsv, hsw, ← hgg _ _ h, hlab v hv]
  · intro s t k hs ht M hsT htT _ hsum hM
    have hPs : s ∈ P.faces := by
      obtain ⟨x, hx, -⟩ := hsT
      exact mem_faces.2 (by rw [hx]; rfl)
    have hQt : t ∈ Q.faces := by
      obtain ⟨x, hx, -⟩ := htT
      exact mem_faces.2 (by rw [hx]; rfl)
    obtain rfl : k = 1 := hs.symm.trans (hP s hPs)
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 ht
    have h00 : M 0 0 = 1 := by simpa using hsum 0
    have hev : ({v} : Finset ℕ).orderEmbOfFin hs 0 = v :=
      Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ hs 0)
    have hew : ({w} : Finset ℕ).orderEmbOfFin ht 0 = w :=
      Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ ht 0)
    have hwv := hM 0
    simp only [Fin.sum_univ_one, h00, one_smul, hev, hew] at hwv
    rw [hgg w (f v) hwv, hor v hPs hsT, Matrix.det_fin_one, h00, mul_one]
    rcases Int.units_eq_one_or (P.orient {v}) with h | h <;> simp [h]

/-- In shift at least `n` every simplex is a point. -/
theorem isDiscrete_of_le (P : StratifiedComplex L c) (h : n ≤ c) : IsDiscrete P := fun s hs => by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  have := P.card_le hx
  have := x.1.is_le
  have := (nonempty_of_mem_faces hs).card_pos
  omega

/-- In shift above `n` there are no simplices. -/
theorem vertices_eq_empty_of_lt (P : StratifiedComplex L c) (h : n < c) : P.vertices = ∅ :=
  Set.eq_empty_of_forall_notMem fun v hv => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv
    have := P.card_le hx
    have := x.1.is_le
    rw [Finset.card_singleton] at *
    omega

/-- Complexes without vertices are isomorphic. -/
theorem equivalent_of_vertices_eq_empty (hP : P.vertices = ∅) (hQ : Q.vertices = ∅) :
    Equivalent P Q := by
  have h : ∀ {R : StratifiedComplex L c}, R.vertices = ∅ → IsDiscrete R := fun {R} hR s hs => by
    obtain ⟨w, hw⟩ := nonempty_of_mem_faces hs
    exact absurd (mem_vertices_of_mem hs hw) (by simp [hR])
  refine equivalent_of_discrete (h hP) (h hQ) id ?_ (fun w hw => ?_) (fun w hw => ?_)
  · rw [hP, hQ]
    exact Set.bijOn_empty _
  all_goals exact absurd hw (by simp [hP])

/-- Two pairs of points with one label, opposite within each pair, are isomorphic. -/
theorem equivalent_pair (hP : IsDiscrete P) (hQ : IsDiscrete Q) {a b a' b' : ℕ}
    {x : Option (Σ i, L i)} (hPv : P.vertices = {a, b}) (hQv : Q.vertices = {a', b'})
    (hab : a ≠ b) (hab' : a' ≠ b') (ha : P.label {a} = x) (hb : P.label {b} = x)
    (ha' : Q.label {a'} = x) (hb' : Q.label {b'} = x)
    (ho : P.orient {b} = -P.orient {a}) (ho' : Q.orient {b'} = -Q.orient {a'}) :
    Equivalent P Q := by
  by_cases h : P.orient {a} = Q.orient {a'}
  · refine equivalent_of_discrete hP hQ (fun v => if v = a then a' else b') ?_ ?_ ?_
    · rw [hPv, hQv]
      exact ⟨fun v hv => by rcases hv with rfl | rfl <;> simp [hab.symm],
        fun v hv w hw h => by
          rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
            simp_all [hab.symm, hab'.symm],
        fun w hw => by
          rcases hw with rfl | rfl
          · exact ⟨a, by simp⟩
          · exact ⟨b, by simp [hab.symm]⟩⟩
    · intro v hv
      rw [hPv] at hv
      rcases hv with rfl | rfl <;> simp [hab.symm, ha, hb, ha', hb']
    · intro v hv _
      rw [hPv] at hv
      rcases hv with rfl | rfl <;> simp [hab.symm, ho, ho', h]
  · have h' : Q.orient {b'} = P.orient {a} := by
      rw [ho']
      rcases Int.units_eq_one_or (P.orient {a}) with e | e <;>
        rcases Int.units_eq_one_or (Q.orient {a'}) with e' | e' <;> simp_all
    refine equivalent_of_discrete hP hQ (fun v => if v = a then b' else a') ?_ ?_ ?_
    · rw [hPv, hQv]
      exact ⟨fun v hv => by rcases hv with rfl | rfl <;> simp [hab.symm],
        fun v hv w hw h => by
          rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
            simp_all [hab.symm, hab'.symm],
        fun w hw => by
          rcases hw with rfl | rfl
          · exact ⟨b, by simp [hab.symm]⟩
          · exact ⟨a, by simp⟩⟩
    · intro v hv
      rw [hPv] at hv
      rcases hv with rfl | rfl <;> simp [hab.symm, ha, hb, ha', hb']
    · intro v hv _
      rw [hPv] at hv
      rcases hv with rfl | rfl
      · simpa using h'
      · simp [hab.symm, ho, ← h', ho']

end DefectTQFT.StratifiedComplex
