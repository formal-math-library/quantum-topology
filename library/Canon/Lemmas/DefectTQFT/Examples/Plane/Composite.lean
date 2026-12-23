import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Examples.Plane.Colours

/-!
# Colourings of cylinders, composites and disjoint unions

The colourings of a cylinder are those of the object, those of a composite the pairs of colourings
that agree on the common end, and those of a disjoint union the pairs of colourings.  The point
weights multiply.

## Main definitions

* `DefectTQFT.ColourModel.State M X`: the colourings of the points of an object.
* `DefectTQFT.ColourModel.cylinderEquiv`, `compEquiv`, `unionEquiv`: the bijections.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.ColourModel

open StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {X : Type}
  [Inhabited X]

/-- A low simplex of a renamed complex is the image of one. -/
theorem exists_of_isLow_map {f : ℕ → ℕ} (hf : Set.InjOn f P.vertices) {t : Finset ℕ}
    (ht : IsLow (P.map f) t) : ∃ s, IsLow P s ∧ s.image f = t := by
  obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht.mem_faces
  exact ⟨s, (isLow_congr (label_map_image hf (subset_vertexFinset hs))).1 ht, rfl⟩

/-- The image of a low simplex is low. -/
theorem IsLow.map {f : ℕ → ℕ} (hf : Set.InjOn f P.vertices) {s : Finset ℕ} (hs : IsLow P s) :
    IsLow (P.map f) (s.image f) :=
  (isLow_congr (label_map_image hf (subset_vertexFinset hs.mem_faces))).2 hs

/-- A simplex low in a part is low. -/
theorem IsLow.of_sub {P₁ : StratifiedComplex L c} (h : Sub P₁ P) {s : Finset ℕ}
    (hs : IsLow P₁ s) : IsLow P s :=
  (isLow_congr (h.label_eq s hs.mem_faces)).2 hs

/-- A simplex low in a union is low in a part. -/
theorem isLow_union_cases {s : Finset ℕ} (hs : IsLow (P.union Q) s) :
    IsLow P s ∨ IsLow Q s := by
  obtain ⟨x, hx, hx1⟩ := hs
  exact (exists_label_of_union hx).imp (fun h => ⟨x, h, hx1⟩) fun h => ⟨x, h, hx1⟩

/-- A low vertex of a renamed complex is the image of one. -/
theorem exists_of_isLow_map_singleton {f : ℕ → ℕ} (hf : Set.InjOn f P.vertices) {p : ℕ}
    (hp : IsLow (P.map f) {p}) : ∃ a, IsLow P {a} ∧ f a = p := by
  obtain ⟨s, hs, h⟩ := exists_of_isLow_map hf hp
  obtain ⟨a, ha⟩ := nonempty_of_mem_faces hs.mem_faces
  have hfa : f a = p := mem_singleton.1 (h ▸ mem_image_of_mem f ha)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
    (P.isSome_of_subset hs.mem_faces (singleton_subset_iff.2 ha) (singleton_nonempty a))
  have hV : {a} ⊆ P.vertexFinset :=
    (singleton_subset_iff.2 ha).trans (subset_vertexFinset hs.mem_faces)
  have := label_map_image hf hV
  rw [image_singleton, hfa] at this
  exact ⟨a, (isLow_congr this.symm).2 hp, hfa⟩

/-- A colouring read along a map of vertices that keeps low simplices. -/
def Colouring.pull (g : ℕ → ℕ) (hg : ∀ s, IsLow P s → IsLow Q (s.image g)) (hP : P.Frontier)
    (f : Colouring Q X) : Colouring P X where
  toFun v := open Classical in if IsLow P {v} then f.toFun (g v) else default
  eq_default v hv := if_neg hv
  eq_of_mem s hs a ha b hb := by
    rw [if_pos (hs.singleton hP ha), if_pos (hs.singleton hP hb)]
    exact f.eq_of_mem _ (hg s hs) _ (mem_image_of_mem g ha) _ (mem_image_of_mem g hb)

section Union

/-- The colourings of a disjoint union are the pairs of colourings. -/
def unionEquiv (hP : P.Frontier) (hQ : Q.Frontier) :
    Colouring ((P.map (2 * ·)).union (Q.map (2 * · + 1))) X ≃ Colouring P X × Colouring Q X where
  toFun f :=
    (f.pull (2 * ·) (fun _ hs => (hs.map (injOn_two_mul _)).of_sub (Sub.union_left _ _)) hP,
      f.pull (2 * · + 1)
        (fun _ hs => (hs.map (injOn_two_mul_add_one _)).of_sub
          (Sub.union_right_of_disjoint (disjoint_map_two P Q))) hQ)
  invFun ab :=
    { toFun := fun p => open Classical in
        if IsLow ((P.map (2 * ·)).union (Q.map (2 * · + 1))) {p} then
          if p % 2 = 0 then ab.1.toFun (p / 2) else ab.2.toFun (p / 2)
        else default
      eq_default := fun p hp => if_neg hp
      eq_of_mem := fun s hs a ha b hb => by
        rcases isLow_union_cases hs with h | h
        · obtain ⟨t, ht, rfl⟩ := exists_of_isLow_map (injOn_two_mul _) h
          obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
          obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
          have hl : ∀ x ∈ t, IsLow ((P.map (2 * ·)).union (Q.map (2 * · + 1))) {2 * x} :=
            fun x hx => by
              rw [← image_singleton (fun v => 2 * v)]
              exact ((ht.singleton hP hx).map (injOn_two_mul _)).of_sub (Sub.union_left _ _)
          rw [if_pos (hl a ha'), if_pos (hl b hb'), if_pos (by omega), if_pos (by omega),
            show 2 * a / 2 = a by omega, show 2 * b / 2 = b by omega]
          exact ab.1.eq_of_mem t ht a ha' b hb'
        · obtain ⟨t, ht, rfl⟩ := exists_of_isLow_map (injOn_two_mul_add_one _) h
          obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
          obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
          have hl : ∀ x ∈ t, IsLow ((P.map (2 * ·)).union (Q.map (2 * · + 1))) {2 * x + 1} :=
            fun x hx => by
              rw [← image_singleton (fun v => 2 * v + 1)]
              exact ((ht.singleton hQ hx).map (injOn_two_mul_add_one _)).of_sub
                (Sub.union_right_of_disjoint (disjoint_map_two P Q))
          rw [if_pos (hl a ha'), if_pos (hl b hb'), if_neg (by omega), if_neg (by omega),
            show (2 * a + 1) / 2 = a by omega, show (2 * b + 1) / 2 = b by omega]
          exact ab.2.eq_of_mem t ht a ha' b hb' }
  left_inv f := Colouring.ext_low fun p hp => by
    refine (if_pos hp).trans ?_
    rcases isLow_union_cases hp with h | h
    · obtain ⟨a, ha, rfl⟩ := exists_of_isLow_map_singleton (injOn_two_mul _) h
      rw [if_pos (by omega), show 2 * a / 2 = a by omega]
      exact if_pos ha
    · obtain ⟨a, ha, rfl⟩ := exists_of_isLow_map_singleton (injOn_two_mul_add_one _) h
      rw [if_neg (by omega), show (2 * a + 1) / 2 = a by omega]
      exact if_pos ha
  right_inv ab := by
    refine Prod.ext (Colouring.ext_low fun a ha => ?_) (Colouring.ext_low fun a ha => ?_)
    · refine (if_pos ha).trans ?_
      refine (if_pos ?_).trans ?_
      · rw [← image_singleton (fun v => 2 * v)]
        exact (ha.map (injOn_two_mul _)).of_sub (Sub.union_left _ _)
      · dsimp only
        rw [if_pos (by omega), show 2 * a / 2 = a by omega]
    · refine (if_pos ha).trans ?_
      refine (if_pos ?_).trans ?_
      · rw [← image_singleton (fun v => 2 * v + 1)]
        exact (ha.map (injOn_two_mul_add_one _)).of_sub
          (Sub.union_right_of_disjoint (disjoint_map_two P Q))
      · dsimp only
        rw [if_neg (by omega), show (2 * a + 1) / 2 = a by omega]

/-- The weight of a disjoint union is the product of the weights. -/
theorem pointWeight_union {R : Type*} [CommMonoid R] (w : L 0 → R) :
    pointWeight w ((P.map (2 * ·)).union (Q.map (2 * · + 1))) =
      pointWeight w P * pointWeight w Q := by
  classical
  have hd : Disjoint (P.vertexFinset.image fun v => 2 * v)
      (Q.vertexFinset.image fun v => 2 * v + 1) := disjoint_left.2 fun p hp hp' => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 hp
    obtain ⟨b, -, hb⟩ := mem_image.1 hp'
    omega
  have hv : ((P.map (2 * ·)).union (Q.map (2 * · + 1))).vertexFinset =
      (P.vertexFinset.image fun v => 2 * v) ∪ Q.vertexFinset.image fun v => 2 * v + 1 := by
    ext p
    rw [mem_vertexFinset, vertices_union, mem_union, ← vertexFinset_map (injOn_two_mul _),
      ← vertexFinset_map (injOn_two_mul_add_one _), mem_vertexFinset, mem_vertexFinset]
    rfl
  rw [pointWeight, hv, prod_union hd, prod_image (fun a _ b _ h => by omega),
    prod_image (fun a _ b _ h => by omega)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun a ha => ?_) (prod_congr rfl fun a ha => ?_)
  · rw [← image_singleton (fun v => 2 * v), (Sub.union_left _ _).label_eq _
      ((mem_faces_map (injOn_two_mul _)).2 ⟨_, mem_vertexFinset.1 ha, rfl⟩),
      label_map_image (injOn_two_mul _) (singleton_subset_iff.2 ha)]
  · rw [← image_singleton (fun v => 2 * v + 1),
      (Sub.union_right_of_disjoint (disjoint_map_two P Q)).label_eq _
      ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨_, mem_vertexFinset.1 ha, rfl⟩),
      label_map_image (injOn_two_mul_add_one _) (singleton_subset_iff.2 ha)]

end Union

variable {D : DefectData.{u} n} {M N R : DefectObj D}

/-- The states of an object: the colourings of its points of index one. -/
abbrev State (M : DefectObj D) (X : Type) [Inhabited X] : Type :=
  Colouring M.complex X

/-- A low simplex of an object is a vertex. -/
theorem exists_eq_singleton_of_isLow {M : StratifiedComplex D.Label 1} {s : Finset ℕ}
    (hs : IsLow M s) : ∃ v, s = {v} := by
  obtain ⟨x, hx, hx1⟩ := hs
  have := M.card_le hx
  have := (nonempty_of_mem_faces (P := M) (s := s)
    (StratifiedComplex.mem_faces.2 (by rw [hx]; rfl))).card_pos
  exact card_eq_one.1 (by omega)

/-- The state with the given colours at the low vertices. -/
def State.ofFun (M : DefectObj D) (f : ℕ → X) : State M X where
  toFun v := open Classical in if IsLow M.complex {v} then f v else default
  eq_default v hv := if_neg hv
  eq_of_mem s hs a ha b hb := by
    obtain ⟨v, rfl⟩ := exists_eq_singleton_of_isLow hs
    rw [mem_singleton.1 ha, mem_singleton.1 hb]

theorem State.ofFun_apply (f : ℕ → X) {v : ℕ} (hv : IsLow M.complex {v}) :
    (State.ofFun M f).toFun v = f v :=
  if_pos hv

/-- States are read at the low vertices only. -/
theorem State.ofFun_congr {f g : ℕ → X} (h : ∀ v, IsLow M.complex {v} → f v = g v) :
    State.ofFun M f = State.ofFun M g :=
  Colouring.ext_low fun v hv => by rw [ofFun_apply f hv, ofFun_apply g hv, h v hv]

theorem State.ofFun_toFun (φ : State M X) : State.ofFun M φ.toFun = φ :=
  Colouring.ext_low fun _ hv => ofFun_apply _ hv

open Prebordism

/-- A low simplex of a prism lies over a low vertex. -/
theorem exists_of_isLow_prism {M : StratifiedComplex D.Label 1} {q : Finset ℕ}
    (hq : IsLow (prism M) q) : ∃ u, IsLow M {u} ∧ ∀ p ∈ q, p / 3 = u := by
  obtain ⟨x, hx, hx1⟩ := hq
  have hl : IsLow M (q.image (· / 3)) := ⟨x, (label_prism hx).2, hx1⟩
  obtain ⟨u, hu⟩ := exists_eq_singleton_of_isLow hl
  exact ⟨u, hu ▸ hl, fun p hp => mem_singleton.1 (hu ▸ mem_image_of_mem (· / 3) hp)⟩

/-- The vertices and the two steps over a low vertex are low in the prism. -/
theorem IsLow.prism {M : StratifiedComplex D.Label 1} {u : ℕ} (hu : IsLow M {u})
    {q : Finset ℕ} (hne : q.Nonempty) (hq : ∀ p ∈ q, p / 3 = u)
    (h3 : ∀ p ∈ q, ∀ p' ∈ q, p % 3 ≤ p' % 3 + 1) : IsLow (Prebordism.prism M) q := by
  refine (isLow_congr ?_).2 hu
  show prismLabel M q = M.label {u}
  rw [prismLabel, if_pos ⟨h3, fun p hp p' hp' _ => by rw [hq p hp, hq p' hp']⟩]
  refine congrArg _ (eq_singleton_iff_nonempty_unique_mem.2 ⟨hne.image _, fun y hy => ?_⟩)
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
  exact hq p hp

/-- A vertex of the prism is low where the vertex under it is. -/
theorem isLow_prism_singleton {M : StratifiedComplex D.Label 1} {p : ℕ} :
    IsLow (prism M) {p} ↔ IsLow M {p / 3} := by
  refine isLow_congr ?_
  show prismLabel M {p} = _
  rw [prismLabel, if_pos ⟨by simp, by simp⟩, image_singleton]

variable (M) in
/-- The colourings of the cylinder are the states of the object. -/
def cylinderEquiv : Colouring (cylinder M).complex X ≃ State M X where
  toFun f := State.ofFun M fun v => f.toFun (3 * v)
  invFun φ :=
    { toFun := fun p => φ.toFun (p / 3)
      eq_default := fun p hp => φ.eq_default _ fun h => hp (isLow_prism_singleton.2 h)
      eq_of_mem := fun q hq a ha b hb => by
        obtain ⟨u, -, h⟩ := exists_of_isLow_prism hq
        rw [h a ha, h b hb] }
  left_inv f := Colouring.ext_low fun p hp => by
    have hu := isLow_prism_singleton.1 hp
    refine (if_pos hu).trans ?_
    have edge : ∀ i ≤ 1, f.toFun (3 * (p / 3) + i) = f.toFun (3 * (p / 3) + (i + 1)) :=
      fun i hi => f.eq_of_mem {3 * (p / 3) + i, 3 * (p / 3) + (i + 1)}
        (hu.prism (insert_nonempty _ _)
          (fun a ha => by simp only [mem_insert, mem_singleton] at ha; omega)
          fun a ha b hb => by simp only [mem_insert, mem_singleton] at ha hb; omega)
        _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_singleton_self _))
    have h0 := edge 0 (by omega)
    have h1 := edge 1 le_rfl
    rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
    · rw [show 3 * (p / 3) = p by omega]
    · rw [show 3 * (p / 3) + (0 + 1) = p by omega] at h0
      exact h0
    · rw [show 3 * (p / 3) + (1 + 1) = p by omega] at h1
      exact h0.trans h1
  right_inv φ := Colouring.ext_low fun v hv => by
    refine (State.ofFun_apply _ hv).trans ?_
    show φ.toFun (3 * v / 3) = _
    rw [show 3 * v / 3 = v by omega]

/-- The cylinder has weight one. -/
theorem pointWeight_prism {S : Type*} [CommMonoid S] (w : D.Label 0 → S)
    (M : StratifiedComplex D.Label 1) : pointWeight w (prism M) = 1 :=
  prod_eq_one fun p _ => weightAt_of_ne w fun y h => by
    have hl := (label_prism h).2
    rw [image_singleton] at hl
    have := M.card_le hl
    simp at this

variable {W : Prebordism M N} {V : Prebordism N R}

/-- The low vertices of a composite come from the parts or from the middle level. -/
theorem isLow_comp_singleton (hW : W.HasEnds) (hV : V.HasEnds) {p : ℕ}
    (hp : IsLow (W.comp V).complex {p}) :
    (∃ a, IsLow W.complex {a} ∧ p = 3 * a) ∨ (∃ u, IsLow N.complex {u} ∧ p = 3 * u + 1) ∨
      ∃ b, IsLow V.complex {b} ∧ p = 3 * b + 2 := by
  rcases isLow_union_cases hp with h | h
  · rcases isLow_union_cases h with h | h
    · obtain ⟨a, ha, rfl⟩ := exists_of_isLow_map_singleton (injOn_three _) h
      exact Or.inl ⟨a, ha, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := exists_of_isLow_map_singleton (injOn_collarMap hW hV) h
      have hu := isLow_prism_singleton.1 hq
      rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with h' | h' | h'
      · refine Or.inl ⟨_, (isLow_congr ?_).2 hu, collarMap_low W V h'⟩
        rw [← image_singleton W.outMap, hW.label_out _ hu.mem_faces]
      · exact Or.inr (Or.inl ⟨_, hu, by rw [collarMap_mid W V h']; omega⟩)
      · refine Or.inr (Or.inr ⟨_, (isLow_congr ?_).2 hu, collarMap_high W V h'⟩)
        rw [← image_singleton V.inMap, hV.label_in _ hu.mem_faces]
  · obtain ⟨b, hb, rfl⟩ := exists_of_isLow_map_singleton (injOn_three_add_two _) h
    exact Or.inr (Or.inr ⟨b, hb, rfl⟩)

/-- The low simplices of the parts and of the collar are low in the composite. -/
theorem IsLow.comp_left (hW : W.HasEnds) (hV : V.HasEnds) {s : Finset ℕ}
    (hs : IsLow W.complex s) : IsLow (W.comp V).complex (s.image (3 * ·)) :=
  (hs.map (injOn_three _)).of_sub (subs_comp hW hV).1

theorem IsLow.comp_middle (hW : W.HasEnds) (hV : V.HasEnds) {s : Finset ℕ}
    (hs : IsLow (Prebordism.prism N.complex) s) :
    IsLow (W.comp V).complex (s.image (collarMap W V)) :=
  (hs.map (injOn_collarMap hW hV)).of_sub (subs_comp hW hV).2.1

theorem IsLow.comp_right (hW : W.HasEnds) (hV : V.HasEnds) {s : Finset ℕ}
    (hs : IsLow V.complex s) : IsLow (W.comp V).complex (s.image (3 * · + 2)) :=
  (hs.map (injOn_three_add_two _)).of_sub (subs_comp hW hV).2.2

/-- A colouring of a composite is constant over each low vertex of the common end. -/
theorem Colouring.eq_collar (hW : W.HasEnds) (hV : V.HasEnds)
    (f : Colouring (W.comp V).complex X) {u : ℕ} (hu : IsLow N.complex {u}) :
    f.toFun (3 * W.outMap u) = f.toFun (3 * u + 1) ∧
      f.toFun (3 * u + 1) = f.toFun (3 * V.inMap u + 2) := by
  have edge : ∀ i ≤ 1, f.toFun (collarMap W V (3 * u + i)) =
      f.toFun (collarMap W V (3 * u + (i + 1))) := fun i hi =>
    f.eq_of_mem (({3 * u + i, 3 * u + (i + 1)} : Finset ℕ).image (collarMap W V))
      ((hu.prism (insert_nonempty _ _)
        (fun a ha => by simp only [mem_insert, mem_singleton] at ha; omega)
        fun a ha b hb => by simp only [mem_insert, mem_singleton] at ha hb; omega).comp_middle
          hW hV)
      _ (mem_image_of_mem _ (mem_insert_self _ _)) _
      (mem_image_of_mem _ (mem_insert_of_mem (mem_singleton_self _)))
  have h0 := edge 0 (by omega)
  have h1 := edge 1 le_rfl
  rw [collarMap_low W V (by omega), collarMap_mid W V (by omega),
    show (3 * u + 0) / 3 = u by omega] at h0
  rw [collarMap_mid W V (by omega), collarMap_high W V (by omega),
    show (3 * u + (1 + 1)) / 3 = u by omega] at h1
  exact ⟨h0, h1⟩

variable (hW : W.HasEnds) (hV : V.HasEnds) (hWF : W.complex.Frontier) (hVF : V.complex.Frontier)

/-- The colouring of a composite glued from colourings that agree on the common end. -/
def glue (a : Colouring W.complex X) (b : Colouring V.complex X)
    (h : ∀ u, IsLow N.complex {u} → a.toFun (W.outMap u) = b.toFun (V.inMap u)) :
    Colouring (W.comp V).complex X where
  toFun p := open Classical in
    if IsLow (W.comp V).complex {p} then
      if p % 3 = 0 then a.toFun (p / 3)
      else if p % 3 = 2 then b.toFun (p / 3) else a.toFun (W.outMap (p / 3))
    else default
  eq_default p hp := if_neg hp
  eq_of_mem s hs x hx y hy := by
    suffices key : ∃ z, ∀ p ∈ s, IsLow (W.comp V).complex {p} ∧
        (if p % 3 = 0 then a.toFun (p / 3)
          else if p % 3 = 2 then b.toFun (p / 3) else a.toFun (W.outMap (p / 3))) = z by
      obtain ⟨z, hz⟩ := key
      rw [if_pos (hz x hx).1, if_pos (hz y hy).1, (hz x hx).2, (hz y hy).2]
    rcases isLow_union_cases hs with h' | h'
    · rcases isLow_union_cases h' with h'' | h''
      · obtain ⟨t, ht, rfl⟩ := exists_of_isLow_map (injOn_three _) h''
        obtain ⟨t₀, ht₀⟩ := nonempty_of_mem_faces ht.mem_faces
        refine ⟨a.toFun t₀, fun p hp => ?_⟩
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
        refine ⟨?_, ?_⟩
        · rw [← image_singleton (fun v => 3 * v)]
          exact (ht.singleton hWF hv).comp_left hW hV
        · rw [if_pos (by omega), show 3 * v / 3 = v by omega]
          exact a.eq_of_mem t ht v hv t₀ ht₀
      · obtain ⟨q, hq, rfl⟩ := exists_of_isLow_map (injOn_collarMap hW hV) h''
        obtain ⟨u, hu, hqu⟩ := exists_of_isLow_prism hq
        refine ⟨a.toFun (W.outMap u), fun p hp => ?_⟩
        obtain ⟨r, hr, rfl⟩ := mem_image.1 hp
        refine ⟨?_, ?_⟩
        · rw [← image_singleton (collarMap W V)]
          exact (isLow_prism_singleton.2 (hqu r hr ▸ hu)).comp_middle hW hV
        · have hru := hqu r hr
          rcases (show r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 by omega) with h₃ | h₃ | h₃
          · rw [collarMap_low W V h₃, if_pos (by omega), hru,
              show 3 * W.outMap u / 3 = W.outMap u by omega]
          · rw [collarMap_mid W V h₃, if_neg (by omega), if_neg (by omega), hru]
          · rw [collarMap_high W V h₃, if_neg (by omega), if_pos (by omega), hru,
              show (3 * V.inMap u + 2) / 3 = V.inMap u by omega]
            exact (h u hu).symm
    · obtain ⟨t, ht, rfl⟩ := exists_of_isLow_map (injOn_three_add_two _) h'
      obtain ⟨t₀, ht₀⟩ := nonempty_of_mem_faces ht.mem_faces
      refine ⟨b.toFun t₀, fun p hp => ?_⟩
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
      refine ⟨?_, ?_⟩
      · rw [← image_singleton (fun v => 3 * v + 2)]
        exact (ht.singleton hVF hv).comp_right hW hV
      · rw [if_neg (by omega), if_pos (by omega), show (3 * v + 2) / 3 = v by omega]
        exact b.eq_of_mem t ht v hv t₀ ht₀

/-- The colourings of a composite are the pairs of colourings that agree on the common end. -/
def compEquiv : Colouring (W.comp V).complex X ≃
    {ab : Colouring W.complex X × Colouring V.complex X //
      ∀ u, IsLow N.complex {u} → ab.1.toFun (W.outMap u) = ab.2.toFun (V.inMap u)} where
  toFun f := ⟨(f.pull (3 * ·) (fun _ hs => hs.comp_left hW hV) hWF,
    f.pull (3 * · + 2) (fun _ hs => hs.comp_right hW hV) hVF), fun u hu => by
      have hout : IsLow W.complex {W.outMap u} := (isLow_congr (by
        rw [← image_singleton W.outMap, hW.label_out _ hu.mem_faces])).2 hu
      have hin : IsLow V.complex {V.inMap u} := (isLow_congr (by
        rw [← image_singleton V.inMap, hV.label_in _ hu.mem_faces])).2 hu
      exact ((if_pos hout).trans ((f.eq_collar hW hV hu).1.trans (f.eq_collar hW hV hu).2)).trans
        (if_pos hin).symm⟩
  invFun ab := glue hW hV hWF hVF ab.1.1 ab.1.2 ab.2
  left_inv f := Colouring.ext_low fun p hp => by
    refine (if_pos hp).trans ?_
    rcases isLow_comp_singleton hW hV hp with ⟨a, ha, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [if_pos (by omega), show 3 * a / 3 = a by omega]
      exact if_pos ha
    · rw [if_neg (by omega), if_neg (by omega), show (3 * u + 1) / 3 = u by omega]
      have hout : IsLow W.complex {W.outMap u} := (isLow_congr (by
        rw [← image_singleton W.outMap, hW.label_out _ hu.mem_faces])).2 hu
      exact (if_pos hout).trans (f.eq_collar hW hV hu).1
    · rw [if_neg (by omega), if_pos (by omega), show (3 * b + 2) / 3 = b by omega]
      exact if_pos hb
  right_inv ab := by
    refine Subtype.ext (Prod.ext (Colouring.ext_low fun a ha => ?_)
      (Colouring.ext_low fun b hb => ?_))
    · refine (if_pos ha).trans ((if_pos ?_).trans ?_)
      · rw [← image_singleton (fun v => 3 * v)]
        exact ha.comp_left hW hV
      · dsimp only
        rw [if_pos (by omega), show 3 * a / 3 = a by omega]
    · refine (if_pos hb).trans ((if_pos ?_).trans ?_)
      · rw [← image_singleton (fun v => 3 * v + 2)]
        exact hb.comp_right hW hV
      · dsimp only
        rw [if_neg (by omega), if_pos (by omega), show (3 * b + 2) / 3 = b by omega]

include hW hV in
/-- The weight of a composite is the product of the weights. -/
theorem pointWeight_comp {S : Type*} [CommMonoid S] (w : D.Label 0 → S) :
    pointWeight w (W.comp V).complex = pointWeight w W.complex * pointWeight w V.complex := by
  classical
  obtain ⟨sA, sC, sB⟩ := subs_comp hW hV
  have hd : Disjoint (W.complex.vertexFinset.image fun v => 3 * v)
      (V.complex.vertexFinset.image fun v => 3 * v + 2) := disjoint_left.2 fun p hp hp' => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 hp
    obtain ⟨b, -, hb⟩ := mem_image.1 hp'
    omega
  have hsub : (W.complex.vertexFinset.image fun v => 3 * v) ∪
      (V.complex.vertexFinset.image fun v => 3 * v + 2) ⊆ (W.comp V).complex.vertexFinset := by
    intro p hp
    rw [← vertexFinset_map (injOn_three _), ← vertexFinset_map (injOn_three_add_two _)] at hp
    rw [mem_vertexFinset]
    rcases mem_union.1 hp with h | h
    · exact sA.mem_faces (mem_vertexFinset.1 h)
    · exact sB.mem_faces (mem_vertexFinset.1 h)
  have hrest : ∀ p ∈ (W.comp V).complex.vertexFinset,
      p ∉ (W.complex.vertexFinset.image fun v => 3 * v) ∪
        (V.complex.vertexFinset.image fun v => 3 * v + 2) →
      weightAt w ((W.comp V).complex.label {p}) = 1 := by
    intro p _ hn
    refine weightAt_of_ne w fun y hy => ?_
    rcases exists_label_of_union hy with h | h
    · rcases exists_label_of_union h with h | h
      · refine hn (mem_union_left _ ?_)
        rw [← vertexFinset_map (injOn_three _), mem_vertexFinset]
        show (_ : Option _).isSome
        rw [h]; rfl
      · obtain ⟨q, hq⟩ := exists_label_of_map (injOn_collarMap hW hV) h
        have h' := (label_prism hq).2
        have := N.complex.card_le h'
        have h0 : (q.image (· / 3)).Nonempty :=
          nonempty_of_mem_faces (P := N.complex) (StratifiedComplex.mem_faces.2 (by rw [h']; rfl))
        have := h0.card_pos
        simp only [Fin.val_zero] at *
        omega
    · refine hn (mem_union_right _ ?_)
      rw [← vertexFinset_map (injOn_three_add_two _), mem_vertexFinset]
      show (_ : Option _).isSome
      rw [h]; rfl
  rw [pointWeight, ← prod_subset hsub hrest, prod_union hd,
    prod_image (fun a _ b _ h => by omega), prod_image (fun a _ b _ h => by omega)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun a ha => ?_) (prod_congr rfl fun a ha => ?_)
  · rw [← image_singleton (fun v => 3 * v), sA.label_eq _
      ((mem_faces_map (injOn_three _)).2 ⟨_, mem_vertexFinset.1 ha, rfl⟩),
      label_map_image (injOn_three _) (singleton_subset_iff.2 ha)]
  · rw [← image_singleton (fun v => 3 * v + 2), sB.label_eq _
      ((mem_faces_map (injOn_three_add_two _)).2 ⟨_, mem_vertexFinset.1 ha, rfl⟩),
      label_map_image (injOn_three_add_two _) (singleton_subset_iff.2 ha)]

end DefectTQFT.ColourModel

end
