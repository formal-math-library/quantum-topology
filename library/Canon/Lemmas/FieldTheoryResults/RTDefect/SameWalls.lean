/-
Complexes with the same simplices and the same drawn walls.
-/
import Canon.Lemmas.DefectTQFT.Bord.InteriorPiece
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallSides

/-!
# Complexes that differ only in undrawn walls

Two complexes with one set of simplices differ only off a function of labels and in the walls of a
set `U` when the function has the same values on all simplices, the walls with labels outside `U`
are the same and so are the signs of the simplices of the greatest dimension and of these walls.
Such complexes have the same points, one underlying complex and, near the walls outside `U`, one
front side.

## Main definitions and results

* `FieldTheoryResults.RTDefect.IsSameOff`: the relation; it passes to images, unions and collarings.
* `FieldTheoryResults.RTDefect.IsSameOff.space`: the identity of the points.
* `FieldTheoryResults.RTDefect.IsSameOff.eventually_mem_frontSet`: the front sides are the same.
-/

open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u w

namespace FieldTheoryResults.RTDefect

variable {L : Fin 4 → Type u} {c : ℕ} {β : Type w} {f : (Σ i, L i) → β} {U : Set (L 2)}

/-- The complex `Q` has the simplices and the values of `f` of `P`, the same walls with labels
outside `U`, and the same signs on the simplices of the greatest dimension and on these walls. -/
structure IsSameOff (f : (Σ i, L i) → β) (U : Set (L 2)) (P Q : StratifiedComplex L c) : Prop where
  map_label : ∀ s, (Q.label s).map f = (P.label s).map f
  label_iff : ∀ s y, y ∉ U → (Q.label s = some ⟨2, y⟩ ↔ P.label s = some ⟨2, y⟩)
  orient_eq : ∀ s ∈ P.faces, (s.card + c = 4 ∨ ∃ y ∉ U, P.label s = some ⟨2, y⟩) →
    Q.orient s = P.orient s

namespace IsSameOff

variable {P Q P' Q' : StratifiedComplex L c}

/-- A complex differs nowhere from itself. -/
theorem refl (P : StratifiedComplex L c) : IsSameOff f U P P :=
  ⟨fun _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => rfl⟩

variable (h : IsSameOff f U P Q)
include h

theorem isSome_label (s : Finset ℕ) : (Q.label s).isSome = (P.label s).isSome := by
  rw [← Option.isSome_map (f := f), h.map_label, Option.isSome_map]

theorem faces_eq : Q.faces = P.faces :=
  Set.ext fun s => by simp only [mem_faces, h.isSome_label]

theorem vertexFinset_eq : Q.vertexFinset = P.vertexFinset := by
  ext v
  simp [vertexFinset, vertices, h.faces_eq]

theorem support_eq (w : ℕ → ℝ) : Q.support w = P.support w := by
  simp [support, h.vertexFinset_eq]

theorem points_eq : Q.points = P.points := by
  ext w
  simp [points, h.support_eq, h.faces_eq, h.vertexFinset_eq]

/-- The identity of the points. -/
def space : P.Space ≃ₜ Q.Space := Homeomorph.setCongr h.points_eq.symm

@[simp]
theorem space_apply (w : P.Space) : (h.space w).1 = w.1 := rfl

theorem labelAt_space (w : P.Space) : Q.labelAt (h.space w) = Q.label (P.support w.1) :=
  congrArg Q.label (h.support_eq w.1)

/-- The values of the function at corresponding points agree. -/
theorem map_labelAt (w : P.Space) : (Q.labelAt (h.space w)).map f = (P.labelAt w).map f := by
  rw [h.labelAt_space, h.map_label]
  rfl

/-- A wall outside `U` lies at the same points. -/
theorem labelAt_iff {y : L 2} (hy : y ∉ U) (w : P.Space) :
    Q.labelAt (h.space w) = some ⟨2, y⟩ ↔ P.labelAt w = some ⟨2, y⟩ := by
  rw [h.labelAt_space, h.label_iff _ y hy]
  rfl

/-- The underlying complexes are one. -/
theorem underlying_eq : Q.underlying = P.underlying := by
  have hl : ∀ s, Q.underlying.label s = P.underlying.label s := fun s => by
    simp only [underlying]
    rcases hP : P.label s with _ | a
    · simp [Option.not_isSome_iff_eq_none.1 (fun hQ => by
        rw [h.isSome_label, hP] at hQ; simp at hQ : ¬ (Q.label s).isSome)]
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
        (by rw [h.isSome_label, hP]; rfl : (Q.label s).isSome)
      simp [hb]
  refine StratifiedComplex.ext (funext hl) (funext fun s => ?_)
  show topOrient Q.underlying.label c Q.orient s = topOrient P.underlying.label c P.orient s
  rw [funext hl]
  simp only [topOrient]
  split_ifs with ht
  · obtain ⟨a, ha, hc⟩ := ht
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact h.orient_eq s (mem_faces.2 (by rw [hb]; rfl)) (Or.inl (by simpa using hc))
  · rfl

/-- Images under one map differ in the same way. -/
theorem map (g : ℕ → ℕ) : IsSameOff f U (P.map g) (Q.map g) := by
  have hv := h.vertexFinset_eq
  refine ⟨fun s => ?_, fun s y hy => ?_, fun s hs hc => ?_⟩
  · simp only [StratifiedComplex.map, hv]
    split_ifs
    exacts [h.map_label _, rfl]
  · simp only [StratifiedComplex.map, hv]
    split_ifs
    exacts [h.label_iff _ y hy, Iff.rfl]
  · simp only [StratifiedComplex.map, hv] at hc ⊢
    set r := P.vertexFinset.filter (g · ∈ s) with hr
    have hs' : (if r.image g = s then P.label r else none).isSome := by
      simpa [StratifiedComplex.map, mem_faces, hr] using hs
    split_ifs at hs' with him
    swap
    · simp at hs'
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs'
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
      (by rw [h.isSome_label]; exact hs' : (Q.label r).isSome)
    have hrs : s.card ≤ r.card := by rw [← him]; exact Finset.card_image_le
    have ha' := P.card_le ha
    have hb' := Q.card_le hb
    have := a.1.is_le
    have := b.1.is_le
    simp only [if_pos him] at hc
    simp only [topOrient, ← hr, if_pos him, ha, hb, Option.some.injEq, exists_eq_left']
    rcases hc with hc | ⟨y, hy, hay⟩
    · rw [if_pos (show s.card + c = a.1 + 1 by omega), if_pos (show s.card + c = b.1 + 1 by omega),
        h.orient_eq r hs' (Or.inl (by omega))]
    · obtain rfl : b = a := Option.some.inj
        (hb.symm.trans (((h.label_iff r y hy).2 hay).trans (hay.symm.trans ha)))
      rw [h.orient_eq r hs' (Or.inr ⟨y, hy, hay⟩)]

/-- Unions differ in the same way. -/
theorem union (h' : IsSameOff f U P' Q') : IsSameOff f U (P.union P') (Q.union Q') := by
  refine ⟨fun s => ?_, fun s y hy => ?_, fun s hs hc => ?_⟩ <;>
    simp only [StratifiedComplex.union] at *
  · rcases hP : P.label s with _ | a
    · simp [Option.not_isSome_iff_eq_none.1 (fun hQ => by
        rw [h.isSome_label, hP] at hQ; simp at hQ : ¬ (Q.label s).isSome), h'.map_label]
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
        (by rw [h.isSome_label, hP]; rfl : (Q.label s).isSome)
      simpa [hP, hb] using h.map_label s
  · rcases hP : P.label s with _ | a
    · simpa [Option.not_isSome_iff_eq_none.1 (fun hQ => by
        rw [h.isSome_label, hP] at hQ; simp at hQ : ¬ (Q.label s).isSome)] using
          h'.label_iff s y hy
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
        (by rw [h.isSome_label, hP]; rfl : (Q.label s).isSome)
      simpa [hP, hb] using h.label_iff s y hy
  · rw [h.isSome_label]
    have hs' : ((P.label s).or (P'.label s)).isSome := hs
    split_ifs with hP
    · refine h.orient_eq s hP (hc.imp_right ?_)
      rintro ⟨y, hy, hl⟩
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hP
      exact ⟨y, hy, by simpa [ha] using hl⟩
    · rw [Option.not_isSome_iff_eq_none.1 hP] at hc hs'
      simp only [Option.none_or] at hc hs'
      exact h'.orient_eq s hs' hc

end IsSameOff

section Collared

variable {D : DefectData.{u} 3} {M N : DefectObj D} {f : (Σ i, D.Label i) → β} {U : Set (D.Label 2)}
  {W W' : DefectBordism M N}

/-- Bordisms with the same ends which differ only in undrawn walls differ so when collared. -/
theorem IsSameOff.collaredBordism (h : IsSameOff f U W.complex W'.complex)
    (hi : W'.inMap = W.inMap) (ho : W'.outMap = W.outMap) :
    IsSameOff f U W.collaredBordism.complex W'.collaredBordism.complex := by
  show IsSameOff f U
    (((Prebordism.cylinder M).comp W.toPrebordism).comp (Prebordism.cylinder N)).complex
    (((Prebordism.cylinder M).comp W'.toPrebordism).comp (Prebordism.cylinder N)).complex
  have h₁ : Prebordism.collarMap (Prebordism.cylinder M) W'.toPrebordism =
      Prebordism.collarMap (Prebordism.cylinder M) W.toPrebordism := by
    funext p
    simp [Prebordism.collarMap, DefectBordism.toPrebordism, hi]
  have h₂ : Prebordism.collarMap ((Prebordism.cylinder M).comp W'.toPrebordism)
      (Prebordism.cylinder N) = Prebordism.collarMap ((Prebordism.cylinder M).comp W.toPrebordism)
        (Prebordism.cylinder N) := by
    funext p
    simp [Prebordism.collarMap, Prebordism.comp, DefectBordism.toPrebordism, ho]
  simp only [Prebordism.comp_complex, h₁, h₂]
  exact ((((IsSameOff.refl _).union (IsSameOff.refl _)).union (h.map _)).map _ |>.union
    (IsSameOff.refl _)).union (IsSameOff.refl _)

end Collared

variable {P Q : StratifiedComplex L c} {v : ℕ} {y : L 2} {la lb : L 3}

/-- Models of one wall in complexes that differ only in other walls see the same side. -/
theorem WallModel.agree_of_isSameOff (M : WallModel P v y la lb) (hc : c ≤ 1)
    (h : IsSameOff f U P Q) (hy : y ∉ U) {u : ℕ} {la' lb' : L 3}
    (M' : WallModel Q u y la' lb') {x : P.Space} (hx : 0 < x.1 v)
    (hxy : P.labelAt x = some ⟨2, y⟩) (hu : 0 < x.1 u) :
    Agree (fun w => M'.height (h.space w)) M.height x := by
  classical
  obtain ⟨φ, hsrc, hφ⟩ := M.exists_chart (half_pos hx)
  have hV : {w : P.Space | 0 < w.1 v ∧ 0 < w.1 u} ∈ 𝓝 x :=
    inter_mem ((isOpen_star _).mem_nhds hx) ((isOpen_star _).mem_nhds hu)
  refine Agree.of_frequently (φ := φ) (g := M.height) (fun w _ => by rw [hφ]; rfl)
    (by rw [hsrc]; exact half_lt_self hx) hV
    (M'.continuousOn_height.comp h.space.continuous.continuousOn fun w hw => hw.2)
    (fun w hw hne h0 => hne ((M.height_eq_zero_iff hw.1).2
      ((h.labelAt_iff hy w).1 ((M'.height_eq_zero_iff hw.2).1 h0)))) ?_
  rw [frequently_iff]
  intro s hs
  obtain ⟨p, ⟨hps, -, hpu⟩, hpv, -, hpy, hpc, -⟩ :=
    M.exists_top_near (R := P) (Homeomorph.refl _) (fun _ => rfl) hx hxy (inter_mem hs hV)
  refine ⟨p, hps, (M.height_eq_zero_iff hpv).2 hpy, ?_⟩
  set r := P.support p.1
  have hpy' : Q.label r = some ⟨2, y⟩ := (h.label_iff r y hy).2 hpy
  filter_upwards [eventually_support_subset p, (isOpen_star _).mem_nhds hpv,
    (isOpen_star _).mem_nhds hpu] with w hw hwv hwu hne
  obtain ⟨z, hz⟩ : ∃ z, P.labelAt w = some ⟨3, z⟩ := by
    rcases M.labelAt_coord w hwv with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
    · exact absurd h' hne
    · exact ⟨_, h'⟩
    · exact ⟨_, h'⟩
  obtain ⟨d, hd, hwd⟩ := WallModel.exists_eq_insert hpy hpc hw hz
  have hne' : M'.height (h.space w) ≠ 0 := fun h0 =>
    hne ((M.height_eq_zero_iff hwv).2 ((h.labelAt_iff hy w).1 ((M'.height_eq_zero_iff hwu).1 h0)))
  obtain ⟨z', hz'⟩ : ∃ z', Q.labelAt (h.space w) = some ⟨3, z'⟩ := by
    rcases M'.labelAt_coord (h.space w) hwu with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
    · exact absurd h' hne'
    · exact ⟨_, h'⟩
    · exact ⟨_, h'⟩
  have hvr : v ∈ r := (ne_zero_iff_mem_support p v).1 hpv.ne'
  have hur : u ∈ r := (ne_zero_iff_mem_support p u).1 hpu.ne'
  have hwd' : Q.support (h.space w).1 = insert d r := (h.support_eq w.1).trans hwd
  have k1 := M.coord_pos_iff hvr hpy hpc hc hd (z := z) (by rw [← hwd]; exact hz) hwd
  have k2 := M'.coord_pos_iff hur hpy' hpc hc hd (z := z') (by rw [← hwd']; exact hz') hwd'
  show 0 < M'.coord _ 0 ↔ 0 < M.coord w 0
  rw [k2, k1, sideSign_eq, sideSign_eq, h.orient_eq r (mem_faces.2 (by rw [show P.label r = _ from hpy]; rfl))
      (Or.inr ⟨y, hy, hpy⟩), h.orient_eq (insert d r) (hwd ▸ w.2.2.2.1)
      (Or.inl (by rw [Finset.card_insert_of_notMem hd]; simp only [r] at *; omega))]

/-- **Near a wall outside `U` the front sides are the same.** -/
theorem IsSameOff.eventually_mem_frontSet (h : IsSameOff f U P Q) (hc : c ≤ 1) (hy : y ∉ U)
    {x : P.Space} (hxy : P.labelAt x = some ⟨2, y⟩) (hP : ∃ v, 0 < x.1 v ∧ IsWallVertex P v)
    (hQ : ∃ u, 0 < x.1 u ∧ IsWallVertex Q u) :
    ∀ᶠ w in 𝓝 x, h.space w ∈ frontSet Q ↔ w ∈ frontSet P := by
  obtain ⟨v, hv, y₁, la, lb, ⟨M⟩⟩ := hP
  obtain ⟨u, hu, y₂, la', lb', ⟨M'⟩⟩ := hQ
  obtain rfl : y₁ = y := by
    rcases M.labelAt_coord x hv with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [hxy] at e <;> simp at e
    exact e.symm
  have hxy' := (h.labelAt_iff hy x).2 hxy
  obtain rfl : y₂ = y₁ := by
    rcases M'.labelAt_coord (h.space x) hu with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
      rw [hxy'] at e <;> simp at e
    exact e.symm
  filter_upwards [M.eventually_mem_frontSet_iff hc hv hxy, M.agree_of_isSameOff hc h hy M' hv hxy hu,
    h.space.continuous.continuousAt.eventually (M'.eventually_mem_frontSet_iff hc hu hxy'),
    (isOpen_star _).mem_nhds hv, (isOpen_star _).mem_nhds hu] with w h1 h2 h3 hwv hwu
  rw [h1, h3]
  by_cases h0 : M.height w = 0
  · have : M'.height (h.space w) = 0 :=
      (M'.height_eq_zero_iff hwu).2 ((h.labelAt_iff hy w).2 ((M.height_eq_zero_iff hwv).1 h0))
    simp [h0, this]
  · exact h2 h0

end FieldTheoryResults.RTDefect

end
