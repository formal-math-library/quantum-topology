/-
A column theory from maps that are local over the disc of a column and unique.
-/
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MoveTangles
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SmallColumns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.DiscValue
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.SmallValues
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnKinds
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.KindPairMap

/-!
# Column maps that are local and unique

Let morphisms local over the disc of a pair of cuts be given, in each degree, and likewise between
two sections of a pair of cuts, closed under composition and under passing to a larger disc.  The
morphisms of a pair of cuts are taken to be the local ones where there is exactly one.  Then small
columns over the time of an elementary column compose to its morphism, whatever lies over its
disc, and existence and uniqueness are asked only of the small columns about the events of fine
surfaces and of missed discs.

## Main definitions

* `FloerLinks.ColumnRule.theory`: the column theory of unique local morphisms.
* `FloerLinks.ColumnRule.IsLocalClosed`: closure of the local morphisms between sections.
* `FloerLinks.ColumnRule.HasEventMaps`: the events of fine surfaces have unique local maps.

## Main results

* `FloerLinks.ColumnRule.isLawful_theory`, `FloerLinks.ColumnRule.hasSmallValues_theory`,
  `FloerLinks.ColumnRule.columnsAbsorb_theory`.
* `FloerLinks.ColumnRule.exists_locS_of_isColumn`: values over a column are local.
-/

noncomputable section

open CategoryTheory Set

namespace FloerLinks.ColumnRule

open Canon Canon.LinkCobordism

/-- The type of morphisms allowed for pairs of cuts, in each degree. -/
abbrev CutMaps {C : Type*} [Category C] (obj : DrawnDiagram → C) : Type _ :=
  ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
    {X Y : DrawnDiagram}, T.ColumnCut centre radius a b X.drawing Y.drawing → ℤ →
      (obj X ⟶ obj Y) → Prop

/-- The type of morphisms allowed between two sections of a pair of cuts, in each degree. -/
abbrev SectionMaps {C : Type*} [Category C] (obj : DrawnDiagram → C) : Type _ :=
  ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
    {K : T.ColumnCut c r a b X.drawing Y.drawing} {s t : ℝ} {W W' : DrawnDiagram},
    K.Section s W → K.Section t W' → ℤ → (obj W ⟶ obj W') → Prop

/-- The type of morphisms allowed for relabellings. -/
abbrev RelabelMaps {C : Type*} [Category C] (obj : DrawnDiagram → C) : Type _ :=
  ∀ {X Y : DrawnDiagram}, X.diagram.Relabelling Y.diagram → (obj X ⟶ obj Y) → Prop

variable {C : Type*} [Category C] (obj : DrawnDiagram → C) (loc : CutMaps obj)
  (locS : SectionMaps obj) (rel : RelabelMaps obj)

/-- The column theory whose morphisms of a pair of cuts are its only local morphisms. -/
abbrev theory : ColumnTheory C where
  obj := obj
  IsColumnMap K d φ := loc K d φ ∧ ∀ ψ, loc K d ψ → ψ = φ
  IsRelabelMap := rel

/-- The laws of relabellings and the behaviour of local morphisms of cuts under motions and over
missed discs. -/
structure IsLawfulData : Prop where
  exists_relabel : ∀ {X Y : DrawnDiagram} (M : X.diagram.Relabelling Y.diagram), ∃ φ, rel M φ
  relabel_unique : ∀ {X Y : DrawnDiagram} {M : X.diagram.Relabelling Y.diagram}
    {φ ψ : obj X ⟶ obj Y}, rel M φ → rel M ψ → φ = ψ
  relabel_refl : ∀ {X : DrawnDiagram} {M : X.diagram.Relabelling X.diagram}
    {φ : obj X ⟶ obj X}, M.crossing = Equiv.refl _ → M.circle = Equiv.refl _ → rel M φ → φ = 𝟙 _
  relabel_comp : ∀ {X Y Z : DrawnDiagram} {M : X.diagram.Relabelling Y.diagram}
    {N : Y.diagram.Relabelling Z.diagram} {P : X.diagram.Relabelling Z.diagram}
    {φ : obj X ⟶ obj Y} {ψ : obj Y ⟶ obj Z},
      IsRedrawing X Y M → IsRedrawing Y Z N → (∀ c, P.crossing c = N.crossing (M.crossing c)) →
      (∀ z, P.circle z = N.circle (M.circle z)) → rel M φ → rel N ψ → rel P (φ ≫ ψ)
  loc_withMotion : ∀ {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {S : LinkCobordism K₀ K₁}
    {centre : ℝ × ℝ} {radius a b : ℝ} {X Y : DrawnDiagram}
    {K : T.ColumnCut centre radius a b X.drawing Y.drawing} {d : ℤ} {φ : obj X ⟶ obj Y}
    (N : S.ColumnMotion centre radius (0, 0) K.largeRadius a b)
    (hplane : ∀ x, N.planeMap (K.outside x) = K.motion.planeMap (K.outside x))
    (hspace : ∀ i j, N.spaceMap (K.hole i j).1 = K.motion.spaceMap (K.hole i j).1)
    (hcircle : ∀ j, N.spaceMap '' K.circle j = K.motion.spaceMap '' K.circle j),
      loc (K.withMotion N hplane hspace hcircle) d φ ↔ loc K d φ
  exists_missed : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
    {X Y : DrawnDiagram}, T.IsColumn centre radius a b → T.IsSliceAt a X.link →
      T.IsSliceAt b Y.link →
      (∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∉ roundDisc centre radius) →
      (∀ τ ∈ Icc a b, T.IsGenericOver τ univ) →
      ∀ K : T.ColumnCut centre radius a b X.drawing Y.drawing, ∃! φ, loc K 0 φ

/-- Local morphisms between sections are closed under composition with one of degree zero, changes
of drawing and passing from a disc inside or a missed one to that of the sections; between the two
ends they are those of the pair of cuts. -/
structure IsLocalClosed : Prop where
  comp : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {s t u : ℝ}
    {W W' W'' : DrawnDiagram} {S : K.Section s W} {S' : K.Section t W'} {S'' : K.Section u W''}
    {e e' : ℤ} {f : obj W ⟶ obj W'} {g : obj W' ⟶ obj W''},
    T.IsColumn c r a b → T.IsSliceAt a X.link → s ≤ t → t ≤ u → e = 0 ∨ e' = 0 →
      locS S S' e f → locS S' S'' e' g →
      locS S S'' (e + e') (f ≫ g)
  redraw : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {t : ℝ}
    {W W' : DrawnDiagram} (S : K.Section t W) (S' : K.Section t W')
    {M : W.diagram.Relabelling W'.diagram}, IsRedrawing W W' M → ∀ {g}, rel M g → locS S S' 0 g
  missed : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c c' : ℝ × ℝ} {r r' a b s t : ℝ}
    {X Y W W' : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} (S : K.Section s W)
    (S' : K.Section t W'), T.IsColumn c r a b → T.IsSliceAt a X.link → T.IsColumn c' r' s t →
    (∀ τ ∈ Icc s t, T.IsGenericOver τ univ) →
    ∀ (K' : T.ColumnCut c' r' s t W.drawing W'.drawing),
    (∀ p ∈ T.carrier, p.2 ∈ Icc s t → shadowPoint p ∉ roundDisc c' r') →
    ∀ {g}, loc K' 0 g → locS S S' 0 g
  shrink : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c c' : ℝ × ℝ} {r r' a b s t : ℝ}
    {d : ℤ} {X Y W W' : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing}
    (S : K.Section s W) (S' : K.Section t W'), T.IsColumn c r a b → T.IsSliceAt a X.link →
    T.IsColumn c' r' s t → roundDisc c' r' ⊆ openRoundDisc c r →
    ∀ (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) {g}, loc K' d g → locS S S' d g
  ends : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) {d : ℤ} {g : obj X ⟶ obj Y},
    locS (K.start hcol hX) (K.finish hcol hY) d g → loc K d g

/-- About every event of a fine surface the small enough columns have exactly one local morphism:
about a non-degenerate critical point, with the tangles of a Morse event, and about a cusp, tangency
or triple point, isotopy windows whose tangles are joined by moves. -/
structure HasEventMaps : Prop where
  morse : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : SpaceTime}, T.IsFine →
    T.IsNondegenerateCriticalPoint p → T.HasNoVerticalTangent p →
    (∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p) →
    T.IsGenericOver p.2 {shadowPoint p}ᶜ →
    ∃ δ₀ > 0, ∀ {r a b : ℝ} {d : ℤ}, r < δ₀ → p.2 - δ₀ < a → a < p.2 → p.2 < b → b < p.2 + δ₀ →
      T.IsElementaryColumn (shadowPoint p) r a b d →
      T.HasMorseTangles (shadowPoint p) r a b d →
      ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
        ∀ K : T.ColumnCut (shadowPoint p) r a b X.drawing Y.drawing, ∃! φ, loc K d φ
  move : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {t a₀ b₀ s : ℝ} {F : CurveFamily},
    T.IsFine → t ∈ Icc (0 : ℝ) 1 → ¬ T.IsGenericOver t univ → T.IsSliceFamily a₀ b₀ F →
    s ∈ Ioo (0 : ℝ) 1 → a₀ + s * (b₀ - a₀) = t →
    ((∃ x, F.IsCuspAt s x) ∨ (∃ x y, F.IsTangencyAt s x y) ∨
      ∃ x y z, F.IsTripleAt s x y z) →
    ∃ δ₀ > 0, ∀ {x : ℝ × ℝ} {r a b : ℝ}, r < δ₀ → t - δ₀ < a → a < t → t < b → b < t + δ₀ →
      ¬ T.IsGenericOver t {x} → T.IsElementaryColumn x r a b 0 → T.IsIsotopyWindow x r a b →
      ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
        ∀ K : T.ColumnCut x r a b X.drawing Y.drawing,
          (K.tangle K.discHole).MoveEquiv (K.tangle' K.discHole) → ∃! φ, loc K 0 φ

variable {obj loc locS rel}

/-- The theory is lawful. -/
theorem isLawful_theory (h : IsLawfulData obj loc rel) : (theory obj loc rel).IsLawful where
  exists_relabel := h.exists_relabel
  relabel_unique := h.relabel_unique
  relabel_refl := h.relabel_refl
  relabel_comp := h.relabel_comp
  withMotion N hplane hspace hcircle hφ :=
    ⟨(h.loc_withMotion N hplane hspace hcircle).2 hφ.1,
      fun ψ hψ => hφ.2 ψ ((h.loc_withMotion N hplane hspace hcircle).1 hψ)⟩
  exists_missed hcol ha hb hout hgen K :=
    let ⟨φ, hφ, hu⟩ := h.exists_missed hcol ha hb hout hgen K
    ⟨φ, hφ, hu⟩

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- **Fine surfaces have values by arbitrarily small columns.** -/
theorem hasSmallValues_theory (h : IsLawfulData obj loc rel) (he : HasEventMaps obj loc)
    (hT : T.IsFine) : (theory obj loc rel).HasSmallValues T :=
  ColumnTheory.hasSmallValues_of_isFine (isLawful_theory h) hT fun t ht hev δ hδ => by
    rcases hT.event t ht hev with ⟨p, rfl, hp, hv, halone, hgen⟩ |
      ⟨a₀, b₀, F, s, hF, hs, hst, hkind⟩
    · obtain ⟨δ₁, hδ₁, htangles⟩ := exists_morseColumn_tangles hp hv halone
      obtain ⟨δ₂, hδ₂, hmaps⟩ := he.morse hT hp hv halone hgen
      set δ₀ := min δ (min (δ₁ / 2) δ₂)
      obtain ⟨r, a, b, d, hr, h₁, h₂, h₃, h₄, hel⟩ :=
        hT.exists_morseTangleColumn hp hgen (δ := δ₀) (lt_min hδ (lt_min (half_pos hδ₁) hδ₂))
      have l₀ : δ₀ ≤ δ := min_le_left _ _
      have l₁ : δ₀ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have l₂ : δ₀ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
      have hnot : ¬ T.IsGenericOver p.2 {shadowPoint p} := fun h' =>
        ((Set.union_compl_self {shadowPoint p} ▸ h'.union hgen).1 p ⟨hp.1.1, rfl, trivial⟩).1 hp.1
      refine ⟨_, r, a, b, d, by linarith, by linarith, h₂, h₃, by linarith, hnot, hel,
        fun {X Y} hX hY K => ?_⟩
      obtain ⟨φ, hφ, hu⟩ := hmaps (by linarith) (by linarith) h₂ h₃ (by linarith) hel
        (fun {X Y} hX hY K => htangles hel (by linarith) (by linarith) ⟨h₂, h₃⟩ hX hY K) hX hY K
      exact ⟨φ, hφ, hu⟩
    · obtain ⟨δ₂, hδ₂, hmaps⟩ := he.move hT ht hev hF hs hst hkind
      obtain ⟨x, r, a, b, hr, h₁, h₂, h₃, h₄, hx, hel, hwin, hmoves⟩ :=
        hT.exists_moveTangleColumn ht hev hF hs hst hkind (lt_min hδ hδ₂)
      have l₀ := min_le_left δ δ₂
      have l₂ := min_le_right δ δ₂
      refine ⟨x, r, a, b, 0, by linarith, by linarith, h₂, h₃, by linarith, hx, hel,
        fun {X Y} hX hY K => ?_⟩
      obtain ⟨φ, hφ, hu⟩ := hmaps (by linarith) (by linarith) h₂ h₃ (by linarith) hx hel hwin hX hY
        K (hmoves hX hY K)
      exact ⟨φ, hφ, hu⟩

/-- Of two times that follow one another, one passes no critical point where at most one is
passed in all and none in between. -/
theorem eq_zero_or_of_hasLocalDegree {c : ℝ × ℝ} {r a b u v w : ℝ} {d e e' : ℤ}
    (h : T.HasLocalDegree d c r u v e) (h' : T.HasLocalDegree d c r v w e')
    (hone : ∀ p ∈ T.columnPiece c r a b, ∀ q ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q)
    (hmid : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p → p.2 ≠ v)
    (hau : a ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwb : w ≤ b) : e = 0 ∨ e' = 0 := by
  rcases h with ⟨-, he⟩ | ⟨⟨p, hp, hpc⟩, -⟩
  · exact .inl he
  rcases h' with ⟨-, he⟩ | ⟨⟨q, hq, hqc⟩, -⟩
  · exact .inr he
  have hp' : p ∈ T.columnPiece c r a b :=
    ⟨hp.1, hp.2.1, hau.trans hp.2.2.1, hp.2.2.2.trans (hvw.trans hwb)⟩
  obtain rfl := hone p hp' q
    ⟨hq.1, hq.2.1, (hau.trans huv).trans hq.2.2.1, hq.2.2.2.trans hwb⟩ hpc hqc
  exact absurd (le_antisymm hp.2.2.2 hq.2.2.1) (hmid p hp' hpc)

/-- **Values over a column are local.** Over a column with at most one critical point, of degree
`d`, composites of small columns are local of the degree that is passed. -/
theorem exists_locS_of_isColumn (h : IsLawfulData obj loc rel)
    (hc : IsLocalClosed obj loc locS rel) (hT : T.IsFine) {c : ℝ × ℝ} {r a b : ℝ} {d : ℤ}
    (hcol : T.IsColumn c r a b)
    (hone : ∀ p ∈ T.columnPiece c r a b, ∀ q ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q)
    (hdeg : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p)
    {X Y : DrawnDiagram} (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (K : T.ColumnCut c r a b X.drawing Y.drawing) :
    ∃ δ > 0, ∀ φ, (theory obj loc rel).HasValueWithin T (T.IsSmallColumn δ 0) a X b Y φ →
      ∃ e, T.HasLocalDegree d c r a b e ∧ locS (K.start hcol hX) (K.finish hcol hY) e φ := by
  obtain ⟨δ, hδ, hinner⟩ := hcol.exists_small_inner hT
  refine ⟨δ, hδ, fun φ hφ => ?_⟩
  -- the degree that is passed between two times of the column
  refine K.discInduction (Θ := theory obj loc rel) (isLawful_theory h) hcol hX hY
    (fun {s t _ _} S S' f => ∃ e, T.HasLocalDegree d c r s t e ∧ locS S S' e f)
    ?comp ?redraw ?missed ?step
    (fun {c' r' s t} hP hr' has htb => hinner hP hr' has htb) hφ
  case comp =>
    intro s t u W W' W'' S S' S'' f f' hst htu ⟨e, hk, hf⟩ ⟨e', hk', hf'⟩
    have hmid : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p → p.2 ≠ t :=
      fun p hp hpc hpt => (S'.isGenericOver.1 p ⟨hp.1, hpt, mem_univ _⟩).1 hpc
    exact ⟨e + e', hk.add hk' hone hmid S.time_mem.1 hst htu S''.time_mem.2, hc.comp hcol hX hst htu
      (eq_zero_or_of_hasLocalDegree hk hk' hone hmid S.time_mem.1 hst htu S''.time_mem.2) hf hf'⟩
  case redraw =>
    intro t W W' S S' M hM g hg
    exact ⟨0, .inl ⟨fun p hp hpc => (S.isGenericOver.1 p
      ⟨hp.1, le_antisymm hp.2.2.2 hp.2.2.1, mem_univ _⟩).1 hpc, rfl⟩, hc.redraw S S' hM hg⟩
  case missed =>
    intro s t c' r' W W' S S' hcol' hgen' K' hout g hg
    exact ⟨0, .inl ⟨fun p hp hpc => ((hgen' _ hp.2.2).1 p ⟨hp.1, rfl, mem_univ _⟩).1 hpc, rfl⟩,
      hc.missed S S' hcol hX hcol' hgen' K' hout hg.1⟩
  case step =>
    intro s t c' r' d' W W' S S' hP hel' hin K' g hg
    refine ⟨d', ?_, hc.shrink S S' hcol hX hel'.toIsColumn hin K' hg.1⟩
    by_cases hcrit : ∃ p ∈ T.carrier, p.2 ∈ Icc s t ∧ T.IsCriticalPoint p
    · obtain ⟨p, hp, hpt, hpc⟩ := hcrit
      have hpt' : p.2 ∈ Icc a b :=
        ⟨S.time_mem.1.trans hpt.1, hpt.2.trans S'.time_mem.2⟩
      have hp' := hcol.mem_columnPiece hpc hpt'
      refine .inr ⟨⟨p, ⟨hp, hp'.2.1, hpt⟩, hpc⟩, ?_⟩
      rcases hel'.kind with ⟨-, hI⟩ | ⟨-, hkind⟩
      · exact absurd hpc (hI.regular p (hel'.toIsColumn.mem_columnPiece hpc hpt))
      rcases hdeg p hp' hpc with ⟨rfl, h₁⟩ | ⟨rfl, h₁, h₁'⟩ <;>
        rcases hkind p (hel'.toIsColumn.mem_columnPiece hpc hpt) hpc with ⟨rfl, h₂⟩ | ⟨rfl, h₂, h₂'⟩
      exacts [rfl, (h₁.elim h₂ h₂').elim, (h₂.elim h₁ h₁').elim, rfl]
    · push Not at hcrit
      exact .inl ⟨fun p hp => hcrit p hp.1 hp.2.2, hel'.degree_eq_zero hcrit⟩

/-- Composites of small columns over the time of an elementary column are local of its degree. -/
theorem exists_loc_of_isElementaryColumn (h : IsLawfulData obj loc rel)
    (hc : IsLocalClosed obj loc locS rel) (hT : T.IsFine) {c : ℝ × ℝ} {r a b : ℝ} {d : ℤ}
    (hel : T.IsElementaryColumn c r a b d) {X Y : DrawnDiagram} (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link) (K : T.ColumnCut c r a b X.drawing Y.drawing) :
    ∃ δ > 0, ∀ φ, (theory obj loc rel).HasValueWithin T (T.IsSmallColumn δ 0) a X b Y φ →
      loc K d φ := by
  have hcol := hel.toIsColumn
  obtain ⟨δ, hδ, hlocal⟩ := exists_locS_of_isColumn h hc hT (d := d) hcol
    (fun p hp q hq hpc hqc => hel.critical_unique hpc hp.2.2 hqc hq.2.2)
    (fun p hp hpc => by
      rcases hel.kind with ⟨-, hI⟩ | ⟨-, hkind⟩
      exacts [absurd hpc (hI.regular p hp), hkind p hp hpc]) hX hY K
  refine ⟨δ, hδ, fun φ hφ => ?_⟩
  obtain ⟨e, ⟨hreg, rfl⟩ | ⟨-, rfl⟩, he⟩ := hlocal φ hφ
  · obtain rfl : d = 0 :=
      hel.degree_eq_zero fun p hp hpt hpc => hreg p (hcol.mem_columnPiece hpc hpt) hpc
    exact hc.ends hcol hX hY he
  · exact hc.ends hcol hX hY he

/-- **Small columns over the time of an elementary column compose to its morphism.** -/
theorem columnsAbsorb_theory (h : IsLawfulData obj loc rel) (hc : IsLocalClosed obj loc locS rel)
    (hT : T.IsFine) : (theory obj loc rel).ColumnsAbsorb T := by
  rintro c r a b d hel X Y hX hY K g ⟨-, huniq⟩
  obtain ⟨δ, hδ, hlocal⟩ := exists_loc_of_isElementaryColumn h hc hT hel hX hY K
  exact ⟨δ, hδ, 0, fun φ hφ => huniq φ (hlocal φ hφ)⟩

end FloerLinks.ColumnRule

end
