/-
The events of fine surfaces have unique local maps, from generators, rigidity and transport.
-/
import Canon.FoamCategories.Ball.Proofs.EventValues
import Canon.FoamCategories.Ball.Proofs.LocalRigidity
import Canon.Lemmas.FloerLinks.TangleMaps.Carried

/-!
# Local maps at events

A pair of cuts has exactly one local morphism when in one adapted pair of drawings a tangle map of
the degree has the power of the root value, in one such pair the tangle maps are rigid, and tangle
maps are carried from one adapted pair to every other along comparisons.  So the small columns
about the events of fine surfaces have unique local maps once generators and rigidity are given
for Morse tangles and for the isotopy windows of moves, and the map of a round move is the one
local morphism of the columns about its disc.

## Main definitions

* `FloerLinks.LocalMaps.HasColumnGenerator`, `FloerLinks.LocalMaps.IsRigidColumn`: a pair
  of cuts has a tangle map of its degree and power; its tangle maps are told by the power.
* `FloerLinks.LocalMaps.HasMorseGenerators`, `HasMorseRigidity`, `HasMoveGenerators`,
  `HasWindowRigidity`: these for the columns about events.
* `FloerLinks.LocalMaps.HasRoundMovePairs`, `HasRoundMoveRigidity`: these for round moves.

## Main results

* `FloerLinks.LocalMaps.existsUnique_loc`: exactly one local morphism.
* `FloerLinks.LocalMaps.hasEventMaps`: the events have unique local maps.
* `FloerLinks.LocalMaps.hasMoveLocal`: round moves have their maps as local morphisms.
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

section Column

variable (N : ℕ) {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y : Canon.DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing) (d : ℤ)

/-- Some adapted drawings of the cuts have a tangle map of degree `(1 - N) d` with the power that
`d` fixes. -/
def HasColumnGenerator : Prop :=
  ∃ (A : Drawn X.link) (B : Drawn Y.link) (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ),
    SectionsAdapted K a b A B o ρ m ∧
    ∃ f : GradedChainMap N A.diagram B.diagram ((1 - (N : ℤ)) * d),
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f ∧ IsPowerNormal d f

/-- In some adapted drawings of the cuts the tangle maps of degree `(1 - N) d` are told by the
power of their root value. -/
def IsRigidColumn : Prop :=
  ∃ (A : Drawn X.link) (B : Drawn Y.link) (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ),
    SectionsAdapted K a b A B o ρ m ∧
    TangleMaps.IsRigidAt N A.diagram B.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * d)

end Column

/-- Columns with the tangles of a Morse event have generators. -/
def HasMorseGenerators (N : ℕ) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {d : ℤ}
    {X Y : Canon.DrawnDiagram}, T.IsColumn c r a b → T.HasMorseTangles c r a b d →
    T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
    ∀ K : T.ColumnCut c r a b X.drawing Y.drawing, HasColumnGenerator N K d

/-- Columns with the tangles of a Morse event are rigid. -/
def HasMorseRigidity (N : ℕ) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {d : ℤ}
    {X Y : Canon.DrawnDiagram}, T.IsColumn c r a b → T.HasMorseTangles c r a b d →
    T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
    ∀ K : T.ColumnCut c r a b X.drawing Y.drawing, IsRigidColumn N K d

/-- The small columns about a cusp, tangency or triple point of a fine surface have generators. -/
def HasMoveGenerators (N : ℕ) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {t a₀ b₀ s : ℝ}
    {F : Canon.CurveFamily},
    T.IsFine → t ∈ Icc (0 : ℝ) 1 → ¬ T.IsGenericOver t univ → T.IsSliceFamily a₀ b₀ F →
    s ∈ Ioo (0 : ℝ) 1 → a₀ + s * (b₀ - a₀) = t →
    ((∃ x, F.IsCuspAt s x) ∨ (∃ x y, F.IsTangencyAt s x y) ∨
      ∃ x y z, F.IsTripleAt s x y z) →
    ∃ δ₀ > 0, ∀ {x : ℝ × ℝ} {r a b : ℝ}, r < δ₀ → t - δ₀ < a → a < t → t < b → b < t + δ₀ →
      ¬ T.IsGenericOver t {x} → T.IsElementaryColumn x r a b 0 → T.IsIsotopyWindow x r a b →
      ∀ {X Y : Canon.DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
        ∀ K : T.ColumnCut x r a b X.drawing Y.drawing,
          (K.tangle K.discHole).MoveEquiv (K.tangle' K.discHole) → HasColumnGenerator N K 0

/-- Columns whose disc is an isotopy window are rigid in degree zero, on fine surfaces and where
the column takes all the time and the slices rest outside its open disc. -/
def HasWindowRigidity (N : ℕ) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y : Canon.DrawnDiagram}, T.IsColumn c r a b → T.IsIsotopyWindow c r a b →
    (T.IsFine ∨ a = 0 ∧ b = 1 ∧ ∀ τ ∈ Icc a b, ∀ x, (x 0, x 1) ∉ Canon.openRoundDisc c r →
      ((x, τ) ∈ T.carrier ↔ x ∈ X.link.image)) →
    T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
    ∀ K : T.ColumnCut c r a b X.drawing Y.drawing, IsRigidColumn N K 0

/-- In some adapted drawings of a column about the disc of a round move the map of the move is,
through comparisons, a tangle map with the power of degree zero. -/
def HasRoundMovePairs (N : ℕ) : Prop :=
  ∀ (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link) (U : Set (ℝ × ℝ))
    (F : GradedChainMap N X.diagram Y.diagram 0) (c : ℝ × ℝ) (r₀ r₁ : ℝ),
    EventValues.IsRoundMove X Y E U F c r₀ r₁ →
    ∀ {L₀ L₁ : Canon.Link} (G : Canon.LinkCobordism L₀ L₁) {r a b : ℝ}
      (K : G.ColumnCut c r a b (MovieUnique.placed X).drawing (MovieUnique.placed Y).drawing),
      r ∈ Ioo r₀ r₁ → G.IsColumn c r a b → E.toSlab.IsPart G a b →
      ∃ (A : Drawn (MovieUnique.placed X).link) (B : Drawn (MovieUnique.placed Y).link)
        (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ), SectionsAdapted K a b A B o ρ m ∧
        ∃ (f : GradedChainMap N A.diagram B.diagram ((1 - (N : ℤ)) * 0))
          (α : (ofDrawnLink X).kom N ⟶ A.kom N) (β : (ofDrawnLink Y).kom N ⟶ B.kom N),
          TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f ∧ IsPowerNormal 0 f ∧
            IsComparison (ofDrawnLink X) A α ∧ IsComparison (ofDrawnLink Y) B β ∧
            FoamKom.homMk (X := ⟨X.diagram⟩) (Y := ⟨Y.diagram⟩) F ≫ β = α ≫ FoamKom.homMk f

/-- The columns about the disc of a round move are rigid in degree zero. -/
def HasRoundMoveRigidity (N : ℕ) : Prop :=
  ∀ (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link) (U : Set (ℝ × ℝ))
    (F : GradedChainMap N X.diagram Y.diagram 0) (c : ℝ × ℝ) (r₀ r₁ : ℝ),
    EventValues.IsRoundMove X Y E U F c r₀ r₁ →
    ∀ {L₀ L₁ : Canon.Link} (G : Canon.LinkCobordism L₀ L₁) {r a b : ℝ}
      (K : G.ColumnCut c r a b (MovieUnique.placed X).drawing (MovieUnique.placed Y).drawing),
      r ∈ Ioo r₀ r₁ → G.IsColumn c r a b → E.toSlab.IsPart G a b → IsRigidColumn N K 0

section Unique

variable {N : ℕ} {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {d : ℤ}

/-- What is read through comparisons from a tangle map between one pair of adapted drawings is
local. -/
theorem loc_of_pair (hT : HasTransport N) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) {A : Drawn X.link} {B : Drawn Y.link}
    {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ} (h : SectionsAdapted K a b A B o ρ m)
    {f : GradedChainMap N A.diagram B.diagram ((1 - (N : ℤ)) * d)}
    (hf : TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f) (hp : IsPowerNormal d f)
    {α : (drawn X).kom N ⟶ A.kom N} {β : (drawn Y).kom N ⟶ B.kom N}
    (hα : IsComparison (drawn X) A α) (hβ : IsComparison (drawn Y) B β)
    {φ : obj N X ⟶ obj N Y} (e : φ ≫ β = α ≫ FoamKom.homMk f) : loc N K d φ := by
  exact (locS_ends hcol hX hY).1
    (hT (K.start hcol hX) (K.finish hcol hY) hcol hX h hf hp hα hβ e)

/-- A rigid column has at most one local morphism. -/
theorem eq_of_isRigidColumn (hC : HasComparisons N) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) (hR : IsRigidColumn N K d)
    {φ ψ : obj N X ⟶ obj N Y} (hφ : loc N K d φ) (hψ : loc N K d ψ) : φ = ψ := by
  obtain ⟨A, B, o, ρ, m, h, hrigid⟩ := hR
  exact isRigidSections_of_isRigidAt (S := K.start hcol hX) (S' := K.finish hcol hY) hC h hrigid
    φ ψ ((locS_ends hcol hX hY).2 hφ) ((locS_ends hcol hX hY).2 hψ)

/-- **A rigid column with a generator has exactly one local morphism.** -/
theorem existsUnique_loc (hC : HasComparisons N) (hT : HasTransport N)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hG : HasColumnGenerator N K d) (hR : IsRigidColumn N K d) : ∃! φ, loc N K d φ := by
  obtain ⟨A, B, o, ρ, m, h, f, hf, hp⟩ := hG
  obtain ⟨α, hα⟩ := hC.exists_comparison X.drawing.generic (drawn X) A
  let i := comparisonIso hC Y.drawing.generic (drawn Y) B
  have hloc : loc N K d (α ≫ FoamKom.homMk f ≫ i.inv) :=
    loc_of_pair hT hcol hX hY h hf hp hα
      (isComparison_comparisonIso hC Y.drawing.generic _ _) (by simp [i])
  exact ⟨_, hloc, fun ψ hψ => eq_of_isRigidColumn hC hcol hX hY hR hψ hloc⟩

end Unique

variable {N : ℕ}

/-- **The events of fine surfaces have unique local maps.** -/
theorem hasEventMaps (hC : HasComparisons N) (hT : HasTransport N) (hMG : HasMorseGenerators N)
    (hMR : HasMorseRigidity N) (hVG : HasMoveGenerators N) (hVR : HasWindowRigidity N) :
    ColumnRule.HasEventMaps (obj N) (loc N) where
  morse {L₀ L₁ T p} _ _ _ _ _ :=
    ⟨1, one_pos, fun {r a b d} _ _ _ _ _ hel htan {X Y} hX hY K =>
      existsUnique_loc hC hT hel.toIsColumn hX hY (hMG hel.toIsColumn htan hX hY K)
        (hMR hel.toIsColumn htan hX hY K)⟩
  move {L₀ L₁ T t a₀ b₀ s F} hfine ht hn hF hs hst hkind := by
    obtain ⟨δ, hδ, hgen⟩ := hVG hfine ht hn hF hs hst hkind
    exact ⟨δ, hδ, fun {x r a b} hr ha hat htb hb hx hel hwin {X Y} hX hY K hK =>
      existsUnique_loc hC hT hel.toIsColumn hX hY (hgen hr ha hat htb hb hx hel hwin hX hY K hK)
        (hVR hel.toIsColumn hwin (.inl hfine) hX hY K)⟩

/-- **Round moves have their maps as the local morphisms of the columns about their discs.** -/
theorem hasMoveLocal (hC : HasComparisons N) (hT : HasTransport N) (hP : HasRoundMovePairs N)
    (hR : HasRoundMoveRigidity N) : EventValues.HasMoveLocal hC := by
  intro X Y E U F c r₀ r₁ hmove L₀ L₁ G r a b K hr hcol hpart
  obtain ⟨hX, hY⟩ := EventValues.isSliceAt_ends hcol.lt hpart
  obtain ⟨A, B, o, ρ, m, h, f, α, β, hf, hp, hα, hβ, e⟩ := hP X Y E U F c r₀ r₁ hmove G K hr hcol
    hpart
  have hloc : loc N K 0 (EventValues.pullMap hC F) := by
    refine loc_of_pair hT hcol hX hY h hf hp
      ((isComparison_comparisonIso hC (MovieUnique.placed X).drawing.generic _ _).trans hα)
      ((isComparison_comparisonIso hC (MovieUnique.placed Y).drawing.generic _ _).trans hβ) ?_
    simp only [EventValues.pullMap, read, Category.assoc]
    erw [Iso.inv_hom_id_assoc, e]
    rfl
  exact ⟨hloc, fun ψ hψ => eq_of_isRigidColumn hC hcol hX hY
    (hR X Y E U F c r₀ r₁ hmove G K hr hcol hpart) hψ hloc⟩

end FloerLinks.LocalMaps

end
