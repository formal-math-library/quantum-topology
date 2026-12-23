/-
Flat events have their maps as stable values, through their decompositions into Morse events.
-/
import Canon.FoamCategories.Ball.Proofs.EventValues
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.RestingStep

/-!
# Values of flat events

A flat piece with one non-degenerate critical point over a round disc has its map as stable value
where that map is the only local morphism of the columns about the disc.  A flat event of any
shape has its map with its sign as stable value, where it is, up to isotopy, a sequence of planar
events and such pieces with that composite map.

## Main definitions

* `FloerLinks.EventValues.IsMorseEvent`: births, deaths and saddles over round discs.
* `FloerLinks.EventValues.HasMorseLocal`: their maps are the local morphisms.
* `FloerLinks.EventValues.IsMorseMovie`: sequences of planar events and these.
* `FloerLinks.EventValues.HasMorseDecomposition`: flat events are such sequences.

## Main results

* `FloerLinks.EventValues.hasStableMap_morse`, `FloerLinks.EventValues.hasStableMap_flat`.
-/

noncomputable section

open CategoryTheory Set FoamCat
open FurtherNotions.CobordismSign (sign)
open scoped Manifold

namespace FloerLinks.EventValues

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] (h : LocalMaps.HasComparisons N)

open Canon Canon.LinkCobordism in
/-- A birth or a death (`d = 1`) or a saddle (`d = -1`) over one round disc: the placements take
the disc at `o` of radius `ρ` onto that at `c` of radius `r`, over whose rim the links cross
cleanly, and agree outside; the map is a tangle map with the power of `d`; the cobordism rests
outside a smaller disc at `c`, and every column about the disc of radius `r` in which it runs has
a Morse window of that kind and the tangles of that event. -/
structure IsMorseEvent (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link) (o : ℝ × ℝ)
    (ρ : ℝ) (d : ℤ) (F : GradedChainMap N X.diagram Y.diagram ((1 - (N : ℤ)) * d)) (c : ℝ × ℝ)
    (r : ℝ) : Prop where
  radius_pos : 0 < ρ
  tangle : TangleMaps.IsTangleMap (Canon.roundDisc o ρ) X.diagram.numCrossings F
  power : LocalMaps.IsPowerNormal d F
  rim : TouchesRimAtEnds X.diagram (Canon.roundDisc o ρ)
  rim' : TouchesRimAtEnds Y.diagram (Canon.roundDisc o ρ)
  chart_disc : X.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r
  chart_eq : EqOn X.chart Y.chart (interior (Canon.roundDisc o ρ))ᶜ
  rest : ∃ s, 0 ≤ s ∧ s < r ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.roundDisc c s →
    ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)
  clean : X.link.toPeriodOne.HasCleanRim c r
  window : ∀ {L₀ L₁ : Canon.Link} (G : Canon.LinkCobordism L₀ L₁) {a b : ℝ},
    E.toSlab.IsPart G a b → G.IsColumn c r a b →
    G.IsMorseWindow c r a b ∧ G.HasMorseTangles c r a b d ∧
      ∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p

open Canon Canon.LinkCobordism in
/-- The map of a Morse event is the only local morphism of its degree of the columns about its
disc over which nothing further happens. -/
def HasMorseLocal : Prop :=
  ∀ (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link) (o : ℝ × ℝ) (ρ : ℝ) (d : ℤ)
    (F : GradedChainMap N X.diagram Y.diagram ((1 - (N : ℤ)) * d)) (c : ℝ × ℝ) (r : ℝ),
    IsMorseEvent X Y E o ρ d F c r →
    ∀ {L₀ L₁ : Canon.Link} (G : Canon.LinkCobordism L₀ L₁) {a b : ℝ}
      (K : G.ColumnCut c r a b (MovieUnique.placed X).drawing (MovieUnique.placed Y).drawing),
      G.IsColumn c r a b → E.toSlab.IsPart G a b →
      (mapTheory N).IsColumnMap K d (pullMap h F)

variable (N k) in
/-- Sequences, up to isotopy, of planar events and Morse events, with their maps. -/
inductive IsMorseMovie : (X Y : DrawnLink) → Knot.LinkCobordism X.link Y.link →
    (KhR N k X.diagram →ₗ[k] KhR N k Y.diagram) → Prop
  | planar {X Y : DrawnLink} {E S : Knot.LinkCobordism X.link Y.link}
      {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} :
      IsPlanarEvent N k X Y E f → S.IsotopicB E → IsMorseMovie X Y S f
  | morse {X Y : DrawnLink} {E S : Knot.LinkCobordism X.link Y.link} {o : ℝ × ℝ} {ρ : ℝ}
      {d : ℤ} {F : GradedChainMap N X.diagram Y.diagram ((1 - (N : ℤ)) * d)} {c : ℝ × ℝ} {r : ℝ} :
      IsMorseEvent X Y E o ρ d F c r → S.IsotopicB E →
      IsMorseMovie X Y S (F.homologyMap k)
  | comp {X Y Z : DrawnLink} {S₁ : Knot.LinkCobordism X.link Y.link}
      {S₂ : Knot.LinkCobordism Y.link Z.link} {S : Knot.LinkCobordism X.link Z.link}
      {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
      {g : KhR N k Y.diagram →ₗ[k] KhR N k Z.diagram} :
      IsMorseMovie X Y S₁ f → IsMorseMovie Y Z S₂ g → S.IsotopicB (S₁.stack S₂) →
      IsMorseMovie X Z S (g.comp f)

variable (N k) in
/-- Every flat event is, up to isotopy, a sequence of planar events and Morse events with the same
map up to the sign of the event. -/
def HasMorseDecomposition : Prop :=
  ∀ (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram), IsFlatEvent N k X Y E f →
    IsMorseMovie N k X Y E (sign E • f)

variable {h}

open Canon Canon.LinkCobordism in
/-- **Morse events have their maps as stable values.** -/
theorem hasStableMap_morse
    (hd : ColumnRule.IsLawfulData (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.rel N))
    (hm : HasMorseLocal h) {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link}
    {o : ℝ × ℝ} {ρ : ℝ} {d : ℤ}
    {F : GradedChainMap N X.diagram Y.diagram ((1 - (N : ℤ)) * d)} {c : ℝ × ℝ} {r : ℝ}
    (hev : IsMorseEvent X Y E o ρ d F c r) :
    MovieUnique.HasStableMap k (mapTheory N) (LocalMaps.read h) E (F.homologyMap k) := by
  refine ⟨E, pullMap h F, (Knot.LinkCobordism.SameFrames.refl E).isotopicB, readMap_pullMap h F,
    fun {L₀ L₁} G a b hab hsub hG => ?_⟩
  obtain ⟨hX, hY⟩ := isSliceAt_ends hab hG
  obtain ⟨r₀, hr₀, hlt, hrest₀⟩ := hev.rest
  have hsq : r₀ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hlt hr₀ two_ne_zero
  have hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ Canon.roundDisc c r₀ →
      ((x, t) ∈ G.carrier ↔ x ∈ (MovieUnique.placed X).link.image) := by
    intro t ht x hx
    have hs : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
    have hm := hG.mem_iff hab.ne (x := x) hs
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne'), add_sub_cancel] at hm
    refine hm.symm.trans ⟨fun hz => ?_, fun hz => ⟨(hrest₀ _ hs x hx).2 ?_, hs.1, hs.2⟩⟩
    · exact (Knot.Link.image_toPeriodOne X.link).superset ((hrest₀ _ hs x hx).1 hz.1)
    · exact (Knot.Link.image_toPeriodOne X.link).subset hz
  have hcol : G.IsColumn c r a b := isColumn_of_resting (hr₀.trans_lt hlt) hab hsub
    (isClosed_le (by fun_prop) continuous_const : IsClosed (Canon.roundDisc c r₀))
    (fun x hx => lt_of_le_of_lt (show (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ r₀ ^ 2 from hx) hsq)
    hrest (MovieUnique.placed X).drawing.generic
    (hX.isGenericOver_of_drawing (MovieUnique.placed X).drawing)
    (hY.isGenericOver_of_drawing (MovieUnique.placed Y).drawing) hev.clean
  obtain ⟨K⟩ := hcol.exists_columnCut hX hY (MovieUnique.placed X).drawing
    (MovieUnique.placed Y).drawing
  obtain ⟨hwin, -, hkind⟩ := hev.window G hG hcol
  refine (ColumnRule.isLawful_theory hd).isStableValue_of_morseWindow hcol hX hY
    (fun t ht x hx => hrest t ht x fun hin => hx (lt_of_le_of_lt
      (show (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 ≤ r₀ ^ 2 from hin) hsq)) hwin hkind
    (K := K) (hm X Y E o ρ d F c r hev G K hcol hG)

/-- **Flat events have their maps, with their signs, as stable values**, given their
decompositions. -/
theorem hasStableMap_flat
    (hd : ColumnRule.IsLawfulData (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.rel N))
    (hL : LocalMaps.HasLocalComparisons N) (hm : HasMorseLocal h) (hdec : HasMorseDecomposition N k)
    (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram) (hf : IsFlatEvent N k X Y E f) :
    MovieUnique.HasStableMap k (mapTheory N) (LocalMaps.read h) E (sign E • f) := by
  have hmov := hdec X Y E f hf
  generalize sign E • f = g at hmov ⊢
  clear hf f
  induction hmov with
  | planar he hS =>
    obtain ⟨S₀, φ, hS₀, hφ, hv⟩ := hasStableMap_planar hd hL he
    exact ⟨S₀, φ, hS.comp hS₀, hφ, hv⟩
  | morse he hS =>
    obtain ⟨S₀, φ, hS₀, hφ, hv⟩ := hasStableMap_morse (k := k) hd hm he
    exact ⟨S₀, φ, hS.comp hS₀, hφ, hv⟩
  | comp _ _ hS ih₁ ih₂ => exact ih₁.comp ih₂ hS

end FloerLinks.EventValues

end
