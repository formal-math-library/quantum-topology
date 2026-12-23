/-
Isotopies over one round disc between descending tangles have one map.
-/
import Canon.FoamCategories.Ball.Proofs.EventMaps
import Canon.FoamCategories.Ball.Proofs.MoveGenerators
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.FineExistence

/-!
# Stages over one disc

An isotopy that moves only points over one round disc, between steadily descending tangles there,
is an isotopy window.  Its column has exactly one local morphism, which is the stable value, so
every movie of the track has the map of this morphism.  If drawings of the two ends that agree
outside a disc and are placed alike there have a tangle map with the power of degree zero, that
map is, through comparisons, the map of every movie.

## Main results

* `FloerLinks.StageWindows.exists_loc`: the column of a stage has a local morphism.
* `FloerLinks.StageWindows.movieMap_eq_readMap`: it gives the map of every movie.
* `FloerLinks.StageWindows.exists_tangleMap`: where the diagrams of the ends agree outside the
  disc, it is that of a tangle map with the power of degree zero.
* `FloerLinks.StageWindows.movieMap_eq_homologyMap`: **so does the tangle map of one adapted
  pair of drawings**.
-/

noncomputable section

open CategoryTheory FoamCat Knot Set
open scoped Manifold ContDiff

namespace FloerLinks.StageWindows

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open Canon Canon.LinkCobordism LocalMaps

variable {N : ℕ}

section Column

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y : Canon.DrawnDiagram}

/-- Drawings that agree outside a disc and are placed alike there are adapted to every pair of
cuts of a resting column. -/
theorem sectionsAdapted_of_resting (hcol : T.IsColumn c r a b)
    (hrest : ∀ τ ∈ Icc a b, ∀ x, (x 0, x 1) ∉ Canon.openRoundDisc c r →
      ((x, τ) ∈ T.carrier ↔ x ∈ X.link.image))
    (K : T.ColumnCut c r a b X.drawing Y.drawing) {A : Drawn X.link} {B : Drawn Y.link}
    {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ} (hρ : 0 < ρ)
    (hagree : AgreeOutside A.diagram B.diagram (Canon.roundDisc o ρ) m)
    (hrimA : TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ))
    (hrimB : TouchesRimAtEnds B.diagram (Canon.roundDisc o ρ))
    (hA : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hB : B.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (heq : EqOn A.chart B.chart (interior (Canon.roundDisc o ρ))ᶜ) :
    SectionsAdapted K a b A B o ρ m := by
  obtain ⟨-, hspace, hcircle⟩ := K.motion_rigid hcol hrest
  have hr := radius_ne_zero_of_cut K
  have hfix : ∀ P, P ∉ Canon.openRoundDisc c r → B.chart (A.chart.symm P) = P := fun P hP => by
    rw [← heq (notMem_interior_symm hr hA hP), A.chart.apply_symm_apply]
  refine ⟨hρ, hagree, hrimA, hrimB, hA, hB, fun i => ?_, fun i => ?_⟩
  · rw [K.holeAt_start, ColumnCut.holeAt, Prod.map_fst, ColumnMotion.spaceAt_end, hspace]
    exact hfix _ (K.hole_notMem i.1 i.2)
  · have hq : K.circleAt b i = K.circle i := by
      rw [← hcircle i]
      exact congrArg (· '' K.circle i) K.motion.spaceAt_end
    rw [hq, ColumnCut.circleAt_start, image_image, image_image]
    exact image_congr fun x hx => hfix _ (circle_notMem_disc K i hx)

/-- Over a disc a descending tangle in general position descends steadily. -/
theorem isSteadilyDescendingOver_of_isGenericOver {t : ℝ} {n : ℕ}
    (h : T.IsDescendingOver t c r n) (hgen : T.IsGenericOver t univ) :
    T.IsSteadilyDescendingOver t c r n := by
  obtain ⟨m, closed, γ, hn, hγ⟩ := h
  refine ⟨m, closed, γ, hn, hγ, fun i s hs => .inl ?_⟩
  have hmem := hγ.cover.symm.subset (mem_iUnion.2 ⟨i, s, hs, rfl⟩)
  exact (hgen.1 _ ⟨hmem.1, rfl, mem_univ _⟩).2

/-- A regular column between descending tangles of arcs is an isotopy window. -/
theorem isIsotopyWindow_of_isColumn (hcol : T.IsColumn c r a b)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → ¬ T.IsCriticalPoint p)
    (ha : T.IsDescendingOver a c r 0) (hb : T.IsDescendingOver b c r 0) :
    T.IsIsotopyWindow c r a b where
  radius_pos := hcol.radius_pos
  lt := hcol.lt
  subset := hcol.subset
  regular_start p hp hpt _ := (hcol.generic_start.1 p ⟨hp, hpt, mem_univ _⟩).1
  regular_end p hp hpt _ := (hcol.generic_end.1 p ⟨hp, hpt, mem_univ _⟩).1
  rim_transverse := hcol.rim_transverse
  rim_injective := hcol.rim_injective
  regular p hp := hreg p hp.1 hp.2.2
  descending_start := isSteadilyDescendingOver_of_isGenericOver ha hcol.generic_start
  descending_end := isSteadilyDescendingOver_of_isGenericOver hb hcol.generic_end

end Column

variable (hd : ColumnRule.IsLawfulData (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.rel N))
  (he : ColumnRule.HasEventMaps (LocalMaps.obj N) (LocalMaps.loc N))
  (hc : ColumnRule.IsLocalClosed (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.locS N)
    (LocalMaps.rel N))

include hd he hc in
/-- **A resting column without critical points has a local morphism**: small columns of a fine
surface near compose to one. -/
theorem exists_loc {X Y : Canon.DrawnDiagram} {T : Canon.LinkCobordism X.link Y.link} {c : ℝ × ℝ}
    {r : ℝ} (hcol : T.IsColumn c r 0 1)
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ Canon.openRoundDisc c r →
      ((x, τ) ∈ T.carrier ↔ x ∈ X.link.image))
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc (0 : ℝ) 1 → shadowPoint p ∈ Canon.roundDisc c r →
      ¬ T.IsCriticalPoint p)
    (K : T.ColumnCut c r 0 1 X.drawing Y.drawing) :
    ∃ χ : obj N X ⟶ obj N Y, loc N K 0 χ := by
  obtain ⟨ε₁, hε₁, hreg'⟩ := exists_stable_regular (T := T) hcol.lt.le hreg
  obtain ⟨ε₂, hε₂, hnear⟩ := K.exists_nearby_motion hcol hrest
  obtain ⟨w, hw, hfirst⟩ := exists_shift_forall_isFine (fun _ : Unit => T)
    (fun _ => hcol.generic_start) (fun _ => hcol.generic_end) (lt_min hε₁ hε₂)
  obtain ⟨G, -, hcar, -, hfine⟩ := hfirst ()
  have hends : ∀ t ∈ ({0, 1} : Set ℝ), ∀ z, (z, t) ∈ G.carrier ↔ (z, t) ∈ T.carrier := by
    rintro t (rfl | rfl) z
    · exact Set.ext_iff.1 (G.slice_zero.1.trans T.slice_zero.1.symm) z
    · exact Set.ext_iff.1 (G.slice_one.1.trans T.slice_one.1.symm) z
  obtain ⟨hGcol, M, h₁, h₂, h₃⟩ := hnear w (hw.mono (min_le_right _ _)) G hcar hends
  have hGreg : ∀ p ∈ G.carrier, p.2 ∈ Icc (0 : ℝ) 1 → ¬ G.IsCriticalPoint p := fun p hp hpt => by
    by_cases hin : shadowPoint p ∈ Canon.openRoundDisc c r
    · exact hreg' w (hw.mono (min_le_left _ _)) G hcar 0 1
        (by simpa using hε₁.le) (by simpa using hε₁.le) p hp hpt (le_of_lt (α := ℝ) hin)
    · exact ((hGcol.generic_outside p.2 hpt).1 p ⟨hp, rfl, hin⟩).1
  obtain ⟨δ, hδ, hloc⟩ := ColumnRule.local_of_smallValue hd hc hfine hGcol G.slice_zero G.slice_one
    hGreg (K.withMotion M h₁ h₂ h₃)
  obtain ⟨χ, hχ⟩ := ColumnRule.hasSmallValues_theory hd he hfine δ 0 hδ 0 1 X Y zero_le_one
    (fun _ => subset_rfl) G.slice_zero G.slice_one
  exact ⟨χ, (loc_withMotion M h₁ h₂ h₃).1 (hloc χ hχ)⟩

variable {k : Type} [CommRing k] (hC : LocalMaps.HasComparisons N)
  (hW : LocalMaps.HasWindowRigidity N)
  (hwindow : ∀ ⦃X Y : Canon.DrawnDiagram⦄ (G G' : Canon.LinkCobordism X.link Y.link), G.IsFine →
    G'.IsFine → Canon.LinkCobordism.WindowStep G G' → ∀ φ φ',
      (EventValues.mapTheory N).HasValue G 0 X 1 Y φ →
      (EventValues.mapTheory N).HasValue G' 0 X 1 Y φ' → φ = φ')
  (hev : MovieUnique.HasEventValues k (EventValues.mapTheory N) (LocalMaps.read hC))

variable {X Y : DrawnLink} {S : Knot.LinkCobordism X.link Y.link}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
  {c : ℝ × ℝ} {r : ℝ}

/-- A resting track read with period one. -/
theorem mem_toSlab_iff_of_resting
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.openRoundDisc c r →
      ((x, τ) ∈ S.carrier ↔ x ∈ X.link.carrier))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 3))
    (hx : (x 0, x 1) ∉ Canon.openRoundDisc c r) :
    (x, τ) ∈ S.toSlab.carrier ↔ x ∈ (MovieUnique.placed X).link.image := by
  refine Iff.trans ⟨fun hz => (hrest τ hτ x hx).1 hz.1,
    fun hz => ⟨(hrest τ hτ x hx).2 hz, hτ.1, hτ.2⟩⟩ ?_
  exact (Set.ext_iff.1 (Knot.Link.image_toPeriodOne X.link) x).symm

include hd he hc hC hW hwindow hev in
/-- **Every movie of a stage has the map of every local morphism of its column**, of which there
is one. -/
theorem movieMap_eq_readMap (htr : IsTracedBy X Y S Φ) (hcol : S.toSlab.IsColumn c r 0 1)
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.openRoundDisc c r →
      ((x, τ) ∈ S.carrier ↔ x ∈ X.link.carrier))
    (h₀ : S.toSlab.IsDescendingOver 0 c r 0) (h₁ : S.toSlab.IsDescendingOver 1 c r 0)
    (K : S.toSlab.ColumnCut c r 0 1 (MovieUnique.placed X).drawing (MovieUnique.placed Y).drawing)
    {χ : LocalMaps.obj N (MovieUnique.placed X) ⟶ LocalMaps.obj N (MovieUnique.placed Y)}
    (hχ : LocalMaps.loc N K 0 χ) {φ : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
    (hφ : IsMovieMap N k X Y S φ) :
    φ = MovieUnique.readMap k (EventValues.mapTheory N) (LocalMaps.read hC) χ := by
  obtain ⟨hX, hY⟩ := EventValues.isSliceAt_ends zero_lt_one S.toSlab.isPart_self
  have hreg : ∀ p ∈ S.toSlab.carrier, p.2 ∈ Icc (0 : ℝ) 1 → ¬ S.toSlab.IsCriticalPoint p :=
    fun p hp hpt => EventValues.not_isCriticalPoint_of_isPart htr zero_lt_one
      S.toSlab.isPart_self hp hpt
  have hval : (EventValues.mapTheory N).IsStableValue S.toSlab 0 (MovieUnique.placed X) 1
      (MovieUnique.placed Y) χ :=
    ColumnRule.isStableValue_of_resting hd he hc hcol hX hY
      (fun τ hτ x hx => mem_toSlab_iff_of_resting hrest hτ x hx)
      (fun p hp hpt _ => hreg p hp hpt) K ⟨hχ, fun ψ hψ => eq_of_isRigidColumn hC hcol hX hY
        (hW hcol (isIsotopyWindow_of_isColumn hcol hreg h₀ h₁)
          (.inr ⟨rfl, rfl, fun τ hτ x hx => mem_toSlab_iff_of_resting hrest hτ x hx⟩) hX hY K)
          hψ hχ⟩
  obtain ⟨T, ψ, hT, hψ, hv⟩ := MovieUnique.exists_stableValue hev hφ
  rw [FurtherNotions.CobordismSign.sign_of_traced S _ htr.1 htr.2, one_smul] at hψ
  subst hψ
  have e : χ = ψ := MovieUnique.stableValue_eq (ColumnRule.isLawful_theory hd)
    (fun _ _ G hG => ColumnRule.hasSmallValues_theory hd he hG)
    (fun _ _ G hG => ColumnRule.columnsAbsorb_theory hd hc hG) hwindow
    (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hT) hval
    (hv T.toSlab 0 1 zero_lt_one subset_rfl T.toSlab.isPart_self)
  rw [← e]

omit [CommRing k] in
/-- A morphism that comparisons take to a chain map is that map read at the two diagrams. -/
theorem eq_pullMap {d : ℤ}
    {f : GradedChainMap N (ofDrawnLink X).diagram (ofDrawnLink Y).diagram d}
    {α : (drawn (MovieUnique.placed X)).kom N ⟶ (ofDrawnLink X).kom N}
    {β : (drawn (MovieUnique.placed Y)).kom N ⟶ (ofDrawnLink Y).kom N}
    {χ : LocalMaps.obj N (MovieUnique.placed X) ⟶ LocalMaps.obj N (MovieUnique.placed Y)}
    (hα : IsComparison (drawn (MovieUnique.placed X)) (ofDrawnLink X) α)
    (hβ : IsComparison (drawn (MovieUnique.placed Y)) (ofDrawnLink Y) β)
    (e : χ ≫ β = α ≫ FoamKom.homMk f) : χ = EventValues.pullMap hC (X := X) (Y := Y) f := by
  have hα' : α = (LocalMaps.read hC X).hom := hC.unique (MovieUnique.placed X).drawing.generic hα
    (isComparison_comparisonIso hC (MovieUnique.placed X).drawing.generic _ _)
  have hβ' : β = (LocalMaps.read hC Y).hom := hC.unique (MovieUnique.placed Y).drawing.generic hβ
    (isComparison_comparisonIso hC (MovieUnique.placed Y).drawing.generic _ _)
  subst hα' hβ'
  exact ((Iso.eq_comp_inv _).2 e).trans (Category.assoc _ _ _)

include hd he hc hC hW hwindow hev in
/-- **Where the diagrams of the ends agree outside the disc of a stage, the map of every movie is
that of a tangle map with the power of degree zero**, of degree `(1 - N) * 0` as tangle maps are. -/
theorem exists_tangleMap (htr : IsTracedBy X Y S Φ) (hcol : S.toSlab.IsColumn c r 0 1)
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.openRoundDisc c r →
      ((x, τ) ∈ S.carrier ↔ x ∈ X.link.carrier))
    (h₀ : S.toSlab.IsDescendingOver 0 c r 0) (h₁ : S.toSlab.IsDescendingOver 1 c r 0)
    {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ} (hρ : 0 < ρ)
    (hagree : AgreeOutside X.diagram Y.diagram (Canon.roundDisc o ρ) m)
    (hrimX : TouchesRimAtEnds X.diagram (Canon.roundDisc o ρ))
    (hrimY : TouchesRimAtEnds Y.diagram (Canon.roundDisc o ρ))
    (hX' : X.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hY' : Y.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (heq : EqOn X.chart Y.chart (interior (Canon.roundDisc o ρ))ᶜ) :
    ∃ f : GradedChainMap N X.diagram Y.diagram ((1 - (N : ℤ)) * 0),
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f ∧ IsPowerNormal 0 f ∧
        ∀ φ : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram, IsMovieMap N k X Y S φ →
          φ = f.homologyMap k := by
  obtain ⟨hX, hY⟩ := EventValues.isSliceAt_ends zero_lt_one S.toSlab.isPart_self
  obtain ⟨K⟩ := hcol.exists_columnCut hX hY (MovieUnique.placed X).drawing
    (MovieUnique.placed Y).drawing
  obtain ⟨χ, hχ⟩ := exists_loc (X := MovieUnique.placed X) (Y := MovieUnique.placed Y)
    (T := S.toSlab) hd he hc hcol
    (fun τ hτ x hx => mem_toSlab_iff_of_resting hrest hτ x hx)
    (fun p hp hpt _ => EventValues.not_isCriticalPoint_of_isPart htr zero_lt_one
      S.toSlab.isPart_self hp hpt) K
  obtain ⟨f, α, β, hf, hp, hα, hβ, e⟩ := (locS_ends hcol hX hY).2 hχ (ofDrawnLink X)
    (ofDrawnLink Y) o ρ m (sectionsAdapted_of_resting hcol
      (fun τ hτ x hx => mem_toSlab_iff_of_resting hrest hτ x hx) K hρ hagree hrimX hrimY hX' hY'
      heq)
  refine ⟨f, hf, hp, fun φ hφ => ?_⟩
  refine (movieMap_eq_readMap hd he hc hC hW hwindow hev htr hcol hrest h₀ h₁ K hχ hφ).trans ?_
  exact (congrArg _ (eq_pullMap hC hα hβ e)).trans
    (EventValues.readMap_pullMap hC (X := X) (Y := Y) f)

variable (hT : LocalMaps.HasTransport N)

include hd he hc hC hW hwindow hev hT in
/-- **A tangle map with the power of degree zero between drawings of the ends that agree outside
the disc of a stage gives, through comparisons, the map of every movie.** -/
theorem movieMap_eq_homologyMap (htr : IsTracedBy X Y S Φ) (hcol : S.toSlab.IsColumn c r 0 1)
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.openRoundDisc c r →
      ((x, τ) ∈ S.carrier ↔ x ∈ X.link.carrier))
    (h₀ : S.toSlab.IsDescendingOver 0 c r 0) (h₁ : S.toSlab.IsDescendingOver 1 c r 0)
    {A : Drawn (MovieUnique.placed X).link} {B : Drawn (MovieUnique.placed Y).link}
    {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ} (hρ : 0 < ρ)
    (hagree : AgreeOutside A.diagram B.diagram (Canon.roundDisc o ρ) m)
    (hrimA : TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ))
    (hrimB : TouchesRimAtEnds B.diagram (Canon.roundDisc o ρ))
    (hA : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hB : B.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (heq : EqOn A.chart B.chart (interior (Canon.roundDisc o ρ))ᶜ)
    {f : GradedChainMap N A.diagram B.diagram ((1 - (N : ℤ)) * 0)}
    (hf : TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f) (hp : IsPowerNormal 0 f)
    {α : (ofDrawnLink X).kom N ⟶ A.kom N} {β : (ofDrawnLink Y).kom N ⟶ B.kom N}
    (hα : IsComparison (ofDrawnLink X) A α) (hβ : IsComparison (ofDrawnLink Y) B β)
    {G : GradedChainMap N X.diagram Y.diagram 0}
    (hG : FoamKom.homMk (X := ⟨X.diagram⟩) (Y := ⟨Y.diagram⟩) G ≫ β = α ≫ FoamKom.homMk f)
    {φ : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (hφ : IsMovieMap N k X Y S φ) :
    φ = G.homologyMap k := by
  obtain ⟨hX, hY⟩ := EventValues.isSliceAt_ends zero_lt_one S.toSlab.isPart_self
  obtain ⟨K⟩ := hcol.exists_columnCut hX hY (MovieUnique.placed X).drawing
    (MovieUnique.placed Y).drawing
  have h : SectionsAdapted K 0 1 A B o ρ m := sectionsAdapted_of_resting hcol
    (fun τ hτ x hx => mem_toSlab_iff_of_resting hrest hτ x hx) K hρ hagree hrimA hrimB hA hB heq
  have hloc : LocalMaps.loc N K 0 (EventValues.pullMap hC G) := by
    refine loc_of_pair hT hcol hX hY h hf hp
      ((isComparison_comparisonIso hC (MovieUnique.placed X).drawing.generic _ _).trans hα)
      ((isComparison_comparisonIso hC (MovieUnique.placed Y).drawing.generic _ _).trans hβ) ?_
    simp only [EventValues.pullMap, LocalMaps.read, Category.assoc]
    erw [Iso.inv_hom_id_assoc, hG]
    rfl
  rw [movieMap_eq_readMap hd he hc hC hW hwindow hev htr hcol hrest h₀ h₁ K hloc hφ,
    EventValues.readMap_pullMap]

end FloerLinks.StageWindows

end
