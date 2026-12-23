import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkFamily
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarShrinkNatural

/-!
# The families of the stages of a shrink are natural

The families of the stages do not depend on the chart, and those of a pullback along a map of
simplices, with stages and intervals compatible with it, are the families of the star along the
pulled back parameters.

## Main results

* `CobordismGeneral.Generation.isPlaced_blowPatches_pullback`.
* `CobordismGeneral.Generation.BirthChart.shrinkFamily_eq_reindex`: independence of the chart and
  naturality.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (gridOf IsPatchOf coordinateFrame coordinateValue)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.Generation

variable {j m N : ℕ} {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

section Pullback

variable {P P' R R' : Type} [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace R]
  [TopologicalSpace R'] [T2Space R] [T2Space R'] {S : BlowStage P R} {S' : BlowStage P' R'}
  (f : C(P', P)) (e : C(R', R))
  {φ : Coord (j + 2) × P → (Fin N → ℝ) × Coord (j + 2)} {F : Coord (j + 2) × P → ℝ}
  {dom : Set (Coord (j + 2) × P)} {colour : Fin m → Set (Coord (j + 2) × P)}
  {D : MovingGrid P k} {frame : Coord (j + 2) × R → Fin (j + 2) → Coord (j + 2)}

/-- **Pulled back along maps of the parameters, placed patches of stages stay placed.** -/
theorem isPlaced_blowPatches_pullback (hbase : ∀ w, f (S'.base w) = S.base (e w))
    (hshift : ∀ w, S'.shift w = S.shift (e w)) (hscale : ∀ w, S'.scale w = S.scale (e w))
    (hfactor : ∀ w, S'.factor w = S.factor (e w))
    (hA : (blowPatches p φ F S D dom colour frame).IsPlaced (D.comap S.base)) :
    (blowPatches p (fun q : Coord (j + 2) × P' ↦ φ (q.1, f q.2)) (fun q ↦ F (q.1, f q.2)) S'
      (D.comap f) {q | (q.1, f q.2) ∈ dom} (fun β ↦ {q | (q.1, f q.2) ∈ colour β})
      (fun z ↦ frame (z.1, e z.2))).IsPlaced ((D.comap f).comap S'.base) := by
  set A := blowPatches p φ F S D dom colour frame
  set A' := blowPatches p (fun q : Coord (j + 2) × P' ↦ φ (q.1, f q.2))
    (fun q ↦ F (q.1, f q.2)) S' (D.comap f) {q | (q.1, f q.2) ∈ dom}
    (fun β ↦ {q | (q.1, f q.2) ∈ colour β}) (fun z ↦ frame (z.1, e z.2))
  have hlift : ∀ z : Coord (j + 2) × R',
      S.lift (z.1, e z.2) = (z.1, f (S'.base z.2), S'.scale z.2, S'.factor z.2) := fun z ↦ by
    simp only [BlowStage.lift, hbase, hscale, hfactor]
  have hparam : ∀ β (z : Coord (j + 2) × R'), A'.param β z = A.param β (z.1, e z.2) := fun β z ↦ by
    change blowParam p (fun q : Coord (j + 2) × P' ↦ φ (q.1, f q.2)) (fun q ↦ F (q.1, f q.2)) S' z =
      blowParam p φ F S (z.1, e z.2)
    simp only [blowParam, BlowStage.lift, ← hbase, ← hshift, ← hscale, ← hfactor]
    rfl
  have hdom : ∀ β (z : Coord (j + 2) × R'), z ∈ A'.dom β ↔ (z.1, e z.2) ∈ A.dom β := fun β z ↦ by
    change _ ∈ blowSpan _ _ _ _ _ _ ∩ _ ↔ (z.1, e z.2) ∈ blowSpan _ _ _ _ _ _ ∩ _
    simp only [blowSpan, mem_inter_iff, mem_ofPred_eq, hlift, ← hbase, ← hscale]
    exact Iff.rfl
  have hspan : ∀ w : R', ((D.comap f).comap S'.base).span w = (D.comap S.base).span (e w) :=
    fun w ↦ by
      change D.span (f (S'.base w)) = D.span (S.base (e w))
      rw [hbase]
  have hc : Continuous fun z : Coord (j + 2) × R' ↦ (z.1, e z.2) := by fun_prop
  have hd : ∀ β, A'.dom β = (fun z : Coord (j + 2) × R' ↦ (z.1, e z.2)) ⁻¹' A.dom β :=
    fun β ↦ Set.ext (hdom β)
  have hp : ∀ β, A'.param β = fun z : Coord (j + 2) × R' ↦ A.param β (z.1, e z.2) :=
    fun β ↦ funext (hparam β)
  have hderiv : ∀ β (z : Coord (j + 2) × R') v, A'.deriv β z v = A.deriv β (z.1, e z.2) v :=
    fun β z v ↦ by
      change fibreDeriv (A'.param β) z v = _
      rw [hp]
      rfl
  refine
    { isOpen := fun β ↦ by rw [hd]; exact (hA.isOpen β).preimage hc
      smooth := fun β ↦ by
        rw [hd, hp]
        exact (hA.smooth β).pullback e.continuous
      continuousOn_frame := fun β ↦ by
        rw [hd]
        exact (hA.continuousOn_frame β).comp hc.continuousOn fun _ hz ↦ hz
      inj := fun {w i i' u u'} hu hu' h ↦ hA.inj ((hdom _ _).1 hu) ((hdom _ _).1 hu')
        ((hparam i (u, w)).symm.trans (h.trans (hparam i' (u', w))))
      injective_deriv := fun {β z} hz v v' h ↦ hA.injective_deriv ((hdom _ _).1 hz)
        ((hderiv β z v).symm.trans (h.trans (hderiv β z v')))
      frame_indep := fun hz ↦ hA.frame_indep ((hdom _ _).1 hz)
      mem_span := fun {β z} hz ↦ by
        change (A'.param β z).2 ∈ _
        rw [hspan, hparam]
        exact hA.mem_span ((hdom _ _).1 hz)
      proper := fun β K hK hKD ↦ by
        have h := hA.isCompact_comap_time e β hK fun q hq ↦ hspan q.2 ▸ hKD q hq
        convert h using 1
        ext z
        simp only [Patches.time, mem_ofPred_eq, hdom, hparam]
      bounded := fun β ↦ (hA.bounded β).subset (by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨(z.1, e z.2), (hdom _ _).1 hz, (congrArg Prod.fst (hparam β z)).symm⟩)
      regular := fun {β z} hz r l hl v ↦ ?_ }
  obtain ⟨x, hx⟩ := hA.regular (i := β) (q := (z.1, e z.2)) ((hdom _ _).1 hz) r l (by
    have hl' : (A'.param β z).2 r ∈ Icc (D.lo r l (f (S'.base z.2))) (D.hi r l (f (S'.base z.2))) :=
      hl
    rw [hparam, hbase] at hl'
    exact hl') v
  exact ⟨x, fun r' hr' ↦ by rw [hderiv]; exact hx r' hr'⟩

end Pullback

namespace BirthChart

variable {a a' b : SimplexCategory} {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  {τ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a'}
  (C : BirthChart p Q σ) (C' : BirthChart p Q τ)

/-- The pulled back chart has the whole preimage for domain. -/
theorem dom_reindex (f : b ⟶ a) :
    (C.reindex f).dom = {q | (q.1, Canon.TopologicalSimplex.map f q.2) ∈ C.dom} :=
  Set.ext fun q ↦ ⟨fun hq ↦ hq.1, fun hq ↦ ⟨hq, by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (C.isPatch.mem_inter hq).2
    refine mem_iUnion.2 ⟨β, (σ.family.mem_reindex_part_iff f).2 ?_⟩
    simpa [inclPoint_eq] using hβ⟩⟩

/-- A point of the pulled back family has the value of the point over it. -/
theorem value_eq_of_inclLinear_eq (f : a' ⟶ a)
    (C' : BirthChart p Q (σ.reindex some (fun _ ↦ OrderHom.id) f))
    {v v' : Coord (j + 2)} {s : Canon.TopologicalSimplex a'.len}
    (hv : (v, Canon.TopologicalSimplex.map f s) ∈ C.dom) (hv' : (v', s) ∈ C'.dom)
    (he : inclLinear (j + 2) C'.size (C'.map (v', s)) =
      inclLinear (j + 2) C.size (C.map (v, Canon.TopologicalSimplex.map f s))) :
    value (σ.reindex some (fun _ ↦ OrderHom.id) f) ⟨_, (C'.isPatch.mem_inter hv').2⟩ =
      value σ ⟨_, (C.isPatch.mem_inter hv).2⟩ :=
  ((Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f).value_eq _ _).trans
    (congrArg (value σ) (Subtype.ext (by simp only [inclPoint_eq, he])))

/-- A point of the pulled back family has the colour of the point over it. -/
theorem mem_part_reindex_iff_of_inclLinear_eq (f : a' ⟶ a)
    (C' : BirthChart p Q (σ.reindex some (fun _ ↦ OrderHom.id) f))
    {v v' : Coord (j + 2)} {s : Canon.TopologicalSimplex a'.len}
    (he : inclLinear (j + 2) C'.size (C'.map (v', s)) =
      inclLinear (j + 2) C.size (C.map (v, Canon.TopologicalSimplex.map f s))) (β : Fin m) :
    inclPoint C'.size (C'.map (v', s), s) ∈
        (σ.reindex some (fun _ ↦ OrderHom.id) f).family.part β ↔
      inclPoint C.size (C.map (v, Canon.TopologicalSimplex.map f s),
        Canon.TopologicalSimplex.map f s) ∈ σ.family.part β := by
  refine (σ.family.mem_reindex_part_iff f).trans ?_
  simp only [inclPoint_eq, he]

/-- **The families of the stages depend neither on the chart nor on pulling back**: those of a
chart of a pullback, with compatible stages and intervals, are those of the chart along the
composite parameters. -/
theorem shrinkFamily_eq_reindex (f : a' ⟶ a) (hτ : τ = σ.reindex some (fun _ ↦ OrderHom.id) f)
    {R R' : Type} [TopologicalSpace R] [T2Space R] [TopologicalSpace R'] [T2Space R']
    {S : BlowStage (Canon.TopologicalSimplex a.len) R}
    {S' : BlowStage (Canon.TopologicalSimplex a'.len) R'}
    {D : MovingGrid (Canon.TopologicalSimplex a.len) k}
    {D' : MovingGrid (Canon.TopologicalSimplex a'.len) k}
    (hS : (C.shrinkPatches S D).IsPlaced (D.comap S.base))
    (hS' : (C'.shrinkPatches S' D').IsPlaced (D'.comap S'.base))
    (e : C(R', R)) (hD : D' = D.comap (Canon.TopologicalSimplex.map f))
    (hbase : ∀ w, Canon.TopologicalSimplex.map f (S'.base w) = S.base (e w))
    (hshift : ∀ w, S'.shift w = S.shift (e w)) (hscale : ∀ w, S'.scale w = S.scale (e w))
    (hfactor : ∀ w, S'.factor w = S.factor (e w))
    (g : C(Canon.TopologicalSimplex b.len, R')) :
    C'.shrinkFamily hS' g = C.shrinkFamily hS (e.comp g) := by
  subst hτ hD
  set f' : C(Canon.TopologicalSimplex a'.len, Canon.TopologicalSimplex a.len) :=
    Canon.TopologicalSimplex.map f
  set φ : Coord (j + 2) × Canon.TopologicalSimplex a'.len →
      (Fin C.size → ℝ) × Coord (j + 2) := fun q ↦ C.map (q.1, f' q.2)
  set dom : Set (Coord (j + 2) × Canon.TopologicalSimplex a'.len) := {q | (q.1, f' q.2) ∈ C.dom}
  set K : Coord (j + 2) × Canon.TopologicalSimplex a'.len → Fin (j + 2) → Coord (j + 2) :=
    fun q ↦ coordinateFrame σ C.map (q.1, f' q.2)
  set L : Coord (j + 2) × Canon.TopologicalSimplex a'.len → Fin (j + 2) → Coord (j + 2) :=
    fun q ↦ (coordinateValue σ C.map (q.1, f' q.2)).2
  have hc : Continuous fun q : Coord (j + 2) × Canon.TopologicalSimplex a'.len ↦
      (q.1, f' q.2) := by fun_prop
  have hdomr : (C.reindex f).dom = dom := C.dom_reindex f
  have hφ : IsPatchOf (σ.reindex some (fun _ ↦ OrderHom.id) f).family.total univ dom φ :=
    hdomr ▸ (C.reindex f).isPatch
  have hA₀ := isPlaced_blowPatches_pullback (S' := S') f' e hbase hshift hscale hfactor hS
  have hK : ContinuousOn K dom :=
    C.isPatch.continuousOn_frame.comp hc.continuousOn fun _ hq ↦ hq
  have haxis : IsAxisPatch p (gridOf (σ.reindex some (fun _ ↦ OrderHom.id) f).family.intervals)
      dom (fun q ↦ (φ q).2)
      (fun q ↦ C.func (q.1, f' q.2)) := hdomr ▸ (C.reindex f).isAxisPatch
  have htag : ∀ β : Fin m, ContinuousOn
      (fun z : Coord (j + 2) × R' ↦ L (axisScale p (S'.scale z.2) z.1, S'.base z.2))
      ((blowPatches p φ (fun q ↦ C.func (q.1, f' q.2)) S' (D.comap f') dom
        (fun γ ↦ {q | (q.1, f' q.2) ∈ C.colourSet γ})
        (fun z ↦ C.shrinkFrame S (z.1, e z.2))).dom β) := fun β ↦
    ((continuous_snd.comp_continuousOn C.isPatch.continuousOn_coordinateValue).comp
      hc.continuousOn fun _ hq ↦ hq).comp continuous_scaledPoint.continuousOn
        fun _ hz ↦ hz.1.1.2
  have key : Sites.labelled hA₀ htag g = C'.shrinkFamily hS' g := by
    refine labelled_blowPatches_eq haxis C'.isAxisPatch hφ.smooth C'.isPatch.smooth
      hφ.injective_fibreDeriv C'.isPatch.injective_fibreDeriv (fun s ↦ ?_) (fun s ↦ ?_) hK
      C'.isPatch.continuousOn_frame (L := L)
      (L' := fun q ↦ (coordinateValue (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map q).2)
      (fun v v' s hv hv' he i ↦ ?_) (fun v v' s hv hv' he ↦ ?_) (fun v v' s hv hv' he β ↦ ?_)
      (fun z ↦ ?_) (fun z ↦ rfl) hA₀ hS' htag _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) g
    · obtain ⟨ψ, hψ⟩ := (C.reindex f).exists_isMemberChange C' s
      exact ⟨ψ, hdomr ▸ hψ⟩
    · obtain ⟨ψ, hψ⟩ := C'.exists_isMemberChange (C.reindex f) s
      exact ⟨ψ, hdomr ▸ hψ⟩
    · rw [C'.isPatch.fibreDeriv_frame hv', C.value_eq_of_inclLinear_eq f C' hv hv' he]
      exact (C.isPatch.fibreDeriv_frame (q := (v, f' s)) hv i).symm
    · change (coordinateValue (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (v', s)).2 =
        (coordinateValue σ C.map (v, f' s)).2
      rw [C'.isPatch.coordinateValue_eq hv', C.isPatch.coordinateValue_eq (q := (v, f' s)) hv,
        C.value_eq_of_inclLinear_eq f C' hv hv' he]
    · have hiff := C.mem_part_reindex_iff_of_inclLinear_eq f C' he β
      exact ⟨fun h ↦ ⟨hv, hiff.1 h.2⟩, fun h ↦ ⟨hv', hiff.2 h.2⟩⟩
    · show C.shrinkFrame S (z.1, e z.2) = _
      simp only [shrinkFrame, ← hbase, ← hscale]
      rfl
  refine key.symm.trans (Sites.labelled_congr_point hA₀ htag g hS (C.continuousOn_shrinkTag S D)
    (e.comp g) (Equiv.refl _) (fun _ ↦ rfl) (fun β u s ↦ ?_) ?_ (fun β u s _ ↦ ?_)
    (fun β u s _ ↦ rfl) fun β u s _ ↦ ?_)
  · change _ ∈ blowSpan _ _ _ _ _ _ ∩ _ ↔ (u, g s) ∈ blowSpan _ _ _ _ _ _ ∩ _
    simp only [blowSpan, mem_inter_iff, mem_ofPred_eq, BlowStage.lift, Equiv.refl_apply,
      ContinuousMap.comp_apply, ← hbase, ← hscale, ← hfactor]
    exact Iff.rfl
  · show ((D.comap f').comap S'.base).grid g = (D.comap S.base).grid (e.comp g)
    have hb : (⟨_, f'.continuous.comp S'.base.continuous⟩ :
        C(R', Canon.TopologicalSimplex a.len)) = S.base.comp e := ContinuousMap.ext hbase
    exact congrArg (fun c ↦ (D.comap c).grid g) hb
  · change inclLinear (j + 2) _ (blowParam p C.map C.func S (u, e (g s))) =
      inclLinear (j + 2) _ (blowParam p φ (fun q ↦ C.func (q.1, f' q.2)) S' (u, g s))
    simp only [blowParam, BlowStage.lift, ← hbase, ← hshift, ← hscale, ← hfactor]
    rfl
  · change (coordinateValue σ C.map
      (axisScale p (S.scale (e (g s))) u, S.base (e (g s)))).2 = _
    rw [← hbase, ← hscale]

end BirthChart

end CobordismGeneral.Generation
