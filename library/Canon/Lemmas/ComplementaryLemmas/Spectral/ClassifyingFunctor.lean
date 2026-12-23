/-
Functors to spaces that classify left fibrations with essentially small fibres.
-/
import Canon.Lemmas.ComplementaryLemmas.Spectral.MinimalLeftFibration
import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.LanglandsSpectral.SL.LocallySmallPoints
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingUnique
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowFibre

/-!
# Left fibrations with essentially small fibres are classified by functors to spaces

A left fibration over an infinity-category whose fibres are equivalent to small spaces is
classified by a functor to spaces. Its minimal subfibration is equivalent to it and has small sets
of simplices over each simplex of the base, as there is a small set of classes of homotopy of lifts
of a simplex relative to its boundary.

See more: Lurie, *Higher topos theory*, Corollary 3.3.2.8 and Section 5.1.3.

## Main results

* `ComplementaryLemmas.LeftFibration.exists_isClassifiedBySpaces`
* `ComplementaryLemmas.LeftFibration.exists_isClassifiedBySpaces_twistedDiagonal`: mapping spaces as a
  functor of two variables.
* `ComplementaryLemmas.LeftFibration.exists_isClassifiedBySpaces_forget`: the functor an object
  corepresents.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite SSet
open InfinityCat

noncomputable section

namespace ComplementaryLemmas.LeftFibration

variable {X T : SSet.{u}} {p : X ⟶ T}

/-- A homotopy in the domain of a map, relative to the boundary of a simplex and constant in the
target, is a homotopy over the target. -/
theorem homotopicRel_of_relHomotopic {Y : SSet.{u}} {q : Y ⟶ X} {n : ℕ} {a b : Δ[n] ⟶ Y}
    {H : Δ[n] ⊗ Δ[1] ⟶ Y} (h₀ : ι₀ ≫ H = a) (h₁ : ι₁ ≫ H = b)
    (hA : ∂Δ[n].ι ▷ Δ[1] ≫ H = fst _ _ ≫ ∂Δ[n].ι ≫ a) (hB : H ≫ q ≫ p = fst _ _ ≫ a ≫ q ≫ p) :
    HomotopicRel p ∂Δ[n] (a ≫ q) (b ≫ q) :=
  ⟨H ≫ q, by rw [reassoc_of% h₀], by rw [reassoc_of% h₁], by rw [reassoc_of% hA],
    by simpa only [Category.assoc] using hB⟩

/-- Over a simplex of the base of a left fibration with essentially small fibres, a small set of
simplices meets each class of homotopy of lifts that extend a given lift of the boundary. -/
theorem exists_small_homotopicRel (hp : leftFibrations p)
    (hs : ∀ t : T _⦋0⦌, HasSmallCells.{w} (fibre p t : SSet.{u})) {n : ℕ} (t : Δ[n] ⟶ T)
    (σ : (∂Δ[n] : SSet.{u}) ⟶ X) :
    ∃ R : Set (Δ[n] ⟶ X), Small.{w} R ∧
      ∀ a : Δ[n] ⟶ X, ∂Δ[n].ι ≫ a = σ → a ≫ p = t → ∃ r ∈ R, HomotopicRel p ∂Δ[n] a r := by
  by_cases hne : ∃ a : Δ[n] ⟶ X, ∂Δ[n].ι ≫ a = σ ∧ a ≫ p = t
  swap
  · exact ⟨∅, inferInstance, fun a ha ha' => (hne ⟨a, ha, ha'⟩).elim⟩
  obtain ⟨a₀, h₀, h₀'⟩ := hne
  obtain _ | n := n
  · obtain ⟨t, rfl⟩ : ∃ t₀, t = SSet.const t₀ :=
      ⟨SSet.yonedaEquiv t, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm⟩
    have hr (a : Δ[0] ⟶ X) (ha : a ≫ p = SSet.const t) : Subcomplex.range a ≤ fibre p t :=
      range_le_fibre _ _ _ ha
    obtain ⟨R, hR, -, hcov⟩ := hs t 0 (∂Δ[0].ι ≫ Subcomplex.lift a₀ (hr a₀ h₀'))
    refine ⟨(· ≫ (fibre p t).ι) '' R, small_image _ _, fun a ha ha' => ?_⟩
    obtain ⟨r, hrR, H, H₀, H₁, HA⟩ := hcov (Subcomplex.lift a (hr a ha')) boundary.hom_ext₀
    refine ⟨_, ⟨r, hrR, rfl⟩, ?_⟩
    have := homotopicRel_of_relHomotopic (p := p) (q := (fibre p t).ι) H₀ H₁ HA (by
      rw [fibre_ι_comp, comp_const, comp_const, comp_const])
    rwa [Subcomplex.lift_ι] at this
  have sq := IsPullback.of_hasPullback p t
  have hq : leftFibrations (pullback.snd p t) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) sq hp
  have := hq.innerFibration
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} (n + 1)
  have := quasicategory_of_innerFibration (pullback.snd p t)
  have hfib (s : (Δ[n + 1] : SSet.{u}) _⦋0⦌) :
      HasSmallFillers.{w} (fibre (pullback.snd p t) s : SSet.{u}) := fun m =>
    LanglandsSpectral.hasSmallCells_of_iso (fibreIsoOfIsPullback sq s) (hs _) (m + 1)
  have hP := (leftFibrations.isCoCartesianFibration hq).hasSmallFillers
    (fun d => by obtain ⟨⟨k⟩⟩ := d; exact Countable.toSmall _) hfib
  let s (a : Δ[n + 1] ⟶ X) (ha : a ≫ p = t) : Δ[n + 1] ⟶ pullback p t :=
    pullback.lift a (𝟙 _) (by rw [ha, Category.id_comp])
  obtain ⟨R, hR, -, hcov⟩ := hP n (∂Δ[n + 1].ι ≫ s a₀ h₀')
  refine ⟨(· ≫ pullback.fst p t) '' R, small_image _ _, fun a ha ha' => ?_⟩
  obtain ⟨r, hrR, H, H₀, H₁, HA⟩ := hcov (s a ha') (by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, s, pullback.lift_fst, ha, h₀]
    · simp only [Category.assoc, s, pullback.lift_snd])
  refine ⟨_, ⟨r, hrR, rfl⟩, ?_⟩
  have hH : H ≫ pullback.snd p t = fst _ _ := stdSimplex.hom_ext_of_vertices fun v => by
    obtain ⟨b, c⟩ := v
    have hb : b ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      simp [boundary_obj_eq_univ]
    refine (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ pullback p t =>
      (pullback.snd p t).app _ (φ.app _ (⟨b, hb⟩, c))) HA).trans ?_
    exact congrArg (fun φ : Δ[n + 1] ⟶ (Δ[n + 1] : SSet.{u}) => φ.app _ b)
      (pullback.lift_snd a (𝟙 _) _)
  have := homotopicRel_of_relHomotopic (p := p) (q := pullback.fst p t) H₀ H₁ HA (by
    rw [pullback.condition, reassoc_of% hH, pullback.lift_snd_assoc, Category.id_comp])
  rwa [pullback.lift_fst] at this

/-- A subfibration of a left fibration with essentially small fibres has small sets of simplices
over each simplex of the base when its homotopic simplices are equal. -/
theorem small_lifts_of_minimal (hp : leftFibrations p)
    (hs : ∀ t : T _⦋0⦌, HasSmallCells.{w} (fibre p t : SSet.{u})) (M : X.Subcomplex)
    (hM : ∀ {n : ℕ} {a b : Δ[n] ⟶ M}, HomotopicRel p ∂Δ[n] (a ≫ M.ι) (b ≫ M.ι) → a = b) :
    ∀ (n : ℕ) (t : Δ[n] ⟶ T), Small.{w} {a : Δ[n] ⟶ M // a ≫ M.ι ≫ p = t} := by
  -- lifts with a given boundary
  have key {n : ℕ} (t : Δ[n] ⟶ T) (σ : (∂Δ[n] : SSet.{u}) ⟶ M) :
      Small.{w} {a : Δ[n] ⟶ M // ∂Δ[n].ι ≫ a = σ ∧ a ≫ M.ι ≫ p = t} := by
    obtain ⟨R, hR, hcov⟩ := exists_small_homotopicRel hp hs t (σ ≫ M.ι)
    choose r hrR hr using fun a : {a : Δ[n] ⟶ M // ∂Δ[n].ι ≫ a = σ ∧ a ≫ M.ι ≫ p = t} =>
      hcov (a.1 ≫ M.ι) (by rw [← Category.assoc, a.2.1]) (by rw [Category.assoc, a.2.2])
    refine small_of_injective (β := R) (f := fun a => ⟨r a, hrR a⟩) fun a b hab => ?_
    have h : r a = r b := congrArg Subtype.val hab
    refine Subtype.ext (hM (homotopicRel_of_common hp
      (homotopicRel_of_common hp (hr a) (.refl p _ _)) ?_))
    rw [h]
    exact homotopicRel_of_common hp (hr b) (.refl p _ _)
  -- lifts are determined by their boundary and their class
  have step {n : ℕ} (t : Δ[n] ⟶ T)
      (h : Small.{w} {σ : (∂Δ[n] : SSet.{u}) ⟶ M // σ ≫ M.ι ≫ p = ∂Δ[n].ι ≫ t}) :
      Small.{w} {a : Δ[n] ⟶ M // a ≫ M.ι ≫ p = t} := by
    have (σ : {σ : (∂Δ[n] : SSet.{u}) ⟶ M // σ ≫ M.ι ≫ p = ∂Δ[n].ι ≫ t}) := key t σ.1
    exact small_of_injective (β := Σ σ : {σ : (∂Δ[n] : SSet.{u}) ⟶ M //
      σ ≫ M.ι ≫ p = ∂Δ[n].ι ≫ t}, {a : Δ[n] ⟶ M // ∂Δ[n].ι ≫ a = σ.1 ∧ a ≫ M.ι ≫ p = t})
      (f := fun a => ⟨⟨∂Δ[n].ι ≫ a.1, by rw [Category.assoc, a.2]⟩, a.1, rfl, a.2⟩)
      fun a b hab => Subtype.ext (congrArg (fun z => z.2.1) hab)
  intro n
  induction n with
  | zero =>
    intro t
    have : Subsingleton ((∂Δ[0] : SSet.{u}) ⟶ M) := ⟨fun _ _ => boundary.hom_ext₀⟩
    exact step t inferInstance
  | succ n ih =>
    intro t
    refine step t (small_of_injective
      (β := ∀ i : Fin (n + 2), {a : Δ[n] ⟶ M // a ≫ M.ι ≫ p = stdSimplex.δ i ≫ t})
      (f := fun σ i => ⟨boundary.ι i ≫ σ.1, ?_⟩) fun σ τ h => ?_)
    · rw [Category.assoc, σ.2, ← Category.assoc, boundary.ι_ι]
    · exact Subtype.ext (boundary.hom_ext fun i => congrArg Subtype.val (congrFun h i))

/-- **A left fibration over an infinity-category whose fibres are essentially small is classified by
a functor to spaces.** -/
theorem exists_isClassifiedBySpaces {X T : SSet.{w + 1}} [Quasicategory T] {p : X ⟶ T}
    (hp : leftFibrations p)
    (hs : ∀ t : T _⦋0⦌, HasSmallCells.{w} (fibre p t : SSet.{w + 1})) :
    ∃ F : T ⟶ kanComplexNerve.{w}, InfinityFoundations.IsClassifiedBySpaces p F := by
  obtain ⟨M, r, G, hMr, hrp, hMp, hM, G₀, G₁, -, hG⟩ := exists_minimal_retract hp
  obtain ⟨F, -, e, he⟩ := FurtherNotions.MappingSpectrum.exists_isClassifiedBySpaces hMp
    fun d t => by
      obtain ⟨⟨n⟩⟩ := d
      have := small_lifts_of_minimal hp hs M hM n (SSet.yonedaEquiv.symm t)
      exact small_of_injective (β := {a : Δ[n] ⟶ M // a ≫ M.ι ≫ p = SSet.yonedaEquiv.symm t})
        (f := fun x => ⟨SSet.yonedaEquiv.symm x.1, SSet.yonedaEquiv.injective (by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, x.2])⟩)
        fun x y h => Subtype.ext (SSet.yonedaEquiv.symm.injective (congrArg Subtype.val h))
  have hr : IsEquivalenceOver p (M.ι ≫ p) r := by
    have := hMp.innerFibration
    refine ⟨hrp, M.ι, rfl, ?_, ?_⟩
    · exact (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy
        (leftFibrations.isCoCartesianFibration hp)).2
        ⟨G, ⟨by rw [hG, Category.id_comp], fun k => leftFibrations.isCoCartesianEdge hp _⟩, G₀, G₁⟩
    · rw [hMr]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
  exact ⟨F, hp, r ≫ e, hr.comp he (leftFibrations.isCoCartesianFibration hp)⟩

section Corepresented

/-- The fibres of a left fibration with a strongly initial object over an infinity-category with
small fillers are essentially small. -/
theorem hasSmallCells_fibre_of_isStronglyInitial {D P : SSet.{u}} [Quasicategory D]
    (hD : HasSmallFillers.{w} D) {q : P ⟶ D} (hq : leftFibrations q) {v : P _⦋0⦌}
    (hv : InfinityCat.IsStronglyInitial v) (s : D _⦋0⦌) :
    HasSmallCells.{w} (fibre q s : SSet.{u}) :=
  LanglandsSpectral.hasSmallCells_of_iso (isPullback_fibre_const q s).isoPullback
    (LanglandsSpectral.hasSmallCells_fibre hq hv hD
      (LanglandsSpectral.hasSmallFillers_of_isStronglyInitial hD hq hv) s)

/-- The spaces of twisted arrows with given source and target in an infinity-category with small
fillers are essentially small. -/
theorem hasSmallCells_fibre_twistedDiagonal {D : SSet.{u}} [Quasicategory D]
    (hD : HasSmallFillers.{w} D) (s : (D.op ⊗ D : SSet.{u}) _⦋0⦌) :
    HasSmallCells.{w} (fibre D.twistedDiagonal s : SSet.{u}) := by
  obtain ⟨x, b⟩ := s
  obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective x
  have h := IsPullback.of_hasPullback D.twistedDiagonal
    (lift (SSet.const (opObjEquiv.symm a)) (𝟙 D))
  have hq : leftFibrations (pullback.snd D.twistedDiagonal
      (lift (SSet.const (opObjEquiv.symm a)) (𝟙 D))) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h
      (SatakeTheory.leftFibrations_twistedDiagonal D)
  obtain ⟨v, hv, hva⟩ := InfinityCat.underObjects.isStronglyInitial_id a
  obtain ⟨f, -, -, hf⟩ := SatakeTheory.exists_isEquivalence_sourceFibre h
    (InfinityCat.underObjects.leftFibrations_base (𝟙 D) a) hv hva
  have hb : (lift (SSet.const (opObjEquiv.symm a)) (𝟙 D)).app _ b = (opObjEquiv.symm a, b) :=
    Prod.ext (const_app_zero _ _) rfl
  rw [← hb]
  exact LanglandsSpectral.hasSmallCells_of_iso (fibreIsoOfIsPullback h b).symm
    (hasSmallCells_fibre_of_isStronglyInitial hD hq
      (SatakeTheory.isStronglyInitial_sourceFibre h hf) b)

/-- **The mapping spaces of an infinity-category with small fillers are the values of a functor of
two variables to spaces**, which classifies the twisted arrows. -/
theorem exists_isClassifiedBySpaces_twistedDiagonal {D : SSet.{w + 1}} [Quasicategory D]
    (hD : HasSmallFillers.{w} D) :
    ∃ F : D.op ⊗ D ⟶ kanComplexNerve.{w},
      InfinityFoundations.IsClassifiedBySpaces D.twistedDiagonal F := by
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have := quasicategory_tensorObj D.op D
  exact exists_isClassifiedBySpaces (SatakeTheory.leftFibrations_twistedDiagonal D)
    (hasSmallCells_fibre_twistedDiagonal hD)

/-- **The spaces of maps out of an object of an infinity-category with small fillers are the values
of a functor to spaces**, which classifies the slice under the object. -/
theorem exists_isClassifiedBySpaces_forget {D : SSet.{w + 1}} [Quasicategory D]
    (hD : HasSmallFillers.{w} D) (x : D _⦋0⦌) :
    ∃ F : D ⟶ kanComplexNerve.{w}, InfinityFoundations.IsClassifiedBySpaces
      (altSlice.forget (SSet.const x : (Δ[0] : SSet.{w + 1}) ⟶ D)) F :=
  exists_isClassifiedBySpaces (altSlice.leftFibrations_forget _)
    (hasSmallCells_fibre_of_isStronglyInitial hD (altSlice.leftFibrations_forget _)
      (SatakeTheory.ClassifiedFibration.isStronglyInitial_id x).2)

end Corepresented

end ComplementaryLemmas.LeftFibration
