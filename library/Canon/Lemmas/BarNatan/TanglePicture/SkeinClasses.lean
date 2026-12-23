/-
The skein module of drawn crossingless tangle diagrams.
-/
import Canon.Lemmas.BarNatan.TanglePicture.SmoothingClasses
import Canon.Lemmas.BarNatan.UniversalTrace
import Canon.Lemmas.Jordan.InnermostDisc
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# The skein module of crossingless tangle diagrams

The skein module `BarNatan.SkeinModule k` is built from smoothings.  It is also the module of formal
combinations of crossingless tangle diagrams in the disc, up to planar isotopy, in which a closed
curve around an empty disc may be removed at the cost of a factor `q + q⁻¹`.  For every diagram with
closed curves has an innermost one, which bounds such a disc.

## Main definitions

* `BarNatan.TanglePicture.AddsCircle`: a further closed curve around an empty disc.
* `BarNatan.pictureRelations`: the relations between crossingless tangle diagrams.

## Main results

* `BarNatan.TanglePicture.exists_addsCircle`: an innermost closed curve.
* `BarNatan.SkeinModule.exists_equiv_pictures`: the skein module and crossingless tangle diagrams.
-/

open Set Metric Topology LaurentPolynomial

noncomputable section

namespace BarNatan

variable {k : ℕ}

namespace TanglePicture

variable {D D' : TanglePicture k} {O O' : Smoothing k}

/-- The diagram `D'` is the diagram `D` with a further closed curve, the boundary of a disc that `D`
misses. -/
def AddsCircle (D D' : TanglePicture k) : Prop :=
  ∃ e : ℂ → ℂ, ContinuousOn e (closedBall 0 1) ∧ InjOn e (closedBall 0 1) ∧
    Disjoint (e '' closedBall 0 1) D.curve ∧ D'.curve = D.curve ∪ e '' sphere 0 1

/-- A smoothing is read from the points of the strands. -/
theorem HasSmoothing.congr (h : D.HasSmoothing O) (hD' : D'.crossings = ∅)
    (hc : D'.curve = D.curve) : D'.HasSmoothing O := by
  obtain ⟨-, h2, h3⟩ := h
  exact ⟨hD', hc ▸ h2, by rwa [loops, components, hc]⟩

/-- There are as many loops as closed curves. -/
theorem HasSmoothing.card_loop (h : D.HasSmoothing O) : Fintype.card O.Loop = D.loops.ncard := by
  obtain ⟨e⟩ := h.nonempty_loops
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card]

/-- A further closed curve is a further loop. -/
theorem AddsCircle.hasSmoothing (h : D.AddsCircle D') (hO : D.HasSmoothing O)
    (hO' : D'.HasSmoothing O') :
    O'.pair = O.pair ∧ Fintype.card O'.Loop = Fintype.card O.Loop + 1 := by
  obtain ⟨e, hec, hei, hd, hD'⟩ := h
  have hp := D.components_properties hO.crossings_eq
  have hζ : ∀ ζ : Circle, (ζ : ℂ) ∈ closedBall 0 1 := fun ζ =>
    mem_closedBall_zero_iff.2 ζ.norm_coe.le
  have hK : Jordan.IsJordanCurve (e '' sphere 0 1) := by
    refine ⟨fun ζ => e ζ, hec.comp_continuous continuous_subtype_val hζ,
      fun ζ ζ' h => Circle.coe_injective (hei (hζ ζ) (hζ ζ') h), ?_⟩
    rw [← Jordan.range_coe_circle, ← range_comp]
    rfl
  have hd' : Disjoint (e '' sphere 0 1) D.curve :=
    hd.mono_left (image_mono sphere_subset_closedBall)
  have hne : ∀ {A}, A ∈ D.components → Disjoint (e '' sphere 0 1) A := fun hA =>
    hd'.mono_right (sUnion_components D ▸ subset_sUnion_of_mem hA)
  have hcomp : D'.components = insert (e '' sphere 0 1) D.components := by
    rw [components, show D'.curve = ⋃₀ insert (e '' sphere 0 1) D.components by
      rw [sUnion_insert, sUnion_components, hD', union_comm]]
    refine image_connectedComponentIn_sUnion (hp.1.insert _) ?_
      (D.pairwiseDisjoint_components.insert fun A hA _ => hne hA)
    rintro A (rfl | hA)
    exacts [⟨hK.isCompact.isClosed, hK.nonempty, hK.isPreconnected⟩,
      ⟨(hp.2 A hA).1, (hp.2 A hA).2.1⟩]
  have hKD : e '' sphere 0 1 ∉ D.loops := fun h =>
    hK.nonempty.ne_empty (disjoint_self.1 (hne h.1))
  have hl : D'.loops = insert (e '' sphere 0 1) D.loops := by
    rw [loops, hcomp]
    exact insert_inter_of_mem (t := {K | Jordan.IsJordanCurve K}) hK
  have hK' : {e '' sphere 0 1} ⊆ D'.loops := by
    rw [singleton_subset_iff, hl]
    exact mem_insert _ _
  obtain ⟨i⟩ := hO.nonempty_loops
  have h1 : (D'.erase hO'.crossings_eq hK').HasSmoothing O := hO.congr rfl (by
    change D'.curve \ ⋃₀ {_} = _
    rw [sUnion_singleton, hD', union_sdiff_right]
    exact hd'.symm.sdiff_eq_left)
  obtain ⟨a⟩ := h1.nonempty_iso (hO'.erase hK'
    (O' := ⟨O'.pair, O'.pair_pair, O'.pair_ne, O'.noncrossing, O.Loop⟩) (fun _ => rfl)
    (i.trans (Equiv.setCongr (hl ▸ (insert_sdiff_self_of_notMem hKD).symm))))
  refine ⟨funext fun q => (a.pair_eq q).symm, ?_⟩
  rw [hO'.card_loop, hO.card_loop, hl, ncard_insert_of_notMem hKD (hp.1.subset fun _ h => h.1)]

/-- A diagram with closed curves has an innermost one, which can be removed. -/
theorem exists_addsCircle (hD : D.crossings = ∅) (hl : D.loops.Nonempty) :
    ∃ D₀ : TanglePicture k, D₀.crossings = ∅ ∧ D₀.AddsCircle D := by
  have hp := D.components_properties hD
  have hf : D.loops.Finite := hp.1.subset fun _ h => h.1
  obtain ⟨n, K, hK⟩ : ∃ (n : ℕ) (K : Fin (n + 1) → Set ℂ), BijOn K univ D.loops := by
    have := hf.to_subtype
    have := hl.to_subtype
    obtain ⟨m, ⟨φ⟩⟩ := Finite.exists_equiv_fin D.loops
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Fin.pos_iff_nonempty.2 ⟨φ (Classical.arbitrary _)⟩).ne'
    exact ⟨n, fun i => φ.symm i, fun i _ => (φ.symm i).2,
      (Subtype.val_injective.comp φ.symm.injective).injOn,
      fun K hK => ⟨φ ⟨K, hK⟩, trivial, by simp⟩⟩
  have hKD : ∀ i, K i ∈ D.loops := fun i => hK.mapsTo (mem_univ i)
  obtain ⟨i₀, e, hec, hei, hes, heb, hed⟩ := Jordan.exists_innermost_disc (K := K)
    (fun i => (hKD i).2) (fun i j hij => D.pairwiseDisjoint_components (hKD i).1 (hKD j).1
      (hK.injOn.ne (mem_univ i) (mem_univ j) hij)) fun i => loops_subset_ball hD (hKD i)
  have hS : {K i₀} ⊆ D.loops := singleton_subset_iff.2 (hKD i₀)
  refine ⟨D.erase hD hS, rfl, e, hec, hei, disjoint_left.2 fun z hz hzD => ?_, ?_⟩
  · change z ∈ D.curve \ ⋃₀ {K i₀} at hzD
    rw [← sUnion_components_sdiff (hS.trans fun _ h => h.1)] at hzD
    obtain ⟨A, ⟨hA, hA'⟩, hzA⟩ := hzD
    obtain ⟨hA1, hA2, -, hA3⟩ := hp.2 A hA
    by_cases hJ : Jordan.IsJordanCurve A
    · obtain ⟨j, -, rfl⟩ := hK.surjOn ⟨hA, hJ⟩
      exact disjoint_left.1 (hed j fun h => hA' (h ▸ rfl)) hz hzA
    have hbs : e '' closedBall 0 1 = e '' ball 0 1 ∪ K i₀ := by
      rw [← hes, ← image_union, ball_union_sphere]
    have hdA : Disjoint A (K i₀) := D.pairwiseDisjoint_components hA (hKD i₀).1 hA'
    have hsub : A ⊆ e '' ball 0 1 := by
      refine hA2.isPreconnected.subset_left_of_subset_union
        (Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball (hec.mono ball_subset_closedBall)
          (hei.mono ball_subset_closedBall))
        (((isCompact_closedBall 0 1).image_of_continuousOn hec).isClosed.isOpen_compl)
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun w hw => ?_) ?_
      · by_cases hw' : w ∈ e '' closedBall 0 1
        · exact .inl ((hbs ▸ hw').resolve_right (disjoint_left.1 hdA hw))
        · exact .inr hw'
      · exact ⟨z, hzA, (hbs ▸ hz).resolve_right (disjoint_left.1 hdA hzA)⟩
    obtain ⟨w, hw, hw1⟩ := hA3 hJ
    exact (mem_ball.1 (heb (image_mono ball_subset_closedBall (hsub hw)))).ne hw1
  · change _ = D.curve \ ⋃₀ {_} ∪ _
    rw [sUnion_singleton, hes, sdiff_union_of_subset]
    exact sUnion_components D ▸ subset_sUnion_of_mem (hS rfl).1

end TanglePicture

/-- The relations between crossingless tangle diagrams: isotopic diagrams are equal, and a further
closed curve around a disc that the diagram misses counts `q + q⁻¹` times. -/
def pictureRelations (k : ℕ) :
    Submodule ℤ[T;T⁻¹] ({D : TanglePicture k // D.crossings = ∅} →₀ ℤ[T;T⁻¹]) :=
  Submodule.span ℤ[T;T⁻¹] {x | ∃ D D' : {D : TanglePicture k // D.crossings = ∅},
    D.1.Isotopic D'.1 ∧ x = Finsupp.single D' 1 - Finsupp.single D 1 ∨
      D.1.AddsCircle D'.1 ∧ x = Finsupp.single D' 1 - Finsupp.single D (T 1 + T (-1))}

namespace TanglePicture

/-- The class of a crossingless tangle diagram modulo these relations. -/
abbrev skeinClass (D : {D : TanglePicture k // D.crossings = ∅}) :
    ({D : TanglePicture k // D.crossings = ∅} →₀ ℤ[T;T⁻¹]) ⧸ pictureRelations k :=
  (pictureRelations k).mkQ (Finsupp.single D 1)

variable {D D' : {D : TanglePicture k // D.crossings = ∅}} {O O' : Smoothing k}

/-- Isotopic diagrams have the same class. -/
theorem mk_eq_of_isotopic (h : D.1.Isotopic D'.1) : skeinClass D' = skeinClass D :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨D, D', .inl ⟨h, rfl⟩⟩)

/-- A closed curve around an empty disc counts `q + q⁻¹`. -/
theorem mk_eq_of_addsCircle (h : D.1.AddsCircle D'.1) :
    skeinClass D' = (T 1 + T (-1) : ℤ[T;T⁻¹]) • skeinClass D := by
  rw [← map_smul, Finsupp.smul_single_one]
  exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨D, D', .inr ⟨h, rfl⟩⟩)

/-- A diagram with closed curves is `q + q⁻¹` times one with a closed curve less. -/
theorem exists_mk_eq_smul {n : ℕ} (h : D.1.HasSmoothing O) (hn : Fintype.card O.Loop = n + 1) :
    ∃ (D₀ : {D : TanglePicture k // D.crossings = ∅}) (O₀ : Smoothing k), D₀.1.HasSmoothing O₀ ∧
      O₀.pair = O.pair ∧ Fintype.card O₀.Loop = n ∧
        skeinClass D = (T 1 + T (-1) : ℤ[T;T⁻¹]) • skeinClass D₀ := by
  obtain ⟨D₀, h₀, hD⟩ := exists_addsCircle D.2 (by
    rw [nonempty_iff_ne_empty]
    intro h'
    rw [h.card_loop, h', ncard_empty] at hn
    omega)
  obtain ⟨O₀, hO₀⟩ := exists_hasSmoothing h₀
  obtain ⟨h1, h2⟩ := hD.hasSmoothing hO₀ h
  exact ⟨⟨D₀, h₀⟩, O₀, hO₀, h1.symm, by omega, mk_eq_of_addsCircle hD⟩

/-- The class of a diagram is determined by how the ends are joined and by the number of closed
curves. -/
theorem mk_eq_of_hasSmoothing (h : D.1.HasSmoothing O) (h' : D'.1.HasSmoothing O')
    (hp : O'.pair = O.pair) (hc : Fintype.card O'.Loop = Fintype.card O.Loop) :
    skeinClass D' = skeinClass D := by
  generalize hn : Fintype.card O.Loop = n at hc
  induction n generalizing D D' O O' with
  | zero =>
    have : IsEmpty O.Loop := Fintype.card_eq_zero_iff.1 hn
    exact mk_eq_of_isotopic (h.isotopic (h'.of_iso ⟨congrFun hp, Fintype.equivOfCardEq (by omega)⟩))
  | succ n ih =>
    obtain ⟨D₀, O₀, h1, h2, h3, h4⟩ := exists_mk_eq_smul h hn
    obtain ⟨D₀', O₀', h1', h2', h3', h4'⟩ := exists_mk_eq_smul h' hc
    rw [h4, h4', ih h1 h1' (h2'.trans (hp.trans h2.symm)) h3 h3']

end TanglePicture

/-- **The skein module** is the module of crossingless tangle diagrams up to planar isotopy in which
a closed curve around an empty disc counts `q + q⁻¹`. -/
theorem SkeinModule.exists_equiv_pictures : ∃ e : (({D : TanglePicture k // D.crossings = ∅} →₀
      ℤ[T;T⁻¹]) ⧸ pictureRelations k) ≃ₗ[ℤ[T;T⁻¹]] SkeinModule k,
    ∀ D O, D.1.HasSmoothing O → e (TanglePicture.skeinClass D) = mk O := by
  choose σ hσ using fun D : {D : TanglePicture k // D.crossings = ∅} =>
    TanglePicture.exists_hasSmoothing D.2
  choose τ hτ using fun O : Smoothing k => TanglePicture.exists_hasSmoothing_left O
  let τ' : Smoothing k → {D : TanglePicture k // D.crossings = ∅} := fun O =>
    ⟨τ O, (hτ O).crossings_eq⟩
  have h1 : pictureRelations k ≤ LinearMap.ker
      (Finsupp.linearCombination ℤ[T;T⁻¹] fun D => SkeinModule.mk (σ D)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, D', ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · obtain ⟨a⟩ := ((hσ D).of_isotopic h).nonempty_iso (hσ D')
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, sub_eq_zero]
      exact mk_eq_of_card_eq (funext fun q => (a.pair_eq q).symm) (Fintype.card_congr a.loop.symm)
    · obtain ⟨hp, hc⟩ := h.hasSmoothing (hσ D) (hσ D')
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, sub_eq_zero]
      simpa [add_smul] using T_smul_mk_of_card_eq_succ hp hc 0
  have h2 : skeinRelations k ≤ LinearMap.ker (Finsupp.linearCombination ℤ[T;T⁻¹] fun O =>
      TanglePicture.skeinClass (τ' O)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨O, O', hp, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, sub_eq_zero]
      exact TanglePicture.mk_eq_of_hasSmoothing (hτ O) (hτ O') hp hc
    · obtain ⟨D₀, O₀, h1, h2, h3, h4⟩ := TanglePicture.exists_mk_eq_smul (D := τ' O') (hτ O') hc
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, sub_eq_zero, h4,
        TanglePicture.mk_eq_of_hasSmoothing (D := τ' O) (hτ O) h1 (h2.trans hp) h3]
  have h3 : ∀ {D O}, D.1.HasSmoothing O → mk (σ D) = mk O := fun {D O} h => by
    obtain ⟨a⟩ := h.nonempty_iso (hσ D)
    exact mk_eq_of_card_eq (funext fun q => (a.pair_eq q).symm) (Fintype.card_congr a.loop.symm)
  have h4 : ∀ D, (pictureRelations k).liftQ _ h1 (TanglePicture.skeinClass D) = mk (σ D) :=
    fun D => (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  have h5 : ∀ O, (skeinRelations k).liftQ _ h2 (mk O) = TanglePicture.skeinClass (τ' O) :=
    fun O => (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  refine ⟨.ofLinearMap ((pictureRelations k).liftQ _ h1) ((skeinRelations k).liftQ _ h2) ?_ ?_,
    fun D O h => (h4 D).trans (h3 h)⟩
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun O => LinearMap.ext_ring ?_)
    exact (congrArg _ (h5 O)).trans ((h4 _).trans (h3 (hτ O)))
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_)
    exact (congrArg _ (h4 D)).trans ((h5 _).trans
      (TanglePicture.mk_eq_of_hasSmoothing (hσ D) (hτ (σ D)) rfl rfl))

end BarNatan
