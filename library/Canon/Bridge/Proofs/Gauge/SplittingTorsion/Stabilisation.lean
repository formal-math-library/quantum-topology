/-
Generators of a splitting and of its stabilisation, and their torsions.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.PairStabilisation
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.Words
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking

/-!
# The torsion of a stabilised splitting

A splitting and a stabilisation of it have generators whose words differ by the stabilisation of
word families and whose old surface loops are the same loops of the manifold, so every
representation has the same torsion on the two.  This follows
`Canon.CassonHeegaard.IsHandleChart.exists_markings`, without the crossings of a marking and with
the loops in the manifold kept.

* `Gauge.SplittingTorsion.SplittingGenerators.torsion_eq_of_stabilised`.
* `Gauge.SplittingTorsion.exists_torsion_stabilise`.
-/

open Set Topology Function FundamentalGroup
open scoped Manifold ContDiff unitInterval
open Canon.CassonHeegaard (stabiliseLeft stabiliseRight IsStabilisation)

noncomputable section

namespace Gauge.SplittingTorsion

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {g : ℕ} {U V U' V' : Set M}

/-- Loops that agree pointwise correspond along the constant path. -/
theorem equivOfPath_cast_refl {X : Type*} [TopologicalSpace X] {x y : X} (h : x = y)
    (c : Path x x) (c' : Path y y) (hc : ∀ t, c t = c' t) :
    fundamentalGroupMulEquivOfPath ((Path.refl y).cast h rfl)
      (fromPath (Path.Homotopic.Quotient.mk c)) = fromPath (Path.Homotopic.Quotient.mk c') := by
  subst h
  obtain rfl : c = c' := Path.ext (funext hc)
  exact Canon.equivOfPath_refl _

namespace SplittingGenerators

/-- Generators with stabilised words and, along a path, the same old loops have the same torsion
at every representation. -/
theorem torsion_eq_of_stabilised {n : Type} [Fintype n] [DecidableEq n] {x₀ : M}
    (S : SplittingGenerators g U V) (S' : SplittingGenerators (g + 1) U' V')
    (hl : S'.leftWord = stabiliseLeft S.leftWord) (hr : S'.rightWord = stabiliseRight S.rightWord)
    (q₀ : Path (S'.base : M) S.base)
    (hloop : ∀ j : Fin g × Fin 2,
      fundamentalGroupMulEquivOfPath q₀ (S'.loop (j.1.castSucc, j.2)) = S.loop j)
    (ρ : FundamentalGroup M x₀ →* Matrix.specialOrthogonalGroup n ℝ)
    (q : Path x₀ (S'.base : M)) :
    S'.torsion ρ q = S.torsion ρ (q.trans q₀) := by
  set r' := S'.matrixRep ρ q with hr'
  set r := S.matrixRep ρ (q.trans q₀) with hrd
  have hrr : ∀ z, r (fundamentalGroupMulEquivOfPath q₀ z) = r' z := fun z => by
    show _ = ((Matrix.specialOrthogonalGroup n ℝ).subtype.comp ρ) _
    refine congrArg ((Matrix.specialOrthogonalGroup n ℝ).subtype.comp ρ) ?_
    show (fundamentalGroupMulEquivOfPath (q.trans q₀)).symm _ =
      (fundamentalGroupMulEquivOfPath q).symm z
    rw [MulEquiv.symm_apply_eq, Canon.equivOfPath_trans, MulEquiv.apply_symm_apply]
  have hold : ∀ j : Fin g × Fin 2, r' (S'.loop (j.1.castSucc, j.2)) = r (S.loop j) := fun j => by
    rw [← hrr, hloop j]
  have ha : ∀ j, r' (S'.leftLoops (S'.leftWord j)) = r' (S'.rightLoops (S'.rightWord j)) :=
    fun j => by rw [S'.leftLoops_leftWord, S'.rightLoops_rightWord]
  have hu : (r'.comp S'.leftLoops).comp (FreeGroup.map Fin.castSucc) = r.comp S.leftLoops := by
    refine (MonoidHom.cancel_right S.surjective_lift_leftWord).1
      (FreeGroup.ext_hom _ _ fun j => ?_)
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rw [S.leftLoops_leftWord, ← hold j, ← S'.leftLoops_leftWord, hl]
    simp [stabiliseLeft]
  have hv : (r'.comp S'.rightLoops).comp (FreeGroup.map Fin.castSucc) = r.comp S.rightLoops := by
    refine (MonoidHom.cancel_right S.surjective_lift_rightWord).1
      (FreeGroup.ext_hom _ _ fun j => ?_)
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rw [S.rightLoops_rightWord, ← hold j, ← S'.rightLoops_rightWord, hr]
    simp [stabiliseRight]
  have hul : (r'.comp S'.leftLoops) (FreeGroup.of (Fin.last g)) = 1 := by
    have h := ha (Fin.last g, 0)
    rw [hl, hr] at h
    simp only [stabiliseLeft, stabiliseRight, Fin.lastCases_last, Matrix.cons_val_zero,
      _root_.map_one] at h
    exact h
  have hvl : (r'.comp S'.rightLoops) (FreeGroup.of (Fin.last g)) = 1 := by
    have h := (ha (Fin.last g, 1)).symm
    rw [hl, hr] at h
    simp only [stabiliseLeft, stabiliseRight, Fin.lastCases_last, Matrix.cons_val_one,
      Matrix.cons_val_zero, _root_.map_one] at h
    exact h
  rw [torsion, torsion, ← hr', ← hrd, hl, hr]
  exact pairTorsion_stabilise S.lift_leftWord_orientableWord S.lift_rightWord_orientableWord
    (S.matrixRep_comp_agree ρ (q.trans q₀)) hu hv hul hvl

end SplittingGenerators

open Canon.CassonHeegaard Canon.CassonHeegaard.StabilisedModel

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [ConnectedSpace M]

/-- A splitting and its stabilisation have generators with stabilised words and the same old
loops. -/
theorem exists_generators_stabilise (hs : IsStabilisation U V U' V')
    (o : Canon.ManifoldOrientation (𝓡 3) M) (h : Canon.IsHeegaardSplitting g U V)
    (h' : Canon.IsHeegaardSplitting (g + 1) U' V') :
    ∃ (S : SplittingGenerators g U V) (S' : SplittingGenerators (g + 1) U' V')
      (q₀ : Path (S'.base : M) S.base),
      S'.leftWord = stabiliseLeft S.leftWord ∧ S'.rightWord = stabiliseRight S.rightWord ∧
      ∀ j : Fin g × Fin 2,
        fundamentalGroupMulEquivOfPath q₀ (S'.loop (j.1.castSucc, j.2)) = S.loop j := by
  obtain ⟨φ, hφ⟩ := hs.exists_isHandleChart o
  obtain ⟨e, he, hez, hcov, hend, hf, hpos⟩ := hφ.exists_handleTorus h'
  obtain ⟨f'⟩ := h'.nonempty_homeomorph_surface
  obtain ⟨a, b, hgen, hpq, hout, -⟩ := hasTorusGenerators_of_isOpenEmbedding f' g.succ_pos he
  obtain ⟨p, q, hp, hq, hpt, hqt⟩ := hpq 0 rfl
  obtain ⟨⟨hpφ, hqφ⟩, -⟩ := hφ.crossing_torusCircles hez hpt hqt
  have hp1 := hφ.map_torusCircle_right hez hpt
  have hq1 := hφ.map_torusCircle_left hez hqt
  obtain ⟨r, hr, hr'⟩ := hφ.exists_retraction h.isClosed_right
  set x₁ := e (Circle.exp 1, Circle.exp 1) with hx₁
  have hmem : ∀ t : I, (diagonalArc t).1 ∈ (punctureᶜ : Set (Circle × Circle)) := fun t =>
    compl_image_ball_subset (by norm_num) (outerTorus_eq.le (diagonalArc_mem_outerTorus t))
  let w : Path (e torusBase) x₁ :=
    ⟨⟨fun t => e (diagonalArc t).1,
      (continuousOn_iff_continuous_domRestrict.2 he.continuous).comp_continuous
      (by unfold diagonalArc; fun_prop) hmem⟩, congrArg e (by simp [diagonalArc, torusBase]),
      congrArg e (by simp [diagonalArc])⟩
  have hx₁far : x₁ ∉ e '' {z | (z, (0 : ℝ)) ∈ farTorus} := by
    rintro ⟨z, hz, hze⟩
    have hz' : z = (Circle.exp 1, Circle.exp 1) := injOn_iff_injective.2 he.injective
      (compl_image_ball_subset (by norm_num) (outerTorus_eq.le (mem_outerTorus_of_mem_farTorus hz)))
      (by simpa [diagonalArc] using hmem 1) hze
    exact segment_notMem_farTorus 1 (by norm_num; exact hz' ▸ hz)
  have hgood : ∀ x : ↥(U' ∩ V'), x ∉ e '' {z | (z, (0 : ℝ)) ∈ farTorus} →
      ∀ v, φ v = (x : M) → v ∉ unknottedHandle ∧ v ∉ footStrip := by
    intro x hx v hv
    obtain ⟨z, hz, rfl⟩ := StabilisedModel.surface_subset_image_torusMap
      (hφ.mem_surface_iff.1 (hv ▸ x.2))
    exact ⟨fun hK => hx (hcov x ⟨_, hK, hv⟩), torusMap_notMem_footStrip hz fun hfar =>
      hx ⟨z, hfar, Subtype.ext ((hez z hz).trans hv)⟩⟩
  set T := fundamentalGroupMulEquivOfPath w
  have hout' : ∀ j : Fin g × Fin 2, ∃ c : Path x₁ x₁,
      (∀ t, c t ∉ e '' {z | (z, (0 : ℝ)) ∈ farTorus}) ∧
        T (![a j.1.succ, b j.1.succ] j.2) = fromPath (Path.Homotopic.Quotient.mk c) := by
    intro j
    obtain ⟨x, w', c, hw, hc, hce⟩ := hout j.1.succ (by simp) j.2
    obtain rfl : x = x₁ := by rw [← w'.target, hw]; simp [diagonalArc, hx₁]
    obtain rfl : w' = w := Path.ext (funext hw)
    exact ⟨c, hc, by rw [← hce]; exact equivOfPath_fromPath_conj _ c⟩
  choose C hC hCT using hout'
  have hsame : ∀ {x : ↥(U' ∩ V')}, x ∉ e '' {z | (z, (0 : ℝ)) ∈ farTorus} → (r x : M) = x :=
    fun {x} hx => hr x fun hK => hx (hcov x hK)
  set R := FundamentalGroup.map r x₁
  have hkill : ∀ {l : Path (e torusBase) (e torusBase)}, (∀ t, (l t : M) ∈ range φ) →
      R (T (fromPath (Path.Homotopic.Quotient.mk l))) = 1 := fun {l} hl => by
    rw [Canon.map_equivOfPath]
    exact (congrArg _ (hφ.map_retraction_eq_one hr' l hl)).trans (map_one _)
  have hgenT : Canon.CharacterVariety.IsStandardSurfaceGenerators (T ∘ a) (T ∘ b) :=
    hgen.map (f := T.toMonoidHom) T.bijective
  have hrot : ∀ i : Fin g, finRotate (g + 1) i.castSucc = i.succ := fun i => by
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  obtain ⟨m₀⟩ := nonempty_heegaardMarking o h
  have := isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected_inter
  obtain ⟨eP, -⟩ := m₀.generators.exists_mulEquiv_presentedGroup
  have hgenS : Canon.CharacterVariety.IsStandardSurfaceGenerators
      (fun i : Fin g => R (T (a i.succ))) (fun i : Fin g => R (T (b i.succ))) := by
    have hl : finRotate (g + 1) (Fin.last g) = 0 := finRotate_last
    simpa only [comp_apply, hrot] using hgenT.rotate.collapse_last
      (hφ.surjective_map_retraction h hr hend)
      ((fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (r x₁) m₀.base)).trans eP.symm)
      (by rw [comp_apply, hl, comp_apply, ← hp]; exact hkill hpφ)
      (by rw [comp_apply, hl, comp_apply, ← hq]; exact hkill hqφ)
  let iU : C(↥(U ∩ V), U) := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let iV : C(↥(U ∩ V), V) := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  let iU' : C(↥(U' ∩ V'), U') := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let iV' : C(↥(U' ∩ V'), V') := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  obtain ⟨eU⟩ := h.isHandlebody_left.nonempty_mulEquiv_freeGroup (iU (r x₁))
  obtain ⟨eV⟩ := h.isHandlebody_right.nonempty_mulEquiv_freeGroup (iV (r x₁))
  obtain ⟨eU'⟩ := h'.isHandlebody_left.nonempty_mulEquiv_freeGroup (iU' x₁)
  obtain ⟨eV'⟩ := h'.isHandlebody_right.nonempty_mulEquiv_freeGroup (iV' x₁)
  have hkU : FundamentalGroup.map iU' x₁ (T (b 0)) = 1 := by
    rw [← hq, Canon.map_equivOfPath]
    exact (congrArg _ hq1).trans (map_one _)
  have hkV : FundamentalGroup.map iV' x₁ (T (a 0)) = 1 := by
    rw [← hp, Canon.map_equivOfPath]
    exact (congrArg _ hp1).trans (map_one _)
  let jU := FundamentalGroup.mapOfEq
    (⟨Set.inclusion hφ.subset_left, continuous_inclusion _⟩ : C(U, U'))
    (show Set.inclusion hφ.subset_left (iU (r x₁)) = iU' x₁ from Subtype.ext (hr x₁ hend))
  obtain ⟨jV, hjV⟩ := hφ.exists_upperHom h.isClosed_right x₁ (r x₁) (hr x₁ hend).symm
    (hgood x₁ hx₁far)
  have hRC : ∀ j : Fin g × Fin 2, R (T (![a j.1.succ, b j.1.succ] j.2)) =
      fromPath (Path.Homotopic.Quotient.mk ((C j).map r.continuous)) := fun j => by rw [hCT]; rfl
  have hsel : ∀ j : Fin g × Fin 2,
      ![(T ∘ a) j.1.succ, (T ∘ b) j.1.succ] j.2 = T (![a j.1.succ, b j.1.succ] j.2) := fun j => by
    obtain ⟨i, s⟩ := j
    fin_cases s <;> rfl
  obtain ⟨LU, hLU, hLU0⟩ := exists_freeEquiv_words hgenT
    (h'.map_inclusion_surjective x₁) eU eU'.symm jU
    (fun j => FundamentalGroup.map iU _ (R (T (![a j.1.succ, b j.1.succ] j.2)))) (fun j => by
      rw [hsel, hRC, hCT]
      exact (mapOfEq_fromPath _ _ (γ := ((C j).map r.continuous).map iU.continuous)
        (δ := (C j).map iU'.continuous) fun t =>
          Subtype.ext (by exact (hsame (hC j t)).symm)).symm)
    (k := 0) (fun s hs => by obtain rfl : s = 1 := (by omega); exact hkU)
  have hsurjV : Surjective (FundamentalGroup.map iV' x₁) := fun z => by
    obtain ⟨z', hz⟩ := h'.symm.map_inclusion_surjective ⟨(x₁ : M), x₁.2.2, x₁.2.1⟩ z
    induction z' using Path.Homotopic.Quotient.ind with | mk γ =>
    exact ⟨fromPath (Path.Homotopic.Quotient.mk
      (γ.map (continuous_inclusion (inter_comm V' U').le))), hz ▸ rfl⟩
  obtain ⟨LV, hLV, hLV0⟩ := exists_freeEquiv_words hgenT hsurjV eV eV'.symm jV
    (fun j => FundamentalGroup.map iV _ (R (T (![a j.1.succ, b j.1.succ] j.2)))) (fun j => by
      rw [hsel, hRC, hCT]
      exact (hjV (C j) ((C j).map r.continuous) (fun t => (hsame (hC j t)).symm)
        fun t => hgood _ (hC j t)).symm)
    (k := 1) (fun s hs => by obtain rfl : s = 0 := (by omega); exact hkV)
  -- the two sets of generators
  let S : SplittingGenerators g U V :=
    { splitting := h
      base := r x₁
      a := fun i => R (T (a i.succ))
      b := fun i => R (T (b i.succ))
      generators := hgenS
      freeLeft := eU
      freeRight := eV }
  let S' : SplittingGenerators (g + 1) U' V' :=
    { splitting := h'
      base := x₁
      a := (T ∘ a) ∘ finRotate (g + 1)
      b := (T ∘ b) ∘ finRotate (g + 1)
      generators := hgenT.rotate
      freeLeft := LU
      freeRight := LV }
  have hS : ∀ j : Fin g × Fin 2, S.generator j = R (T (![a j.1.succ, b j.1.succ] j.2)) :=
    fun ⟨i, s⟩ => by fin_cases s <;> rfl
  have hS' : ∀ i s, S'.generator (i, s) =
      ![(T ∘ a) (finRotate (g + 1) i), (T ∘ b) (finRotate (g + 1) i)] s := fun i s => rfl
  refine ⟨S, S', (Path.refl ((r x₁ : ↥(U ∩ V)) : M)).cast (hr x₁ hend).symm rfl,
    eq_stabiliseLeft (fun i s => ?_) ?_ ?_, eq_stabiliseRight (fun i s => ?_) ?_ ?_, fun j => ?_⟩
  all_goals try simp only [SplittingGenerators.leftWord, SplittingGenerators.rightWord, hS', hrot,
    finRotate_last]
  · rw [hS]
    exact hLU (i, s)
  · exact hLU0
  · exact (congrArg LU.symm hkU).trans (map_one _)
  · rw [hS]
    exact hLV (i, s)
  · exact (congrArg LV.symm hkV).trans (map_one _)
  · exact hLV0
  · obtain ⟨i, s⟩ := j
    rw [SplittingGenerators.loop, SplittingGenerators.loop, hS', hS, hrot, hsel (i, s), hRC,
      hCT (i, s)]
    exact equivOfPath_cast_refl (hr x₁ hend).symm
      ((C (i, s)).map continuous_subtype_val)
      (((C (i, s)).map r.continuous).map continuous_subtype_val)
      fun t => (hsame (hC (i, s) t)).symm

/-- **A stabilisation keeps the torsion**: a splitting and its stabilisation have generators on
which every representation has one torsion. -/
theorem exists_torsion_stabilise (hs : IsStabilisation U V U' V')
    (o : Canon.ManifoldOrientation (𝓡 3) M) (h : Canon.IsHeegaardSplitting g U V)
    (h' : Canon.IsHeegaardSplitting (g + 1) U' V') :
    ∃ (S : SplittingGenerators g U V) (S' : SplittingGenerators (g + 1) U' V')
      (q₀ : Path (S'.base : M) S.base),
      ∀ {n : Type} [Fintype n] [DecidableEq n] {x₀ : M}
        (ρ : FundamentalGroup M x₀ →* Matrix.specialOrthogonalGroup n ℝ)
        (q : Path x₀ (S'.base : M)), S'.torsion ρ q = S.torsion ρ (q.trans q₀) := by
  obtain ⟨S, S', q₀, hl, hr, hloop⟩ := exists_generators_stabilise hs o h h'
  exact ⟨S, S', q₀, fun ρ q => S.torsion_eq_of_stabilised S' hl hr q₀ hloop ρ q⟩

end Gauge.SplittingTorsion
