/-
Fingers of a family of cuts to the base points: ambient isotopies that create witnesses.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CrossingFamily
import Canon.Lemmas.FloerAnalysis.ISO.PathDrag
import Canon.Lemmas.FloerAnalysis.ISO.Witness
import Canon.Lemmas.Manifold.MovePoints

/-!
# Fingers to the base points

Let `b` be base points such that every component of the complement of a family of cuts contains
one of them, and let a neighbourhood of each be given.  An ambient isotopy which fixes the base
points and any given finite set off the cuts, or a closed one that separates none of their
components, carries the family to one for which, for every cut
and each sign, a path inside one of the neighbourhoods from the base point crosses that cut once
with that sign and no other.  The ends of these paths are then a witness against every second
family that misses the neighbourhoods.

## Main results

* `FloerAnalysis.Isotopy.exists_crossing_path`: a short path across one cut.
* `FloerAnalysis.Isotopy.crossing_comap_drag`: crossings after a drag.
* `FloerAnalysis.Isotopy.exists_finger_of_isClosed`: one finger.
* `FloerAnalysis.Isotopy.exists_fingers_of_mem`: those of some cuts, fixing the other cuts.
* `FloerAnalysis.Isotopy.exists_fingers_of_isClosed`: all of them, fixing a closed set, with
  compact support.
* `FloerAnalysis.Isotopy.exists_fingers`: all of them.
* `FloerAnalysis.Isotopy.exists_fingers_isWitness`: the witness.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FloerAnalysis.Isotopy

section Crossing

variable {X : Type*} [TopologicalSpace X]

/-- The crossing number depends on the cut function only. -/
theorem crossing_congr {C C' : Set X} {c c' : X → ℝ} (h : IsCutFunction C c)
    (h' : IsCutFunction C' c') (hc : c = c') {x y : X} (γ : Path x y) :
    crossing h γ = crossing h' γ := by
  subst hc
  rfl

/-- A path inside one neighbourhood of the sides of a cut from the side `Up` to the other side
crosses the cut once negatively. -/
theorem crossing_eq_neg_one {C : Set X} {c : X → ℝ} (h : IsCutFunction C c) {U Up : Set X}
    {g : X → ℝ} (hg : ContinuousOn g U) (hgp : ∀ x ∈ Up, g x = c x + 1)
    (hgm : ∀ x ∈ U \ Up, g x = c x) {x y : X} (γ : Path x y) (hγ : ∀ t, γ t ∈ U)
    (hx : x ∈ Up) (hy : y ∉ Up) : crossing h γ = -1 := by
  have h1 := crossing_eq_one h hg hgp hgm γ.symm (fun t => hγ _) hy hx
  rw [crossing, change_symm] at h1
  rw [crossing]
  linarith

/-- A reversed path crosses a cut the negative number of times. -/
theorem crossing_symm {C : Set X} {c : X → ℝ} (h : IsCutFunction C c) {x y : X} (γ : Path x y) :
    crossing h γ.symm = -crossing h γ := by
  rw [crossing, change_symm, crossing]
  ring

end Crossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of diffeomorphisms from the identity, with smooth family of inverses, fixing
the points of `P`. -/
structure AmbientIsotopy (P : Set M) where
  /-- The family. -/
  map : ℝ → M ≃ₘ⟮I, I⟯ M
  contMDiff_map : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => map p.1 p.2
  contMDiff_symm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => (map p.1).symm p.2
  map_zero : ∀ z, map 0 z = z
  map_eq_self : ∀ t, ∀ z ∈ P, map t z = z

variable {I} {P : Set M}

/-- The stationary isotopy. -/
def AmbientIsotopy.refl : AmbientIsotopy I P where
  map := fun _ => Diffeomorph.refl I M ∞
  contMDiff_map := contMDiff_snd
  contMDiff_symm := contMDiff_snd
  map_zero _ := rfl
  map_eq_self _ _ _ := rfl

/-- The inverse maps of an ambient isotopy, as homeomorphisms, over the unit interval. -/
def AmbientIsotopy.back (A : AmbientIsotopy I P) (t : unitInterval) : M ≃ₜ M :=
  (A.map (t : ℝ)).symm.toHomeomorph

/-- The inverse maps form a continuous family. -/
theorem AmbientIsotopy.continuous_back (A : AmbientIsotopy I P) :
    Continuous fun p : unitInterval × M => A.back p.1 p.2 :=
  A.contMDiff_symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- The inverse family starts at the identity. -/
theorem AmbientIsotopy.back_zero (A : AmbientIsotopy I P) (z : M) : A.back 0 z = z := by
  show (A.map ((0 : unitInterval) : ℝ)).symm z = z
  rw [Set.Icc.coe_zero]
  conv_lhs => rw [← A.map_zero z]
  exact (A.map 0).toEquiv.symm_apply_apply z

/-- The inverse family fixes the points of `P`. -/
theorem AmbientIsotopy.back_eq_self (A : AmbientIsotopy I P) (t : unitInterval) {z : M}
    (hz : z ∈ P) : A.back t z = z := by
  show (A.map (t : ℝ)).symm z = z
  conv_lhs => rw [← A.map_eq_self t z hz]
  exact (A.map (t : ℝ)).toEquiv.symm_apply_apply z

/-- The inverse at time one undoes the map at time one. -/
theorem AmbientIsotopy.back_one_map (A : AmbientIsotopy I P) (z : M) :
    A.back 1 (A.map 1 z) = z := by
  show (A.map ((1 : unitInterval) : ℝ)).symm (A.map 1 z) = z
  rw [Set.Icc.coe_one]
  exact (A.map 1).toEquiv.symm_apply_apply z

/-- The map at time one undoes the inverse at time one. -/
theorem AmbientIsotopy.map_back_one (A : AmbientIsotopy I P) (z : M) :
    A.map 1 (A.back 1 z) = z := by
  show A.map 1 ((A.map ((1 : unitInterval) : ℝ)).symm z) = z
  rw [Set.Icc.coe_one]
  exact (A.map 1).toEquiv.apply_symm_apply z

/-- One isotopy after another. -/
theorem AmbientIsotopy.exists_trans {P' : Set M} (hP : P ⊆ P') (A : AmbientIsotopy I P)
    (D : AmbientIsotopy I P') :
    ∃ B : AmbientIsotopy I P, ∀ z, B.map 1 z = D.map 1 (A.map 1 z) ∧
      B.back 1 z = A.back 1 (D.back 1 z) := by
  have h01 : (0 : ℝ) < 1 / 2 := by norm_num
  have h12 : (1 / 2 : ℝ) < 1 := by norm_num
  set s₁ : ℝ → ℝ := SmoothReparam.step 0 (1 / 2) with hs₁
  set s₂ : ℝ → ℝ := SmoothReparam.step (1 / 2) 1 with hs₂
  have hS₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × M => s₁ w.1) :=
    (SmoothReparam.contDiff_step _ _).contMDiff.comp contMDiff_fst
  have hS₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × M => s₂ w.1) :=
    (SmoothReparam.contDiff_step _ _).contMDiff.comp contMDiff_fst
  have h₁₁ : s₁ 1 = 1 := SmoothReparam.step_of_ge h01 h12.le
  have h₂₁ : s₂ 1 = 1 := SmoothReparam.step_of_ge h12 le_rfl
  refine ⟨{
    map := fun t => (A.map (s₁ t)).trans (D.map (s₂ t))
    contMDiff_map := D.contMDiff_map.comp (f := fun w : ℝ × M => (s₂ w.1, A.map (s₁ w.1) w.2))
      (hS₂.prodMk (A.contMDiff_map.comp (f := fun w : ℝ × M => (s₁ w.1, w.2))
        (hS₁.prodMk contMDiff_snd)))
    contMDiff_symm := A.contMDiff_symm.comp
      (f := fun w : ℝ × M => (s₁ w.1, (D.map (s₂ w.1)).symm w.2))
      (hS₁.prodMk (D.contMDiff_symm.comp (f := fun w : ℝ × M => (s₂ w.1, w.2))
        (hS₂.prodMk contMDiff_snd)))
    map_zero := fun w => by
      show D.map (s₂ 0) (A.map (s₁ 0) w) = w
      rw [hs₁, hs₂, SmoothReparam.step_of_le h01 le_rfl, SmoothReparam.step_of_le h12 h01.le,
        A.map_zero, D.map_zero]
    map_eq_self := fun t w hw => by
      show D.map (s₂ t) (A.map (s₁ t) w) = w
      rw [A.map_eq_self _ w hw, D.map_eq_self _ w (hP hw)] }, fun z => ⟨?_, ?_⟩⟩
  · show D.map (s₂ 1) (A.map (s₁ 1) z) = _
    rw [h₁₁, h₂₁]
  · show (A.map (s₁ ((1 : unitInterval) : ℝ))).symm
      ((D.map (s₂ ((1 : unitInterval) : ℝ))).symm z) = (A.map ((1 : unitInterval) : ℝ)).symm
      ((D.map ((1 : unitInterval) : ℝ)).symm z)
    rw [Set.Icc.coe_one, h₁₁, h₂₁]

variable [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  [LocallyPathConnectedSpace M] {ι : Type*} [Fintype ι]

/-- An isotopy fixing a larger set fixes the smaller one. -/
def AmbientIsotopy.restrict {P' : Set M} (A : AmbientIsotopy I P') (h : P ⊆ P') :
    AmbientIsotopy I P :=
  { A with map_eq_self := fun t z hz => A.map_eq_self t z (h hz) }

omit [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- **Across one cut.**  Off a closed set that misses the cuts there is a path which crosses a
given cut once, with a given sign, and meets no other cut. -/
theorem exists_crossing_path (F : CutFamily M ι) {P : Set M} (hP : IsClosed P)
    (hPF : Disjoint P F.union) (i : ι) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ a q₀ : M, a ∉ P ∧ a ∉ F.union ∧ q₀ ∉ P ∧ q₀ ∉ F.union ∧ ∃ σ : Path a q₀,
      (∀ t, σ t ∉ P ∧ ∀ j, j ≠ i → σ t ∉ F.curve j) ∧ crossing (F.isCut i) σ = e ∧
        ∀ j, j ≠ i → crossing (F.isCut j) σ = 0 := by
  classical
  obtain ⟨p₀, hp₀⟩ := (F.isConnected i).nonempty
  have hp₀P : p₀ ∉ P := fun h => disjoint_left.1 hPF h (F.mem_union.2 ⟨i, hp₀⟩)
  have hothers : (⋃ j ∈ ({i}ᶜ : Set ι), F.curve j)ᶜ ∈ 𝓝 p₀ := by
    refine ((Set.toFinite _).isClosed_biUnion
      fun j _ => (F.isCut j).isClosed).isOpen_compl.mem_nhds fun h => ?_
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 h
    exact hj (F.eq_of_mem hpj hp₀)
  obtain ⟨U₀, Up, Um, g, hU₀, hpU₀, hU₀N, -, -, -, -, hd, hun, hclp, hclm, hg, hgp, hgm⟩ :=
    (F.isCut i).sides p₀ hp₀ _ (inter_mem (hP.isOpen_compl.mem_nhds hp₀P) hothers)
  set V := pathComponentIn U₀ p₀ with hV
  have hVo : IsOpen V := hU₀.pathComponentIn p₀
  have hVU : V ⊆ U₀ := pathComponentIn_subset
  have hVp : p₀ ∈ V := mem_pathComponentIn_self hpU₀
  obtain ⟨xp, hxpV, hxp⟩ := mem_closure_iff.1 hclp V hVo hVp
  obtain ⟨xm, hxmV, hxm⟩ := mem_closure_iff.1 hclm V hVo hVp
  have hxm' : xm ∉ Up := fun h => disjoint_left.1 hd h hxm
  have hside : ∀ z, z ∈ Up ∪ Um → z ∉ P ∧ z ∉ F.union := fun z hz => by
    obtain ⟨hzU, hzi⟩ := hun.subset hz
    refine ⟨(hU₀N hzU).1, fun h => ?_⟩
    obtain ⟨j, hj⟩ := F.mem_union.1 h
    rcases eq_or_ne j i with rfl | hne
    · exact hzi hj
    · exact (hU₀N hzU).2 (mem_iUnion₂.2 ⟨j, hne, hj⟩)
  suffices h : ∃ a q₀, a ∈ Up ∪ Um ∧ q₀ ∈ Up ∪ Um ∧ ∃ σ : Path a q₀, (∀ t, σ t ∈ U₀) ∧
      crossing (F.isCut i) σ = e by
    obtain ⟨a, q₀, ha, hq, σ, hσU, hσi⟩ := h
    exact ⟨a, q₀, (hside a ha).1, (hside a ha).2, (hside q₀ hq).1, (hside q₀ hq).2, σ,
      fun t => ⟨(hU₀N (hσU t)).1, fun j hj h => (hU₀N (hσU t)).2 (mem_iUnion₂.2 ⟨j, hj, h⟩)⟩,
      hσi, fun j hj => crossing_eq_zero _ _ fun t h =>
        (hU₀N (hσU t)).2 (mem_iUnion₂.2 ⟨j, hj, h⟩)⟩
  rcases he with rfl | rfl
  · have hj : JoinedIn U₀ xm xp := (hxmV : JoinedIn U₀ p₀ xm).symm.trans hxpV
    exact ⟨xm, xp, Or.inr hxm, Or.inl hxp, hj.somePath, hj.somePath_mem,
      crossing_eq_one _ hg hgp hgm _ hj.somePath_mem hxm' hxp⟩
  · have hj : JoinedIn U₀ xp xm := (hxpV : JoinedIn U₀ p₀ xp).symm.trans hxmV
    exact ⟨xp, xm, Or.inl hxp, Or.inr hxm, hj.somePath, hj.somePath_mem,
      crossing_eq_neg_one _ hg hgp hgm _ hj.somePath_mem hxp hxm'⟩

omit [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  [LocallyPathConnectedSpace M] [Fintype ι] in
/-- **Crossings after a drag.**  When an isotopy which fixes `x` drags `q₀` to `q` along `τ`, a
path from `x` to `q` crosses a moved cut as often as it crosses the cut, less the crossings of
`τ`. -/
theorem crossing_comap_drag (F : CutFamily M ι) (D : AmbientIsotopy I P) {W : Set M}
    {q₀ q x : M} {τ : Path q₀ q} (Δ : Drag I W τ) (hD : ∀ t, D.map t = Δ.map t) (hx : x ∈ P)
    (γ : Path x q) (j : ι) : crossing ((F.comap (D.back 1)).isCut j) γ =
      crossing (F.isCut j) γ - crossing (F.isCut j) τ := by
  have hback : D.back 1 q = q₀ := by
    rw [← Δ.map_one, ← hD]
    exact D.back_one_map q₀
  let r : Path q (D.back 1 q) :=
    { toFun := fun t => D.back t q
      continuous_toFun := D.continuous_back.comp (continuous_id.prodMk continuous_const)
      source' := D.back_zero q
      target' := rfl }
  set f := (F.isCut j).circleMap
  have h1 := change_comp_family D.continuous_back D.back_zero f
    (fun t => D.back_eq_self t hx) γ r fun t => rfl
  have h2 := change_inverse_track D.continuous_back D.back_zero f Δ.track (fun t => by
    rw [Δ.track_eq, ← hD]
    exact (D.map (t : ℝ)).toEquiv.symm_apply_apply q₀) r fun t => rfl
  rw [change_eq_of_homotopic f Δ.homotopic] at h2
  show change (f.comp ⟨D.back 1, (D.back 1).continuous⟩) γ -
    (F.cut j (D.back 1 q) - F.cut j (D.back 1 x)) = _
  rw [h1, h2, hback, D.back_eq_self 1 hx]
  simp only [crossing]
  ring

/-- **One finger.**  A cut, a sign and a closed set `P` of points to fix, which has the base
points on the frontier and disconnects none of their components: an isotopy supported in a
compact set and fixing `P` carries a point next to the cut to a new point `q` in the
neighbourhood of a base point `x`, and a path there from `x` to `q` crosses the moved cut once
with that sign and no other moved cut.  The isotopy fixes the other cuts. -/
theorem exists_finger_of_isClosed (F : CutFamily M ι) {b P : Set M}
    (hP : IsClosed P) (hbP : b ⊆ P) (hbc : b ⊆ closure Pᶜ) (hPF : Disjoint P F.union)
    (hT : ∀ x ∈ b, IsPreconnected (connectedComponentIn F.unionᶜ x \ P))
    (hF : ∀ x, x ∉ F.union → ∃ y ∈ b, JoinedIn F.unionᶜ y x) {U : M → Set M}
    (hU : ∀ x ∈ b, IsOpen (U x) ∧ x ∈ U x) (i : ι) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ L : Set M, IsCompact L ∧
      ∃ (D : AmbientIsotopy I (P ∪ Lᶜ ∪ ⋃ j ∈ ({i}ᶜ : Set ι), F.curve j)) (q : M), q ∉ P ∧
      D.back 1 q ∉ F.union ∧
      ∃ x ∈ b, q ∈ U x ∧ ∃ γ : Path x q, (∀ t, γ t ∈ U x) ∧
        crossing ((F.comap (D.back 1)).isCut i) γ = e ∧
        ∀ j, j ≠ i → crossing ((F.comap (D.back 1)).isCut j) γ = 0 := by
  classical
  obtain ⟨a, q₀, haP, haF, hq₀P, hq₀F, σ', hσP, hσi, hσj⟩ := exists_crossing_path F hP hPF i he
  obtain ⟨x, hxb, hxa⟩ := hF a haF
  have hxP : x ∈ P := hbP hxb
  have hxF : x ∉ F.union := fun h => disjoint_left.1 hPF hxP h
  obtain ⟨hUo, hxU⟩ := hU x hxb
  -- the component of the base point
  set T := connectedComponentIn F.unionᶜ x with hTdef
  have hTo : IsOpen T := F.isClosed_union.isOpen_compl.connectedComponentIn
  have hTF : T ⊆ F.unionᶜ := connectedComponentIn_subset _ _
  have haT : a ∈ T := by
    have hpre : IsPreconnected (range hxa.somePath) :=
      isPreconnected_range hxa.somePath.continuous
    exact hpre.subset_connectedComponentIn ⟨0, hxa.somePath.source⟩
      (range_subset_iff.2 hxa.somePath_mem) ⟨1, hxa.somePath.target⟩
  set V₀ := pathComponentIn (U x ∩ T) x with hV₀
  have hV₀o : IsOpen V₀ := (hUo.inter hTo).pathComponentIn x
  have hV₀x : x ∈ V₀ := mem_pathComponentIn_self ⟨hxU, mem_connectedComponentIn hxF⟩
  obtain ⟨q, hqV, hqP⟩ := mem_closure_iff.1 (hbc hxb) V₀ hV₀o hV₀x
  have hxq : JoinedIn (U x ∩ T) x q := hqV
  have hTP : IsPathConnected (T \ P) := by
    rw [← (hTo.sdiff hP).isConnected_iff_isPathConnected]
    exact ⟨⟨a, haT, haP⟩, hT x hxb⟩
  have hqa : JoinedIn (T \ P) q a :=
    hTP.joinedIn q ⟨(hxq.target_mem).2, hqP⟩ a ⟨haT, haP⟩
  set γ := hxq.somePath with hγ
  set η := hqa.somePath with hη
  set N := P ∪ ⋃ j ∈ ({i}ᶜ : Set ι), F.curve j
  have hN : IsClosed N :=
    hP.union ((Set.toFinite _).isClosed_biUnion fun j _ => (F.isCut j).isClosed)
  have hδ : ∀ t, (η.trans σ').symm t ∈ Nᶜ := fun t => by
    have : ∀ s, (η.trans σ') s ∈ Nᶜ := fun s => by
      rw [Path.trans_apply, compl_union]
      split_ifs
      · refine ⟨(hqa.somePath_mem _).2, fun h => ?_⟩
        obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 h
        exact hTF (hqa.somePath_mem _).1 (F.mem_union.2 ⟨j, hj⟩)
      · refine ⟨(hσP _).1, fun h => ?_⟩
        obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 h
        exact (hσP _).2 j hji hj
    exact this _
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hδL⟩ :=
    exists_compact_superset (isCompact_range (η.trans σ').symm.continuous)
  obtain ⟨Δ⟩ := exists_drag (I := I) (hN.isOpen_compl.inter isOpen_interior) (η.trans σ').symm
    (W := Nᶜ ∩ interior L) fun t => ⟨hδ t, hδL (mem_range_self t)⟩
  let D : AmbientIsotopy I (P ∪ Lᶜ ∪ ⋃ j ∈ ({i}ᶜ : Set ι), F.curve j) :=
    { map := Δ.map
      contMDiff_map := Δ.contMDiff_map
      contMDiff_symm := Δ.contMDiff_symm
      map_zero := Δ.map_zero
      map_eq_self := fun t z hz => Δ.map_of_notMem t z fun h =>
        hz.elim (fun hz => hz.elim (fun hz => h.1 (Or.inl hz))
          fun hz => hz (interior_subset h.2)) fun hz => h.1 (Or.inr hz) }
  have hback : D.back 1 q = q₀ := by
    rw [← Δ.map_one]
    exact D.back_one_map q₀
  refine ⟨L, hL, D, q, hqP, hback.symm ▸ hq₀F, x, hxb, hxq.target_mem.1, γ,
    fun t => (hxq.somePath_mem t).1, ?_⟩
  have key : ∀ j, crossing ((F.comap (D.back 1)).isCut j) γ = crossing (F.isCut j) σ' := by
    intro j
    have h3 : crossing (F.isCut j) γ = 0 :=
      crossing_eq_zero _ _ fun t h => hTF (hxq.somePath_mem t).2 (F.mem_union.2 ⟨j, h⟩)
    have h4 : crossing (F.isCut j) η = 0 :=
      crossing_eq_zero _ _ fun t h => hTF (hqa.somePath_mem t).1 (F.mem_union.2 ⟨j, h⟩)
    rw [crossing_comap_drag F D Δ (fun _ => rfl) (Or.inl (Or.inl hxP)) γ j, crossing_symm, crossing_trans,
      h3, h4, zero_add, zero_sub, neg_neg]
  exact ⟨(key i).trans hσi, fun j hj => (key j).trans (hσj j hj)⟩

/-- **Fingers for every cut of a set `R` and every sign**, supported in a compact set and fixing
a closed set and the cuts outside `R`. -/
theorem exists_fingers_of_mem (hE : 1 < Module.rank ℝ E) (F : CutFamily M ι) (R : Set ι)
    {b P : Set M}
    (hP : IsClosed P) (hbP : b ⊆ P) (hbc : b ⊆ closure Pᶜ) (hPF : Disjoint P F.union)
    (hT : ∀ x ∈ b, IsPreconnected (connectedComponentIn F.unionᶜ x \ P))
    (hF : ∀ x, x ∉ F.union → ∃ y ∈ b, JoinedIn F.unionᶜ y x) {U : M → Set M}
    (hU : ∀ x ∈ b, IsOpen (U x) ∧ x ∈ U x) :
    ∃ L : Set M, IsCompact L ∧ ∃ (A : AmbientIsotopy I (P ∪ Lᶜ ∪ ⋃ j ∈ Rᶜ, F.curve j))
      (Q : Set M), Q.Finite ∧ Disjoint Q P ∧ Disjoint Q (F.comap (A.back 1)).union ∧
      ∀ i ∈ R, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ x ∈ b, ∃ y ∈ Q, y ∈ U x ∧ ∃ γ : Path x y,
        (∀ t, γ t ∈ U x) ∧ crossing ((F.comap (A.back 1)).isCut i) γ = e ∧
        ∀ j, j ≠ i → crossing ((F.comap (A.back 1)).isCut j) γ = 0 := by
  classical
  let sgn : Bool → ℝ := fun s => if s then 1 else -1
  suffices h : ∀ s : Finset (ι × Bool), (∀ k ∈ s, k.1 ∈ R) →
      ∃ L : Set M, IsCompact L ∧ ∃ (A : AmbientIsotopy I (P ∪ Lᶜ ∪ ⋃ j ∈ Rᶜ, F.curve j))
        (Q : Set M), Q.Finite ∧ Disjoint Q P ∧ Disjoint Q (F.comap (A.back 1)).union ∧
        ∀ k ∈ s, ∃ x ∈ b, ∃ y ∈ Q, y ∈ U x ∧ ∃ γ : Path x y, (∀ t, γ t ∈ U x) ∧
          crossing ((F.comap (A.back 1)).isCut k.1) γ = sgn k.2 ∧
          ∀ j, j ≠ k.1 → crossing ((F.comap (A.back 1)).isCut j) γ = 0 by
    obtain ⟨L, hL, A, Q, hQ, hQP, hQF, h⟩ :=
      h (Finset.univ.filter fun k => k.1 ∈ R) fun k hk => (Finset.mem_filter.1 hk).2
    refine ⟨L, hL, A, Q, hQ, hQP, hQF, fun i hi e he => ?_⟩
    rcases he with rfl | rfl
    · simpa [sgn] using h (i, true) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    · simpa [sgn] using h (i, false) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  intro s hsR
  induction s using Finset.induction with
  | empty =>
    exact ⟨∅, isCompact_empty, AmbientIsotopy.refl, ∅, finite_empty, by simp, by simp, by simp⟩
  | insert k s _ ih =>
    obtain ⟨L₁, hL₁, A, Q, hQ, hQP, hQF, hw⟩ :=
      ih fun k' hk' => hsR k' (Finset.mem_insert_of_mem hk')
    have hPA : ∀ z ∈ P, A.back 1 z = z := fun z hz => A.back_eq_self 1 (Or.inl (Or.inl hz))
    have hdis : Disjoint (P ∪ Q) (F.comap (A.back 1)).union := by
      refine disjoint_union_left.2 ⟨disjoint_left.2 fun z hz h => ?_, hQF⟩
      rw [F.union_comap, mem_preimage, hPA z hz] at h
      exact disjoint_left.1 hPF hz h
    have hF' : ∀ x, x ∉ (F.comap (A.back 1)).union →
        ∃ y ∈ b, JoinedIn (F.comap (A.back 1)).unionᶜ y x := by
      intro x hx
      rw [F.union_comap] at hx
      obtain ⟨y, hy, hj⟩ := hF _ hx
      refine ⟨y, hy, ?_⟩
      have hAy : A.map 1 y = y := A.map_eq_self 1 y (Or.inl (Or.inl (hbP hy)))
      refine ⟨(hj.somePath.map (A.map 1).continuous).cast hAy.symm (A.map_back_one x).symm,
        fun t h => ?_⟩
      rw [F.union_comap, mem_preimage, Path.cast_coe, Path.map_coe, Function.comp_apply,
        A.back_one_map] at h
      exact hj.somePath_mem t h
    have hsgn : sgn k.2 = 1 ∨ sgn k.2 = -1 := by cases k.2 <;> simp [sgn]
    have hbQ : ∀ z ∈ b, z ∉ Q := fun z hz hzQ => disjoint_left.1 hQP hzQ (hbP hz)
    have hbc' : b ⊆ closure (P ∪ Q)ᶜ := fun z hz => by
      rw [compl_union, inter_comm]
      exact hQ.isClosed.isOpen_compl.inter_closure ⟨hbQ z hz, hbc hz⟩
    -- moved components of the base points stay connected off the fixed points
    have hT' : ∀ z ∈ b,
        IsPreconnected (connectedComponentIn (F.comap (A.back 1)).unionᶜ z \ (P ∪ Q)) := by
      intro z hz
      have hzF : z ∈ F.unionᶜ := fun h => disjoint_left.1 hPF (hbP hz) h
      let e : M ≃ₜ M := (A.back 1).symm
      have he : ∀ w ∈ P, e w = w := fun w hw => (A.back 1).symm_apply_eq.2 (hPA w hw).symm
      have himg : (F.comap (A.back 1)).unionᶜ = e '' F.unionᶜ := by
        rw [F.union_comap, ← preimage_compl, ← Homeomorph.preimage_symm]
        rfl
      have hTe : connectedComponentIn (F.comap (A.back 1)).unionᶜ z \ P =
          e '' (connectedComponentIn F.unionᶜ z \ P) := by
        rw [image_sdiff e.injective, e.image_connectedComponentIn hzF, himg, he z (hbP hz),
          image_congr he, image_id']
      have ho : IsOpen (connectedComponentIn (F.comap (A.back 1)).unionᶜ z \ P) :=
        ((F.comap (A.back 1)).isClosed_union.isOpen_compl.connectedComponentIn).sdiff hP
      rw [← sdiff_sdiff]
      refine Manifold.isPreconnected_diff_finite (I := I) hE ho ?_
        (fun _ _ => BoundarylessManifold.isInteriorPoint (I := I)) hQ
      rw [hTe]
      exact (hT z hz).image e e.continuous.continuousOn
    obtain ⟨L₂, hL₂, D, q, hqP, hqF, x, hxb, hqU, γ, hγU, hγi, hγj⟩ :=
      exists_finger_of_isClosed (I := I) (F.comap (A.back 1)) (hP.union hQ.isClosed)
        (hbP.trans subset_union_left) hbc' hdis hT' hF' hU k.1 hsgn
    -- the cuts outside `R` are still in place
    have hR : ∀ j ∈ Rᶜ, F.curve j ⊆ (F.comap (A.back 1)).curve j := fun j hj z hz => by
      show A.back 1 z ∈ F.curve j
      rwa [A.back_eq_self 1 (Or.inr (mem_biUnion hj hz))]
    have hL : P ∪ (L₁ ∪ L₂)ᶜ ∪ (⋃ j ∈ Rᶜ, F.curve j) ⊆ P ∪ L₁ᶜ ∪ (⋃ j ∈ Rᶜ, F.curve j) ∧
        P ∪ (L₁ ∪ L₂)ᶜ ∪ (⋃ j ∈ Rᶜ, F.curve j) ⊆
          (P ∪ Q) ∪ L₂ᶜ ∪ ⋃ j ∈ ({k.1}ᶜ : Set ι), (F.comap (A.back 1)).curve j := by
      refine ⟨union_subset_union_left _
        (union_subset_union_right _ (compl_subset_compl.2 subset_union_left)),
        union_subset_union (union_subset_union subset_union_left
          (compl_subset_compl.2 subset_union_right)) (iUnion₂_subset fun j hj z hz => ?_)⟩
      exact mem_biUnion (show j ∈ ({k.1}ᶜ : Set ι) from fun h =>
        hj (mem_singleton_iff.1 h ▸ hsR k (Finset.mem_insert_self k s))) (hR j hj hz)
    obtain ⟨B, hB⟩ := (A.restrict hL.1).exists_trans hL.2 D
    have hfun : ∀ j, (F.comap (B.back 1)).cut j = ((F.comap (A.back 1)).comap (D.back 1)).cut j :=
      fun j => funext fun z => congrArg (F.cut j) (hB z).2
    refine ⟨L₁ ∪ L₂, hL₁.union hL₂, B, insert q Q, hQ.insert q, disjoint_left.2 fun z hz hzP => ?_,
      disjoint_left.2 fun z hz hzF => ?_, fun k' hk' => ?_⟩
    · rcases hz with rfl | hz
      · exact hqP (Or.inl hzP)
      · exact disjoint_left.1 hQP hz hzP
    · rw [F.union_comap, mem_preimage, (hB z).2] at hzF
      rcases hz with rfl | hz
      · rw [F.union_comap] at hqF
        exact hqF hzF
      · rw [D.back_eq_self 1 (Or.inl (Or.inl (Or.inr hz)))] at hzF
        exact disjoint_left.1 hQF hz (by rw [F.union_comap]; exact hzF)
    · rcases Finset.mem_insert.1 hk' with rfl | hk'
      · refine ⟨x, hxb, q, mem_insert _ _, hqU, γ, hγU, ?_, fun j hj => ?_⟩
        · rw [crossing_congr _ (((F.comap (A.back 1)).comap (D.back 1)).isCut k'.1) (hfun _) γ]
          exact hγi
        · rw [crossing_congr _ (((F.comap (A.back 1)).comap (D.back 1)).isCut j) (hfun _) γ]
          exact hγj j hj
      · obtain ⟨x', hx', y', hy', hyU, γ', hγ', h1, h2⟩ := hw k' hk'
        have hkeep : ∀ j, crossing ((F.comap (B.back 1)).isCut j) γ' =
            crossing ((F.comap (A.back 1)).isCut j) γ' := fun j => by
          refine (crossing_congr ((F.comap (B.back 1)).isCut j)
            (((F.comap (A.back 1)).comap (D.back 1)).isCut j) (hfun j) γ').trans ?_
          exact crossing_comp_eq_self (e := D.back) D.continuous_back D.back_zero
            ((F.comap (A.back 1)).isCut j)
            (fun t => D.back_eq_self t (Or.inl (Or.inl (Or.inl (hbP hx')))))
            (fun t => D.back_eq_self t (Or.inl (Or.inl (Or.inr hy')))) γ'
        exact ⟨x', hx', y', mem_insert_of_mem _ hy', hyU, γ', hγ', (hkeep _).trans h1,
          fun j hj => (hkeep j).trans (h2 j hj)⟩

/-- **Fingers for every cut and sign**, supported in a compact set and fixing a closed set. -/
theorem exists_fingers_of_isClosed (hE : 1 < Module.rank ℝ E) (F : CutFamily M ι) {b P : Set M}
    (hP : IsClosed P) (hbP : b ⊆ P) (hbc : b ⊆ closure Pᶜ) (hPF : Disjoint P F.union)
    (hT : ∀ x ∈ b, IsPreconnected (connectedComponentIn F.unionᶜ x \ P))
    (hF : ∀ x, x ∉ F.union → ∃ y ∈ b, JoinedIn F.unionᶜ y x) {U : M → Set M}
    (hU : ∀ x ∈ b, IsOpen (U x) ∧ x ∈ U x) :
    ∃ L : Set M, IsCompact L ∧ ∃ (A : AmbientIsotopy I (P ∪ Lᶜ)) (Q : Set M), Q.Finite ∧
      Disjoint Q P ∧ Disjoint Q (F.comap (A.back 1)).union ∧
      ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ x ∈ b, ∃ y ∈ Q, y ∈ U x ∧ ∃ γ : Path x y,
        (∀ t, γ t ∈ U x) ∧ crossing ((F.comap (A.back 1)).isCut i) γ = e ∧
        ∀ j, j ≠ i → crossing ((F.comap (A.back 1)).isCut j) γ = 0 :=
  let ⟨L, hL, A, Q, hQ, hQP, hQF, h⟩ :=
    exists_fingers_of_mem (I := I) hE F univ hP hbP hbc hPF hT hF hU
  ⟨L, hL, A.restrict subset_union_left, Q, hQ, hQP, hQF, fun i => h i trivial⟩

omit [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  [LocallyPathConnectedSpace M] in
/-- A finite set has a dense complement in a manifold of positive dimension. -/
theorem dense_compl_of_finite [T1Space M] [Nontrivial E] (J : ModelWithCorners ℝ E H)
    [BoundarylessManifold J M] {P : Set M} (hP : P.Finite) :
    Dense Pᶜ := by
  have : ∀ x : M, (𝓝[≠] x).NeBot := fun x => ⟨fun h => by
    have hx : ({x} : Set M) ∈ 𝓝 x :=
      ((isOpen_singleton_iff_punctured_nhds x).2 h).mem_nhds rfl
    have hi : extChartAt J x x ∈ interior (range J) :=
      BoundarylessManifold.isInteriorPoint (I := J) (x := x)
    have := image_mem_map (m := extChartAt J x) hx
    rw [map_extChartAt_nhds, nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hi)] at this
    rw [image_singleton, mem_nhds_iff] at this
    obtain ⟨t, ht, hto, hxt⟩ := this
    exact not_isOpen_singleton (extChartAt J x x)
      ((subset_singleton_iff_eq.1 ht).resolve_left (nonempty_of_mem hxt).ne_empty ▸ hto)⟩
  rw [compl_eq_univ_sdiff]
  exact Dense.sdiff_finite dense_univ hP

/-- **Fingers fixing a finite set.** -/
theorem exists_fingers (hE : 1 < Module.rank ℝ E) (F : CutFamily M ι) {b P : Set M}
    (hb : b ⊆ P) (hP : P.Finite) (hPF : Disjoint P F.union)
    (hF : ∀ x, x ∉ F.union → ∃ y ∈ b, JoinedIn F.unionᶜ y x) {U : M → Set M}
    (hU : ∀ x ∈ b, IsOpen (U x) ∧ x ∈ U x) :
    ∃ (A : AmbientIsotopy I P) (Q : Set M), Q.Finite ∧ Disjoint Q P ∧
      Disjoint Q (F.comap (A.back 1)).union ∧
      ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ x ∈ b, ∃ y ∈ Q, y ∈ U x ∧ ∃ γ : Path x y,
        (∀ t, γ t ∈ U x) ∧ crossing ((F.comap (A.back 1)).isCut i) γ = e ∧
        ∀ j, j ≠ i → crossing ((F.comap (A.back 1)).isCut j) γ = 0 := by
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  obtain ⟨L, -, A, h⟩ := exists_fingers_of_isClosed (I := I) hE F hP.isClosed hb
    (fun z _ => dense_compl_of_finite I hP z) hPF
    (fun z _ => Manifold.isPreconnected_diff_finite hE
      F.isClosed_union.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn
      (fun _ _ => BoundarylessManifold.isInteriorPoint (I := I)) hP) hF hU
  exact ⟨A.restrict subset_union_left, h⟩

/-- **Fingers give a witness.**  After the fingers the tips form a witness against every second
family which misses the neighbourhoods of the base points and whose complement has a base point
in every component. -/
theorem exists_fingers_isWitness (hE : 1 < Module.rank ℝ E) (F : CutFamily M ι) {b P : Set M}
    (hb : b ⊆ P) (hP : P.Finite) (hPF : Disjoint P F.union)
    (hF : ∀ x, x ∉ F.union → ∃ y ∈ b, JoinedIn F.unionᶜ y x) {U : M → Set M}
    (hU : ∀ x ∈ b, IsOpen (U x) ∧ x ∈ U x) :
    ∃ (A : AmbientIsotopy I P) (Q : Set M), Q.Finite ∧ Disjoint Q P ∧
      Disjoint Q (F.comap (A.back 1)).union ∧ Q ⊆ ⋃ x ∈ b, U x ∧
      ∀ {κ : Type} [Fintype κ] (G : CutFamily M κ), (∀ x ∈ b, Disjoint (U x) G.union) →
        (∀ x, x ∉ G.union → ∃ y ∈ b, JoinedIn G.unionᶜ y x) →
        IsWitness (F.comap (A.back 1)) G b Q := by
  obtain ⟨A, Q, hQ, hQP, hQF, h⟩ := exists_fingers (I := I) hE F hb hP hPF hF hU
  refine ⟨A, Q ∩ ⋃ x ∈ b, U x, hQ.inter_of_left _, hQP.mono_left inter_subset_left,
    hQF.mono_left inter_subset_left, inter_subset_right, fun G hGU hG => ?_⟩
  refine isWitness_of_crossing (fun i e he => ?_) hG
  obtain ⟨x, hx, y, hy, hyU, γ, hγU, h1, h2⟩ := h i e he
  exact ⟨x, hx, y, ⟨hy, mem_iUnion₂.2 ⟨x, hx, hyU⟩⟩, γ,
    fun t h' => disjoint_left.1 (hGU x hx) (hγU t) h', h1, h2⟩

end FloerAnalysis.Isotopy
