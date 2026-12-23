import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Members
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkProjections
import Canon.CobordismSingularities.Structured.Proofs.Excision.WallExtension

/-!
# Regular walls glue over closed covers

When the links have local projections, walls which are translated near the corners of the links,
have a continuous choice and are regular over finitely many closed pieces of the parameters near
each are regular: near a point the family is a graph, so its points with the frames of their
values are seen on a whole neighbourhood, and the piecewise families extend through the
projections.

## Main definitions

* `CobordismSingularities.Structured.Excision.changeDim r R`: coordinates added or forgotten.
* `CobordismSingularities.Structured.Excision.frameClass`: the frame of a value up to rotation.
* `CobordismSingularities.Structured.Excision.classWalls`: the walls of classes over points.

## Main results

* `CobordismSingularities.Structured.Excision.exists_projection_part`: a family is near each of
  its points the image of a projection.
* `CobordismSingularities.Structured.Excision.isRegularWalls_classWalls`,
  `isRegularWalls_memberWalls`: the gluing.
* `CobordismSingularities.Structured.Excision.IsConfigFamily.glue`: families of configurations
  glue along finite closed covers.
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ} {P : Type} [TopologicalSpace P]

/-- Extension by zeros as a linear map. -/
def extendZeroₗ (r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] ℕ → ℝ where
  toFun := extendZero r
  map_add' z z' := funext fun q ↦ by
    simp only [extendZero, Pi.add_apply]
    split <;> simp
  map_smul' c z := funext fun q ↦ by
    simp only [extendZero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> simp

/-- Coordinates added by zeros or forgotten. -/
def changeDim (r R : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin R → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.funLeft ℝ ℝ ((↑) : Fin R → ℕ)).comp (extendZeroₗ r))

/-- A coordinate after a change of dimension. -/
theorem changeDim_apply {r R : ℕ} (z : Fin r → ℝ) (q : Fin R) :
    changeDim r R z q = extendZero r z q :=
  rfl

/-- Read with enough coordinates nothing is lost. -/
theorem extendZero_changeDim {r R : ℕ} (h : r ≤ R) (z : Fin r → ℝ) :
    extendZero R (changeDim r R z) = extendZero r z := by
  funext q
  simp only [extendZero, changeDim_apply]
  split_ifs <;> first | rfl | omega

/-- Coordinates of one sequence read in two lengths. -/
theorem changeDim_eq {r R : ℕ} {z : Fin r → ℝ} {z' : Fin R → ℝ}
    (h : extendZero r z = extendZero R z') : changeDim r R z = z' :=
  funext fun q ↦ by
    rw [changeDim_apply, h]
    exact dif_pos q.isLt

/-- The frame of a value up to rotation. -/
def frameClass {i : Fin (k + 1)} : StratumValue X i →
    MulAction.orbitRel.Quotient (Matrix.orthogonalGroup (Fin (n - (i : ℕ))) ℝ) (X.Frame i) :=
  Quotient.map Rep.frame fun _ _ h ↦
    let ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
    MulAction.orbitRel_apply.2 ⟨g, congrArg Rep.frame hg⟩

/-- The frames of values vary continuously. -/
theorem continuous_frameClass {i : Fin (k + 1)} : Continuous (frameClass (X := X) (i := i)) :=
  (continuous_quot_mk.comp (continuous_fst.comp Rep.continuous_frame_vec)).quotient_lift _

/-- Maps smooth along fibres that rotations do not change descend to orbits. -/
theorem isSmoothAlongFibres_descend {G Y E F : Type} [Group G] [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set Y} {W : Set E} (hW : IsOpen W)
    (hU : IsOpen U) {p : Y → E → F} (hinv : ∀ g : G, ∀ y ∈ U, p (g • y) = p y)
    (hp : IsSmoothAlongFibres (fun q : E × Y ↦ p q.2 q.1) (W ×ˢ U)) :
    IsSmoothAlongFibres (fun q : E × MulAction.orbitRel.Quotient G Y ↦ p q.2.out q.1)
      (W ×ˢ (Quotient.mk (MulAction.orbitRel G Y) '' U)) := by
  have hout : ∀ y ∈ U, p (Quotient.mk (MulAction.orbitRel G Y) y).out = p y := fun y hy ↦ by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.mk_out (s := MulAction.orbitRel G Y) y)
    rw [← hg]
    exact hinv g y hy
  refine ⟨?_, fun l ↦ ?_⟩
  · rintro ⟨e, _⟩ ⟨he, y, hy, rfl⟩
    simp only [hout y hy]
    exact hp.1 (e, y) ⟨he, hy⟩
  · rintro ⟨e, _⟩ ⟨he, y, hy, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine ((IsOpenQuotientMap.id.prodMap
      MulAction.isOpenQuotientMap_quotientMk).continuousAt_comp_iff (x := (e, y))).1 ?_
    have hopen : W ×ˢ U ∈ 𝓝 (e, y) := (hW.prod hU).mem_nhds ⟨he, hy⟩
    refine ((hp.2 l).continuousAt hopen).congr ?_
    filter_upwards [hopen] with q hq
    show _ = iteratedFDeriv ℝ l (fun x ↦ p (Quotient.mk (MulAction.orbitRel G Y) q.2).out x) q.1
    rw [hout _ hq.2]

/-- **A family is near each of its points the image of a continuous projection.** -/
theorem exists_projection_part (F : ParamFamily n n m K P) {β : Fin m} {x₀ : Ambient n × P}
    (hx₀ : x₀ ∈ F.part β) :
    ∃ U : Set (Ambient n × P), IsOpen U ∧ x₀ ∈ U ∧ ∃ π : Ambient n × P → Ambient n × P,
      ContinuousOn π U ∧ (∀ x ∈ U, π x ∈ F.part β) ∧ ∀ x ∈ U, x ∈ F.part β → π x = x := by
  obtain ⟨N, hN⟩ := F.isFamily β
  let tr : Ambient n × P → ((Fin N → ℝ) × (Fin n → ℝ)) × P :=
    fun x ↦ ((fun q ↦ x.1.1 q, x.1.2), x.2)
  have htr : Continuous tr := by fun_prop
  have hincl : ∀ x ∈ F.part β, paramIncl N (tr x) = x := fun x hx ↦ by
    refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
    show (if h : q < N then x.1.1 q else 0) = x.1.1 q
    split_ifs with h
    · rfl
    · exact (hN.eq_zero x hx q (not_lt.1 h)).symm
  obtain ⟨Φ, L, hxΦ, -, hΦ2, -, -, hΦm⟩ := hN.isFibrewiseSubmanifold (tr x₀) (by
    show paramIncl N (tr x₀) ∈ F.part β
    rwa [hincl x₀ hx₀])
  obtain ⟨πL, hπL⟩ := L.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype L)
  let πc : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] L := LinearMap.toContinuousLinearMap πL
  let y : Ambient n × P → ((Fin N → ℝ) × (Fin n → ℝ)) × P :=
    fun x ↦ ((πc (Φ (tr x)).1 : (Fin N → ℝ) × (Fin n → ℝ)), x.2)
  have hy : ContinuousOn y (tr ⁻¹' Φ.source) :=
    ((L.subtypeL.comp πc).continuous.comp_continuousOn (continuous_fst.comp_continuousOn
      (Φ.continuousOn.comp htr.continuousOn fun _ h ↦ h))).prodMk continuous_snd.continuousOn
  let π : Ambient n × P → Ambient n × P := fun x ↦ paramIncl N (Φ.symm (y x))
  have hfix : ∀ x ∈ F.part β, tr x ∈ Φ.source → y x = Φ (tr x) := fun x hx hxs ↦ by
    have hmem : (Φ (tr x)).1 ∈ L := (hΦm _ hxs).1 (by
      show paramIncl N (tr x) ∈ F.part β
      rwa [hincl x hx])
    refine Prod.ext ?_ (hΦ2 _ hxs).symm
    exact congrArg Subtype.val (LinearMap.congr_fun hπL ⟨_, hmem⟩)
  refine ⟨tr ⁻¹' Φ.source ∩ y ⁻¹' Φ.target,
    hy.isOpen_inter_preimage (Φ.open_source.preimage htr) Φ.open_target,
    ⟨hxΦ, by
      show y x₀ ∈ Φ.target
      rw [hfix x₀ hx₀ hxΦ]
      exact Φ.map_source hxΦ⟩, π, ?_, fun x hx ↦ ?_, fun x hx hxM ↦ ?_⟩
  · exact ((continuous_paramIncl N).comp_continuousOn (Φ.symm.continuousOn.comp
      (hy.mono inter_subset_left) fun _ h ↦ h.2))
  · refine (hΦm _ (Φ.map_target hx.2)).2 ?_
    rw [Φ.right_inv hx.2]
    exact (πc (Φ (tr x)).1).2
  · show paramIncl N (Φ.symm (y x)) = x
    rw [hfix x hxM hx.1, Φ.left_inv hx.1, hincl x hxM]

/-- Rotations fix the zero components. -/
theorem rotBox_zero {c : ℕ} (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) :
    rotBox g (0 : Fin n → ℝ) = 0 :=
  funext fun d ↦ by simp [rotBox, frameSMul]

/-- Rotated representatives have the same walls on vectors without components in the box. -/
theorem mem_walls_smul_iff {i : Fin k} (g : Matrix.orthogonalGroup (Fin (n - (i.succ : ℕ))) ℝ)
    (r : StratumRep X i.succ) {j : ℕ} {e u : ℕ → ℝ} {o : (ℕ → ℝ) × (ℕ → ℝ)} :
    ((e, (u, 0)), o) ∈ (g • r).walls j ↔ ((e, (u, 0)), o) ∈ r.walls j := by
  show ((e, (u, rotBox g⁻¹ (0 : Fin n → ℝ))), o) ∈ r.walls j ↔ _
  rw [rotBox_zero]

/-- The walls of classes of representatives given over some points. -/
def classWalls {i : Fin k} (D : Set (Ambient n × P)) (κ : D → StratumValue X i.succ) (j : ℕ) :
    Set ((((Ambient n × P) × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ))) :=
  {w | ∃ (h : w.1.1.1 ∈ D) (r : StratumRep X i.succ),
    κ ⟨_, h⟩ = Quotient.mk _ r ∧ r.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ r.walls j}

/-- **Regular walls glue.**  Over points which are near each of them the image of a projection,
walls of continuous classes with translations and a continuous choice which are, near each
parameter, regular over finitely many closed pieces are regular. -/
theorem isRegularWalls_classWalls (hX : HasLinkProjections X) {i : Fin k}
    {D : Set (Ambient n × P)} {κ : D → StratumValue X i.succ} (hκ : Continuous κ)
    (hproj : ∀ x ∈ D, ∃ U : Set (Ambient n × P), IsOpen U ∧ x ∈ U ∧
      ∃ π : Ambient n × P → Ambient n × P,
        ContinuousOn π U ∧ (∀ y ∈ U, π y ∈ D) ∧ ∀ y ∈ U, y ∈ D → π y = y)
    (hwalls : ∀ x r, κ x = Quotient.mk _ r → IsWalls i r)
    (htr : ∀ x₀, ∀ i' : Fin (i : ℕ), ∃ c > 0, ∀ᶠ x in 𝓝 x₀, ∀ r, κ x = Quotient.mk _ r →
      IsTranslated i i' c r)
    {j : ℕ}
    (hcont : ∃ g, ContinuousOn g (Prod.fst '' classWalls D κ j) ∧
      ∀ w ∈ classWalls D κ j, w.2 = g w.1)
    (hpieces : ∀ s₀, ∃ (ι : Type) (_ : Finite ι) (C : ι → Set P), (∀ c, IsClosed (C c)) ∧
      (∀ᶠ s in 𝓝 s₀, ∃ c, s ∈ C c) ∧
      ∀ c, IsRegularWalls ((fun w : (((Ambient n × C c) × X.Frame i.succ) ×
          ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)) ↦
        ((((w.1.1.1.1, (w.1.1.1.2 : P)), w.1.1.2), w.1.2), w.2)) ⁻¹' classWalls D κ j)) :
    IsRegularWalls (classWalls D κ j) := by
  classical
  refine ⟨hcont, fun w₀ hw₀ ↦ ?_⟩
  set x₀ : Ambient n × P := w₀.1.1.1
  obtain ⟨hx₀, r₀, hr₀, hfr₀, hmem₀⟩ := hw₀
  have hj : j ≤ i := by
    by_contra h
    exact Set.eq_empty_iff_forall_notMem.1 ((hwalls ⟨x₀, hx₀⟩ r₀ hr₀).empty j (not_le.1 h)) _ hmem₀
  let jF : Fin ((i : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hdom : ∀ r : StratumRep X i.succ, IsWalls i r → ∀ e u,
      (∃ o, ((e, (u, 0)), o) ∈ r.walls j) ↔ (e, u) ∈ linkVectorsAt X i r.frame jF :=
    fun r hr e u ↦ hr.domain jF e (u, 0)
  -- the projection and the width of the translations
  choose cw hcw hevw using htr ⟨x₀, hx₀⟩
  obtain ⟨c, hc, hcle⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i', c ≤ cw i' :=
    ⟨Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin (i : ℕ)) ↦ o.elim 1 cw),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ by cases o <;> simp [hcw],
      fun i' ↦ Finset.inf'_le (fun o : Option (Fin (i : ℕ)) ↦ o.elim 1 cw)
        (Finset.mem_univ (some i'))⟩
  obtain ⟨UX, R, T, _, W, θ, I, p, hUX, hf₀, hinv, hchart, hlink⟩ := hX i jF r₀.frame c hc
  obtain ⟨U₁, hU₁, hx₀U₁, π, hπc, hπM, hπfix⟩ := hproj x₀ hx₀
  -- the points whose classes have frames near the given one, with translations of width `c`
  let Ub := Quotient.mk (MulAction.orbitRel
    (Matrix.orthogonalGroup (Fin (n - (i.succ : ℕ))) ℝ) (X.Frame i.succ)) '' UX
  have hUb : IsOpen Ub := MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ hUX
  have hgood : ∀ᶠ x in 𝓝 (⟨x₀, hx₀⟩ : D), frameClass (κ x) ∈ Ub ∧
      ∀ i', ∀ r, κ x = Quotient.mk _ r → IsTranslated i i' (cw i') r := by
    refine ((continuous_frameClass.comp hκ).tendsto ⟨x₀, hx₀⟩ |>.eventually
      (hUb.eventually_mem ⟨r₀.frame, hf₀, ?_⟩)).and (eventually_all.2 hevw)
    show Quotient.mk _ r₀.frame = frameClass (κ ⟨x₀, hx₀⟩)
    rw [hr₀]
    rfl
  rw [Filter.Eventually, nhds_subtype, mem_comap] at hgood
  obtain ⟨G, hG, hGsub⟩ := hgood
  -- the pieces through the parameter
  obtain ⟨ι, _, C, hC, hcovC, hreg⟩ := hpieces x₀.2
  have hι : ∀ c' : {c // x₀.2 ∈ C c}, ∃ O : Set (Ambient n × P), IsOpen O ∧ x₀ ∈ O ∧
      ∃ (r r' : ℕ) (Ψ : Ambient n × C c'.1 → (Fin r → ℝ) → (Fin r' → ℝ)),
        IsSmoothFamily {y | (y.1, (y.2 : P)) ∈ O} Ψ ∧
        ∀ w : (((Ambient n × C c'.1) × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n)) ×
            ((ℕ → ℝ) × (ℕ → ℝ)),
          ((((w.1.1.1.1, (w.1.1.1.2 : P)), w.1.1.2), w.1.2), w.2) ∈ classWalls D κ j →
          (w.1.1.1.1, (w.1.1.1.2 : P)) ∈ O → w.1.2.2.2 = 0 → ∃ e u : Fin r → ℝ,
            w.1.2.1 = extendZero r e ∧ w.1.2.2.1 = extendZero r u ∧
              w.2 = (extendZero r' (Ψ w.1.1.1 e),
                extendZero r' (fderiv ℝ (Ψ w.1.1.1) e u)) := by
    intro c'
    obtain ⟨U, hU, hxU, r, r', Ψ, hs, hrep⟩ := (hreg c'.1).2
      ((((x₀.1, (⟨x₀.2, c'.2⟩ : C c'.1)), w₀.1.1.2), w₀.1.2), w₀.2)
      ⟨hx₀, r₀, hr₀, hfr₀, hmem₀⟩
    obtain ⟨O, hO, hOU⟩ :=
      (Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal :
        Topology.IsInducing (Prod.map id Subtype.val :
          Ambient n × C c'.1 → Ambient n × P)).isOpen_iff.1 hU
    subst hOU
    exact ⟨O, hO, hxU, r, r', Ψ, hs, hrep⟩
  choose O hO hxO rc rc' Ψ hΨ hΨrep using hι
  cases nonempty_fintype {c // x₀.2 ∈ C c}
  let R' : ℕ := max k (Finset.univ.sup rc')
  -- the neighbourhood
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ U₁ ∧ x ∈ G ∧ (∀ c', x ∈ O c') ∧
      ∃ c' : {c // x₀.2 ∈ C c}, x.2 ∈ C c'.1 := by
    have h₁ : ∀ᶠ s in 𝓝 x₀.2, ∃ c' : {c // x₀.2 ∈ C c}, s ∈ C c'.1 := by
      have hmiss : ∀ᶠ s in 𝓝 x₀.2, ∀ c, s ∈ C c → x₀.2 ∈ C c := eventually_all.2 fun c ↦ by
        by_cases hc : x₀.2 ∈ C c
        · exact Eventually.of_forall fun _ _ ↦ hc
        · exact ((hC c).isOpen_compl.eventually_mem hc).mono fun s hs hs' ↦ absurd hs' hs
      filter_upwards [hcovC, hmiss] with s hs hm
      obtain ⟨c, hc⟩ := hs
      exact ⟨⟨c, hm c hc⟩, hc⟩
    filter_upwards [hU₁.eventually_mem hx₀U₁, hG,
      eventually_all.2 fun c' ↦ (hO c').eventually_mem (hxO c'),
      (continuous_snd.tendsto x₀).eventually h₁] with x a b c d
    exact ⟨a, b, c, d⟩
  obtain ⟨U₂, hsub, hU₂, hx₀U₂⟩ := mem_nhds_iff.1 hev
  let U' : Set (Ambient n × P) := U₂ ∩ π ⁻¹' U₂
  have hU' : IsOpen U' :=
    (hπc.mono fun x hx ↦ (hsub hx).1).isOpen_inter_preimage hU₂ hU₂
  have hmemU' : ∀ x ∈ U₂, x ∈ D → x ∈ U' := fun x hx hxM ↦
    ⟨hx, by rw [mem_preimage, hπfix x (hsub hx).1 hxM]; exact hx⟩
  let πA : U' → U' := fun x ↦ ⟨π x.1, hmemU' _ x.2.2 (hπM _ (hsub x.2.1).1)⟩
  have hπA : Continuous πA :=
    ((hπc.mono fun x hx ↦ (hsub hx.1).1).comp_continuous continuous_subtype_val
      fun x ↦ x.2).subtype_mk _
  have hπAfix : ∀ x : U', x.1 ∈ D → πA x = x := fun x hx ↦
    Subtype.ext (hπfix _ (hsub x.2.1).1 hx)
  -- representatives of the classes over the neighbourhood
  have hpoint : ∀ x : U', π x.1 ∈ D := fun x ↦ hπM _ (hsub x.2.1).1
  have hrep : ∀ x : U', ∃ r : StratumRep X i.succ, κ ⟨π x.1, hpoint x⟩ = Quotient.mk _ r ∧
      r.frame ∈ UX ∧ ∀ i', IsTranslated i i' (cw i') r := by
    intro x
    obtain ⟨hframe, htr'⟩ := hGsub (show (⟨π x.1, hpoint x⟩ : D).1 ∈ G from (hsub x.2.2).2.1)
    obtain ⟨r, hr⟩ := Quotient.exists_rep (κ ⟨π x.1, hpoint x⟩)
    rw [← hr] at hframe
    obtain ⟨f, hf, hfr⟩ := hframe
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hfr.symm)
    exact ⟨r, hr.symm, hg ▸ (hinv g f hf).1, fun i' ↦ htr' i' r hr.symm⟩
  choose ρ hρv hρU hρtr' using hrep
  have hρwalls : ∀ x : U', IsWalls i (ρ x) := fun x ↦ hwalls _ _ (hρv x)
  have hρtr : ∀ x : U', ∀ i', IsTranslated i i' c (ρ x) :=
    fun x i' j' hj' e U pt V hw h0 a b ha hac ↦
      hρtr' x i' j' hj' e U pt V hw h0 a b ha (hac.trans_le (hcle i'))
  let cls : U' → MulAction.orbitRel.Quotient (Matrix.orthogonalGroup (Fin (n - (i.succ : ℕ))) ℝ)
      (X.Frame i.succ) := fun x ↦ Quotient.mk _ (ρ x).frame
  have hcls : Continuous cls :=
    ((continuous_frameClass.comp hκ).comp (((hπc.mono fun x hx ↦ (hsub hx.1).1).comp_continuous
      continuous_subtype_val fun x ↦ x.2).subtype_mk hpoint)).congr
        fun x ↦ congrArg frameClass (hρv x)
  let p' : T → U' → (Fin R → ℝ) → (Fin R → ℝ) := fun t x ↦ p t (cls x).out
  have hp' : ∀ t x, p' t x = p t (ρ x).frame := fun t x ↦ by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.mk_out (s := MulAction.orbitRel
        (Matrix.orthogonalGroup (Fin (n - (i.succ : ℕ))) ℝ) (X.Frame i.succ)) (ρ x).frame)
    show p t _ = _
    rw [← hg]
    exact (hinv g _ (hρU x)).2 t
  -- offsets in the coordinates
  let tr : (ℕ → ℝ) → Fin R' → ℝ := fun e q ↦ e q
  let L : U' → Set ((Fin R → ℝ) × (Fin R → ℝ)) := fun x ↦
    {z | ∃ o, ((extendZero R z.1, (extendZero R z.2, 0)), o) ∈ (ρ x).walls j}
  let off : U' → (Fin R → ℝ) × (Fin R → ℝ) → (Fin R' → ℝ) × (Fin R' → ℝ) := fun x z ↦
    if h : z ∈ L x then (tr h.choose.1, tr h.choose.2) else 0
  have hoff : ∀ x z o, ((extendZero R z.1, (extendZero R z.2, 0)), o) ∈ (ρ x).walls j →
      off x z = (tr o.1, tr o.2) := fun x z o ho ↦ by
    have h : z ∈ L x := ⟨o, ho⟩
    simp only [off, dif_pos h]
    rw [show h.choose = o from (hρwalls x).unique j _ h.choose_spec _ ho rfl]
  let Cc : {c // x₀.2 ∈ C c} → Set U' := fun c' ↦ {x | x.1.2 ∈ C c'.1}
  let Ψ' : {c // x₀.2 ∈ C c} → U' → (Fin R → ℝ) → (Fin R' → ℝ) := fun c' x y ↦
    if h : x.1.2 ∈ C c'.1 then
      changeDim (rc' c') R' (Ψ c' (x.1.1, ⟨x.1.2, h⟩) (changeDim R (rc c') y)) else 0
  have hΨ' : ∀ c', IsSmoothFamily (Cc c') (Ψ' c') := by
    intro c'
    refine isSmoothFamily_iff.2 (IsSmoothAlongFibres.of_closedPieces (C := fun _ : Unit ↦ Cc c')
      (fun _ ↦ (hC c'.1).preimage (continuous_snd.comp continuous_subtype_val))
      (fun q hq ↦ ⟨(), hq.2⟩) fun _ ↦ ?_)
    let cp : Cc c' → Ambient n × C c'.1 := fun x ↦ (x.1.1.1, ⟨x.1.1.2, x.2⟩)
    have hcp : Continuous cp := by fun_prop
    have hUc : IsOpen {y : Ambient n × C c'.1 | (y.1, (y.2 : P)) ∈ O c'} :=
      (hO c').preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have h := ((((isSmoothFamily_iff.1 (hΨ c')).comp_right (isOpen_univ.prod hUc)
      (changeDim R (rc c'))).comp_left (changeDim (rc' c') R')).pullback hcp)
    refine ⟨fun q hq ↦ ?_, fun l ↦ ?_⟩
    · simp only [Ψ', dif_pos (show q.2.1.1.2 ∈ C c'.1 from q.2.2)]
      exact h.1 q ⟨mem_univ _, (hsub q.2.1.2.1).2.2.1 c'⟩
    · refine ((h.2 l).mono fun q hq ↦ ⟨mem_univ _, (hsub q.2.1.2.1).2.2.1 c'⟩).congr fun q hq ↦ ?_
      simp only [Ψ', dif_pos (show q.2.1.1.2 ∈ C c'.1 from q.2.2)]
      rfl
  let a : T → (Fin R → ℝ) →L[ℝ] (Fin R' → ℝ) := fun t ↦
    LinearMap.toContinuousLinearMap ((LinearMap.funLeft ℝ ℝ ((↑) : Fin R' → ℕ)).comp
      ((shiftRadial k (I t)).comp (extendZeroₗ R)))
  have hinj := extendZero_injective R
  have hΦ := exists_isSmoothFamily_of_projections (D := {x : U' | x.1 ∈ D}) (L := L)
    (o := off) (C := Cc) (fun c' ↦ (hC c'.1).preimage (continuous_snd.comp continuous_subtype_val))
    hπA (fun x ↦ hpoint x) hπAfix (fun x _ ↦ (hsub x.2.1).2.2.2) hΨ' ?_
    (fun t ↦ (hchart t).1) (θ := θ) (fun t ↦ (hchart t).2.1) (fun t ↦ (hchart t).2.2.1)
    (p := p') ?_ ?_ ?_ a ?_
  · obtain ⟨Φ, hΦs, hΦrep⟩ := hΦ
    refine ⟨U', hU', hmemU' _ hx₀U₂ hx₀, R, R',
      fun x ↦ if h : x ∈ U' then Φ ⟨x, h⟩ else 0, ⟨fun x hx ↦ ?_, fun q ↦ ?_⟩,
      fun w' hw' hwU h0 ↦ ?_⟩
    · simp only [dif_pos hx]
      exact hΦs.1 _ (mem_univ _)
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      let mp : ↥(U' ×ˢ (univ : Set (Fin R → ℝ))) → U' × (Fin R → ℝ) :=
        fun y ↦ (⟨y.1.1, y.2.1⟩, y.1.2)
      have hmp : Continuous mp := by fun_prop
      refine ((hΦs.2 q).comp_continuous hmp fun _ ↦ ⟨mem_univ _, mem_univ _⟩).congr fun y ↦ ?_
      simp only [domRestrict_apply, dif_pos y.2.1]
      rfl
    · simp only [dif_pos hwU]
      obtain ⟨hx, r, hr, hfr, hmem⟩ := hw'
      set x : U' := ⟨w'.1.1.1, hwU⟩ with hxdef
      have hxD : x.1 ∈ D := hx
      have hval : κ ⟨x.1, hxD⟩ = Quotient.mk _ (ρ x) :=
        (congrArg κ (Subtype.ext (congrArg Subtype.val (hπAfix x hxD)).symm)).trans (hρv x)
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact (hr.symm.trans hval))
      obtain ⟨⟨⟨⟨x', f⟩, e, u, a'⟩, o⟩, rfl⟩ : ∃ z, z = w' := ⟨w', rfl⟩
      obtain rfl : a' = 0 := h0
      rw [← hg, mem_walls_smul_iff] at hmem
      obtain ⟨y, vv, hyv, -⟩ := (hlink _ (hρU x)).2 (e, u)
        ((hdom _ (hρwalls x) e u).1 ⟨o, hmem⟩)
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hyv
      refine ⟨y, vv, rfl, rfl, ?_⟩
      have hrepΦ := hΦrep x hxD (y, vv) ⟨o, hmem⟩
      rw [hoff x (y, vv) o hmem] at hrepΦ
      obtain ⟨c', hc'⟩ := (hsub x.2.1).2.2.2
      obtain ⟨e', u', -, -, ho⟩ := hΨrep c'
        ((((x'.1, (⟨x'.2, hc'⟩ : C c'.1)), f), (extendZero R y, (extendZero R vv, 0))), o)
        ⟨hx, r, hr, hfr, by rw [← hg, mem_walls_smul_iff]; exact hmem⟩
        ((hsub x.2.1).2.2.1 c') rfl
      have hle : rc' c' ≤ R' := (Finset.le_sup (Finset.mem_univ c')).trans (le_max_right _ _)
      have htro : ∀ z : Fin (rc' c') → ℝ, extendZero R' (tr (extendZero (rc' c') z)) =
          extendZero (rc' c') z := extendZero_changeDim hle
      show o = (extendZero R' (Φ x y), extendZero R' (fderiv ℝ (Φ x) y vv))
      have h₁ : Φ x y = tr o.1 := congrArg Prod.fst hrepΦ
      have h₂ : fderiv ℝ (Φ x) y vv = tr o.2 := congrArg Prod.snd hrepΦ
      rw [h₁, h₂, show o = _ from ho]
      exact Prod.ext (htro _).symm (htro _).symm
  · -- the pieces have the offsets
    rintro c' x hxD hxC ⟨y, vv⟩ ⟨o, ho⟩
    have hval : κ ⟨x.1, hxD⟩ = Quotient.mk _ (ρ x) :=
      (congrArg κ (Subtype.ext (congrArg Subtype.val (hπAfix x hxD)).symm)).trans (hρv x)
    obtain ⟨e, u, he, hu, hoeq⟩ := hΨrep c'
      ((((x.1.1, (⟨x.1.2, hxC⟩ : C c'.1)), (ρ x).frame), (extendZero R y, (extendZero R vv, 0))), o)
      ⟨hxD, ρ x, hval, rfl, ho⟩ ((hsub x.2.1).2.2.1 c') rfl
    dsimp only at he hu hoeq
    have hd : HasFDerivAt (Ψ' c' x)
        ((changeDim (rc' c') R').comp ((fderiv ℝ (Ψ c' (x.1.1, ⟨x.1.2, hxC⟩)) e).comp
          (changeDim R (rc c')))) y := by
      have hfun : Ψ' c' x = fun y ↦
          changeDim (rc' c') R' (Ψ c' (x.1.1, ⟨x.1.2, hxC⟩) (changeDim R (rc c') y)) :=
        funext fun y ↦ dif_pos hxC
      rw [hfun, ← changeDim_eq he]
      exact (changeDim (rc' c') R').hasFDerivAt.comp y
        ((((hΨ c').1 (x.1.1, ⟨x.1.2, hxC⟩) ((hsub x.2.1).2.2.1 c')).differentiable (by simp)
          _).hasFDerivAt.comp y (changeDim R (rc c')).hasFDerivAt)
    rw [hoff x (y, vv) o ho, hoeq, hd.fderiv]
    refine Prod.ext ?_ ?_
    · show Ψ' c' x y = _
      rw [show Ψ' c' x y = changeDim (rc' c') R' (Ψ c' (x.1.1, ⟨x.1.2, hxC⟩)
        (changeDim R (rc c') y)) from dif_pos hxC, changeDim_eq he]
      rfl
    · show changeDim (rc' c') R' (fderiv ℝ _ e (changeDim R (rc c') vv)) = _
      rw [changeDim_eq hu]
      rfl
  · -- the projections are smooth along the fibres
    intro t
    exact ((isSmoothAlongFibres_descend (hchart t).1 hUX (p := p t)
      (fun g f hf ↦ (hinv g f hf).2 t) (hchart t).2.2.2.1).pullback hcls).mono
        fun q hq ↦ ⟨hq.1, _, hρU q.2, rfl⟩
  · intro t x _ y hy
    obtain ⟨o, ho⟩ := (hdom _ (hρwalls x) _ _).2 ((hlink _ (hρU x)).1 t y hy)
    refine ⟨0, o, ?_⟩
    rw [hp', show extendZero R (0 : Fin R → ℝ) = 0 from funext fun q ↦ by simp [extendZero]]
    exact ho
  · rintro x - ⟨y, vv⟩ ⟨o, ho⟩
    obtain ⟨y', v', hyv, hone, -⟩ := (hlink _ (hρU x)).2 _ ((hdom _ (hρwalls x) _ _).1 ⟨o, ho⟩)
    obtain rfl := hinj (congrArg Prod.fst hyv)
    exact hone
  · rintro x - ⟨y, vv⟩ ⟨o, ho⟩ t ht
    obtain ⟨y', v', hyv, -, hcharts⟩ := (hlink _ (hρU x)).2 _
      ((hdom _ (hρwalls x) _ _).1 ⟨o, ho⟩)
    obtain rfl := hinj (congrArg Prod.fst hyv)
    obtain rfl := hinj (congrArg Prod.snd hyv)
    obtain ⟨hpos, heq, hclear⟩ := hcharts t ht
    obtain ⟨⟨pt, V⟩, hptV⟩ := (hdom _ (hρwalls x) _ _).2 hclear
    have hmove := walls_of_clearRadial (hchart t).2.2.2.2 (fun i' _ ↦ hρtr x i') hpos hptV
    simp only [Prod.mk.injEq] at heq
    have hptV' : ((extendZero R (p' t x y), (extendZero R (fderiv ℝ (p' t x) y vv), 0)), (pt, V))
        ∈ (ρ x).walls j := by
      rw [hp', heq.1, heq.2]
      exact hptV
    refine ⟨⟨_, hptV'⟩, ?_⟩
    rw [hoff x (y, vv) _ hmove, hoff x (_, _) _ hptV']
    rfl

/-- Walls of members with translations and a continuous choice which are, near each parameter,
regular over finitely many closed pieces are regular. -/
theorem isRegularWalls_memberWalls (hX : HasLinkProjections X) {v : P → ConfigMember X m K}
    (hfield : IsFieldMemberFamily v) (hmember : ∀ s, IsConfigMember (v s))
    (htr : HasTranslations v) {β : Fin m} {i : Fin k} {j : ℕ}
    (hcont : ∃ g, ContinuousOn g (Prod.fst '' memberWalls v β i j) ∧
      ∀ w ∈ memberWalls v β i j, w.2 = g w.1)
    (hpieces : ∀ s₀, ∃ (ι : Type) (_ : Finite ι) (C : ι → Set P), (∀ c, IsClosed (C c)) ∧
      (∀ᶠ s in 𝓝 s₀, ∃ c, s ∈ C c) ∧
      ∀ c, IsRegularWalls (memberWalls (fun s : C c ↦ v s) β i j)) :
    IsRegularWalls (memberWalls v β i j) := by
  obtain ⟨F, hF⟩ := hfield.isMemberFamily
  have hpart : ∀ x : Ambient n × P, x ∈ F.part β ↔ x.1 ∈ (v x.2).base.part β := fun x ↦
    iff_of_eq (congrArg (x.1 ∈ ·) (congrFun (congrArg FamilyMember.part (congrFun hF x.2)) β))
  let D : Set (Ambient n × P) :=
    {x | x.1 ∈ (v x.2).base.part β ∧ ∃ r, (v x.2).value x.1 = some (mkValue i.succ r)}
  let κ : D → StratumValue X i.succ := fun x ↦ Quotient.mk _ x.2.2.choose
  have hκv : ∀ (x : D) r, κ x = Quotient.mk _ r ↔
      (v x.1.2).value x.1.1 = some (mkValue i.succ r) := fun x r ↦ by
    rw [x.2.2.choose_spec]
    refine ⟨fun h ↦ congrArg some (Sigma.ext rfl (heq_of_eq h)), fun h ↦ ?_⟩
    exact eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_injective _ h)).2
  have hS : memberWalls v β i j = classWalls D κ j := Set.ext fun w ↦
    ⟨fun ⟨h, r, hr, hw⟩ ↦ ⟨⟨h, r, hr⟩, r, (hκv ⟨_, h, r, hr⟩ r).2 hr, hw⟩,
      fun ⟨h, r, hr, hw⟩ ↦ ⟨h.1, r, (hκv ⟨_, h⟩ r).1 hr, hw⟩⟩
  obtain ⟨w, hw, hwv⟩ := hfield.exists_value
  have htot : ∀ x ∈ D, x ∈ totalSet fun s ↦ (v s).base := fun x hx ↦ mem_iUnion.2 ⟨β, hx.1⟩
  rw [hS] at hcont ⊢
  refine isRegularWalls_classWalls hX ?_ (fun x hx ↦ ?_) (fun x r hr ↦
    ((hmember x.1.2).walls β x.1.1 x.2.1 _ ((hκv x r).1 hr) i r rfl).1) (fun x₀ i' ↦ ?_) hcont
    fun s₀ ↦ ?_
  · refine (Topology.IsOpenEmbedding.sigmaMk (σ := fun j ↦ StratumValue X j)
      (i := i.succ)).isInducing.continuous_iff.2 ?_
    refine (hw.comp (continuous_subtype_val.subtype_mk fun x : D ↦ htot _ x.2)).congr fun x ↦ ?_
    exact Option.some_injective _ ((hwv _).1.symm.trans ((hκv x _).1 rfl))
  · obtain ⟨U, hU, hxU, π, hπ, hπM, hfix⟩ := exists_projection_part F ((hpart x).2 hx.1)
    obtain ⟨G, hG, hGeq⟩ :=
      isOpen_induced_iff.1 ((isOpen_range_sigmaMk (i := i.succ)).preimage hw)
    have hGD : ∀ y, y ∈ F.part β → (y ∈ G ↔ y ∈ D) := fun y hy ↦ by
      have hyt : y ∈ totalSet fun s ↦ (v s).base := mem_iUnion.2 ⟨β, (hpart y).1 hy⟩
      refine ⟨fun hyG ↦ ⟨(hpart y).1 hy, ?_⟩, fun ⟨_, r, hr⟩ ↦
        (Set.ext_iff.1 hGeq ⟨y, hyt⟩).2 ⟨Quotient.mk _ r,
          Option.some_injective _ (hr.symm.trans (hwv ⟨y, hyt⟩).1)⟩⟩
      obtain ⟨q, hq⟩ := (Set.ext_iff.1 hGeq ⟨y, hyt⟩).1 hyG
      obtain ⟨r, rfl⟩ := Quotient.exists_rep q
      exact ⟨r, (hwv ⟨y, hyt⟩).1.trans (congrArg some hq.symm)⟩
    refine ⟨U ∩ π ⁻¹' G, hπ.isOpen_inter_preimage hU hG, ⟨hxU, ?_⟩, π,
      hπ.mono inter_subset_left, fun y hy ↦ (hGD _ (hπM y hy.1)).1 hy.2,
      fun y hy hyD ↦ hfix y hy.1 ((hpart y).2 hyD.1)⟩
    rw [mem_preimage, hfix x hxU ((hpart x).2 hx.1)]
    exact (hGD x ((hpart x).2 hx.1)).2 hx
  · obtain ⟨N, hN⟩ := F.isFamily β
    have hbox : x₀.1.1.2 ∈ CobordismSingularities.Excision.timeBox (v x₀.1.2).base := by
      intro d
      rw [← show F.member x₀.1.2 = (v x₀.1.2).base from congrFun hF x₀.1.2]
      exact hN.mem_box x₀.1 ((hpart x₀.1).2 x₀.2.1) d
    obtain ⟨c, hc, hev⟩ := htr β i i' (x₀.1.1.2, x₀.1.2) hbox
    refine ⟨c, hc, ?_⟩
    filter_upwards [((continuous_subtype_val.fst.snd.prodMk
      continuous_subtype_val.snd).tendsto x₀).eventually hev] with x hx r hr
    exact hx x.1.1 x.2.1 rfl r ((hκv x r).1 hr)
  · obtain ⟨ι, hι, C, hC, hcov, hreg⟩ := hpieces s₀
    refine ⟨ι, hι, C, hC, hcov, fun c ↦ ?_⟩
    rw [← hS]
    exact hreg c

/-- **Families of configurations glue along finite closed covers**, when the links have local
projections. -/
theorem IsConfigFamily.glue (hX : HasLinkProjections X) {ι : Type} [Finite ι]
    {v : P → ConfigMember X m K} (C : ι → Set P) (hC : ∀ c, IsClosed (C c))
    (hcov : ∀ x, ∃ c, x ∈ C c) (hv : ∀ c, IsConfigFamily fun x : C c ↦ v x) :
    IsConfigFamily v := by
  have hfield := IsFieldMemberFamily.of_closedCover C hC hcov fun c ↦ (hv c).fieldFamily
  have hmember : ∀ s, IsConfigMember (v s) := fun s ↦
    let ⟨c, hc⟩ := hcov s
    (hv c).member ⟨s, hc⟩
  have htr : HasTranslations v := fun β i i' q hq ↦
    exists_width_of_closedCover (Φ := fun z c ↦ IsTranslatedAt (v z.2) β i i' z.1 c)
      (fun _ _ _ hle h ↦ h.mono hle) C hC hcov q
      fun c hc ↦ (hv c).translated β i i' (q.1, ⟨q.2, hc⟩) hq
  refine IsConfigFamily.of_closedCover C hC hcov hv fun β i j ↦
    isRegularWalls_memberWalls hX hfield hmember htr ?_ fun _ ↦
      ⟨ι, inferInstance, C, hC, Eventually.of_forall hcov, fun c ↦ (hv c).walls β i j⟩
  choose g hg hgw using fun c ↦ ((hv c).walls β i j).1
  choose sel hsel using hcov
  let G : ((Ambient n × P) × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n) → (ℕ → ℝ) × (ℕ → ℝ) :=
    fun x ↦ g (sel x.1.1.2) (((x.1.1.1, ⟨x.1.1.2, hsel _⟩), x.1.2), x.2)
  have heq : ∀ w ∈ memberWalls v β i j, w.2 = G w.1 := fun w hw ↦
    hgw (sel w.1.1.1.2) ((((w.1.1.1.1, ⟨w.1.1.1.2, hsel _⟩), w.1.1.2), w.1.2), w.2) hw
  refine ⟨G, continuousOn_iff_continuous_domRestrict.2 ?_, heq⟩
  let D := Prod.fst '' memberWalls v β i j
  refine (locallyFinite_of_finite fun c ↦ {x : D | x.1.1.1.2 ∈ C c}).continuous
    (iUnion_eq_univ_iff.2 fun x ↦ ⟨sel _, hsel _⟩)
    (fun c ↦ (hC c).preimage (continuous_subtype_val.fst.fst.snd))
    fun c ↦ continuousOn_iff_continuous_domRestrict.2 ?_
  let L : {x : D | x.1.1.1.2 ∈ C c} →
      ((Ambient n × C c) × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n) :=
    fun x ↦ (((x.1.1.1.1.1, ⟨x.1.1.1.1.2, x.2⟩), x.1.1.1.2), x.1.1.2)
  have hx : Continuous fun x : {x : D | x.1.1.1.2 ∈ C c} ↦ x.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hL : Continuous L := ((hx.fst.fst.fst.prodMk (hx.fst.fst.snd.subtype_mk _)).prodMk
    hx.fst.snd).prodMk hx.snd
  have hmem : ∀ x, L x ∈ Prod.fst '' memberWalls (fun y : C c ↦ v y) β i j := by
    rintro ⟨⟨_, w, hw, rfl⟩, hc⟩
    exact ⟨((((w.1.1.1.1, ⟨w.1.1.1.2, hc⟩), w.1.1.2), w.1.2), w.2), hw, rfl⟩
  refine ((hg c).comp_continuous hL hmem).congr ?_
  rintro ⟨⟨_, w, hw, rfl⟩, hc⟩
  exact (hgw c ((((w.1.1.1.1, ⟨w.1.1.1.2, hc⟩), w.1.1.2), w.1.2), w.2) hw).symm.trans (heq w hw)

end CobordismSingularities.Structured.Excision
