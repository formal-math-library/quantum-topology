/-
Extending families of equivariant maps over a ball of parameters.
-/
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantExtension
import Canon.Lemmas.Links3.Topology.PullbackBundle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extending families of equivariant maps over a ball

Let `P` be a principal bundle over a compact manifold, which may have corners, and let `Y` be a
space with an action of the group whose homotopy groups are trivial. A family of equivariant maps
from `P` to `Y` whose parameters run through a sphere extends to a ball. So the space of
equivariant maps is weakly contractible.

## Main results

* `HigherBord.exists_equivariant_extension`: an equivariant map given near one compact part of the
  base extends over another.
* `HigherBord.exists_equivariant_family`: families over a sphere extend to the ball.
-/

open Bundle Metric Set Topology FusionFieldTheory

namespace HigherBord

variable {G P M Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace M] [T2Space M] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {p : P → M} {d : ℕ}

/-- An equivariant map given near a compact set `K` of the base extends, unchanged over `K`, to a
neighbourhood of the compact set `L`, when the target has trivial homotopy groups and the base is
locally homeomorphic to a retract of `ℝ^d`. -/
theorem exists_equivariant_extension {H : Type*} [TopologicalSpace H] {ι : H → Fin d → ℝ}
    {r : (Fin d → ℝ) → H} (hι : Continuous ι) (hr : Continuous r) (hrι : Function.LeftInverse r ι)
    (hp : IsPrincipalBundle G p) (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M H, x ∈ e.source)
    [Nonempty Y] (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y))
    {K L V₀ : Set M} (hK : IsCompact K) (hL : IsCompact L) (hV₀ : IsOpen V₀) (hKV₀ : K ⊆ V₀)
    {f₀ : P → Y} (hf₀ : ContinuousOn f₀ (p ⁻¹' V₀))
    (hfg₀ : ∀ q, p q ∈ V₀ → ∀ g : G, f₀ (g • q) = g • f₀ q) :
    ∃ (V : Set M) (f : P → Y), IsOpen V ∧ L ⊆ V ∧ ContinuousOn f (p ⁻¹' V) ∧
      (∀ q, p q ∈ V → ∀ g : G, f (g • q) = g • f q) ∧ EqOn f f₀ (p ⁻¹' K) := by
  classical
  choose e he using hM
  choose c hxc hc using hp.exists_leftChart
  have hRex : ∀ x, ∃ R > 0, ι ⁻¹' closedBall (ι (e x x)) R ⊆
      (e x).target ∩ (e x).symm ⁻¹' (c x).baseSet := by
    intro x
    have hS := ((e x).continuousOn_symm.isOpen_inter_preimage (e x).open_target
      (c x).open_baseSet).mem_nhds (x := e x x) ⟨(e x).map_source (he x), by
        rw [mem_preimage, (e x).left_inv (he x)]
        exact hxc x⟩
    obtain ⟨R, hR, hRS⟩ := nhds_basis_closedBall.mem_iff.1
      (hr.continuousAt.preimage_mem_nhds (x := ι (e x x)) (by rwa [hrι]))
    exact ⟨R, hR, fun y hy => by simpa [hrι y] using hRS hy⟩
  choose R hR hRsub using hRex
  have hsub : ∀ x, ι ⁻¹' closedBall (ι (e x x)) (R x / 2) ⊆ ι ⁻¹' closedBall (ι (e x x)) (R x) :=
    fun x => preimage_mono (closedBall_subset_closedBall (by linarith [hR x]))
  let cube : M → Set M := fun x => (e x).symm '' (ι ⁻¹' closedBall (ι (e x x)) (R x / 2))
  have hcube : ∀ x, IsCompact (cube x) := fun x =>
    ((hrι.isClosedEmbedding hr hι).isCompact_preimage
      (isCompact_closedBall _ _)).image_of_continuousOn
        ((e x).continuousOn_symm.mono ((hsub x).trans fun w hw => (hRsub x hw).1))
  suffices key : ∀ T : Finset M, ∃ (V : Set M) (f : P → Y), IsOpen V ∧
      K ∪ (⋃ x ∈ T, cube x) ⊆ V ∧ ContinuousOn f (p ⁻¹' V) ∧
      (∀ q, p q ∈ V → ∀ g : G, f (g • q) = g • f q) ∧ EqOn f f₀ (p ⁻¹' K) by
    obtain ⟨T, hT⟩ := hL.elim_finite_subcover
      (fun x => (e x).symm '' (ι ⁻¹' ball (ι (e x x)) (R x / 2)))
      (fun x => (e x).symm.isOpen_image_of_subset_source (isOpen_ball.preimage hι)
        (((preimage_mono ball_subset_closedBall).trans (hsub x)).trans fun y hy => (hRsub x hy).1))
      fun x _ => mem_iUnion.2 ⟨x, e x x, mem_ball_self (x := ι (e x x)) (by linarith [hR x]),
        (e x).left_inv (he x)⟩
    obtain ⟨V, f, hV, hTV, hf, hfg, hfK⟩ := key T
    exact ⟨V, f, hV, hT.trans ((iUnion₂_mono fun x _ => image_mono
      (preimage_mono ball_subset_closedBall)).trans (subset_union_right.trans hTV)), hf, hfg, hfK⟩
  intro T
  induction T using Finset.induction with
  | empty => exact ⟨V₀, f₀, hV₀, by simpa using hKV₀, hf₀, hfg₀, fun q _ => rfl⟩
  | insert x T _ ih =>
    obtain ⟨V, f, hV, hTV, hf, hfg, hfK⟩ := ih
    obtain ⟨V', f', hV', hsub', hf', hfg', heq⟩ := exists_extend_cube hp hπ (c x) (hc x) hι hr hrι
      (e x) (ι (e x x)) (hR x) (fun y hy => (hRsub x hy).1) (fun y hy => (hRsub x hy).2)
      (hK.union (T.finite_toSet.isCompact_biUnion fun y _ => hcube y)) hV hTV hf hfg
    refine ⟨V', f', hV', ?_, hf', hfg', fun q hq => (heq (Or.inl hq)).trans (hfK hq)⟩
    rw [Finset.set_biUnion_insert, union_left_comm, union_comm]
    refine (union_subset_union subset_rfl (image_mono ?_)).trans hsub'
    exact preimage_mono (closedBall_subset_ball (by linarith [hR x]))

/-- An equivariant map given near a closed set `C` of the base extends, unchanged over `C`, to a
neighbourhood of the union of `C` with a compact set. -/
theorem exists_equivariant_extension_union [LocallyCompactSpace M] [NormalSpace M]
    {H : Type*} [TopologicalSpace H] {ι : H → Fin d → ℝ} {r : (Fin d → ℝ) → H} (hι : Continuous ι)
    (hr : Continuous r) (hrι : Function.LeftInverse r ι) (hp : IsPrincipalBundle G p)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M H, x ∈ e.source) [Nonempty Y]
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y)) {C L V : Set M}
    (hC : IsClosed C) (hL : IsCompact L) (hV : IsOpen V) (hCV : C ⊆ V) {f : P → Y}
    (hf : ContinuousOn f (p ⁻¹' V)) (hfg : ∀ q, p q ∈ V → ∀ g : G, f (g • q) = g • f q) :
    ∃ (V' : Set M) (f' : P → Y), IsOpen V' ∧ C ∪ L ⊆ V' ∧ ContinuousOn f' (p ⁻¹' V') ∧
      (∀ q, p q ∈ V' → ∀ g : G, f' (g • q) = g • f' q) ∧ EqOn f' f (p ⁻¹' C) := by
  classical
  obtain ⟨L', hL', hLL'⟩ := exists_compact_superset hL
  obtain ⟨D, hD, hCD, hDV⟩ := normal_exists_closure_subset hC hV hCV
  obtain ⟨V', f', hV', hLV', hf', hfg', heq⟩ := exists_equivariant_extension hι hr hrι hp hM hπ
    (hL'.inter_left isClosed_closure) hL hV (inter_subset_left.trans hDV) hf hfg
  let W := V' ∩ interior L'
  have hW : IsOpen W := hV'.inter isOpen_interior
  let g : P → Y := fun q => if p q ∈ D then f q else f' q
  have hgD : EqOn g f (p ⁻¹' D) := fun q hq => if_pos hq
  have hgW : EqOn g f' (p ⁻¹' W) := fun q hq => by
    by_cases h : p q ∈ D
    · exact (if_pos h).trans (heq ⟨subset_closure h, interior_subset hq.2⟩).symm
    · exact if_neg h
  refine ⟨D ∪ W, g, hD.union hW, union_subset_union hCD (subset_inter hLV' hLL'), ?_, ?_,
    hgD.mono (preimage_mono hCD)⟩
  · exact ((hf.mono (preimage_mono (subset_closure.trans hDV))).congr hgD).union_of_isOpen
      ((hf'.mono (preimage_mono inter_subset_left)).congr hgW) (hD.preimage hp.continuous)
      (hW.preimage hp.continuous)
  · rintro q (hq | hq) a
    · rw [hgD hq, hgD (show p (a • q) ∈ D by rwa [hp.map_smul]), hfg q (hDV (subset_closure hq))]
    · rw [hgW hq, hgW (show p (a • q) ∈ W by rwa [hp.map_smul]), hfg' q hq.1]

/-- **Equivariant maps extend from neighbourhoods of closed sets**: an equivariant map given near a
closed set `C` of the base extends, unchanged over `C`, when the target has trivial homotopy groups
and the base is a countable union of compact sets that is locally homeomorphic to a retract of
`ℝ^d`. -/
theorem exists_equivariant_extension_of_isClosed [LocallyCompactSpace M] [SigmaCompactSpace M]
    {H : Type*} [TopologicalSpace H] {ι : H → Fin d → ℝ} {r : (Fin d → ℝ) → H} (hι : Continuous ι)
    (hr : Continuous r) (hrι : Function.LeftInverse r ι) (hp : IsPrincipalBundle G p)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M H, x ∈ e.source) [Nonempty Y]
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y)) {C V₀ : Set M}
    (hC : IsClosed C) (hV₀ : IsOpen V₀) (hCV₀ : C ⊆ V₀) {f₀ : P → Y}
    (hf₀ : ContinuousOn f₀ (p ⁻¹' V₀)) (hfg₀ : ∀ q, p q ∈ V₀ → ∀ g : G, f₀ (g • q) = g • f₀ q) :
    ∃ f : P → Y, Continuous f ∧ (∀ (g : G) q, f (g • q) = g • f q) ∧ EqOn f f₀ (p ⁻¹' C) := by
  let K : CompactExhaustion M := default
  let St : ℕ → Set M × (P → Y) → Prop := fun i a => IsOpen a.1 ∧ C ∪ K i ⊆ a.1 ∧
    ContinuousOn a.2 (p ⁻¹' a.1) ∧ (∀ q, p q ∈ a.1 → ∀ g : G, a.2 (g • q) = g • a.2 q) ∧
      EqOn a.2 f₀ (p ⁻¹' C)
  have step : ∀ i (a : {a // St i a}), ∃ b : {b // St (i + 1) b},
      EqOn b.1.2 a.1.2 (p ⁻¹' (C ∪ K i)) := by
    rintro i ⟨a, ha, haV, hac, hag, haf⟩
    obtain ⟨V, f, hV, hKV, hf, hfg, hfa⟩ := exists_equivariant_extension_union hι hr hrι hp hM hπ
      (hC.union (K.isCompact i).isClosed) (K.isCompact (i + 1)) ha haV hac hag
    exact ⟨⟨⟨V, f⟩, hV, (union_subset_union_left _ subset_union_left).trans hKV, hf, hfg,
      (hfa.mono (preimage_mono subset_union_left)).trans haf⟩, hfa⟩
  obtain ⟨V, f, hV, hKV, hf, hfg, hfa⟩ := exists_equivariant_extension_union hι hr hrι hp hM hπ
    hC (K.isCompact 0) hV₀ hCV₀ hf₀ hfg₀
  choose next hnext using step
  let a : ∀ i, {a // St i a} := fun i => i.rec ⟨(V, f), hV, hKV, hf, hfg, hfa⟩ next
  have ha : ∀ i j, i ≤ j → EqOn (a j).1.2 (a i).1.2 (p ⁻¹' (C ∪ K i)) := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j hij ih => exact ((hnext j (a j)).mono (preimage_mono
        (union_subset_union_right C (K.subset hij)))).trans ih
  let F : P → Y := fun q => (a (K.find (p q))).1.2 q
  have hF : ∀ i, EqOn F (a i).1.2 (p ⁻¹' K i) := fun i q hq =>
    (ha _ _ (K.mem_iff_find_le.1 hq) (Or.inr (K.mem_find _))).symm
  refine ⟨F, continuous_iff_continuousAt.2 fun q => ?_, fun g q => ?_, fun q hq => ?_⟩
  · obtain ⟨i, hi⟩ := K.exists_mem_nhds (p q)
    have h1 := hp.continuous.continuousAt.preimage_mem_nhds hi
    have h2 := (a i).2.2.2.1.mono (preimage_mono (subset_union_right.trans (a i).2.2.1))
    exact (h2.continuousAt h1).congr (Filter.eventuallyEq_of_mem h1 (hF i).symm)
  · have h1 := K.mem_find (p q)
    rw [hF _ (show p q ∈ K (K.find (p q)) from h1),
      hF _ (show p (g • q) ∈ K (K.find (p q)) by rwa [hp.map_smul]),
      (a _).2.2.2.2.1 q ((a _).2.2.1 (Or.inr h1))]
  · exact (a _).2.2.2.2.2 hq

/-- **Families of equivariant maps over a sphere extend to the ball** when the target has trivial
homotopy groups and the base is a countable union of compact sets that is locally homeomorphic to a
retract of `ℝ^d`. -/
theorem exists_equivariant_family [LocallyCompactSpace M] [SigmaCompactSpace M] {H : Type*}
    [TopologicalSpace H] {ι : H → Fin d → ℝ} {r : (Fin d → ℝ) → H} (hι : Continuous ι)
    (hr : Continuous r) (hrι : Function.LeftInverse r ι) (hp : IsPrincipalBundle G p)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M H, x ∈ e.source) [Nonempty Y]
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y)) {k : ℕ}
    {s : P × sphere (0 : EuclideanSpace ℝ (Fin k)) 1 → Y} (hs : Continuous s)
    (hsg : ∀ (g : G) q a, s (g • q, a) = g • s (q, a)) :
    ∃ t : P × closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 → Y, Continuous t ∧
      (∀ (g : G) q a, t (g • q, a) = g • t (q, a)) ∧
        ∀ q (a : sphere (0 : EuclideanSpace ℝ (Fin k)) 1),
          t (q, ⟨a, sphere_subset_closedBall a.2⟩) = s (q, a) := by
  classical
  let A := EuclideanSpace ℝ (Fin k)
  let Q := {z : (M × A) × P // p z.2 = z.1.1}
  let : MulAction G Q :=
    { smul := fun g z => ⟨(z.1.1, g • z.1.2), (hp.map_smul g z.1.2).trans z.2⟩
      one_smul := fun z => Subtype.ext (Prod.ext rfl (one_smul G z.1.2))
      mul_smul := fun g h z => Subtype.ext (Prod.ext rfl (mul_smul g h z.1.2)) }
  have hQ : IsPrincipalBundle G fun z : Q => z.1.1 :=
    hp.pullback (⟨Prod.fst, continuous_fst⟩ : C(M × A, M)) fun _ _ => rfl
  let L : ((Fin d → ℝ) × A) ≃L[ℝ] (Fin (d + k) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [A])
  choose e he using hM
  have hA : ∀ a : A, a ≠ 0 → ‖a‖⁻¹ • a ∈ sphere (0 : A) 1 := fun a ha => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]
  let u : A → P → Y := fun a q =>
    if h : a ≠ 0 then s (q, ⟨‖a‖⁻¹ • a, hA a h⟩) else Classical.arbitrary Y
  have hu : ∀ (a : A) (h : a ≠ 0) q, u a q = s (q, ⟨‖a‖⁻¹ • a, hA a h⟩) := fun a h q => dif_pos h
  obtain ⟨f, hf, hfg, hfC⟩ := exists_equivariant_extension_of_isClosed
    (ι := L ∘ Prod.map ι id) (r := Prod.map r id ∘ L.symm)
    (L.continuous.comp (hι.prodMap continuous_id))
    ((hr.prodMap continuous_id).comp L.symm.continuous) (fun y => by
      simp only [Function.comp_apply, L.symm_apply_apply]
      exact Prod.ext (hrι y.1) rfl) hQ
    (fun x => ⟨(e x.1).prod (OpenPartialHomeomorph.refl A), ⟨he x.1, mem_univ _⟩⟩) hπ
    (C := univ ×ˢ sphere 0 1) (V₀ := univ ×ˢ {0}ᶜ) (isClosed_univ.prod isClosed_sphere)
    (isOpen_univ.prod isOpen_compl_singleton)
    (fun z hz => ⟨hz.1, fun h => by simpa [mem_singleton_iff.1 h] using hz.2⟩)
    (f₀ := fun z => u z.1.1.2 z.1.2) (by
      let g : ((fun z : Q => z.1.1) ⁻¹' (univ ×ˢ {0}ᶜ)) → Y := fun z =>
        s (z.1.1.2, ⟨‖z.1.1.1.2‖⁻¹ • z.1.1.1.2, hA _ z.2.2⟩)
      have h : Continuous fun z : ((fun z : Q => z.1.1) ⁻¹' (univ ×ˢ {0}ᶜ)) => z.1.1.1.2 :=
        continuous_snd.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_subtype_val))
      have hg : Continuous g := hs.comp ((continuous_snd.comp (continuous_subtype_val.comp
        continuous_subtype_val)).prodMk (((h.norm.inv₀ fun z => norm_ne_zero_iff.2 z.2.2).smul
          h).subtype_mk _))
      exact continuousOn_iff_continuous_domRestrict.2 (hg.congr fun z => (hu _ z.2.2 _).symm))
    fun z hz g => (hu _ hz.2 _).trans ((hsg g _ _).trans (congrArg (g • ·) (hu _ hz.2 _).symm))
  refine ⟨fun z => f ⟨((p z.1, z.2), z.1), rfl⟩, ?_, fun g q a => ?_, fun q a => ?_⟩
  · exact hf.comp (Continuous.subtype_mk (((hp.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst) _)
  · refine (congrArg f (Subtype.ext ?_)).trans (hfg g ⟨((p q, a), q), rfl⟩)
    exact Prod.ext (Prod.ext (hp.map_smul g q) rfl) rfl
  · refine (hfC (x := ⟨((p q, (a : A)), q), rfl⟩) ⟨mem_univ _, a.2⟩).trans ?_
    have ha : (a : A) ≠ 0 := ne_zero_of_mem_unit_sphere a
    refine (hu _ ha _).trans (congrArg (fun b => s (q, b)) (Subtype.ext ?_))
    simp

end HigherBord
