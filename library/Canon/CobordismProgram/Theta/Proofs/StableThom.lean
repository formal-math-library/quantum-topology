import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.SpectrumStages
import Canon.CobordismProgram.Theta.Proofs.StageDeformation
import Canon.CobordismProgram.Theta.Proofs.ThomDeformation

/-!
# Stable invariance of the Thom spaces

The colimit of the loops of the Thom spaces over `θ⁻¹(Gr_d(ℝ^N))` is that of the loops of the
Thom spaces of the normal planes of all values, for every map `θ`: a compact family of values lies
over one `ℝ^M`, keeps doing so under suspension, and once there are `2M` coordinates it deforms
into the stage.

## Main results

* `CobordismProgram.Stages.isWeakEquivalence_colimMap_stageToThom`
-/

open CategoryTheory Limits Set Topology CobordismProgram.Submanifolds
  CobordismProgram.MadsenTillmann
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.Stages

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- Near the zero section the values of a point lie over `ℝ^M`. -/
def IsThomSupported (M : ℕ) {N : ℕ} (x : ThomPlanes (euclideanPlaneMap θ N)) : Prop :=
  ∀ a ∈ thomKey _ x, 2 * ‖a.2‖ ^ 2 ≤ 1 → IsSupported M a.1

/-- Suspension keeps the values over `ℝ^M`. -/
theorem IsThomSupported.thomRaise {M N : ℕ} {x : ThomPlanes (euclideanPlaneMap θ N)}
    (h : IsThomSupported M x) (t : I) : IsThomSupported M (thomRaise θ N (t, x)) := by
  induction x using Quot.ind with
  | mk z =>
    rcases z with p | u
    · intro a ha hle
      change thomKey _ (thomMk _ (raiseDisc θ N (t, p))) = some a at ha
      rw [thomKey_thomMk] at ha
      split_ifs at ha
      obtain rfl := Option.some.inj ha
      have hle' : 2 * ‖raiseVector t p.1.2‖ ^ 2 ≤ 1 := hle
      rw [norm_raiseVector_sq] at hle'
      have hp1 : ‖p.1.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) p.2.2
      have hp2 : 2 * ‖p.1.2‖ ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (2 * (t : ℝ) - 1), sq_nonneg ‖p.1.2‖,
          mul_nonneg (sq_nonneg (2 * (t : ℝ) - 1)) (sub_nonneg.2 hp1)]
      have hlt : ‖p.1.2‖ < 1 := by nlinarith [norm_nonneg p.1.2]
      obtain ⟨hx, hcol⟩ := h p.1
        (by show thomKey _ (thomMk _ p) = some p.1; rw [thomKey_thomMk, if_pos hlt]) hp2
      refine ⟨hx, fun m i hi ↦ ?_⟩
      show inclSucc N (valueVectors p.1.1 m) i = 0
      induction i using Fin.lastCases with
      | last => exact inclSucc_last _
      | cast j =>
        rw [inclSucc_castSucc]
        exact hcol m j (by simpa using hi)
    · intro a ha
      change thomKey _ (thomBase _) = some a at ha
      rw [thomKey_base] at ha
      cases ha

/-- A property of members kept by the operations of suspension is kept along a sequence of
suspensions of families of loops. -/
theorem forall_map_suspension {A : ℕ → Type} {G : ∀ q, FamilyClass ((Fin q → I) → A q)}
    {step : ∀ q, (G q).space ⟶ (G (q + 1)).space} (s : ∀ q, I → A q → A (q + 1))
    (hstep : ∀ q L (v : (G q).space.obj L),
      ((step q).app L v).1 = fun x ↦ FamilyClass.suspend (s q) (v.1 x))
    (p : ∀ q, A q → Prop) (hp : ∀ q t a, p q a → p (q + 1) (s q t a)) {n m : ℕ} (hm : n ≤ m)
    {L : SimplexCategoryᵒᵖ} (v : (G n).space.obj L) (x : Canon.TopologicalSimplex L.unop.len)
    (hv : ∀ y, p n (v.1 x y)) :
    ∀ y, p m
      ((((Functor.ofSequence step).map (homOfLE hm)).app L v : (G m).space.obj L).1 x y) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl n) = 𝟙 n from rfl, CategoryTheory.Functor.map_id]
    exact hv
  | succ m hm ih =>
    rw [show homOfLE (Nat.le_succ_of_le hm) = homOfLE hm ≫ homOfLE m.le_succ from rfl,
      Functor.map_comp]
    intro y
    rw [Functor.ofSequence_map_homOfLE_succ]
    have h := hp m (y 0) _ (ih fun i ↦ y i.succ)
    exact (congrFun (congrFun (hstep m L _) x) y).symm ▸ h

/-- A compact family of points of a Thom space of normal planes is supported over some `ℝ^M`. -/
theorem exists_isThomSupported {N : ℕ} {K : Type} [TopologicalSpace K] [CompactSpace K]
    (v : C(K, ThomPlanes (euclideanPlaneMap θ N))) :
    ∃ M, N ≤ M ∧ ∀ k, IsThomSupported M (v k) := by
  let L := euclideanPlaneMap θ N
  let K₀ : Set K := {k | 2 * thomRadius L (v k) ^ 2 ≤ 1}
  have hK₀ : IsClosed K₀ := isClosed_le
    (continuous_const.mul (((continuous_thomRadius L).comp v.continuous).pow 2)) continuous_const
  have hlt : ∀ k ∈ K₀, thomRadius L (v k) < 1 := fun k hk ↦ by
    have h : 2 * thomRadius L (v k) ^ 2 ≤ 1 := hk
    nlinarith
  obtain ⟨a, ha, hkey⟩ := exists_thomData L
  let P : K₀ → TopCat.infiniteGrassmannian d :=
    fun k ↦ θ (valuePoint (a ⟨v k.1, hlt k.1 k.2⟩).1)
  have hP : Continuous P := θ.continuous.comp (continuous_valuePoint.comp
    (continuous_fst.comp (ha.comp ((v.continuous.comp continuous_subtype_val).subtype_mk _))))
  have : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀.isCompact
  obtain ⟨q, hq⟩ := Theta.exists_le_finiteCoordinates (isCompact_range hP)
  refine ⟨max N q, le_max_left _ _, fun k b hb hle ↦ ⟨?_, fun m i hi ↦ ?_⟩⟩
  · obtain ⟨-, -, hspec⟩ := thomKey_spec L (v k)
    have hk : k ∈ K₀ := by
      show 2 * thomRadius L (v k) ^ 2 ≤ 1
      rw [← (hspec b hb).2]
      exact hle
    refine MadsenTillmann.stage_mono θ (le_max_right _ _) ?_
    have h := hq _ (mem_range_self (⟨k, hk⟩ : K₀))
    have hb' : some b = some (a ⟨v k, hlt _ hk⟩) := hb.symm.trans (hkey ⟨v k, hlt _ hk⟩)
    rw [Option.some.inj hb']
    exact h
  · exact absurd ((le_max_left _ _).trans hi) (not_le.2 i.2)

/-- Suspension keeps the image of the stage. -/
theorem thomRaise_mem_range {N : ℕ} (t : I) {x : ThomPlanes (euclideanPlaneMap θ N)}
    (h : x ∈ range (stageThom θ N)) : thomRaise θ N (t, x) ∈ range (stageThom θ (N + 1)) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨_, stageThom_structFun θ N t z⟩

/-- The singular simplices of the loops of an embedded space are the families of loops with
values in it. -/
theorem exists_iso_singularLoops {T A : Type} [TopologicalSpace T] [TopologicalSpace A]
    {F : FamilyClass A} {q : ℕ} {f : C(T, A)} (hf : IsEmbedding f) {t₀ : T} {e₀ : A}
    (he₀ : f t₀ = e₀) {p : A → Prop} (hp : ∀ a, p a ↔ a ∈ range f)
    (hh : ∀ {P : Type} [TopologicalSpace P] (g : C(P, T)), F.IsMember (f ∘ g))
    (hF : ∀ {P : Type} [TopologicalSpace P] (v : P → A), F.IsMember v → Continuous v) :
    ∃ e : TopCat.toSSet.obj (TopCat.of (Ω^ (Fin q) T t₀)) ⟶
        ((F.loops q e₀).sub fun γ ↦ ∀ y, p (γ y)).space,
      IsIso e ∧ e ≫ FamilyClass.inclHom (G := F.loops q e₀) (fun _ hv ↦ hv.1) =
        F.singularLoopsHom q f he₀ hh := by
  let T' := TopCat.of (Ω^ (Fin q) T t₀)
  let e : TopCat.toSSet.obj T' ⟶ ((F.loops q e₀).sub fun γ ↦ ∀ y, p (γ y)).space :=
    ((F.loops q e₀).sub _).singularHom (fun γ y ↦ f (γ y)) fun {P} _ c ↦
      ⟨⟨hh ⟨fun p : P × (Fin q → I) ↦ c p.1 p.2,
        (c.continuous.comp continuous_fst).eval continuous_snd⟩,
        fun x y hy ↦ (congrArg f ((c x).2 y hy)).trans he₀⟩,
        fun x y ↦ (hp _).2 (mem_range_self (c x y))⟩
  have : ∀ L, IsIso (e.app L) := fun L ↦ (isIso_iff_bijective _).2 ⟨fun x x' h ↦ ?_, fun v ↦ ?_⟩
  · exact ⟨e, NatIso.isIso_of_isIso_app e, rfl⟩
  · refine (T'.toSSetObjEquiv L).injective (ContinuousMap.ext fun s ↦ GenLoop.ext _ _ fun y ↦ ?_)
    exact hf.injective (congrFun (congrFun (congrArg Subtype.val h) s) y)
  · have hmem : ∀ s y, v.1 s y ∈ range f := fun s y ↦ (hp _).1 (v.2.2 s y)
    choose g hg using hmem
    have hgc : Continuous (Function.uncurry g) := by
      rw [hf.continuous_iff]
      exact (hF _ v.2.1.1).congr fun z ↦ (hg z.1 z.2).symm
    let c : C(Canon.TopologicalSimplex L.unop.len, C(Fin q → I, T)) :=
      (ContinuousMap.mk _ hgc).curry
    refine ⟨(T'.toSSetObjEquiv L).symm ⟨fun s ↦ ⟨c s, fun y hy ↦ hf.injective ?_⟩,
      c.continuous.subtype_mk _⟩, Subtype.ext (funext fun s ↦ funext fun y ↦ ?_)⟩
    · exact ((hg s y).trans (v.2.1.2 s y hy)).trans he₀.symm
    · show f (((T'.toSSetObjEquiv L) ((T'.toSSetObjEquiv L).symm _) s).1 y) = v.1 s y
      rw [Equiv.apply_symm_apply]
      exact hg s y

variable (θ)

/-- The identification of equal stages is a homeomorphism. -/
theorem isHomeomorph_thomCast {m n : ℕ} (h : m = n) : IsHomeomorph (thomCast θ h) := by
  subst h
  exact (Homeomorph.refl _).isHomeomorph

/-- The shifted stage is a closed part of the Thom space of the normal planes. -/
theorem isClosedEmbedding_stageThomShift (q : ℕ) : IsClosedEmbedding (stageThomShift θ q) :=
  (isClosedEmbedding_stageThom θ (q + 1)).comp
    (isHomeomorph_thomCast θ (Nat.add_comm 1 q)).isClosedEmbedding

/-- The shifted stage has the image of the stage. -/
theorem range_stageThomShift (q : ℕ) :
    range (stageThomShift θ q) = range (stageThom θ (q + 1)) :=
  (isHomeomorph_thomCast θ (Nat.add_comm 1 q)).surjective.range_comp _

/-- The loops of the Thom spaces of normal planes with values in the image of the stage. -/
abbrev stageImageClass (q : ℕ) :
    FamilyClass ((Fin q → I) → ThomPlanes (euclideanPlaneMap θ (q + 1))) :=
  ((continuousClass _).loops q (thomBase _)).sub
    fun γ ↦ ∀ y, γ y ∈ range (stageThom θ (q + 1))

/-- The stages are the loops with values in the image of the stage. -/
theorem exists_iso_stageImageClass (q : ℕ) :
    ∃ e : (spectrumSeq θ).obj q ⟶ (stageImageClass θ q).space, IsIso e ∧
      e ≫ FamilyClass.inclHom (F := stageImageClass θ q)
        (G := (continuousClass _).loops q (thomBase _)) (fun _ hv ↦ hv.1) =
        (stageToThom θ).app q := by
  let f := stageThomShift θ q
  exact exists_iso_singularLoops (F := continuousClass _) (q := q) (f := f)
    (isClosedEmbedding_stageThomShift θ q).isEmbedding (stageThomShift_base θ q)
    (fun a ↦ (range_stageThomShift θ q).symm ▸ Iff.rfl) (fun g ↦ f.continuous.comp g.continuous)
    fun _ hv ↦ hv

/-- **Stable invariance of the Thom spaces**: for every map `θ` the stages of the infinite loop
space and the loops of the Thom spaces of normal planes have weakly equivalent colimits. -/
theorem isWeakEquivalence_colimMap_stageToThom :
    HigherCat.IsWeakEquivalence (colimMap (stageToThom θ)) := by
  refine Theta.isWeakEquivalence_colimMap_of_stage_deformations
    (G := fun q ↦ (continuousClass (ThomPlanes (euclideanPlaneMap θ (q + 1)))).loops q (thomBase _))
    (p := fun q γ ↦ ∀ y, γ y ∈ range (stageThom θ (q + 1)))
    (step := fun q ↦ thomSuspendHom θ (q + 1) q) (stageToThom θ)
    (exists_iso_stageImageClass θ) fun n l v hb ↦ ?_
  obtain ⟨M, hnM, hM⟩ := exists_isThomSupported
    (⟨fun k : Canon.TopologicalSimplex l × (Fin n → I) ↦ v.1 k.1 k.2, v.2.1⟩ :
      C(_, ThomPlanes (euclideanPlaneMap θ (n + 1))))
  have hm : n ≤ 2 * M := by omega
  let v' := ((thomSeq θ).map (homOfLE hm)).app _ v
  have hsupp : ∀ s y, IsThomSupported M (v'.1 s y) := fun s ↦ forall_map_suspension
      (step := fun q ↦ thomSuspendHom θ (q + 1) q)
      (fun q t x ↦ thomRaise θ (q + 1) (t, x))
    (fun _ _ _ ↦ rfl) (fun _ ↦ IsThomSupported M) (fun _ t _ h ↦ h.thomRaise t) hm v s
    fun y ↦ hM (s, y)
  obtain ⟨W, hW0, hW1, hWr, hWb, -⟩ := exists_thomDeformation θ (2 * M + 1) (M := M) (by omega)
    (K := Canon.TopologicalSimplex l × (Fin (2 * M) → I))
    ⟨fun k ↦ v'.1 k.1 k.2, v'.2.1⟩ fun k ↦ hsupp k.1 k.2
  refine ⟨2 * M, hm, fun z y ↦ W ((z.1, y), z.2), ⟨?_, fun z y hy ↦ ?_⟩, fun s ↦ funext fun y ↦ ?_,
    fun s y ↦ hW1 (s, y), fun z hz y ↦ hWr (z.1, y) ?_ z.2⟩
  · exact W.continuous.comp (f := fun p : (Canon.TopologicalSimplex l × I) × (Fin (2 * M) → I) ↦
      (((p.1.1, p.2), p.1.2) : (Canon.TopologicalSimplex l × (Fin (2 * M) → I)) × I)) (by fun_prop)
  · exact hWb (z.1, y) (v'.2.2 z.1 y hy) z.2
  · exact hW0 (s, y)
  · -- on the boundary the family already lies in the stage
    obtain ⟨j, hj⟩ := hz
    exact forall_map_suspension (step := fun q ↦ thomSuspendHom θ (q + 1) q)
      (fun q t x ↦ thomRaise θ (q + 1) (t, x)) (fun _ _ _ ↦ rfl)
      (fun q x ↦ x ∈ range (stageThom θ (q + 1))) (fun _ t _ h ↦ thomRaise_mem_range t h) hm v z.1
      (hb z.1 ⟨j, hj⟩) y

end CobordismProgram.Stages
