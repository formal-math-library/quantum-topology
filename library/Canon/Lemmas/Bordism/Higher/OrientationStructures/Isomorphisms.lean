/-
Families of oriented isomorphisms of vector bundles.
-/
import Canon.Lemmas.Bordism.Higher.OrientationStructures.Extension
import Canon.Lemmas.Bordism.Higher.OrientationStructures.OrientedFrames

/-!
# Families of oriented isomorphisms of vector bundles

Let `V` be an oriented vector bundle on a manifold and `E` an oriented vector bundle for which the
space of oriented frames has trivial homotopy groups. An isomorphism of `V` with a pullback of `E`
is an equivariant map of the oriented frames, so the space of these isomorphisms has trivial
homotopy groups.

## Main results

* `HigherBord.exists_isomorphisms`: equivariant maps of frames are oriented isomorphisms.
* `HigherBord.exists_isomorphisms_closedBall`: families over a sphere extend to the ball.
-/

open Bundle Metric Module Set Topology

noncomputable section

namespace HigherBord

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {o₀ : Orientation ℝ F (Fin (finrank ℝ F))}
  {B F₁ : Type*} {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace F₁ V)] [∀ b, TopologicalSpace (V b)] [FiberBundle F₁ V]
  [VectorBundle ℝ F₁ V]
  {w : ∀ b, Orientation ℝ (V b) (Fin (finrank ℝ (V b)))}
  {X F₂ : Type*} {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [TopologicalSpace X]
  [TopologicalSpace (TotalSpace F₂ E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F₂ E]
  [VectorBundle ℝ F₂ E]
  {u : ∀ x, Orientation ℝ (E x) (Fin (finrank ℝ (E x)))}

/-- Equivariant maps between the oriented frames of two vector bundles are the oriented isomorphisms
of the fibres, also in families. -/
theorem exists_isomorphisms (h : HasOrientedFrames F₁ o₀ w) {A : Type*} [TopologicalSpace A]
    {t : OrientedFrame F₁ o₀ w × A → OrientedFrame F₂ o₀ u} (ht : Continuous t)
    (htg : ∀ (g : orientedAutomorphisms o₀) q a, t (g • q, a) = g • t (q, a)) :
    ∃ (f : A → B → X) (L : ∀ a b, V b ≃ₗ[ℝ] E (f a b)),
      Continuous (fun z : A × TotalSpace F₁ V =>
        (⟨f z.1 z.2.proj, L z.1 z.2.proj z.2.2⟩ : TotalSpace F₂ E)) ∧
      (∀ a b, Orientation.congr (L a b) (w b) = u (f a b)) ∧
      ∀ (T : OrientedFrame F₁ o₀ w) a v, (⟨f a T.proj, L a T.proj (T.equiv v)⟩ : TotalSpace F₂ E) =
        ⟨(t (T, a)).proj, (t (T, a)).equiv v⟩ := by
  choose U S hU hbU hSw hS using id h
  let S₀ : ∀ b, OrientedFrame F₁ o₀ w := fun b => ⟨b, S b b, hSw b b⟩
  let Θ : A → TotalSpace F₁ V → TotalSpace F₂ E := fun a ξ =>
    ⟨(t (S₀ ξ.proj, a)).proj, (t (S₀ ξ.proj, a)).equiv ((S ξ.proj ξ.proj).symm ξ.2)⟩
  have key : ∀ (T : OrientedFrame F₁ o₀ w) a v,
      Θ a ⟨T.proj, T.equiv v⟩ = ⟨(t (T, a)).proj, (t (T, a)).equiv v⟩ := by
    intro T a v
    obtain ⟨g, hg⟩ := (OrientedFrame.isPrincipalBundle_proj h).exists_smul_eq
      (show (S₀ T.proj).proj = T.proj from rfl)
    have h1 : ∀ b, Θ a ⟨(g • S₀ b).proj, (g • S₀ b).equiv v⟩ =
        ⟨(t (g • S₀ b, a)).proj, (t (g • S₀ b, a)).equiv v⟩ := fun b => by
      rw [htg]
      exact congrArg (fun y => (⟨(t (S₀ b, a)).proj, (t (S₀ b, a)).equiv y⟩ : TotalSpace F₂ E))
        ((S b b).symm_apply_apply _)
    have h2 := h1 T.proj
    rwa [hg] at h2
  refine ⟨fun a b => (t (S₀ b, a)).proj, fun a b => (S b b).symm.trans (t (S₀ b, a)).equiv,
    continuous_iff_continuousAt.2 fun z₀ => ?_, fun a b => ?_, key⟩
  · let b₀ := z₀.2.proj
    let Z := {z : A × TotalSpace F₁ V | z.2.proj ∈ U b₀}
    have hZ : IsOpen Z := (hU _).preimage ((FiberBundle.continuous_proj F₁ V).comp continuous_snd)
    refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hZ.mem_nhds (hbU _))
    let s : Z → OrientedFrame F₁ o₀ w := fun z => ⟨z.1.2.proj, S b₀ z.1.2.proj, hSw b₀ _⟩
    have hs : Continuous s := OrientedFrame.continuous_iff.2 fun v =>
      (hS b₀ v).comp_continuous ((FiberBundle.continuous_proj F₁ V).comp
        (continuous_snd.comp continuous_subtype_val)) fun z => z.2
    have hv : Continuous fun z : Z => (S b₀ z.1.2.proj).symm z.1.2.2 :=
      (continuousOn_coordinates (hU b₀) (hS b₀)).comp_continuous
        (continuous_snd.comp continuous_subtype_val) fun z => z.2
    refine (OrientedFrame.continuous_eval.comp ((ht.comp (hs.prodMk
      (continuous_fst.comp continuous_subtype_val))).prodMk hv)).congr fun z => ?_
    refine (key (s z) z.1.1 _).symm.trans (congrArg (Θ z.1.1) ?_)
    exact congrArg (TotalSpace.mk z.1.2.proj) ((S b₀ z.1.2.proj).apply_symm_apply z.1.2.2)
  · have h1 : Orientation.congr (S b b).symm (w b) = o₀ := by
      rw [← Orientation.congr_symm, Equiv.symm_apply_eq, hSw]
    rw [Orientation.congr_trans_apply, h1]
    exact (t (S₀ b, a)).congr_eq

/-- **Families of oriented isomorphisms over a sphere extend to the ball** when the space of
oriented frames of the target has trivial homotopy groups. -/
theorem exists_isomorphisms_closedBall [T2Space B] [LocallyCompactSpace B] [SigmaCompactSpace B]
    {d : ℕ} {H : Type*} [TopologicalSpace H] {ι : H → Fin d → ℝ} {r : (Fin d → ℝ) → H}
    (hι : Continuous ι) (hr : Continuous r) (hrι : Function.LeftInverse r ι)
    (hB : ∀ b : B, ∃ e : OpenPartialHomeomorph B H, b ∈ e.source) (h : HasOrientedFrames F₁ o₀ w)
    [Nonempty (OrientedFrame F₂ o₀ u)]
    (hπ : ∀ (k : ℕ) (T : OrientedFrame F₂ o₀ u), Subsingleton (HomotopyGroup.Pi k _ T)) {k : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 → B → X} {L : ∀ a b, V b ≃ₗ[ℝ] E (f a b)}
    (hL : Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 × TotalSpace F₁ V =>
      (⟨f z.1 z.2.proj, L z.1 z.2.proj z.2.2⟩ : TotalSpace F₂ E))
    (hLw : ∀ a b, Orientation.congr (L a b) (w b) = u (f a b)) :
    ∃ (f' : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 → B → X)
      (L' : ∀ a b, V b ≃ₗ[ℝ] E (f' a b)),
      Continuous (fun z : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 × TotalSpace F₁ V =>
        (⟨f' z.1 z.2.proj, L' z.1 z.2.proj z.2.2⟩ : TotalSpace F₂ E)) ∧
      (∀ a b, Orientation.congr (L' a b) (w b) = u (f' a b)) ∧
      ∀ (a : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) b v,
        (⟨f' ⟨a, sphere_subset_closedBall a.2⟩ b, L' _ b v⟩ : TotalSpace F₂ E) =
          ⟨f a b, L a b v⟩ := by
  let s : OrientedFrame F₁ o₀ w × sphere (0 : EuclideanSpace ℝ (Fin k)) 1 → OrientedFrame F₂ o₀ u :=
    fun z => ⟨f z.2 z.1.proj, z.1.equiv.trans (L z.2 z.1.proj), by
      rw [Orientation.congr_trans_apply, z.1.congr_eq, hLw]⟩
  have hs : Continuous s := OrientedFrame.continuous_iff.2 fun v => hL.comp
    (continuous_snd.prodMk ((OrientedFrame.continuous_iff.1 continuous_id v).comp continuous_fst))
  obtain ⟨t, ht, htg, hts⟩ := exists_equivariant_family hι hr hrι
    (OrientedFrame.isPrincipalBundle_proj h) hB hπ hs fun g q a => rfl
  obtain ⟨f', L', hL', hLu, hLt⟩ := exists_isomorphisms h ht htg
  refine ⟨f', L', hL', hLu, fun a b v => ?_⟩
  obtain ⟨U, S, -, -, hSw, -⟩ := h b
  have h1 := hLt ⟨b, S b, hSw b⟩ ⟨a, sphere_subset_closedBall a.2⟩ ((S b).symm v)
  rw [hts] at h1
  simpa [s] using h1

end HigherBord
