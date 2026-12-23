/-
Closed fillings of lists placed at the seams of open books.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.JoinFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.LeafCollar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.MarkedBlock
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.MemberModel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Placement
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.MarkedPresentation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.FilledClosing

/-!
# Placed closings

A bordism from the union of a list of atoms to the empty surface, glued to the filling of the
list, is presented by one open book in which the fillings of the atoms are thin copies of their
models at the seam, at separated ranges of slots with a spare slot before them.

## Main results

* `FieldTheoryResults.Orbifold.exists_presentation_blocks`: disjoint blocks at the seam of one open book.
* `FieldTheoryResults.Orbifold.exists_placedClosing`: the placed closing.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Braid Braid.ClosedBraid DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

universe w

namespace FieldTheoryResults.Orbifold


/-- Moving along the row shifts the slots of the seam chart. -/
theorem seamChart_single_add {n : ℕ} (w : List (Fin (n - 1) × Bool)) (a b : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    seamChart w a (EuclideanSpace.single 0 (b : ℝ) + x) = seamChart w (a + b) x := by
  simp only [seamChart, seamPage, PiLp.add_apply, PiLp.single_apply, if_true, Fin.reduceEq,
    if_false, zero_add, Nat.cast_add]
  rw [show (b : ℝ) + x 0 + a = x 0 + (a + b) by ring]

section Closed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] [CompactSpace M] in
/-- A connected oriented manifold has a block of any size. -/
theorem exists_isBlock (o : Manifold.Orientation (𝓡 3) M) (g : ℕ) : ∃ e, IsBlock o g e := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  set φ := chartAt (EuclideanSpace ℝ (Fin 3)) p
  set c : EuclideanSpace ℝ (Fin 3) := φ p
  have hs : ∀ y ∈ φ.target, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ.symm y := fun y hy =>
    Manifold.isLocalDiffeomorphAt_chart_symm (IsManifold.chart_mem_maximalAtlas p) hy
  have hc : c ∈ φ.target := φ.map_source (mem_chart_source (EuclideanSpace ℝ (Fin 3)) p)
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  -- a chart about the centre, preserving the orientation there
  obtain ⟨A, hA0, hA⟩ : ∃ A : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (EuclideanSpace ℝ (Fin 3)), A 0 = c ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o (φ.symm ∘ A) 0 := by
    let T := fun L : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) =>
      L.toDiffeomorph.trans
      (⟨Equiv.addLeft c, (contDiff_const.add contDiff_id).contMDiff,
        (contDiff_const.add contDiff_id).contMDiff⟩ :
        (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)))
    have hT : ∀ L, T L 0 = c := fun L => show c + L 0 = c by simp
    have hstep : ∀ (L : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)))
        (o' : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (o'' : Manifold.Orientation (𝓡 3) M), (Manifold.Orientation.euclidean 3).Preserves o' L →
        o'.Preserves o' (fun x => c + x) → o'.PreservesAt o'' φ.symm c →
        (Manifold.Orientation.euclidean 3).PreservesAt o'' (φ.symm ∘ T L) 0 :=
      fun L o' o'' h₁ h₂ h₃ => by
      have hd := (hs c hc).mdifferentiableAt (by simp)
      refine Manifold.Orientation.PreservesAt.comp (g := φ.symm) (hT L ▸ h₃) ?_ (hT L ▸ hd)
        ((T L).contMDiff.mdifferentiable (by simp) 0)
      exact (h₂ (L 0)).comp (h₁ 0)
        ((contDiff_const.add contDiff_id).contMDiff.mdifferentiable (n := ∞) (by simp) _)
        (L.differentiableAt.mdifferentiableAt)
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o
      ((hs c hc).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · exact ⟨T (.refl ℝ (EuclideanSpace ℝ (Fin 3))), hT _, hstep _
        (Manifold.Orientation.euclidean 3) o
        (fun x => (Manifold.Orientation.euclidean 3).preservesAt_id x)
        (Manifold.Orientation.euclidean_preserves_add_left c) h⟩
    · set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      have h' := h.neg
      rw [Manifold.Orientation.neg_neg] at h'
      exact ⟨T ((Submodule.span ℝ {v})ᗮ.reflection.toContinuousLinearEquiv), hT _,
        hstep _ (-(Manifold.Orientation.euclidean 3)) o
          (Manifold.Orientation.euclidean_reverses_reflection v (by simp [v]))
          (fun x => (Manifold.Orientation.euclidean_preserves_add_left c x).neg) h'⟩
  set h := φ.symm ∘ A
  have hl : ∀ x ∈ A ⁻¹' φ.target, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x := fun x hx =>
    IsLocalDiffeomorphAt.comp (hf := A.isLocalDiffeomorph x) (hg := hs _ hx)
  have hW : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      A x ∈ φ.target ∧ (Manifold.Orientation.euclidean 3).PreservesAt o h x :=
    (A.continuous.continuousAt.eventually_mem (φ.open_target.mem_nhds (hA0 ▸ hc))).and
      (hA.eventually ((hl 0 (show A 0 ∈ _ from hA0 ▸ hc)).contMDiffAt.of_le (by simp)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hW
  -- the chart, squeezed
  obtain ⟨R, hR, hsub⟩ :=
    (((isCompact_holedRect g).isBounded.thickening (δ := 1))).exists_pos_norm_lt
  set r : ℝ := δ / R with hr
  have hr0 : 0 < r := div_pos hδ hR
  have hmem : ∀ x ∈ thickening 1 (holedRect g), dist (r • x) 0 < δ := fun x hx => by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    calc r * ‖x‖ < r * R := mul_lt_mul_of_pos_left (hsub x hx) hr0
      _ = δ := div_mul_cancel₀ δ hR.ne'
  let S : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r hr0.ne')
  have hS : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) S :=
    Manifold.Orientation.euclidean_preserves_of_det_pos S (by
    rw [show (S.toLinearEquiv : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))) =
        r • LinearMap.id from LinearMap.ext fun x => rfl,
      LinearMap.det_smul]
    simpa using pow_pos hr0 _)
  refine ⟨h ∘ S, 1, one_pos, fun x hx y hy e => S.injective (A.injective
    (φ.symm.injOn (hball (hmem x hx)).1 (hball (hmem y hy)).1 e)), fun x hx => ?_⟩
  obtain ⟨ht, hp⟩ := hball (hmem x hx)
  exact ⟨IsLocalDiffeomorphAt.comp (hf := S.toDiffeomorph.isLocalDiffeomorph x) (hg := hl _ ht),
    Manifold.Orientation.PreservesAt.comp (g := h) hp (hS x)
      ((hl _ ht).mdifferentiableAt (by simp))
      (S.differentiableAt.mdifferentiableAt)⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- Blocks with disjoint rectangles are germs of blocks with disjoint rectangles and one hole
more each. -/
theorem exists_wider_blocks {o : Manifold.Orientation (𝓡 3) M} {J : Type*} [Finite J] {g : J → ℕ}
    {e : J → (EuclideanSpace ℝ (Fin 3)) → M} (he : ∀ j, IsBlock o (g j) (e j))
    (hdisj : Pairwise fun i j => Disjoint (e i '' holedRect (g i)) (e j '' holedRect (g j))) :
    ∃ e' : J → (EuclideanSpace ℝ (Fin 3)) → M, (∀ j, IsBlock o (g j + 1) (e' j)) ∧
      (Pairwise fun i j =>
        Disjoint (e' i '' holedRect (g i + 1)) (e' j '' holedRect (g j + 1))) ∧
      ∀ j, holedRect (g j) ⊆ holedRect (g j + 1) ∧
        ∀ᶠ x in 𝓝ˢ (holedRect (g j)), e' j x = e j x := by
  classical
  choose U W hU hW hiU hjW hUW using fun p : {p : J × J // p.1 ≠ p.2} =>
    SeparatedNhds.of_isCompact_isCompact (he p.1.1).isCompact_image (he p.1.2).isCompact_image
      (hdisj p.2)
  let O : J → Set M := fun j =>
    ⋂ k : {k : J // j ≠ k}, U ⟨(j, k.1), k.2⟩ ∩ W ⟨(k.1, j), k.2.symm⟩
  have hO : ∀ j, IsOpen (O j) := fun j => isOpen_iInter_of_finite fun k => (hU _).inter (hW _)
  choose e' he' hmaps hgerm using fun j => (he j).exists_extend 1 (hO j) fun x hx =>
    mem_iInter.2 fun k => ⟨hiU _ ⟨x, hx, rfl⟩, hjW ⟨(k.1, j), k.2.symm⟩ ⟨x, hx, rfl⟩⟩
  refine ⟨e', he', fun i j hij => ?_, fun j => ⟨fun x hx => ?_,
    eventually_nhdsSet_iff_forall.2 (hgerm j)⟩⟩
  · refine (hUW ⟨(i, j), hij⟩).mono (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨x, hx, rfl⟩ := hy
      exact (mem_iInter.1 (hmaps i hx) ⟨j, hij⟩).1
    · obtain ⟨x, hx, rfl⟩ := hy
      exact (mem_iInter.1 (hmaps j hx) ⟨i, hij.symm⟩).2
  · have h := add_single_mem_holedRect (n := 0) (G := g j + 1) (by omega) hx
    rwa [show EuclideanSpace.single (0 : Fin 3) ((0 : ℕ) : ℝ) = 0 by ext k; simp, add_zero] at h

/-- **Disjoint blocks at the seam of one open book**: a diffeomorphism carries their germs to the
readings of the seam at separated ranges of slots, with a spare slot before all of them and two
or more between them; each range with its two neighbours is in different components. -/
theorem exists_presentation_blocks (o : Manifold.Orientation (𝓡 3) M) {J : Type*} [Finite J]
    (g : J → ℕ) (e : J → (EuclideanSpace ℝ (Fin 3)) → M) (he : ∀ j, IsBlock o (g j) (e j))
    (hdisj : Pairwise fun i j => Disjoint (e i '' holedRect (g i)) (e j '' holedRect (g j))) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool))
      (P : Presentation punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit) o
        (ContinuousMap.const M PUnit.unit)) (a : J → ℕ) (s : ℕ) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M),
      2 ≤ n ∧ s < n ∧ (∀ j, s < a j ∧ a j + g j < n) ∧
      (∀ i j, i ≠ j → a i + g i + 1 < a j ∨ a j + g j + 1 < a i) ∧
      InjOn (fun k : Fin n => ReshetikhinTuraev.Component.mk w k)
        {k | (k : ℕ) = s ∨ ∃ j, (k : ℕ) ∈ Icc (a j - 1) (a j + g j)} ∧
      o.Preserves o Φ ∧
      ∀ j, ∀ᶠ x in 𝓝ˢ (holedRect (g j)),
        Φ (e j x) = P.surgery (Knot.stereoInv (seamChart w (a j) x)) := by
  obtain ⟨G, e', off, hG, he', hoff, hsep, hgerm⟩ :
      ∃ (G : ℕ) (e' : (EuclideanSpace ℝ (Fin 3)) → M) (off : J → ℕ), 2 ≤ G ∧ IsBlock o G e' ∧
        (∀ j, 1 ≤ off j ∧ off j + g j < G) ∧
        (∀ i j, i ≠ j → off i + g i + 1 < off j ∨ off j + g j + 1 < off i) ∧
        ∀ j, ∀ᶠ x in 𝓝ˢ (holedRect (g j)),
          e j x = e' (EuclideanSpace.single 0 (off j : ℝ) + x) := by
    rcases isEmpty_or_nonempty J with hJ | hJ
    · obtain ⟨e', he'⟩ := exists_isBlock o 2
      exact ⟨2, e', fun _ => 0, le_rfl, he', fun j => isEmptyElim j, fun j => isEmptyElim j,
        fun j => isEmptyElim j⟩
    · obtain ⟨e₁, he₁, hdisj₁, hwide⟩ := exists_wider_blocks he hdisj
      obtain ⟨G, e', off, h₁, h₂, h₃, h₄⟩ :=
        exists_block_of_family (fun j => g j + 1) e₁ he₁ hdisj₁
      refine ⟨G, e', off, by obtain ⟨j⟩ := hJ; have := h₂ j; omega, h₁,
        fun j => ⟨(h₂ j).1, by have := (h₂ j).2; omega⟩,
        fun i j hij => (h₃ i j hij).imp (fun h => by omega) fun h => by omega, fun j => ?_⟩
      filter_upwards [(hwide j).2, nhdsSet_mono (hwide j).1 (h₄ j)] with x h h'
      rw [← h, h']
  obtain ⟨n, w, P, a₀, ha₀, hinj, heq⟩ := exists_markedPresentation o (by omega) he'
  obtain ⟨Φ₁, hΦ₁, -, hΦ₁germ⟩ :=
    exists_diffeomorph_seamChart P (by omega) ha₀ he' heq isOpen_univ (subset_univ _)
  refine ⟨n, w, P, fun j => a₀ + off j, a₀, Φ₁, by omega, by omega,
    fun j => ⟨?_, ?_⟩, fun i j hij => ?_, ?_, fun x => ?_, fun j => ?_⟩
  · show a₀ < a₀ + off j
    have := (hoff j).1; omega
  · show a₀ + off j + g j < n
    have := (hoff j).2; omega
  · show a₀ + off i + g i + 1 < a₀ + off j ∨ a₀ + off j + g j + 1 < a₀ + off i
    exact (hsep i j hij).imp (fun h => by omega) fun h => by omega
  · -- the slots in use are those of the joined block
    have hmem : ∀ k ∈ {k : Fin n | (k : ℕ) = a₀ ∨
        ∃ j, (k : ℕ) ∈ Icc (a₀ + off j - 1) (a₀ + off j + g j)},
        a₀ ≤ (k : ℕ) ∧ (k : ℕ) - a₀ < G := by
      rintro k (hk | ⟨j, hk₁, hk₂⟩)
      · omega
      · have := hoff j; omega
    intro k hk k' hk' h
    obtain ⟨h₁, h₂⟩ := hmem k hk
    obtain ⟨h₁', h₂'⟩ := hmem k' hk'
    have hkk : ∀ (q : Fin n) (hq : a₀ ≤ (q : ℕ)) (hq' : (q : ℕ) - a₀ < G),
        (⟨a₀ + (⟨(q : ℕ) - a₀, hq'⟩ : Fin G), by omega⟩ : Fin n) = q :=
      fun q hq _ => Fin.ext (by simp only; omega)
    have := @hinj ⟨(k : ℕ) - a₀, h₂⟩ ⟨(k' : ℕ) - a₀, h₂'⟩
      (by simpa only [hkk k h₁ h₂, hkk k' h₁' h₂'] using h)
    exact Fin.ext (by have := congrArg Fin.val this; simp only at this; omega)
  · exact hΦ₁ x
  · have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
        EuclideanSpace.single 0 (off j : ℝ) + x := by fun_prop
    have hm : MapsTo (fun x : (EuclideanSpace ℝ (Fin 3)) => EuclideanSpace.single 0 (off j : ℝ) + x)
        (holedRect (g j)) (holedRect G) := fun x hx => by
      simpa only [add_comm] using add_single_mem_holedRect (hoff j).2.le hx
    filter_upwards [hgerm j, (hc.tendsto_nhdsSet hm).eventually hΦ₁germ] with x h₁ h₂
    rw [h₁, h₂, seamChart_single_add]

end Closed

/-- **Disjoint blocks at the seam of one open book**, in a closed bordism. -/
theorem exists_presentation_blocks_bordism
    (X : BordismB BordismB.ExtendedSurface.empty.surface BordismB.ExtendedSurface.empty.surface)
    [ConnectedSpace X.carrier] {J : Type*} [Finite J] (g : J → ℕ)
    (e : J → (EuclideanSpace ℝ (Fin 3)) → X.carrier) (he : ∀ j, IsBlock X.orientation (g j) (e j))
    (hdisj : Pairwise fun i j => Disjoint (e i '' holedRect (g i)) (e j '' holedRect (g j))) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool))
      (P : Presentation punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
        X.orientation (ContinuousMap.const X.carrier PUnit.unit)) (a : J → ℕ) (s : ℕ)
      (Φ : X.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.carrier),
      2 ≤ n ∧ s < n ∧ (∀ j, s < a j ∧ a j + g j < n) ∧
      (∀ i j, i ≠ j → a i + g i + 1 < a j ∨ a j + g j + 1 < a i) ∧
      InjOn (fun k : Fin n => ReshetikhinTuraev.Component.mk w k)
        {k | (k : ℕ) = s ∨ ∃ j, (k : ℕ) ∈ Icc (a j - 1) (a j + g j)} ∧
      X.orientation.Preserves X.orientation Φ ∧
      ∀ j, ∀ᶠ x in 𝓝ˢ (holedRect (g j)),
        Φ (e j x) = P.surgery (Knot.stereoInv (seamChart w (a j) x)) := by
  obtain ⟨C, hC, f, hf⟩ := X.exists_partModel ⊤ (by simp) (by simpa using isConnected_univ)
  let incl : (⊤ : TopologicalSpace.Opens X.carrier) ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.carrier :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := Manifold.contMDiff_opens_iff.2 contMDiff_id }
  let ψ : C.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.carrier := f.symm.trans incl
  have hψ : C.orientation.Preserves X.orientation ψ := fun y =>
    (X.orientation.restrictOpens_preserves ⊤ (f.symm y)).comp (hf.diffeomorph_symm y)
      (incl.contMDiff.mdifferentiable (by simp) _) (f.symm.contMDiff.mdifferentiable (by simp) _)
  have hψ' := hψ.diffeomorph_symm
  have he' : ∀ j, IsBlock C.orientation (g j) (ψ.symm ∘ e j) := fun j =>
    (he j).comp_diffeomorph ψ.symm hψ'
  obtain ⟨n, w, P, a, s, Φ, hn, hs, ha, hsep, hcomp, hΦ, hgerm⟩ :=
    exists_presentation_blocks C.orientation g _ he' fun i j hij => by
      show Disjoint ((ψ.symm ∘ e i) '' _) ((ψ.symm ∘ e j) '' _)
      rw [image_comp, image_comp]
      exact disjoint_image_of_injective ψ.symm.injective (hdisj hij)
  obtain ⟨P', hP'⟩ := exists_presentation_comp P ψ hψ
    (f' := ContinuousMap.const X.carrier PUnit.unit) fun _ => rfl
  refine ⟨n, w, P', a, s, (ψ.symm.trans Φ).trans ψ, hn, hs, ha, hsep, hcomp, fun y => ?_,
    fun j => (hgerm j).mono fun x hx => ?_⟩
  · exact (hψ _).comp ((hΦ _).comp (hψ' y) (Φ.contMDiff.mdifferentiable (by simp) _)
      (ψ.symm.contMDiff.mdifferentiable (by simp) _))
      (ψ.contMDiff.mdifferentiable (by simp) _)
      ((ψ.symm.trans Φ).contMDiff.mdifferentiable (by simp) _)
  · rw [hP']
    exact congrArg ψ hx

variable {I : Type w} {A : I → BordismB.ExtendedSurface}
  {N : ∀ a, BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty (A a)} {m : I → ℕ}
  {ι : ∀ a, (N a).toBordismB.carrier → EuclideanSpace ℝ (Fin 3)}
  {V : I → Set (EuclideanSpace ℝ (Fin 3))}

/-- **The placed closing.**  A connected bordism to the empty surface is glued to the filling of
its list, and one open book presents the result with the fillings at the leaves as thin copies of
their models at the seam: for every small proportion a diffeomorphism that preserves the
orientation carries them there.  A slot before all of theirs is spare, and two or more lie
between any two of theirs; each range with its two neighbours is in different components. -/
theorem exists_placedClosing
    (hmodel : ∀ a, IsMemberModel (N a) (m a) (ι a) (V a))
    (hA : ∀ a, Nonempty (A a).surface.carrier)
    (hN : ∀ a, PreconnectedSpace (N a).toBordismB.carrier) {l : FreeMagma (Option I)}
    (W : BordismB.ExtendedBordismB (listSurface A l) BordismB.ExtendedSurface.empty)
    [ConnectedSpace W.toBordismB.carrier] :
    ∃ (X : BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty)
      (j₁ : (listFilling N l).toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W.toBordismB.carrier → X.toBordismB.carrier),
      (listFilling N l).IsGluing W X j₁ j₂ ∧ ConnectedSpace X.toBordismB.carrier ∧
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool))
        (P : Presentation punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
          X.toBordismB.orientation (ContinuousMap.const X.toBordismB.carrier PUnit.unit))
        (a : ListLeaf l → ℕ) (s : ℕ),
        2 ≤ n ∧ s < n ∧ (∀ i, s < a i ∧ a i + m i.label < n) ∧
        (∀ i k, i ≠ k → a i + m i.label + 1 < a k ∨ a k + m k.label + 1 < a i) ∧
        InjOn (fun k : Fin n => ReshetikhinTuraev.Component.mk w k)
          {k | (k : ℕ) = s ∨ ∃ i, (k : ℕ) ∈ Icc (a i - 1) (a i + m i.label)} ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : X.toBordismB.carrier
            ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier,
          X.toBordismB.orientation.Preserves X.toBordismB.orientation Φ ∧
          ∀ i x, Φ (j₁ (ListLeaf.map N l i x)) =
            P.surgery (Knot.stereoInv (seamChart w (a i) (scaleNormal ε (ι i.label x)))) := by
  obtain ⟨X, j₁, j₂, hX⟩ := exists_extended_isGluing (listFilling N l) W
  have hXc := connectedSpace_of_isGluing_listFilling hX hA hN
  refine ⟨X, j₁, j₂, hX, hXc, ?_⟩
  obtain ⟨β, hβ, hapart⟩ := exists_leafCollars hX.1
  have hext : ∀ i : ListLeaf l, ∃ e : EuclideanSpace ℝ (Fin 3) → X.toBordismB.carrier,
      InjOn e (V i.label) ∧
      (∀ x ∈ V i.label, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ e x ∧
        (Manifold.Orientation.euclidean 3).PreservesAt X.toBordismB.orientation e x) ∧
      (∀ x, e (ι i.label x) = j₁ (ListLeaf.map N l i x)) ∧
      e '' V i.label ⊆ range (j₁ ∘ ListLeaf.map N l i) ∪ range (β i) := fun i => by
    obtain ⟨h₁, h₂, h₃⟩ := leaf_embedding hX.1 i
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hβ i
    have hm : ∀ x, MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ)
        (fun x : EuclideanSpace ℝ (Fin 1) => x 0) x := fun x =>
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt.mdifferentiableAt
    -- the coordinate of the line, as a linear equivalence
    obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] ℝ, ∀ v, L v = v 0 :=
      ⟨{ toFun := fun v => v 0
         map_add' := fun _ _ => by simp
         map_smul' := fun _ _ => by simp
         invFun := fun t => EuclideanSpace.single 0 t
         left_inv := fun v => by
          ext k
          obtain rfl : k = 0 := Subsingleton.elim _ _
          simp
         right_inv := fun t => by simp }, fun _ => rfl⟩
    have hb : ∀ k : Fin 1, L ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis k) = 1 := fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [hL]
      simp
    have hkey : ∀ (e₁ : 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))
        (e₂ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ ℝ)
        (e₃ : 1 = Module.finrank ℝ ℝ),
        Orientation.reindex ℝ ℝ (finCongr e₂)
          (Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))) L
            (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 1)) (finCongr e₁)
              (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation)) =
        ((Module.Basis.singleton (Fin 1) ℝ).reindex (finCongr e₃)).orientation := by
      intro e₁ e₂ e₃
      rw [← Module.Basis.orientation_reindex, ← Module.Basis.orientation_map,
        ← Module.Basis.orientation_reindex]
      congr 1
      refine DFunLike.ext _ _ fun k => ?_
      simp only [Module.Basis.reindex_apply, Module.Basis.map_apply,
        Module.Basis.singleton_apply, hb]
    have hline : (Manifold.Orientation.euclidean 1).Preserves Manifold.lineOrientation
        (fun x : EuclideanSpace ℝ (Fin 1) => x 0) := by
      intro x
      have hmf : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℝ) (fun x : EuclideanSpace ℝ (Fin 1) => x 0) x
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasMFDerivAt
      unfold Manifold.Orientation.PreservesAt
      exact ⟨L, fun v => (hL v).trans (DFunLike.congr_fun hmf.mfderiv v).symm,
        hkey (by simp) (by simp) (by simp)⟩
    have hq : ((Manifold.Orientation.euclidean 1).prod (A i.label).surface.orientation).Preserves
        (Manifold.lineOrientation.prod (A i.label).surface.orientation)
        (fun p : EuclideanSpace ℝ (Fin 1) × (A i.label).surface.carrier => (p.1 0, p.2)) := by
      intro p
      have hid := (A i.label).surface.orientation.preservesAt_id p.2
      first
        | exact (hline p.1).prodMap hid
        | exact (hline p.1).prodMap hid (hm p.1) mdifferentiableAt_id
        | exact (hline p.1).prodMap (hm p.1) mdifferentiableAt_id hid
        | exact (hline p.1).prod hid
        | exact (hline p.1).prod hid (hm p.1) mdifferentiableAt_id
        | exact hline.prodMap (fun y => (A i.label).surface.orientation.preservesAt_id y) p
        | exact Manifold.Orientation.preservesAt_prodMap (hline p.1) hid
        | exact Manifold.Orientation.preservesAt_prodMap (hm p.1) mdifferentiableAt_id
            (hline p.1) hid
    have hβq : ((Manifold.Orientation.euclidean 1).prod (A i.label).surface.orientation).Preserves
        X.toBordismB.orientation (β i ∘
          fun p : EuclideanSpace ℝ (Fin 1) × (A i.label).surface.carrier => (p.1 0, p.2)) := by
      intro p
      have hf : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ)
          (fun p : EuclideanSpace ℝ (Fin 1) × (A i.label).surface.carrier => p.1 0) p :=
        MDifferentiableAt.comp (g := fun x : EuclideanSpace ℝ (Fin 1) => x 0) (f := Prod.fst) p
          (hm p.1) mdifferentiableAt_fst
      exact Manifold.Orientation.PreservesAt.comp (g := β i) (b₃ _) (hq p)
        (b₂.contMDiff.mdifferentiable (by simp) _) (hf.prodMk mdifferentiableAt_snd)
    exact (hmodel i.label).exists_extension _ _ (β i) h₁ h₂ h₃ b₁ b₂ hβq b₄ b₅
  choose e hinj he hι heV using hext
  have hdisj : Pairwise fun i k =>
      Disjoint (e i '' V i.label) (e k '' V k.label) := fun i k hik =>
    (hapart hik).mono (heV i) (heV k)
  obtain ⟨n, w, P, a, s, Φ₀, hn, hs, ha, hsep, hcomp, hΦ₀, hgerm⟩ :=
    exists_presentation_blocks_bordism X.toBordismB (fun i : ListLeaf l => m i.label)
      e (fun i => (hmodel i.label).isBlock_extension (hinj i) (he i))
      fun i k hik => (hdisj hik).mono (image_mono (hmodel i.label).holedRect_subset)
        (image_mono (hmodel k.label).holedRect_subset)
  refine ⟨n, w, P, a, s, hn, hs, ha, hsep, hcomp, ?_⟩
  refine (eventually_exists_placement (fun i : ListLeaf l => (hmodel i.label).continuous)
    (fun i => (hmodel i.label).isOpen) (fun i => (hmodel i.label).segment_mem) hinj he hdisj hι
    (m := fun i => m i.label) (fun i => (hmodel i.label).shadow_mem) Φ₀ hΦ₀
    (fun x => P.surgery (Knot.stereoInv (seamChart w 0 x)))
    (fun i => EuclideanSpace.single 0 (a i : ℝ)) fun i => (hgerm i).mono fun x hx => ?_).mono
    fun ε ⟨Φ, hΦ, hΦeq⟩ => ⟨Φ, hΦ, fun i x => ?_⟩
  · rw [hx, seamChart_single_add, Nat.zero_add]
  · rw [hΦeq, seamChart_single_add, Nat.zero_add]

end FieldTheoryResults.Orbifold

end
