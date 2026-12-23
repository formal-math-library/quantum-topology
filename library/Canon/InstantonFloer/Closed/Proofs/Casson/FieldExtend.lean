/-
Global fields from fields on an open piece.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.BorderPairs
import Canon.InstantonFloer.Closed.Proofs.Gluing.SliceFields
import Canon.Lemmas.Manifold.FrameDerivLocal
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# Extension of families of fields from an open piece

A linear family of imaginary functions, smooth on an open set, is cut off into global
fields which keep their values near a closed subset.  The global fields are continuous in the
parameter and the point together, and so are their derivatives along the frame where those of the
family are.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_extend_functions`: functions.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed.Casson

section Cutoff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- A smooth cut-off: one near a closed set, with support in an open set around it. -/
theorem exists_cutoff_nhdsSet {K O : Set M} (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ tsupport χ ⊆ O := by
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    hO.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKO)
  exact ⟨f, f.contMDiff, h1, fun x hx => by_contra fun hxO =>
    notMem_tsupport_iff_eventuallyEq.2 (h0.filter_mono (nhds_le_nhdsSet hxO)) hx⟩

variable {χ : M → ℝ} {O : Set M} {v : M → ℍ[ℝ]}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A cut-off function is smooth. -/
theorem contMDiff_cutoff_smul (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) (hO : IsOpen O)
    (hsupp : tsupport χ ⊆ O) (hv : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v O) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => χ x • v x := fun x => by
  by_cases hx : x ∈ O
  · exact hχ.contMDiffAt.smul (hv.contMDiffAt (hO.mem_nhds hx))
  · exact contMDiffAt_const.congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h)).mono fun y hy => by
        show χ y • v y = (0 : ℍ[ℝ])
        simp only [hy, Pi.zero_apply, zero_smul])

variable {Q : Type*} [TopologicalSpace Q] {w : Q → M → ℍ[ℝ]}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A cut-off family is continuous in the parameter and the point together. -/
theorem continuous_cutoff_smul (hχ : Continuous χ) (hO : IsOpen O) (hsupp : tsupport χ ⊆ O)
    (hw : ContinuousOn (fun p : Q × M => w p.1 p.2) (univ ×ˢ O)) :
    Continuous fun p : Q × M => χ p.2 • w p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hx : p.2 ∈ O
  · exact ((hχ.comp continuous_snd).continuousAt).smul
      (hw.continuousAt ((isOpen_univ.prod hO).mem_nhds ⟨trivial, hx⟩))
  · refine (continuousAt_const (y := (0 : ℍ[ℝ]))).congr ?_
    have h := (notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h))
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h] with q hq
    simp only [mem_preimage, mem_ofPred_eq] at hq
    simp only [hq, Pi.zero_apply, zero_smul]

variable {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

omit [T2Space M] [CompactSpace M] in
/-- The derivatives along the frame of a cut-off family are continuous in the parameter and the
point together. -/
theorem continuous_deriv_cutoff_smul (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) (hO : IsOpen O)
    (hsupp : tsupport χ ⊆ O) (hs : ∀ q, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w q) O) (a : Fin 3)
    (hw : ContinuousOn (fun p : Q × M => w p.1 p.2) (univ ×ˢ O))
    (hd : ContinuousOn (fun p : Q × M => e.deriv a (w p.1) p.2) (univ ×ˢ O)) :
    Continuous fun p : Q × M => e.deriv a (fun x => χ x • w p.1 x) p.2 := by
  have hei : Continuous fun x => (⟨x, e.toFun a x⟩ : TangentBundle (𝓡 3) M) :=
    continuous_iff_continuousAt.2 fun x =>
      ((e.isFrame.contMDiffOn a).contMDiffAt (isOpen_univ.mem_nhds (mem_univ x))).continuousAt
  have hχd : Continuous (Manifold.frameDeriv e.toFun a χ) :=
    Manifold.continuous_frameDeriv hei hχ (by simp)
  have hsupp' : tsupport (Manifold.frameDeriv e.toFun a χ) ⊆ O := by
    refine (closure_minimal (fun x hx => by_contra fun hn => Function.mem_support.1 hx ?_)
      (isClosed_tsupport χ)).trans
      hsupp
    exact Manifold.frameDeriv_eq_zero_of_eqOn (w := (0 : ℝ)) (isClosed_tsupport χ).isOpen_compl
      (fun y hy => image_eq_zero_of_notMem_tsupport hy) hn a
  have hkey : ∀ q x, e.deriv a (fun y => χ y • w q y) x =
      Manifold.frameDeriv e.toFun a χ x • w q x + χ x • e.deriv a (w q) x := fun q x => by
    by_cases hx : x ∈ O
    · exact Manifold.frameDeriv_fun_bilin e.toFun a (ContinuousLinearMap.lsmul ℝ ℝ)
        (hχ.contMDiffAt.mdifferentiableAt (by simp))
        (((hs q).contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))
    · have hn : x ∉ tsupport χ := fun h => hx (hsupp h)
      rw [image_eq_zero_of_notMem_tsupport hn,
        image_eq_zero_of_notMem_tsupport fun h' => hx (hsupp' h'), zero_smul, zero_smul, add_zero]
      exact Manifold.frameDeriv_eq_zero_of_eqOn (w := (0 : ℍ[ℝ])) (isClosed_tsupport χ).isOpen_compl
        (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) hn a
  simp only [hkey]
  exact (continuous_cutoff_smul hχd hO hsupp' hw).add
    (continuous_cutoff_smul (w := fun q => e.deriv a (w q)) hχ.continuous hO hsupp hd)

end Cutoff

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {Q F : Type*} [TopologicalSpace Q] [AddCommGroup F] [Module ℝ F] {K O : Set M}

variable (e) in
/-- **Families of imaginary functions on an open piece extend**, keeping their values near a
closed subset. -/
theorem exists_extend_functions (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O)
    (v : Q → F →ₗ[ℝ] M → ℍ[ℝ]) (hs : ∀ q f, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (v q f) O)
    (hre : ∀ q f, ∀ x ∈ O, (v q f x).re = 0)
    (hc : ∀ f, ContinuousOn (fun p : Q × M => v p.1 f p.2) (univ ×ˢ O)) :
    ∃ E : Q → F →ₗ[ℝ] functionFields e,
      (∀ q f, ∀ᶠ x in 𝓝ˢ K, (toPair (E q f : PairFields e)).1 x = v q f x) ∧
      (∀ f, Continuous fun p : Q × M => (toPair (E p.1 f : PairFields e)).1 p.2) ∧
      (∀ f, Continuous fun q => E q f) ∧
      ∀ a f, ContinuousOn (fun p : Q × M => e.deriv a (v p.1 f) p.2) (univ ×ˢ O) →
        Continuous fun p : Q × M => e.deriv a (toPair (E p.1 f : PairFields e)).1 p.2 := by
  obtain ⟨χ, hχ, hone, hsupp⟩ := exists_cutoff_nhdsSet hK hO hKO
  have hz : IsConnection (0 : Form M) := fun _ => ⟨contMDiff_const, fun _ => rfl⟩
  have hp : ∀ q f, IsSmoothPair ((fun x => χ x • v q f x, 0) : Pair M) := fun q f =>
    ⟨contMDiff_cutoff_smul hχ hO hsupp (hs q f), fun x => by
      by_cases hx : x ∈ O
      · simp [hre q f x hx]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)], hz⟩
  have hmem : ∀ q f, ofPair e _ (hp q f) ∈ functionFields e := fun q f =>
    mem_functionFields.2 (by rw [toPair_ofPair])
  let E : Q → F →ₗ[ℝ] functionFields e := fun q =>
    { toFun := fun f => ⟨ofPair e _ (hp q f), hmem q f⟩
      map_add' := fun f g => Subtype.ext <| toPair_injective <| by
        simp only [Submodule.coe_add, map_add, toPair_ofPair, Prod.mk_add_mk, add_zero]
        exact Prod.ext (funext fun x => smul_add (χ x) _ _) rfl
      map_smul' := fun c f => Subtype.ext <| toPair_injective <| by
        simp only [SetLike.val_smul, map_smul, toPair_ofPair, Prod.smul_mk, smul_zero,
          RingHom.id_apply]
        exact Prod.ext (funext fun x => smul_comm (χ x) c _) rfl }
  have hE : ∀ q f, toPair (E q f : PairFields e) = (fun x => χ x • v q f x, 0) := fun q f =>
    toPair_ofPair _ (hp q f)
  have hcont : ∀ f, Continuous fun p : Q × M => (toPair (E p.1 f : PairFields e)).1 p.2 := fun f =>
    by
    simp only [hE]
    exact continuous_cutoff_smul (w := fun q => v q f) hχ.continuous hO hsupp (hc f)
  refine ⟨E, fun q f => hone.mono fun x hx => ?_, hcont, fun f => ?_, fun a f hd => ?_⟩
  · rw [hE]
    simp only [hx, one_smul]
  · refine continuous_induced_rng.2 (continuous_pairFields (hcont f) fun a => ?_)
    simp only [Function.comp_apply, hE]
    exact continuous_const
  · simp only [hE]
    exact continuous_deriv_cutoff_smul e hχ hO hsupp (fun q => hs q f) a (hc f) hd

end FarTopology.InstantonClosed.Casson

end
