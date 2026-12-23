/-
Normals of a drawing along a strand that follows it.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.ChartChange
import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique

/-!
# Normals of a drawing along a strand

A strand of a closed graph may follow the ribbons of a drawing near one of its parameters only.
Near that parameter the framing of the drawing is read along the strand as one smooth field.

## Main results

* `RibbonSkein.OtherBridge.exists_smooth_drawn_normal`: the smooth field.
-/

universe v u

open CategoryTheory MonoidalCategory Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour)
open RibbonGraphB (outward)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : SpaceChart o}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}

/-- **The normals of a drawing along a strand that follows it** are near a parameter one smooth
field, up to positive multiples and multiples of the velocity. -/
theorem exists_smooth_drawn_normal (P : RibbonGraphB.InManifold.Drawing V o)
    (hT : T.1.image ⊆ φ.image) (e : T.1.Strand) {t₀ : ℝ} (ht₀ : t₀ ∈ T.1.domain e)
    {n₀ : EuclideanSpace ℝ (Fin 3)} {X₀ : V}
    (h₀ : (⟨T.1.curve e t₀, T.1.velocity e t₀, n₀, X₀⟩ :
      Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ P.graph.strands) :
    ∃ W : ℝ → ℝ × ℝ × ℝ, ContDiffWithinAt ℝ ∞ W (T.1.domain e) t₀ ∧
      ∀ᶠ t in 𝓝[T.1.domain e] t₀, ∀ (n : EuclideanSpace ℝ (Fin 3)) (X : V),
        (⟨T.1.curve e t, T.1.velocity e t, n, X⟩ :
          Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ P.graph.strands →
        ∃ b > (0 : ℝ), ∃ c : ℝ, φ.pull (T.1.curve e t) n =
          b • W t + c • φ.pull (T.1.curve e t) (T.1.velocity e t) := by
  set ψ := chartOfDrawing P
  set D := P.diagram
  have hmem : ∀ (r : Fin D.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → D.strand r s ∈ P.nhd :=
    fun r s hs => P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))
  obtain ⟨r, s₀, hs₀, a, ha, b, hb, c, hz⟩ := P.mem_strands_graph_iff.1 h₀
  have hchart₀ : P.chart (D.strand r s₀) = T.1.curve e t₀ := (congrArg Sigma.fst hz).symm
  have hx₀ : T.1.curve e t₀ ∈ ψ.image := ⟨_, hmem r s₀ hs₀, hchart₀⟩
  have hinv₀ : ψ.inv (T.1.curve e t₀) = D.strand r s₀ := by
    rw [← hchart₀]
    exact ψ.inv_chart (hmem r s₀ hs₀)
  -- a local parameter along the ribbon
  have hd₀ : deriv (D.strand r) s₀ ≠ 0 := (D.framing_independent r s₀ hs₀).ne_zero 0
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (deriv (D.strand r) s₀) (norm_ne_zero_iff.2 hd₀)
  set f : ℝ → ℝ := fun s => ℓ (D.strand r s)
  have hfc : ContDiff ℝ ∞ f := ℓ.contDiff.comp (D.strand_contDiff r)
  have hfd : HasDerivAt f (ℓ (deriv (D.strand r) s₀)) s₀ :=
    ℓ.hasFDerivAt.comp_hasDerivAt s₀
      ((D.strand_contDiff r).differentiable (by simp) s₀).hasDerivAt
  have hne : ℓ (deriv (D.strand r) s₀) ≠ 0 := by
    rw [hℓ]
    exact_mod_cast norm_ne_zero_iff.2 hd₀
  let ρ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 _ hne)
  have hfd' : HasFDerivAt f (ρ : ℝ →L[ℝ] ℝ) s₀ := by
    refine hfd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    simp [ρ]
  set g := hfc.contDiffAt.localInverse hfd' (by simp)
  have hgd : ContDiffAt ℝ ∞ g (f s₀) := hfc.contDiffAt.to_localInverse hfd' (by simp)
  obtain ⟨O, hO, hOopen, hs₀O⟩ : ∃ O, (∀ s ∈ O, g (f s) = s) ∧ IsOpen O ∧ s₀ ∈ O :=
    eventually_nhds_iff.1
      (hfc.contDiffAt.hasStrictFDerivAt' hfd' (by simp)).eventually_left_inverse
  -- the points that are not near the given one
  let G : Set ℝ := O ∪ {s | D.graph.annular r = true ∧ (s + 1 ∈ O ∨ s - 1 ∈ O)}
  have hG : IsOpen G := by
    refine hOopen.union ?_
    by_cases hr : D.graph.annular r = true
    · simp only [hr, true_and, ofPred_or]
      exact (hOopen.preimage (by fun_prop)).union (hOopen.preimage (by fun_prop))
    · simp [hr]
  let K : Set (ℝ × ℝ × ℝ) :=
    ⋃ r', D.strand r' '' (Icc (0 : ℝ) 1 ∩ if r' = r then Gᶜ else univ)
  have hK : IsClosed K := by
    refine isClosed_iUnion_of_finite fun r' => IsCompact.isClosed ?_
    refine IsCompact.image ?_ (D.strand_contDiff r').continuous
    split_ifs
    exacts [isCompact_Icc.inter_right hG.isClosed_compl, isCompact_Icc.inter_right isClosed_univ]
  have hp₀K : ψ.inv (T.1.curve e t₀) ∉ K := by
    rw [hinv₀]
    intro hmemK
    obtain ⟨r', s, ⟨hs, hsG⟩, heq⟩ := mem_iUnion.1 hmemK
    obtain ⟨rfl, hss⟩ := D.strand_injective r' r s s₀ hs hs₀ heq
    rw [if_pos rfl] at hsG
    refine hsG ?_
    rcases hss with rfl | ⟨han, habs⟩
    · exact Or.inl hs₀O
    · refine Or.inr ⟨han, ?_⟩
      rcases (abs_eq zero_le_one).1 habs with h | h
      · exact Or.inr (by rwa [show s - 1 = s₀ by linarith])
      · exact Or.inl (by rwa [show s + 1 = s₀ by linarith])
  -- the framing of the ribbon along the strand
  set u : ℝ → ℝ × ℝ × ℝ := fun t => D.framing r (g (ℓ (ψ.inv (T.1.curve e t))))
  have hγ := contDiffWithinAt_inv_curve ψ e ht₀ hx₀
  have hu : ContDiffWithinAt ℝ ∞ u (T.1.domain e) t₀ := by
    refine (D.framing_contDiff r).comp_contDiffWithinAt ?_
    have h1 : ContDiffWithinAt ℝ ∞ (fun t => ℓ (ψ.inv (T.1.curve e t))) (T.1.domain e) t₀ :=
      ℓ.contDiff.comp_contDiffWithinAt hγ
    refine ContDiffAt.comp_contDiffWithinAt (g := g) t₀ ?_ h1
    rw [hinv₀]
    exact hgd
  refine ⟨fun t => φ.pull (T.1.curve e t) (ψ.push (ψ.inv (T.1.curve e t)) (u t)),
    contDiffWithinAt_push hT e ht₀ hx₀ hu, ?_⟩
  filter_upwards [hγ.continuousWithinAt.preimage_mem_nhdsWithin
    (hK.isOpen_compl.mem_nhds hp₀K)] with t htK n X hn
  obtain ⟨r', s, hs, a', ha', b', hb', c', hz'⟩ := P.mem_strands_graph_iff.1 hn
  have hps : ψ.inv (T.1.curve e t) = D.strand r' s := by
    rw [show T.1.curve e t = P.chart (D.strand r' s) from congrArg Sigma.fst hz']
    exact ψ.inv_chart (hmem r' s hs)
  obtain ⟨rfl, hsG⟩ : r' = r ∧ s ∈ G := by
    by_contra hcon
    refine htK (mem_iUnion.2 ⟨r', s, ⟨hs, ?_⟩, hps.symm⟩)
    by_cases hr : r' = r
    · rw [if_pos hr]
      exact fun hsG => hcon ⟨hr, hsG⟩
    · rw [if_neg hr]
      exact mem_univ s
  obtain ⟨s', hs'O, e1, e3⟩ : ∃ s' ∈ O, D.strand r' s' = D.strand r' s ∧
      D.framing r' s' = D.framing r' s := by
    rcases hsG with hsO | ⟨han, hsO | hsO⟩
    · exact ⟨s, hsO, rfl, rfl⟩
    · exact ⟨s + 1, hsO, (D.annular_periodic r' han).1 s, (D.annular_periodic r' han).2 s⟩
    · refine ⟨s - 1, hsO, ?_, ?_⟩
      exacts [(D.annular_periodic r' han).1.sub_eq s, (D.annular_periodic r' han).2.sub_eq s]
  have hut : u t = D.framing r' s := by
    simp only [u, hps, ← e1]
    exact (congrArg (D.framing r') (hO s' hs'O)).trans e3
  set o' : ℝ := outward (D.graph.dir r')
  have hvel : (T.1.velocity e t : EuclideanSpace ℝ (Fin 3)) =
      ψ.push (D.strand r' s) ((a' * o') • deriv (D.strand r') s) :=
    congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V =>
      (z.2.1 : EuclideanSpace ℝ (Fin 3))) hz'
  have hn' : n = ψ.push (D.strand r' s)
      (b' • D.framing r' s + c' • deriv (D.strand r') s) :=
    congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V =>
      (z.2.2.1 : EuclideanSpace ℝ (Fin 3))) hz'
  have ho : a' * o' ≠ 0 :=
    mul_ne_zero ha'.ne' (by simp only [o']; cases D.graph.dir r' <;> simp [RibbonGraphB.outward])
  refine ⟨b', hb', c' / (a' * o'), ?_⟩
  rw [hn', hut, hps, hvel, map_add (ψ.push _), map_smul (ψ.push _), map_smul (ψ.push _),
    map_smul (ψ.push _), map_add (φ.pull _), map_smul (φ.pull _), map_smul (φ.pull _),
    map_smul (φ.pull _), smul_smul, div_mul_cancel₀ _ ho]

end RibbonSkein.OtherBridge
