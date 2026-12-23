/-
Loops of a bordered Seifert fibred space over the space of fibres without exceptional points.
-/
import Canon.Bridge.Proofs.SmithConjecture.Representation.InteriorTube
import Canon.Bridge.Proofs.SmithConjecture.Representation.TubeHom
import Canon.Lemmas.NormalSurfaces.SeifertBase.FibrePower

/-!
# Loops over the regular part of the space of fibres

Every path of a compact Seifert fibred space is homotopic to one off the exceptional fibres.  By
homotopy lifting, a loop at a boundary point that stays off them and projects to a null-homotopic
loop there is homotopic to a loop in the boundary, and every loop of the space of fibres off the
exceptional points is, up to homotopy, the projection of a loop.

## Main results

* `SmithConjecture.exists_homotopic_notMem_exceptional`: pushing off the exceptional fibres.
* `SmithConjecture.exists_homotopic_mem_boundary`: the kernel of the projection.
* `SmithConjecture.exists_lift_loop`: the lifts.
-/

open Set Topology unitInterval Manifold3
open NormalSurfaces.SeifertBase (exceptional baseInterior finite_exceptional
  exceptional_subset_baseInterior exists_restricted_trivializations)

noncomputable section

namespace SmithConjecture

variable {X : Type*} [TopologicalSpace X] {S : SeifertFibration X}

/-- Paths of a compact space are pushed off the exceptional fibres. -/
theorem exists_homotopic_notMem_exceptional [CompactSpace X] {a b : X}
    (ha : S.fibreMk a ∉ exceptional S) (hb : S.fibreMk b ∉ exceptional S) (γ : Path a b) :
    ∃ r : Path a b, (∀ t, S.fibreMk (r t) ∉ exceptional S) ∧ γ.Homotopic r := by
  have := S.t2Space
  have := S.t2Space_fibreSpace
  have hfin := finite_exceptional S
  obtain ⟨N, hN, hNd⟩ := hfin.t2_separation
  have : Finite (exceptional S) := hfin.to_subtype
  let en := Finite.equivFin (exceptional S)
  choose p q φ c hφ hc hcφ hcr hcV hc0 using fun i => exists_tube_chart_of_mem_baseInterior S
    (exceptional_subset_baseInterior S (en.symm i).2)
    ((hN (en.symm i : Quotient S.fibres)).2.inter
      (hfin.subset (sdiff_subset :
        exceptional S \ {(en.symm i : Quotient S.fibres)} ⊆ _)).isClosed.isOpen_compl)
    ⟨(hN _).1, fun h => h.2 rfl⟩
  refine exists_homotopic_mem_of_tubes (φ := φ) (U := S.fibreMk ⁻¹' (exceptional S)ᶜ)
    (fun i => (hφ i).isOpenEmbedding) (fun i k hik => ?_)
    (hfin.isClosed.isOpen_compl.preimage S.continuous_fibreMk) (fun i a => ?_) (fun x hx => ?_)
    ha hb γ
  · show Disjoint _ _
    rw [← hcr, ← hcr]
    exact Disjoint.preimage _ (Disjoint.mono ((hcV i).trans inter_subset_left)
      ((hcV k).trans inter_subset_left) (hNd (en.symm i).2 (en.symm k).2
        (Subtype.val_injective.ne (en.symm.injective.ne hik))))
  · rw [mem_preimage, mem_compl_iff, ← hcφ, ne_eq,
      ← tubeProj_eq_zero_iff (p := p i) (hφ i).ne_zero, not_iff_not]
    constructor
    · intro he
      by_contra h0
      refine (hcV i (mem_range_self (tubeProj (p i) (q i) a))).2 ?_
      refine ⟨he, fun h1 => h0 ((hc i).injective ?_)⟩
      rw [hc0]
      exact h1
    · intro h0
      rw [h0, hc0]
      exact (en.symm i).2
  · obtain ⟨i, hi⟩ := en.symm.surjective ⟨_, not_not.1 hx⟩
    exact ⟨i, (hcr i).subset ⟨0, (hc0 i).trans (congrArg Subtype.val hi)⟩⟩

/-- A point on the fibre of a boundary point is a boundary point. -/
theorem mem_boundary_of_fibreMk_eq {x y : X} (hx : x ∈ TopManifold.boundary 3 X)
    (h : S.fibreMk y = S.fibreMk x) : y ∈ TopManifold.boundary 3 X :=
  S.mem_boundary_of_rel hx (S.fibreMk_eq_iff.1 h)

/-- A boundary point is off the exceptional fibres. -/
theorem fibreMk_notMem_exceptional {x : X} (hx : x ∈ TopManifold.boundary 3 X) :
    S.fibreMk x ∉ exceptional S :=
  fun h => exceptional_subset_baseInterior S h ⟨x, hx, rfl⟩

variable {x₀ : X}

/-- **The kernel of the projection**: a loop at a boundary point with null-homotopic projection
off the exceptional points is homotopic to one in the boundary. -/
theorem exists_homotopic_mem_boundary (hx₀ : x₀ ∈ TopManifold.boundary 3 X) (γ : Path x₀ x₀)
    (hγ : ∀ t, S.fibreMk (γ t) ∈ (exceptional S)ᶜ)
    (hnull : ((γ.map S.continuous_fibreMk).subtypeMk hγ).Homotopic (Path.refl _)) :
    ∃ η : Path x₀ x₀, (∀ t, η t ∈ TopManifold.boundary 3 X) ∧ γ.Homotopic η := by
  obtain ⟨F⟩ := hnull
  choose c hc using exists_restricted_trivializations (S := S)
  let g : C(I, S.fibreMk ⁻¹' (exceptional S)ᶜ) :=
    ⟨fun z => ⟨γ z, hγ z⟩, γ.continuous.subtype_mk _⟩
  let H : C(I × I, ↥(exceptional S)ᶜ) := F.toContinuousMap.comp ContinuousMap.prodSwap
  obtain ⟨L, hL, hL0⟩ := CobordismLow.exists_homotopyLift c (fun b => ⟨b, hc b⟩) H g
    fun z => Subtype.ext (by
      show S.fibreMk (γ z) = ((F (0, z) : ↥(exceptional S)ᶜ) : Quotient S.fibres)
      rw [F.apply_zero]
      rfl)
  let Lx : C(I × I, X) := ⟨fun w => (L w : X), continuous_subtype_val.comp L.continuous⟩
  have hedge : ∀ w : I × I, w.1 = 0 ∨ w.1 = 1 ∨ w.2 = 1 →
      S.fibreMk (Lx w) = S.fibreMk x₀ := by
    rintro ⟨z, t⟩ h
    show ((exceptional S)ᶜ.restrictPreimage S.fibreMk (L (z, t)) : Quotient S.fibres) = _
    rw [hL]
    show ((F (t, z) : ↥(exceptional S)ᶜ) : Quotient S.fibres) = _
    rcases h with rfl | rfl | rfl
    · rw [F.source]
    · rw [F.target]
    · rw [F.apply_one]
      rfl
  have h00 : x₀ = Lx (0, 0) := ((congrArg Subtype.val (hL0 0)).trans γ.source).symm
  have h10 : x₀ = Lx (1, 0) := ((congrArg Subtype.val (hL0 1)).trans γ.target).symm
  let idP : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  let bottom : Path ((0 : I), (0 : I)) (1, 0) := idP.prod (Path.refl 0)
  let round : Path ((0 : I), (0 : I)) (1, 0) :=
    (((Path.refl 0).prod idP).trans (idP.prod (Path.refl 1))).trans
      ((Path.refl 1).prod idP.symm)
  refine ⟨(round.map Lx.continuous).cast h00 h10, fun t => ?_, ?_⟩
  · refine mem_boundary_of_fibreMk_eq hx₀ (hedge _ ?_)
    have hr : round t ∈ {w : I × I | w.1 = 0 ∨ w.1 = 1 ∨ w.2 = 1} := by
      revert t
      exact Path.trans_mem (Path.trans_mem (fun t => Or.inl rfl) fun t => Or.inr (Or.inr rfl))
        fun t => Or.inr (Or.inl rfl)
    exact hr
  · have := unitInterval.simplyConnectedSpace_prod
    refine Path.Homotopic.of_forall_eq (p' := (bottom.map Lx.continuous))
      (q' := (round.map Lx.continuous)) (fun t => ?_) (fun t => rfl)
      ((SimplyConnectedSpace.paths_homotopic bottom round).map Lx)
    exact (congrArg Subtype.val (hL0 t)).symm

/-- **Loops lift**: a loop of the space of fibres off the exceptional points is homotopic to the
projection of a loop. -/
theorem exists_lift_loop {x₁ : X} (w : Path (S.fibreMk x₁) (S.fibreMk x₁))
    (hw : ∀ t, w t ∉ exceptional S) :
    ∃ l : Path x₁ x₁, (∀ t, S.fibreMk (l t) ∈ range w) ∧
      (l.map S.continuous_fibreMk).Homotopic w := by
  choose c hc using exists_restricted_trivializations (S := S)
  let H : C(PUnit.{1} × I, ↥(exceptional S)ᶜ) :=
    ⟨fun z => ⟨w z.2, hw z.2⟩, (w.continuous.comp continuous_snd).subtype_mk _⟩
  let g : C(PUnit.{1}, S.fibreMk ⁻¹' (exceptional S)ᶜ) :=
    ⟨fun _ => ⟨x₁, fun h => hw 0 (by rwa [w.source])⟩, continuous_const⟩
  obtain ⟨L, hL, hL0⟩ := CobordismLow.exists_homotopyLift c (fun b => ⟨b, hc b⟩) H g
    fun z => Subtype.ext w.source.symm
  have hproj : ∀ t, S.fibreMk (L (PUnit.unit, t) : X) = w t := fun t =>
    congrArg Subtype.val (hL (PUnit.unit, t))
  let up : Path x₁ (L (PUnit.unit, 1) : X) :=
    ⟨⟨fun t => (L (PUnit.unit, t) : X), by fun_prop⟩, congrArg Subtype.val (hL0 _), rfl⟩
  have hfib : IsPathConnected {y | S.fibres.r y x₁} := by
    obtain ⟨e⟩ := S.nonempty_fibre_homeomorph x₁
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    exact isPathConnected_iff_pathConnectedSpace.2
      (e.symm.surjective.pathConnectedSpace e.symm.continuous)
  have hjoin := hfib.joinedIn (L (PUnit.unit, 1) : X)
    (show S.fibres.r _ x₁ from S.fibreMk_eq_iff.1 ((hproj 1).trans w.target)) x₁ (S.fibres.refl _)
  have hback : ∀ t, S.fibreMk (hjoin.somePath t) = S.fibreMk x₁ := fun t =>
    S.fibreMk_eq_iff.2 (hjoin.somePath_mem t)
  refine ⟨up.trans hjoin.somePath, fun t => ?_, ?_⟩
  · have h1 : ∀ t, up t ∈ S.fibreMk ⁻¹' range w := fun t => ⟨t, (hproj t).symm⟩
    have h2 : ∀ t, hjoin.somePath t ∈ S.fibreMk ⁻¹' range w := fun t =>
      ⟨0, w.source.trans (hback t).symm⟩
    exact Path.trans_mem h1 h2 t
  · rw [Path.map_trans]
    refine Path.Homotopic.trans ?_ (Path.Homotopic.trans_refl w)
    refine Path.Homotopic.of_forall_eq (p' := w.trans (Path.refl _))
      (q' := w.trans (Path.refl _)) (fun t => ?_) (fun t => rfl) (.refl _)
    simp only [Path.trans_apply, Path.map_coe, Function.comp_apply, Path.refl_apply]
    split_ifs
    · exact hproj _
    · exact hback _

end SmithConjecture
