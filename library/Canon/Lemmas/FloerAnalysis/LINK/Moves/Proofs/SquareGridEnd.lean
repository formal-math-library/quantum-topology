/-
A placed diagram with axes in grid position and the torus diagram of a grid.
-/
import Canon.Lemmas.FloerAnalysis.LINK.GridColumns
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedBands
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedMoves
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareChart
import Canon.Lemmas.FloerAnalysis.LINK.Moves.SquareDiagram

/-!
# From grid position to the torus diagram

Let a diagram be placed at the low side of a node on whose frontier the torus diagrams are placed,
its pairs at centres of squares and its axes in the rows and columns of these.  Then the grid
circles, read on its surface, are families which bound in the two sides and miss all axes, and
the diagram with them is, renumbered, the torus diagram of a grid with the pairs along columns.
A link placed for that torus diagram is placed for the diagram with the grid circles.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_gridFamilies`: the grid circles.
* `FloerAnalysis.Link.LinkPointed.isPlacedFor_of_gridColumns`: links placed for the torus diagram.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

open HeegaardFloer (AngleTorus)
open FloerAnalysis.Grid (horizontal vertical squareCentre torusDiagram)

/-- A pointed family is pulled back by a diffeomorphism which matches the basepoints. -/
theorem INV.isPointedFamily_symm_comp {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [TopologicalSpace S'] [ChartedSpace ℂ S']
    [IsManifold 𝓘(ℝ, ℂ) ∞ S'] {k k' d : ℕ} (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') {v : Fin k' → S'}
    {γ : Fin d → Circle → S'} (h : INV.IsPointedFamily v γ) {w : Fin k → S}
    (σ : Fin k ≃ Fin k') (hw : ∀ i, φ (w i) = v (σ i)) :
    INV.IsPointedFamily w fun i => φ.symm ∘ γ i := by
  have hU : (⋃ i, range (φ.symm ∘ γ i)) = φ ⁻¹' ⋃ i, range (γ i) := by
    ext x
    simp only [mem_iUnion, mem_range, comp_apply, mem_preimage]
    exact exists_congr fun i => exists_congr fun u =>
      ⟨fun hx => by rw [← hx, φ.apply_symm_apply], fun hx => by rw [hx, φ.symm_apply_apply]⟩
  refine ⟨fun i => (h.isSmoothEmbedding i).diffeomorph_comp φ.symm, fun i j hij => ?_,
    fun m hm => ?_, fun p hp => ?_⟩
  · simp only [range_comp]
    exact disjoint_image_of_injective φ.symm.injective (h.disjoint hij)
  · rw [hU, mem_preimage, hw] at hm
    exact h.notMem _ hm
  · rw [hU] at hp ⊢
    set f := φ.toHomeomorph
    have himg : connectedComponentIn (φ ⁻¹' ⋃ i, range (γ i))ᶜ p =
        φ ⁻¹' connectedComponentIn (⋃ i, range (γ i))ᶜ (φ p) := by
      show connectedComponentIn (f ⁻¹' ⋃ i, range (γ i))ᶜ p =
        f ⁻¹' connectedComponentIn (⋃ i, range (γ i))ᶜ (f p)
      have hp' : f p ∉ ⋃ i, range (γ i) := hp
      rw [← f.image_symm, f.symm.image_connectedComponentIn (by simpa using hp'),
        f.symm_apply_apply, f.image_symm, preimage_compl]
    simp only [himg, mem_preimage, hw]
    exact σ.existsUnique_congr_right.2 (h.component _ hp)

namespace Link

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {N : SplittingNode M}
  {e : P.D.Surface → M.carrier} {ι₀ : AngleTorus → M.carrier}

/-- A half integer is no natural number. -/
theorem natCast_add_half_ne (a b : ℕ) : (a : ℝ) + 1 / 2 ≠ b := fun h => by
  have h' : ((2 * a + 1 : ℕ) : ℝ) = ((2 * b : ℕ) : ℝ) := by push_cast; linarith
  exact absurd (Nat.cast_injective h') (by omega)

/-- **The grid circles on a diagram in grid position.** -/
theorem LinkPointed.IsPlacedFor.exists_gridFamilies
    (hι : ∀ (n : ℕ) (G : _root_.Grid.Diagram n) (hn : n ≠ 0),
      MOV.IsPlaced (torusDiagram G hn) ∅ N.middle.lowSide ι₀)
    (h : P.IsPlacedFor L comp N.middle.lowSide e) (hg : P.D.genus = 1) (hn : k ≠ 0)
    {π : Equiv.Perm (Fin k)} {ξ η : Fin k → ℂ → P.D.Surface}
    (hξ : IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ)
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η) (hπ : ∀ i, π i ≠ i)
    (χ ρ : Equiv.Perm (Fin k)) (hw : ∀ i, e (P.w i) = ι₀ (squareCentre k (χ i) (ρ i)))
    (hz : ∀ i, e (P.z (π i)) = ι₀ (squareCentre k (χ i) (ρ (π i))))
    (hrow : ∀ i, e '' (ξ i '' axisSeg) ⊆
      ι₀ '' (squareChart '' {z | z ∈ unitSquare ∧ z.im * k = (ρ i : ℕ) + 1 / 2}))
    (hcol : ∀ i, e '' (η i '' axisSeg) ⊆
      ι₀ '' (squareChart '' {z | z ∈ unitSquare ∧ z.re * k = (χ i : ℕ) + 1 / 2})) :
    ∃ (φ : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (a b : Fin P.D.d → Circle → P.D.Surface) (ha : INV.IsPointedFamily P.D.w a)
      (hb : INV.IsPointedFamily P.D.w b) (hx : HeegaardFloer.CurveFamily.Crosses a b),
      IsOrientationPreservingOn φ univ ∧ (∀ x, ι₀ (φ x) = e x) ∧
      (∀ i, P.z i ∉ (⋃ j, range (a j)) ∪ ⋃ j, range (b j)) ∧
      (∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
        range F ⊆ closure N.middle.lowSide ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (a j u)) ∧
      (∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ N.middle.lowSideᶜ ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (b j u)) ∧
      IsAxes P.z P.w ((⋃ j, range (P.D.lower j)) ∪ ⋃ j, range (a j)) ξ ∧
      IsAxes P.w (P.z ∘ π) ((⋃ j, range (P.D.upper j)) ∪ ⋃ j, range (b j)) η ∧
      ((P.withFamilies ha hb hx).renumber χ).D.IsPointedDiffeomorphism
        (gridColumns (squareDiagram χ ρ π hπ) hn).D φ ∧
      ((P.withFamilies ha hb hx).renumber χ).Matches
        (gridColumns (squareDiagram χ ρ π hπ) hn) φ := by
  set G := squareDiagram χ ρ π hπ
  obtain ⟨φ, hφ, hφe⟩ : ∃ φ : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus,
      IsOrientationPreservingOn φ univ ∧ ∀ x, ι₀ (φ x) = e x :=
    MOV.exists_diffeomorph_of_isPlaced N h.toIsPlaced (hι k G.transpose hn)
  have hinj : Injective ι₀ := (hι k G.transpose hn).isEmbedding.injective
  have hd : P.D.d = k := by
    have h1 := P.D.d_add_one
    rw [hg, P.k_eq] at h1
    omega
  -- the basepoints and the further points in the torus
  have hφw : ∀ i, φ (P.w i) = squareCentre k (χ i) (ρ i) := fun i =>
    hinj ((hφe _).trans (hw i))
  have hφz : ∀ i, φ (P.z i) = squareCentre k (χ (π.symm i)) (ρ i) := fun i => hinj <| by
    rw [hφe]
    simpa using hz (π.symm i)
  have hgw : ∀ i, (gridColumns G hn).w (χ i) = squareCentre k (χ i) (ρ i) := fun i => by
    have := (gridColumns_apply G hn (ρ i)).1
    rwa [squareDiagram_O] at this
  have hgz : ∀ i, (gridColumns G hn).z (χ i) = squareCentre k (χ (π.symm i)) (ρ i) := fun i => by
    have := (gridColumns_apply G hn (ρ i)).2
    rwa [squareDiagram_O, squareDiagram_X] at this
  let σ : Fin P.D.k ≃ Fin k := Equiv.ofBijective
    (fun m => Classical.choose (P.range_w.ge (mem_range_self m))) <| by
      have hσ : ∀ m, P.w (Classical.choose (P.range_w.ge (mem_range_self m))) = P.D.w m :=
        fun m => Classical.choose_spec (P.range_w.ge (mem_range_self m))
      refine ⟨fun m m' hm => P.D.w_injective ((hσ m).symm.trans ((congrArg P.w hm).trans (hσ m'))),
        fun i => ?_⟩
      obtain ⟨m, hm⟩ := P.range_w.le (mem_range_self i)
      exact ⟨m, P.w_injective ((hσ m).trans hm)⟩
  have hσ : ∀ m, P.w (σ m) = P.D.w m := fun m =>
    Classical.choose_spec (P.range_w.ge (mem_range_self m))
  have hDw : ∀ m, φ (P.D.w m) = (gridPointed G.transpose hn).D.w ((σ.trans χ) m) := fun m => by
    rw [← hσ m, hφw]
    exact (hgw (σ m)).symm
  set a : Fin P.D.d → Circle → P.D.Surface := fun i => φ.symm ∘ horizontal k (finCongr hd i)
  set b : Fin P.D.d → Circle → P.D.Surface := fun i => φ.symm ∘ vertical k (finCongr hd i)
  have hfam : ∀ {γ : Fin k → Circle → AngleTorus},
      INV.IsPointedFamily (gridPointed G.transpose hn).D.w γ →
      INV.IsPointedFamily P.D.w fun i : Fin P.D.d => φ.symm ∘ γ (finCongr hd i) := fun {γ} hγ => by
    have h' := INV.isPointedFamily_symm_comp φ hγ (σ.trans χ) hDw
    have hr : (⋃ i, range (φ.symm ∘ γ (finCongr hd i))) = ⋃ i, range (φ.symm ∘ γ i) :=
      (finCongr hd).surjective.iUnion_comp fun i => range (φ.symm ∘ γ i)
    exact ⟨fun i => h'.isSmoothEmbedding _,
      fun i j hij => h'.disjoint ((finCongr hd).injective.ne hij),
      fun m => hr ▸ h'.notMem m, fun p hp => by
        rw [hr] at hp ⊢
        exact h'.component p hp⟩
  have ha : INV.IsPointedFamily P.D.w a :=
    hfam (INV.isPointedFamily_lower (torusDiagram G.transpose hn))
  have hb : INV.IsPointedFamily P.D.w b :=
    hfam (INV.isPointedFamily_upper (torusDiagram G.transpose hn))
  have hx : HeegaardFloer.CurveFamily.Crosses a b := fun i j =>
    MOV.crosses_comp φ.symm
      (fun i => ((torusDiagram G.transpose hn).lower_isSmoothEmbedding i).contMDiff)
      (fun i => ((torusDiagram G.transpose hn).upper_isSmoothEmbedding i).contMDiff)
      (torusDiagram G.transpose hn).transverse (finCongr hd i) (finCongr hd j)
  have hmem : ∀ {γ : Fin k → Circle → AngleTorus} {x : P.D.Surface},
      x ∈ (⋃ i : Fin P.D.d, range (φ.symm ∘ γ (finCongr hd i))) ↔ φ x ∈ ⋃ i, range (γ i) := by
    intro γ x
    rw [(finCongr hd).surjective.iUnion_comp fun i => range (φ.symm ∘ γ i)]
    simp only [mem_iUnion, mem_range, comp_apply]
    exact exists_congr fun i => exists_congr fun u =>
      ⟨fun hx => by rw [← hx, φ.apply_symm_apply], fun hx => by rw [hx, φ.symm_apply_apply]⟩
  refine ⟨φ, a, b, ha, hb, hx, hφ, hφe, fun i => ?_, fun j => ?_, fun j => ?_, ?_, ?_, ?_, ?_⟩
  · rintro (hm | hm) <;> rw [hmem, hφz] at hm
    · exact Grid.squareCentre_notMem _ _ (Or.inl hm)
    · exact Grid.squareCentre_notMem _ _ (Or.inr hm)
  · obtain ⟨F, hF, hFu⟩ := (hι k G.transpose hn).lower_null (finCongr hd j)
    refine ⟨F, hF.trans sdiff_subset, fun ζ u hu => (hFu ζ u hu).trans ?_⟩
    rw [← hφe]
    exact congrArg ι₀ (φ.apply_symm_apply _).symm
  · obtain ⟨F, hF, hFu⟩ := (hι k G.transpose hn).upper_null (finCongr hd j)
    refine ⟨F, hF.trans sdiff_subset, fun ζ u hu => (hFu ζ u hu).trans ?_⟩
    rw [← hφe]
    exact congrArg ι₀ (φ.apply_symm_apply _).symm
  · refine { hξ with avoids := fun i => (hξ.avoids i).union_right ?_ }
    refine disjoint_left.2 fun x hx' hm => ?_
    obtain ⟨_, ⟨z, ⟨hzs, hzl⟩, rfl⟩, hzx⟩ := hrow i (mem_image_of_mem e hx')
    rw [hmem, hinj ((hφe x).trans hzx.symm), mem_iUnion] at hm
    obtain ⟨j, hj⟩ := hm
    rw [squareChart_mem_horizontal_iff hzs, hzl] at hj
    exact natCast_add_half_ne _ _ hj
  · refine { hη with avoids := fun i => (hη.avoids i).union_right ?_ }
    refine disjoint_left.2 fun x hx' hm => ?_
    obtain ⟨_, ⟨z, ⟨hzs, hzl⟩, rfl⟩, hzx⟩ := hcol i (mem_image_of_mem e hx')
    rw [hmem, hinj ((hφe x).trans hzx.symm), mem_iUnion] at hm
    obtain ⟨j, hj⟩ := hm
    rw [squareChart_mem_vertical_iff hzs, hzl] at hj
    exact natCast_add_half_ne _ _ hj
  · have hr : ∀ γ : Fin k → Circle → AngleTorus,
        (range fun i : Fin P.D.d => range (φ ∘ φ.symm ∘ γ (finCongr hd i))) =
          range (range ∘ γ) := fun γ => by
      rw [← (finCongr hd).surjective.range_comp (range ∘ γ)]
      exact congrArg range (funext fun i => by simp [comp_def])
    refine ⟨hφ, hr _, hr _, ?_⟩
    show φ '' range P.D.w = range (gridPointed G.transpose hn).D.w
    exact (range_comp φ P.D.w).symm.trans ((congrArg range (funext hDw)).trans
      ((σ.trans χ).surjective.range_comp _))
  · refine χ.surjective.forall.2 fun i => ⟨?_, ?_⟩
    · show φ (P.w (χ.symm (χ i))) = _
      rw [Equiv.symm_apply_apply, hφw, hgw]
    · show φ (P.z (χ.symm (χ i))) = _
      rw [Equiv.symm_apply_apply, hφz, hgz]

/-- **A link placed for the torus diagram is placed for the diagram with the grid circles**, by
the same map of the surface. -/
theorem LinkPointed.isPlacedFor_of_gridColumns {G : _root_.Grid.Diagram k} {hn : k ≠ 0}
    {U : Set M.carrier} {L' : Knot.Link (𝓡 3) M.carrier r} {σ : Equiv.Perm (Fin k)}
    {comp' : Fin k → Fin r} {φ : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
    (hφ : (P.renumber σ).D.IsPointedDiffeomorphism (gridColumns G hn).D φ)
    (hm : (P.renumber σ).Matches (gridColumns G hn) φ) (hφe : ∀ x, ι₀ (φ x) = e x)
    (h : (gridColumns G hn).IsPlacedFor L' comp' U ι₀) :
    P.IsPlacedFor L' (comp' ∘ σ) U e := by
  refine LinkPointed.IsPlacedFor.of_renumber ?_
  have hm' : (gridColumns G hn).Matches (P.renumber σ) φ.symm := fun i =>
    ⟨by rw [← (hm i).1]; exact φ.symm_apply_apply _,
      by rw [← (hm i).2]; exact φ.symm_apply_apply _⟩
  have hsymm : IsOrientationPreservingOn φ.symm univ := fun y _ =>
    BP.det_mfderiv_symm_pos φ (fun x => hφ.1 x (mem_univ x)) y
  have himg : ∀ {p q : ℕ} {c : Fin p → Circle → P.D.Surface} {d : Fin q → Circle → AngleTorus},
      (range fun i => range (φ ∘ c i)) = range (range ∘ d) →
      φ.symm '' (⋃ i, range (d i)) = ⋃ i, range (c i) := fun {p q c d} hr => by
    rw [← BP.image_iUnion_range_eq φ c d hr, image_image]
    simp
  have key := h.change (Q := P.renumber σ) φ.symm hsymm hm' (fun i => ?_) (fun i => ?_)
    (fun c θ θ' hs => ?_) fun c θ θ' hs => ?_
  · convert key using 1
    funext x
    exact (hφe x).symm
  · obtain ⟨j, hj⟩ := (hφ.2.1.le ⟨i, rfl⟩ : range (φ ∘ (P.renumber σ).D.lower i) ∈
      range (range ∘ (gridColumns G hn).D.lower))
    exact MOV.exists_disc_of_range_eq (f := ι₀ ∘ (gridColumns G hn).D.lower j)
      (g := ι₀ ∘ φ.symm.symm ∘ (P.renumber σ).D.lower i)
      (h.isEmbedding.comp ((gridColumns G hn).D.lower_isSmoothEmbedding j).isEmbedding)
      (h.isEmbedding.continuous.comp
        (φ.continuous.comp ((P.renumber σ).D.lower_isSmoothEmbedding i).isEmbedding.continuous))
      (by rintro _ ⟨u, rfl⟩; obtain ⟨v, hv⟩ := hj.ge ⟨u, rfl⟩; exact ⟨v, congrArg ι₀ hv⟩)
      (h.lower_null j)
  · obtain ⟨j, hj⟩ := (hφ.2.2.1.le ⟨i, rfl⟩ : range (φ ∘ (P.renumber σ).D.upper i) ∈
      range (range ∘ (gridColumns G hn).D.upper))
    exact MOV.exists_disc_of_range_eq (f := ι₀ ∘ (gridColumns G hn).D.upper j)
      (g := ι₀ ∘ φ.symm.symm ∘ (P.renumber σ).D.upper i)
      (h.isEmbedding.comp ((gridColumns G hn).D.upper_isSmoothEmbedding j).isEmbedding)
      (h.isEmbedding.continuous.comp
        (φ.continuous.comp ((P.renumber σ).D.upper_isSmoothEmbedding i).isEmbedding.continuous))
      (by rintro _ ⟨u, rfl⟩; obtain ⟨v, hv⟩ := hj.ge ⟨u, rfl⟩; exact ⟨v, congrArg ι₀ hv⟩)
      (h.upper_null j)
  · have := hs.transfer φ.symm.toHomeomorph (e' := ι₀ ∘ φ.symm.symm) fun x =>
      congrArg ι₀ (φ.apply_symm_apply x)
    rwa [← himg hφ.2.1]
  · have := hs.transfer φ.symm.toHomeomorph (e' := ι₀ ∘ φ.symm.symm) fun x =>
      congrArg ι₀ (φ.apply_symm_apply x)
    rwa [← himg hφ.2.2.1]

end Link

end FloerAnalysis

end
