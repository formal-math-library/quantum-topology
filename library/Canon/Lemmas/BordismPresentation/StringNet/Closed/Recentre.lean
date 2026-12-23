import Canon.Lemmas.BordismPresentation.StringNet.Closed.Bend
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Crossing
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Exit
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.SmallMove

/-!
# The bend of a strand and the centre of a disc are moved

In a disc a strand with one bend on the middle line is bent elsewhere on this line, and where the
line is free from a point to the centre, the point is carried to the centre, by automorphisms of
the surface.

## Main results

* `BordismPresentation.StringNets.IsStrand.exists_bend`: the bend is moved.
* `BordismPresentation.StringNets.exists_recentre`: a point of the middle line goes to the centre.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- A strand seen through a map that fixes the graph is a strand. -/
theorem IsStrand.comp_left {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {p m q : ℂ} {X : C}
    {φ : S → S} (hφ : Function.Injective φ) (hfix : ∀ x ∈ G.support, φ x = x)
    (H : IsStrand G h Q p m q X) : IsStrand G (φ ∘ h) Q p m q X := by
  obtain ⟨e, ψ, χ, hX, h0, h1, h2, h3, h4, h5, h6, hon⟩ := H.exists_edge
  have hkeep : ∀ {T : Set ℂ}, ∀ x ∈ G.support, x ∈ (φ ∘ h) '' T → x ∈ h '' T := by
    rintro T x hx ⟨z, hz, rfl⟩
    exact ⟨z, hz, (hφ (hfix _ hx)).symm⟩
  refine ⟨H.mem_interior, H.start_mem, H.stop_mem,
    ⟨e, ψ, χ, hX, h0, h1, h2, h3, h4, h5, h6, fun t ht => ⟨?_, ?_⟩⟩, fun x hx => ?_, ?_⟩
  · exact (hfix _ (edge_mem_support G e (h3 ht))).symm.trans (congrArg φ (hon t ht).1)
  · exact (hfix _ (edge_mem_support G e (h6 ht))).symm.trans (congrArg φ (hon t ht).2)
  · obtain ⟨z, hz, rfl⟩ := H.support_subset ⟨hx.1, hkeep x hx.1 hx.2⟩
    exact ⟨z, hz, hfix _ hx.1⟩
  · exact disjoint_left.2 fun x hx hxQ =>
      disjoint_left.1 H.disjoint_vertex hx (hkeep x (.inl hx) hxQ)

/-- A point of a horizontal line between two others of it is on their segment. -/
theorem mem_segment_of_im_eq {a b y : ℂ} (hb : b.im = a.im) (hy : y.im = a.im)
    (hya : a.re ≤ y.re) (hyb : y.re ≤ b.re) : y ∈ segment ℝ a b := by
  have hIcc : y.re ∈ segment ℝ a.re b.re := by
    rw [segment_eq_Icc (hya.trans hyb)]
    exact ⟨hya, hyb⟩
  obtain ⟨u, v, hu, hv, huv, e⟩ := hIcc
  refine ⟨u, v, hu, hv, huv, Complex.ext ?_ ?_⟩
  · simpa using e
  · simp only [Complex.add_im, Complex.smul_im, hb, hy, smul_eq_mul]
    rw [← add_mul, huv, one_mul]

/-- A bent strand between the middles of bottom and top meets the middle line in its bend only. -/
theorem eq_of_mem_bend {p m q w : ℂ} (hp : p ∈ ({⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩} : Set ℂ))
    (hq : q ∈ ({⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩} : Set ℂ)) (hm : m.im = 1 / 2)
    (hw : w ∈ segment ℝ p m ∪ segment ℝ m q) (hwi : w.im = 1 / 2) : w = m := by
  have key : ∀ e ∈ ({⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩} : Set ℂ), w ∈ segment ℝ m e → w = m := by
    intro e he hwe
    obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hwe
    obtain rfl : t = 0 := by
      simp [hm] at hwi
      rcases he with rfl | rfl <;> simp at hwi <;> linarith
    simp
  rcases hw with hw | hw
  exacts [key p hp (segment_symm ℝ p m ▸ hw), key q hq hw]

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {g : ℂ → S}

/-- **A bent strand is bent elsewhere**: a surface automorphism supported in the open square
moves the bend on the middle line and keeps the strand straight on both sides of it. -/
theorem IsStrand.exists_bend {U : Set S} (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ univ g)
    {e₁ e₂ n n' : ℂ} {X : C} (he₁ : e₁ ∈ ({⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩} : Set ℂ))
    (he₂ : e₂ ∈ ({⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩} : Set ℂ)) (hn : n.re ∈ Icc (1 / 8 : ℝ) (7 / 8))
    (hni : n.im = 1 / 2) (hn' : n'.re ∈ Icc (1 / 8 : ℝ) (7 / 8)) (hni' : n'.im = 1 / 2)
    (H : IsStrand G.toGraphData g unitSquare e₁ n e₂ X) :
    ∃ φ : S ≃ₜ S, IsSurfaceAut σ φ ∧ (∀ x ∉ g '' openUnitSquare, φ x = x) ∧
      G.AgreeOutside (StringNets.mapData φ G.toGraphData) (g '' unitSquare) ∧
      IsStrand (StringNets.mapData φ G.toGraphData) g unitSquare e₁ n' e₂ X := by
  obtain ⟨E, hE, hEn, hEl⟩ := exists_isPlaneAut_bend hn hni hn' hni'
  obtain ⟨φ, hφ, hin, hout⟩ := exists_discMove hd hE.isSquareMove hE.symm.isSquareMove
  have hfix : ∀ x ∉ g '' unitSquare, φ x = x := fun x hx =>
    hout x fun hm => hx (image_mono openUnitSquare_subset hm)
  refine ⟨φ, hφ, hout, agreeOutside_mapData G (isCompact_unitSquare.image_of_continuousOn
    (continuousOn_disc hd)).isClosed hfix (mem_iff_of_fix φ.injective hfix Subset.rfl), ?_⟩
  have hES : E '' unitSquare = unitSquare := by
    refine (mapsTo_iff_image_subset.1 hE.mapsTo_unitSquare).antisymm fun y hy => ?_
    exact ⟨E.symm y, hE.symm.mapsTo_unitSquare hy, E.apply_symm_apply y⟩
  have hint : n' ∈ interior unitSquare := by
    rw [interior_unitSquare]
    exact ⟨⟨by linarith [hn'.1], by linarith [hn'.2]⟩, by rw [hni']; norm_num,
      by rw [hni']; norm_num⟩
  have key := H.mapData φ.injective hES hin isPiece_unitSquare.convex
    isCompact_unitSquare.isClosed (hEn.symm ▸ hint)
    (fun t ht => by rw [hEn]; exact hEl _ he₁ t ht)
    (fun t ht => by
      have := hEl _ he₂ (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
      rw [sub_sub_cancel] at this
      rw [hEn, add_comm, this, add_comm])
  exact hEn ▸ key

/-- **The centre moved to a point of the middle line**: where the segment from the point to the
centre is off the graph, a surface automorphism that fixes the graph carries the point to the
centre and keeps the height. -/
theorem exists_recentre {U : Set S} (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ univ g)
    {M : ℂ} (hM : M ∈ openUnitSquare) (hMi : M.im = 1 / 2)
    (hfree : ∀ y ∈ segment ℝ M squareCentre, g y ∉ G.support) :
    ∃ (F : ℂ ≃ₜ ℂ) (ψ : S ≃ₜ S), IsPlaneAut F ∧ IsSurfaceAut σ ψ ∧ F M = squareCentre ∧
      (∀ y, (F y).im = y.im) ∧ (∀ y ∈ unitSquare, ψ (g y) = g (F y)) ∧
      (∀ x ∈ G.support, ψ x = x) ∧ ∀ y ∈ unitSquare, g y ∈ G.support → F y = y := by
  have hO : IsOpen (openUnitSquare ∩ (unitSquare ∩ g ⁻¹' G.support)ᶜ) :=
    isOpen_openUnitSquare.inter ((continuousOn_disc hd).preimage_isClosed_of_isClosed
      isCompact_unitSquare.isClosed (isClosed_support G)).isOpen_compl
  have hseg : segment ℝ M squareCentre ⊆ openUnitSquare ∩ (unitSquare ∩ g ⁻¹' G.support)ᶜ :=
    fun y hy => ⟨(interior_unitSquare ▸ isPiece_unitSquare.convex.interior).segment_subset hM
      (interior_unitSquare ▸ squareCentre_mem_interior) hy, fun h => hfree y hy h.2⟩
  obtain ⟨F, hF, hFM, hFfix, hFim⟩ := exists_isPlaneAut_segment hO inter_subset_left hseg
  obtain ⟨ψ, hψ, hψin, hψout⟩ := exists_discMove hd hF.isSquareMove hF.symm.isSquareMove
  have hfix : ∀ y ∈ unitSquare, g y ∈ G.support → F y = y := fun y hy hyG =>
    hFfix y fun h => h.2 ⟨hy, hyG⟩
  refine ⟨F, ψ, hF, hψ, hFM, hFim hMi, hψin, fun x hx => ?_, hfix⟩
  by_cases hxo : x ∈ g '' openUnitSquare
  · obtain ⟨y, hy, rfl⟩ := hxo
    rw [hψin y (openUnitSquare_subset hy), hfix y (openUnitSquare_subset hy) hx]
  · exact hψout x hxo

end BordismPresentation.StringNets
