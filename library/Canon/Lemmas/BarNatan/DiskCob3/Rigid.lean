/-
Isotopies of smoothings without circles are unique.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Basic
import Canon.Lemmas.BarNatan.DiskCob3.ChordIsotopy
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap

/-!
# Traces of smoothings without circles

Homeomorphisms of the disc that carry a smoothing without circles to the same smoothing have the
same trace.

## Main definitions

* `BarNatan.DiskCob3.Smoothing.IsCircleFree S`: the smoothing `S` consists of arcs across the disc.

## Main results

* `BarNatan.DiskCob3.Smoothing.IsCircleFree.trace_hom_eq`
-/

open Set Metric CategoryTheory

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {S T : DiskCob3 B} {g g' : ℂ ≃ₜ ℂ}

/-- The smoothing `S` has no circles: it consists of disjoint arcs across the disc. -/
def Smoothing.IsCircleFree (S : Smoothing B) : Prop :=
  ∃ 𝒜 : Set (Set ℂ), 𝒜.Finite ∧ 𝒜.PairwiseDisjoint id ∧ S.curve = ⋃₀ 𝒜 ∧
    ∀ A ∈ 𝒜, ∃ p q, Jordan.IsArc A p q ∧ ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ A ⊆ ball 0 1 ∪ {p, q}

/-- A part of a smoothing without circles that is separated from the rest meets the unit circle. -/
theorem Smoothing.IsCircleFree.disjoint_of_subset_union (hS : S.IsCircleFree) {K K' : Set ℂ}
    (hK : IsClosed K) (hK' : IsClosed K') (hd : Disjoint K K') (h : S.curve ⊆ K ∪ K')
    (hKb : K ⊆ ball 0 1) : Disjoint S.curve K := by
  obtain ⟨𝒜, -, -, hc, hA⟩ := hS
  refine disjoint_left.2 fun z hz hzK => ?_
  rw [hc] at hz
  obtain ⟨A, hA', hzA⟩ := hz
  obtain ⟨p, q, hL, hp, -, -⟩ := hA A hA'
  have hT : A ⊆ K ∪ K' := ((subset_sUnion_of_mem hA').trans hc.ge).trans h
  have hp' : p ∈ K' := (hT hL.left_mem).resolve_left fun h1 => by
    have := mem_ball_zero_iff.1 (hKb h1)
    linarith
  obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 hL.isPreconnected _ _ hK hK' hT
    ⟨z, hzA, hzK⟩ ⟨p, hL.left_mem, hp'⟩
  exact disjoint_left.1 hd hw hw'

/-- A homeomorphism that is the end of an isotopy of the disc which keeps the smoothing has a
trivial trace. -/
theorem traceIso_hom_eq_id_of_slides (H : Slides (ball 0 1) S.curve g) (h : Carries g S S) :
    (traceIso h).hom = 𝟙 S := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := H
  have hG := isTrack_track IsInner.refl h.isInner
  have h6 : G '' EmbeddedCob3.curtain S.curve = EmbeddedCob3.curtain S.curve := by
    ext p
    obtain ⟨p, rfl⟩ := G.surjective p
    rw [G.injective.mem_set_image]
    exact and_congr (h5 p).symm (by rw [h1])
  rw [traceIso_hom, id_eq_homMk, hG.move_homMk, homMk_eq_homMk]
  conv_rhs => rw [← h6]
  refine isotopic_image hG.mem_openCylinder_iff (fun p hp => ?_) _
  rw [hG.apply_of_notMem hp]
  refine Prod.ext ?_ (h1 p).symm
  obtain ⟨z, t⟩ := p
  rw [mem_openCylinder] at hp
  split_ifs with h7 h8
  · exact (h3 z t h7).symm
  · exact (h2 z t h8).symm
  · exact (h4 z t fun hz => hp ⟨mem_ball_zero_iff.1 hz, not_le.1 h7, not_le.1 h8⟩).symm

/-- A homeomorphism that carries a smoothing without circles to itself has a trivial trace. -/
theorem Smoothing.IsCircleFree.trace_self_hom (hS : S.IsCircleFree) (h : Carries g S S) :
    (traceIso h).hom = 𝟙 S := by
  obtain ⟨𝒜, hfin, hdisj, hcurve, hA⟩ := hS
  have : Finite 𝒜 := hfin.to_subtype
  choose p q hL hp hq hin using fun A : 𝒜 => hA A.1 A.2
  have key := Slides.of_arcs (L := fun A : 𝒜 => A.1) hL hp hq hin
    (fun A A' hAA' => hdisj A.2 A'.2 fun h => hAA' (Subtype.ext h)) (h := g)
    (fun z hz => by
      obtain ⟨r, hr, hg⟩ := h.isInner
      exact hg z (hr.trans_le hz))
    (by rw [← sUnion_eq_iUnion, ← hcurve, h.image_eq])
  rw [← sUnion_eq_iUnion, ← hcurve] at key
  exact traceIso_hom_eq_id_of_slides key h

/-- Homeomorphisms that carry a smoothing without circles to the same smoothing have the same
trace. -/
theorem Smoothing.IsCircleFree.trace_hom_eq (hS : S.IsCircleFree) (h : Carries g S T)
    (h' : Carries g' S T) : (traceIso h).hom = (traceIso h').hom := by
  have h1 := hS.trace_self_hom (h.trans h'.symm)
  rw [← traceIso_hom_comp_traceIso_hom h h'.symm] at h1
  have h2 : (traceIso h'.symm).hom ≫ (traceIso h').hom = 𝟙 T := by
    have h3 : ∀ {f : ℂ ≃ₜ ℂ} (hf : Carries f T T), f = Homeomorph.refl ℂ →
        (traceIso hf).hom = 𝟙 T := by
      rintro _ hf rfl
      rw [traceIso_hom, move_refl]
    rw [traceIso_hom_comp_traceIso_hom, h3 _ g'.symm_trans_self]
  rw [← Category.comp_id (traceIso h).hom, ← h2, ← Category.assoc, h1, Category.id_comp]

/-- A picture without holes whose record has no closed arcs is a smoothing without circles. -/
theorem isCircleFree_of_isRecord {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] {ks : ι → ℕ}
    {k : ℕ} {P : ArcPicture ι ks k} {c : PlanarArcCode ι ks k} (h : P.IsRecord c)
    (hc : c.toArcDiagram.loops = 0) (hS : S.curve = ⋃₀ P.arcs) : S.IsCircleFree := by
  obtain ⟨L, R, h⟩ := h
  refine ⟨P.arcs, P.finite_arcs, P.disjoint_arcs, hS, fun A hA => ?_⟩
  have hn : ∀ x, ‖P.point (ArcDiagram.circle x) (P.angle x)‖ = 1 := by
    rintro (x | ⟨i, -⟩)
    · change ‖0 + ((1 : ℝ) : ℂ) * (P.start none * Circle.exp _ : Circle)‖ = 1
      rw [zero_add, Complex.ofReal_one, one_mul]
      exact Circle.norm_coe _
    · exact (IsEmpty.false i).elim
  rcases P.closed_or_ends A hA with h' | ⟨x, y, hxy, hin⟩
  · obtain ⟨l, -, -⟩ := h.closed_arcs.surjOn ⟨hA, h'.1⟩
    exact (Fin.cast hc l).elim0
  · refine ⟨_, _, hxy, hn x, hn y, fun z hz => ?_⟩
    by_cases hz' : z ∈ ({P.point (ArcDiagram.circle x) (P.angle x),
        P.point (ArcDiagram.circle y) (P.angle y)} : Set ℂ)
    · exact Or.inr hz'
    · exact Or.inl (hin ⟨hz, hz'⟩).1

end BarNatan.DiskCob3
