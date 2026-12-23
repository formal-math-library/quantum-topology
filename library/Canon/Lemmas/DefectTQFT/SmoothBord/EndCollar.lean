/-
Collars of the ends of triangulated bordisms.
-/
import Canon.Lemmas.DefectTQFT.Bord.InteriorPiece
import Canon.Lemmas.DefectTQFT.SmoothBord.Gluing
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPartTransport
import Canon.Lemmas.DefectTQFT.SmoothBord.Operations
import Canon.Lemmas.DefectTQFT.SmoothBord.TopOriented

/-!
# Collars of the ends

Along its ends a bordism of complexes with a cylinder glued at each end is the product of the
manifolds that the ends triangulate with half lines.

## Main definition

* `DefectTQFT.Prebordism.HasCollars`

## Main results

* `DefectTQFT.Prebordism.IsTriangulation.isOpenPart_in`,
  `DefectTQFT.Prebordism.IsTriangulation.isOpenPart_out`: the collars of a triangulated bordism.
* `DefectTQFT.Prebordism.exists_isOpenPart_comp_left`,
  `DefectTQFT.Prebordism.exists_isOpenPart_comp_right`: open parts of composites.
* `DefectTQFT.Prebordism.exists_hasCollars_collared`: a bordism with a cylinder at each end has
  collars.
-/

open Set Filter Topology SignedModel OrientedStratified

noncomputable section

universe u v w

namespace DefectTQFT

open StratifiedComplex

/-- The coordinates of the images of points vanish at the other vertices. -/
theorem exists_eq_of_markPoint_ne_zero {r : ℕ → ℕ} {s : Finset ℕ} {w : ℕ → ℝ} {p : ℕ}
    (h : markPoint r s w p ≠ 0) : ∃ v, r v = p :=
  let ⟨v, hv, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  ⟨v, (Finset.mem_filter.1 hv).2⟩

namespace Prebordism

section Comp

variable {n : ℕ} {D : DefectData.{v} n} {M N P : DefectObj D} {W : Prebordism M N}
  {V : Prebordism N P} {C : ∀ j, Set (Fin j → ℝ)} {E : Type w} [TopologicalSpace E]
  {S : Stratification C n E} {l : E → Σ i, D.Label i}

/-- An open part of the first of two bordisms off the common end is one of the composite. -/
theorem exists_isOpenPart_comp_left (hW : W.HasEnds) (hV : V.HasEnds) {f : E → W.complex.Space}
    (h : W.complex.IsOpenPart S l f)
    (hf : ∀ x, ∀ t ∈ N.complex.faces, W.complex.support (f x).1 ≠ t.image W.outMap) :
    ∃ g : E → (W.comp V).complex.Space, (W.comp V).complex.IsOpenPart S l g ∧
      ∀ x, (g x).1 = markPoint (3 * ·) W.complex.vertexFinset (f x).1 := by
  obtain ⟨s₁, s₂, s₃⟩ := subs_comp hW hV
  refine h.exists_map rfl (injOn_three _) s₁ (s₂.union s₃) ?_ fun x hx => ?_
  · rw [comp_complex, faces_union, faces_union, faces_union, Set.union_assoc]
  · have h3 : (W.complex.support (f x).1).image (3 * ·) ∈ (W.complex.map (3 * ·)).faces :=
      (mem_faces_map (injOn_three _)).2 ⟨_, (f x).2.2.2.1, rfl⟩
    rw [faces_union] at hx
    rcases hx with hx | hx
    · obtain ⟨t, ht, hts, -⟩ := (meet_left hW hV).exists_image _ h3 hx
      refine hf x t ht (Finset.image_injective (f := (3 * ·)) (fun a b h => ?_) ?_)
      · simpa using h
      · rw [← hts, Finset.image_image]
        rfl
    · exact not_mem_faces_of_disjoint (disjoint_map_three _ _) h3 hx

/-- An open part of the second of two bordisms off the common end is one of the composite. -/
theorem exists_isOpenPart_comp_right (hW : W.HasEnds) (hV : V.HasEnds) {f : E → V.complex.Space}
    (h : V.complex.IsOpenPart S l f)
    (hf : ∀ x, ∀ t ∈ N.complex.faces, V.complex.support (f x).1 ≠ t.image V.inMap) :
    ∃ g : E → (W.comp V).complex.Space, (W.comp V).complex.IsOpenPart S l g ∧
      ∀ x, (g x).1 = markPoint (3 * · + 2) V.complex.vertexFinset (f x).1 := by
  refine h.exists_map rfl (injOn_three_add_two _) (subs_comp hW hV).2.2 (Sub.union_left _ _) ?_
    fun x hx => ?_
  · rw [comp_complex, faces_union, Set.union_comm]
  · obtain ⟨t, ht, hts, -⟩ := (meet_right hW hV).exists_image _ hx
      ((mem_faces_map (injOn_three_add_two _)).2 ⟨_, (f x).2.2.2.1, rfl⟩)
    refine hf x t ht (Finset.image_injective (f := (3 * · + 2)) (fun a b h => ?_) ?_)
    · simpa using h
    · rw [← hts, Finset.image_image]
      rfl

end Comp

variable {n : ℕ} {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
  {M N : DefectObj D} {X Y : DecoratedClosed F} {W : Prebordism M N}
  {a : M.complex.Space ≃ₜ X.carrier} {b : N.complex.Space ≃ₜ Y.carrier}

namespace IsTriangulation

variable {B : DecoratedBord X Y} {φ : W.complex.Space ≃ₜ B.carrier}

/-- The complex of a triangulated bordism is the bordism as an open part. -/
theorem isOpenPart (h : W.IsTriangulation B.toLabelledBord a b φ) :
    W.complex.IsOpenPart B.strat B.label φ.symm :=
  h.toIsLabelledTriangulation.isOpenPart rfl B.isTopOriented fun x => ⟨_, rfl, B.mem_stratum x⟩

/-- The incoming collar of a triangulated bordism is an open part. -/
theorem isOpenPart_in (h : W.IsTriangulation B.toLabelledBord a b φ) :
    W.complex.IsOpenPart X.strat.prodHalf (fun p => X.label p.1) (φ.symm ∘ B.inCollar.toFun) :=
  funext B.label_in ▸ h.isOpenPart.comp B.inCollar.injective B.inCollar.isOrientedIsoAt

/-- The outgoing collar of a triangulated bordism is an open part. -/
theorem isOpenPart_out (h : W.IsTriangulation B.toLabelledBord a b φ) :
    W.complex.IsOpenPart Y.strat.prodHalf.rev (fun p => Y.label p.1)
      (φ.symm ∘ B.outCollar.toFun) :=
  funext B.label_out ▸ h.isOpenPart.comp B.outCollar.injective B.outCollar.isOrientedIsoAt

/-- The incoming collar misses the outgoing end. -/
theorem support_in_ne (h : W.IsTriangulation B.toLabelledBord a b φ) (hW : W.HasEnds) (p)
    (t) (ht : t ∈ N.complex.faces) :
    W.complex.support (φ.symm (B.inCollar.toFun p)).1 ≠ t.image W.outMap := fun hp => by
  obtain ⟨y, hy⟩ := exists_eq_markPoint ht
    (hW.injOn_out.mono fun _ hv => mem_vertices_of_mem ht hv) hp
  exact disjoint_left.1 B.disjoint_range ⟨p, rfl⟩ ⟨(b y, halfLineZero),
    φ.symm.injective (Subtype.ext ((h.symm_out y).trans hy.symm))⟩

/-- The outgoing collar misses the incoming end. -/
theorem support_out_ne (h : W.IsTriangulation B.toLabelledBord a b φ) (hW : W.HasEnds) (p)
    (t) (ht : t ∈ M.complex.faces) :
    W.complex.support (φ.symm (B.outCollar.toFun p)).1 ≠ t.image W.inMap := fun hp => by
  obtain ⟨y, hy⟩ := exists_eq_markPoint ht
    (hW.injOn_in.mono fun _ hv => mem_vertices_of_mem ht hv) hp
  exact disjoint_left.1 B.disjoint_range ⟨(a y, halfLineZero),
    φ.symm.injective (Subtype.ext ((h.symm_in y).trans hy.symm))⟩ ⟨p, rfl⟩

end IsTriangulation

/-- The maps `f` and `g` are disjoint open collars of the two ends of `W`: they identify the
products of the closed manifolds with the half line, with their labels and smooth strata, with open
parts of `W`, and start with the triangulations `a` and `b` of the ends. -/
structure HasCollars (W : Prebordism M N) (a : M.complex.Space ≃ₜ X.carrier)
    (b : N.complex.Space ≃ₜ Y.carrier) (f : X.carrier × (Ici 0 : Set ℝ) → W.complex.Space)
    (g : Y.carrier × (Ici 0 : Set ℝ) → W.complex.Space) : Prop where
  isOpenPart_in : W.complex.IsOpenPart X.strat.prodHalf (fun p => X.label p.1) f
  isOpenPart_out : W.complex.IsOpenPart Y.strat.prodHalf.rev (fun p => Y.label p.1) g
  ne (p q) : f p ≠ g q
  apply_in (x) : (f (a x, halfLineZero)).1 = markPoint W.inMap M.complex.vertexFinset x.1
  apply_out (x) : (g (b x, halfLineZero)).1 = markPoint W.outMap N.complex.vertexFinset x.1

/-- The bordism with a cylinder at each end has collars. -/
theorem exists_hasCollars_collared (hW : W.HasEnds)
    (ha : IsLabelledTriangulation M.complex X.strat X.label a)
    (hb : IsLabelledTriangulation N.complex Y.strat Y.label b) :
    ∃ f g, W.collared.HasCollars a b f g := by
  obtain ⟨φ, hφ⟩ := exists_isTriangulation_cylinder ha
  obtain ⟨ψ, hψ⟩ := exists_isTriangulation_cylinder hb
  have hM := hasEnds_cylinder M
  have hN := hasEnds_cylinder N
  replace hφ : (cylinder M).IsTriangulation (DecoratedBord.cylinder X).toLabelledBord a a φ := hφ
  replace hψ : (cylinder N).IsTriangulation (DecoratedBord.cylinder Y).toLabelledBord b b ψ := hψ
  obtain ⟨f₁, hf₁, hf₁'⟩ := exists_isOpenPart_comp_left hM hW hφ.isOpenPart_in
    (hφ.support_in_ne hM)
  obtain ⟨f, hf, hf'⟩ := exists_isOpenPart_comp_left (hM.comp hW) hN hf₁ fun p t ht h => by
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces ht
    have h0 := (ne_zero_iff_mem_support (f₁ p) _).2 (h.superset (Finset.mem_image_of_mem _ hv))
    rw [hf₁'] at h0
    obtain ⟨w, hw⟩ := exists_eq_of_markPoint_ne_zero h0
    change 3 * w = 3 * W.outMap v + 2 at hw
    omega
  obtain ⟨g, hg, hg'⟩ := exists_isOpenPart_comp_right (hM.comp hW) hN hψ.isOpenPart_out
    (hψ.support_out_ne hN)
  refine ⟨f, g, hf, hg, fun p q hpq => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨v, hv⟩ := nonempty_of_mem_faces (f p).2.2.2.1
    have h1 := (ne_zero_iff_mem_support (f p) v).2 hv
    have h2 := h1
    rw [hf'] at h1
    rw [hpq, hg'] at h2
    obtain ⟨w, hw⟩ := exists_eq_of_markPoint_ne_zero h1
    obtain ⟨w', hw'⟩ := exists_eq_of_markPoint_ne_zero h2
    omega
  · have h1 : (f₁ (a x, halfLineZero)).1 =
        markPoint ((cylinder M).comp W).inMap M.complex.vertexFinset x.1 :=
      (hf₁' _).trans ((congrArg _ (hφ.symm_in x)).trans (markPoint_markPoint fun v hv _ =>
        mem_vertexFinset.2 (inMap_mem_vertices hM (mem_vertexFinset.1 hv))))
    exact (hf' _).trans ((congrArg _ h1).trans (markPoint_markPoint fun v hv _ =>
      mem_vertexFinset.2 (inMap_mem_vertices (hM.comp hW) (mem_vertexFinset.1 hv))))
  · exact (hg' _).trans ((congrArg _ (hψ.symm_out x)).trans (markPoint_markPoint fun v hv _ =>
      mem_vertexFinset.2 (outMap_mem_vertices hN (mem_vertexFinset.1 hv))))

end Prebordism

end DefectTQFT
