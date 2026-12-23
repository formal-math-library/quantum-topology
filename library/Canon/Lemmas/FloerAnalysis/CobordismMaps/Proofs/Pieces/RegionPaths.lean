/-
Paths in a piece on one side of a regular value.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Interior
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.HandleCalculus.Proofs.Ends.RegionLoops
import Canon.Lemmas.Manifold.InteriorPush
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Paths on one side of a regular value

A side of a level of interior points in a compact manifold with boundary is carried into itself by
a push into the interior, so two paths in the side are homotopic there if this holds for paths in
the interior.  For a piece with a height this turns the statements about the paths above and below
a level of a tame Morse function into statements about the parts of a cut: if the indices below
a regular value are at most one, homotopy in the piece implies homotopy in the part above it, and
dually if the indices above are at least three.

## Main results

* `Manifold.homotopic_subtypeMk_of_interior`: reduction of a side to the interior;
* `FloerAnalysis.Piece.IsHeight.homotopic_of_upper`: paths in the part above a value;
* `FloerAnalysis.Piece.IsHeight.homotopic_of_lower`: paths in the part below a value.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Path.Homotopic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If a self-map is homotopic to the identity, paths with homotopic images are homotopic. -/
theorem of_map_homotopy_id {k : C(X, X)} (F : (ContinuousMap.id X).Homotopy k) {x y : X}
    {p q : Path x y} (h : (p.map k.continuous).Homotopic (q.map k.continuous)) :
    p.Homotopic q := by
  have hp := Path.Homotopic.map_trans_evalAt F p
  have hq := Path.Homotopic.map_trans_evalAt F q
  have e : (p.map (map_continuous (ContinuousMap.id X))).trans (F.evalAt y) |>.Homotopic
      ((q.map (map_continuous (ContinuousMap.id X))).trans (F.evalAt y)) :=
    hp.trans (((Path.Homotopic.refl _).hcomp h).trans hq.symm)
  rw [← Quotient.eq, Quotient.mk_trans, Quotient.mk_trans] at e
  have e' := congrArg (fun γ => γ.trans (Quotient.mk (F.evalAt y)).symm) e
  simp only [Quotient.trans_assoc, Quotient.trans_symm, Quotient.trans_refl] at e'
  exact of_forall_eq (fun _ => rfl) (fun _ => rfl) (Quotient.exact e')

/-- Paths are homotopic if their images under an embedding are homotopic in its range. -/
theorem of_map_isEmbedding {j : X → Y} (hj : IsEmbedding j) {A : Set Y} (hr : range j = A)
    {x y : X} {p q : Path x y} (hp : ∀ t, (p.map hj.continuous) t ∈ A)
    (hq : ∀ t, (q.map hj.continuous) t ∈ A)
    (h : ((p.map hj.continuous).subtypeMk hp).Homotopic ((q.map hj.continuous).subtypeMk hq)) :
    p.Homotopic q := by
  subst hr
  let e : range j ≃ₜ X := hj.toHomeomorph.symm
  exact of_forall_eq (p' := ((p.map hj.continuous).subtypeMk hp).map e.continuous)
    (q' := ((q.map hj.continuous).subtypeMk hq).map e.continuous)
    (fun t => (hj.toHomeomorph.symm_apply_apply (p t)).symm)
    (fun t => (hj.toHomeomorph.symm_apply_apply (q t)).symm)
    (h.map ⟨e, e.continuous⟩)

end Path.Homotopic

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] {U : Type*} [TopologicalSpace U] {ι : U → S}

/-- A side `f ⁻¹' T` of a level of interior points: two paths in it which are homotopic in the
manifold are homotopic in it, provided this holds for paths in the interior. -/
theorem homotopic_subtypeMk_of_interior (he : IsEmbedding ι) (hr : range ι = I.interior S)
    {f : S → ℝ} (hf : Continuous f) {v : ℝ} {T : Set ℝ}
    (hlevel : f ⁻¹' {v} ⊆ I.interior S)
    (hside : ∀ w : unitInterval → ℝ, Continuous w → w 0 ∈ T → (∀ t, w t ≠ v) → ∀ t, w t ∈ T)
    (hU : ∀ {x y : U} (p q : Path x y) (hp : ∀ t, p t ∈ (f ∘ ι) ⁻¹' T)
      (hq : ∀ t, q t ∈ (f ∘ ι) ⁻¹' T),
      p.Homotopic q → (p.subtypeMk hp).Homotopic (q.subtypeMk hq))
    {x y : S} {p q : Path x y} (hp : ∀ t, p t ∈ f ⁻¹' T) (hq : ∀ t, q t ∈ f ⁻¹' T)
    (h : p.Homotopic q) : (p.subtypeMk hp).Homotopic (q.subtypeMk hq) := by
  obtain ⟨g, hgc, hg0, hgfix, hgoff, -, hgint⟩ := exists_interiorPush_fixing
    (isClosed_singleton.preimage hf) hlevel (isCompact_univ (X := S))
  have hmem : ∀ t, ∀ z ∈ f ⁻¹' T, g (t, z) ∈ f ⁻¹' T := fun t z hz => by
    by_cases hzv : f z = v
    · rwa [hgfix t z hzv]
    · exact hside (fun s => f (g (s, z))) (hf.comp (hgc.comp (by fun_prop)))
        (by show f (g (0, z)) ∈ T; rw [hg0]; exact hz) (fun s => hgoff s z hzv) t
  let k : C(↥(f ⁻¹' T), ↥(f ⁻¹' T)) :=
    ⟨fun z => ⟨g (1, z), hmem 1 z z.2⟩, (hgc.comp (by fun_prop)).subtype_mk _⟩
  let F : (ContinuousMap.id ↥(f ⁻¹' T)).Homotopy k :=
    { toFun := fun z => ⟨g (z.1, z.2), hmem z.1 z.2 z.2.2⟩
      continuous_toFun := (hgc.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (hg0 z)
      map_one_left := fun _ => rfl }
  have hrange : ∀ z, g (1, z) ∈ range ι := fun z => hr ▸ hgint z (mem_univ z)
  let u : C(S, U) := ⟨fun z => he.toHomeomorph.symm ⟨g (1, z), hrange z⟩,
    he.toHomeomorph.symm.continuous.comp ((hgc.comp (by fun_prop)).subtype_mk _)⟩
  have hu : ∀ z, ι (u z) = g (1, z) := fun z =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨g (1, z), hrange z⟩)
  have hpu : ∀ t, (p.map u.continuous) t ∈ (f ∘ ι) ⁻¹' T := fun t => by
    show f (ι (u (p t))) ∈ T
    rw [hu]
    exact hmem 1 _ (hp t)
  have hqu : ∀ t, (q.map u.continuous) t ∈ (f ∘ ι) ⁻¹' T := fun t => by
    show f (ι (u (q t))) ∈ T
    rw [hu]
    exact hmem 1 _ (hq t)
  let w : C(↥((f ∘ ι) ⁻¹' T), ↥(f ⁻¹' T)) :=
    ⟨fun z => ⟨ι z, z.2⟩, (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact .of_map_homotopy_id F (.of_forall_eq
    (p' := ((p.map u.continuous).subtypeMk hpu).map w.continuous)
    (q' := ((q.map u.continuous).subtypeMk hqu).map w.continuous)
    (fun t => Subtype.ext (hu (p t)).symm) (fun t => Subtype.ext (hu (q t)).symm)
    ((hU _ _ hpu hqu (h.map u)).map w))

end Manifold

namespace FloerAnalysis.Piece

open HandleCalculus

variable {X X' Y Y' : BasedThreeManifold} {P : Piece X X'} {B : Piece Y Y'} {v : ℝ}
  {j : B.cob.bordism.carrier → P.cob.bordism.carrier}

/-- **Paths above a value.**  If the indices below a regular value are at most one, paths in the
part above it are homotopic there when they are homotopic in the piece. -/
theorem IsHeight.homotopic_of_upper (hP : P.IsHeight) (hj : Continuous j) (hinj : Injective j)
    (hr : range j = {x | v ≤ P.fn x}) (hvI : v ∈ Ioo (0 : ℝ) 1)
    (hv : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x ≠ v)
    (hlow : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x < v →
      Manifold.morseIndexB (𝓡∂ 4) P.fn x ≤ 1)
    {p q : B.cob.bordism.carrier} (γ γ' : Path p q)
    (h : (γ.map hj).Homotopic (γ'.map hj)) : γ.Homotopic γ' := by
  obtain ⟨U, _, _, _, _, _, ι, hι, he, hrι⟩ := P.cob.bordism.exists_interior
  obtain ⟨E, -, hE⟩ := hP.exists_ends hι he hrι
  obtain ⟨Z, φ, hZ, hφ, hlin, hidx⟩ := hP.exists_gradient hι hE
  have hmem := hP.apply_mem_Ioo hι
  have hmono : ∀ u, HandleCalculus.endCoord v ≤ HandleCalculus.endCoord (P.fn (ι u)) ↔
      v ≤ P.fn (ι u) := fun u => by
    rw [← Real.sigmoid_le_iff, BordismB.sigmoid_endCoord hvI, BordismB.sigmoid_endCoord (hmem u)]
  refine Path.Homotopic.of_map_isEmbedding (hj.isClosedEmbedding hinj).isEmbedding
    (A := P.fn ⁻¹' Ici v) hr (fun t => hr.subset (mem_range_self (γ t)))
    (fun t => hr.subset (mem_range_self (γ' t))) ?_
  refine Manifold.homotopic_subtypeMk_of_interior (I := 𝓡∂ 4) he.toIsEmbedding hrι
    hP.contMDiff.continuous (v := v) (T := Ici v)
    (fun x hx => hP.isInteriorPoint_of_mem_Ioo (by rw [show P.fn x = v from hx]; exact hvI))
    (fun w hw h0 hne t => ?_) (fun {x y} a b ha hb hab => ?_) _ _ h
  · refine le_of_not_gt (α := ℝ) fun ht => ?_
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hw ⟨ht.le, h0⟩
    exact hne s hs
  · have key := hZ.homotopic_of_forall_le hE hφ hlin (c := HandleCalculus.endCoord v)
      (fun u hu e => hv _ ((hP.endCoord_comp hι).2 u hu).1 (by
        have e' := congrArg Real.sigmoid e
        rwa [BordismB.sigmoid_endCoord (hmem u), BordismB.sigmoid_endCoord hvI] at e'))
      (fun u i hu hlt => by
        obtain ⟨hc, hi⟩ := hidx u i hu
        exact hi ▸ hlow _ hc (not_le.1 fun hle => hlt.not_ge ((hmono u).2 hle)))
      (p := a) (q := b) (fun t => (hmono _).2 (ha t)) (fun t => (hmono _).2 (hb t)) hab
    let T : C(↥((fun u => endCoord (P.fn (ι u))) ⁻¹' Ici (endCoord v)),
        ↥((P.fn ∘ ι) ⁻¹' Ici v)) :=
      ⟨fun z => ⟨z, (hmono _).1 z.2⟩, continuous_subtype_val.subtype_mk _⟩
    exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) (key.map T)

/-- **Paths below a value.**  If the indices above a regular value are at least three, paths in
the part below it are homotopic there when they are homotopic in the piece. -/
theorem IsHeight.homotopic_of_lower (hP : P.IsHeight) (hj : Continuous j) (hinj : Injective j)
    (hr : range j = {x | P.fn x ≤ v}) (hvI : v ∈ Ioo (0 : ℝ) 1)
    (hv : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x ≠ v)
    (hhigh : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → v < P.fn x →
      3 ≤ Manifold.morseIndexB (𝓡∂ 4) P.fn x)
    {p q : B.cob.bordism.carrier} (γ γ' : Path p q)
    (h : (γ.map hj).Homotopic (γ'.map hj)) : γ.Homotopic γ' := by
  obtain ⟨U, _, _, _, _, _, ι, hι, he, hrι⟩ := P.cob.bordism.exists_interior
  obtain ⟨E, -, hE⟩ := hP.exists_ends hι he hrι
  obtain ⟨Z, φ, hZ, hφ, hlin, hidx⟩ := hP.exists_gradient hι hE
  have hmem := hP.apply_mem_Ioo hι
  have hmono : ∀ u, HandleCalculus.endCoord (P.fn (ι u)) ≤ HandleCalculus.endCoord v ↔
      P.fn (ι u) ≤ v := fun u => by
    rw [← Real.sigmoid_le_iff, BordismB.sigmoid_endCoord hvI, BordismB.sigmoid_endCoord (hmem u)]
  refine Path.Homotopic.of_map_isEmbedding (hj.isClosedEmbedding hinj).isEmbedding
    (A := P.fn ⁻¹' Iic v) hr (fun t => hr.subset (mem_range_self (γ t)))
    (fun t => hr.subset (mem_range_self (γ' t))) ?_
  refine Manifold.homotopic_subtypeMk_of_interior (I := 𝓡∂ 4) he.toIsEmbedding hrι
    hP.contMDiff.continuous (v := v) (T := Iic v)
    (fun x hx => hP.isInteriorPoint_of_mem_Ioo (by rw [show P.fn x = v from hx]; exact hvI))
    (fun w hw h0 hne t => ?_) (fun {x y} a b ha hb hab => ?_) _ _ h
  · refine le_of_not_gt (α := ℝ) fun ht => ?_
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hw ⟨h0, ht.le⟩
    exact hne s hs
  · have key := hZ.homotopic_of_forall_ge hE hφ hlin (c := HandleCalculus.endCoord v)
      (fun u hu e => hv _ ((hP.endCoord_comp hι).2 u hu).1 (by
        have e' := congrArg Real.sigmoid e
        rwa [BordismB.sigmoid_endCoord (hmem u), BordismB.sigmoid_endCoord hvI] at e'))
      (fun u i hu hlt => by
        obtain ⟨hc, hi⟩ := hidx u i hu
        exact hi ▸ hhigh _ hc (not_le.1 fun hle => hlt.not_ge ((hmono u).2 hle)))
      (p := a) (q := b) (fun t => (hmono _).2 (ha t)) (fun t => (hmono _).2 (hb t)) hab
    let T : C(↥((fun u => endCoord (P.fn (ι u))) ⁻¹' Iic (endCoord v)),
        ↥((P.fn ∘ ι) ⁻¹' Iic v)) :=
      ⟨fun z => ⟨z, (hmono _).1 z.2⟩, continuous_subtype_val.subtype_mk _⟩
    exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) (key.map T)

end FloerAnalysis.Piece

end
