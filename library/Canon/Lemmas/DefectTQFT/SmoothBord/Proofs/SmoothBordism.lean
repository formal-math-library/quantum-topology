/-
Smooth strata of bordisms of complexes.
-/
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.NearEnds
import Canon.Lemmas.DefectTQFT.Bord.StrataFrontier
import Canon.Lemmas.DefectTQFT.SmoothBord.BordismModels
import Canon.Lemmas.DefectTQFT.SmoothBord.EndCollar
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothModels
import Canon.Lemmas.OrientedStratified.RevProduct

/-!
# Smooth strata of bordisms of complexes

Let defect data triangulate a system of adjacency maps.  In dimensions up to three each closed
manifold over these data triangulates a decorated closed manifold, and each bordism triangulates a
decorated bordism between any two manifolds that its ends triangulate.

Route: with a cylinder glued at each end the bordism is a product near the ends, with the smooth
strata of the two manifolds times a half line (`DefectTQFT.Prebordism.exists_hasCollars_collared`).
These extend to smooth strata of the whole
(`DefectTQFT.StratifiedComplex.exists_isOpenPart_of_collar`).  The cylinders change nothing relative
to the ends (`DefectTQFT.DefectBordism.isoRelEnds_collared`).

## Main results

* `DefectTQFT.Prebordism.HasCollars.exists_isTriangulation`
* `DefectTQFT.exists_decoratedClosed`, `DefectTQFT.exists_decoratedBord`
-/

open Set Filter Topology SignedModel OrientedStratified
open OrientedStratified.Stratification (mem_interiorPoints_fullSpace)

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
  {M N : DefectObj D} {X Y : DecoratedClosed F} {a : M.complex.Space ≃ₜ X.carrier}
  {b : N.complex.Space ≃ₜ Y.carrier}

/-- The union of two cylinders over the line is the interior of that of two half cylinders. -/
theorem isOrientedIsoAt_map_expHalf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Stratification fullSpace n X) (S' : Stratification fullSpace n Y)
    (v : (X × (univ : Set ℝ)) ⊕ (Y × (univ : Set ℝ))) :
    (S.prodLine.sum S'.rev.prodLine).toHalf.IsOrientedIsoAt (S.prodHalf.sum S'.prodHalf.rev)
      (Sum.map Stratification.expHalf Stratification.expHalf) v := by
  rcases v with p | p
  · exact (Stratification.isOrientedIsoAt_inl p).toHalf.of_comp_right
      ((S.isOrientedIsoAt_expHalf p).comp (Stratification.isOrientedIsoAt_inl _))
  · exact (Stratification.isOrientedIsoAt_inr p).toHalf.of_comp_right
      (((S'.rev.isOrientedIsoAt_expHalf p).comp
        (Stratification.isOrientedIsoAt_rev_prodHalf S' _)).comp
          (Stratification.isOrientedIsoAt_inr _))

namespace Prebordism.HasCollars

variable {W : DefectBordism M N} {f : X.carrier × (Ici 0 : Set ℝ) → W.complex.Space}
  {g : Y.carrier × (Ici 0 : Set ℝ) → W.complex.Space}

/-- The ends are the slices of the collars at zero. -/
theorem mem_ends_iff (h : W.toPrebordism.HasCollars a b f g) {x : W.complex.Space} :
    x ∈ W.ends ↔ (∃ y, f (y, halfLineZero) = x) ∨ ∃ y, g (y, halfLineZero) = x := by
  rw [W.mem_ends_iff]
  refine or_congr ⟨fun ⟨y, hy⟩ => ⟨a y, Subtype.ext ((h.apply_in y).trans hy.symm)⟩, ?_⟩
    ⟨fun ⟨y, hy⟩ => ⟨b y, Subtype.ext ((h.apply_out y).trans hy.symm)⟩, ?_⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := a.surjective y
    exact ⟨y, h.apply_in y⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := b.surjective y
    exact ⟨y, h.apply_out y⟩

/-- The incoming collar meets the ends in its slice at zero. -/
theorem in_mem_ends_iff (h : W.toPrebordism.HasCollars a b f g) {p} :
    f p ∈ W.ends ↔ ¬0 < (p.2 : ℝ) := by
  rw [h.mem_ends_iff]
  refine ⟨?_, fun hp => .inl ⟨p.1, congrArg f (Prod.ext rfl (Subtype.ext
    (le_antisymm p.2.2 (not_lt.1 hp))))⟩⟩
  rintro (⟨y, hy⟩ | ⟨y, hy⟩)
  · exact h.isOpenPart_in.isOpenEmbedding.injective hy ▸ lt_irrefl _
  · exact absurd hy.symm (h.ne _ _)

/-- The outgoing collar meets the ends in its slice at zero. -/
theorem out_mem_ends_iff (h : W.toPrebordism.HasCollars a b f g) {p} :
    g p ∈ W.ends ↔ ¬0 < (p.2 : ℝ) := by
  rw [h.mem_ends_iff]
  refine ⟨?_, fun hp => .inr ⟨p.1, congrArg g (Prod.ext rfl (Subtype.ext
    (le_antisymm p.2.2 (not_lt.1 hp))))⟩⟩
  rintro (⟨y, hy⟩ | ⟨y, hy⟩)
  · exact absurd hy (h.ne _ _)
  · exact h.isOpenPart_out.isOpenEmbedding.injective hy ▸ lt_irrefl _

/-- **Smooth strata of bordisms.**  A bordism of complexes of dimension at most three with collars
triangulates a labelled bordism with smooth strata if it is a manifold off its ends. -/
theorem exists_isTriangulation (h : W.toPrebordism.HasCollars a b f g) (hn : n + 1 ≤ 3)
    (hW : ∀ x ∉ W.ends, W.complex.IsManifoldAt (n + 1) x) :
    ∃ (B : LabelledBord X.toLabelledClosed Y.toLabelledClosed) (φ : W.complex.Space ≃ₜ B.carrier),
      W.toPrebordism.IsTriangulation B a b φ ∧ W.complex.IsOpenPart B.strat B.label φ.symm ∧
        ∀ x, φ x ∈ B.strat.interior ↔ x ∉ W.ends := by
  choose l hl using fun x : W.complex.Space =>
    Option.isSome_iff_exists.1 (mem_faces.1 x.2.2.2.1)
  have hlf p : l (f p) = X.label p.1 :=
    Option.some_inj.1 ((hl _).symm.trans (h.isOpenPart_in.labelAt_eq p))
  have hlg p : l (g p) = Y.label p.1 :=
    Option.some_inj.1 ((hl _).symm.trans (h.isOpenPart_out.labelAt_eq p))
  have hlE : l ∘ Sum.elim f g = Sum.elim (fun p => X.label p.1) fun p => Y.label p.1 :=
    funext fun
      | .inl p => hlf p
      | .inr p => hlg p
  have hexp {Z : Type} [TopologicalSpace Z] (S : Stratification fullSpace n Z)
      (p : Z × (Ici 0 : Set ℝ)) :
      0 < (p.2 : ℝ) ↔ p ∈ range (Stratification.expHalf : Z × (univ : Set ℝ) → _) := by
    rw [Stratification.range_expHalf S, Stratification.mem_interior_prodHalf_iff]
  obtain ⟨R, hR, hRi, hRg⟩ := exists_isOpenPart_of_collar hn W.isClosed_ends.isOpen_compl hW hl
    (k := Sum.map Stratification.expHalf Stratification.expHalf)
    (X.strat.isOpenEmbedding_expHalf.injective.sumMap Y.strat.isOpenEmbedding_expHalf.injective)
    (isOrientedIsoAt_map_expHalf X.strat Y.strat) (g := Sum.elim f g)
    (hlE ▸ h.isOpenPart_in.sum h.isOpenPart_out h.ne) (fun
      | .inl p => (not_congr h.in_mem_ends_iff).trans (not_not.trans ((hexp X.strat p).trans
        ⟨fun ⟨q, hq⟩ => ⟨.inl q, congrArg Sum.inl hq⟩, fun
          | ⟨.inl q, hq⟩ => ⟨q, Sum.inl_injective hq⟩⟩))
      | .inr p => (not_congr h.out_mem_ends_iff).trans (not_not.trans ((hexp Y.strat p).trans
        ⟨fun ⟨q, hq⟩ => ⟨.inr q, congrArg Sum.inr hq⟩, fun
          | ⟨.inr q, hq⟩ => ⟨q, Sum.inr_injective hq⟩⟩)))
    fun x => (em (x ∈ W.ends)).symm.imp_right fun hx => by
      rcases h.mem_ends_iff.1 hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
      exacts [⟨.inl _, rfl⟩, ⟨.inr _, rfl⟩]
  have hin p : X.strat.prodHalf.IsOrientedIsoAt R f p :=
    (Stratification.isOrientedIsoAt_inl p).comp (hRg (.inl p))
  have hout p : Y.strat.prodHalf.rev.IsOrientedIsoAt R g p :=
    (Stratification.isOrientedIsoAt_inr p).comp (hRg (.inr p))
  have hneat x : R.NeatAt x := by
    by_cases hx : x ∈ W.ends
    · rcases h.mem_ends_iff.1 hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact (Stratification.neatAt_iff_of_isOrientedIsoAt (hin _)).2
          (Stratification.neatAt_prodHalf _ _)
      · exact (Stratification.neatAt_iff_of_isOrientedIsoAt (hout _)).2
          ((Stratification.neatAt_rev_iff _ _).2 (Stratification.neatAt_prodHalf _ _))
    · exact (hRi x hx).2
  have hint x : x ∈ R.interior ↔ x ∉ W.ends := by
    refine ⟨fun hx he => ?_, fun hx => (hRi x hx).1⟩
    rcases h.mem_ends_iff.1 he with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [Stratification.mem_interior_iff_of_isOrientedIsoAt (hin _),
        Stratification.mem_interior_prodHalf_iff] at hx
      exact lt_irrefl _ hx
    · rw [Stratification.mem_interior_iff_of_isOrientedIsoAt (hout _),
        Stratification.interior_rev, Stratification.mem_interior_prodHalf_iff] at hx
      exact lt_irrefl _ hx
  have hS {x y} (hy : W.complex.labelAt x = some y) : x ∈ R.stratum y.1 := by
    obtain ⟨j, hj, hx⟩ := hR.mem_stratum x
    obtain rfl := Option.some_inj.1 ((hl x).symm.trans hy)
    exact hj ▸ hx
  let B : LabelledBord X.toLabelledClosed Y.toLabelledClosed := {
    carrier := W.complex.Space
    strat := R
    interior_isFrontierFinite := isFrontierFinite_interior (h := .refl _) hS hint
    neat := fun j x => hneat x j x.2
    meets_interior := fun T hT => inter_interior_nonempty (h := .refl _) hS hint hT
    boundary_isFrontierFinite := isFrontierFinite_compl_interior (h := .refl _) hS hint
    inCollar := ⟨f, hin, h.isOpenPart_in.isOpenEmbedding.injective⟩
    outCollar := ⟨g, hout, h.isOpenPart_out.isOpenEmbedding.injective⟩
    disjoint_range := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => h.ne p q (hp.trans hq.symm)
    boundary_eq := Set.ext fun x => (not_congr (hint x)).trans (not_not.trans h.mem_ends_iff)
    label := l
    label_in := hlf
    label_out := hlg }
  refine ⟨B, .refl _, ⟨hR.isLabelledTriangulation hneat fun x hx => ?_, h.apply_in, h.apply_out⟩,
    hR, hint⟩
  refine (hint x).2 fun he => ?_
  rcases W.mem_ends_iff.1 he with ⟨y, hy⟩ | ⟨y, hy⟩
  · refine not_isTop_support hy ?_ hx
    rw [labelAt, support_eq_image W.injOn_in hy]
    exact W.label_in _ y.2.2.2.1
  · refine not_isTop_support hy ?_ hx
    rw [labelAt, support_eq_image W.injOn_out hy]
    exact W.label_out _ y.2.2.2.1

end Prebordism.HasCollars

/-- Euclidean spaces that are open in a manifold with boundary lie in its interior. -/
theorem StratifiedComplex.IsOpenPart.range_subset_image_interior {n c d : ℕ}
    {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {C : ∀ j, Set (Fin j → ℝ)} {X : Type*}
    [TopologicalSpace X] {S : Stratification C d X} {l : X → Σ i, L i} {f : X → P.Space}
    (h : P.IsOpenPart S l f) {g : Euc d → P.Space} (hg : IsOpenEmbedding g)
    (hgf : range g ⊆ range f) : range g ⊆ f '' S.interior := by
  choose φ hφ using fun y => hgf ⟨y, rfl⟩
  have hφo : IsOpenEmbedding φ := .of_comp _ h.isOpenEmbedding (by
    simpa only [Function.comp_def, hφ] using hg)
  rintro _ ⟨y, rfl⟩
  obtain ⟨e, he, hx⟩ := S.orientation.exists_mem_source (φ y)
  let E := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  refine ⟨φ y, ⟨e, he, hx, ?_⟩, hφ y⟩
  have h1 := SignedModel.mem_interior_of_chart (e := e) isOpen_univ (γ := φ ∘ E.symm)
    (hφo.continuous.comp E.symm.continuous).continuousOn
    (hφo.injective.comp E.symm.injective).injOn (mem_univ (E y)) (by simpa using hx)
  simpa using h1

variable (hF : D.IsTriangulationOf F)
include hF

/-- **Decorated closed manifolds.**  Each closed manifold of dimension at most three over defect
data triangulates a decorated closed manifold. -/
theorem exists_decoratedClosed (hn : n ≤ 3) (M : DefectObj D) :
    ∃ (X : DecoratedClosed F) (a : M.complex.Space ≃ₜ X.carrier),
      M.complex.IsLabelledTriangulation X.strat X.label a := by
  have hM (x) := M.exists_isOpenPart hF x univ_mem
  choose l hl using fun x : M.complex.Space =>
    Option.isSome_iff_exists.1 (mem_faces.1 x.2.2.2.1)
  obtain ⟨S, hS⟩ := exists_isOpenPart (P := M.complex) (f := id) rfl hn .id (fun x => by
    obtain ⟨T, -, g, ⟨y, hy⟩, -, hg⟩ := hM x
    exact hy ▸ hg.isManifoldAt y) hl
  let X : DecoratedClosed F := {
    carrier := M.complex.Space
    strat := S
    isFrontierFinite := isFrontierFinite_univ M.isModelled (h := .refl _) fun {x y} hy => by
      obtain ⟨j, hj, hx⟩ := hS.mem_stratum x
      obtain rfl := Option.some_inj.1 ((hl x).symm.trans hy)
      exact ⟨j, hj, hx⟩
    label := l
    isLabelledAt := fun x => by
      obtain ⟨T, hT, g, hx, -, hg⟩ := hM x
      exact hS.isLabelledAt_closedModels hn hT hg (fun y _ => ⟨y, rfl⟩) hx }
  exact ⟨X, .refl _, hS.isLabelledTriangulation (h := .refl _) (neatAt_fullSpace _) fun _ _ =>
    mem_interiorPoints_fullSpace _ _⟩

/-- **Decorated bordisms.**  Each bordism of dimension at most three over defect data triangulates a
decorated bordism between any two manifolds that its ends triangulate. -/
theorem exists_decoratedBord (hn : n + 1 ≤ 3) (W : DefectBordism M N)
    (ha : M.complex.IsLabelledTriangulation X.strat X.label a)
    (hb : N.complex.IsLabelledTriangulation Y.strat Y.label b) :
    ∃ (B : DecoratedBord X Y) (φ : W.complex.Space ≃ₜ B.carrier),
      W.toPrebordism.IsTriangulation B.toLabelledBord a b φ := by
  have hW {x} (hx : x ∉ W.collaredBordism.ends) :=
    W.collaredBordism.exists_isOpenPart hF hx univ_mem
  obtain ⟨f, g, h⟩ := Prebordism.exists_hasCollars_collared W.hasEnds ha hb
  obtain ⟨B, φ, hφ, hB, hi⟩ := Prebordism.HasCollars.exists_isTriangulation
    (W := W.collaredBordism) h hn fun x hx => by
      obtain ⟨T, -, g, ⟨y, hy⟩, -, hg⟩ := hW hx
      exact hy ▸ hg.isManifoldAt y
  let B' : DecoratedBord X Y := ⟨B, fun x hx => by
    obtain ⟨T, hT, g, hgx, -, hg⟩ := hW ((hi _).1 (by rwa [φ.apply_symm_apply] : φ (φ.symm x) ∈ _))
    exact hB.isLabelledAt_bordModels hn (fun x j hj => B.neat j ⟨x, hj⟩) hT hg
      (hB.range_subset_image_interior hg.isOpenEmbedding fun y _ => φ.symm.surjective y) hgx⟩
  obtain ⟨k, hk⟩ := hφ.of_isoRelEnds B'.mem_stratum W.isoRelEnds_collared
  exact ⟨B', k, hk⟩

end DefectTQFT
