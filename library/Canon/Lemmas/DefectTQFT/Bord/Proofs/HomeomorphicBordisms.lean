/-
Homeomorphic bordisms of dimension three are isomorphic.
-/
import Canon.Lemmas.DefectTQFT.Bord.NearEnds
import Canon.Lemmas.DefectTQFT.Bord.Proofs.BareIsotopy
import Canon.Lemmas.DefectTQFT.Bord.Proofs.SurfaceHauptvermutung
import Canon.Lemmas.DefectTQFT.Bord.Proofs.Walls
import Canon.Lemmas.DefectTQFT.Bord.SurfaceComplex
import Canon.Lemmas.DefectTQFT.Bord.TopIsoOfEqOn
import Canon.Lemmas.DefectTQFT.SmoothBord.ManifoldCharts

/-!
# Homeomorphic bordisms of dimension three

A homeomorphism of the realisations of two bordisms of dimension three that keeps labels and
orientations and is the identity of the ends gives an isomorphism of bordisms.  It becomes piecewise
linear step by step: by isotopies near the points and the lines without walls, and then on the
walls; last of all in the pieces into which the walls and further surfaces cut the bordism, where
another homeomorphism takes its place.

## Main results

* `DefectTQFT.DefectBordism.isoRelEnds_of_homeomorph_three`
-/

open Set Topology Filter DecompositionSpace
open scoped unitInterval

universe u

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

/-- The vertices are closed. -/
theorem isClosed_setOf_card_support {n c : ℕ} {L : Fin (n + 1) → Type u}
    (P : StratifiedComplex L c) : IsClosed {x : P.Space | (P.support x.1).card = 1} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x (hx : _ ≠ 1) => ?_)
  filter_upwards [eventually_support_subset x] with y hy (hyB : _ = 1)
  have h1 := (nonempty_of_mem_faces x.2.2.2.1).card_pos
  have h2 := Finset.card_le_card hy
  omega

/-- Composites of piecewise linear maps. -/
theorem IsPLAt.comp {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q R : StratifiedComplex L c}
    {g : Q.Space → R.Space} {f : P.Space → Q.Space} {x : P.Space} (hg : IsPLAt g (f x))
    (hf : IsPLAt f x) (hc : ContinuousAt f x) : IsPLAt (g ∘ f) x :=
  PL.IsAffineSelectionAt.comp (κ := Subtype.val) (g := Subtype.val ∘ g) hg hf hc

/-- A map that is piecewise linear on a set, after a piecewise linear map into the set. -/
theorem IsPLOn.comp {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q R : StratifiedComplex L c}
    {g : Q.Space → R.Space} {f : P.Space → Q.Space} {A : Set P.Space} {B : Set Q.Space}
    (hg : IsPLOn g B) {x : A} (hf : IsPLAt f x) (hc : ContinuousAt f x)
    (hB : ∀ᶠ y : A in 𝓝 x, f y ∈ B) :
    PL.IsAffineSelectionAt (fun y : A => y.1.1) (fun y : A => (g (f y)).1) x := by
  classical
  obtain ⟨u, hu, T, hT⟩ := hf
  obtain ⟨v, hv, S, hS⟩ := hg ⟨f x, hB.self_of_nhds⟩
  obtain ⟨w, hw, hwv⟩ := (mem_nhds_subtype _ _ _).1 hv
  refine ⟨_, inter_mem hB (continuous_subtype_val.continuousAt.preimage_mem_nhds
    (inter_mem hu (hc hw))), Finset.image₂ (fun b a => b.comp a) S T, fun y hy => ?_⟩
  obtain ⟨a, ha, hya⟩ := hT y hy.2.1
  obtain ⟨b, hb, hyb⟩ := hS ⟨f y, hy.1⟩ (hwv hy.2.2)
  refine ⟨_, Finset.mem_image₂_of_mem hb ha, hyb.trans ?_⟩
  exact congrArg b hya

/-- The points of vertices and bare lines are closed. -/
theorem isClosed_bare {L : Fin 4 → Type u} (P : StratifiedComplex L 0) :
    IsClosed {x | x ∈ P.bare ∨ (P.support x.1).card = 1} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  filter_upwards [eventually_support_subset x] with y hy hyB
  have h1 := (nonempty_of_mem_faces x.2.2.2.1).card_pos
  have h2 := Finset.card_le_card hy
  have h3 : (P.support x.1).card ≠ 1 := fun h => hx (.inr h)
  rcases hyB with ⟨a, ha, h0⟩ | hyB
  · have h4 := P.card_le ha
    have h5 : P.support x.1 = P.support y.1 := Finset.eq_of_subset_of_card_le hy (by
      rcases h0 with h0 | h0 <;> omega)
    refine hx (.inl ⟨a, (congrArg P.label h5).trans ha, h0.imp_right fun h => ⟨h.1, ?_⟩⟩)
    exact fun t z ht => h.2 t z (h5 ▸ ht)
  · omega

end StratifiedComplex

namespace DefectBordism

variable {D : DefectData.{u} 3} {M N : DefectObj D}

/-- With cylinders attached, the simplices all of whose vertices are end vertices lie on the
ends. -/
private theorem mem_ends_collared (W : DefectBordism M N)
    {x : (((cylinder M).comp W).comp (cylinder N)).complex.Space}
    (hx : ∀ v ∈ (((cylinder M).comp W).comp (cylinder N)).complex.support x.1,
      v ∈ (((cylinder M).comp W).comp (cylinder N)).endVertices) :
    x ∈ (((cylinder M).comp W).comp (cylinder N)).ends := by
  by_contra hx'
  obtain ⟨v, hv, hxv⟩ := exists_notMem_endVertices W hx'
  exact hv (hx v ((ne_zero_iff_mem_support x v).1 hxv.ne'))

/-- The case of a homeomorphism that is the identity near the ends. -/
theorem isoRelEnds_of_isIdNearEnds {W W' : DefectBordism M N}
    {h : W.complex.Space ≃ₜ W'.complex.Space} (hh : IsTopIso h) (hE : IsIdNearEnds W W' h)
    (hW : ∀ x, (∀ v ∈ W.complex.support x.1, v ∈ W.endVertices) → x ∈ W.ends)
    (hW' : ∀ x, (∀ v ∈ W'.complex.support x.1, v ∈ W'.endVertices) → x ∈ W'.ends) :
    W.toPrebordism.IsoRelEnds W'.toPrebordism := by
  -- points and lines without walls
  obtain ⟨U₁, Φ₁, hU₁, hU₁E, hΦ₁, hPL₁⟩ := exists_isotopy_isPLAt W W' h hh.labelAt_eq hE
  have hU₁E' : W'.ends ⊆ U₁ := fun y hy => hU₁E y fun v hv => mem_endVertices_of_mem_ends hy hv
  let g₁ := h.trans (Φ₁.slice 1)
  have hg₁ : IsTopIso g₁ := isTopIso_trans_slice hh hU₁ hU₁E' Φ₁ hΦ₁ 1
  have hgh : ∀ x, h x ∈ U₁ → g₁ x = h x := fun x hx => Φ₁.slice_of_notMem 1 (not_not.2 hx)
  have hends : ∀ x ∈ W.ends, h x ∈ U₁ := fun x hx => hU₁E' (hE.image_ends ▸ mem_image_of_mem h hx)
  have hback : ∀ x, g₁ x ∈ W'.ends → x ∈ W.ends := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hE.image_ends.superset hx
    exact g₁.injective ((hgh y (hends y hy)).trans hyx) ▸ hy
  let F : Set W.complex.Space := {x | (x ∈ W.complex.bare ∨ (W.complex.support x.1).card = 1) ∨
    (W'.complex.support (g₁ x).1).card = 1 ∨ x ∈ W.ends}
  have hF : IsClosed F := (isClosed_bare _).union
    (((isClosed_setOf_card_support _).preimage g₁.continuous).union W.isClosed_ends)
  have hEF : W.ends ⊆ F := fun x hx => .inr (.inr hx)
  have hgF : ∀ x ∈ F, IsPLAt g₁ x := by
    rintro x (hx | hx | hx)
    · exact hPL₁ x (hx.imp_right .inl)
    · exact hPL₁ x (.inr (.inr hx))
    · refine (hE.isPLAt (exists_mem_endVertices hx)).congr_of_eventuallyEq ?_
      filter_upwards [h.continuous.continuousAt.preimage_mem_nhds
        (hU₁.mem_nhds (hends x hx))] with y hy
      exact congrArg Subtype.val (hgh y hy)
  -- walls
  obtain ⟨U₂, Φ₂, hU₂, hU₂F, hΦ₂, hPL₂⟩ := exists_isotopy_isPLOn W W' g₁ hg₁.labelAt_eq hF
    (fun x hx => hx.elim (fun hx => .inl (.inr hx)) fun hx => .inr (.inl hx))
    (fun x hx => hEF (hx.elim (hW x) fun hx => hback x (hW' _ hx))) hgF
  let g₂ := g₁.trans (Φ₂.slice 1)
  have hg₂ : IsTopIso g₂ := isTopIso_trans_slice hg₁ hU₂ (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hE.image_ends.superset hy
    exact hgh x (hends x hx) ▸ hU₂F (mem_image_of_mem g₁ (hEF hx))) Φ₂ hΦ₂ 1
  have hgg : ∀ x, g₁ x ∈ U₂ → g₂ x = g₁ x := fun x hx => Φ₂.slice_of_notMem 1 (not_not.2 hx)
  have hFO : ∀ x ∈ F, IsPLAt g₂ x := fun x hx => by
    refine (hgF x hx).congr_of_eventuallyEq ?_
    filter_upwards [g₁.continuous.continuousAt.preimage_mem_nhds
      (hU₂.mem_nhds (hU₂F (mem_image_of_mem g₁ hx)))] with y hy
    exact congrArg Subtype.val (hgg y hy)
  -- the pieces into which surfaces cut the bordism
  obtain ⟨P, e, A, hA, heA, hAO, htwo⟩ := exists_isSurfaceComplex W (isOpen_isPLAt g₂)
    (fun x hx => hFO x (.inl (.inl hx))) (fun x hx => hFO x (hEF hx))
    fun x hx => hFO x (.inl (.inr hx))
  let k := e.toHomeomorph.trans g₂
  have hk : IsTopIso k := e.isTopIso.trans hg₂
  have hP : ∀ x : P.Space, ∃ c : OpenPartialHomeomorph P.Space (EuclideanHalfSpace 3),
      x ∈ c.source := fun x => by
    obtain ⟨c, hc⟩ := (W.isTopologicalManifold three_pos).exists_halfSpace_chart (e.toHomeomorph x)
    exact ⟨e.toHomeomorph.toOpenPartialHomeomorph.trans c, trivial, hc⟩
  have hint : ∀ x : P.Space, P.support x.1 ∉ A →
      ∃ c : OpenPartialHomeomorph P.Space (EuclideanSpace ℝ (Fin 3)), x ∈ c.source := fun x hx => by
    obtain ⟨c, hc⟩ := W.exists_chart (x := e.toHomeomorph x) fun h => hx (heA x (.inr h))
    exact ⟨e.toHomeomorph.toOpenPartialHomeomorph.trans c, trivial, hc⟩
  have hkA : IsPLOn k {x | P.support x.1 ∈ A} := fun x => by
    by_cases hx : IsPLAt g₂ (e.toHomeomorph x)
    · obtain ⟨u, hu, T, hT⟩ := hx.comp (e.isPL x) e.toHomeomorph.continuous.continuousAt
      exact ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds hu, T, fun y hy => hT y hy⟩
    · refine IsPLOn.comp hPL₂ (e.isPL x) e.toHomeomorph.continuous.continuousAt ?_
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (eventually_support_subset x.1)] with y hy
      exact ((hAO _ y.2).resolve_right fun h => hx (h x hy)) y subset_rfl
  obtain ⟨e₂, he₂, heq, hside⟩ := exists_piecewiseLinear_of_subcomplex k hA hP hint htwo hkA
  have he₂' : IsTopIso e₂ := .of_eqOn (W.frontier.of_iso e) hk hA
    (fun x hx => heA x (.inl (by rwa [walls, mem_ofPred_eq, e.labelAt_eq]))) hP (fun x hx => by
      have hx' : e.toHomeomorph x.1 ∈ W.complex.indexSet 3 := by
        rw [indexSet, mem_ofPred_eq, e.labelAt_eq]
        exact x.2
      obtain ⟨c, hc, hco⟩ := W.exists_isOriented (w := ⟨_, hx'⟩) fun h => hx (heA x.1 (.inr h))
      exact exists_isOriented_of_iso (z := ⟨_, hx'⟩) e.symm rfl
        (e.toHomeomorph.symm_apply_apply x.1) hc hco) heq hside
  let g₃ := e.toHomeomorph.symm.trans e₂
  have hg₃ : ∀ x ∈ W.ends, g₃ x = h x := fun x hx => by
    have h1 := heq (e.toHomeomorph.symm x)
      (heA _ (.inr (by rwa [e.toHomeomorph.apply_symm_apply])))
    refine h1.trans ((congrArg g₂ (e.toHomeomorph.apply_symm_apply x)).trans ?_)
    rw [hgg x (hU₂F (mem_image_of_mem g₁ (hEF hx))), hgh x (hends x hx)]
  refine isoRelEnds_of_isPLAt (g := g₃) (e.isTopIso.symm.trans he₂') (fun x => ?_)
    (fun x y hx => ?_) fun x y hx => ?_
  · exact (he₂ _).comp (e.isPL_symm x) e.toHomeomorph.symm.continuous.continuousAt
  · rw [hg₃ x (mem_ends_iff.2 (.inl ⟨y, hx⟩)), hE.apply_in x y hx]
  · rw [hg₃ x (mem_ends_iff.2 (.inr ⟨y, hx⟩)), hE.apply_out x y hx]

/-- **Homeomorphic bordisms of dimension three are isomorphic**: a homeomorphism that keeps labels,
orientations and the ends gives an isomorphism that is the identity of the ends. -/
theorem isoRelEnds_of_homeomorph_three (W W' : DefectBordism M N)
    (g : W.complex.Space ≃ₜ W'.complex.Space) (hg : IsTopIso g)
    (hin : ∀ (x : W.complex.Space) (y : M.complex.Space),
      x.1 = markPoint W.inMap M.complex.vertexFinset y.1 →
        (g x).1 = markPoint W'.inMap M.complex.vertexFinset y.1)
    (hout : ∀ (x : W.complex.Space) (y : N.complex.Space),
      x.1 = markPoint W.outMap N.complex.vertexFinset y.1 →
        (g x).1 = markPoint W'.outMap N.complex.vertexFinset y.1) :
    W.toPrebordism.IsoRelEnds W'.toPrebordism := by
  obtain ⟨h, hh, hE⟩ := exists_isIdNearEnds W W' g hg hin hout
  refine (isoRelEnds_collared W).symm.trans (.trans ?_ (isoRelEnds_collared W'))
  change (((cylinder M).comp W).comp (cylinder N)).toPrebordism.IsoRelEnds
    (((cylinder M).comp W').comp (cylinder N)).toPrebordism
  exact isoRelEnds_of_isIdNearEnds hh hE (fun _ => mem_ends_collared W)
    fun _ => mem_ends_collared W'

end DefectBordism

end DefectTQFT
