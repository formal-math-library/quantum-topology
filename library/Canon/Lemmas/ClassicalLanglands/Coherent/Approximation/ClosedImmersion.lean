/-
An immersion that becomes closed over an affine limit is closed at some stage.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.Morphisms
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Closedness of immersions descends along affine limits

An immersion of quasi-compact schemes over a stage of a cofiltered diagram with affine transition
maps whose base change to the limit is a closed immersion becomes a closed immersion at some
stage. This needs no finiteness of the immersion beyond quasi-compactness.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace GLCoherent

/-- The range of a base change is the preimage of the range. -/
theorem range_of_isPullback {P Q P' Q' : Scheme.{u}} {a : P' ⟶ Q'} {v : P' ⟶ P} {u : Q' ⟶ Q}
    {g : P ⟶ Q} (h : IsPullback a v u g) : Set.range a = u ⁻¹' Set.range g := by
  rw [← h.isoPullback_hom_fst, ← Scheme.Pullback.range_fst]
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  rw [Set.range_eq_univ.mpr h.isoPullback.hom.surjective, Set.image_univ]

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D) (hc : IsLimit c)

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- An immersion over a stage whose base change to the limit has closed range becomes a closed
immersion over some stage. -/
theorem exists_stage_isClosedImmersion {i : I} {P Q : Scheme.{u}} [CompactSpace P] [CompactSpace Q]
    [QuasiSeparatedSpace Q] (p : P ⟶ D.obj i) (q : Q ⟶ D.obj i) (g : P ⟶ Q) [IsImmersion g]
    (hg : g ≫ q = p) (hcl : IsClosed (pullback.snd (c.π.app i) q ⁻¹' Set.range g)) :
    ∃ (j : I) (h : j ⟶ i), IsClosedImmersion (pullback.map (D.map h) p (D.map h) q (𝟙 _) g (𝟙 _)
      (by simp) (by simp [hg])) := by
  classical
  let E := baseDiagram D q
  let e := baseCone D c q
  have hE : IsLimit e := isLimitBaseCone D c q hc
  let φ := pullback.snd (c.π.app i) q
  let W : Q.Opens := g.coborderRange
  -- opens missing the range, pulled back from the stages
  have hnhd : ∀ x : ((φ ⁻¹ᵁ W : (pullback (c.π.app i) q).Opens) : Set ↥(pullback (c.π.app i) q))ᶜ.Elem,
      ∃ (k : Over i) (V : (E.obj k).Opens), IsCompact (V : Set ↥(E.obj k)) ∧ x.1 ∈ e.π.app k ⁻¹ᵁ V ∧
        Disjoint ((e.π.app k ⁻¹ᵁ V : (e.pt).Opens) : Set ↥(e.pt)) (φ ⁻¹' Set.range g) := by
    intro x
    have hx : x.1 ∈ (⟨_, hcl.isOpen_compl⟩ : Opens ↥(e.pt)) := fun h => x.2 (subset_coborder h)
    obtain ⟨_, ⟨k, V, hV, rfl⟩, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_preimage_isAffineOpen E e hE) hx
    exact ⟨k, V, hV.isCompact, hxV, Set.subset_compl_iff_disjoint_right.mp hVU⟩
  choose k V hVc hxV hVdisj using hnhd
  have : CompactSpace ↥(pullback (c.π.app i) q) :=
    Scheme.compactSpace_of_isLimit E e hE
  obtain ⟨F, hF⟩ := ((φ ⁻¹ᵁ W).isOpen.isClosed_compl.isCompact).elim_finite_subcover
    (fun x => ((e.π.app (k x) ⁻¹ᵁ V x : (e.pt).Opens) : Set ↥(e.pt))) (fun x => (Opens.isOpen _))
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV _⟩)
  obtain ⟨l, hl⟩ := IsCofiltered.inf_objs_exists (C := Over i) (insert (Over.mk (𝟙 i)) (F.image k))
  replace hl : ∀ x : {x // x ∈ F}, l ⟶ k x.1 := fun x =>
    (hl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem k x.2))).some
  let Vl : (E.obj l).Opens := ⨆ x : {x // x ∈ F}, E.map (hl x) ⁻¹ᵁ V x.1
  let Wl : (E.obj l).Opens := pullback.snd (D.map l.hom) q ⁻¹ᵁ W
  have hVlc : IsCompact (Vl : Set ↥(E.obj l)) := by
    simp only [Vl, Opens.coe_iSup]
    exact isCompact_iUnion fun x => QuasiCompact.isCompact_preimage _ (V x.1).isOpen (hVc x.1)
  have hw (y : {x // x ∈ F}) (x : ↥(e.pt)) : E.map (hl y) (e.π.app l x) = e.π.app (k y.1) x := by
    exact (congr($(e.w (hl y)) x))
  -- the two opens cover at a later stage
  obtain ⟨m, fm, hm⟩ := exists_map_eq_top E e hE (Vl ⊔ Wl) (by
    rw [eq_top_iff]
    intro x _
    simp only [Scheme.Hom.preimage_sup, Opens.mem_sup]
    by_cases hxW : x ∈ φ ⁻¹ᵁ W
    · refine Or.inr ?_
      have : e.π.app l ≫ pullback.snd (D.map l.hom) q = φ := pullback.lift_snd _ _ _
      simp only [Wl, ← Scheme.Hom.comp_preimage, this]
      exact hxW
    · refine Or.inl ?_
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hF hxW)
      simp only [Vl, Scheme.Hom.preimage_iSup, Opens.mem_iSup]
      exact ⟨⟨y, hy⟩, show E.map (hl ⟨y, hy⟩) (e.π.app l x) ∈ V y by rw [hw]; exact hxy⟩)
  -- the first misses the range at a later stage
  let gk (n : Over i) : pullback (D.map n.hom) p ⟶ pullback (D.map n.hom) q :=
    pullback.map (D.map n.hom) p (D.map n.hom) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])
  have sg (n : Over i) : IsPullback (gk n) (pullback.snd (D.map n.hom) p)
      (pullback.snd (D.map n.hom) q) g :=
    IsPullback.of_right (by simpa [gk, hg] using IsPullback.of_hasPullback (D.map n.hom) p)
      (by simp [gk]) (IsPullback.of_hasPullback (D.map n.hom) q)
  have : QuasiCompact g := inferInstance
  have : QuasiCompact (gk l) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (sg l).flip inferInstance
  obtain ⟨n, fn, hn⟩ := exists_map_preimage_le_map_preimage (baseDiagram D p) (baseCone D c p)
    (isLimitBaseCone D c p hc) (i := l) (U := gk l ⁻¹ᵁ Vl) (V := ⊥)
    (QuasiCompact.isCompact_preimage _ Vl.isOpen hVlc) (by
      intro x hx
      exfalso
      let g' : pullback (c.π.app i) p ⟶ pullback (c.π.app i) q :=
        pullback.map _ p _ q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])
      have hcomm : (baseCone D c p).π.app l ≫ gk l = g' ≫ e.π.app l := by
        apply pullback.hom_ext <;> simp [gk, g', e]
      have hx' : (g' ≫ e.π.app l) x ∈ Vl := hcomm ▸ hx
      simp only [Vl, Opens.mem_iSup] at hx'
      obtain ⟨y, hy⟩ := hx'
      have hy' : e.π.app (k y.1) (g' x) ∈ V y.1 := hw y (g' x) ▸ hy
      refine Set.disjoint_left.mp (hVdisj y.1) hy' ⟨pullback.snd (c.π.app i) p x, ?_⟩
      have hg' : g' ≫ φ = pullback.snd (c.π.app i) p ≫ g := pullback.lift_snd _ _ _
      exact congr($hg'.symm x))
  obtain ⟨r, rm, rn, hr⟩ := IsCofiltered.cospan fm fn
  refine ⟨r.left, r.hom, ?_⟩
  change IsClosedImmersion (gk r)
  have : IsImmersion (gk r) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsImmersion) (sg r).flip ‹_›
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  let Vr := E.map rm ⁻¹ᵁ E.map fm ⁻¹ᵁ Vl
  have hcov : (Vr : Set ↥(E.obj r)) ∪ pullback.snd (D.map r.hom) q ⁻¹' (W : Set Q) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    rcases (show E.map rm x ∈ E.map fm ⁻¹ᵁ (Vl ⊔ Wl) from hm ▸ trivial) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have : E.map rm ≫ E.map fm ≫ pullback.snd (D.map l.hom) q = pullback.snd (D.map r.hom) q := by
        simp [E]
      rw [← this]
      exact h
  have hdis : Disjoint (Vr : Set ↥(E.obj r)) (Set.range (gk r)) := by
    rw [Set.disjoint_left]
    rintro _ hV' ⟨x, rfl⟩
    have hcomm : (baseDiagram D p).map rn ≫ (baseDiagram D p).map fn ≫ gk l =
        gk r ≫ E.map rm ≫ E.map fm := by
      rw [← Functor.map_comp, ← Functor.map_comp_assoc, hr]
      apply pullback.hom_ext <;> simp [gk, E]
    have hx : (baseDiagram D p).map rn x ∈ (baseDiagram D p).map fn ⁻¹ᵁ gk l ⁻¹ᵁ Vl :=
      (show ((baseDiagram D p).map rn ≫ (baseDiagram D p).map fn ≫ gk l) x ∈ Vl by
        rw [hcomm]; exact hV')
    exact (hn hx :)
  have hrange : (Set.range (gk r))ᶜ =
      (pullback.snd (D.map r.hom) q ⁻¹' closure (Set.range g))ᶜ ∪ (Vr : Set ↥(E.obj r)) := by
    rw [range_of_isPullback (sg r)]
    ext x
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_union, SetLike.mem_coe]
    constructor
    · intro hx
      by_cases hxc : pullback.snd (D.map r.hom) q x ∈ closure (Set.range g)
      · refine Or.inr ((Set.eq_univ_iff_forall.mp hcov x).resolve_right fun hW => hx ?_)
        have : pullback.snd (D.map r.hom) q x ∈ coborder (Set.range g) := hW
        rw [← closure_inter_coborder (s := Set.range g)]
        exact ⟨hxc, this⟩
      · exact Or.inl hxc
    · rintro (hx | hx) hxg
      · exact hx (subset_closure hxg)
      · exact Set.disjoint_left.mp hdis hx ((range_of_isPullback (sg r)).ge hxg)
  rw [← isOpen_compl_iff, hrange]
  exact ((isClosed_closure.preimage (Scheme.Hom.continuous _)).isOpen_compl).union Vr.isOpen

end GLCoherent
