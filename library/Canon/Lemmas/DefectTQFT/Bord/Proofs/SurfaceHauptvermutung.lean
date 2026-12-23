/-
Homeomorphisms of three-manifolds that are piecewise linear along surfaces.
-/
import Canon.Bridge.Proofs.PL.Basic
import Canon.Lemmas.DefectTQFT.Bord.ImageSubcomplex
import Canon.Lemmas.DefectTQFT.Bord.Proofs.CutOrientation
import Canon.Lemmas.DefectTQFT.PL.InverseSelection
import Canon.Lemmas.PL.Proofs.BoundaryHauptvermutung
import Canon.Lemmas.PL.Proofs.PolyhedronOrientation
import Canon.Lemmas.Topology.CutOpenDescent

/-!
# The Hauptvermutung along surfaces

A homeomorphism of oriented three-manifolds that is piecewise linear on a surface complex can be
replaced by a piecewise linear one that is equal to it there and goes to the same sides.

## Main results

* `DefectTQFT.StratifiedComplex.exists_piecewiseLinear_of_subcomplex`
-/

open Set Topology

noncomputable section

namespace PL

variable {V W : Type*} {R : Set (Finset V)} {R' : Set (Finset W)} [Fintype (Side R)]
  [Fintype (Side R')]

variable (R) in
/-- Finitely many affine maps take the collapses of the points of the complex cut open back. -/
theorem exists_affineMap_collapse_eq :
    ∃ S : Finset ((V → ℝ) →ᵃ[ℝ] (Side R → ℝ)), ∀ y ∈ cutSpace R, ∃ s ∈ S, s (collapse R y) = y := by
  classical
  have h (c : Finset (Side R)) : ∃ s : (V → ℝ) →ᵃ[ℝ] (Side R → ℝ), ∀ y ∈ cutSpace R,
      (Finset.univ.filter fun a => y a ≠ 0) = c → s (collapse R y) = y := by
    by_cases hc : ∀ a ∈ c, ∀ b ∈ c, a ≤ b ∨ b ≤ a
    swap
    · refine ⟨0, fun y hy hyc => absurd (fun a ha b hb => ?_) hc⟩
      subst hyc
      exact (mem_cutSpace.1 hy).2.2 a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
    have hC {y : Side R → ℝ} (hy : y ∈ stdSimplex ℝ (Side R) ∩ {y | ∀ a ∉ c, y a = 0}) :
        y ∈ cutSpace R ∧ ∀ a, y a ≠ 0 → a ∈ c :=
      have h0 (a : Side R) (ha : y a ≠ 0) : a ∈ c := by_contra fun h => ha (hy.2 a h)
      ⟨mem_cutSpace.2 ⟨hy.1.1, hy.1.2, fun a b ha hb => hc a (h0 a ha) b (h0 b hb)⟩, h0⟩
    obtain ⟨s, hs⟩ := DefectTQFT.exists_affine_leftInverse (collapse R).toAffineMap
      (C := stdSimplex ℝ (Side R) ∩ {y | ∀ a ∉ c, y a = 0})
      ((convex_stdSimplex ℝ _).inter fun x hx y hy r r' _ _ _ a ha => by simp [hx a ha, hy a ha])
      fun y hy y' hy' e => by
        obtain ⟨a, ha⟩ := exists_isTop (hC hy).1
        obtain ⟨a', ha'⟩ := exists_isTop (hC hy').1
        have e : collapse R y = collapse R y' := e
        have haa : a.face = a'.face := Finset.ext fun v => by
          rw [← collapse_ne_zero_iff (hC hy).1 ha, e, collapse_ne_zero_iff (hC hy').1 ha']
        refine eq_of_collapse_eq (hC hy).1 (hC hy').1 ha ?_ e
        rcases hc a ((hC hy).2 a ha.1) a' ((hC hy').2 a' ha'.1) with h | h
        · rwa [Side.eq_of_le h le_rfl haa]
        · rwa [Side.eq_of_le le_rfl h haa]
    refine ⟨s, fun y hy hyc => hs y ⟨⟨(mem_cutSpace.1 hy).1, (mem_cutSpace.1 hy).2.1⟩, ?_⟩⟩
    intro a ha
    subst hyc
    simpa using ha
  choose s hs using h
  exact ⟨Finset.univ.image s, fun y hy => ⟨_, Finset.mem_image_of_mem s (Finset.mem_univ _),
    hs _ y hy rfl⟩⟩

/-- A homeomorphism of complexes cut open that is piecewise affine on the boundary agrees there with
a piecewise affine one. -/
theorem exists_homeomorph_cutSpace {V W : Type} {R : Set (Finset V)} {R' : Set (Finset W)}
    [Fintype (Side R)] [Fintype (Side R')] [DecidableEq (Side R)]
    (hX : Canon.IsPLManifoldSet 3 (cutSpace R)) {o : (Fin 4 → Side R → ℝ) → ℤˣ}
    (ho : IsCoherentSign (chainComplex (Side R)) o) (G : cutSpace R ≃ₜ cutSpace R')
    (hG : ∀ y : Canon.plBoundary 3 (cutSpace R), IsAffineSelectionAt Subtype.val
      (fun y : Canon.plBoundary 3 (cutSpace R) => (G ⟨y, y.2.1⟩ : Side R' → ℝ)) y) :
    ∃ q : cutSpace R ≃ₜ cutSpace R', (∃ S : Finset ((Side R → ℝ) →ᵃ[ℝ] (Side R' → ℝ)),
      ∀ y, ∃ s ∈ S, (q y : Side R' → ℝ) = s y) ∧
        ∀ y : cutSpace R, (y : Side R → ℝ) ∈ Canon.plBoundary 3 (cutSpace R) → q y = G y := by
  classical
  have e := space_chainComplex_side (R := R)
  have e' := space_chainComplex_side (R := R')
  have hX' : Canon.IsPLManifoldSet 3 (chainComplex (Side R)).space := by rwa [e]
  obtain ⟨μ⟩ := ho.nonempty_rOrientation (finite_faces_chainComplex _) hX'
  let f (y : Side R → ℝ) : Side R' → ℝ := if h : y ∈ cutSpace R then G ⟨y, h⟩ else 0
  have hf (y : cutSpace R) : f y = G y := dif_pos y.2
  obtain ⟨q, hq, hqf⟩ := exists_bijOn_eqOn_plBoundary (finite_faces_chainComplex _)
    (finite_faces_chainComplex (Side R')) hX' μ
    ((Homeomorph.setCongr e).trans (G.trans (Homeomorph.setCongr e'.symm))) (f := f)
    (by
      have hfG : (fun y : Canon.plBoundary 3 (cutSpace R) => f y) =
          fun y : Canon.plBoundary 3 (cutSpace R) => (G ⟨y, y.2.1⟩ : Side R' → ℝ) :=
        funext fun y => hf ⟨y, y.2.1⟩
      rw [e, isPiecewiseAffineOn_iff_forall_isAffineSelectionAt, hfG,
        continuousOn_iff_continuous_domRestrict]
      exact ⟨(continuous_subtype_val.comp (G.continuous.comp
        (continuous_subtype_val.subtype_mk fun y => y.2.1))).congr fun y => (congrFun hfG y).symm,
          hG⟩)
    fun x _ => (hf ⟨x, e ▸ x.2⟩).symm
  rw [e, e'] at hq
  rw [e] at hqf
  have hc : Continuous hq.bijOn.equiv := hq.isPiecewiseAffineOn.1.domRestrict.subtype_mk _
  refine ⟨hc.homeoOfEquivCompactToT2, ?_, fun y hy => Subtype.ext ((hqf hy).trans (hf y))⟩
  choose U hU S hS using ((isPiecewiseAffineOn_iff_forall_isAffineSelectionAt q).1
    hq.isPiecewiseAffineOn).2
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  refine ⟨t.biUnion S, fun y => ?_⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht.superset (mem_univ y))
  obtain ⟨s, hs, h⟩ := hS z y hyz
  exact ⟨s, Finset.mem_biUnion.2 ⟨z, hz, hs⟩, h⟩

end PL

namespace DefectTQFT.StratifiedComplex

open PL

universe u

variable {L : Fin 4 → Type u} {P Q : StratifiedComplex L 0} {A : Set (Finset ℕ)}

/-- A three-manifold that is cut open along a surface complex has points over all points. -/
theorem surjective_uncut (hP : ∀ x : P.Space,
    ∃ e : OpenPartialHomeomorph P.Space (EuclideanHalfSpace 3), x ∈ e.source)
    (hA : P.IsSurfaceComplex A) [Fintype (Side (P.faces \ A))] :
    Function.Surjective (uncut sdiff_subset : cutSpace (P.faces \ A) → P.Space) := by
  classical
  intro x
  have : Finite P.faces := P.finite_faces
  have := Fintype.ofFinite (Side P.faces)
  obtain ⟨T, hT⟩ := exists_face_eq x.2.2.2.1
  obtain ⟨t, ht, -⟩ := (isChainManifold hP).exists_mem T ∅ (Finset.notMem_empty T) (by simp)
  obtain ⟨-, -, hch⟩ := mem_chainLink.1 ht
  obtain ⟨w, hw, hw4⟩ := Finset.mem_image.1
    ((image_card_face ht).symm ▸ Finset.mem_Icc.2 ⟨by norm_num, le_rfl⟩ : 4 ∈ _)
  have hTw : T.face ⊆ w.face := by
    rcases hch T (Finset.mem_insert_self T t) w hw with h | h
    · exact h.1
    · exact (Finset.eq_of_subset_of_card_le h.1 (hw4 ▸ card_face_le T)).ge
  let a : Side (P.faces \ A) := Side.of (s := P.support x.1)
    ⟨face_mem w, fun h => by have := hA.card_le_three _ h; omega⟩ (hT ▸ hTw)
    (nonempty_of_mem_faces x.2.2.2.1)
  have hx (v : ℕ) : x.1 v ≠ 0 ↔ v ∈ a.face := by
    show _ ↔ v ∈ P.support x.1
    rw [support, Finset.mem_filter]
    exact ⟨fun h => ⟨not_not.1 fun h' => h (x.2.2.1 v h'), h⟩, And.right⟩
  have h1 : ∑ v ∈ a.face, x.1 v = 1 := x.2.2.2.2 ▸ Finset.sum_subset (Finset.filter_subset _ _)
    fun v _ hv => not_not.1 fun h => hv ((hx v).1 h)
  obtain ⟨y, hy, -, hyx⟩ := exists_collapse_eq x.2.1 h1 hx
  exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

/-- **The Hauptvermutung relative to a surface complex.**  A homeomorphism of oriented
three-manifolds that is piecewise linear on a surface complex, which contains the boundary, agrees
there with a piecewise linear one that goes to the same sides. -/
theorem exists_piecewiseLinear_of_subcomplex (g : P.Space ≃ₜ Q.Space) (hA : P.IsSurfaceComplex A)
    (hP : ∀ x : P.Space, ∃ e : OpenPartialHomeomorph P.Space (EuclideanHalfSpace 3), x ∈ e.source)
    (hint : ∀ x : P.Space, P.support x.1 ∉ A →
      ∃ e : OpenPartialHomeomorph P.Space (EuclideanSpace ℝ (Fin 3)), x ∈ e.source)
    (htwo : ∀ f ∈ P.faces, f.card = 3 → f ∉ A → P.HasTwoCofaces f)
    (hg : IsPLOn g {x | P.support x.1 ∈ A}) :
    ∃ e : P.Space ≃ₜ Q.Space, (∀ x, IsPLAt e x) ∧ (∀ x, P.support x.1 ∈ A → e x = g x) ∧
      SameSides {x | P.support x.1 ∈ A} g e := by
  classical
  obtain ⟨Q', C, B, -, hC, hC', hgB⟩ :=
    exists_image_subcomplex g hA.mem_of_subset hg
  have : Finite P.faces := P.finite_faces
  have : Finite Q'.faces := Q'.finite_faces
  have : Finite ↥(P.faces \ A) := Finite.Set.subset P.faces sdiff_subset
  have : Finite ↥(Q'.faces \ B) := Finite.Set.subset Q'.faces sdiff_subset
  have := Fintype.ofFinite (Side (P.faces \ A))
  have := Fintype.ofFinite (Side (Q'.faces \ B))
  have h := isCutOpen_uncut (P := P) (R := P.faces \ A) sdiff_subset
  have hR (x : P.Space) : P.support x.1 ∈ P.faces \ A ↔ P.support x.1 ∉ A :=
    and_iff_right x.2.2.2.1
  have hgR (x : P.Space) : g x ∈ (g '' {x | P.support x.1 ∈ A})ᶜ ↔
      x ∈ {x : P.Space | P.support x.1 ∈ P.faces \ A} := by
    rw [mem_compl_iff, g.injective.mem_set_image]
    exact (hR x).symm
  have h' := (isCutOpen_uncut (P := Q') (R := Q'.faces \ B) sdiff_subset).comp_homeomorph C
    (R' := (g '' {x | P.support x.1 ∈ A})ᶜ) fun y => by
      obtain ⟨x, hx⟩ := g.surjective (C y)
      rw [← hx, hgR]
      refine (hR x).trans ?_
      rw [← hgB, hx, C.symm_apply_apply]
      exact (and_iff_right y.2.2.2.1).symm
  obtain ⟨G, hG, -⟩ := h.existsUnique_homeomorph h' g hgR
  replace hG := congrFun hG
  obtain ⟨o, ho⟩ := exists_isCoherentSign_cutSpace hP (R := P.faces \ A) sdiff_subset
    fun f hf h3 => htwo f hf.1 h3 hf.2
  have hbd := mem_plBoundary_cutSpace_iff hP hint hA
  obtain ⟨T, hT⟩ := exists_affineMap_collapse_eq (P.faces \ A)
  obtain ⟨T', hT'⟩ := exists_affineMap_collapse_eq (Q'.faces \ B)
  have hval : Continuous fun y : Canon.plBoundary 3 (cutSpace (P.faces \ A)) =>
      (⟨y, y.2.1⟩ : cutSpace (P.faces \ A)) := continuous_subtype_val.subtype_mk _
  obtain ⟨q, ⟨S, hS⟩, hq⟩ := exists_homeomorph_cutSpace (isPLManifoldSet_cutSpace hP hint hA) ho G
    fun y => by
      let π (y : Canon.plBoundary 3 (cutSpace (P.faces \ A))) :
          {x : P.Space // P.support x.1 ∈ A} := ⟨uncut sdiff_subset ⟨y, y.2.1⟩, (hbd _).1 y.2⟩
      have hπ : Continuous π := (h.isProperMap.continuous.comp hval).subtype_mk _
      have hgπ : Continuous fun y => g (π y) := g.continuous.comp (continuous_subtype_val.comp hπ)
      have h1 : IsAffineSelectionAt Subtype.val (fun y => (g (π y)).1) y :=
        (hg (π y)).comp (isAffineSelectionAt_of_eventually_eq_affine
          (collapse (P.faces \ A)).toAffineMap (.of_forall fun _ => rfl)) hπ.continuousAt
      have h2 : IsAffineSelectionAt Subtype.val (fun y => (C.symm (g (π y))).1) y :=
        IsAffineSelectionAt.comp (f' := fun y => g (π y)) (hC' _) h1 hgπ.continuousAt
      refine IsAffineSelectionAt.comp (κ := fun z : cutSpace (Q'.faces \ B) => collapse _ z.1)
        (f' := fun y : Canon.plBoundary 3 (cutSpace (P.faces \ A)) => G ⟨y, y.2.1⟩)
        (g := Subtype.val) ⟨univ, Filter.univ_mem, T', fun z _ => ?_⟩
        (h2.congr_of_eventuallyEq (.of_forall fun y => ?_)) (G.continuous.comp hval).continuousAt
      · obtain ⟨s, hs, hz⟩ := hT' z z.2
        exact ⟨s, hs, hz.symm⟩
      · exact congrArg Subtype.val (C.symm_apply_eq.2 (hG _).symm).symm
  obtain ⟨e, he, heg, hside⟩ := h.exists_homeomorph_of_eqOn h' (surjective_uncut hP hA) g hgR hG
    fun y hy => hq y ((hbd y).2 (not_not.1 fun h => hy ((hR _).2 h)))
  refine ⟨e, fun x => ?_, fun x hx => heg x fun h => h.2 hx, fun x hx U hU => ?_⟩
  · have h1 : IsAffineSelectionAt Subtype.val (fun x => (C.symm (e x)).1) x := by
      refine ⟨univ, Filter.univ_mem, Finset.image₂ (fun s t => (collapse _).toAffineMap.comp
        (s.comp t)) S T, fun x _ => ?_⟩
      obtain ⟨y, rfl⟩ := surjective_uncut hP hA x
      obtain ⟨s, hs, hy⟩ := hS y
      obtain ⟨t, ht, hty⟩ := hT y y.2
      refine ⟨_, Finset.mem_image₂_of_mem hs ht, ?_⟩
      exact (congrArg Subtype.val (C.symm_apply_eq.2 (he y))).trans
        (congrArg (collapse _) (hy.trans (congrArg s hty.symm)))
    have h2 := IsAffineSelectionAt.comp (f' := fun x => C.symm (e x)) (hC _) h1
      (C.symm.continuous.comp e.continuous).continuousAt
    exact h2.congr_of_eventuallyEq (.of_forall fun y => congrArg Subtype.val
      (C.apply_symm_apply (e y)).symm)
  · filter_upwards [hside x (fun h => h.2 hx) U hU] with y hy hyA
    exact hy ((hR y).2 hyA)

end DefectTQFT.StratifiedComplex
