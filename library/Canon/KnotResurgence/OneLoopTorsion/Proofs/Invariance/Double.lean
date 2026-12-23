/-
The double of a triangulated space along a full subcomplex.
-/
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.Triangulation.GeometricComplex
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.FlagSubdivision
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Carried

/-!
# The double of a triangulated space

Two copies of a space glued along a closed subset, with the fold map onto the space.  If the subset
is the union of the simplices of a full subcomplex, the two copies of the triangulation form a
triangulation of the double, with monotone numberings of the vertices.  One barycentric subdivision
makes every subcomplex full.  If the subset has a collar and its complement is a manifold, the
double is a manifold; no chart of the subset is needed.

## Main definitions

* `SpineCalculus.Double`: the double along a subset, with `incl₁`, `incl₂` and `fold`.

## Main results

* `SpineCalculus.Double.nonempty_chartedSpace`: the double along a collared subset is a manifold.
* `SpineCalculus.exists_subdivision_full`: the subdivision in which subcomplexes are full.
* `SpineCalculus.Double.exists_triangulation`: the doubled triangulation.
-/

open Set Function Topology

noncomputable section

namespace SpineCalculus

variable {X : Type*} [TopologicalSpace X]

/-- Two copies of a space glued along a subset. -/
abbrev Double (B : Set X) : Type _ := Quotient (GluedCopies.setoid B)

namespace Double

variable (B : Set X)

/-- The first copy of the space in the double. -/
def incl₁ : C(X, Double B) :=
  ⟨fun x => Quotient.mk _ (Sum.inl x), continuous_quotient_mk'.comp continuous_inl⟩

/-- The second copy of the space in the double. -/
def incl₂ : C(X, Double B) :=
  ⟨fun x => Quotient.mk _ (Sum.inr x), continuous_quotient_mk'.comp continuous_inr⟩

/-- The fold of the double onto the space. -/
def fold : C(Double B, X) where
  toFun := Quotient.lift (Sum.elim id id) fun _ _ h => h.elim (congrArg _) And.left
  continuous_toFun := (continuous_id.sumElim continuous_id).quotient_lift _

/-- The fold is the identity on the first copy. -/
theorem fold_incl₁ (x : X) : fold B (incl₁ B x) = x := rfl

/-- The fold is the identity on the second copy. -/
theorem fold_incl₂ (x : X) : fold B (incl₂ B x) = x := rfl

/-- The two copies of a point agree exactly on the subset. -/
theorem incl₁_eq_incl₂_iff {x y : X} : incl₁ B x = incl₂ B y ↔ x = y ∧ x ∈ B :=
  GluedCopies.mk_inl_eq_mk_inr_iff

/-- The double of a compact space is compact. -/
theorem compactSpace [CompactSpace X] : CompactSpace (Double B) := Quotient.compactSpace

variable {B}

/-- The double of a Hausdorff space along a closed subset is Hausdorff. -/
theorem t2Space [T2Space X] (hB : IsClosed B) : T2Space (Double B) := by
  obtain ⟨h₁, h₂, hc, hj⟩ := GluedCopies.isGlued_quotient hB
  exact GluedCopies.t2Space h₁ h₂ hc fun x y h => ((hj x y).1 h).1

/-- **The double along a collared subset is a manifold**, when the complement is one. -/
theorem nonempty_chartedSpace (hB : IsClosed B)
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥Bᶜ] (c : ↥B × ↥(Ico (0 : ℝ) 1) → X)
    (hc : IsOpenEmbedding c) (hc0 : ∀ b, c (b, ⟨0, by simp⟩) = b) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Double B)) := by
  obtain ⟨h₁, h₂, hcov, hj⟩ := GluedCopies.isGlued_quotient hB
  have hcB : ∀ z, c z ∈ B → (z.2 : ℝ) = 0 := fun z hz => by
    have := hc.injective ((hc0 ⟨_, hz⟩) : c (_, _) = c z)
    rw [← this]
  suffices h : ∀ p : Double B, ∃ ψ : OpenPartialHomeomorph (Double B) (EuclideanSpace ℝ (Fin 3)),
      p ∈ ψ.source by
    choose ψ hψ using h
    exact ⟨⟨range ψ, ψ, hψ, mem_range_self⟩⟩
  intro p
  by_cases hp : fold B p ∈ B
  swap
  · -- off the glued subset the copies are open
    have key : ∀ j : X → Double B, IsOpenEmbedding (j ∘ ((↑) : ↥Bᶜ → X)) →
        ∀ x : ↥Bᶜ, ∃ ψ : OpenPartialHomeomorph (Double B) (EuclideanSpace ℝ (Fin 3)),
          j x ∈ ψ.source := fun j hj x => by
      have : Nonempty ↥Bᶜ := ⟨x⟩
      refine ⟨hj.toOpenPartialHomeomorph.symm.trans (chartAt _ x), ?_, ?_⟩
      · simp [comp_def]
      · show hj.toOpenPartialHomeomorph.symm ((j ∘ Subtype.val) x) ∈ (chartAt _ x).source
        rw [hj.toOpenPartialHomeomorph_left_inv]
        exact mem_chart_source _ x
    obtain ⟨x | x, rfl⟩ := Quotient.mk_surjective p
    · exact key _ (GluedCopies.isOpenEmbedding_comp_val h₁ h₂ hcov hj) ⟨x, hp⟩
    · exact key _ (GluedCopies.isOpenEmbedding_comp_val' h₁ h₂ hcov hj) ⟨x, hp⟩
  -- the two collars form an open product with the interval, and so does one collar without `B`
  let a : ↥B × ↥(Ioo (-1 : ℝ) 1) → X := fun z =>
    c (z.1, ⟨|(z.2 : ℝ)|, abs_nonneg _, abs_lt.2 z.2.2⟩)
  have ha : Continuous a := hc.continuous.comp <| continuous_fst.prodMk <|
    ((continuous_subtype_val.comp continuous_snd).abs).subtype_mk _
  let Ψ : ↥B × ↥(Ioo (-1 : ℝ) 1) → Double B := fun z =>
    if 0 ≤ (z.2 : ℝ) then incl₁ B (a z) else incl₂ B (a z)
  have hΨc : Continuous Ψ := by
    refine Continuous.if_le ((incl₁ B).continuous.comp ha) ((incl₂ B).continuous.comp ha)
      continuous_const (continuous_subtype_val.comp continuous_snd) fun z hz => ?_
    have hz' : (⟨|(z.2 : ℝ)|, abs_nonneg _, abs_lt.2 z.2.2⟩ : ↥(Ico (0 : ℝ) 1)) = ⟨0, by simp⟩ :=
      Subtype.ext (by simp [← (hz : (0 : ℝ) = z.2)])
    have haz : a z = z.1 := by simp only [a, hz', hc0]
    exact (incl₁_eq_incl₂_iff B).2 ⟨rfl, by rw [haz]; exact z.1.2⟩
  have ha' : ∀ z w, a z = a w → z.1 = w.1 ∧ |(z.2 : ℝ)| = |(w.2 : ℝ)| := fun z w h =>
    have h' : ((z.1, ⟨|(z.2 : ℝ)|, abs_nonneg _, abs_lt.2 z.2.2⟩) : ↥B × ↥(Ico (0 : ℝ) 1)) =
        (w.1, ⟨|(w.2 : ℝ)|, abs_nonneg _, abs_lt.2 w.2.2⟩) := hc.injective h
    ⟨(Prod.ext_iff.1 h').1, congrArg Subtype.val (Prod.ext_iff.1 h').2⟩
  have hΨi : Injective Ψ := by
    intro z w h
    have hfold : a z = a w := by
      have := congrArg (fold B) h
      simp only [Ψ, apply_ite (fold B), fold_incl₁, fold_incl₂, ite_self] at this
      exact this
    obtain ⟨h1, h2⟩ := ha' z w hfold
    refine Prod.ext h1 (Subtype.ext ?_)
    rcases le_or_gt 0 (z.2 : ℝ) with hz | hz <;> rcases le_or_gt 0 (w.2 : ℝ) with hw | hw
    · rwa [abs_of_nonneg hz, abs_of_nonneg hw] at h2
    · simp only [Ψ, if_pos hz, if_neg hw.not_ge] at h
      have := hcB _ ((incl₁_eq_incl₂_iff B).1 h).2
      simp only [abs_eq_zero] at this
      exact absurd (h2 ▸ abs_eq_zero.2 this) (abs_ne_zero.2 hw.ne)
    · simp only [Ψ, if_neg hz.not_ge, if_pos hw] at h
      have := hcB _ ((incl₁_eq_incl₂_iff B).1 h.symm).2
      simp only [abs_eq_zero] at this
      exact absurd (h2.trans (abs_eq_zero.2 this)) (abs_ne_zero.2 hz.ne)
    · rw [abs_of_neg hz, abs_of_neg hw] at h2
      linarith
  have hΨo : IsOpenMap Ψ := by
    intro U hU
    let up : ↥B × ↥(Ico (0 : ℝ) 1) → ↥B × ↥(Ioo (-1 : ℝ) 1) := fun q =>
      (q.1, ⟨q.2, by linarith [q.2.2.1], q.2.2.2⟩)
    let down : ↥B × ↥(Ico (0 : ℝ) 1) → ↥B × ↥(Ioo (-1 : ℝ) 1) := fun q =>
      (q.1, ⟨-q.2, by linarith [q.2.2.2], by linarith [q.2.2.1]⟩)
    have hval : Continuous fun q : ↥B × ↥(Ico (0 : ℝ) 1) => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hup : Continuous up := continuous_fst.prodMk (hval.subtype_mk _)
    have hdown : Continuous down := continuous_fst.prodMk (hval.neg.subtype_mk _)
    have hau : ∀ q, a (up q) = c q := fun q => congrArg c (Prod.ext rfl (Subtype.ext
      (abs_of_nonneg q.2.2.1)))
    have had : ∀ q, a (down q) = c q := fun q => congrArg c (Prod.ext rfl (Subtype.ext
      (by simp [down, abs_of_nonneg q.2.2.1])))
    have hsec₁ : ∀ q, Ψ (up q) = incl₁ B (c q) := fun q => by
      simp only [Ψ, hau, up, if_pos q.2.2.1]
    have hsec₂ : ∀ q, Ψ (down q) = incl₂ B (c q) := fun q => by
      rcases q.2.2.1.eq_or_lt with h | h
      · show (if 0 ≤ -(q.2 : ℝ) then incl₁ B (a (down q)) else incl₂ B (a (down q))) = _
        rw [had, ← h, neg_zero, if_pos le_rfl]
        refine (incl₁_eq_incl₂_iff B).2 ⟨rfl, ?_⟩
        have : q.2 = ⟨0, by simp⟩ := Subtype.ext h.symm
        rw [show q = (q.1, q.2) from rfl, this, hc0]
        exact q.1.2
      · simp only [Ψ, had, down, Left.nonneg_neg_iff, if_neg h.not_ge]
    have hmem : ∀ z, ∃ q, c q = a z := fun z => ⟨_, rfl⟩
    rw [isQuotientMap_quotient_mk'.isOpen_preimage.symm, isOpen_sum_iff]
    constructor
    · convert hc.isOpenMap _ (hU.preimage hup) using 1
      ext x
      constructor
      · rintro ⟨z, hz, hzx⟩
        obtain ⟨q, hq⟩ := hmem z
        have hx : c q = x := by
          have := congrArg (fold B) hzx
          simp only [Ψ, apply_ite (fold B), fold_incl₁, fold_incl₂, ite_self, ← hq] at this
          exact this.trans rfl
        refine ⟨q, ?_, hx⟩
        show up q ∈ U
        rw [hΨi ((hsec₁ q).trans (show incl₁ B (c q) = Ψ z by rw [hx, hzx]; rfl))]
        exact hz
      · rintro ⟨q, hq, rfl⟩
        exact ⟨up q, hq, hsec₁ q⟩
    · convert hc.isOpenMap _ (hU.preimage hdown) using 1
      ext x
      constructor
      · rintro ⟨z, hz, hzx⟩
        obtain ⟨q, hq⟩ := hmem z
        have hx : c q = x := by
          have := congrArg (fold B) hzx
          simp only [Ψ, apply_ite (fold B), fold_incl₁, fold_incl₂, ite_self, ← hq] at this
          exact this.trans rfl
        refine ⟨q, ?_, hx⟩
        show down q ∈ U
        rw [hΨi ((hsec₂ q).trans (show incl₂ B (c q) = Ψ z by rw [hx, hzx]; rfl))]
        exact hz
      · rintro ⟨q, hq, rfl⟩
        exact ⟨down q, hq, hsec₂ q⟩
  have hΨ : IsOpenEmbedding Ψ := .of_continuous_injective_isOpenMap hΨc hΨi hΨo
  let half : ↥B × ↥(Ioo (-1 : ℝ) 1) → ↥B × ↥(Ico (0 : ℝ) 1) := fun z =>
    (z.1, ⟨((z.2 : ℝ) + 1) / 2, by linarith [z.2.2.1], by linarith [z.2.2.2]⟩)
  have hhalf : IsOpenEmbedding half := by
    refine IsOpenEmbedding.prodMap (f := id) (g := fun t : ↥(Ioo (-1 : ℝ) 1) =>
      (⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩ : ↥(Ico (0 : ℝ) 1)))
      .id ?_
    refine .of_continuous_injective_isOpenMap
      (((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _)
      (fun s t h => Subtype.ext (by
        have : ((s : ℝ) + 1) / 2 = ((t : ℝ) + 1) / 2 := congrArg Subtype.val h
        linarith)) fun U hU => ?_
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    refine isOpen_induced_iff.2
      ⟨(fun r : ℝ => 2 * r - 1) ⁻¹' (V ∩ Ioo (-1) 1),
        (hV.inter isOpen_Ioo).preimage (by fun_prop), ?_⟩
    ext s
    constructor
    · rintro ⟨hsV, hs⟩
      exact ⟨⟨_, hs⟩, hsV, Subtype.ext (by show (2 * (s : ℝ) - 1 + 1) / 2 = _; ring)⟩
    · rintro ⟨t, ht, rfl⟩
      have e : 2 * (((t : ℝ) + 1) / 2) - 1 = t := by ring
      exact ⟨by simpa only [e, mem_preimage] using ht, by simpa only [e] using t.2⟩
  let θ : ↥B × ↥(Ioo (-1 : ℝ) 1) → ↥Bᶜ := fun z => ⟨c (half z), fun h => by
    have := hcB _ h
    simp only [half] at this
    linarith [z.2.2.1]⟩
  have hθ : IsOpenEmbedding θ :=
    IsOpenEmbedding.of_comp θ hB.isOpen_compl.isOpenEmbedding_subtypeVal (hc.comp hhalf)
  let z₀ : ↥B × ↥(Ioo (-1 : ℝ) 1) := (⟨fold B p, hp⟩, ⟨0, by norm_num, by norm_num⟩)
  have hz₀ : Ψ z₀ = p := by
    have : a z₀ = fold B p := by
      simp only [a, z₀, abs_zero]
      exact hc0 _
    simp only [Ψ, this, z₀, le_refl, if_pos]
    obtain ⟨x | x, rfl⟩ := Quotient.mk_surjective p
    · rfl
    · exact (incl₁_eq_incl₂_iff B).2 ⟨rfl, hp⟩
  have : Nonempty (↥B × ↥(Ioo (-1 : ℝ) 1)) := ⟨z₀⟩
  refine ⟨hΨ.toOpenPartialHomeomorph.symm.trans
    (hθ.toOpenPartialHomeomorph.trans (chartAt _ (θ z₀))), ?_, ?_⟩
  · simp [← hz₀]
  · rw [← hz₀, mem_preimage]
    simp only [OpenPartialHomeomorph.symm_symm]
    rw [hΨ.toOpenPartialHomeomorph_left_inv]
    exact ⟨mem_univ _, mem_chart_source _ (θ z₀)⟩

end Double

/-- A point of a triangulated space in a closed simplex has its coordinates in that closed face. -/
theorem toHomeomorph_mem_carrier_iff (T : TriangulationB X) {s : Finset (Fin T.numVertices)}
    {y} : T.toHomeomorph y ∈ T.carrier s ↔
      (y : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s :=
  T.toHomeomorph.injective.mem_set_image

/-- A vertex lies in the closed simplex of a set exactly when it belongs to it. -/
theorem vertex_mem_carrier_iff (T : TriangulationB X) {s : Finset (Fin T.numVertices)}
    {v : Fin T.numVertices} : T.vertex v ∈ T.carrier s ↔ v ∈ s := by
  rw [TriangulationB.vertex, toHomeomorph_mem_carrier_iff]
  refine ⟨fun h => by_contra fun hv => ?_, fun h => ?_⟩
  · have h0 := h.2 v hv
    rw [AbstractSimplicialComplex.coe_vertex] at h0
    simp at h0
  · rw [AbstractSimplicialComplex.coe_vertex]
    exact AbstractSimplicialComplex.single_mem_closedFace h

/-- A barycentre of a face lies in a union of closed simplices only with the whole face. -/
theorem carrier_subset_of_barycentre_mem (T : TriangulationB X) {A : Set X}
    (hA : ∀ x ∈ A, ∃ s ∈ T.faces, T.carrier s ⊆ A ∧ x ∈ T.carrier s)
    {t : Finset (Fin T.numVertices)} {y : ↥T.complex.stdRealization}
    (hy : (y : Fin T.numVertices → ℝ) = Canon.simplexBarycentre t) (h : T.toHomeomorph y ∈ A) :
    T.carrier t ⊆ A := by
  obtain ⟨u, -, huA, hu⟩ := hA _ h
  rw [toHomeomorph_mem_carrier_iff] at hu
  refine Subset.trans ?_ huA
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨q, AbstractSimplicialComplex.closedFace_mono (fun k hk => by_contra fun hku => ?_) hq,
    rfl⟩
  have := hu.2 k hku
  simp [hy, Canon.simplexBarycentre, hk, Finset.ne_empty_of_mem hk] at this

/-- **Subcomplexes are full after one barycentric subdivision.**  Every union of closed simplices
stays one, and contains each simplex of the subdivision whose vertices it contains. -/
theorem exists_subdivision_full (T : TriangulationB X) :
    ∃ T' : TriangulationB X, IsLinearSubdivision T T' ∧
      ∀ A : Set X, (∀ x ∈ A, ∃ s ∈ T.faces, T.carrier s ⊆ A ∧ x ∈ T.carrier s) →
        (∀ s ∈ T'.faces, (∀ v ∈ s, T'.vertex v ∈ A) → T'.carrier s ⊆ A) ∧
        ∀ x ∈ A, ∃ s ∈ T'.faces, T'.carrier s ⊆ A ∧ x ∈ T'.carrier s := by
  classical
  obtain ⟨N, F, C, e, -, hrange, hC, he⟩ := Canon.exists_chain_realization T.complex
  have hF : ∀ v, F v ∈ T.faces := fun v => by
    simpa using hrange.subset (mem_range_self v)
  let T' : TriangulationB X := TriangulationB.ofHomeomorph C (e.trans T.toHomeomorph)
  have hsub : ∀ s ∈ C.faces, ∃ v ∈ s, (∀ w ∈ s, F w ⊆ F v) ∧ T'.carrier s ⊆ T.carrier (F v) := by
    intro s hs
    obtain ⟨h1, h2⟩ := (hC s).1 hs
    obtain ⟨v, hv, hmax⟩ := Canon.exists_forall_subset_of_chain h1 h2
    refine ⟨v, hv, hmax, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨e x, ⟨?_, fun k hk => ?_⟩, rfl⟩
    · obtain ⟨u, -, hu⟩ := mem_iUnion₂.1 (e x).2
      exact hu.1
    · rw [show (e x : Fin T.numVertices → ℝ) = _ from he x, Finset.sum_apply]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : w ∈ s
      · simp [Canon.simplexBarycentre, show k ∉ F w from fun h => hk (hmax w hw h)]
      · simp [show (x : Fin N → ℝ) w = 0 from hx.2 w hw]
  have hcoords : ∀ y : T'.complex.stdRealization, Singular.coords T (T'.toHomeomorph y) =
      ∑ v, (y : Fin N → ℝ) v • Canon.simplexBarycentre (F v) := fun y =>
    (Singular.coords_toHomeomorph T _).trans (he y)
  refine ⟨T', fun y => ?_, fun A hA => ?_⟩
  · refine (hcoords y).trans (Finset.sum_congr rfl fun v _ => ?_)
    rw [TriangulationB.vertex, hcoords, AbstractSimplicialComplex.coe_vertex]
    simp [Pi.single_apply]
  have hfull : ∀ s ∈ T'.faces, (∀ v ∈ s, T'.vertex v ∈ A) → T'.carrier s ⊆ A := by
    intro s hs hsA
    obtain ⟨v, hv, -, h⟩ := hsub s hs
    refine h.trans (carrier_subset_of_barycentre_mem T hA (y := e (T'.complex.vertex v)) ?_
      (hsA v hv))
    refine (he _).trans ((Finset.sum_eq_single v (fun w _ hw => ?_) (by simp)).trans ?_) <;>
      simp [AbstractSimplicialComplex.vertex, *]
  refine ⟨hfull, fun x hx => ?_⟩
  -- the smallest simplex of the subdivision at a point of `A`
  obtain ⟨y, rfl⟩ := T'.toHomeomorph.surjective x
  obtain ⟨s₀, hs₀, hys⟩ := mem_iUnion₂.1 y.2
  let s := s₀.filter fun v => (y : Fin N → ℝ) v ≠ 0
  have hys' : (y : Fin N → ℝ) ∈ AbstractSimplicialComplex.closedFace s :=
    ⟨hys.1, fun v hv => by_contra fun h => by
      by_cases hvs : v ∈ s₀
      · exact hv (Finset.mem_filter.2 ⟨hvs, h⟩)
      · exact h (hys.2 v hvs)⟩
  have hsne : s.Nonempty := by
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hys.1.2.trans_ne one_ne_zero)
    exact ⟨v, Finset.mem_filter.2 ⟨by_contra fun h => hv (hys.2 v h), hv⟩⟩
  have hs : s ∈ C.faces := (C.isRelLowerSet_faces hs₀).2 (Finset.filter_subset _ _) hsne
  refine ⟨s, hs, ?_, y, hys', rfl⟩
  obtain ⟨v, hv, -, h⟩ := hsub s hs
  refine h.trans ?_
  obtain ⟨u, -, huA, hu⟩ := hA _ hx
  have hu' : (e y : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace u :=
    (toHomeomorph_mem_carrier_iff T).1 hu
  refine Subset.trans ?_ huA
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨q, AbstractSimplicialComplex.closedFace_mono (fun k hk => by_contra fun hku => ?_) hq,
    rfl⟩
  have h0 := hu'.2 k hku
  rw [show (e y : Fin T.numVertices → ℝ) = _ from he y, Finset.sum_apply] at h0
  simp only [Pi.smul_apply, smul_eq_mul] at h0
  rw [Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
    mul_nonneg (hys.1.1 w) (by simp only [Canon.simplexBarycentre]; split_ifs <;> positivity)] at h0
  simpa [Canon.simplexBarycentre, hk, Finset.ne_empty_of_mem hk, (Finset.mem_filter.1 hv).2]
    using h0 v (Finset.mem_univ v)

/-- **The double of a triangulation.**  For a full subcomplex with union `B`, monotone numberings
of the two copies of the vertices make a triangulation of the double whose simplices are those of
the copies; the numberings agree exactly on the vertices in `B`. -/
theorem Double.exists_triangulation [T2Space X] [CompactSpace X] (T : TriangulationB X)
    {B : Set X} (hB : IsClosed B)
    (hBT : ∀ x ∈ B, ∃ s ∈ T.faces, T.carrier s ⊆ B ∧ x ∈ T.carrier s)
    (hfull : ∀ s ∈ T.faces, (∀ v ∈ s, T.vertex v ∈ B) → T.carrier s ⊆ B) :
    ∃ (D : TriangulationB (Double B)) (ι₁ ι₂ : Fin T.numVertices ↪o Fin D.numVertices),
      (∀ v w, ι₁ v = ι₂ w ↔ v = w ∧ T.vertex v ∈ B) ∧
      (∀ k, (∃ v, ι₁ v = k) ∨ ∃ v, ι₂ v = k) ∧
      D.faces = (fun s => s.map ι₁.toEmbedding) '' T.faces ∪
        (fun s => s.map ι₂.toEmbedding) '' T.faces ∧
      (∀ (y : ↥T.complex.stdRealization) (z : ↥D.complex.stdRealization),
        (z : Fin D.numVertices → ℝ) = TriangulationB.extendZero ι₁.toEmbedding y →
        D.toHomeomorph z = Double.incl₁ B (T.toHomeomorph y)) ∧
      ∀ (y : ↥T.complex.stdRealization) (z : ↥D.complex.stdRealization),
        (z : Fin D.numVertices → ℝ) = TriangulationB.extendZero ι₂.toEmbedding y →
        D.toHomeomorph z = Double.incl₂ B (T.toHomeomorph y) := by
  classical
  have := Double.compactSpace B
  have := Double.t2Space hB
  let S : Finset (Fin T.numVertices ×ₗ Bool) :=
    Finset.univ.filter fun q => (ofLex q).2 = false ∨ T.vertex (ofLex q).1 ∉ B
  let o := (S.orderIsoOfFin rfl).symm
  let side : Fin T.numVertices → Bool := fun v => decide (T.vertex v ∉ B)
  let ι₁ : Fin T.numVertices ↪o Fin S.card := OrderEmbedding.ofStrictMono
    (fun v => o ⟨toLex (v, false), by simp [S]⟩)
    fun v w h => o.strictMono (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
  let ι₂ : Fin T.numVertices ↪o Fin S.card := OrderEmbedding.ofStrictMono
    (fun v => o ⟨toLex (v, side v), by
      by_cases hv : T.vertex v ∈ B <;> simp [S, side, hv]⟩)
    fun v w h => o.strictMono (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
  have hι : ∀ v w, ι₁ v = ι₂ w ↔ v = w ∧ T.vertex v ∈ B := by
    intro v w
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (toLex_inj.1 (congrArg Subtype.val (o.injective h)))
      obtain rfl : v = w := h1
      have h3 : false = side v := h2
      exact ⟨rfl, by simpa [side] using h3⟩
    · obtain ⟨rfl, hv⟩ := h
      exact congrArg o (Subtype.ext (by simp [side, hv]))
  have hcov : ∀ k, (∃ v, ι₁ v = k) ∨ ∃ v, ι₂ v = k := by
    intro k
    obtain ⟨⟨q, hq⟩, rfl⟩ := o.surjective k
    obtain ⟨⟨v, b⟩, rfl⟩ := toLex.surjective q
    cases b
    · exact Or.inl ⟨v, rfl⟩
    · have hv : T.vertex v ∉ B := by simpa [S] using hq
      exact Or.inr ⟨v, congrArg o (Subtype.ext (by simp [side, hv]))⟩
  let K : AbstractSimplicialComplex (Fin S.card) :=
    { faces := (fun s => s.map ι₁.toEmbedding) '' T.faces ∪
        (fun s => s.map ι₂.toEmbedding) '' T.faces
      isRelLowerSet_faces := fun {s} hs => by
        rcases hs with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;>
          refine ⟨(T.nonempty_of_mem s hs).map, fun t hts ht => ?_⟩ <;>
            obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 hts
        · exact Or.inl ⟨u, T.down_closed s hs u hu (Finset.map_nonempty.1 ht), rfl⟩
        · exact Or.inr ⟨u, T.down_closed s hs u hu (Finset.map_nonempty.1 ht), rfl⟩
      singleton_mem := fun k => by
        rcases hcov k with ⟨v, rfl⟩ | ⟨v, rfl⟩
        · exact Or.inl ⟨_, T.singleton_mem v, Finset.map_singleton _ _⟩
        · exact Or.inr ⟨_, T.singleton_mem v, Finset.map_singleton _ _⟩ }
  -- a point lies in `B` exactly when all its vertices do
  have hmem : ∀ y : ↥T.complex.stdRealization, T.toHomeomorph y ∈ B ↔
      ∀ v, (y : Fin T.numVertices → ℝ) v ≠ 0 → T.vertex v ∈ B := by
    intro y
    refine ⟨fun hy v hv => ?_, fun hy => ?_⟩
    · obtain ⟨s, -, hsB, hys⟩ := hBT _ hy
      rw [toHomeomorph_mem_carrier_iff] at hys
      exact hsB ((vertex_mem_carrier_iff T).2 (by_contra fun h => hv (hys.2 v h)))
    · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
      obtain ⟨v₀, -, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hys.1.2.trans_ne one_ne_zero)
      let t := s.filter fun v => (y : Fin T.numVertices → ℝ) v ≠ 0
      refine hfull t (T.down_closed s hs t (Finset.filter_subset _ _)
        ⟨v₀, Finset.mem_filter.2 ⟨by_contra fun h => hv₀ (hys.2 v₀ h), hv₀⟩⟩)
        (fun v hv => hy v (Finset.mem_filter.1 hv).2) ((toHomeomorph_mem_carrier_iff T).2
          ⟨hys.1, fun v hv => by_contra fun h => hv (Finset.mem_filter.2
            ⟨by_contra fun h' => h (hys.2 v h'), h⟩)⟩)
  have hmaps : ∀ (ι : Fin T.numVertices ↪o Fin S.card),
      (∀ s ∈ T.faces, s.map ι.toEmbedding ∈ K.faces) → ∀ x,
      TriangulationB.extendZero ι.toEmbedding (T.toHomeomorph.symm x) ∈ K.stdRealization := by
    intro ι hι x
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
    exact mem_iUnion₂.2 ⟨_, hι s hs,
      TriangulationB.extendZero_image_closedFace ι.toEmbedding s ▸ mem_image_of_mem _ hys⟩
  let g : X ⊕ X → K.stdRealization := Sum.elim
    (fun x => ⟨_, hmaps ι₁ (fun s hs => Or.inl ⟨s, hs, rfl⟩) x⟩)
    (fun x => ⟨_, hmaps ι₂ (fun s hs => Or.inr ⟨s, hs, rfl⟩) x⟩)
  have hg : Continuous g := by
    refine Continuous.sumElim ?_ ?_ <;>
    exact (((TriangulationB.continuous_extendZero _).comp continuous_subtype_val).comp
      T.toHomeomorph.symm.continuous).subtype_mk _
  have hsame : ∀ x ∈ B, g (Sum.inl x) = g (Sum.inr x) := by
    intro x hx
    refine Subtype.ext ?_
    show TriangulationB.extendZero _ _ = TriangulationB.extendZero _ _
    funext k
    unfold TriangulationB.extendZero
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : T.vertex v ∈ B
    · rw [show ι₁.toEmbedding v = ι₂.toEmbedding v from (hι v v).2 ⟨rfl, hv⟩]
    · rw [show (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) v = 0 from
        by_contra fun h => hv ((hmem _).1 (by rwa [T.toHomeomorph.apply_symm_apply]) v h)]
      simp
  let G : Double B → K.stdRealization := Quotient.lift g fun a b h => by
    rcases h with rfl | ⟨h, hB⟩
    · rfl
    rcases a with x | x <;> rcases b with y | y <;> obtain rfl : x = y := h
    exacts [rfl, hsame x hB, (hsame x hB).symm, rfl]
  have hGc : Continuous G := hg.quotient_lift _
  have hGb : Bijective G := by
    constructor
    · rintro p q h
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective p
      obtain ⟨b, rfl⟩ := Quotient.mk_surjective q
      have hh : ((g a : K.stdRealization) : Fin S.card → ℝ) = g b := congrArg Subtype.val h
      have hinj : ∀ (ι : Fin T.numVertices ↪o Fin S.card) (x y : X),
          TriangulationB.extendZero ι.toEmbedding (T.toHomeomorph.symm x) =
            TriangulationB.extendZero ι.toEmbedding (T.toHomeomorph.symm y) → x = y := by
        intro ι x y he
        refine T.toHomeomorph.symm.injective (Subtype.ext (funext fun v => ?_))
        have := congrFun he (ι.toEmbedding v)
        rwa [TriangulationB.extendZero_apply, TriangulationB.extendZero_apply] at this
      have hcross : ∀ x y : X, TriangulationB.extendZero ι₁.toEmbedding (T.toHomeomorph.symm x) =
          TriangulationB.extendZero ι₂.toEmbedding (T.toHomeomorph.symm y) → x = y ∧ x ∈ B := by
        intro x y he
        have h0 : ∀ v, (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) v ≠ 0 →
            T.vertex v ∈ B := fun v hv => by_contra fun hvB => hv <| by
          rw [← TriangulationB.extendZero_apply ι₁.toEmbedding
            (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) v, he,
            TriangulationB.extendZero_of_notMem]
          exact fun w hw => hvB ((hι v w).1 hw.symm).2
        have hx : x ∈ B := by simpa using (hmem _).2 h0
        refine ⟨?_, hx⟩
        exact hinj ι₂ x y ((congrArg Subtype.val (hsame x hx)).symm.trans he)
      rcases a with x | x <;> rcases b with y | y
      · rw [hinj _ x y hh]
      · exact Quotient.sound (Or.inr (hcross x y hh))
      · obtain ⟨rfl, hy⟩ := hcross y x hh.symm
        exact Quotient.sound (Or.inr ⟨rfl, hy⟩)
      · rw [hinj _ x y hh]
    · rintro ⟨z, hz⟩
      obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
      rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;>
        rw [← TriangulationB.extendZero_image_closedFace] at hzt <;>
          obtain ⟨y, hy, rfl⟩ := hzt
      · exact ⟨Double.incl₁ B (T.toHomeomorph ⟨y, mem_iUnion₂.2 ⟨s, hs, hy⟩⟩),
          Subtype.ext (by simp [G, g, Double.incl₁])⟩
      · exact ⟨Double.incl₂ B (T.toHomeomorph ⟨y, mem_iUnion₂.2 ⟨s, hs, hy⟩⟩),
          Subtype.ext (by simp [G, g, Double.incl₂])⟩
  let H : Double B ≃ₜ K.stdRealization :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hGb) hGc
  refine ⟨TriangulationB.ofHomeomorph K H.symm, ι₁, ι₂, hι, hcov, rfl, fun y z hz => ?_,
    fun y z hz => ?_⟩
  · refine H.symm_apply_eq.2 (Subtype.ext (hz.trans ?_))
    show _ = TriangulationB.extendZero _ _
    rw [T.toHomeomorph.symm_apply_apply]
  · refine H.symm_apply_eq.2 (Subtype.ext (hz.trans ?_))
    show _ = TriangulationB.extendZero _ _
    rw [T.toHomeomorph.symm_apply_apply]

end SpineCalculus

end
