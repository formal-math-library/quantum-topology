import Canon.CobordismLow.DimensionOne.Proofs.Open.ArcMap
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.TwoOutOfSix

/-!
# Simplices marked by margins

A condition on real numbers at each point of each simplex of a simplicial set, natural in the
simplices, open and with an interval of solutions at each point, gives the simplicial set of
simplices with a continuous solution.  Solutions extend from the boundary of a simplex, so
forgetting them is a trivial fibration.  A deformation which needs a margin, as zooming in at a
critical point does, is then natural on the marked simplices and proves a weak equivalence with
no Kan condition on the simplices themselves.

## Main definitions

* `CobordismLow.Sites.Margins`: such a condition; `Margins.marked`, `Margins.proj`: the marked
  simplices and their projection.

## Main results

* `CobordismLow.Sites.Margins.isWeakEquivalence_proj`.
* `CobordismLow.Sites.isWeakEquivalence_of_marked_deformation`: a map is a weak equivalence when
  after a weak equivalence the target deforms into it.
-/

open CategoryTheory Simplicial Opposite Set Filter
open CobordismLow.DimensionOne (BoundaryPoints boundaryPoint)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

/-- A condition on real numbers at the points of the simplices of a simplicial set: natural, open,
and at each point satisfied on a non-empty interval. -/
structure Margins (K : SSet.{0}) where
  /-- The number is allowed at the point of the simplex. -/
  Allows : ∀ ⦃L : SimplexCategoryᵒᵖ⦄,
    K.obj L → Canon.TopologicalSimplex L.unop.len → ℝ → Prop
  /-- The condition is natural in the simplices. -/
  map_iff : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len) (r : ℝ),
      Allows (K.map f x) s r ↔ Allows x (Canon.TopologicalSimplex.map f.unop s) r
  /-- The allowed pairs are open. -/
  isOpen : ∀ ⦃L⦄ (x : K.obj L),
    IsOpen ({q | Allows x q.1 q.2} : Set (Canon.TopologicalSimplex L.unop.len × ℝ))
  /-- The allowed numbers at a point form an interval. -/
  ordConnected : ∀ ⦃L⦄ (x : K.obj L) (s), Set.OrdConnected {r | Allows x s r}
  /-- Some number is allowed at each point. -/
  exists_allows : ∀ ⦃L⦄ (x : K.obj L) (s), ∃ r, Allows x s r

namespace Margins

variable {K : SSet.{0}} (R : Margins K)

/-- The simplices with a continuous choice of allowed numbers. -/
def marked : SSet.{0} where
  obj L := {z : K.obj L × C(Canon.TopologicalSimplex L.unop.len, ℝ) //
    ∀ s, R.Allows z.1 s (z.2 s)}
  map f := ↾fun z ↦ ⟨(K.map f z.1.1, z.1.2.comp (Canon.TopologicalSimplex.map f.unop)),
    fun s ↦ (R.map_iff f _ _ _).2 (z.2 _)⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| Prod.ext (by simp) (by simp)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext <| Prod.ext (by simp) (by simp [ContinuousMap.comp_assoc])

/-- The numbers are forgotten. -/
def proj : R.marked ⟶ K where
  app _ := ↾fun z ↦ z.1.1
  naturality _ _ _ := rfl

/-- The numbers on the boundary are natural in its simplices. -/
theorem boundary_value_map {l a b : ℕ} (σ : (∂Δ[l] : SSet.{0}) ⟶ R.marked) (γ : ⦋a⦌ ⟶ ⦋b⦌)
    (z : (∂Δ[l] : SSet.{0}).obj (op ⦋b⦌)) (z' : (∂Δ[l] : SSet.{0}).obj (op ⦋a⦌))
    (h : γ ≫ SSet.stdSimplex.objEquiv z.1 = SSet.stdSimplex.objEquiv z'.1)
    (v : Canon.TopologicalSimplex a) :
    (σ.app _ z').1.2 v = (σ.app _ z).1.2 (Canon.TopologicalSimplex.map γ v) := by
  have e : (∂Δ[l] : SSet.{0}).map γ.op z = z' :=
    Subtype.ext (SSet.stdSimplex.objEquiv.injective h)
  rw [← e, NatTrans.naturality_apply σ γ.op z]
  rfl

/-- The numbers on two faces agree at a common point, as these have a common face through it. -/
theorem boundary_value_eq {l a b : ℕ} (σ : (∂Δ[l] : SSet.{0}) ⟶ R.marked)
    {α : ⦋a⦌ ⟶ ⦋l⦌} {α' : ⦋b⦌ ⟶ ⦋l⦌} (hα : Function.Injective α.toOrderHom)
    (hα' : Function.Injective α'.toOrderHom) (h : ¬ Function.Surjective α.toOrderHom)
    (h' : ¬ Function.Surjective α'.toOrderHom) {t : Canon.TopologicalSimplex a}
    {t' : Canon.TopologicalSimplex b}
    (e : Canon.TopologicalSimplex.face α t = Canon.TopologicalSimplex.face α' t') :
    (σ.app _ ⟨SSet.stdSimplex.objEquiv.symm α, h⟩).1.2 t =
      (σ.app _ ⟨SSet.stdSimplex.objEquiv.symm α', h'⟩).1.2 t' := by
  classical
  let T : Finset (Fin (l + 1)) :=
    Finset.univ.filter fun i ↦ (Canon.TopologicalSimplex.face α t).1 i ≠ 0
  obtain ⟨j, hj⟩ := Canon.TopologicalSimplex.exists_pos (Canon.TopologicalSimplex.face α t)
  obtain ⟨p, β, hβ, hβT⟩ := Canon.TopologicalSimplex.exists_face_range T ⟨j, by simpa [T] using hj⟩
  have hT : range β.toOrderHom ⊆ range α.toOrderHom := fun i hi ↦ by
    rw [hβT] at hi
    by_contra hn
    simp [T, Canon.TopologicalSimplex.face_apply_eq_zero α t hn] at hi
  have hT' : range β.toOrderHom ⊆ range α'.toOrderHom := fun i hi ↦ by
    rw [hβT] at hi
    by_contra hn
    simp [T, e, Canon.TopologicalSimplex.face_apply_eq_zero α' t' hn] at hi
  obtain ⟨v, hv⟩ := Canon.TopologicalSimplex.exists_face_eq β hβ
    (Canon.TopologicalSimplex.face α t) fun i hi ↦ by simpa [hβT, T] using hi
  have hβs : ¬ Function.Surjective β.toOrderHom := fun hs ↦ h fun i ↦ hT (hs i)
  have restrict : ∀ {c : ℕ} {δ : ⦋c⦌ ⟶ ⦋l⦌} (_ : Function.Injective δ.toOrderHom)
      (hδ : ¬ Function.Surjective δ.toOrderHom) (s : Canon.TopologicalSimplex c),
      range β.toOrderHom ⊆ range δ.toOrderHom →
      Canon.TopologicalSimplex.face δ s = Canon.TopologicalSimplex.face α t →
      (σ.app _ ⟨SSet.stdSimplex.objEquiv.symm δ, hδ⟩).1.2 s =
        (σ.app _ ⟨SSet.stdSimplex.objEquiv.symm β, hβs⟩).1.2 v := fun {c δ} hi hδ s hsub hs ↦ by
    obtain ⟨γ, hγ⟩ := Canon.TopologicalSimplex.exists_factor δ hi β hsub
    have hs' : Canon.TopologicalSimplex.map γ v = s := by
      refine Canon.TopologicalSimplex.face_injective _ hi ?_
      rw [← Canon.TopologicalSimplex.face_eq_map, Canon.TopologicalSimplex.face_comp, hγ, hv, hs]
    exact (congrArg (σ.app _ ⟨SSet.stdSimplex.objEquiv.symm δ, hδ⟩).1.2 hs').symm.trans
      (R.boundary_value_map σ γ ⟨SSet.stdSimplex.objEquiv.symm δ, hδ⟩
        ⟨SSet.stdSimplex.objEquiv.symm β, hβs⟩ (by simp [hγ]) v).symm
  exact (restrict hα h t hT rfl).trans (restrict hα' h' t' hT' e.symm).symm

/-- The boundary points are glued from the faces. -/
theorem exists_boundaryValue {l : ℕ} (σ : (∂Δ[l] : SSet.{0}) ⟶ R.marked) :
    ∃ g : C(BoundaryPoints l, ℝ), ∀ (L : SimplexCategoryᵒᵖ) (z : (∂Δ[l] : SSet.{0}).obj L) u,
      g (boundaryPoint z u) = (σ.app L z).1.2 u := by
  classical
  -- the proper faces of the simplex
  let ι : Type := {T : Finset (Fin (l + 1)) // T.Nonempty ∧ T ≠ Finset.univ}
  choose m α hα hαT using fun T : ι ↦ Canon.TopologicalSimplex.exists_face_range T.1 T.2.1
  have hbd : ∀ T : ι, ¬ Function.Surjective (α T).toOrderHom := fun T h ↦ T.2.2 <|
    Finset.coe_eq_univ.1 <| (hαT T).symm.trans h.range_eq
  let zT : ∀ T : ι, (∂Δ[l] : SSet.{0}).obj (op ⦋m T⦌) :=
    fun T ↦ ⟨SSet.stdSimplex.objEquiv.symm (α T), hbd T⟩
  let π : (Σ T : ι, Canon.TopologicalSimplex (m T)) → BoundaryPoints l :=
    fun x ↦ boundaryPoint (zT x.1) x.2
  let val : (Σ T : ι, Canon.TopologicalSimplex (m T)) → ℝ :=
    fun x ↦ (σ.app _ (zT x.1)).1.2 x.2
  have hπ : Continuous π := continuous_sigma fun T ↦ (boundaryPoint (zT T)).continuous
  have hval : Continuous val := continuous_sigma fun T ↦ (σ.app _ (zT T)).1.2.continuous
  have hπval : ∀ x, (π x).1 = Canon.TopologicalSimplex.face (α x.1) x.2 := fun x ↦
    (congrArg (fun f ↦ Canon.TopologicalSimplex.map f x.2) (Equiv.apply_symm_apply _ _)).trans
      (Canon.TopologicalSimplex.face_eq_map _ _).symm
  have key : ∀ x y, π x = π y → val x = val y := fun x y he ↦
    R.boundary_value_eq σ (hα x.1) (hα y.1) (hbd x.1) (hbd y.1)
      ((hπval x).symm.trans ((congrArg Subtype.val he).trans (hπval y)))
  have hsurj : Function.Surjective π := fun ⟨w, hw⟩ ↦ by
    obtain ⟨j₀, hj₀⟩ := hw
    obtain ⟨j, hj⟩ := Canon.TopologicalSimplex.exists_pos w
    let T : ι := ⟨Finset.univ.filter fun i ↦ w.1 i ≠ 0, ⟨j, by simpa using hj⟩, fun h ↦ by
      have := h ▸ Finset.mem_univ j₀
      simp [hj₀] at this⟩
    obtain ⟨t, ht⟩ := Canon.TopologicalSimplex.exists_face_eq (α T) (hα T) w fun i hi ↦ by
      rw [hαT] at hi
      simpa [T] using hi
    exact ⟨⟨T, t⟩, Subtype.ext ((hπval ⟨T, t⟩).trans ht)⟩
  have : ∀ T : ι, CompactSpace (Canon.TopologicalSimplex (m T)) := fun T ↦
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (m T + 1)))
  let g : BoundaryPoints l → ℝ := fun w ↦ val (Function.surjInv hsurj w)
  have hg : ∀ x, g (π x) = val x := fun x ↦ key _ _ (Function.surjInv_eq hsurj _)
  refine ⟨⟨g, ((hπ.isClosedMap.isQuotientMap hπ hsurj).continuous_iff).2
    (hval.congr fun x ↦ (hg x).symm)⟩, fun L z u ↦ ?_⟩
  -- a simplex of the boundary factors through its face
  let β := SSet.stdSimplex.objEquiv z.1
  let T : ι := ⟨Finset.univ.image β.toOrderHom, Finset.univ_nonempty.image _, fun h ↦ z.2 fun j ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h ▸ Finset.mem_univ j)
    exact ⟨i, hi⟩⟩
  obtain ⟨θ, hθ⟩ := Canon.TopologicalSimplex.exists_factor (α T) (hα T) β (by simp [hαT, T])
  have hz : π ⟨T, Canon.TopologicalSimplex.map θ u⟩ = boundaryPoint z u := by
    refine Subtype.ext ((hπval ⟨T, _⟩).trans ?_)
    show Canon.TopologicalSimplex.face (α T) (Canon.TopologicalSimplex.map θ u) =
      Canon.TopologicalSimplex.map β u
    rw [← Canon.TopologicalSimplex.face_eq_map, Canon.TopologicalSimplex.face_comp, hθ,
      Canon.TopologicalSimplex.face_eq_map]
  show g (boundaryPoint z u) = _
  rw [← hz, hg]
  exact (R.boundary_value_map σ θ (zT T) z (by simp [zT, hθ, β]) u).symm

/-- The glued numbers are allowed. -/
theorem allows_boundaryValue {l : ℕ} {σ : (∂Δ[l] : SSet.{0}) ⟶ R.marked} {x : K.obj (op ⦋l⦌)}
    (hσ : ∀ (L : SimplexCategoryᵒᵖ) (z : (∂Δ[l] : SSet.{0}).obj L),
      (σ.app L z).1.1 = K.map (SSet.stdSimplex.objEquiv z.1).op x)
    {f : C(BoundaryPoints l, ℝ)}
    (hf : ∀ (L : SimplexCategoryᵒᵖ) (z : (∂Δ[l] : SSet.{0}).obj L) u,
      f (boundaryPoint z u) = (σ.app L z).1.2 u)
    (w : BoundaryPoints l) : R.Allows x w.1 (f w) := by
  obtain ⟨j, hj⟩ := w.2
  obtain ⟨i, hi⟩ := Canon.TopologicalSimplex.exists_pos w.1
  obtain ⟨p, δ, hδ, hδP⟩ := Canon.TopologicalSimplex.exists_face_range
    (Finset.univ.erase j) ⟨i, Finset.mem_erase.2 ⟨fun h ↦ hi (h ▸ hj), Finset.mem_univ i⟩⟩
  obtain ⟨v, hv⟩ := Canon.TopologicalSimplex.exists_face_eq δ hδ w.1 fun k hk ↦ by
    rw [hδP] at hk
    obtain rfl : k = j := by simpa using hk
    exact hj
  let z : (∂Δ[l] : SSet.{0}).obj (op ⦋p⦌) := ⟨SSet.stdSimplex.objEquiv.symm δ, fun h ↦ by
    have : j ∈ range δ.toOrderHom := h j
    rw [hδP] at this
    simp at this⟩
  have hw : boundaryPoint z v = w := Subtype.ext <|
    (congrArg (fun f ↦ Canon.TopologicalSimplex.map f v) (Equiv.apply_symm_apply _ _)).trans
      ((Canon.TopologicalSimplex.face_eq_map _ _).symm.trans hv)
  have h := (σ.app _ z).2 v
  rw [hσ _ z, R.map_iff] at h
  rw [← hw, hf]
  exact h

/-- The margins extend over every simplex from its boundary. -/
theorem rlp_proj : (MorphismProperty.monomorphisms SSet.{0}).rlp R.proj := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨l⟩
  refine ⟨fun {σ τ} sq ↦ ?_⟩
  classical
  obtain ⟨f, hf⟩ := R.exists_boundaryValue σ
  let x : K.obj (op ⦋l⦌) := SSet.yonedaEquiv τ
  have hτ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Δ[l] : SSet.{0}).obj L),
      τ.app L z = K.map (SSet.stdSimplex.objEquiv z).op x := fun {L} z ↦ by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
    rfl
  have hσ : ∀ {L : SimplexCategoryᵒᵖ} (z : (∂Δ[l] : SSet.{0}).obj L),
      (σ.app L z).1.1 = K.map (SSet.stdSimplex.objEquiv z.1).op x := fun {L} z ↦ by
    have h : (R.proj.app L) (σ.app L z) = τ.app L z.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app sq.w L) z
    exact h.trans (hτ z.1)
  -- the given values are allowed
  have hfR : ∀ w : BoundaryPoints l, R.Allows x w.1 (f w) :=
    R.allows_boundaryValue (fun L z ↦ hσ z) hf
  -- extend them by allowed values
  have he : Topology.IsClosedEmbedding (Subtype.val : BoundaryPoints l → _) :=
    continuous_subtype_val.isClosedEmbedding Subtype.val_injective
  obtain ⟨F, hF⟩ := f.exists_extension' he
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  let t : Canon.TopologicalSimplex l → Set ℝ := fun s ↦
    if h : ∃ i, s.1 i = 0 then {f ⟨s, h⟩} else {r | R.Allows x s r}
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local (t := t) (fun s ↦ by
      by_cases h : ∃ i, s.1 i = 0
      · simp [t, h]
      · simpa [t, h] using (R.ordConnected x s).convex) fun s ↦ by
    by_cases h : ∃ i, s.1 i = 0
    · have hO : IsOpen {y | R.Allows x y (F y)} :=
        (R.isOpen x).preimage (continuous_id.prodMk F.continuous)
      have hFs : F s = f ⟨s, h⟩ := congrFun hF ⟨s, h⟩
      refine ⟨_, hO.mem_nhds (show R.Allows x s (F s) from hFs ▸ hfR ⟨s, h⟩), F,
        F.continuous.continuousOn, fun y hy ↦ ?_⟩
      by_cases hy' : ∃ i, y.1 i = 0
      · simpa [t, hy'] using congrFun hF ⟨y, hy'⟩
      · simpa [t, hy'] using hy
    · obtain ⟨r, hr⟩ := R.exists_allows x s
      refine ⟨{y | R.Allows x y r} ∩ (range (Subtype.val : BoundaryPoints l → _))ᶜ,
        inter_mem (((R.isOpen x).preimage (Continuous.prodMk_left r)).mem_nhds hr)
          (he.isClosed_range.isOpen_compl.mem_nhds fun ⟨w, hw⟩ ↦ h (hw ▸ w.2)),
        fun _ ↦ r, continuousOn_const, fun y hy ↦ ?_⟩
      have hy' : ¬ ∃ i, y.1 i = 0 := fun h' ↦ hy.2 ⟨⟨y, h'⟩, rfl⟩
      simpa [t, hy'] using hy.1
  have hgR : ∀ s, R.Allows x s (g s) := fun s ↦ by
    by_cases h : ∃ i, s.1 i = 0
    · have := hg s
      simp only [t, h, dite_true, mem_singleton_iff] at this
      exact this ▸ hfR ⟨s, h⟩
    · simpa [t, h] using hg s
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm ⟨(x, g), hgR⟩, ?_, ?_⟩
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (Prod.ext ?_ ?_)
    · exact (hσ z).symm
    · refine ContinuousMap.ext fun u ↦ ?_
      have := hg (boundaryPoint z u).1
      simp only [t, (boundaryPoint z u).2, dite_true, mem_singleton_iff] at this
      exact this.trans (hf L z u)
  · exact SSet.yonedaEquiv.injective <| (SSet.yonedaEquiv_comp _ _).trans
      ((congrArg (R.proj.app _) (Equiv.apply_symm_apply _ _)).trans rfl)

/-- **Forgetting margins is a weak equivalence.** -/
theorem isWeakEquivalence_proj : Canon.IsWeakEquivalence R.proj :=
  Canon.IsWeakEquivalence.of_rlp R.rlp_proj

end Margins

/-- A map is a weak equivalence when, after a weak equivalence onto its target, the target deforms
into it compatibly with a map back to its source. -/
theorem isWeakEquivalence_of_marked_deformation {S P M : SSet.{0}} (i : S ⟶ P) {π : M ⟶ P}
    (hπ : Canon.IsWeakEquivalence π) (s : S ⟶ M) (q : M ⟶ S)
    (hs : Canon.IsHomotopic (s ≫ q) (𝟙 S)) (hq : Canon.IsHomotopic (q ≫ i) π) :
    Canon.IsWeakEquivalence i := by
  have h₁ : Canon.IsWeakEquivalence (s ≫ q) :=
    (Canon.IsWeakEquivalence.id S).congr_isHomotopic hs.symm
  have h₂ : Canon.IsWeakEquivalence (q ≫ i) := hπ.congr_isHomotopic hq.symm
  have h₃ := Canon.IsWeakEquivalence.of_comp_comp h₁ h₂
  exact (Canon.IsWeakEquivalence.comp_iff_right
    ((Canon.IsWeakEquivalence.comp_iff_right h₃).1 h₁)).1 h₂

end CobordismLow.Sites
