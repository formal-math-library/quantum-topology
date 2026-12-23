/-
Disjoint unions and reparametrisations of stratified manifolds and bordisms.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cylinder
import Canon.Lemmas.OrientedStratified.Collar

/-!
# Disjoint unions

* `OrientedStratified.Closed.empty`, `OrientedStratified.Closed.sum`: the empty closed manifold
  and the disjoint union of two.
* `OrientedStratified.Bord.sum`: the disjoint union of two bordisms.
* `OrientedStratified.Bord.mapIn`, `OrientedStratified.Bord.mapOut`: an end of a bordism
  reparametrised by an isomorphism.
* `OrientedStratified.Bord.ofHomeo`: the cylinder of an isomorphism.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

universe u

namespace OrientedStratified

namespace Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y Z : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]

/-- The stratifications of the two summands of a disjoint union. -/
def summand (S : Stratification C n X) (S' : Stratification C n Y) :
    ∀ b, Stratification C n (twoSpaces X Y b)
  | false => S
  | true => S'

/-- The inclusions of the two summands. -/
def summandIncl (X Y : Type u) : ∀ b, twoSpaces X Y b → X ⊕ Y
  | false => Sum.inl
  | true => Sum.inr

theorem isOpenEmbedding_summandIncl : ∀ b, IsOpenEmbedding (summandIncl X Y b)
  | false => IsOpenEmbedding.inl
  | true => IsOpenEmbedding.inr

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem exists_mem_range_summandIncl : ∀ x : X ⊕ Y, ∃ b, x ∈ range (summandIncl X Y b)
  | .inl x => ⟨false, x, rfl⟩
  | .inr y => ⟨true, y, rfl⟩

theorem compatible_summandIncl (S : Stratification C n X) (S' : Stratification C n Y) (b c : Bool)
    (p : twoSpaces X Y b) (h : summandIncl X Y b p ∈ range (summandIncl X Y c)) :
    ∃ φ, (summand S S' b).IsOrientedIsoAt (summand S S' c) φ p ∧
      summandIncl X Y c ∘ φ =ᶠ[𝓝 p] summandIncl X Y b := by
  obtain ⟨q, hq⟩ := h
  cases b <;> cases c
  · exact ⟨id, isOrientedIsoAt_id _ p, EventuallyEq.rfl⟩
  · exact absurd hq Sum.inr_ne_inl
  · exact absurd hq Sum.inl_ne_inr
  · exact ⟨id, isOrientedIsoAt_id _ p, EventuallyEq.rfl⟩

/-- The stratification of a disjoint union. -/
def sum (S : Stratification C n X) (S' : Stratification C n Y) : Stratification C n (X ⊕ Y) :=
  have := S.t2Space; have := S'.t2Space
  have := S.secondCountableTopology; have := S'.secondCountableTopology
  Stratification.glue (summand S S') (summandIncl X Y) isOpenEmbedding_summandIncl
    exists_mem_range_summandIncl (compatible_summandIncl S S') S.isModel

variable {S : Stratification C n X} {S' : Stratification C n Y} {S'' : Stratification C n Z}

theorem isOrientedIsoAt_inl (x : X) : S.IsOrientedIsoAt (S.sum S') Sum.inl x :=
  have := S.t2Space; have := S'.t2Space
  have := S.secondCountableTopology; have := S'.secondCountableTopology
  isOrientedIsoAt_glue (summand S S') (summandIncl X Y) isOpenEmbedding_summandIncl
    exists_mem_range_summandIncl (compatible_summandIncl S S') S.isModel false x

theorem isOrientedIsoAt_inr (y : Y) : S'.IsOrientedIsoAt (S.sum S') Sum.inr y :=
  have := S.t2Space; have := S'.t2Space
  have := S.secondCountableTopology; have := S'.secondCountableTopology
  isOrientedIsoAt_glue (summand S S') (summandIncl X Y) isOpenEmbedding_summandIncl
    exists_mem_range_summandIncl (compatible_summandIncl S S') S.isModel true y

/-- A map out of a disjoint union is an isomorphism when its two restrictions are. -/
theorem isIsoAt_sum {f : X ⊕ Y → Z} (hl : ∀ x, S.IsIsoAt S'' (f ∘ Sum.inl) x)
    (hr : ∀ y, S'.IsIsoAt S'' (f ∘ Sum.inr) y) : ∀ p, (S.sum S').IsIsoAt S'' f p
  | .inl x => (isOrientedIsoAt_inl (S := S) (S' := S') x).2.of_comp_right
      (isOrientedIsoAt_inl (S := S) (S' := S') x).map_nhds (hl x)
  | .inr y => (isOrientedIsoAt_inr (S := S) (S' := S') y).2.of_comp_right
      (isOrientedIsoAt_inr (S := S) (S' := S') y).map_nhds (hr y)

/-- A map out of a disjoint union preserves all orientations when its two restrictions do. -/
theorem isOrientedIsoAt_sum {f : X ⊕ Y → Z} (hl : ∀ x, S.IsOrientedIsoAt S'' (f ∘ Sum.inl) x)
    (hr : ∀ y, S'.IsOrientedIsoAt S'' (f ∘ Sum.inr) y) :
    ∀ p, (S.sum S').IsOrientedIsoAt S'' f p
  | .inl x => (isOrientedIsoAt_inl x).of_comp_right (hl x)
  | .inr y => (isOrientedIsoAt_inr y).of_comp_right (hr y)

/-- The frontier and finiteness conditions of a part of a disjoint union. -/
theorem isFrontierFinite_sum {U : Set (X ⊕ Y)} (h : S.IsFrontierFinite (Sum.inl ⁻¹' U))
    (h' : S'.IsFrontierFinite (Sum.inr ⁻¹' U)) : (S.sum S').IsFrontierFinite U :=
  have := S.t2Space; have := S'.t2Space
  have := S.secondCountableTopology; have := S'.secondCountableTopology
  isFrontierFinite_of_cover (summand S S') (summandIncl X Y) isOpenEmbedding_summandIncl
    (fun x _ => exists_mem_range_summandIncl x)
    (fun b j p => mem_stratum_iff (isOrientedIsoAt_glue (summand S S') (summandIncl X Y)
      isOpenEmbedding_summandIncl exists_mem_range_summandIncl (compatible_summandIncl S S')
      S.isModel b p).2.1.self_of_nhds j)
    fun b => by cases b <;> assumption

/-- The only stratification of the empty space. -/
def empty (n : ℕ) : Stratification fullSpace n PEmpty.{u + 1} where
  skeleton _ := univ
  monotone _ _ _ := Subset.rfl
  skeleton_top := rfl
  orientation := MaximalAtlas.generate ∅ (fun x => x.elim) fun _ h => absurd h id
  strataAtlas _ := MaximalAtlas.generate ∅ (fun x => x.1.elim) fun _ h => absurd h id
  isModel := Or.inl rfl

theorem empty_isFrontierFinite (n : ℕ) (U : Set PEmpty.{u + 1}) :
    (empty n).IsFrontierFinite U :=
  ⟨fun _ _ _ _ _ x => x.elim, (Set.finite_empty).subset fun _ ⟨_, x, _⟩ => x.elim⟩

end Stratification

namespace Closed

variable {n : ℕ}

/-- The empty closed stratified manifold. -/
def empty (n : ℕ) : Closed.{u} n where
  carrier := PEmpty.{u + 1}
  strat := Stratification.empty n
  isFrontierFinite := Stratification.empty_isFrontierFinite _ _

/-- The disjoint union of two closed stratified manifolds, each summand keeping its filtration
and its orientations.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9 -/
def sum (M N : Closed.{u} n) : Closed.{u} n where
  carrier := M.carrier ⊕ N.carrier
  strat := M.strat.sum N.strat
  isFrontierFinite := Stratification.isFrontierFinite_sum M.isFrontierFinite N.isFrontierFinite

/-- A homeomorphism of closed manifolds that is everywhere an orientation-preserving isomorphism. -/
def IsIso {M N : Closed.{u} n} (e : M.carrier ≃ₜ N.carrier) : Prop :=
  ∀ x, M.strat.IsOrientedIsoAt N.strat e x

theorem IsIso.symm {M N : Closed.{u} n} {e : M.carrier ≃ₜ N.carrier} (he : IsIso e) :
    IsIso e.symm := fun y => by
  rw [← e.apply_symm_apply y]
  exact (he _).of_comp_right ((Stratification.isOrientedIsoAt_id _ _).congr
    (Eventually.of_forall e.symm_apply_apply))

theorem isIso_refl (M : Closed.{u} n) : IsIso (Homeomorph.refl M.carrier) :=
  fun x => Stratification.isOrientedIsoAt_id _ x

theorem IsIso.trans {M N P : Closed.{u} n} {e : M.carrier ≃ₜ N.carrier}
    {e' : N.carrier ≃ₜ P.carrier} (he : IsIso e) (he' : IsIso e') : IsIso (e.trans e') :=
  fun x => (he x).comp (he' (e x))

end Closed

namespace Bord

variable {n : ℕ} {M N M' N' : Closed.{u} n}

/-- The collar of a disjoint union of two ends. -/
def sumCollarFun {X Y : Type u} {E E' : Type u} (f : E × (Ici 0 : Set ℝ) → X)
    (g : E' × (Ici 0 : Set ℝ) → Y) (p : (E ⊕ E') × (Ici 0 : Set ℝ)) : X ⊕ Y :=
  Sum.elim (fun y => Sum.inl (f (y, p.2))) (fun y => Sum.inr (g (y, p.2))) p.1

theorem sumCollarFun_injective {X Y : Type u} {E E' : Type u} {f : E × (Ici 0 : Set ℝ) → X}
    {g : E' × (Ici 0 : Set ℝ) → Y} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (sumCollarFun f g) := by
  rintro ⟨a | a, s⟩ ⟨b | b, t⟩ h <;> simp only [sumCollarFun, Sum.elim_inl, Sum.elim_inr] at h
  · have := hf (Sum.inl.inj h)
    simp_all
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have := hg (Sum.inr.inj h)
    simp_all

section Collars

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Stratification halfSpace (n + 1) X} {S' : Stratification halfSpace (n + 1) Y}

/-- Two incoming collars side by side preserve all orientations. -/
theorem isOrientedIsoAt_sumCollarFun (c : StratifiedEmbedding M.strat.prodHalf S)
    (c' : StratifiedEmbedding M'.strat.prodHalf S') : ∀ p,
    (M.sum M').strat.prodHalf.IsOrientedIsoAt (S.sum S') (sumCollarFun c.toFun c'.toFun) p
  | (.inl y, t) => ((Stratification.isOrientedIsoAt_inl (S' := M'.strat) y).prodHalf t).of_comp_right
      (g := sumCollarFun c.toFun c'.toFun)
      ((c.isOrientedIsoAt (y, t)).comp (Stratification.isOrientedIsoAt_inl _))
  | (.inr y, t) => ((Stratification.isOrientedIsoAt_inr (S := M.strat) y).prodHalf t).of_comp_right
      (g := sumCollarFun c.toFun c'.toFun)
      ((c'.isOrientedIsoAt (y, t)).comp (Stratification.isOrientedIsoAt_inr _))

/-- Two outgoing collars side by side preserve all orientations. -/
theorem isOrientedIsoAt_sumCollarFun_rev (c : StratifiedEmbedding M.strat.prodHalf.rev S)
    (c' : StratifiedEmbedding M'.strat.prodHalf.rev S') : ∀ p,
    (M.sum M').strat.prodHalf.rev.IsOrientedIsoAt (S.sum S') (sumCollarFun c.toFun c'.toFun) p
  | (.inl y, t) =>
    ((Stratification.isOrientedIsoAt_inl (S' := M'.strat) y).prodHalf t).rev.of_comp_right
      (g := sumCollarFun c.toFun c'.toFun)
      ((c.isOrientedIsoAt (y, t)).comp (Stratification.isOrientedIsoAt_inl _))
  | (.inr y, t) =>
    ((Stratification.isOrientedIsoAt_inr (S := M.strat) y).prodHalf t).rev.of_comp_right
      (g := sumCollarFun c.toFun c'.toFun)
      ((c'.isOrientedIsoAt (y, t)).comp (Stratification.isOrientedIsoAt_inr _))

end Collars

/-- The incoming collar of a disjoint union. -/
def sumInCollar (W : Bord M N) (W' : Bord M' N') :
    StratifiedEmbedding (M.sum M').strat.prodHalf (W.strat.sum W'.strat) :=
  ⟨sumCollarFun W.inCollar.toFun W'.inCollar.toFun,
    isOrientedIsoAt_sumCollarFun W.inCollar W'.inCollar,
    sumCollarFun_injective W.inCollar.injective W'.inCollar.injective⟩

/-- The outgoing collar of a disjoint union. -/
def sumOutCollar (W : Bord M N) (W' : Bord M' N') :
    StratifiedEmbedding (N.sum N').strat.prodHalf.rev (W.strat.sum W'.strat) :=
  ⟨sumCollarFun W.outCollar.toFun W'.outCollar.toFun,
    isOrientedIsoAt_sumCollarFun_rev W.outCollar W'.outCollar,
    sumCollarFun_injective W.outCollar.injective W'.outCollar.injective⟩

theorem mem_interior_inl (W : Bord M N) (W' : Bord M' N') (x : W.carrier) :
    Sum.inl x ∈ (W.strat.sum W'.strat).interior ↔ x ∈ W.strat.interior :=
  Stratification.mem_interior_iff_of_isOrientedIsoAt (Stratification.isOrientedIsoAt_inl x)

theorem mem_interior_inr (W : Bord M N) (W' : Bord M' N') (x : W'.carrier) :
    Sum.inr x ∈ (W.strat.sum W'.strat).interior ↔ x ∈ W'.strat.interior :=
  Stratification.mem_interior_iff_of_isOrientedIsoAt (Stratification.isOrientedIsoAt_inr x)

theorem sum_boundary_eq (W : Bord M N) (W' : Bord M' N') :
    (W.strat.sum W'.strat).interiorᶜ =
      range (fun y => (sumInCollar W W').toFun (y, halfLineZero)) ∪
        range (fun y => (sumOutCollar W W').toFun (y, halfLineZero)) := by
  ext (x | x)
  · rw [mem_compl_iff, mem_interior_inl, ← mem_compl_iff, W.boundary_eq]
    constructor
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      exacts [Or.inl ⟨.inl y, rfl⟩, Or.inr ⟨.inl y, rfl⟩]
    · rintro (⟨y | y, h⟩ | ⟨y | y, h⟩)
      exacts [Or.inl ⟨y, Sum.inl.inj h⟩, absurd h Sum.inr_ne_inl, Or.inr ⟨y, Sum.inl.inj h⟩,
        absurd h Sum.inr_ne_inl]
  · rw [mem_compl_iff, mem_interior_inr, ← mem_compl_iff, W'.boundary_eq]
    constructor
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      exacts [Or.inl ⟨.inr y, rfl⟩, Or.inr ⟨.inr y, rfl⟩]
    · rintro (⟨y | y, h⟩ | ⟨y | y, h⟩)
      exacts [absurd h Sum.inl_ne_inr, Or.inl ⟨y, Sum.inr.inj h⟩, absurd h Sum.inl_ne_inr,
        Or.inr ⟨y, Sum.inr.inj h⟩]

theorem sum_interior_isFrontierFinite (W : Bord M N) (W' : Bord M' N') :
    (W.strat.sum W'.strat).IsFrontierFinite (W.strat.sum W'.strat).interior :=
  Stratification.isFrontierFinite_sum
    (by rw [show Sum.inl ⁻¹' (W.strat.sum W'.strat).interior = W.strat.interior from
          Set.ext (mem_interior_inl W W')]
        exact W.interior_isFrontierFinite)
    (by rw [show Sum.inr ⁻¹' (W.strat.sum W'.strat).interior = W'.strat.interior from
          Set.ext (mem_interior_inr W W')]
        exact W'.interior_isFrontierFinite)

theorem sum_neatAt (W : Bord M N) (W' : Bord M' N') :
    ∀ x, (W.strat.sum W'.strat).NeatAt x
  | .inl x => (Stratification.neatAt_iff_of_isOrientedIsoAt
      (Stratification.isOrientedIsoAt_inl x)).2 fun j hj => W.neat j ⟨x, hj⟩
  | .inr x => (Stratification.neatAt_iff_of_isOrientedIsoAt
      (Stratification.isOrientedIsoAt_inr x)).2 fun j hj => W'.neat j ⟨x, hj⟩

/-- The disjoint union of two bordisms, from the disjoint union of the sources to that of the
targets: the collars are those of the summands side by side.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9 -/
def sum (W : Bord M N) (W' : Bord M' N') : Bord (M.sum M') (N.sum N') where
  carrier := W.carrier ⊕ W'.carrier
  strat := W.strat.sum W'.strat
  interior_isFrontierFinite := sum_interior_isFrontierFinite W W'
  neat j x := sum_neatAt W W' x.1 j x.2
  meets_interior _ hT := meets_interior_of_collars (sumInCollar W W') (sumOutCollar W W')
    (sum_boundary_eq W W') hT
  boundary_isFrontierFinite := boundary_isFrontierFinite_of_collars (sumInCollar W W')
    (sumOutCollar W W') (sum_boundary_eq W W')
  inCollar := sumInCollar W W'
  outCollar := sumOutCollar W W'
  disjoint_range := disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ => by
    obtain ⟨a | a, s⟩ := p <;> obtain ⟨b | b, t⟩ := q <;>
      simp [sumInCollar, sumOutCollar] at hp hq <;> subst hp
    · exact W.disjoint_range.le_bot ⟨⟨(a, s), rfl⟩, ⟨(b, t), Sum.inl.inj hq⟩⟩
    · exact Sum.inr_ne_inl hq
    · exact Sum.inl_ne_inr hq
    · exact W'.disjoint_range.le_bot ⟨⟨(a, s), rfl⟩, ⟨(b, t), Sum.inr.inj hq⟩⟩
  boundary_eq := sum_boundary_eq W W'

/-- The incoming end reparametrised by an isomorphism `e : M' ≃ M`. -/
def mapIn (W : Bord M N) (e : M'.carrier ≃ₜ M.carrier) (he : Closed.IsIso e) : Bord M' N where
  toMfdWithBoundary := W.toMfdWithBoundary
  inCollar :=
    ⟨W.inCollar.toFun ∘ Prod.map e id,
      fun p => ((he p.1).prodHalf p.2).comp (W.inCollar.isOrientedIsoAt _),
      W.inCollar.injective.comp (e.injective.prodMap Function.injective_id)⟩
  outCollar := W.outCollar
  disjoint_range := W.disjoint_range.mono_left
    (range_comp_subset_range (Prod.map e id) W.inCollar.toFun)
  boundary_eq := by
    rw [W.boundary_eq]
    exact congrArg (· ∪ _) (e.surjective.range_comp fun y => W.inCollar.toFun (y, halfLineZero)).symm

/-- The outgoing end reparametrised by an isomorphism `e : N ≃ N'`. -/
def mapOut (W : Bord M N) (e : N.carrier ≃ₜ N'.carrier) (he : Closed.IsIso e) : Bord M N' where
  toMfdWithBoundary := W.toMfdWithBoundary
  inCollar := W.inCollar
  outCollar :=
    ⟨W.outCollar.toFun ∘ Prod.map e.symm id,
      fun p => ((he.symm p.1).prodHalf p.2).rev.comp (W.outCollar.isOrientedIsoAt _),
      W.outCollar.injective.comp (e.symm.injective.prodMap Function.injective_id)⟩
  disjoint_range := W.disjoint_range.mono_right
    (range_comp_subset_range (Prod.map e.symm id) W.outCollar.toFun)
  boundary_eq := by
    rw [W.boundary_eq]
    exact congrArg (_ ∪ ·)
      (e.symm.surjective.range_comp fun y => W.outCollar.toFun (y, halfLineZero)).symm

/-- The cylinder of an isomorphism: `M × [0, 1]` with its outgoing end read through `e`. -/
def ofHomeo (e : M.carrier ≃ₜ N.carrier) (he : Closed.IsIso e) : Bord M N :=
  (cylinder M).mapOut e he

end Bord

end OrientedStratified

end
